import { watch as watchPath } from "node:fs";
import { stat } from "node:fs/promises";
import { setImmediate as yieldToLoop } from "node:timers/promises";
import pLimit from "p-limit";
import type { ProjectCheckoutLitePayload } from "@getpaseo/protocol/messages";
import type pino from "pino";
import type {
  ProjectRegistry,
  WorkspaceRegistry,
  PersistedProjectRecord,
  PersistedWorkspaceRecord,
} from "./workspace-registry.js";
import type {
  WorkspaceGitRuntimeSnapshot,
  WorkspaceGitService,
  WorkspaceGitSubscription,
} from "./workspace-git-service.js";
import { areEquivalentPaths, createPathEquivalenceMatcher } from "../utils/path.js";
import {
  checkoutLiteFromGitSnapshot,
  deriveProjectKind,
  reconcileWorkspacePlacement,
  type MutableWorkspacePlacement,
} from "./workspace-registry-model.js";
import { workspaceIdsForProjects } from "./workspace-directory.js";
import { deriveProjectKey } from "./project-key.js";

const DEFAULT_DIRECTORY_SWEEP_INTERVAL_MS = 5 * 60_000;
const DEFAULT_DEBOUNCE_MS = 100;
const INSPECTION_CONCURRENCY = 2;
// Reading every sibling at once floods the background Git lane on a project
// with ~90 worktrees.
const CHECKOUT_READ_CONCURRENCY = 4;
const DEFAULT_INSPECTION_TIMEOUT_MS = 5000;

export type ProjectUpdate =
  | { kind: "upsert"; project: PersistedProjectRecord }
  | { kind: "remove"; projectId: string };

interface ProjectRootWatcher {
  close(): void;
}

export interface ProjectRootWatch {
  (
    rootPath: string,
    options: { recursive: false },
    onChange: (event: string, filename: string | Buffer | null) => void,
    onError: (error: Error) => void,
  ): ProjectRootWatcher;
}

export interface ReconciliationTimer {
  unref?(): void;
}

export interface ReconciliationClock {
  setTimeout(callback: () => void | Promise<void>, delayMs: number): ReconciliationTimer;
  clearTimeout(timer: ReconciliationTimer): void;
  setInterval(callback: () => void | Promise<void>, delayMs: number): ReconciliationTimer;
  clearInterval(timer: ReconciliationTimer): void;
}

const systemClock: ReconciliationClock = {
  setTimeout: (callback, delayMs) => setTimeout(() => void callback(), delayMs),
  clearTimeout: (timer) => clearTimeout(timer as ReturnType<typeof setTimeout>),
  setInterval: (callback, delayMs) => setInterval(() => void callback(), delayMs),
  clearInterval: (timer) => clearInterval(timer as ReturnType<typeof setInterval>),
};

const watchProjectRoot: ProjectRootWatch = (rootPath, options, onChange, onError) => {
  const watcher = watchPath(rootPath, options, onChange);
  watcher.on("error", onError);
  return watcher;
};

export type ReconciliationChange =
  | { kind: "workspace_archived"; workspaceId: string; directory: string; reason: string }
  | {
      kind: "project_updated";
      projectId: string;
      directory: string;
      fields: Partial<Pick<PersistedProjectRecord, "kind" | "projectKey">>;
    }
  | {
      kind: "workspace_updated";
      workspaceId: string;
      directory: string;
      fields: Partial<MutableWorkspacePlacement>;
    };

export interface ReconciliationResult {
  changesApplied: ReconciliationChange[];
  durationMs: number;
}

export interface WorkspaceReconciliationServiceOptions {
  serverId?: string;
  projectRegistry: ProjectRegistry;
  workspaceRegistry: WorkspaceRegistry;
  logger: pino.Logger;
  onChanges?: (changes: ReconciliationChange[]) => void;
  workspaceGitService?: Pick<WorkspaceGitService, "getCheckout" | "onSnapshotUpdated">;
  onProjectUpdate?: (update: ProjectUpdate) => void;
  onWorkspaceArchived?: (workspaceId: string) => void | Promise<void>;
  onWorkspacesChanged?: (workspaceIds: string[]) => Promise<void>;
  watchProjectRoot?: ProjectRootWatch;
  clock?: ReconciliationClock;
  directorySweepIntervalMs?: number;
  debounceMs?: number;
  inspectDirectory?: (targetPath: string) => Promise<DirectoryState>;
  inspectionTimeoutMs?: number;
}

interface ProjectReconciliationInput {
  project: PersistedProjectRecord;
  siblings: PersistedWorkspaceRecord[];
  currentGit: ProjectCheckoutLitePayload;
  readCheckout: (cwd: string) => Promise<ProjectCheckoutLitePayload>;
  changes: ReconciliationChange[];
}

interface CachedCheckoutRead {
  cwd: string;
  checkout: Promise<ProjectCheckoutLitePayload>;
}

interface InspectedPlacements {
  reachableProjects: PersistedProjectRecord[];
  /** Reachable projects whose root was unreachable on the previous inspection. */
  returnedProjects: PersistedProjectRecord[];
  workspacesByProject: Map<string, PersistedWorkspaceRecord[]>;
}

/** Work merged while a pass runs; the next pass performs all of it once. */
interface ReconciliationRequest {
  full?: boolean;
  sweep?: boolean;
  roots?: string[];
  snapshots?: WorkspaceGitRuntimeSnapshot[];
}

interface QueuedReconciliation {
  full: boolean;
  sweep: boolean;
  roots: string[];
  snapshots: WorkspaceGitRuntimeSnapshot[];
}

export type DirectoryState = "directory" | "missing" | "unreadable";

/**
 * Keeps persisted project/workspace placement (project kind and key, workspace
 * branch and worktree facts) in sync with disk, and archives workspaces whose
 * directory is gone. Each trigger covers one way placement drifts, scoped so
 * no trigger reads Git for projects it has no reason to suspect:
 *
 * - Boot runs one full pass: the daemon may have missed anything while down.
 * - A project root's `.git` entry changing (git init, removal, a rewrite of a
 *   file directly inside `.git`) reconciles that project only.
 * - Workspace Git snapshots, which `WorkspaceGitService` already computes from
 *   its own watchers, refresh matching placements without running Git. They
 *   catch linked-worktree branch switches, whose HEAD never touches the
 *   project root's `.git` entry.
 * - A slow stat-only sweep archives workspaces whose directory vanished and
 *   reconciles a project whose root just became reachable again; neither
 *   produces a Git event.
 */
export class WorkspaceReconciliationService {
  // Timed-out fs operations retain their slot until the OS returns. Never use
  // the deadline to admit more work into libuv's shared threadpool.
  private readonly timedOutPaths = new Set<string>();
  private inspectionSaturated = false;
  private readonly inspectionWaiters = new Set<() => void>();
  private readonly pendingInspections = new Map<string, Promise<DirectoryState>>();
  private readonly directoryInspection: (targetPath: string) => Promise<DirectoryState>;
  private readonly inspectionTimeoutMs: number;
  private readonly serverId: string | undefined;
  private readonly projectRegistry: ProjectRegistry;
  private readonly workspaceRegistry: WorkspaceRegistry;
  private readonly logger: pino.Logger;
  private readonly onChanges: ((changes: ReconciliationChange[]) => void) | null;
  private readonly workspaceGitService: Pick<
    WorkspaceGitService,
    "getCheckout" | "onSnapshotUpdated"
  > | null;
  private readonly onProjectUpdate: ((update: ProjectUpdate) => void) | null;
  private readonly onWorkspaceArchived: ((workspaceId: string) => void | Promise<void>) | null;
  private readonly onWorkspacesChanged: ((workspaceIds: string[]) => Promise<void>) | null;
  private readonly watchProjectRoot: ProjectRootWatch;
  private readonly clock: ReconciliationClock;
  private readonly directorySweepIntervalMs: number;
  private readonly debounceMs: number;
  private readonly watchers: Array<{ rootPath: string; watcher: ProjectRootWatcher }> = [];
  // Keyed by the watched root path; each root's event burst settles on its own.
  private readonly rootChangeTimers = new Map<string, ReconciliationTimer>();
  // Latest snapshot per equivalent cwd, waiting out a refresh burst.
  private readonly pendingSnapshots: WorkspaceGitRuntimeSnapshot[] = [];
  private snapshotTimer: ReconciliationTimer | null = null;
  private snapshotSubscription: WorkspaceGitSubscription | null = null;
  // A root that disappears (unmounted volume, offline share) produces no Git
  // event when it returns, so the sweep remembers it and reconciles it on return.
  private readonly unreachableProjectIds = new Set<string>();
  private unsubscribeRegistry: (() => void) | null = null;
  private sweepTimer: ReconciliationTimer | null = null;
  private disposed = false;
  private started = false;
  // Single flight: requests arriving during a pass merge into one queued pass.
  private activePass: Promise<void> | null = null;
  private queuedPass: QueuedReconciliation | null = null;

  constructor(options: WorkspaceReconciliationServiceOptions) {
    this.directoryInspection =
      options.inspectDirectory ??
      (async (targetPath) => ((await stat(targetPath)).isDirectory() ? "directory" : "missing"));
    this.inspectionTimeoutMs = options.inspectionTimeoutMs ?? DEFAULT_INSPECTION_TIMEOUT_MS;
    this.serverId = options.serverId;
    this.projectRegistry = options.projectRegistry;
    this.workspaceRegistry = options.workspaceRegistry;
    this.logger = options.logger.child({ module: "workspace-reconciliation" });
    this.onChanges = options.onChanges ?? null;
    this.workspaceGitService = options.workspaceGitService ?? null;
    this.onProjectUpdate = options.onProjectUpdate ?? null;
    this.onWorkspaceArchived = options.onWorkspaceArchived ?? null;
    this.onWorkspacesChanged = options.onWorkspacesChanged ?? null;
    this.watchProjectRoot = options.watchProjectRoot ?? watchProjectRoot;
    this.clock = options.clock ?? systemClock;
    this.directorySweepIntervalMs =
      options.directorySweepIntervalMs ?? DEFAULT_DIRECTORY_SWEEP_INTERVAL_MS;
    this.debounceMs = options.debounceMs ?? DEFAULT_DEBOUNCE_MS;
  }

  async start(): Promise<void> {
    if (this.started) return;
    this.started = true;
    this.unsubscribeRegistry =
      this.projectRegistry.subscribeToMutations?.(async (mutation) => {
        try {
          // Project creation does not resolve until its root watch is installed,
          // closing the git-init race for newly added empty projects.
          await this.syncProjectRootWatches();
          if (this.disposed) return;
          if (mutation.kind === "upsert" && mutation.project && !mutation.project.archivedAt) {
            this.onProjectUpdate?.({ kind: "upsert", project: mutation.project });
          } else {
            this.onProjectUpdate?.({ kind: "remove", projectId: mutation.projectId });
          }
        } catch (error) {
          this.logger.warn({ err: error }, "Project reconciliation mutation handling failed");
        }
      }) ?? null;
    this.snapshotSubscription =
      this.workspaceGitService?.onSnapshotUpdated((snapshot) => this.observeSnapshot(snapshot)) ??
      null;
    await this.syncProjectRootWatches();
    this.sweepTimer = this.clock.setInterval(
      () => this.requestPass({ sweep: true }),
      this.directorySweepIntervalMs,
    );
    this.sweepTimer.unref?.();
  }

  dispose(): void {
    this.disposed = true;
    this.wakeInspectionWaiters();
    this.unsubscribeRegistry?.();
    this.unsubscribeRegistry = null;
    this.snapshotSubscription?.unsubscribe();
    this.snapshotSubscription = null;
    if (this.sweepTimer) this.clock.clearInterval(this.sweepTimer);
    if (this.snapshotTimer) this.clock.clearTimeout(this.snapshotTimer);
    for (const timer of this.rootChangeTimers.values()) this.clock.clearTimeout(timer);
    this.rootChangeTimers.clear();
    this.pendingSnapshots.length = 0;
    this.queuedPass = null;
    for (const { watcher } of this.watchers) watcher.close();
    this.watchers.length = 0;
  }

  /** Reconciles mutable Git facts of every project; never archives missing records. */
  async reconcileGitMetadata(): Promise<ReconciliationResult> {
    return this.collectChanges((changes) =>
      this.reconcileGitMetadataForMatchingProjects(() => true, changes),
    );
  }

  /** Archives missing workspaces, then reconciles Git facts of every reachable project. */
  async runOnce(): Promise<ReconciliationResult> {
    return this.collectChanges((changes) => this.reconcileEverything(changes));
  }

  /** Runs the boot-time convergence path and publishes every affected workspace. */
  async reconcileNow(): Promise<void> {
    void this.requestPass({ full: true });
    await this.activePass;
  }

  private async reconcileEverything(changes: ReconciliationChange[]): Promise<void> {
    const placements = await this.inspectPlacements(changes);
    // Projects persist until explicitly removed, even when they currently have
    // zero active workspaces, so they still reconcile their own metadata.
    await this.reconcileGitMetadataForProjects(
      placements.reachableProjects,
      placements.workspacesByProject,
      changes,
    );
  }

  private async collectChanges(
    reconcile: (changes: ReconciliationChange[]) => Promise<void>,
  ): Promise<ReconciliationResult> {
    const start = Date.now();
    const changes: ReconciliationChange[] = [];
    await reconcile(changes);
    if (changes.length > 0) this.onChanges?.(changes);
    const result = { changesApplied: changes, durationMs: Date.now() - start };
    if (changes.length > 0) {
      this.logger.info(
        { changeCount: changes.length, durationMs: result.durationMs, changes },
        "Workspace reconciliation applied changes",
      );
    }
    return result;
  }

  /**
   * Stats every active workspace cwd and project root and archives workspaces
   * whose directory is gone. Runs no Git command.
   */
  private async inspectPlacements(changes: ReconciliationChange[]): Promise<InspectedPlacements> {
    const allProjects = await this.projectRegistry.list();
    const allWorkspaces = await this.workspaceRegistry.listActive();

    const activeProjects = allProjects.filter((p) => !p.archivedAt);
    const activeProjectsById = new Map(
      activeProjects.map((project) => [project.projectId, project]),
    );
    const activeWorkspaces = allWorkspaces.filter((w) => !w.archivedAt);
    const workspaceDirectoryStates = await mapBounded(activeWorkspaces, async (workspace) => ({
      workspace,
      state: await this.inspectDirectory(workspace.cwd),
    }));
    // Read project roots after workspaces: losing a volume can withhold an
    // archive, never turn a workspace's absence into proof of deletion.
    const projectStates = await mapBounded(activeProjects, async (project) => ({
      project,
      state: await this.inspectDirectory(project.rootPath),
    }));
    for (const projectId of this.unreachableProjectIds) {
      if (!activeProjectsById.has(projectId)) this.unreachableProjectIds.delete(projectId);
    }
    const returnedProjects = this.trackProjectReachability(projectStates);
    const reachableProjects = projectStates
      .filter(({ state }) => state === "directory")
      .map(({ project }) => project);
    const reachableProjectIds = new Set(reachableProjects.map((project) => project.projectId));

    const workspacesByProject = new Map<string, PersistedWorkspaceRecord[]>();
    for (const { workspace, state } of workspaceDirectoryStates) {
      if (state !== "directory") continue;
      if ((await this.workspaceRegistry.get(workspace.workspaceId))?.archivedAt !== null) continue;
      const list = workspacesByProject.get(workspace.projectId) ?? [];
      list.push(workspace);
      workspacesByProject.set(workspace.projectId, list);
    }

    // Archive workspaces whose directories no longer exist, but only when the
    // project they belong to is still reachable. A missing project root means the
    // whole location is unavailable - an unmounted volume, an offline share, a disk
    // that has not appeared yet - and absence there proves nothing about the
    // workspace. Projects already persist through that; their workspaces do too.
    const missingWorkspaces = workspaceDirectoryStates
      .filter(
        ({ workspace, state }) =>
          state === "missing" && reachableProjectIds.has(workspace.projectId),
      )
      .map(({ workspace }) => workspace);
    await mapBounded(missingWorkspaces, async (workspace) => {
      const current = await this.workspaceRegistry.get(workspace.workspaceId);
      const project = await this.projectRegistry.get(workspace.projectId);
      if (
        !current ||
        current.archivedAt ||
        current.cwd !== workspace.cwd ||
        current.projectId !== workspace.projectId ||
        !project ||
        project.archivedAt ||
        project.rootPath !== activeProjectsById.get(project.projectId)?.rootPath
      )
        return;
      const timestamp = new Date().toISOString();
      if (!(await this.workspaceRegistry.archive(workspace.workspaceId, timestamp))) return;
      await this.onWorkspaceArchived?.(workspace.workspaceId);
      changes.push({
        kind: "workspace_archived",
        workspaceId: workspace.workspaceId,
        directory: workspace.cwd,
        reason: "directory_missing",
      });
    });

    return { reachableProjects, returnedProjects, workspacesByProject };
  }

  /** Records which roots are unreachable; returns the ones that just came back. */
  private trackProjectReachability(
    projectStates: Array<{ project: PersistedProjectRecord; state: DirectoryState }>,
  ): PersistedProjectRecord[] {
    const returned: PersistedProjectRecord[] = [];
    for (const { project, state } of projectStates) {
      if (state !== "directory") this.unreachableProjectIds.add(project.projectId);
      else if (this.unreachableProjectIds.delete(project.projectId)) returned.push(project);
    }
    return returned;
  }

  private async sweepDirectories(changes: ReconciliationChange[]): Promise<void> {
    const placements = await this.inspectPlacements(changes);
    if (placements.returnedProjects.length === 0) return;
    await this.reconcileGitMetadataForProjects(
      placements.returnedProjects,
      placements.workspacesByProject,
      changes,
    );
  }

  private async reconcileGitMetadataForMatchingProjects(
    matches: (project: PersistedProjectRecord) => boolean,
    changes: ReconciliationChange[],
  ): Promise<void> {
    const [projects, workspaces] = await Promise.all([
      this.projectRegistry.list(),
      this.workspaceRegistry.listActive(),
    ]);
    const selectedProjects = projects.filter((project) => !project.archivedAt && matches(project));
    const selectedProjectIds = new Set(selectedProjects.map((project) => project.projectId));
    const workspacesByProject = new Map<string, PersistedWorkspaceRecord[]>();
    const workspaceStates = await mapBounded(
      workspaces.filter((w) => !w.archivedAt && selectedProjectIds.has(w.projectId)),
      async (workspace) => ({ workspace, state: await this.inspectDirectory(workspace.cwd) }),
    );
    for (const { workspace, state } of workspaceStates) {
      if (state !== "directory") continue;
      if ((await this.workspaceRegistry.get(workspace.workspaceId))?.archivedAt !== null) continue;
      const siblings = workspacesByProject.get(workspace.projectId) ?? [];
      siblings.push(workspace);
      workspacesByProject.set(workspace.projectId, siblings);
    }
    const projectStates = await mapBounded(selectedProjects, async (project) => ({
      project,
      state: await this.inspectDirectory(project.rootPath),
    }));
    this.trackProjectReachability(projectStates);
    await this.reconcileGitMetadataForProjects(
      projectStates.filter(({ state }) => state === "directory").map(({ project }) => project),
      workspacesByProject,
      changes,
    );
  }

  private async reconcileGitMetadataForProjects(
    projectsToReconcile: PersistedProjectRecord[],
    workspacesByProject: Map<string, PersistedWorkspaceRecord[]>,
    changes: ReconciliationChange[],
  ): Promise<void> {
    const checkoutReads: CachedCheckoutRead[] = [];
    const checkoutReadLimit = pLimit(CHECKOUT_READ_CONCURRENCY);
    const readCheckout = (cwd: string): Promise<ProjectCheckoutLitePayload> => {
      const existing = checkoutReads.find((read) => areEquivalentPaths(read.cwd, cwd));
      if (existing) return existing.checkout;
      const checkout = checkoutReadLimit(() => this.readCheckout(cwd));
      checkoutReads.push({ cwd, checkout });
      return checkout;
    };
    const roots: Array<{ rootPath: string; projects: PersistedProjectRecord[] }> = [];
    for (const project of projectsToReconcile) {
      const root = roots.find((candidate) =>
        areEquivalentPaths(candidate.rootPath, project.rootPath),
      );
      if (root) root.projects.push(project);
      else roots.push({ rootPath: project.rootPath, projects: [project] });
    }
    await Promise.all(
      roots.map(async ({ rootPath, projects }) => {
        try {
          const rootGit = await readCheckout(rootPath);
          await Promise.all(
            projects.map((project) =>
              this.reconcileProject({
                project,
                siblings: workspacesByProject.get(project.projectId) ?? [],
                currentGit: rootGit,
                readCheckout,
                changes,
              }),
            ),
          );
        } catch (error) {
          this.logger.warn(
            { err: error, rootPath },
            "Skipped workspace reconciliation after Git read failed",
          );
        }
      }),
    );
  }

  private async reconcileProject(input: ProjectReconciliationInput): Promise<void> {
    const { siblings, currentGit, readCheckout, changes } = input;
    const workspaceCheckouts = await Promise.all(
      siblings.map(async (workspace) => {
        const current = await this.workspaceRegistry.get(workspace.workspaceId);
        if (!current || !isStillReconcilable(current, workspace)) return null;
        return { workspace: current, checkout: await readCheckout(current.cwd) };
      }),
    );
    if (!(await this.applyProjectCheckout(input.project, currentGit, changes))) return;
    await Promise.all(
      workspaceCheckouts.map(async (entry) => {
        if (!entry) return;
        await this.applyWorkspaceCheckout(entry.workspace, entry.checkout, changes);
      }),
    );
  }

  /** Returns false when the project was archived or re-rooted since it was listed. */
  private async applyProjectCheckout(
    listed: PersistedProjectRecord,
    checkout: ProjectCheckoutLitePayload,
    changes: ReconciliationChange[],
  ): Promise<boolean> {
    const project = await this.projectRegistry.get(listed.projectId);
    if (!project || project.archivedAt || project.rootPath !== listed.rootPath) return false;
    const projectUpdates: Partial<Pick<PersistedProjectRecord, "kind" | "projectKey">> = {};
    const mappedKind = deriveProjectKind(checkout);
    const projectKey = deriveProjectKey({
      rootPath: project.rootPath,
      remoteUrl: checkout.remoteUrl,
      worktreeRoot: checkout.worktreeRoot,
      mainRepoRoot: checkout.mainRepoRoot,
      serverId: this.serverId,
    });

    if (project.kind !== mappedKind) {
      projectUpdates.kind = mappedKind;
    }
    if (project.projectKey !== projectKey) {
      projectUpdates.projectKey = projectKey;
    }

    if (Object.keys(projectUpdates).length > 0) {
      const timestamp = new Date().toISOString();
      let applied = false;
      await this.projectRegistry.update(project.projectId, (current) => {
        if (current.archivedAt || current.rootPath !== project.rootPath) return current;
        applied = true;
        return { ...current, ...projectUpdates, updatedAt: timestamp };
      });
      if (applied)
        changes.push({
          kind: "project_updated",
          projectId: project.projectId,
          directory: project.rootPath,
          fields: projectUpdates,
        });
    }
    return true;
  }

  private async applyWorkspaceCheckout(
    workspace: PersistedWorkspaceRecord,
    checkout: ProjectCheckoutLitePayload,
    changes: ReconciliationChange[],
  ): Promise<void> {
    const timestamp = new Date().toISOString();
    if (!reconcileWorkspacePlacement({ workspace, checkout, updatedAt: timestamp })) return;
    let fields: Partial<MutableWorkspacePlacement> | null = null;
    await this.workspaceRegistry.update(workspace.workspaceId, (current) => {
      // Archive removes a worktree only after archiving its record, so a read
      // that raced the archive may have seen the directory mid-deletion.
      if (!isStillReconcilable(current, workspace)) return current;
      const update = reconcileWorkspacePlacement({
        workspace: current,
        checkout,
        updatedAt: timestamp,
      });
      if (!update) return current;
      fields = update.fields;
      return { ...current, ...fields, updatedAt: timestamp };
    });
    if (!fields) return;
    changes.push({
      kind: "workspace_updated",
      workspaceId: workspace.workspaceId,
      directory: workspace.cwd,
      fields,
    });
  }

  /** Applies already-computed Git snapshots to matching placements; runs no Git command. */
  private async applySnapshots(
    snapshots: WorkspaceGitRuntimeSnapshot[],
    changes: ReconciliationChange[],
  ): Promise<void> {
    const [projects, workspaces] = await Promise.all([
      this.projectRegistry.list(),
      this.workspaceRegistry.listActive(),
    ]);
    const activeProjects = projects.filter((project) => !project.archivedAt);
    const activeProjectIds = new Set(activeProjects.map((project) => project.projectId));
    await mapBounded(snapshots, async (snapshot) => {
      if ((await this.inspectDirectory(snapshot.cwd)) !== "directory") return;
      const checkout = checkoutLiteFromGitSnapshot(snapshot.cwd, snapshot.git);
      const matchesCwd = createPathEquivalenceMatcher(snapshot.cwd);
      for (const project of activeProjects) {
        if (matchesCwd(project.rootPath)) {
          await this.applyProjectCheckout(project, checkout, changes);
        }
      }
      for (const workspace of workspaces) {
        if (
          !workspace.archivedAt &&
          activeProjectIds.has(workspace.projectId) &&
          matchesCwd(workspace.cwd)
        ) {
          const current = await this.workspaceRegistry.get(workspace.workspaceId);
          if (!current || !isStillReconcilable(current, workspace)) continue;
          await this.applyWorkspaceCheckout(current, checkout, changes);
        }
      }
    });
  }

  private async syncProjectRootWatches(): Promise<void> {
    if (this.disposed) return;
    const projects = await this.projectRegistry.list();
    if (this.disposed) return;
    const activeProjects = projects.filter((project) => !project.archivedAt);

    for (let index = this.watchers.length - 1; index >= 0; index -= 1) {
      const target = this.watchers[index]!;
      const stillActive = activeProjects.some((project) =>
        areEquivalentPaths(project.rootPath, target.rootPath),
      );
      if (stillActive) continue;
      target.watcher.close();
      this.watchers.splice(index, 1);
    }

    for (const project of activeProjects) {
      const alreadyWatching = this.watchers.some((target) =>
        areEquivalentPaths(target.rootPath, project.rootPath),
      );
      if (alreadyWatching) continue;
      try {
        let watcher: ProjectRootWatcher;
        watcher = this.watchProjectRoot(
          project.rootPath,
          { recursive: false },
          (_event, filename) => {
            if (filename === null || filename.toString() === ".git") {
              this.scheduleRootReconciliation(project.rootPath);
            }
          },
          (error) => {
            watcher.close();
            const index = this.watchers.findIndex((target) => target.watcher === watcher);
            if (index >= 0) this.watchers.splice(index, 1);
            this.logger.warn(
              { err: error, rootPath: project.rootPath },
              "Project root watch failed",
            );
          },
        );
        this.watchers.push({ rootPath: project.rootPath, watcher });
      } catch (error) {
        // The directory sweep reinstalls watches for roots that are temporarily
        // missing or unwatchable, and reconciles them when they return.
        this.logger.debug(
          { err: error, rootPath: project.rootPath },
          "Project root is not watchable yet",
        );
      }
    }
  }

  private scheduleRootReconciliation(rootPath: string): void {
    if (this.disposed || this.rootChangeTimers.has(rootPath)) return;
    this.rootChangeTimers.set(
      rootPath,
      this.clock.setTimeout(() => {
        this.rootChangeTimers.delete(rootPath);
        return this.requestPass({ roots: [rootPath] });
      }, this.debounceMs),
    );
  }

  private observeSnapshot(snapshot: WorkspaceGitRuntimeSnapshot): void {
    if (this.disposed) return;
    const pendingIndex = this.pendingSnapshots.findIndex((pending) =>
      areEquivalentPaths(pending.cwd, snapshot.cwd),
    );
    // A cwd that stopped being Git drops its stale pending snapshot. Project roots
    // that leave Git converge through their root `.git` watch; workspaces at boot.
    if (!snapshot.git.isGit) {
      if (pendingIndex >= 0) this.pendingSnapshots.splice(pendingIndex, 1);
      return;
    }
    if (pendingIndex >= 0) this.pendingSnapshots[pendingIndex] = snapshot;
    else this.pendingSnapshots.push(snapshot);
    if (this.snapshotTimer) return;
    this.snapshotTimer = this.clock.setTimeout(() => {
      this.snapshotTimer = null;
      // Every pending snapshot may have been dropped by a later non-Git one.
      if (this.pendingSnapshots.length === 0) return;
      return this.requestPass({ snapshots: this.pendingSnapshots.splice(0) });
    }, this.debounceMs);
  }

  /**
   * Starts a pass, or merges the request into the pass queued behind the running
   * one. Resolves when the passes this call started have drained; a merged
   * request resolves immediately.
   */
  private requestPass(request: ReconciliationRequest): Promise<void> {
    if (this.disposed) return Promise.resolve();
    this.queuedPass = mergeReconciliationRequest(this.queuedPass, request);
    if (this.activePass) return Promise.resolve();
    this.activePass = this.drainPasses().finally(() => {
      this.activePass = null;
    });
    return this.activePass;
  }

  private async drainPasses(): Promise<void> {
    while (this.queuedPass && !this.disposed) {
      const pass = this.queuedPass;
      this.queuedPass = null;
      await this.runPass(pass);
    }
  }

  private async runPass(pass: QueuedReconciliation): Promise<void> {
    try {
      await this.syncProjectRootWatches();
      const result = await this.collectChanges(async (changes) => {
        // A full pass reads fresh Git facts for everything the other work covers.
        if (pass.full) return this.reconcileEverything(changes);
        if (pass.sweep) await this.sweepDirectories(changes);
        if (pass.roots.length > 0) {
          const matchers = pass.roots.map((root) => createPathEquivalenceMatcher(root));
          await this.reconcileGitMetadataForMatchingProjects(
            (project) => matchers.some((matches) => matches(project.rootPath)),
            changes,
          );
        }
        if (pass.snapshots.length > 0) await this.applySnapshots(pass.snapshots, changes);
      });
      const workspaceIds = new Set<string>();
      const projectIds = new Set<string>();
      for (const change of result.changesApplied) {
        if (change.kind === "workspace_updated" || change.kind === "workspace_archived") {
          workspaceIds.add(change.workspaceId);
        }
        if (change.kind === "project_updated") projectIds.add(change.projectId);
      }
      if (projectIds.size > 0) {
        const workspaces = await this.workspaceRegistry.listActive();
        for (const workspaceId of workspaceIdsForProjects(workspaces, projectIds)) {
          workspaceIds.add(workspaceId);
        }
      }
      if (!this.disposed && workspaceIds.size > 0) {
        await this.onWorkspacesChanged?.(Array.from(workspaceIds));
      }
    } catch (error) {
      if (!this.disposed) {
        this.logger.warn({ err: error }, "Workspace reconciliation failed");
      }
    }
  }

  private async readCheckout(cwd: string): Promise<ProjectCheckoutLitePayload> {
    if (!this.workspaceGitService) {
      return {
        cwd,
        isGit: false as const,
        currentBranch: null,
        remoteUrl: null,
        worktreeRoot: null,
        isPaseoOwnedWorktree: false as const,
        mainRepoRoot: null,
      };
    }
    // Reconciliation converges in the background; it must not queue ahead of
    // Git work a user is waiting for.
    return this.workspaceGitService.getCheckout(cwd, { priority: "background" });
  }

  private wakeInspectionWaiters(): void {
    for (const wake of this.inspectionWaiters) wake();
    this.inspectionWaiters.clear();
  }

  private async inspectDirectory(targetPath: string): Promise<DirectoryState> {
    // A healthy in-flight inspection owns capacity temporarily. Wait for it;
    // only unresolved operations that have all timed out justify skipping paths.
    while (
      !this.disposed &&
      !this.pendingInspections.has(targetPath) &&
      this.pendingInspections.size >= INSPECTION_CONCURRENCY
    ) {
      if (this.timedOutPaths.size === INSPECTION_CONCURRENCY) return "unreadable";
      await new Promise<void>((resolve) => this.inspectionWaiters.add(resolve));
    }
    if (this.disposed) return "unreadable";
    let pending = this.pendingInspections.get(targetPath);
    if (!pending) {
      pending = Promise.resolve()
        .then(() => this.directoryInspection(targetPath))
        .catch((error) => {
          if (isMissingPathError(error)) return "missing" as const;
          this.logger.warn(
            { err: error, targetPath },
            "Skipped workspace reconciliation after directory inspection failed",
          );
          return "unreadable" as const;
        })
        .finally(() => {
          this.pendingInspections.delete(targetPath);
          this.timedOutPaths.delete(targetPath);
          this.wakeInspectionWaiters();
          if (this.inspectionSaturated && this.timedOutPaths.size === 0) {
            this.inspectionSaturated = false;
            this.logger.info(
              {},
              "Timed-out workspace directory inspections drained; reconciliation capacity restored",
            );
          }
        });
      this.pendingInspections.set(targetPath, pending);
    }
    let timer: ReturnType<typeof setTimeout> | undefined;
    try {
      return await Promise.race([
        pending,
        new Promise<DirectoryState>((resolve) => {
          timer = setTimeout(() => {
            this.timedOutPaths.add(targetPath);
            this.wakeInspectionWaiters();
            if (!this.inspectionSaturated && this.timedOutPaths.size === INSPECTION_CONCURRENCY) {
              this.inspectionSaturated = true;
              this.logger.warn(
                { paths: [...this.timedOutPaths] },
                "Workspace directory inspection saturated; preserving uninspected workspaces",
              );
            }
            this.logger.warn(
              { targetPath },
              "Skipped workspace reconciliation after directory inspection timed out",
            );
            resolve("unreadable");
          }, this.inspectionTimeoutMs);
        }),
      ]);
    } finally {
      clearTimeout(timer);
    }
  }
}

function mergeReconciliationRequest(
  queued: QueuedReconciliation | null,
  request: ReconciliationRequest,
): QueuedReconciliation {
  const merged = queued ?? { full: false, sweep: false, roots: [], snapshots: [] };
  merged.full ||= request.full ?? false;
  merged.sweep ||= request.sweep ?? false;
  for (const root of request.roots ?? []) {
    if (!merged.roots.some((queuedRoot) => areEquivalentPaths(queuedRoot, root))) {
      merged.roots.push(root);
    }
  }
  for (const snapshot of request.snapshots ?? []) {
    const index = merged.snapshots.findIndex((queuedSnapshot) =>
      areEquivalentPaths(queuedSnapshot.cwd, snapshot.cwd),
    );
    if (index >= 0) merged.snapshots[index] = snapshot;
    else merged.snapshots.push(snapshot);
  }
  return merged;
}

function isMissingPathError(error: unknown): boolean {
  if (typeof error !== "object" || error === null || !("code" in error)) return false;
  return error.code === "ENOENT" || error.code === "ENOTDIR";
}

// Two workers bound admission; yielding also bounds passes whose adapters settle
// immediately (including unavailable paths after both IO slots time out).
async function mapBounded<T, R>(items: T[], visit: (item: T) => Promise<R>): Promise<R[]> {
  const results: R[] = [];
  let next = 0;
  await Promise.all(
    Array.from({ length: Math.min(INSPECTION_CONCURRENCY, items.length) }, async () => {
      let count = 0;
      while (next < items.length) {
        const index = next++;
        results[index] = await visit(items[index]!);
        if (++count % 32 === 0) await yieldToLoop();
      }
    }),
  );
  return results;
}

/** An archived record keeps the placement its restore depends on. */
function isStillReconcilable(
  current: PersistedWorkspaceRecord,
  scanned: PersistedWorkspaceRecord,
): boolean {
  return (
    !current.archivedAt && current.cwd === scanned.cwd && current.projectId === scanned.projectId
  );
}
