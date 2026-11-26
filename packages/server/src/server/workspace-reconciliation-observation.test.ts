import { mkdirSync, mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import type { ProjectCheckoutLitePayload } from "@getpaseo/protocol/messages";
import { afterEach, describe, expect, test } from "vitest";

import { createTestLogger } from "../test-utils/test-logger.js";
import { areEquivalentPaths } from "../utils/path.js";
import { deriveProjectKey } from "./project-key.js";
import {
  createPersistedProjectRecord,
  createPersistedWorkspaceRecord,
  FileBackedProjectRegistry,
  FileBackedWorkspaceRegistry,
  type PersistedWorkspaceRecord,
} from "./workspace-registry.js";
import {
  type ProjectRootWatch,
  type ProjectUpdate,
  type ReconciliationClock,
  type ReconciliationTimer,
  WorkspaceReconciliationService,
} from "./workspace-reconciliation-service.js";
import type {
  WorkspaceGitRuntimeSnapshot,
  WorkspaceGitSnapshotUpdatedListener,
} from "./workspace-git-service.js";
import { createNoGitWorkspaceRuntimeSnapshot } from "./test-utils/workspace-git-service-stub.js";

const TIMESTAMP = "2026-07-15T00:00:00.000Z";
const DEBOUNCE_MS = 10;
const SWEEP_INTERVAL_MS = 50;
const cleanupPaths: string[] = [];

afterEach(() => {
  for (const target of cleanupPaths.splice(0)) rmSync(target, { recursive: true, force: true });
});

interface ProjectSpec {
  id: string;
  root: string;
  workspaces?: Array<{ id: string; cwd: string }>;
  archived?: boolean;
}

interface Gate {
  started: Promise<void>;
  release(): void;
}

function createGate(): Gate & { arrive(): Promise<void> } {
  let markStarted!: () => void;
  let release!: () => void;
  const started = new Promise<void>((resolve) => (markStarted = resolve));
  const released = new Promise<void>((resolve) => (release = resolve));
  return { started, release, arrive: async () => (markStarted(), released) };
}

class ObservedProjectRegistry extends FileBackedProjectRegistry {
  private nextRead: ReturnType<typeof createGate> | null = null;

  holdNextRead(): Gate {
    return (this.nextRead = createGate());
  }

  override async list() {
    if (this.nextRead) {
      const pending = this.nextRead;
      this.nextRead = null;
      await pending.arrive();
    }
    return super.list();
  }
}

class ObservedWorkspaceRegistry extends FileBackedWorkspaceRegistry {
  private nextRead: ReturnType<typeof createGate> | null = null;
  private nextError: Error | null = null;

  holdNextRead(): Gate {
    return (this.nextRead = createGate());
  }

  failNextRead(error: Error): void {
    this.nextError = error;
  }

  override async listActive() {
    if (this.nextRead) {
      const pending = this.nextRead;
      this.nextRead = null;
      await pending.arrive();
    }
    if (this.nextError) {
      const error = this.nextError;
      this.nextError = null;
      throw error;
    }
    return super.listActive();
  }
}

interface TestTimer extends ReconciliationTimer {
  callback: () => void | Promise<void>;
  dueAt: number;
  intervalMs: number | null;
}

class TestClock implements ReconciliationClock {
  private now = 0;
  private readonly timers = new Set<TestTimer>();

  get pendingCount(): number {
    return this.timers.size;
  }

  setTimeout(callback: () => void | Promise<void>, delayMs: number): TestTimer {
    return this.add(callback, delayMs, null);
  }

  clearTimeout(timer: TestTimer): void {
    this.timers.delete(timer);
  }

  setInterval(callback: () => void | Promise<void>, delayMs: number): TestTimer {
    return this.add(callback, delayMs, delayMs);
  }

  clearInterval(timer: TestTimer): void {
    this.timers.delete(timer);
  }

  async advanceBy(elapsedMs: number): Promise<void> {
    const target = this.now + elapsedMs;
    for (;;) {
      const next = [...this.timers]
        .filter((timer) => timer.dueAt <= target)
        .sort((left, right) => left.dueAt - right.dueAt)[0];
      if (!next) break;
      this.now = next.dueAt;
      if (next.intervalMs === null) this.timers.delete(next);
      else next.dueAt += next.intervalMs;
      await next.callback();
    }
    this.now = target;
  }

  private add(
    callback: () => void | Promise<void>,
    delayMs: number,
    intervalMs: number | null,
  ): TestTimer {
    const timer = { callback, dueAt: this.now + delayMs, intervalMs, unref: () => undefined };
    this.timers.add(timer);
    return timer;
  }
}

interface RootWatch {
  rootPath: string;
  onChange: (event: string, filename: string | Buffer | null) => void;
  onError: (error: Error) => void;
  closed: boolean;
}

/** One public behavioral seam for the complete observed-placement lifecycle. */
class ObservedPlacements {
  private readonly home = mkdtempSync(path.join(tmpdir(), "observed-placement-"));
  private readonly projects: ObservedProjectRegistry;
  private readonly workspaces: ObservedWorkspaceRegistry;
  private readonly clock = new TestClock();
  private readonly watches: RootWatch[] = [];
  private readonly checkoutByCwd = new Map<string, ProjectCheckoutLitePayload>();
  private readonly rootByProjectId = new Map<string, string>();
  private readonly failedWatchRoots = new Set<string>();
  private readonly projectEvents: ProjectUpdate[] = [];
  private readonly workspaceEvents: string[][] = [];
  private readonly workspaceEventWaiters: Array<() => void> = [];
  private readonly lifecycleEvents: string[] = [];
  private readonly service: WorkspaceReconciliationService;
  private started = false;
  private readonly checkoutReadCwds: string[] = [];
  private readonly snapshotListeners = new Set<WorkspaceGitSnapshotUpdatedListener>();

  constructor(private readonly specs: ProjectSpec[]) {
    cleanupPaths.push(this.home);
    const logger = createTestLogger();
    this.projects = new ObservedProjectRegistry(path.join(this.home, "projects.json"), logger);
    this.workspaces = new ObservedWorkspaceRegistry(
      path.join(this.home, "workspaces.json"),
      logger,
    );
    const watchProjectRoot: ProjectRootWatch = (rootPath, _options, onChange, onError) => {
      if (this.failedWatchRoots.delete(rootPath)) throw new Error("root unavailable");
      const watch = { rootPath, onChange, onError, closed: false };
      this.watches.push(watch);
      this.lifecycleEvents.push(`watch installed:${path.relative(this.home, rootPath)}`);
      return { close: () => (watch.closed = true) };
    };
    this.service = new WorkspaceReconciliationService({
      projectRegistry: this.projects,
      workspaceRegistry: this.workspaces,
      workspaceGitService: {
        getCheckout: async (cwd) => this.readCheckout(cwd),
        onSnapshotUpdated: (listener) => {
          this.snapshotListeners.add(listener);
          return {
            unsubscribe: () => {
              this.snapshotListeners.delete(listener);
            },
          };
        },
      },
      logger,
      watchProjectRoot,
      clock: this.clock,
      debounceMs: DEBOUNCE_MS,
      directorySweepIntervalMs: SWEEP_INTERVAL_MS,
      onProjectUpdate: (update) => {
        this.projectEvents.push(update);
        this.lifecycleEvents.push(
          update.kind === "upsert"
            ? `project published:upsert:${update.project.projectId}`
            : `project published:remove:${update.projectId}`,
        );
      },
      onWorkspacesChanged: async (workspaceIds) => {
        this.workspaceEvents.push(workspaceIds);
        this.workspaceEventWaiters.shift()?.();
      },
    });
  }

  async start(): Promise<void> {
    if (!this.started) {
      for (const spec of this.specs) await this.seed(spec);
      this.started = true;
    }
    await this.service.start();
  }

  async add(spec: ProjectSpec): Promise<void> {
    await this.seed(spec);
    this.lifecycleEvents.push(`registry mutation resolved:${spec.id}`);
  }

  async archive(projectId: string): Promise<void> {
    await this.projects.archive(projectId, TIMESTAMP);
  }

  async remove(projectId: string): Promise<void> {
    await this.projects.remove(projectId);
  }

  failNextWatch(root: string): void {
    this.failedWatchRoots.add(this.absolute(root));
  }

  watcherFailed(root: string): void {
    this.activeWatch(root)?.onError(new Error("watch failed"));
  }

  change(root: string, filename: string | null): void {
    this.activeWatch(root)?.onChange("rename", filename);
  }

  makeProjectGit(projectId: string, branch = "main"): void {
    const rootPath = this.rootByProjectId.get(projectId);
    if (!rootPath) throw new Error(`Unknown project: ${projectId}`);
    this.checkoutByCwd.set(rootPath, {
      cwd: rootPath,
      isGit: true,
      currentBranch: branch,
      remoteUrl: null,
      worktreeRoot: rootPath,
      isPaseoOwnedWorktree: false,
      mainRepoRoot: null,
    });
  }

  failNextReconciliation(error: Error): void {
    this.workspaces.failNextRead(error);
  }

  holdNextRegistryRead(): Gate {
    return this.projects.holdNextRead();
  }

  holdNextReconciliation(): Gate {
    return this.workspaces.holdNextRead();
  }

  async advanceBy(elapsedMs: number): Promise<void> {
    await this.clock.advanceBy(elapsedMs);
  }

  dispose(): void {
    this.service.dispose();
  }

  watchedRoots(): string[] {
    return this.watches
      .filter((watch) => !watch.closed)
      .map((watch) => path.relative(this.home, watch.rootPath));
  }

  closedRoots(): string[] {
    return this.watches
      .filter((watch) => watch.closed)
      .map((watch) => path.relative(this.home, watch.rootPath));
  }

  async placement(workspaceId: string): Promise<PersistedWorkspaceRecord | null> {
    return this.workspaces.get(workspaceId);
  }

  async deleteWorkspaceDirectory(workspaceId: string): Promise<void> {
    const workspace = await this.workspaces.get(workspaceId);
    if (!workspace) throw new Error(`Unknown workspace: ${workspaceId}`);
    rmSync(workspace.cwd, { recursive: true, force: true });
  }

  removeDirectory(relative: string): void {
    rmSync(this.absolute(relative), { recursive: true, force: true });
  }

  createDirectory(relative: string): void {
    mkdirSync(this.absolute(relative), { recursive: true });
  }

  /** Publishes a snapshot the way WorkspaceGitService does after its own refresh. */
  publishSnapshot(
    relativeCwd: string,
    git: { isGit: boolean; currentBranch: string | null },
  ): void {
    const cwd = this.absolute(relativeCwd);
    const base = createNoGitWorkspaceRuntimeSnapshot(cwd);
    const snapshot: WorkspaceGitRuntimeSnapshot = {
      ...base,
      git: {
        ...base.git,
        isGit: git.isGit,
        currentBranch: git.currentBranch,
        repoRoot: git.isGit ? cwd : null,
      },
    };
    for (const listener of this.snapshotListeners) listener(snapshot);
  }

  get projectUpdates(): ProjectUpdate[] {
    return [...this.projectEvents];
  }

  get workspaceBatches(): string[][] {
    return this.workspaceEvents.map((batch) => [...batch]);
  }

  waitForWorkspaceBatch(): Promise<void> {
    return new Promise((resolve) => this.workspaceEventWaiters.push(resolve));
  }

  get lifecycle(): string[] {
    return [...this.lifecycleEvents];
  }

  get gitReads(): number {
    return this.checkoutReadCwds.length;
  }

  /** Every checkout read so far, relative to the fixture home, in read order. */
  get gitReadPaths(): string[] {
    return [...this.checkoutReadCwds];
  }

  get snapshotSubscribers(): number {
    return this.snapshotListeners.size;
  }

  get pendingTimers(): number {
    return this.clock.pendingCount;
  }

  private async seed(spec: ProjectSpec): Promise<void> {
    const rootPath = this.absolute(spec.root);
    mkdirSync(rootPath, { recursive: true });
    this.rootByProjectId.set(spec.id, rootPath);
    await this.projects.upsert(
      createPersistedProjectRecord({
        projectId: spec.id,
        rootPath,
        kind: "non_git",
        // Seeded records already carry the key reconciliation derives, so a fixture's
        // first pass reports only what its test is about.
        projectKey: deriveProjectKey({
          rootPath,
          remoteUrl: null,
          worktreeRoot: null,
          mainRepoRoot: null,
        }),
        displayName: spec.id,
        createdAt: TIMESTAMP,
        updatedAt: TIMESTAMP,
        archivedAt: spec.archived ? TIMESTAMP : null,
      }),
    );
    for (const workspace of spec.workspaces ?? []) {
      const cwd = this.absolute(workspace.cwd);
      mkdirSync(cwd, { recursive: true });
      await this.workspaces.upsert(
        createPersistedWorkspaceRecord({
          workspaceId: workspace.id,
          projectId: spec.id,
          cwd,
          kind: "directory",
          displayName: `Durable ${workspace.id}`,
          createdAt: TIMESTAMP,
          updatedAt: TIMESTAMP,
        }),
      );
    }
  }

  private async readCheckout(cwd: string): Promise<ProjectCheckoutLitePayload> {
    this.checkoutReadCwds.push(path.relative(this.home, cwd));
    const configured = [...this.checkoutByCwd.entries()].find(([root]) =>
      areEquivalentPaths(root, cwd),
    )?.[1];
    return (
      configured ?? {
        cwd,
        isGit: false,
        currentBranch: null,
        remoteUrl: null,
        worktreeRoot: null,
        isPaseoOwnedWorktree: false,
        mainRepoRoot: null,
      }
    );
  }

  private activeWatch(root: string): RootWatch | undefined {
    const target = this.absolute(root);
    return this.watches.find(
      (watch) => !watch.closed && areEquivalentPaths(watch.rootPath, target),
    );
  }

  private absolute(relative: string): string {
    return path.join(this.home, relative);
  }
}

describe("observed workspace placement", () => {
  test("installs and publishes a new project before add resolves without Git feedback", async () => {
    const observed = new ObservedPlacements([]);
    await observed.start();

    await observed.add({ id: "project-new", root: "new" });
    await observed.advanceBy(DEBOUNCE_MS);

    expect(observed.watchedRoots()).toEqual(["new"]);
    expect(observed.projectUpdates).toEqual([
      { kind: "upsert", project: expect.objectContaining({ projectId: "project-new" }) },
    ]);
    expect(observed.lifecycle).toEqual([
      "watch installed:new",
      "project published:upsert:project-new",
      "registry mutation resolved:project-new",
    ]);
    expect(observed.gitReads).toBe(0);
    observed.dispose();
  });

  test("deduplicates active root watches and tears them down on archive and remove", async () => {
    const observed = new ObservedPlacements([
      { id: "project-one", root: "repo" },
      { id: "project-duplicate", root: "repo" },
      { id: "project-remove", root: "other" },
      { id: "project-archived", root: "archived", archived: true },
    ]);

    await observed.start();
    await observed.start();
    expect(observed.watchedRoots()).toEqual(["repo", "other"]);

    await observed.archive("project-one");
    expect(observed.watchedRoots()).toEqual(["repo", "other"]);
    await observed.remove("project-duplicate");
    await observed.remove("project-remove");

    expect(observed.watchedRoots()).toEqual([]);
    expect(observed.closedRoots()).toEqual(["repo", "other"]);
    expect(observed.projectUpdates).toEqual([
      { kind: "remove", projectId: "project-one" },
      { kind: "remove", projectId: "project-duplicate" },
      { kind: "remove", projectId: "project-remove" },
    ]);
    observed.dispose();
  });

  test("filters unrelated files and coalesces Git change bursts", async () => {
    const observed = new ObservedPlacements([{ id: "project-one", root: "repo" }]);
    await observed.start();

    observed.change("repo", "README.md");
    await observed.advanceBy(DEBOUNCE_MS);
    expect(observed.gitReads).toBe(0);

    observed.change("repo", ".git");
    observed.change("repo", ".git");
    observed.change("repo", null);
    await observed.advanceBy(DEBOUNCE_MS);
    expect(observed.gitReads).toBe(1);
    observed.dispose();
  });

  test("a root Git event reads checkouts only for that project's root and workspaces", async () => {
    const observed = new ObservedPlacements([
      {
        id: "project-a",
        root: "a",
        workspaces: [
          { id: "workspace-a-one", cwd: "a/one" },
          { id: "workspace-a-two", cwd: "a/two" },
        ],
      },
      {
        id: "project-b",
        root: "b",
        workspaces: [{ id: "workspace-b-one", cwd: "b/one" }],
      },
    ]);
    await observed.start();

    observed.change("a", ".git");
    await observed.advanceBy(DEBOUNCE_MS);

    expect(observed.gitReadPaths.sort()).toEqual([
      "a",
      path.join("a", "one"),
      path.join("a", "two"),
    ]);
    observed.dispose();
  });

  test("a workspace snapshot refreshes that workspace's placement without reading Git", async () => {
    const observed = new ObservedPlacements([
      {
        id: "project-one",
        root: "repo",
        workspaces: [
          { id: "workspace-feature", cwd: "repo/feature" },
          { id: "workspace-other", cwd: "repo/other" },
        ],
      },
    ]);
    await observed.start();

    observed.publishSnapshot("repo/feature", { isGit: true, currentBranch: "feature/one" });
    observed.publishSnapshot("repo/feature", { isGit: true, currentBranch: "feature/two" });
    await observed.advanceBy(DEBOUNCE_MS);

    expect(await observed.placement("workspace-feature")).toMatchObject({
      kind: "local_checkout",
      branch: "feature/two",
      displayName: "Durable workspace-feature",
    });
    expect(await observed.placement("workspace-other")).toMatchObject({
      kind: "directory",
      branch: null,
    });
    expect(observed.workspaceBatches).toEqual([["workspace-feature"]]);
    expect(observed.projectUpdates).toEqual([]);
    expect(observed.gitReads).toBe(0);
    observed.dispose();
  });

  test("ignores snapshots of directories that are not Git checkouts", async () => {
    const observed = new ObservedPlacements([
      {
        id: "project-one",
        root: "repo",
        workspaces: [{ id: "workspace-one", cwd: "repo/feature" }],
      },
    ]);
    await observed.start();
    const before = await observed.placement("workspace-one");

    observed.publishSnapshot("repo/feature", { isGit: false, currentBranch: null });
    await observed.advanceBy(DEBOUNCE_MS);
    // A non-Git snapshot also drops a pending Git snapshot of the same directory.
    observed.publishSnapshot("repo/feature", { isGit: true, currentBranch: "stale" });
    observed.publishSnapshot("repo/feature", { isGit: false, currentBranch: null });
    await observed.advanceBy(DEBOUNCE_MS);

    expect(await observed.placement("workspace-one")).toEqual(before);
    expect(observed.workspaceBatches).toEqual([]);
    expect(observed.gitReads).toBe(0);
    observed.dispose();
  });

  test("disposal unsubscribes from workspace snapshots", async () => {
    const observed = new ObservedPlacements([
      {
        id: "project-one",
        root: "repo",
        workspaces: [{ id: "workspace-one", cwd: "repo/feature" }],
      },
    ]);
    await observed.start();
    expect(observed.snapshotSubscribers).toBe(1);
    observed.publishSnapshot("repo/feature", { isGit: true, currentBranch: "pending" });

    observed.dispose();
    await observed.advanceBy(DEBOUNCE_MS);

    expect(observed.snapshotSubscribers).toBe(0);
    expect(observed.pendingTimers).toBe(0);
    expect((await observed.placement("workspace-one"))?.branch).toBeNull();
  });

  test("recovers errored and temporarily unavailable watchers on the periodic sweep", async () => {
    const observed = new ObservedPlacements([
      { id: "project-errored", root: "errored" },
      { id: "project-unavailable", root: "unavailable" },
    ]);
    observed.failNextWatch("unavailable");
    await observed.start();
    expect(observed.watchedRoots()).toEqual(["errored"]);

    observed.watcherFailed("errored");
    expect(observed.watchedRoots()).toEqual([]);
    await observed.advanceBy(SWEEP_INTERVAL_MS);

    expect(observed.watchedRoots()).toEqual(["errored", "unavailable"]);
    expect(observed.closedRoots()).toEqual(["errored"]);
    observed.dispose();
  });

  test("sweeps missing workspace directories without reading Git", async () => {
    const observed = new ObservedPlacements([
      {
        id: "project-one",
        root: "repo",
        workspaces: [
          { id: "workspace-one", cwd: "repo/worktree-one" },
          { id: "workspace-two", cwd: "repo/worktree-two" },
        ],
      },
    ]);
    await observed.start();
    await observed.advanceBy(SWEEP_INTERVAL_MS);
    expect(observed.workspaceBatches).toEqual([]);

    await observed.deleteWorkspaceDirectory("workspace-one");
    await observed.advanceBy(SWEEP_INTERVAL_MS);

    expect((await observed.placement("workspace-one"))?.archivedAt).toEqual(expect.any(String));
    expect((await observed.placement("workspace-two"))?.archivedAt).toBeNull();
    expect(observed.workspaceBatches).toEqual([["workspace-one"]]);
    const archived = await observed.placement("workspace-one");
    await observed.advanceBy(SWEEP_INTERVAL_MS);
    expect(await observed.placement("workspace-one")).toEqual(archived);
    expect(observed.workspaceBatches).toEqual([["workspace-one"]]);
    expect(observed.gitReads).toBe(0);
    observed.dispose();
  });

  test("reconciles only the project whose root came back on the periodic sweep", async () => {
    const observed = new ObservedPlacements([
      {
        id: "project-returning",
        root: "returning",
        workspaces: [{ id: "workspace-returning", cwd: "returning/feature" }],
      },
      {
        id: "project-steady",
        root: "steady",
        workspaces: [{ id: "workspace-steady", cwd: "steady/feature" }],
      },
    ]);
    await observed.start();

    observed.removeDirectory("returning");
    await observed.advanceBy(SWEEP_INTERVAL_MS);
    // An unreachable root withholds archives: its whole location is unavailable.
    expect((await observed.placement("workspace-returning"))?.archivedAt).toBeNull();
    expect(observed.gitReads).toBe(0);

    observed.createDirectory("returning/feature");
    observed.makeProjectGit("project-returning", "main");
    await observed.advanceBy(SWEEP_INTERVAL_MS);

    expect(observed.gitReadPaths.sort()).toEqual(["returning", path.join("returning", "feature")]);
    expect(observed.projectUpdates).toEqual([
      {
        kind: "upsert",
        project: expect.objectContaining({ projectId: "project-returning", kind: "git" }),
      },
    ]);
    expect(observed.workspaceBatches).toEqual([["workspace-returning"]]);

    await observed.advanceBy(SWEEP_INTERVAL_MS);
    expect(observed.gitReads).toBe(2);
    observed.dispose();
  });

  test("preserves a periodic sweep queued behind a root reconciliation", async () => {
    const observed = new ObservedPlacements([
      {
        id: "project-one",
        root: "repo",
        workspaces: [{ id: "workspace-one", cwd: "repo/worktree-one" }],
      },
    ]);
    await observed.start();
    const metadataRead = observed.holdNextReconciliation();
    observed.change("repo", ".git");
    const metadataPass = observed.advanceBy(DEBOUNCE_MS);
    await metadataRead.started;
    await observed.deleteWorkspaceDirectory("workspace-one");
    const workspaceBatch = observed.waitForWorkspaceBatch();

    await observed.advanceBy(SWEEP_INTERVAL_MS);
    metadataRead.release();
    await metadataPass;
    await workspaceBatch;

    expect((await observed.placement("workspace-one"))?.archivedAt).toEqual(expect.any(String));
    expect(observed.workspaceBatches).toEqual([["workspace-one"]]);
    observed.dispose();
  });

  test("contains a failed reconciliation and converges on the next change", async () => {
    const observed = new ObservedPlacements([
      { id: "project-one", root: "repo", workspaces: [{ id: "workspace-one", cwd: "repo" }] },
    ]);
    await observed.start();
    observed.makeProjectGit("project-one", "main");
    observed.failNextReconciliation(new Error("registry unavailable"));

    observed.change("repo", ".git");
    await observed.advanceBy(DEBOUNCE_MS);
    expect((await observed.placement("workspace-one"))?.kind).toBe("directory");

    observed.change("repo", ".git");
    await observed.advanceBy(DEBOUNCE_MS);
    expect(await observed.placement("workspace-one")).toMatchObject({
      kind: "local_checkout",
      branch: "main",
      displayName: "Durable workspace-one",
    });
    observed.dispose();
  });

  test("deduplicates direct placement and project-derived workspace fanout", async () => {
    const observed = new ObservedPlacements([
      {
        id: "project-one",
        root: "repo",
        workspaces: [
          { id: "workspace-one", cwd: "repo" },
          { id: "workspace-two", cwd: "repo/feature" },
        ],
      },
    ]);
    await observed.start();
    observed.makeProjectGit("project-one", "main");

    observed.change("repo", ".git");
    await observed.advanceBy(DEBOUNCE_MS);

    expect(observed.projectUpdates).toHaveLength(1);
    expect(observed.workspaceBatches).toEqual([["workspace-one", "workspace-two"]]);
    expect(new Set(observed.workspaceBatches[0]).size).toBe(2);
    observed.dispose();
  });

  test("disposal suppresses in-flight mutations and reconciliation fanout", async () => {
    const mutation = new ObservedPlacements([{ id: "project-one", root: "repo" }]);
    await mutation.start();
    const registryRead = mutation.holdNextRegistryRead();
    const adding = mutation.add({ id: "project-late", root: "late" });
    await registryRead.started;
    mutation.dispose();
    registryRead.release();
    await adding;
    expect(mutation.projectUpdates).toEqual([]);
    expect(mutation.watchedRoots()).toEqual([]);

    const reconciliation = new ObservedPlacements([
      { id: "project-one", root: "repo", workspaces: [{ id: "workspace-one", cwd: "repo" }] },
    ]);
    await reconciliation.start();
    reconciliation.makeProjectGit("project-one");
    const workspaceRead = reconciliation.holdNextReconciliation();
    reconciliation.change("repo", ".git");
    const advancing = reconciliation.advanceBy(DEBOUNCE_MS);
    await workspaceRead.started;
    reconciliation.dispose();
    workspaceRead.release();
    await advancing;

    expect(reconciliation.workspaceBatches).toEqual([]);
    expect(reconciliation.watchedRoots()).toEqual([]);
    expect(reconciliation.pendingTimers).toBe(0);
  });
});
