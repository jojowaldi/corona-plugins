import {
  type Call,
  type Value,
  fail,
  onCall,
  reply,
  setState
} from 'corona/plugin';
import { notify } from 'corona/notifications';
import { pickFiles } from 'corona/desktop';
import { closePanel, isPanelOpen, openPanel } from 'corona/surface';
import { type Settings, all, get, onChange, set } from 'corona/settings';
import path from 'path';
import process, { type ChildProcess } from 'process';
import type { Context } from 'corona/kit';
import {
  type AudioLevels,
  type ManualRecordingOptions,
  type MultiStreamLayout,
  type RecorderSnapshot,
  applyEvent,
  buildAutoFollowCommand,
  buildGetSnapshotCommand,
  buildLevelMeterCommand,
  buildManualCommand,
  createTargetSync,
  formatClock,
  formatMultiStreamLayout,
  hasCapability,
  initialSnapshot,
  isMultiStreamLayout,
  mergeAudioLevels,
  normalizeAllowlist,
  normalizeNodeState,
  parseEvent,
  reconcileAutoFollow,
  reconcileManual,
  sameStringList,
  spoolOutOfSync,
  toggleAutoFollowAllowlist,
  toggleManualTarget,
  tuningArgs
} from './protocol.ts';
import { isObject, recentTracks } from './state.ts';

type Args = Record<string, Value>;

function isSettingKey(key: Value): key is keyof Settings {
  return typeof key === 'string' && Object.hasOwn(all(), key);
}

/** A value of the current value's type; select options are checked by `set` */
function isSettingValue(
  key: keyof Settings,
  value: Value
): value is Settings[keyof Settings] {
  return typeof get(key) === typeof value;
}

const LOCAL_ONLY_SETTINGS = new Set<keyof Settings>([
  'attachToService',
  'autoStart',
  'enrichRecheckDays',
  'hideWhenIdle',
  'notifyOnSave'
]);

let current: RecorderSnapshot = initialSnapshot();
let child: ChildProcess | null = null;
let childIsAttach = false;
let attachedToService = false;
let enrichChild: ChildProcess | null = null;
let restartRequested = false;
// The recorder keeps its bitrate in its own config; the first snapshot of each embedded run is checked against the setting
let bitrateSynced = false;
let pendingManualTargets: string[] | null = null;
let pendingManualLayout: MultiStreamLayout | null = null;
let pendingAutoFollowEnabled: boolean | null = null;
let pendingAutoFollowAllowlist: string[] | null = null;
let confirmedAutoFollowEnabled = false;
let confirmedAutoFollowAllowlist: string[] = [];
let wakeRunner: () => void = () => {};
// Level meter: wanted while the panel is open; `levelMeterOn` is what this run's daemon was told
const LEVEL_METER_INTERVAL_MS = 80;
let levelMeterWanted = false;
let levelMeterOn = false;
let levels: AudioLevels | null = null;
// The daemon answers `split_recording` without a request id: any `error` while one is pending is its failure
// Shortcut: no timeout (long ffmpeg splits are queued daemon-side); a dropped reply blocks Split until the next error or restart
let pendingSplit: string | null = null;

function setPendingSplit(filePath: string | null): void {
  pendingSplit = filePath;
  setState('splitting', filePath);
}

function setLevels(next: AudioLevels | null): void {
  levels = next;
  setState('levels', next);
}

function isCommandReady(): boolean {
  return child !== null && (!childIsAttach || attachedToService);
}

/** Tells the daemon to start/stop `audio_levels` when wanted and supported. */
function syncLevelMeter(): void {
  const on = levelMeterWanted && hasCapability(current, 'level_meter');
  if (on === levelMeterOn || !isCommandReady()) {
    return;
  }
  levelMeterOn = on;
  if (!on) {
    setLevels(null);
  }
  void sendCommand(
    buildLevelMeterCommand(on, on ? LEVEL_METER_INTERVAL_MS : undefined)
  ).catch((error: unknown) => {
    // Retry on the next snapshot instead of trusting a write that failed
    if (levelMeterOn === on) {
      levelMeterOn = !on;
    }
    console.warn(`pipewire-recorder: applying level meter: ${message(error)}`);
  });
}

function resetPendingManual(): void {
  pendingManualTargets = null;
  pendingManualLayout = null;
}

function resetPendingAutoFollow(): void {
  pendingAutoFollowEnabled = null;
  pendingAutoFollowAllowlist = null;
}

const targetSync = createTargetSync({
  getDaemonTarget: () =>
    current.daemon === 'running'
      ? {
          mpris_player: current.mpris_player,
          pipewire_target: current.pipewire_target
        }
      : null,
  getSetting: (key) => get(key),
  isRunning: () => isCommandReady(),
  onError: (error) => {
    console.warn(`pipewire-recorder: applying target: ${message(error)}`);
  },
  send: async (target) => {
    await sendCommand({
      cmd: 'set_target',
      mpris_player: target.mpris_player,
      pipewire_target: target.pipewire_target
    });
  },
  setSetting: (key, value) => {
    set(key, value);
  }
});

async function nextWake(): Promise<void> {
  return new Promise((resolve) => {
    wakeRunner = resolve;
  });
}

function publish(next: RecorderSnapshot): void {
  current = next;
  setState('recorder', current);
}

type EnrichMode = 'default' | 'recheck' | 'force';

function parseEnrichMode(mode: Value): EnrichMode {
  if (mode === 'recheck' || mode === 'force') {
    return mode;
  }
  return 'default';
}

function parseStringList(value: Value): string[] {
  if (!Array.isArray(value)) {
    return [];
  }
  return value
    .filter((item): item is string => typeof item === 'string')
    .map((item) => item.trim())
    .filter((item) => item.length > 0);
}

function parseManualOptions(args: Args): ManualRecordingOptions {
  const opts: ManualRecordingOptions = {};
  const targets = parseStringList(args.targets);
  if (targets.length > 0) {
    opts.targets = targets;
  }
  if (isMultiStreamLayout(args.layout)) {
    opts.layout = args.layout;
  }
  if (typeof args.title === 'string' && args.title.trim().length > 0) {
    opts.title = args.title.trim();
  }
  return opts;
}

function resolveManualOptions(args: Args): ManualRecordingOptions | undefined {
  if (!hasCapability(current, 'multi_stream')) {
    return undefined;
  }
  const parsed = parseManualOptions(args);
  const activeTargets = pendingManualTargets ?? current.manual_targets;
  const activeLayout = pendingManualLayout ?? current.manual_layout;
  const targets =
    parsed.targets && parsed.targets.length > 0
      ? parsed.targets
      : activeTargets.length > 0
        ? activeTargets
        : undefined;
  const layout = parsed.layout ?? (targets ? activeLayout : undefined);
  return {
    ...(layout ? { layout } : {}),
    ...(targets ? { targets } : {}),
    ...(parsed.title ? { title: parsed.title } : {})
  };
}

async function applyManualTargets(
  targets: string[],
  layout?: MultiStreamLayout
): Promise<string> {
  const payload: Record<string, Value> = {
    cmd: 'set_manual_targets',
    targets
  };
  if (layout) {
    payload.layout = layout;
  }
  const prevPendingTargets = pendingManualTargets;
  const prevPendingLayout = pendingManualLayout;
  const prevTargets = current.manual_targets;
  const prevLayout = current.manual_layout;

  const targetsChanged = !sameStringList(targets, prevTargets);
  const layoutChanged = layout !== undefined && layout !== prevLayout;
  if (targetsChanged) {
    pendingManualTargets = targets;
  }
  if (layoutChanged) {
    pendingManualLayout = layout;
  }
  publish({
    ...current,
    ...(layout ? { manual_layout: layout } : {}),
    manual_targets: targets
  });
  try {
    await sendCommand(payload);
  } catch (error) {
    const revertTargets = targetsChanged && pendingManualTargets === targets;
    const revertLayout = layoutChanged && pendingManualLayout === layout;
    if (revertTargets) {
      pendingManualTargets = prevPendingTargets;
    }
    if (revertLayout) {
      pendingManualLayout = prevPendingLayout;
    }
    if (revertTargets || revertLayout) {
      publish({
        ...current,
        ...(revertLayout
          ? { manual_layout: prevPendingLayout ?? prevLayout }
          : {}),
        ...(revertTargets
          ? { manual_targets: prevPendingTargets ?? prevTargets }
          : {})
      });
    }
    throw error;
  }
  if (layout) {
    return `Manual layout: ${formatMultiStreamLayout(layout)}`;
  }
  if (targets.length === 0) {
    return 'Cleared manual capture sources';
  }
  return `Manual sources (${targets.length}): ${targets.join(', ')}`;
}

async function applyAutoFollow(
  enabled: boolean,
  allowlist?: string[]
): Promise<string> {
  const normalizedAllowlist =
    allowlist === undefined ? undefined : normalizeAllowlist(allowlist);
  const payload = buildAutoFollowCommand(enabled, normalizedAllowlist);
  const prevPendingEnabled = pendingAutoFollowEnabled;
  const prevPendingAllowlist = pendingAutoFollowAllowlist;
  const prevEnabled = current.auto_follow_enabled;
  const prevAllowlist = current.auto_follow_allowlist;

  const enabledChanged = enabled !== prevEnabled;
  const allowlistChanged =
    normalizedAllowlist !== undefined &&
    !sameStringList(normalizedAllowlist, prevAllowlist);
  if (enabledChanged) {
    pendingAutoFollowEnabled = enabled;
  }
  if (allowlistChanged) {
    pendingAutoFollowAllowlist = normalizedAllowlist;
  }
  publish({
    ...current,
    ...(normalizedAllowlist === undefined
      ? {}
      : { auto_follow_allowlist: normalizedAllowlist }),
    auto_follow_enabled: enabled
  });
  try {
    await sendCommand(payload);
  } catch (error) {
    const revertEnabled =
      enabledChanged && pendingAutoFollowEnabled === enabled;
    const revertAllowlist =
      allowlistChanged && pendingAutoFollowAllowlist === normalizedAllowlist;
    if (revertEnabled) {
      pendingAutoFollowEnabled = prevPendingEnabled;
    }
    if (revertAllowlist) {
      pendingAutoFollowAllowlist = prevPendingAllowlist;
    }
    if (revertEnabled || revertAllowlist) {
      publish({
        ...current,
        ...(revertAllowlist
          ? { auto_follow_allowlist: prevPendingAllowlist ?? prevAllowlist }
          : {}),
        ...(revertEnabled
          ? { auto_follow_enabled: prevPendingEnabled ?? prevEnabled }
          : {})
      });
    }
    throw error;
  }
  if (normalizedAllowlist !== undefined && !enabledChanged) {
    return normalizedAllowlist.length === 0
      ? 'Auto-follow allowlist cleared (following any player)'
      : `Auto-follow allowlist (${normalizedAllowlist.length}): ${normalizedAllowlist.join(', ')}`;
  }
  return enabled ? 'Auto-follow enabled' : 'Auto-follow disabled';
}

const methods: Record<string, (args: Args) => Promise<string | null>> = {
  cancelManualRecording: async () => {
    await sendCommand({ cmd: 'cancel_manual_recording' });
    return 'Manual recording discarded';
  },
  clearAutoFollowAllowlist: async () => {
    const enabled = pendingAutoFollowEnabled ?? current.auto_follow_enabled;
    return applyAutoFollow(enabled, []);
  },
  enrichLibrary: async ({ mode }) => {
    if (enrichChild) {
      throw new Error('Enrichment is already running');
    }
    startEnrich(parseEnrichMode(mode));
    return 'Enriching recorded tracks…';
  },
  getRecent: async ({ limit }) => {
    const n = typeof limit === 'number' && limit > 0 ? Math.round(limit) : 20;
    await sendCommand({ cmd: 'get_recent', limit: n });
    return null;
  },
  pickOutputDir: async () => {
    closePanel('main');
    const picked = await pickFiles({
      acceptLabel: 'Save recordings here',
      directory: true
    });
    openPanel('main');
    if (picked === null) {
      return null;
    }
    const [dir] = picked;
    if (!dir) {
      return null;
    }
    if (attachedToService) {
      await sendCommand({ cmd: 'set_output_dir', output_dir: dir.trim() });
    } else {
      set('outputDir', dir);
    }
    return `Output folder: ${dir}`;
  },
  refreshStreams: async () => {
    await sendCommand({ cmd: 'list_streams' });
    return null;
  },
  restart: async () => {
    const wasAttached = attachedToService;
    triggerRestart();
    return wasAttached
      ? 'Reconnecting to recorder service…'
      : 'Restarting recorder…';
  },
  setAutoFollow: async ({ allowlist, enabled }) => {
    const on = enabled === true;
    const nextAllowlist =
      allowlist === undefined
        ? undefined
        : normalizeAllowlist(parseStringList(allowlist));
    return applyAutoFollow(on, nextAllowlist);
  },
  setBitExactStrict: async ({ enabled }) => {
    const on = enabled === true;
    await sendCommand({ cmd: 'set_bit_exact_strict', enabled: on });
    return on
      ? 'Strict bit-exact mode enabled'
      : 'Strict bit-exact mode disabled';
  },
  setEnabled: async ({ enabled }) => {
    const on = enabled === true;
    await sendCommand({ cmd: 'set_enabled', enabled: on });
    return on ? 'Recording resumed' : 'Recording paused';
  },
  /** Called by the panel as it opens and closes. */
  setLevelMeter: async ({ enabled }) => {
    levelMeterWanted = enabled === true;
    syncLevelMeter();
    return null;
  },
  setManualTargets: async ({ layout, targets }) => {
    const cleaned =
      targets === undefined
        ? (pendingManualTargets ?? current.manual_targets)
        : parseStringList(targets);
    return applyManualTargets(
      cleaned,
      isMultiStreamLayout(layout) ? layout : undefined
    );
  },
  /** Changes a manifest setting from the panel; `onChange` pushes it to an embedded recorder, or IPC directly when attached. */
  setSetting: async ({ key, value }) => {
    if (!isSettingKey(key)) {
      throw new Error(`unknown setting ${String(key)}`);
    }
    if (!isSettingValue(key, value)) {
      throw new Error(`setting ${key} expects a ${typeof get(key)}`);
    }
    if (attachedToService && !LOCAL_ONLY_SETTINGS.has(key)) {
      await applyAttachedSetting(key, value);
      return null;
    }
    if (get(key) === value) {
      return null;
    }
    // `set` refuses a select value that is not one of its options
    set(key, value);
    return null;
  },
  setSilenceDetection: async ({ enabled }) => {
    const on = enabled === true;
    await sendCommand({ cmd: 'set_silence_detection', enabled: on });
    return on
      ? 'Silent stream detection enabled'
      : 'Silent stream detection disabled';
  },
  setTarget: async ({ allowEmpty, mprisPlayer, pipewireTarget, silent }) => {
    const player = String(mprisPlayer ?? '').trim();
    const target = String(pipewireTarget ?? '').trim();
    if (!target && allowEmpty !== true) {
      throw new Error('PipeWire target must not be empty');
    }
    if (attachedToService) {
      await sendCommand({
        cmd: 'set_target',
        mpris_player: player,
        pipewire_target: target
      });
    } else {
      targetSync.setTarget(player, target);
    }
    if (silent === true) {
      return null;
    }
    if (!player && !target) {
      return 'Target cleared';
    }
    return player && target
      ? `Target: ${player} / ${target}`
      : `Target: ${player || target}`;
  },
  setVirtualSink: async ({ enabled }) => {
    const on = enabled === true;
    if (attachedToService) {
      await sendCommand({ cmd: 'set_virtual_sink', enabled: on });
    } else {
      set('virtualSink', on);
    }
    return on
      ? 'Virtual capture sink enabled'
      : 'Virtual capture sink disabled';
  },
  splitRecording: async ({ filePath, mixdown }) => {
    if (typeof filePath !== 'string' || !filePath) {
      throw new Error('No recording to split');
    }
    if (pendingSplit) {
      throw new Error('A split is already running');
    }
    const mix = mixdown === true;
    setPendingSplit(filePath);
    try {
      await sendCommand({
        cmd: 'split_recording',
        file_path: filePath,
        mixdown: mix
      });
    } catch (error) {
      setPendingSplit(null);
      throw error;
    }
    return mix ? 'Creating stereo mixdown…' : 'Splitting tracks…';
  },
  startManualRecording: async (args) => {
    await sendCommand(
      buildManualCommand('start_manual_recording', resolveManualOptions(args))
    );
    return 'Manual recording started';
  },
  stopManualRecording: async () => {
    await sendCommand({ cmd: 'stop_manual_recording' });
    return 'Stopping manual recording…';
  },
  toggle: async () => {
    const next = !current.recording_enabled;
    await sendCommand({ cmd: 'set_enabled', enabled: next });
    return next ? 'Recording resumed' : 'Recording paused';
  },
  toggleAutoFollowPlayer: async ({ player }) => {
    const trimmed = typeof player === 'string' ? player.trim() : '';
    if (!trimmed) {
      throw new Error('Player name must not be empty');
    }
    const baseList =
      pendingAutoFollowAllowlist ?? current.auto_follow_allowlist;
    const nextAllowlist = toggleAutoFollowAllowlist(baseList, trimmed);
    const enabled = pendingAutoFollowEnabled ?? current.auto_follow_enabled;
    return applyAutoFollow(enabled, nextAllowlist);
  },
  toggleManualRecording: async (args) => {
    const wasManual = current.manual_recording;
    const opts = wasManual ? undefined : resolveManualOptions(args);
    await sendCommand(buildManualCommand('toggle_manual_recording', opts));
    return wasManual
      ? 'Stopping manual recording…'
      : 'Manual recording started';
  },
  toggleManualTarget: async (args) => {
    const node = normalizeNodeState(args);
    if (
      !node ||
      (!node.node_name &&
        !node.app_name &&
        !node.binary_name &&
        node.serial === 0)
    ) {
      throw new Error('Invalid PipeWire node');
    }
    const next = toggleManualTarget(
      pendingManualTargets ?? current.manual_targets,
      node,
      args.isDevice === true,
      args.enabled === true
    );
    return applyManualTargets(next);
  },
  verifyIndex: async () => {
    await sendCommand({ cmd: 'verify_index' });
    return 'Verifying recorded index…';
  }
};

export default async function main(cx: Context): Promise<void> {
  publish(readInitialSnapshot());
  // State outlives the service; drop the last run's feedback line and an enrich it killed
  setState('msg', null);
  setState('enriching', false);
  setState('levels', null);
  setState('splitting', null);
  setState('serviceMode', null);
  // A reloaded service must not miss a panel that is already open
  levelMeterWanted = isPanelOpen('main');

  onChange((change) => {
    if ('secret' in change) {
      return;
    }
    void applySettingChange(change.key, change.value);
  });

  onCall((call) => {
    void answer(call);
  });

  await runSupervisor(cx);
}

function readInitialSnapshot(): RecorderSnapshot {
  const language = get('language');
  const target = targetSync.getDesiredTarget();
  return initialSnapshot({
    bitrate_kbps: get('bitrateKbps'),
    deezer_itunes: get('enrichFallback'),
    enforce_unity_volume: get('enforceUnityVolume'),
    enrichment_enabled: get('enrichment'),
    language: language === 'auto' ? 'en' : language,
    lrclib: get('enrichLyrics'),
    mpris_player: target.mpris_player,
    musicbrainz: get('enrichMusicbrainz'),
    output_dir: get('outputDir') || '~/Music/Recordings',
    output_format: get('outputFormat'),
    pipewire_target: target.pipewire_target,
    recording_enabled: get('autoStart'),
    track_end_grace_ms: Math.max(0, Math.round(get('trackEndGraceMs'))),
    virtual_sink: get('virtualSink')
  });
}

async function answer({ id, method, args }: Call): Promise<void> {
  const handler = Object.hasOwn(methods, method) ? methods[method] : undefined;
  if (!handler) {
    fail(id, `unknown method ${method}`);
    return;
  }
  try {
    const line = await handler(isObject(args) ? args : {});
    if (line) {
      setState('msg', line);
    }
    reply(id, line);
  } catch (error) {
    const text = message(error);
    setState('msg', `✗ ${text}`);
    fail(id, text);
  }
}

/** Global flags shared by `run` and `enrich`, from the plugin settings. */
function globalArgs(): string[] {
  const args: string[] = [];
  const outputDir = get('outputDir').trim();
  const { mpris_player: mprisPlayer, pipewire_target: pipewireTarget } =
    targetSync.getDesiredTarget();
  const virtualSink = get('virtualSink');
  const enforceUnity = get('enforceUnityVolume');
  const language = get('language');

  if (outputDir) {
    args.push('--output-dir', outputDir);
  }
  args.push('--player', mprisPlayer);
  args.push('--pipewire-target', pipewireTarget);
  args.push(`--virtual-sink=${virtualSink ? 'true' : 'false'}`);
  args.push(`--enforce-unity-volume=${enforceUnity ? 'true' : 'false'}`);
  args.push(`--enrichment=${get('enrichment') ? 'true' : 'false'}`);
  args.push(`--musicbrainz=${get('enrichMusicbrainz') ? 'true' : 'false'}`);
  args.push(`--lrclib=${get('enrichLyrics') ? 'true' : 'false'}`);
  args.push(`--deezer-itunes=${get('enrichFallback') ? 'true' : 'false'}`);
  args.push(
    '--recheck-after-days',
    String(Math.max(0, Math.round(get('enrichRecheckDays'))))
  );
  args.push('--output-format', get('outputFormat'));
  args.push(
    '--track-end-grace-ms',
    String(Math.max(0, Math.round(get('trackEndGraceMs'))))
  );
  args.push('--language', language === 'auto' ? '' : language);
  args.push(
    ...tuningArgs(preRollMs(), get('spoolDir').trim(), spoolThresholdMib())
  );
  return args;
}

function buildArgs(noSocket = false): string[] {
  const args = globalArgs();
  args.push('run', '--ipc');
  if (!get('autoStart')) {
    args.push('--paused');
  }
  if (noSocket) {
    args.push('--no-socket');
  }
  return args;
}

async function sendCommand(payload: Record<string, Value>): Promise<void> {
  if (!isCommandReady() || !child) {
    throw new Error('pipewire-recorder is not running');
  }
  await child.write(`${JSON.stringify(payload)}\n`);
}

function triggerRestart(): void {
  restartRequested = true;
  if (child) {
    const running = child;
    if (childIsAttach) {
      // Never send `shutdown` to an external daemon; killing `ctl attach` closes the socket cleanly.
      try {
        running.kill('SIGTERM');
      } catch {
        // Already exited
      }
    } else {
      void running
        .write('{"cmd":"shutdown"}\n')
        .catch(() => running.kill('SIGTERM'));
    }
  } else {
    wakeRunner();
  }
}

async function sendOutputFormat(): Promise<void> {
  await sendCommand({
    bitrate_kbps: Math.round(get('bitrateKbps')),
    cmd: 'set_output_format',
    format: get('outputFormat')
  });
}

function coalesce(label: string, run: () => Promise<void>): () => void {
  let scheduled = false;
  return () => {
    if (scheduled) {
      return;
    }
    scheduled = true;
    queueMicrotask(() => {
      scheduled = false;
      if (!isCommandReady()) {
        return;
      }
      void run().catch((error: unknown) => {
        console.warn(`pipewire-recorder: applying ${label}: ${message(error)}`);
      });
    });
  };
}

const scheduleOutputFormatSync = coalesce('output format', sendOutputFormat);

const clampPreRollMs = (value: number): number =>
  Math.max(0, Math.min(5000, Math.round(value)));
const preRollMs = (): number => clampPreRollMs(get('preRollMs'));
const spoolThresholdMib = (): number =>
  Math.max(0, Math.round(get('spoolThresholdMib')));

async function sendSpool(): Promise<void> {
  await sendCommand({
    cmd: 'set_spool',
    spool_dir: get('spoolDir').trim() || null,
    threshold_mib: spoolThresholdMib()
  });
}

const scheduleSpoolSync = coalesce('spool', async () => {
  // Daemons without `disk_spool` have no spool to configure
  if (hasCapability(current, 'disk_spool')) {
    await sendSpool();
  }
});

const scheduleEnrichmentProvidersSync = coalesce(
  'enrichment providers',
  async () => {
    await sendCommand({
      cmd: 'set_enrichment_providers',
      deezer_itunes: get('enrichFallback'),
      lrclib: get('enrichLyrics'),
      musicbrainz: get('enrichMusicbrainz')
    });
  }
);

/** Sends a single setting change to an attached daemon, filling sibling fields from `current` instead of local plugin settings. */
async function applyAttachedSetting(
  key: keyof Settings,
  value: Value
): Promise<void> {
  switch (key) {
    case 'enrichment': {
      await sendCommand({ cmd: 'set_enrichment', enabled: value === true });
      break;
    }
    case 'enrichMusicbrainz':
    case 'enrichLyrics':
    case 'enrichFallback': {
      await sendCommand({
        cmd: 'set_enrichment_providers',
        deezer_itunes:
          key === 'enrichFallback' ? value === true : current.deezer_itunes,
        lrclib: key === 'enrichLyrics' ? value === true : current.lrclib,
        musicbrainz:
          key === 'enrichMusicbrainz' ? value === true : current.musicbrainz
      });
      break;
    }
    case 'outputFormat':
    case 'bitrateKbps': {
      await sendCommand({
        bitrate_kbps:
          key === 'bitrateKbps'
            ? Math.round(Number(value))
            : current.bitrate_kbps,
        cmd: 'set_output_format',
        format: key === 'outputFormat' ? String(value) : current.output_format
      });
      break;
    }
    case 'virtualSink': {
      await sendCommand({
        cmd: 'set_virtual_sink',
        enabled: value === true
      });
      break;
    }
    case 'enforceUnityVolume': {
      await sendCommand({
        cmd: 'set_enforce_unity_volume',
        enabled: value === true
      });
      break;
    }
    case 'mprisPlayer':
    case 'pipewireTarget': {
      await sendCommand({
        cmd: 'set_target',
        mpris_player:
          key === 'mprisPlayer' ? String(value).trim() : current.mpris_player,
        pipewire_target:
          key === 'pipewireTarget'
            ? String(value).trim()
            : current.pipewire_target
      });
      break;
    }
    case 'outputDir': {
      const dir = String(value).trim();
      if (dir) {
        await sendCommand({ cmd: 'set_output_dir', output_dir: dir });
      }
      break;
    }
    case 'trackEndGraceMs': {
      await sendCommand({
        cmd: 'set_track_end_grace',
        track_end_grace_ms: Math.max(0, Math.round(Number(value)))
      });
      break;
    }
    case 'preRollMs': {
      if (typeof current.pre_roll_ms === 'number') {
        await sendCommand({
          cmd: 'set_pre_roll',
          pre_roll_ms: clampPreRollMs(Number(value))
        });
      }
      break;
    }
    case 'spoolDir':
    case 'spoolThresholdMib': {
      if (hasCapability(current, 'disk_spool')) {
        await sendCommand({
          cmd: 'set_spool',
          spool_dir:
            key === 'spoolDir'
              ? String(value).trim() || null
              : (current.spool_dir ?? null),
          threshold_mib:
            key === 'spoolThresholdMib'
              ? Math.max(0, Math.round(Number(value)))
              : (current.spool_threshold_mib ?? spoolThresholdMib())
        });
      }
      break;
    }
    case 'language': {
      await sendCommand({
        cmd: 'set_language',
        language: value === 'auto' ? null : String(value)
      });
      break;
    }
    default: {
      break;
    }
  }
}

async function applySettingChange(key: string, value: Value): Promise<void> {
  try {
    if (key === 'attachToService') {
      triggerRestart();
      return;
    }
    if (attachedToService) {
      if (isSettingKey(key) && !LOCAL_ONLY_SETTINGS.has(key)) {
        await applyAttachedSetting(key, value);
      }
      return;
    }
    switch (key) {
      case 'enrichment': {
        await sendCommand({ cmd: 'set_enrichment', enabled: value === true });
        break;
      }
      case 'enrichMusicbrainz':
      case 'enrichLyrics':
      case 'enrichFallback': {
        scheduleEnrichmentProvidersSync();
        break;
      }
      case 'outputFormat':
      case 'bitrateKbps': {
        scheduleOutputFormatSync();
        break;
      }
      case 'virtualSink': {
        await sendCommand({
          cmd: 'set_virtual_sink',
          enabled: value === true
        });
        break;
      }
      case 'enforceUnityVolume': {
        await sendCommand({
          cmd: 'set_enforce_unity_volume',
          enabled: value === true
        });
        break;
      }
      case 'mprisPlayer':
      case 'pipewireTarget': {
        targetSync.onSettingChange(key, String(value));
        break;
      }
      case 'outputDir': {
        const dir = String(value).trim();
        if (dir) {
          await sendCommand({ cmd: 'set_output_dir', output_dir: dir });
        }
        break;
      }
      case 'trackEndGraceMs': {
        await sendCommand({
          cmd: 'set_track_end_grace',
          track_end_grace_ms: Math.max(0, Math.round(Number(value)))
        });
        break;
      }
      case 'preRollMs': {
        // Only daemons reporting `pre_roll_ms` know `set_pre_roll`; older ones would answer with an error event
        if (typeof current.pre_roll_ms === 'number') {
          await sendCommand({ cmd: 'set_pre_roll', pre_roll_ms: preRollMs() });
        }
        break;
      }
      case 'spoolDir':
      case 'spoolThresholdMib': {
        scheduleSpoolSync();
        break;
      }
      case 'language': {
        await sendCommand({
          cmd: 'set_language',
          language: value === 'auto' ? null : String(value)
        });
        break;
      }
      default: {
        break;
      }
    }
  } catch (error) {
    console.warn(
      `pipewire-recorder: applying setting ${key}: ${message(error)}`
    );
  }
}

type ProcessRunResult = {
  detail: string;
  receivedSnapshot: boolean;
};

async function runChildProcess(
  args: string[],
  isAttach: boolean,
  onFirstSnapshot: () => void
): Promise<ProcessRunResult> {
  let lastStderr: string | null = null;
  let receivedSnapshot = false;
  let requestedSnapshot = false;
  const proc = process.spawn('pipewire-recorder', args);
  child = proc;
  childIsAttach = isAttach;

  try {
    const stderrLoop = (async () => {
      try {
        for (
          let line = await proc.readErrLine();
          line !== null;
          line = await proc.readErrLine()
        ) {
          const clean = line.trim();
          if (clean) {
            lastStderr = clean;
          }
        }
      } catch {
        // Ignore stderr read failures while tearing down the child process
      }
    })();

    for (
      let line = await proc.readLine();
      line !== null;
      line = await proc.readLine()
    ) {
      const event = parseEvent(line);
      if (!event) {
        continue;
      }
      if (!receivedSnapshot) {
        if (event.type === 'snapshot') {
          receivedSnapshot = true;
          onFirstSnapshot();
        } else if (isAttach && !requestedSnapshot) {
          requestedSnapshot = true;
          void proc
            .write(`${JSON.stringify(buildGetSnapshotCommand())}\n`)
            .catch(() => {});
        }
      }
      handleEvent(event);
    }

    await stderrLoop;
    const status = await proc.wait();
    const detail =
      lastStderr ||
      (isAttach && receivedSnapshot && status.code === 0
        ? 'Disconnected from background service'
        : status.code !== null
          ? `exited with code ${status.code}`
          : `terminated by signal ${status.signal}`);
    return { detail, receivedSnapshot };
  } finally {
    if (child === proc) {
      child = null;
      childIsAttach = false;
      attachedToService = false;
      targetSync.resetDaemon();
      resetPendingManual();
      resetPendingAutoFollow();
      setLevels(null);
      setPendingSplit(null);
    }
  }
}

async function runSupervisor(cx: Context): Promise<void> {
  let backoffMs = 2000;

  while (true) {
    restartRequested = false;
    bitrateSynced = false;
    attachedToService = false;
    confirmedAutoFollowEnabled = false;
    confirmedAutoFollowAllowlist = [];
    // The meter is runtime-only: a new daemon starts with it off
    levelMeterOn = false;
    setLevels(null);
    setState('serviceMode', null);
    targetSync.resetDaemon();
    resetPendingManual();
    resetPendingAutoFollow();
    const wake = nextWake();
    publish({
      ...current,
      active_mpris_player: null,
      auto_follow_allowlist: [],
      auto_follow_enabled: false,
      capabilities: [],
      capturing: false,
      daemon: 'starting',
      error: null,
      manual_recording: false,
      // Feature detection for `set_pre_roll` must wait for this daemon's first snapshot
      pre_roll_ms: undefined,
      spool_dir: undefined,
      spool_threshold_mib: undefined
    });

    let detail: string | null = null;
    try {
      let attachedSucceeded = false;

      const attachWanted = get('attachToService');
      if (attachWanted) {
        try {
          const { detail: attachDetail, receivedSnapshot } =
            await runChildProcess(['ctl', 'attach'], true, () => {
              attachedToService = true;
              setState('serviceMode', 'attached');
              backoffMs = 2000;
            });
          attachedSucceeded = receivedSnapshot;
          if (attachedSucceeded) {
            detail = attachDetail;
          }
        } catch {
          // `ctl attach` unavailable or failed to spawn; fall back to embedded daemon
          attachedSucceeded = false;
        }
      }

      if (restartRequested) {
        continue;
      }

      if (!attachedSucceeded) {
        bitrateSynced = false;
        levelMeterOn = false;
        const disableSocket = !attachWanted;
        let embedded = await runChildProcess(
          buildArgs(disableSocket),
          false,
          () => {
            setState('serviceMode', 'embedded');
            backoffMs = 2000;
          }
        );
        // Older binaries predate `--no-socket`; retry without it if rejected before startup
        if (
          disableSocket &&
          !restartRequested &&
          !embedded.receivedSnapshot &&
          embedded.detail.includes('--no-socket')
        ) {
          embedded = await runChildProcess(buildArgs(false), false, () => {
            setState('serviceMode', 'embedded');
            backoffMs = 2000;
          });
        }
        ({ detail } = embedded);
      }

      if (restartRequested) {
        continue;
      }
    } catch (error) {
      detail = message(error);
    }

    setState('serviceMode', null);
    const errorDetail = detail ?? 'pipewire-recorder exited unexpectedly';
    publish({
      ...current,
      capturing: false,
      daemon: 'error',
      error: errorDetail,
      manual_recording: false
    });
    setState('msg', `✗ ${errorDetail}`);

    await Promise.race([wake, cx.sleep(backoffMs)]);
    backoffMs = Math.min(backoffMs * 2, 30_000);
  }
}

function handleEvent(event: ReturnType<typeof parseEvent>): void {
  if (!event) {
    return;
  }
  // ~12 frames/s: keep them out of the `recorder` state so only the meter view renders again
  if (event.type === 'audio_levels') {
    if (isPanelOpen('main')) {
      setLevels(mergeAudioLevels(levels, event));
    } else {
      // The panel closed without telling us (e.g. its view was dropped); while idle the daemon sends no frames and meters nothing
      levelMeterWanted = false;
      syncLevelMeter();
    }
    return;
  }
  let next = applyEvent(current, event);
  if (event.type === 'snapshot') {
    confirmedAutoFollowEnabled = event.auto_follow_enabled;
    confirmedAutoFollowAllowlist = event.auto_follow_allowlist;

    const reconciled = reconcileManual(next, {
      layout: pendingManualLayout,
      targets: pendingManualTargets
    });
    next = reconciled.snap;
    pendingManualLayout = reconciled.pending.layout;
    pendingManualTargets = reconciled.pending.targets;

    const reconciledAutoFollow = reconcileAutoFollow(next, {
      allowlist: pendingAutoFollowAllowlist,
      enabled: pendingAutoFollowEnabled
    });
    next = reconciledAutoFollow.snap;
    pendingAutoFollowAllowlist = reconciledAutoFollow.pending.allowlist;
    pendingAutoFollowEnabled = reconciledAutoFollow.pending.enabled;
  } else if (
    event.type === 'error' &&
    (pendingAutoFollowEnabled !== null || pendingAutoFollowAllowlist !== null)
  ) {
    next = {
      ...next,
      auto_follow_allowlist: confirmedAutoFollowAllowlist,
      auto_follow_enabled: confirmedAutoFollowEnabled
    };
    resetPendingAutoFollow();
  }
  publish(next);

  switch (event.type) {
    case 'snapshot': {
      targetSync.onSnapshot({
        mpris_player: event.mpris_player,
        pipewire_target: event.pipewire_target
      });
      syncLevelMeter();
      if (!bitrateSynced) {
        bitrateSynced = true;
        // When attached to an external service, let the running daemon's config win instead of pushing plugin defaults.
        if (!attachedToService) {
          if (event.bitrate_kbps !== Math.round(get('bitrateKbps'))) {
            void sendOutputFormat().catch(() => {});
          }
          // Default pre-roll passes no flag, so a value persisted by the daemon would otherwise win over the setting
          if (
            typeof event.pre_roll_ms === 'number' &&
            event.pre_roll_ms !== preRollMs()
          ) {
            void sendCommand({
              cmd: 'set_pre_roll',
              pre_roll_ms: preRollMs()
            }).catch((error: unknown) => {
              console.warn(
                `pipewire-recorder: syncing pre-roll: ${message(error)}`
              );
            });
          }
          // Default spool settings pass no flags either, so a persisted value would win the same way
          if (
            hasCapability(next, 'disk_spool') &&
            spoolOutOfSync(event, get('spoolDir').trim(), spoolThresholdMib())
          ) {
            void sendSpool().catch((error: unknown) => {
              console.warn(
                `pipewire-recorder: syncing spool: ${message(error)}`
              );
            });
          }
        }
      }
      break;
    }
    case 'recent_tracks': {
      setState('recent', event.entries);
      break;
    }
    case 'streams': {
      setState('streams', {
        mpris_players: event.mpris_players,
        pipewire_nodes: event.pipewire_nodes
      });
      break;
    }
    case 'track_saved': {
      const { entry } = event;
      setState('msg', `Saved: ${entry.artist} – ${entry.title}`);
      // Shows the new entry (and its Split/Mixdown) without waiting for the next `get_recent`
      setState('recent', [
        entry,
        ...recentTracks()
          .filter((e) => e.file_path !== entry.file_path)
          .slice(0, 24)
      ]);
      if (get('notifyOnSave')) {
        void notify({
          body: `${entry.artist} – ${entry.title} (${formatClock(entry.duration_ms)})`,
          icon: 'media-record',
          summary: `Track saved (${path.extname(entry.file_path).slice(1).toUpperCase() || 'audio'})`
        });
      }
      break;
    }
    case 'index_verified': {
      setState(
        'msg',
        `Index verified: pruned ${event.removed}, ${event.remaining} remaining`
      );
      break;
    }
    case 'recording_split': {
      setPendingSplit(null);
      setState(
        'msg',
        event.outputs.length > 0
          ? `Created ${event.outputs.map((out) => path.basename(out)).join(', ')}`
          : `✗ Nothing to split in ${path.basename(event.source_path)}`
      );
      break;
    }
    case 'error': {
      targetSync.resetDaemon();
      resetPendingManual();
      resetPendingAutoFollow();
      setPendingSplit(null);
      setState('msg', `✗ ${event.message}`);
      break;
    }
    default: {
      break;
    }
  }
}

/** Global flags for `enrich`; uses the attached daemon's active settings when attached. */
function enrichGlobalArgs(): string[] {
  if (!attachedToService || current.daemon !== 'running') {
    return globalArgs();
  }
  const args: string[] = [];
  const outputDir = current.output_dir.trim();
  if (outputDir) {
    args.push('--output-dir', outputDir);
  }
  args.push(`--enrichment=${current.enrichment_enabled ? 'true' : 'false'}`);
  args.push(`--musicbrainz=${current.musicbrainz ? 'true' : 'false'}`);
  args.push(`--lrclib=${current.lrclib ? 'true' : 'false'}`);
  args.push(`--deezer-itunes=${current.deezer_itunes ? 'true' : 'false'}`);
  args.push(
    '--recheck-after-days',
    String(Math.max(0, Math.round(get('enrichRecheckDays'))))
  );
  args.push('--language', current.language);
  return args;
}

/** Runs `pipewire-recorder enrich` over the recorded FLAC files, streaming progress into `msg`. */
function startEnrich(mode: EnrichMode): void {
  const args = [...enrichGlobalArgs(), 'enrich'];
  if (mode === 'recheck') {
    args.push('--recheck');
  } else if (mode === 'force') {
    args.push('--force');
  }
  const proc = process.spawn('pipewire-recorder', args);
  enrichChild = proc;
  setState('enriching', true);

  void (async () => {
    let summary: string | null = null;
    let lastErr: string | null = null;
    let lastStderr: string | null = null;
    try {
      const errLoop = (async () => {
        for (
          let line = await proc.readErrLine();
          line !== null;
          line = await proc.readErrLine()
        ) {
          const clean = line.trim();
          if (clean) {
            lastStderr = clean;
          }
          // Only per-file FAIL lines and the final error, not log lines
          if (/^\[\d+\/\d+\]/.test(clean) || clean.startsWith('Error')) {
            lastErr = clean;
            setState('msg', `✗ ${clean}`);
          }
        }
      })();
      for (
        let line = await proc.readLine();
        line !== null;
        line = await proc.readLine()
      ) {
        const clean = line.trim();
        // Tracing logs share stdout with the results; show only progress and summary lines
        if (
          clean.startsWith('Enrich summary') ||
          clean.startsWith('No matching')
        ) {
          summary = clean;
          setState('msg', clean);
        } else if (/^\[\d+\/\d+\]/.test(clean)) {
          setState('msg', clean);
        }
      }
      await errLoop;
      const status = await proc.wait();
      const exitDetail =
        status.code !== null
          ? `enrich exited with code ${status.code}`
          : `enrich terminated by signal ${status.signal}`;
      setState(
        'msg',
        status.code === 0
          ? (summary ?? 'Enrichment finished')
          : `✗ ${summary ?? lastErr ?? lastStderr ?? exitDetail}`
      );
    } catch (error) {
      setState('msg', `✗ ${message(error)}`);
    } finally {
      enrichChild = null;
      setState('enriching', false);
    }
  })();
}

function message(error: unknown): string {
  return error instanceof Error ? error.message : String(error);
}
