"use strict";
// K7 BETA (test build, separate from the original program) - Twitch live alerts with Twitch login and a dashboard.
// Runs a small local web app (only reachable from this computer). Each person
// signs in with their own Twitch account, adds their own channels, and gets a
// stream opened in Chrome (and optionally a phone notification) when it goes live.

const fs = require("fs");
const path = require("path");
const http = require("http");
const crypto = require("crypto");
const net = require("net");
const tls = require("tls");
const { exec, spawn } = require("child_process");

// ============================ Settings ============================
const PORT = Number(process.env.K7_PORT) || 7778;  // http://127.0.0.1:7778
const CHECK_EVERY_SECONDS = 15;   // how often to check Twitch (min 15)
const CHROME_PROFILE = "Default"; // Chrome profile used to open streams
const OPEN_DASHBOARD = true;      // open the dashboard window on start
// ==================================================================

const ID_BASE = process.env.K7_ID_BASE || "https://id.twitch.tv/";
const API_BASE = process.env.K7_API_BASE || "https://api.twitch.tv/helix/";
const HOST = "127.0.0.1";
const DIR = __dirname;
const CONFIG_FILE = path.join(DIR, "config.json");
const DATA_DIR = path.join(DIR, "data");
const SESSION_FILE = path.join(DATA_DIR, "session.json");
const LEGACY_STORE = path.join(DIR, "channels.json");
const UI_FILE = path.join(DIR, "dashboard.html");
const INTERVAL = Math.max(15, CHECK_EVERY_SECONDS) * 1000;
const DEMO = !!process.env.K7_DEMO;
const BACKGROUND = process.argv.includes("--background");
const RESTARTED = !!process.env.K7_RESTART;
const IRC_HOST = process.env.K7_IRC_HOST || "irc.chat.twitch.tv";
const IRC_PORT = Number(process.env.K7_IRC_PORT) || 6697;
const IRC_TLS = process.env.K7_IRC_TLS !== "0";
const SCOPES = "chat:read chat:edit user:read:emotes"; // read chat; send a message only when you type one and press Send; list the emotes you can use (subscriptions etc.)
const VERSION = "2.2.0";
const FORM = { "Content-Type": "application/x-www-form-urlencoded" };

const HISTORY_FILE = path.join(DATA_DIR, "history.log");
function hist(msg) {   // small persistent history (kept between runs) to help debug sign-in problems
  try { fs.appendFileSync(HISTORY_FILE, new Date().toISOString() + " " + msg + "\n"); } catch (e) {}
}
const log = (...a) =>
  console.log(new Date().toLocaleTimeString("en-GB", { hour: "2-digit", minute: "2-digit" }), ...a);

// ---------- app registration (the Client ID is public; no secret needed) ----------
let CLIENT_ID = "", CLIENT_SECRET = "", UPDATE_URL = "";
try {
  const cfg = JSON.parse(fs.readFileSync(CONFIG_FILE, "utf8"));
  CLIENT_ID = (cfg.clientId || "").trim();
  CLIENT_SECRET = (cfg.clientSecret || "").trim(); // optional (only for confidential apps)
  UPDATE_URL = String(cfg.updateUrl || "").trim();   // optional: https link to update.json (see make_update_manifest.js)
} catch (e) { /* handled below */ }
if (!DEMO && !CLIENT_ID) {
  console.log("Missing clientId in config.json.");
  process.exit(1);
}
fs.mkdirSync(DATA_DIR, { recursive: true });
try {   // keep only the last 300 lines of the history
  const lines = fs.readFileSync(HISTORY_FILE, "utf8").split("\n");
  if (lines.length > 300) fs.writeFileSync(HISTORY_FILE, lines.slice(-300).join("\n"));
} catch (e) {}

// ---------- session (who is signed in) ----------
let session = null; // {accessToken, refreshToken, expiresAt, user:{id,login,name,avatar}}
let auth = { status: "loggedOut", error: "", pending: null };
const saveSession = () => fs.writeFileSync(SESSION_FILE, JSON.stringify(session));
function clearSession() { session = null; try { fs.unlinkSync(SESSION_FILE); } catch (e) {} }
function loadSession() {
  try { session = JSON.parse(fs.readFileSync(SESSION_FILE, "utf8")); } catch (e) { session = null; }
}

// ---------- per-account data ----------
let channels = [];                                   // {login, name, avatar}
let settings = defaultSettings();
let storeFile = "";
// announced: broadcasts already notified (saved, so a restart does not repeat the sound/phone alert). opened: broadcasts opened in a browser during this run only.
let announced = {}, opened = {};
let daily = {};                                     // "YYYY-MM-DD" -> login -> {sessions:[{s,e,game,peak}]}
function defaultSettings() {
  return { openBrowser: true, sound: true, phone: false, presence: false, keepRunning: false, browser: "default", mentionSound: true, chatRemote: false, mentionWords: [], onboarded: false, templates: ["هلا والله 👋", "GG", "🔥🔥", "❤️"], phoneTopic: "k7-" + crypto.randomBytes(9).toString("hex") };
}
function saveStore() {
  if (!storeFile) return;
  fs.mkdirSync(path.dirname(storeFile), { recursive: true });
  fs.writeFileSync(storeFile, JSON.stringify({ channels, settings, daily, announced }, null, 2));
}
function parseStore(file) {
  const d = JSON.parse(fs.readFileSync(file, "utf8"));
  const seen = new Set(), list = [];
  for (const c of d.channels || []) {
    const o = typeof c === "string" ? { login: c, name: c, avatar: "" } : c;
    const login = String(o.login || "").toLowerCase();
    if (!login || seen.has(login)) continue;
    seen.add(login);
    const ch = { login, name: o.name || login, avatar: o.avatar || "" };
    for (const k of ["open", "phone", "sound"]) if (o[k] === false) ch[k] = false;   // per-channel alert switches (default on)
    if (o.pinned === true) ch.pinned = true;
    if (Number(o.closeMin) > 0) ch.closeMin = Math.min(240, Math.round(Number(o.closeMin)));
    list.push(ch);
  }
  const obj = (x) => (x && typeof x === "object" && !Array.isArray(x) ? x : {});
  return { list, saved: d.settings || {}, daily: obj(d.daily), announced: obj(d.announced), opened: obj(d.opened) };
}
function loadStore(userId) {
  storeFile = path.join(DATA_DIR, "users", String(userId), "store.json");
  channels = []; settings = defaultSettings(); daily = {}; announced = {}; opened = {};
  try {
    const { list, saved, daily: dd, announced: an, opened: op } = parseStore(storeFile);
    channels = list; Object.assign(settings, saved); daily = dd; announced = an; opened = {};   // "opened" is per run on purpose: every start opens the streams that are live now
  } catch (e) {
    // First sign-in on a machine that used the older single-user version: keep their channels.
    try {
      const { list, saved } = parseStore(LEGACY_STORE);
      channels = list; Object.assign(settings, saved);
      fs.renameSync(LEGACY_STORE, LEGACY_STORE + ".migrated");
    } catch (e2) {
      if (DEMO) channels = ["rozy", "don_azizz", "itsreemaa", "r3aljinx", "irawaann"].map((l) => ({ login: l, name: l, avatar: "" }));
    }
  }
  if (!settings.phoneTopic) settings.phoneTopic = defaultSettings().phoneTopic;
  if (settings.onboarded === false && channels.length) settings.onboarded = true;   // existing users skip the welcome guide
  if (!settings.closeFix) { settings.keepRunning = false; settings.closeFix = true; hist("closing the window now stops the program (keep-running switch reset once)"); }
  saveStore();
}
function resetData() {
  channels = []; settings = defaultSettings(); storeFile = ""; daily = {}; announced = {}; opened = {}; mentions.length = 0;
  live = new Map(); wasLive = new Set(); events.length = 0; nextCheckAt = 0; lastError = "";
  ircStop(); watchers.clear(); chatBuf.clear();
}

// Accepts: names, @names, twitch.tv links, or pasted markdown links.
function extractNames(text) {
  const names = [];
  const cleaned = String(text || "")
    .replace(/\[[^\]]*\]\(([^)]*)\)/g, " $1 ")
    .replace(/(?:https?:\/\/)?(?:www\.)?twitch\.tv\//gi, " ");
  for (let n of cleaned.split(/[\s,;]+/)) {
    n = n.replace(/^@/, "").split(/[/?#]/)[0].trim().toLowerCase();
    if (/^[a-z0-9_]{2,25}$/.test(n) && !names.includes(n)) names.push(n);
  }
  return names;
}

// ---------- Twitch tokens ----------
async function tokenRequest(params) {
  const res = await fetch(ID_BASE + "oauth2/token", { method: "POST", headers: FORM, body: new URLSearchParams(params) });
  let data = {};
  try { data = await res.json(); } catch (e) {}
  return { res, data };
}
let refreshing = null;
function refreshOnce() {
  if (!refreshing) {
    refreshing = (async () => {
      try {
        if (!session || !session.refreshToken) throw new Error("no refresh token");
        const p = { client_id: CLIENT_ID, grant_type: "refresh_token", refresh_token: session.refreshToken };
        if (CLIENT_SECRET) p.client_secret = CLIENT_SECRET;
        const { res, data } = await tokenRequest(p);
        if (!res.ok || !data.access_token) {
          const err = new Error("refresh failed: " + (data.message || res.status));
          err.authRejected = res.status >= 400 && res.status < 500;   // a 5xx is Twitch having a bad moment, not a bad token
          throw err;
        }
        session.accessToken = data.access_token;
        session.refreshToken = data.refresh_token || session.refreshToken;
        session.expiresAt = Date.now() + (data.expires_in || 14400) * 1000;
        saveSession();
        hist("token refreshed");
      } catch (e) {
        hist("token refresh problem: " + e.message);
        if (e.authRejected || e.message === "no refresh token") sessionExpired(e.message);
        throw e;
      } finally { refreshing = null; }
    })();
  }
  return refreshing;
}
function sessionExpired(reason) {
  log("Session expired. Sign in again.");
  hist("SESSION EXPIRED: " + reason);
  clearTimeout(timer); loginAbort++;
  clearSession(); resetData();
  auth = { status: "loggedOut", error: "session_expired", pending: null };
}

// ---------- Twitch API (uses the signed-in user's token) ----------
async function api(endpoint, retry = true) {
  if (!session) throw new Error("Not signed in");
  if (session.expiresAt && Date.now() > session.expiresAt - 60000) await refreshOnce();
  const res = await fetch(API_BASE + endpoint, {
    headers: { "Client-Id": CLIENT_ID, Authorization: "Bearer " + session.accessToken },
  });
  if (res.status === 401 && retry) { await refreshOnce(); return api(endpoint, false); }
  if (!res.ok) throw new Error(`Twitch API error ${res.status}`);
  return (await res.json()).data;
}
async function apiPages(endpoint, maxPages = 30) {   // like api(), but follows Twitch's "next page" cursor
  const out = []; let cursor = "";
  for (let i = 0; i < maxPages; i++) {
    const url = API_BASE + endpoint + (cursor ? "&after=" + encodeURIComponent(cursor) : "");
    let res = await fetch(url, { headers: { "Client-Id": CLIENT_ID, Authorization: "Bearer " + session.accessToken } });
    if (res.status === 401 && i === 0) { await refreshOnce(); res = await fetch(url, { headers: { "Client-Id": CLIENT_ID, Authorization: "Bearer " + session.accessToken } }); }
    if (!res.ok) throw new Error(`Twitch API error ${res.status}`);
    const j = await res.json();
    out.push(...(j.data || []));
    cursor = j.pagination && j.pagination.cursor;
    if (!cursor) break;
  }
  return out;
}
async function lookupUsers(logins) {
  const out = [];
  for (let i = 0; i < logins.length; i += 100) {
    out.push(...(await api("users?" + logins.slice(i, i + 100).map((l) => "login=" + encodeURIComponent(l)).join("&"))));
  }
  return out;
}
async function fillMeta() {
  if (DEMO) return;
  const need = channels.filter((c) => !c.avatar).map((c) => c.login);
  if (!need.length) return;
  try {
    const users = await lookupUsers(need);
    for (const u of users) {
      const c = channels.find((x) => x.login === u.login.toLowerCase());
      if (c) { c.name = u.display_name; c.avatar = u.profile_image_url; }
    }
    saveStore();
  } catch (e) { /* retry later */ }
}

// ---------- opening things in the browser ----------
// The user can pick which browser opens streams (settings.browser): "default" = the Windows default browser.
const BROWSERS = {
  chrome:  { name: "Google Chrome",  chromium: true, profile: true, rels: [["Google", "Chrome", "Application", "chrome.exe"]] },
  edge:    { name: "Microsoft Edge", chromium: true, rels: [["Microsoft", "Edge", "Application", "msedge.exe"]] },
  brave:   { name: "Brave",          chromium: true, rels: [["BraveSoftware", "Brave-Browser", "Application", "brave.exe"]] },
  vivaldi: { name: "Vivaldi",        chromium: true, rels: [["Vivaldi", "Application", "vivaldi.exe"]] },
  opera:   { name: "Opera",          chromium: true, rels: [["Programs", "Opera", "opera.exe"], ["Opera", "opera.exe"], ["Programs", "Opera GX", "opera.exe"]] },
  firefox: { name: "Mozilla Firefox", chromium: false, rels: [["Mozilla Firefox", "firefox.exe"]] },
};
function findBrowser(id) {
  const spec = BROWSERS[id];
  if (!spec || process.platform !== "win32") return null;
  for (const base of [process.env["ProgramFiles"], process.env["ProgramFiles(x86)"], process.env["LocalAppData"]]) {
    if (!base) continue;
    for (const rel of spec.rels) { const p = path.join(base, ...rel); if (fs.existsSync(p)) return p; }
  }
  return null;
}
let browsersCache = { at: 0, list: [] };
function installedBrowsers() {
  if (process.env.K7_FAKE_BROWSERS) return process.env.K7_FAKE_BROWSERS.split(",").filter((id) => BROWSERS[id]).map((id) => ({ id, name: BROWSERS[id].name }));
  if (process.platform !== "win32") return [];
  if (Date.now() - browsersCache.at > 30000) {
    browsersCache = { at: Date.now(), list: Object.keys(BROWSERS).filter((id) => findBrowser(id)).map((id) => ({ id, name: BROWSERS[id].name })) };
  }
  return browsersCache.list;
}
let defaultBrowserCache;
function defaultBrowserId() {                 // which browser Windows uses for https links (null if unknown)
  if (defaultBrowserCache !== undefined) return defaultBrowserCache;
  defaultBrowserCache = null;
  try {
    const out = require("child_process").execSync('reg query "HKCU\\Software\\Microsoft\\Windows\\Shell\\Associations\\UrlAssociations\\https\\UserChoice" /v ProgId', { encoding: "utf8", timeout: 3000, windowsHide: true });
    const m = /ProgId\s+REG_SZ\s+(\S+)/i.exec(out);
    const prog = m ? m[1].toLowerCase() : "";
    if (prog.startsWith("chromehtml")) defaultBrowserCache = "chrome";
    else if (prog.startsWith("msedge")) defaultBrowserCache = "edge";
    else if (prog.startsWith("firefox")) defaultBrowserCache = "firefox";
    else if (prog.startsWith("brave")) defaultBrowserCache = "brave";
    else if (prog.startsWith("opera")) defaultBrowserCache = "opera";
    else if (prog.startsWith("vivaldi")) defaultBrowserCache = "vivaldi";
  } catch (e) { /* unknown */ }
  return defaultBrowserCache;
}
function chosenBrowser() {                    // -> { id, path, explicit } or null (then the system default is used)
  const sel = settings && BROWSERS[settings.browser] ? settings.browser : "default";
  const id = sel === "default" ? defaultBrowserId() : sel;
  const p = id && findBrowser(id);
  return p ? { id, path: p, explicit: sel !== "default" } : null;
}
function browserCmd(b, url, app) {
  const spec = BROWSERS[b.id];
  if (!spec.chromium) return `start "" "${b.path}" -new-tab "${url}"`;
  const prof = spec.profile ? ` --profile-directory="${CHROME_PROFILE}"` : "";
  return app ? `start "" "${b.path}"${prof} --app=${url} --window-size=1180,860` : `start "" "${b.path}"${prof} "${url}"`;
}
function openDefault(url) {
  const cmd = process.platform === "win32" ? `start "" "${url}"`
            : process.platform === "darwin" ? `open "${url}"` : `xdg-open "${url}"`;
  exec(cmd);
}
// Opens a page as a new tab in the browser the user chose (or the Windows default browser).
function openInBrowser(url) {
  if (DEMO) return;
  if (process.platform === "win32") {
    const b = chosenBrowser();
    if (b && b.explicit) return exec(browserCmd(b, url, false));
  }
  openDefault(url);
}
function markOpened(login) { const s = live.get(login); if (s) { opened[login] = s.startedAt; saveStore(); } }
const openStream = (login) => {
  const ch = channels.find((c) => c.login === login), m = ch && !DEMO ? Number(ch.closeMin) || 0 : 0;
  return m > 0 ? openStreamTimed(login, m) : openInBrowser("https://twitch.tv/" + login);
};
// Opens the dashboard as a clean app window (no tabs or address bar) when the browser supports it.
function openDashboard() {
  const url = `http://${HOST}:${PORT}/`;
  if (process.platform === "win32") {
    let b = chosenBrowser();
    if (!b) for (const id of ["chrome", "edge"]) { const p = findBrowser(id); if (p) { b = { id, path: p }; break; } }
    if (b) return exec(browserCmd(b, url, true));
  }
  openDefault(url);
}

// ---------- phone notifications (ntfy.sh) ----------
async function sendPhone(title, message, click) {
  try {
    const res = await fetch("https://ntfy.sh/", {
      method: "POST",
      headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ topic: settings.phoneTopic, title, message, click, tags: ["tv"], priority: 4 }),
    });
    if (!res.ok) throw new Error("ntfy error " + res.status);
    return { ok: true };
  } catch (e) {
    log("! phone notification failed: " + e.message);
    return { ok: false, error: e.message };
  }
}

// ---------- Twitch chat connection (IRC, read-only) ----------
// One connection to Twitch chat as you, used for two optional things:
//  1) "Appear in channel chat lists": joins every channel you added, like Chatterino does.
//  2) The chat viewer in the dashboard: joins only the channel(s) you are reading right now.
// It never sends messages. Chat text is kept in memory only while the viewer is open.
const WATCH_TTL = Number(process.env.K7_WATCH_TTL) || 20000;
const irc = { sock: null, status: "off", joined: new Set(), pending: new Set(), timer: null, backoff: 2000, buf: "", pumping: false };
const watchers = new Map();   // login -> last time the dashboard asked for that chat
const chatBuf = new Map();    // login -> recent messages (memory only)
let chatSeq = 0;

// ---- beta: saved chat history (per channel, in your data folder) ----
const CHAT_KEEP = 500, CHAT_DAYS = 3;
const chatDirty = new Set();
const chatDir = () => (storeFile ? path.join(path.dirname(storeFile), "chat") : "");
const histFile = (login) => path.join(chatDir(), String(login).replace(/[^a-z0-9_]/g, "") + ".json");
function chatSave(login) {
  const buf = chatBuf.get(login), dir = chatDir();
  if (!buf || !dir) return;
  try {
    fs.mkdirSync(dir, { recursive: true });
    const cut = Date.now() - CHAT_DAYS * 86400000;
    const keep = buf.filter((m) => !m.system && m.t >= cut).slice(-CHAT_KEEP).map((m) => { const o = { ...m }; delete o.id; delete o.hist; return o; });
    fs.writeFileSync(histFile(login), JSON.stringify(keep));
  } catch (e) { /* not important */ }
}
function chatLoadSaved(login) {
  try {
    const dir = chatDir(); if (!dir) return [];
    const cut = Date.now() - CHAT_DAYS * 86400000;
    const a = JSON.parse(fs.readFileSync(histFile(login), "utf8"));
    return Array.isArray(a) ? a.filter((m) => m && typeof m.text === "string" && m.t >= cut) : [];
  } catch (e) { return []; }
}
function chatDrop(login) { chatSave(login); chatDirty.delete(login); chatBuf.delete(login); }
function chatClearAll() {
  for (const l of chatBuf.keys()) chatBuf.set(l, []);
  chatDirty.clear();
  try { const dir = chatDir(); if (dir) fs.rmSync(dir, { recursive: true, force: true }); } catch (e) {}
}
setInterval(() => { for (const l of chatDirty) chatSave(l); chatDirty.clear(); }, 5000).unref();
process.on("exit", () => { for (const l of chatDirty) chatSave(l); });
// Optional (off by default): fetch the last messages from a public "recent messages" service, only the channel name is sent.
const HISTORY_URL = process.env.K7_HISTORY_URL || "https://recent-messages.robotty.de/api/v2/recent-messages/";
async function chatRemote(login) {
  const r = await fetch(HISTORY_URL + encodeURIComponent(login) + "?limit=150", { signal: AbortSignal.timeout(4000), headers: { "User-Agent": "K7-BETA" } });
  if (!r.ok) throw new Error("HTTP " + r.status);
  const j = await r.json();
  return (Array.isArray(j.messages) ? j.messages : []).map((l) => { const p = parseChatLine(String(l)); return p && p.channel === login ? { ...p.msg, t: p.msg.t || Date.now() } : null; }).filter(Boolean);
}
const chatPreps = new Map();
function chatPrep(login) {          // loads saved (and optionally remote) messages before the chat shows up
  if (chatBuf.has(login)) return Promise.resolve();
  if (chatPreps.has(login)) return chatPreps.get(login);
  const p = (async () => {
    let msgs = chatLoadSaved(login);
    if (settings.chatRemote && !DEMO) {
      try { msgs = msgs.concat(await chatRemote(login)); } catch (e) { hist("chat history unavailable: " + e.message); }
    }
    const seen = new Set(), out = [];
    for (const m of msgs.sort((a, b) => a.t - b.t)) {
      const k = m.mid || (m.t + "|" + m.login + "|" + m.text);
      if (seen.has(k)) continue; seen.add(k); out.push(m);
    }
    if (!chatBuf.has(login)) chatBuf.set(login, out.slice(-CHAT_KEEP).map((m) => ({ emotes: [], badges: [], ...m, id: ++chatSeq, hist: true })));
  })().finally(() => chatPreps.delete(login));
  chatPreps.set(login, p);
  return p;
}

// ---- beta: close the stream window after N minutes ----
// Streams opened with a timer go to a separate browser profile (Chrome/Edge/Brave) that can be told to close that tab.
const CDP_PORT = Number(process.env.K7_CDP_PORT) || 9334;
const closeTimers = new Map();
function cdpBrowserPath() {
  if (process.env.K7_CDP_BROWSER) return process.env.K7_CDP_BROWSER;
  if (process.platform !== "win32") return null;
  const b = chosenBrowser();
  if (b) return BROWSERS[b.id].chromium ? b.path : null;     // Firefox chosen on purpose: cannot close tabs
  for (const id of ["chrome", "edge", "brave"]) { const p = findBrowser(id); if (p) return p; }
  return null;
}
const STREAM_BASE = process.env.K7_STREAM_BASE || "https://twitch.tv/";    // (the variable only exists so this can be tested)
const normUrl = (u) => String(u || "").toLowerCase().replace(/^https?:\/\/(www\.)?/, "").replace(/[?#].*$/, "").replace(/\/+$/, "");
function openStreamTimed(login, minutes) {
  const url = STREAM_BASE + login, exe = cdpBrowserPath();
  if (!exe) { hist("close-after needs Chrome, Edge or Brave: opened normally"); return openInBrowser(url); }
  try {
    const args = ["--user-data-dir=" + path.join(DATA_DIR, "stream-profile"), "--remote-debugging-port=" + CDP_PORT,
      "--remote-debugging-address=127.0.0.1", "--no-first-run", "--no-default-browser-check", "--new-window", ...(process.env.K7_CDP_ARGS ? process.env.K7_CDP_ARGS.split(" ") : []), url];
    const child = spawn(exe, args, { detached: true, stdio: "ignore" });
    child.on("error", () => {}); child.unref();
  } catch (e) { return openInBrowser(url); }
  clearTimeout(closeTimers.get(login));
  closeTimers.set(login, setTimeout(() => { closeTimers.delete(login); cdpClose(login); }, minutes * (Number(process.env.K7_CLOSE_UNIT) || 60000)));
}
async function cdpClose(login) {
  try {
    const base = "http://127.0.0.1:" + CDP_PORT;
    const list = await (await fetch(base + "/json/list", { signal: AbortSignal.timeout(3000) })).json();
    const want = normUrl(STREAM_BASE + login);
    const hits = list.filter((t) => t.type === "page" && normUrl(t.url) === want);
    for (const t of hits) await fetch(base + "/json/close/" + t.id, { signal: AbortSignal.timeout(3000) }).catch(() => {});
    hist(hits.length ? "closed stream window: " + login : "stream window already closed: " + login);
  } catch (e) { hist("could not close " + login + ": " + e.message); }
}

function ircSet(status) {
  if (irc.status !== status && status !== "off") hist("chat connection: " + status);
  irc.status = status;
}
function ircWanted() {
  if (!session || !session.user) return new Set();
  if (settings.presence) return new Set(channels.map((c) => c.login));
  return new Set(watchers.keys());
}
function ircStop() {
  clearTimeout(irc.timer); irc.timer = null;
  const s = irc.sock;
  irc.sock = null; irc.joined.clear(); irc.pending.clear(); irc.buf = ""; irc.status = "off"; irc.backoff = 2000;
  if (s) { try { s.write("QUIT\r\n"); s.end(); } catch (e) {} setTimeout(() => { try { s.destroy(); } catch (e) {} }, 500); }
}
function ircUpdate() {          // call whenever channels, settings or watched chats change
  if (!ircWanted().size) { if (irc.sock || irc.timer || irc.status !== "off") ircStop(); return; }
  if (!irc.sock && !irc.timer) return ircStart();
  ircSync();
}
function ircStart() {
  ircStop();
  if (!ircWanted().size) return;
  if (!DEMO && !/chat:read/.test(session.scopes || "")) { ircSet("needs-login"); return; }
  ircSet("connecting");
  const onConnect = () => sock.write(`CAP REQ :twitch.tv/tags twitch.tv/commands\r\nPASS oauth:${session.accessToken}\r\nNICK ${session.user.login}\r\n`);
  const sock = IRC_TLS
    ? tls.connect({ host: IRC_HOST, port: IRC_PORT, servername: IRC_HOST }, onConnect)
    : net.connect({ host: IRC_HOST, port: IRC_PORT }, onConnect);
  irc.sock = sock;
  sock.setEncoding("utf8");
  sock.on("data", (d) => {
    if (irc.sock !== sock) return;
    irc.buf += d;
    let i;
    while ((i = irc.buf.indexOf("\r\n")) >= 0) { const line = irc.buf.slice(0, i); irc.buf = irc.buf.slice(i + 2); ircLine(line); }
  });
  sock.on("error", () => {});
  sock.on("close", () => {
    if (irc.sock !== sock) return;
    irc.sock = null; irc.joined.clear(); irc.pending.clear(); irc.buf = "";
    if (session && ircWanted().size) {
      if (irc.status !== "auth-failed") irc.status = "connecting";
      irc.timer = setTimeout(() => { irc.timer = null; ircStart(); }, irc.backoff);
      irc.backoff = Math.min(irc.backoff * 2, 60000);
    } else irc.status = "off";
  });
}
function ircLine(line) {
  if (line.startsWith("PING")) return irc.sock.write("PONG" + line.slice(4) + "\r\n");
  if (/^(@\S+ )?:\S+ 001 /.test(line)) { ircSet("on"); irc.backoff = 2000; return ircSync(); }
  if (/ PRIVMSG #/.test(line)) return handleChat(line);
  if (/ NOTICE #/.test(line)) return handleNotice(line);
  if (/authentication failed|improperly formatted auth/i.test(line)) {
    ircSet("auth-failed");
    refreshOnce().catch(() => {});        // the token may be stale; retry with a fresh one
    try { irc.sock.destroy(); } catch (e) {}
  }
}
function ircSync() {
  if (!irc.sock || irc.status !== "on") return;
  const want = ircWanted();
  for (const l of [...irc.joined]) if (!want.has(l)) { irc.sock.write(`PART #${l}\r\n`); irc.joined.delete(l); }
  for (const l of [...irc.pending]) if (!want.has(l)) irc.pending.delete(l);
  for (const l of want) if (!irc.joined.has(l)) irc.pending.add(l);
  ircPump();
}
function ircPump() {            // Twitch allows 20 joins per 10 seconds; stay well under
  if (irc.pumping) return;
  irc.pumping = true;
  const step = () => {
    if (!irc.sock || irc.status !== "on") { irc.pumping = false; return; }
    const l = irc.pending.values().next().value;
    if (!l) { irc.pumping = false; return; }
    irc.pending.delete(l);
    irc.sock.write(`JOIN #${l}\r\n`);
    irc.joined.add(l);
    setTimeout(step, 700);
  };
  step();
}

// ---- reading chat (only for channels open in the dashboard viewer) ----
function parseTags(str) {
  const o = {};
  for (const kv of str.split(";")) {
    const i = kv.indexOf("=");
    const k = i < 0 ? kv : kv.slice(0, i);
    o[k] = (i < 0 ? "" : kv.slice(i + 1)).replace(/\\(.)/g, (m, c) => ({ s: " ", ":": ";", "\\": "\\", r: "\r", n: "\n" }[c] ?? c));
  }
  return o;
}
function parseEmotes(str) {     // "25:0-4,12-16/1902:6-10" -> [{id,start,end}]
  const out = [];
  for (const part of String(str || "").split("/")) {
    const [id, ranges] = part.split(":");
    if (!id || !ranges) continue;
    for (const r of ranges.split(",")) {
      const [a, b] = r.split("-").map(Number);
      if (Number.isFinite(a) && Number.isFinite(b)) out.push({ id, start: a, end: b });
    }
  }
  return out.sort((x, y) => x.start - y.start);
}
const mentions = [];          // recent messages that mention you (memory only, max 30)
let mentionRe = null, mentionKey = "";
function mentionRegex() {     // your name (with or without @) and your own alert words
  const words = [session && session.user ? session.user.login : "", session && session.user ? session.user.name : "", ...(settings.mentionWords || [])]
    .map((w) => String(w || "").trim()).filter(Boolean);
  const key = words.join("|").toLowerCase();
  if (key === mentionKey) return mentionRe;
  mentionKey = key;
  const uniq = [...new Set(words.map((w) => w.toLowerCase()))].map((w) => w.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"));
  mentionRe = uniq.length ? new RegExp("(?<![\\p{L}\\p{N}_])@?(?:" + uniq.join("|") + ")(?![\\p{L}\\p{N}_])", "iu") : null;
  return mentionRe;
}
function parseChatLine(line) {
  let tags = {}, rest = line;
  if (line[0] === "@") { const sp = line.indexOf(" "); tags = parseTags(line.slice(1, sp)); rest = line.slice(sp + 1); }
  const m = /^:([^!]+)![^ ]+ PRIVMSG #([^ ]+) :([\s\S]*)$/.exec(rest);
  if (!m) return null;
  const channel = m[2].toLowerCase();
  let text = m[3], action = false;
  const a = /^\x01ACTION ([\s\S]*?)\x01?$/.exec(text);
  if (a) { text = a[1]; action = true; }
  const me = session && session.user ? session.user.login.toLowerCase() : "";
  const mine = !!me && m[1].toLowerCase() === me;
  const re = mentionRegex();
  const replyToMe = !mine && !!me && String(tags["reply-parent-user-login"] || "").toLowerCase() === me;   // someone replied to YOUR message
  const mention = !mine && ((!!re && re.test(text)) || replyToMe);
  const msg = {
    name: tags["display-name"] || m[1], color: tags.color || "", mention, mid: String(tags.id || ""), login: m[1].toLowerCase(),
    text, action, emotes: parseEmotes(tags.emotes),
    badges: String(tags.badges || "").split(",").filter(Boolean).slice(0, 6),     // e.g. "moderator/1", "subscriber/12"
  };
  if (replyToMe) msg.reply = true;
  if (mine) msg.own = true;
  const ts = Number(tags["tmi-sent-ts"]); if (ts > 0) msg.t = ts;
  return { channel, mine, mention, replyToMe, msg };
}
function handleChat(line) {
  const p = parseChatLine(line);
  if (!p) return;
  const watched = watchers.has(p.channel);
  if (!watched && !p.mention) return;                 // nobody is reading this chat: drop it
  if (watched) pushChat(p.channel, p.msg);
  if (p.mention) {
    mentions.push({ id: ++chatSeq, t: Date.now(), channel: p.channel, name: p.msg.name, text: p.msg.text.slice(0, 300), reply: p.replyToMe });
    if (mentions.length > 30) mentions.shift();
  }
}
function pushChat(login, msg) {
  const buf = chatBuf.get(login) || [];
  buf.push({ id: ++chatSeq, t: Date.now(), emotes: [], badges: [], ...msg });
  if (buf.length > CHAT_KEEP) buf.splice(0, buf.length - CHAT_KEEP);
  chatBuf.set(login, buf);
  if (!msg.hist) chatDirty.add(login);
}
function handleNotice(line) {   // e.g. slow mode, followers-only, banned: shown to you as a system line
  const m = /NOTICE #([^ ]+) :([\s\S]*)$/.exec(line);
  if (m && watchers.has(m[1].toLowerCase())) pushChat(m[1].toLowerCase(), { system: true, text: m[2] });
}

// ---- sending: only when you type a message and press Send in the dashboard ----
const sent = [];                // timestamps, to stay under Twitch's rate limit
function chatSend(channel, text, replyTo) {
  channel = String(channel || "").toLowerCase();
  text = String(text || "").replace(/[\r\n]+/g, " ").trim();
  if (!watchers.has(channel)) return { ok: false, error: "open_chat" };
  if (!DEMO && !/chat:edit/.test(session.scopes || "")) return { ok: false, error: "need_relogin" };
  if (!irc.sock || irc.status !== "on" || !irc.joined.has(channel)) return { ok: false, error: "not_connected" };
  if (!text) return { ok: false, error: "empty" };
  if (text.length > 500) return { ok: false, error: "too_long" };
  let action = false;
  if (/^\/me\s/i.test(text)) { action = true; text = text.slice(4).trim(); if (!text) return { ok: false, error: "empty" }; }
  else if (text[0] === "/") return { ok: false, error: "no_commands" };
  const now = Date.now();
  while (sent.length && now - sent[0] > 30000) sent.shift();
  if (sent.length && now - sent[sent.length - 1] < 1100) return { ok: false, error: "slow_down" };
  if (sent.length >= 18) return { ok: false, error: "rate_limit" };
  sent.push(now);
  const reply = /^[0-9a-f-]{36}$/i.test(String(replyTo || "")) ? `@reply-parent-msg-id=${replyTo} ` : "";   // reply to one message
  irc.sock.write(`${reply}PRIVMSG #${channel} :${action ? `\x01ACTION ${text}\x01` : text}\r\n`);
  // Twitch does not echo your own message back, so show it here
  pushChat(channel, { name: session.user.name, color: "", text, action, own: true });
  hist(`message sent in #${channel}`);
  return { ok: true };
}
// ---------- emotes and badge pictures for the chat boxes (from Twitch, cached 10 minutes) ----------
const assetCache = new Map();
async function cachedAsset(key, fn) {
  const hit = assetCache.get(key);
  if (hit && Date.now() - hit.t < 600000) return hit.v;
  const v = await fn();
  assetCache.set(key, { t: Date.now(), v });
  return v;
}
const okImg = (u) => typeof u === "string" && u.startsWith("https://static-cdn.jtvnw.net/");
function clearAssets() { assetCache.clear(); }
async function chatAssets(channel) {
  channel = String(channel || "").toLowerCase();
  if (!channels.some((c) => c.login === channel)) return { ok: false };
  if (DEMO) return { ok: true, emotes: [], badges: {} };
  const emotes = [], badges = {};
  const global = await cachedAsset("global", async () => ({
    emotes: await api("chat/emotes/global").catch(() => []),
    badges: await api("chat/badges/global").catch(() => []),
  }));
  const mine = await cachedAsset("ch:" + channel, async () => {
    const u = (await lookupUsers([channel]).catch(() => []))[0];
    if (!u) return { emotes: [], badges: [] };
    return {
      emotes: await api("chat/emotes?broadcaster_id=" + encodeURIComponent(u.id)).catch(() => []),
      badges: await api("chat/badges?broadcaster_id=" + encodeURIComponent(u.id)).catch(() => []),
    };
  });
  // emotes YOU can use (your subscriptions, follower emotes...), grouped by the channel that owns them
  let usable = null, others_state = "need_login";
  if (/user:read:emotes/.test(String(session.scopes || ""))) {
    others_state = "ok";
    usable = await cachedAsset("user", async () => {
      const list = await apiPages("chat/emotes/user?user_id=" + encodeURIComponent(session.user.id));
      const owners = [...new Set(list.map((e) => e.owner_id).filter((o) => o && o !== "0"))].slice(0, 400);
      const names = {};
      for (let i = 0; i < owners.length; i += 100) {
        const us = await api("users?" + owners.slice(i, i + 100).map((o) => "id=" + encodeURIComponent(o)).join("&")).catch(() => []);
        for (const u of us) names[u.id] = u.display_name;
      }
      return list.map((e) => ({ id: e.id, n: e.name, o: e.owner_id, on: names[e.owner_id] || "", g: e.owner_id === "0" || e.emote_type === "globals" }));
    }).catch((e) => { hist("emotes you can use: failed: " + e.message); others_state = "failed"; return null; });   // failures are not cached
  }
  const canUse = usable ? new Set(usable.map((e) => e.id)) : null;
  for (const e of mine.emotes.slice(0, 600)) {
    if (!okImg(e.images && e.images.url_1x)) continue;
    if (canUse && !canUse.has(e.id)) continue;                      // only the ones you can actually use here
    emotes.push({ n: e.name, u: e.images.url_1x, c: 1 });
  }
  const mineIds = new Set(mine.emotes.map((e) => e.id));
  const others = {};
  if (usable) for (const e of usable) {
    if (e.g || mineIds.has(e.id) || !e.on) continue;
    (others[e.on] = others[e.on] || []).push({ n: e.n, u: `https://static-cdn.jtvnw.net/emoticons/v2/${encodeURIComponent(e.id)}/static/light/1.0`, o: e.on });
  }
  for (const name of Object.keys(others).sort((a, b) => a.localeCompare(b))) emotes.push(...others[name].slice(0, 100));
  for (const e of global.emotes.slice(0, 600)) if (okImg(e.images && e.images.url_1x)) emotes.push({ n: e.name, u: e.images.url_1x });
  for (const set of [...global.badges, ...mine.badges])   // the channel's own badges (e.g. subscriber) come last and win
    for (const v of set.versions || []) if (okImg(v.image_url_1x)) badges[set.set_id + "/" + v.id] = v.image_url_1x;
  return { ok: true, emotes, badges, canOthers: !!usable, othersState: others_state };
}
function actReorder(logins) {   // drag-and-drop order of your channel cards
  if (!Array.isArray(logins)) return { ok: false };
  const have = new Map(channels.map((c) => [c.login, c]));
  const seen = new Set(), next = [];
  for (const l of logins.map((x) => String(x).toLowerCase())) if (have.has(l) && !seen.has(l)) { seen.add(l); next.push(have.get(l)); }
  for (const c of channels) if (!seen.has(c.login)) next.push(c);
  channels = next;
  saveStore();
  return { ok: true };
}

function chatPoll(channel, after) {
  channel = String(channel || "").toLowerCase();
  if (!channels.some((c) => c.login === channel)) return { status: "unknown", messages: [] };
  if (!DEMO && !/chat:read/.test(session.scopes || "")) return { status: "needs-login", messages: [] };
  const isNew = !watchers.has(channel);
  if (isNew) {
    if (watchers.size >= 3) {                       // keep at most 3 chats open
      const oldest = [...watchers.entries()].sort((x, y) => x[1] - y[1])[0][0];
      watchers.delete(oldest); chatDrop(oldest);
    }
    if (!chatBuf.has(channel)) chatBuf.set(channel, []);
  }
  watchers.set(channel, Date.now());
  if (isNew) ircUpdate();
  const joined = irc.joined.has(channel);
  return { status: irc.status === "on" && joined ? "on" : irc.status === "on" ? "connecting" : irc.status,
           canWrite: DEMO || /chat:edit/.test(session.scopes || ""),
           messages: (chatBuf.get(channel) || []).filter((x) => x.id > (Number(after) || 0)) };
}
function chatClose(channel) {
  channel = String(channel || "").toLowerCase();
  if (watchers.delete(channel)) { chatDrop(channel); ircUpdate(); }
}
setInterval(() => {
  let changed = false;
  for (const [l, t] of watchers) if (Date.now() - t > WATCH_TTL) { watchers.delete(l); chatDrop(l); changed = true; }
  if (changed) ircUpdate();
}, 3000).unref();

// ---------- live checking ----------
let live = new Map();            // login -> {title, game, viewers, startedAt}
let wasLive = new Set();
let checking = false, lastError = "", nextCheckAt = 0, timer = null;
const events = [];
let eventId = 0;
function addEvent(type, login, extra = {}) {
  events.push({ id: ++eventId, t: Date.now(), type, login, ...extra });
  if (events.length > 60) events.shift();
}

function dayKey(d = new Date()) { return d.toLocaleDateString("en-CA"); }
function trackDaily() {       // remember how long each channel streamed today (only while this program is running)
  const now = Date.now(), day = dayKey();
  if (!daily[day]) {
    daily[day] = {};
    for (const k of Object.keys(daily).sort().slice(0, -7)) delete daily[k];
  }
  for (const [login, info] of live) {
    const list = (daily[day][login] = daily[day][login] || { sessions: [] }).sessions;
    const start = Date.parse(info.startedAt) || now;
    let ss = list.find((x) => x.s === start);
    if (!ss) { ss = { s: start, e: now, game: info.game || "", peak: 0 }; list.push(ss); }
    ss.e = now; ss.peak = Math.max(ss.peak, info.viewers || 0);
    if (info.game) ss.game = info.game;
  }
  saveStore();
}
function summaryJson() {
  const out = [], day = daily[dayKey()] || {}, startOfDay = new Date().setHours(0, 0, 0, 0);
  for (const c of channels) {
    const l = day[c.login]; if (!l || !l.sessions.length) continue;
    let ms = 0, peak = 0; const games = [];
    for (const x of l.sessions) {
      ms += Math.max(0, x.e - Math.max(x.s, startOfDay)); peak = Math.max(peak, x.peak || 0);
      if (x.game && !games.includes(x.game)) games.push(x.game);
    }
    out.push({ login: c.login, name: c.name, streams: l.sessions.length, minutes: Math.max(1, Math.round(ms / 60000)), games, peak, live: live.has(c.login) });
  }
  return out.sort((a, b) => b.minutes - a.minutes);
}

async function check() {
  if (checking || !session) return;
  checking = true;
  try {
    const next = new Map();
    if (DEMO) {
      const d = [
        ["rozy", "Just Chatting", "سوالف الليل مع الشباب", 1243, 134],
        ["r3aljinx", "Valorant", "رانكد مع الشلة | !discord", 87, 52],
      ];
      for (const [l, g, t, v, m] of d) if (channels.some((c) => c.login === l))
        next.set(l, { title: t, game: g, viewers: v, startedAt: new Date(Date.now() - m * 60000).toISOString() });
    } else {
      for (let i = 0; i < channels.length; i += 100) {
        const data = await api("streams?" + channels.slice(i, i + 100).map((c) => "user_login=" + encodeURIComponent(c.login)).join("&"));
        for (const s of data) {
          next.set(s.user_login.toLowerCase(), {
            title: s.title, game: s.game_name || "", viewers: s.viewer_count, startedAt: s.started_at,
          });
        }
      }
    }
    if (!session) return; // signed out while checking
    live = next;
    lastError = "";
    trackDaily();
    let changed = false;
    for (const [login, info] of live) {
      if (wasLive.has(login)) continue;
      const ch = channels.find((c) => c.login === login) || {};
      const fresh = announced[login] !== info.startedAt;      // false = we already announced this same broadcast before (e.g. before a restart)
      if (fresh) {
        addEvent("live", login, { game: info.game });
        log(`LIVE  ${login}  ${info.game}`);
        announced[login] = info.startedAt; changed = true;
        if (settings.sound && ch.sound !== false) process.stdout.write("\x07");
        if (settings.phone && ch.phone !== false) {
          sendPhone(`${ch.name || login} is live`, [info.game, info.title].filter(Boolean).join(" · "), "https://twitch.tv/" + login);
        }
      }
      if (settings.openBrowser && ch.open !== false && opened[login] !== info.startedAt) { openStream(login); opened[login] = info.startedAt; changed = true; }
    }
    wasLive = new Set(live.keys());
    for (const m of [announced, opened]) for (const l of Object.keys(m)) if (!channels.some((c) => c.login === l)) { delete m[l]; changed = true; }
    if (changed) saveStore();
  } catch (e) {
    if (!session) return;
    if (e.message !== lastError) addEvent("error", "", { text: e.message });
    lastError = e.message;
    log("! " + e.message + " (will retry)");
  } finally {
    checking = false;
  }
}
async function cycle() {
  clearTimeout(timer);
  if (!session) return;
  await check();
  if (!session) return;
  nextCheckAt = Date.now() + INTERVAL;
  timer = setTimeout(cycle, INTERVAL);
}

// ---------- sign in / sign out (Twitch Device Code flow) ----------
let loginAbort = 0;
async function startDevice(scopes) {
  const res = await fetch(ID_BASE + "oauth2/device", { method: "POST", headers: FORM, body: new URLSearchParams({ client_id: CLIENT_ID, scopes }) });
  let data = {};
  try { data = await res.json(); } catch (e) {}
  return { res, data };
}
function authFail(msg) {
  auth = { status: "loggedOut", error: msg, pending: null };
}
async function loginStart() {
  if (auth.status === "pending") return;
  auth = { status: "loggedOut", error: "", pending: null };
  const scopes = SCOPES;
  const { res, data } = await startDevice(scopes);
  if (!res.ok || !data.device_code) throw new Error(data.message || `Could not start sign-in (${res.status})`);

  const my = ++loginAbort;
  let wait = Math.max(3, data.interval || 5) * 1000;
  const expiresAt = Date.now() + (data.expires_in || 1800) * 1000;
  auth = { status: "pending", error: "", pending: { userCode: data.user_code, verificationUri: data.verification_uri, expiresAt, scopeUsed: scopes } };
  openInBrowser(data.verification_uri);

  const poll = async () => {
    if (my !== loginAbort) return;
    if (Date.now() > expiresAt) return authFail("code_timeout");
    try {
      const params = {
        client_id: CLIENT_ID, scopes, scope: scopes, device_code: data.device_code,
        grant_type: "urn:ietf:params:oauth:grant-type:device_code",
      };
      if (CLIENT_SECRET) params.client_secret = CLIENT_SECRET;
      const { res: r, data: t } = await tokenRequest(params);
      if (my !== loginAbort) return;
      if (r.ok && t.access_token) {
        session = { accessToken: t.access_token, refreshToken: t.refresh_token, expiresAt: Date.now() + (t.expires_in || 14400) * 1000, scopes, user: null };
        try {
          const me = (await api("users"))[0];
          session.user = { id: me.id, login: me.login, name: me.display_name, avatar: me.profile_image_url || "" };
        } catch (e2) {
          clearSession();
          return authFail("profile_failed:" + e2.message);
        }
        saveSession();
        return enterSession();
      }
      const msg = String(t.message || "");
      if (/authorization_pending/i.test(msg)) return setTimeout(poll, wait);
      if (/slow_down/i.test(msg)) { wait += 5000; return setTimeout(poll, wait); }
      if (/access_denied/i.test(msg)) return authFail("denied");
      return authFail("login_failed:" + (msg || r.status));
    } catch (e) {
      if (my !== loginAbort) return;
      setTimeout(poll, wait); // network hiccup, keep trying until the code expires
    }
  };
  setTimeout(poll, wait);
}
function loginCancel() {
  loginAbort++;
  auth = { status: "loggedOut", error: "", pending: null };
}
async function enterSession() {
  auth = { status: "loggedIn", error: "", pending: null };
  loadStore(session.user.id);
  clearAssets();
  log(`Signed in as ${session.user.login}`);
  hist("signed in as " + session.user.login);
  await fillMeta();
  ircUpdate();
  cycle();
}
async function logout() {
  loginAbort++;
  clearTimeout(timer);
  if (session && !DEMO) {
    try { await fetch(ID_BASE + "oauth2/revoke", { method: "POST", headers: FORM, body: new URLSearchParams({ client_id: CLIENT_ID, token: session.accessToken }) }); } catch (e) {}
  }
  clearSession(); resetData();
  auth = { status: "loggedOut", error: "", pending: null };
  log("Signed out.");
  hist("signed out by user");
}
async function boot() {
  hist(`start (pid ${process.pid}, ${BACKGROUND ? "background" : "manual"})`);
  if (DEMO) {
    session = { accessToken: "demo", refreshToken: "", expiresAt: 0, scopes: "chat:read", user: { id: "demo", login: "demo_user", name: "Demo User", avatar: "" } };
    return enterSession();
  }
  if (!session) { auth.status = "loggedOut"; hist("no saved session"); return; }
  hist("found saved session for " + (session.user ? session.user.login : "?"));
  try {
    const me = (await api("users"))[0];
    session.user = { id: me.id, login: me.login, name: me.display_name, avatar: me.profile_image_url || "" };
    saveSession();
  } catch (e) {
    if (!session) return;                 // session expired, already signed out
    if (!session.user) { clearSession(); auth.status = "loggedOut"; return; }
    log("! offline? " + e.message);       // keep the saved session and retry
  }
  await enterSession();
}

// ---------- actions used by the dashboard ----------
async function actAdd(text) {
  const names = extractNames(text);
  const result = { added: [], existing: [], notFound: [] };
  const fresh = [];
  for (const n of names) (channels.some((c) => c.login === n) ? result.existing : fresh).push(n);
  if (fresh.length) {
    let found = [];
    if (DEMO) found = fresh.map((n) => ({ login: n, display_name: n, profile_image_url: "" }));
    else found = await lookupUsers(fresh);
    const ok = new Set();
    for (const u of found) {
      const login = u.login.toLowerCase();
      ok.add(login);
      channels.push({ login, name: u.display_name || login, avatar: u.profile_image_url || "" });
      result.added.push(login);
      addEvent("added", login);
    }
    for (const n of fresh) if (!ok.has(n)) result.notFound.push(n);
    saveStore();
    if (result.added.length) { cycle(); ircUpdate(); }
  }
  return result;
}
function actRemove(login) {
  login = String(login || "").toLowerCase();
  if (!channels.some((c) => c.login === login)) return false;
  channels = channels.filter((c) => c.login !== login);
  live.delete(login); wasLive.delete(login);
  addEvent("removed", login);
  chatClose(login);
  saveStore();
  ircUpdate();
  return true;
}
function actSettings(body) {
  if (typeof body.openBrowser === "boolean") settings.openBrowser = body.openBrowser;
  if (typeof body.sound === "boolean") settings.sound = body.sound;
  if (typeof body.phone === "boolean") settings.phone = body.phone;
  if (typeof body.keepRunning === "boolean") settings.keepRunning = body.keepRunning;
  if (typeof body.browser === "string" && (body.browser === "default" || BROWSERS[body.browser])) settings.browser = body.browser;
  if (typeof body.mentionSound === "boolean") settings.mentionSound = body.mentionSound;
  if (typeof body.chatRemote === "boolean") settings.chatRemote = body.chatRemote;
  if (typeof body.onboarded === "boolean") settings.onboarded = body.onboarded;
  if (Array.isArray(body.templates)) {
    settings.templates = [...new Set(body.templates.map((w) => String(w).replace(/[\r\n]+/g, " ").trim().slice(0, 200)).filter(Boolean))].slice(0, 12);
  }
  if (Array.isArray(body.mentionWords)) {
    settings.mentionWords = [...new Set(body.mentionWords.map((w) => String(w).replace(/^@/, "").trim().slice(0, 30)).filter(Boolean))].slice(0, 10);
  }
  if (typeof body.presence === "boolean" && body.presence !== settings.presence) {
    settings.presence = body.presence;
    ircUpdate();
  }
  saveStore();
}

function actChannel(b) {      // per-channel alert switches: open the stream / phone notification / sound
  const c = channels.find((x) => x.login === String(b.login || "").toLowerCase());
  if (!c) return { ok: false };
  for (const k of ["open", "phone", "sound"]) if (typeof b[k] === "boolean") { if (b[k]) delete c[k]; else c[k] = false; }
  if (typeof b.pinned === "boolean") { if (b.pinned) c.pinned = true; else delete c.pinned; }
  if (b.closeMin !== undefined) { const n = Math.max(0, Math.min(240, Math.round(Number(b.closeMin) || 0))); if (n) c.closeMin = n; else delete c.closeMin; }
  saveStore();
  return { ok: true };
}

// ---------- start with Windows (Startup folder) ----------
const STARTUP_VBS = process.platform === "win32" && process.env.APPDATA
  ? path.join(process.env.APPDATA, "Microsoft", "Windows", "Start Menu", "Programs", "Startup", "K7 BETA.vbs") : "";
const autostartOn = () => !!STARTUP_VBS && fs.existsSync(STARTUP_VBS);
function setAutostart(on) {
  if (!STARTUP_VBS) return { ok: false, error: "windows_only" };
  try {
    if (on) fs.writeFileSync(STARTUP_VBS, `CreateObject("WScript.Shell").Run "wscript.exe ""${path.join(DIR, "k7_background.vbs")}""", 0, False\r\n`);
    else if (autostartOn()) fs.unlinkSync(STARTUP_VBS);
  } catch (e) { return { ok: false, error: "failed:" + e.message }; }
  hist("autostart " + (on ? "on" : "off"));
  return { ok: true, on: autostartOn() };
}

// ---------- tray icon (Windows): a small helper script that shows an icon next to the clock ----------
function startTray() {
  const ps = path.join(DIR, "k7_tray.ps1");
  if (process.platform !== "win32" || DEMO || process.env.K7_NO_TRAY || !fs.existsSync(ps)) return;
  try {
    const c = spawn("powershell.exe", ["-NoProfile", "-NoLogo", "-ExecutionPolicy", "Bypass", "-STA", "-WindowStyle", "Hidden", "-File", ps, "-Port", String(PORT)],
      { detached: true, stdio: "ignore", windowsHide: true });
    c.on("error", () => {});
    c.unref();
  } catch (e) { hist("tray failed: " + e.message); }
}

function stateJson() {
  const loggedIn = auth.status === "loggedIn" && session && session.user;
  return {
    auth: {
      status: auth.status,
      error: auth.error,
      user: loggedIn ? session.user : null,
      pending: auth.pending ? { userCode: auth.pending.userCode, verificationUri: auth.pending.verificationUri, scopeUsed: auth.pending.scopeUsed } : null,
    },
    channels: loggedIn ? channels.map((c) => ({ ...c, live: live.get(c.login) || null })) : [],
    settings: loggedIn ? settings : null,
    presence: loggedIn ? irc.status : "off",
    interval: INTERVAL / 1000,
    nextCheckIn: Math.max(0, Math.round((nextCheckAt - Date.now()) / 1000)),
    lastError,
    events: loggedIn ? events.slice(-30).reverse() : [],
    mentions: loggedIn ? mentions.slice(-20) : [],
    summary: loggedIn ? summaryJson() : [],
    version: VERSION,
    autostart: autostartOn(), canAutostart: !!STARTUP_VBS, browsers: installedBrowsers(),
    update: updateInfo ? { version: updateInfo.version, notes: updateInfo.notes || "" } : null,
  };
}

// ---------- updates (optional) ----------
// Only active when config.json has "updateUrl" (an https link to update.json made by make_update_manifest.js).
// It only tells you a new version exists. Nothing is downloaded until you press "Update now".
let updateInfo = null;
const UPDATE_FILES = new Set(["k7_notifier.js", "dashboard.html"]);
const newer = (a, b) => { const x = String(a).split(".").map(Number), y = String(b).split(".").map(Number);
  for (let i = 0; i < 3; i++) { if ((x[i] || 0) !== (y[i] || 0)) return (x[i] || 0) > (y[i] || 0); } return false; };
async function fetchLimited(url, maxBytes) {
  if (!/^https:\/\//i.test(url) && !(process.env.K7_TEST_HTTP && /^http:\/\/127\.0\.0\.1[:/]/.test(url))) throw new Error("update links must be https");
  const r = await fetch(url, { signal: AbortSignal.timeout(20000), redirect: "follow" });
  if (!r.ok) throw new Error("HTTP " + r.status);
  const buf = Buffer.from(await r.arrayBuffer());
  if (buf.length > maxBytes) throw new Error("file too large");
  return buf;
}
const bust = (url, tag) => url + (url.includes("?") ? "&" : "?") + "k7=" + tag;   // GitHub caches raw files for a few minutes; a new query string skips that cache
async function checkUpdate() {
  if (!UPDATE_URL || DEMO) return false;
  try {
    const m = JSON.parse((await fetchLimited(bust(UPDATE_URL, Date.now()), 100000)).toString("utf8"));
    updateInfo = m && /^\d+\.\d+\.\d+$/.test(String(m.version)) && newer(m.version, VERSION) ? { ...m, _url: UPDATE_URL } : null;
    if (updateInfo) hist("update available: " + updateInfo.version);
    return true;
  } catch (e) { hist("update check failed: " + e.message); return false; }
}
async function applyUpdate() {
  if (!updateInfo) return { ok: false, error: "no_update" };
  try {
    await checkUpdate();                           // re-read update.json first: it may have changed since it was fetched (e.g. two versions published in a row)
    if (!updateInfo) return { ok: false, error: "no_update" };
    const files = [];
    for (const [name, f] of Object.entries(updateInfo.files || {})) {
      if (!UPDATE_FILES.has(name)) continue;
      const buf = await fetchLimited(bust(String(f.url), String(f.sha256 || "").slice(0, 12)), 2000000);
      const sum = crypto.createHash("sha256").update(buf).digest("hex");
      if (sum !== String(f.sha256 || "").toLowerCase()) throw new Error("checksum mismatch for " + name);
      files.push({ name, buf });
    }
    if (!files.length) throw new Error("update has no files");
    for (const f of files) {                       // never install something that does not even parse
      if (!f.name.endsWith(".js")) continue;
      const tmp = path.join(DATA_DIR, "check_" + f.name);
      fs.writeFileSync(tmp, f.buf);
      const r = require("child_process").spawnSync(process.execPath, ["--check", tmp], { timeout: 15000 });
      try { fs.unlinkSync(tmp); } catch (e) {}
      if (r.status !== 0) throw new Error("downloaded file is broken");
    }
    for (const f of files) {
      const dest = path.join(DIR, f.name);
      try { fs.copyFileSync(dest, dest + ".bak"); } catch (e) {}
      fs.writeFileSync(dest + ".new", f.buf);
      fs.renameSync(dest + ".new", dest);
    }
    hist("updated to " + updateInfo.version);
    setTimeout(restartSelf, 400);
    return { ok: true };
  } catch (e) { hist("update failed: " + e.message); return { ok: false, error: "update_failed:" + e.message }; }
}
if (UPDATE_URL) { setTimeout(checkUpdate, 5000).unref(); setInterval(checkUpdate, 6 * 3600 * 1000).unref(); }

// ---------- launcher self-update ----------
// The desktop shortcut starts "K7 BETA.vbs". If that launcher is older than this version, replace it (it only ever contains the text below).
const LAUNCHER_VBS = [
  "' K7 BETA launcher: if the program is already running it just opens the dashboard again,",
  "' otherwise it starts the program hidden (no black window).",
  "Set fso = CreateObject(\"Scripting.FileSystemObject\")",
  "Set sh = CreateObject(\"WScript.Shell\")",
  "here = fso.GetParentFolderName(WScript.ScriptFullName)",
  "sh.CurrentDirectory = here",
  "On Error Resume Next",
  "Set http = CreateObject(\"WinHttp.WinHttpRequest.5.1\")",
  "http.SetTimeouts 1000, 1000, 2000, 2000",
  "http.Open \"POST\", \"http://127.0.0.1:7778/api/open-dashboard\", False",
  "http.SetRequestHeader \"X-K7\", \"1\"",
  "http.SetRequestHeader \"Content-Type\", \"application/json\"",
  "http.Send \"{}\"",
  "If Err.Number = 0 Then",
  "  If http.Status = 200 Then WScript.Quit 0",
  "End If",
  "Err.Clear",
  "On Error GoTo 0",
  "nodeExe = \"node\"",
  "If fso.FileExists(here & \"\\runtime\\node.exe\") Then",
  "  nodeExe = \"\"\"\" & here & \"\\runtime\\node.exe\"\"\"",
  "ElseIf fso.FileExists(\"C:\\Program Files\\nodejs\\node.exe\") Then",
  "  nodeExe = \"\"\"C:\\Program Files\\nodejs\\node.exe\"\"\"",
  "End If",
  "sh.Run \"cmd /c \"\"\" & nodeExe & \" k7_notifier.js > k7.log 2>&1\"\"\", 0, False"
].join("\r\n") + "\r\n";
function ensureLauncher() {
  if (process.platform !== "win32" || DEMO) return;
  try {
    const f = path.join(DIR, "K7 BETA.vbs");
    if (!fs.existsSync(f)) return;
    if (fs.readFileSync(f, "utf8") === LAUNCHER_VBS) return;
    fs.writeFileSync(f, LAUNCHER_VBS);
    hist("launcher updated");
  } catch (e) { /* not important */ }
}

// ---------- lifecycle: stop when the dashboard window is closed ----------
// Started by hand: closing the dashboard window stops the program (like closing the old black window),
// unless "keep running" is on. Started with --background (autostart): it always keeps running.
let lastSeen = Date.now();
let lastOpenReq = 0;      // the launcher asked a running copy to open the dashboard again
let liveStreams = 0;      // open dashboard windows (each keeps one connection open; it drops the moment the window closes)
function onDashboardClosed() {
  if (BACKGROUND) return;
  setTimeout(() => {
    const keep = auth.status === "loggedIn" && settings.keepRunning;
    if (liveStreams === 0 && Date.now() - lastOpenReq < 25000) return onDashboardClosed();   // a new window is being opened: wait for it
    if (liveStreams > 0 || Date.now() - lastSeen <= 6000) return;          // the dashboard is open again
    if (keep) { hist("dashboard closed, staying alive because \"keep running\" is on"); return; }
    log("Dashboard closed. Stopping."); hist("stopped: dashboard closed"); process.exit(0);
  }, 8000);
}
// Safety net: if the dashboard vanished without telling us (window killed, PC slept), stop after ~2 minutes of silence.
setInterval(() => {
  if (BACKGROUND || DEMO) return;
  const keep = auth.status === "loggedIn" && settings.keepRunning;
  if (!keep && liveStreams === 0 && Date.now() - lastSeen > 120000) { hist("stopped: no dashboard for 2 minutes"); process.exit(0); }
}, 15000);
function restartSelf() {
  const out = fs.openSync(path.join(DIR, "k7.log"), "a");
  const child = spawn(process.execPath, [__filename, ...process.argv.slice(2)], {
    cwd: DIR, detached: true, stdio: ["ignore", out, out], windowsHide: true, env: { ...process.env, K7_RESTART: "1" },
  });
  child.unref();
  log("Restarting.");
  setTimeout(() => process.exit(0), 300);
}

// ---------- web server ----------
function readBody(req) {
  return new Promise((resolve, reject) => {
    let data = "";
    req.on("data", (c) => { data += c; if (data.length > 20000) { reject(new Error("too large")); req.destroy(); } });
    req.on("end", () => { try { resolve(data ? JSON.parse(data) : {}); } catch (e) { reject(e); } });
  });
}
const send = (res, code, obj) => {
  res.writeHead(code, { "Content-Type": "application/json; charset=utf-8", "Cache-Control": "no-store" });
  res.end(JSON.stringify(obj));
};
const needLogin = () => auth.status === "loggedIn" && session && session.user;

const server = http.createServer(async (req, res) => {
  const okHosts = [`${HOST}:${PORT}`, `localhost:${PORT}`];
  if (!okHosts.includes(req.headers.host || "")) { res.writeHead(403); return res.end(); }
  const pathname = new URL(req.url, "http://x").pathname;
  try {
    if (req.method === "GET" && pathname === "/") {
      res.writeHead(200, { "Content-Type": "text/html; charset=utf-8", "Cache-Control": "no-store" });
      return res.end(fs.readFileSync(UI_FILE));
    }
    if (req.method === "GET" && pathname === "/api/live") {     // the dashboard holds this open; when it closes we know the window is gone
      res.writeHead(200, { "Content-Type": "text/event-stream", "Cache-Control": "no-store", Connection: "keep-alive" });
      res.write(":ok\n\n");
      liveStreams++; lastOpenReq = 0;     // the new window arrived
      const ka = setInterval(() => { try { res.write(":\n\n"); } catch (e) {} }, 10000);
      res.on("close", () => { clearInterval(ka); liveStreams = Math.max(0, liveStreams - 1); if (!liveStreams) onDashboardClosed(); });
      return;
    }
    if (req.method === "GET" && pathname === "/api/state") { lastSeen = Date.now(); return send(res, 200, stateJson()); }
    if (req.method === "POST" && pathname.startsWith("/api/")) {
      if (req.headers["x-k7"] !== "1") return send(res, 403, { error: "forbidden" });
      const body = await readBody(req);
      switch (pathname) {
        case "/api/login":
          try { await loginStart(); return send(res, 200, { ok: true }); }
          catch (e) { authFail(e.message); return send(res, 200, { ok: false, error: e.message }); }
        case "/api/login-open":
          if (auth.pending) openInBrowser(auth.pending.verificationUri);
          return send(res, 200, { ok: true });
        case "/api/login-cancel": loginCancel(); return send(res, 200, { ok: true });
        case "/api/logout": await logout(); return send(res, 200, { ok: true });
        case "/api/open-dashboard": lastOpenReq = lastSeen = Date.now(); openDashboard(); return send(res, 200, { ok: true });
        case "/api/closed": onDashboardClosed(); return send(res, 200, { ok: true });
        case "/api/check-update": { const ok = await checkUpdate(); return send(res, 200, { ok, version: VERSION, update: updateInfo ? { version: updateInfo.version } : null }); }
        case "/api/restart": send(res, 200, { ok: true }); return restartSelf();
        case "/api/quit": send(res, 200, { ok: true }); log("Closing."); return setTimeout(() => process.exit(0), 200);
      }
      if (!needLogin()) return send(res, 401, { error: "not signed in" });
      switch (pathname) {
        case "/api/chat": { const ch = String(body.channel || "").toLowerCase(); if (channels.some((c) => c.login === ch)) await chatPrep(ch); return send(res, 200, chatPoll(body.channel, body.after)); }
        case "/api/chat-clear": chatClearAll(); return send(res, 200, { ok: true });
        case "/api/chat-send": return send(res, 200, chatSend(body.channel, body.text, body.replyTo));
        case "/api/chat-assets": return send(res, 200, await chatAssets(body.channel));
        case "/api/reorder": return send(res, 200, actReorder(body.logins));
        case "/api/chat-close": chatClose(body.channel); return send(res, 200, { ok: true });
        case "/api/add": return send(res, 200, await actAdd(body.text));
        case "/api/remove": return send(res, 200, { ok: actRemove(body.login) });
        case "/api/settings": actSettings(body); return send(res, 200, settings);
        case "/api/open":
          if (body.login === "all") for (const l of live.keys()) { openStream(l); markOpened(l); }
          else for (const l of extractNames(body.login)) { openStream(l); markOpened(l); }
          return send(res, 200, { ok: true });
        case "/api/channel": return send(res, 200, actChannel(body));
        case "/api/autostart": return send(res, 200, setAutostart(!!body.enabled));
        case "/api/update": return send(res, 200, await applyUpdate());
        case "/api/check": cycle(); return send(res, 200, { ok: true });
        case "/api/phone-test": return send(res, 200, await sendPhone("K7 BETA", "Test notification. Your phone is connected.", `http://${HOST}:${PORT}/`));
        case "/api/phone-reset": settings.phoneTopic = defaultSettings().phoneTopic; saveStore(); return send(res, 200, settings);
      }
    }
    send(res, 404, { error: "not found" });
  } catch (e) {
    send(res, 500, { error: e.message });
  }
});

let listenTries = 0;
server.on("error", (e) => {
  if (e.code === "EADDRINUSE" && RESTARTED && listenTries++ < 25) return setTimeout(listen, 400);
  if (e.code === "EADDRINUSE") {
    if (BACKGROUND) return process.exit(0);
    console.log("K7 BETA is already running. Opening the dashboard.");
    openDashboard();
    setTimeout(() => process.exit(0), 1500);
  } else { console.log(e.message); process.exit(1); }
});

loadSession();
if (session && !DEMO) auth.status = "starting";   // show a loading screen, not the sign-in screen, while we restore the session
function listen() { server.listen(PORT, HOST); }
server.on("listening", () => {
  console.log("");
  console.log("  K7 BETA");
  console.log(`  Dashboard: http://${HOST}:${PORT}/`);
  console.log(BACKGROUND ? "  Running in the background." : "  Keep this window open (you can minimize it). Close it to stop.");
  console.log("");
  if (OPEN_DASHBOARD && !DEMO && !BACKGROUND && !RESTARTED) openDashboard();
  startTray();
  ensureLauncher();
  boot().catch((e) => log("! " + e.message));
});
listen();
