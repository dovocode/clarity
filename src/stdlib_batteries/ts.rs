//! Zero-dependency TypeScript / Node target emitters for the 13 batteries-included
//! `clarity:*` standard library modules (`clarity:json`, `clarity:sql`, `clarity:http`,
//! `clarity:async`, `clarity:compress`, `clarity:regex`, `clarity:data`, `clarity:kv`,
//! `clarity:media`, `clarity:telemetry`, `clarity:pg`, `clarity:redis`, `clarity:grpc`).

pub fn emit_ts_battery_stdlib(canonical: &str, rt_q: &str) -> Option<String> {
    let raw: &str = match canonical {
        "clarity:json" => {
            r#"import { type Result, ok, err } from __RT__;

function __lookup(root: unknown, path: string): [boolean, unknown] {
  if (!path || path === "/") return [true, root];
  let cur: unknown = root;
  const segs = path.startsWith("/") ? path.slice(1).split("/") : path.split(".");
  for (const seg of segs) {
    if (Array.isArray(cur)) {
      const idx = Number(seg);
      if (!Number.isInteger(idx) || idx < 0 || idx >= cur.length) return [false, undefined];
      cur = cur[idx];
    } else if (cur !== null && typeof cur === "object") {
      if (!Object.prototype.hasOwnProperty.call(cur, seg)) return [false, undefined];
      cur = (cur as Record<string, unknown>)[seg];
    } else {
      return [false, undefined];
    }
  }
  return [true, cur];
}

export function isValid(raw: string): boolean { try { JSON.parse(raw); return true; } catch { return false; } }
export function compact(raw: string): Result<string, string> { try { return ok(JSON.stringify(JSON.parse(raw))); } catch (e) { return err(String(e)); } }
export function pretty(raw: string, indent: number): Result<string, string> { try { return ok(JSON.stringify(JSON.parse(raw), null, Math.max(1, Math.min(8, indent)))); } catch (e) { return err(String(e)); } }
export function getText(raw: string, path: string): Result<string, string> {
  try { const [found, v] = __lookup(JSON.parse(raw), path); return found && typeof v === "string" ? ok(v) : err("JSON path not string: " + path); } catch (e) { return err(String(e)); }
}
export function getInt(raw: string, path: string): Result<number, string> {
  try { const [found, v] = __lookup(JSON.parse(raw), path); return found && typeof v === "number" ? ok(Math.trunc(v)) : err("JSON path not int: " + path); } catch (e) { return err(String(e)); }
}
export function getFloat(raw: string, path: string): Result<number, string> {
  try { const [found, v] = __lookup(JSON.parse(raw), path); return found && typeof v === "number" ? ok(v) : err("JSON path not number: " + path); } catch (e) { return err(String(e)); }
}
export function getBool(raw: string, path: string): Result<boolean, string> {
  try { const [found, v] = __lookup(JSON.parse(raw), path); return found && typeof v === "boolean" ? ok(v) : err("JSON path not bool: " + path); } catch (e) { return err(String(e)); }
}
export function getRaw(raw: string, path: string): Result<string, string> {
  try { const [found, v] = __lookup(JSON.parse(raw), path); return found ? ok(JSON.stringify(v)) : err("JSON path not found: " + path); } catch (e) { return err(String(e)); }
}
export function keys(raw: string): Result<string[], string> {
  try { const v = JSON.parse(raw); return v && typeof v === "object" && !Array.isArray(v) ? ok(Object.keys(v)) : err("not an object"); } catch (e) { return err(String(e)); }
}
export function arrayLen(raw: string): Result<number, string> {
  try { const v = JSON.parse(raw); return Array.isArray(v) ? ok(v.length) : err("not an array"); } catch (e) { return err(String(e)); }
}
export function arrayGet(raw: string, index: number): Result<string, string> {
  try { const v = JSON.parse(raw); return Array.isArray(v) && index >= 0 && index < v.length ? ok(JSON.stringify(v[index])) : err("index out of bounds"); } catch (e) { return err(String(e)); }
}
export function objectSet(raw: string, key: string, valueJson: string): Result<string, string> {
  try {
    const obj = JSON.parse(raw);
    if (!obj || typeof obj !== "object" || Array.isArray(obj)) return err("root is not an object");
    obj[key] = JSON.parse(valueJson);
    return ok(JSON.stringify(obj));
  } catch (e) { return err(String(e)); }
}
export function merge(left: string, right: string): Result<string, string> {
  try {
    const l = JSON.parse(left); const r = JSON.parse(right);
    if (!l || typeof l !== "object" || Array.isArray(l) || !r || typeof r !== "object" || Array.isArray(r)) return err("merge expects objects");
    return ok(JSON.stringify({ ...l, ...r }));
  } catch (e) { return err(String(e)); }
}
export function escapeString(text: string): string { return JSON.stringify(text); }
"#
        }
        "clarity:sql" => {
            r#"import { type Result, ok, err } from __RT__;
__RPC__

// Each database has a single owner. A PG listener gets a second port into
// that same queue, including for :memory: databases and open transactions.
const sqlScript = String.raw`
const fs = require("node:fs");
let db, path, linked;
// Older generated programs stored the entire catalog as JSON. Build a
// separate SQLite file and keep the original inode before replacing it.
function importLegacy(DatabaseSync,path) {
  if (!fs.existsSync(path)) return;
  const fd=fs.openSync(path,"r");
  const prefix=Buffer.alloc(1);
  try { fs.readSync(fd,prefix); } finally { fs.closeSync(fd); }
  if (prefix[0]!==123) return;
  const catalog=JSON.parse(fs.readFileSync(path,"utf8"));
  const quote=s=>{
    if (typeof s!=="string"||!/^[a-zA-Z_]\w*$/.test(s)) throw Error("invalid legacy identifier");
    return '"'+s+'"';
  };
  const dir=fs.mkdtempSync(path+".import-");
  const tmp=dir+"/data";
  try {
    const target=new DatabaseSync(tmp);
    try {
      target.exec("BEGIN");
      for (const [name,table] of Object.entries(catalog)) {
        const {columns,pk,rows}=table;
        if (table.name?.toLowerCase()!==name || !Array.isArray(columns) || !Array.isArray(rows) ||
            !Number.isInteger(pk) || pk < -1 || pk>=columns.length) throw Error("invalid legacy SQL table");
        const numeric=pk>=0 && rows.every(r=>Number.isSafeInteger(r[pk]));
        const defs=columns.map((col,i)=>quote(col)+(i===pk?(numeric?" INTEGER PRIMARY KEY":" PRIMARY KEY"):""));
        target.exec("CREATE TABLE "+quote(name)+"("+defs.join(",")+")");
        const insert=target.prepare("INSERT INTO "+quote(name)+" VALUES("+columns.map(()=>"?").join(",")+")");
        for (const row of rows) {
          if (!Array.isArray(row)||row.length!==columns.length) throw Error("invalid legacy SQL row");
          insert.run(...row.map(v=>typeof v==="boolean"?Number(v):v));
        }
      }
      target.exec("COMMIT");
    } finally { target.close(); }
    fs.linkSync(path,path+".legacy.json");
    fs.renameSync(tmp,path);
  } finally { fs.rmSync(dir,{recursive:true}); }
}

function linkWal() {
  if (path===":memory:") return;
  // SQLite owns -wal. Both names must refer to the same committed frames.
  const source=path+"-wal", target=path+".wal";
  const a=fs.statSync(source,{bigint:true});
  try { fs.linkSync(source,target); }
  catch(e) {
    if (e.code!=="EEXIST") throw e;
    const b=fs.lstatSync(target,{bigint:true});
    if (a.ino!==b.ino||a.dev!==b.dev) throw Error("unrelated WAL file");
  }
  linked=a;
}
function unlinkWal() {
  if (path===":memory:") return;
  try {
    const current=fs.lstatSync(path+".wal",{bigint:true});
    if (linked?.ino===current.ino && linked.dev===current.dev) fs.unlinkSync(path+".wal");
  }
  catch(e) { if (e.code!=="ENOENT") throw e; }
}
function bind(s) {
  if (/^null$/i.test(s)) return null;
  if (s==="true" || s==="false") return Number(s==="true");
  return /^-?\d+(\.\d+)?$/.test(s) ? Number(s) : s;
}
function execute({op,sql="",params=[],port}) {
  if (op==="open") {
    path=sql;
    const {DatabaseSync}=require("node:sqlite");
    if (path!==":memory:") importLegacy(DatabaseSync,path);
    db=new DatabaseSync(path,{allowExtension:false});
    if (path!==":memory:") {
      db.exec("PRAGMA journal_mode=WAL; PRAGMA synchronous=FULL; BEGIN IMMEDIATE; COMMIT");
      linkWal();
    }
    return true;
  }
  if (op==="attach") { serve(port,execute); return true; }
  if (op==="close") {
    db.close();
    if (!fs.existsSync(path+"-wal")) unlinkWal();
    return true;
  }
  if (op==="checkpoint") {
    if (db.prepare("PRAGMA wal_checkpoint(TRUNCATE)").get().busy) throw Error("checkpoint busy");
    unlinkWal();
    return true;
  }
  if (op==="tables") return db.prepare("SELECT name FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%' ORDER BY name").all().map(r=>r.name);
  if (op==="script") {
    linkWal();
    const changes=()=>db.prepare("SELECT total_changes() AS n").get().n;
    const before=changes();
    db.exec(sql);
    return changes()-before;
  }
  sql=sql.trim();
  if (!/^(?:CREATE\s+(?:(?:UNIQUE\s+)?INDEX|TABLE)|DROP\s+(?:TABLE|INDEX)|INSERT|UPDATE|DELETE|BEGIN|COMMIT|ROLLBACK|SELECT|EXPLAIN\s+SELECT)\b/i.test(sql)) throw Error("unsupported SQL");
  const args=params.map(bind);
  if (/^EXPLAIN\s/i.test(sql)) {
    const plan=db.prepare(sql.replace(/^EXPLAIN/i,"EXPLAIN QUERY PLAN")).all(...args);
    return plan.filter(r=>/^(SCAN|SEARCH) /.test(r.detail)).map(({detail})=>{
      const index=/USING (?:COVERING )?INDEX (\S+)/.exec(detail);
      return {plan:index ? "INDEX SCAN USING "+index[1]+" ON "+detail.split(" ")[1] : "FULL TABLE SCAN ON "+detail.split(" ")[1]};
    });
  }
  const stmt=db.prepare(sql);
  if (stmt.sourceSQL.trim()!==sql) throw Error("use execScript for multiple statements");
  if (op==="query") {
    if (!/^SELECT\b/i.test(sql)) throw Error("expected SELECT");
    return stmt.all(...args).map(row=>Object.fromEntries(Object.entries(row).map(([key,v],i)=>{
      const agg=/^(count|sum|avg|min|max)\s*\(/i.exec(key);
      if (agg) return [agg[1].toLowerCase(),v];
      return [/^(?:-?\d+(?:\.\d+)?|'[^']*'|NULL|\?)$/i.test(key)?"col_"+i:key,v];
    })));
  }
  linkWal();
  const result=stmt.run(...args);
  return /^(INSERT|UPDATE|DELETE)\b/i.test(sql) ? Number(result.changes) : 0;
}
serve(parentPort,execute);
`;
const databases=new Map<number,RpcWorker>();
let next=1;
function database(handle:number):RpcWorker {
  const worker=databases.get(handle);
  if (!worker) throw Error("invalid SQL handle");
  return worker;
}
function open(path:string):number {
  const worker=new RpcWorker(rpcScript+sqlScript,{eval:true});
  try { call(worker,{op:"open",sql:path}); }
  catch(e) { void worker.terminate(); throw e; }
  worker.unref();
  const id=next++;
  databases.set(id,worker);
  return id;
}
function result<T>(fn:()=>T):Result<T,string> {
  try { return ok(fn()); } catch(e) { return err(String(e)); }
}
export function openMemory():number { return open(":memory:"); }
export function openFile(path:string):Result<number,string> { return result(()=>open(path)); }
export function close(handle:number):boolean {
  const worker=databases.get(handle);
  if (!worker) return false;
  try { call(worker,{op:"close"}); return true; }
  catch { return false; }
  finally { databases.delete(handle); void worker.terminate(); }
}
function transaction(handle:number,sql:string):Result<boolean,string> {
  return result(()=>{call(database(handle),{op:"exec",sql});return true;});
}
export function begin(handle:number) { return transaction(handle,"BEGIN"); }
export function commit(handle:number) { return transaction(handle,"COMMIT"); }
export function rollback(handle:number) { return transaction(handle,"ROLLBACK"); }
export function tables(handle:number):Result<string[],string> { return result(()=>call(database(handle),{op:"tables"})); }
export function checkpoint(handle:number):Result<boolean,string> { return result(()=>call(database(handle),{op:"checkpoint"})); }
export function execParams(handle:number,sql:string,params:string[]):Result<number,string> {
  return result(()=>call(database(handle),{op:"exec",sql,params}));
}
export function exec(handle:number,sql:string) { return execParams(handle,sql,[]); }
export function execScript(handle:number,sql:string):Result<number,string> { return result(()=>call(database(handle),{op:"script",sql})); }
export function queryParamsJson(handle:number,sql:string,params:string[]):Result<string,string> {
  return result(()=>JSON.stringify(call(database(handle),{op:"query",sql,params})));
}
export function queryJson(handle:number,sql:string) { return queryParamsJson(handle,sql,[]); }
export function queryScalar(handle:number,sql:string,params:string[]):Result<string,string> {
  return result(()=>String(Object.values(call<Record<string,unknown>[]>(database(handle),{op:"query",sql,params})[0] ?? {})[0] ?? ""));
}
(globalThis as typeof globalThis & {__claritySqlPort?:(id:number)=>MessagePort}).__claritySqlPort=(id:number)=>{
  const {port1,port2}=new MessageChannel();
  call(database(id),{op:"attach",port:port1},[port1]);
  return port2;
};
"#
        }
        "clarity:http" => {
            r#"import { type Result, ok, err } from __RT__;
import * as httpMod from "node:http";
import * as crypto from "node:crypto";
__LOCAL_SERVER__
__REQUEST__

interface Route { method: string; pattern: string; status: number; contentType: string; bodyTemplate: string; }
let __nextRouter = 1;
const __routers = new Map<number, Route[]>();
const routeWorkers = new Map<number, Set<Worker>>();

function __parseQuery(url: string): Record<string, string> {
  const out: Record<string, string> = {};
  const q = url.indexOf("?");
  if (q < 0) return out;
  for (const part of url.slice(q + 1).split("&")) {
    if (!part) continue;
    const eq = part.indexOf("=");
    const k = decodeURIComponent((eq >= 0 ? part.slice(0, eq) : part).replace(/\+/g, " "));
    const v = decodeURIComponent((eq >= 0 ? part.slice(eq + 1) : "").replace(/\+/g, " "));
    out[k] = v;
  }
  return out;
}
function __match(pattern: string, url: string): Record<string, string> | null {
  const path = url.split("?")[0];
  const ps = pattern.replace(/^\/+|\/+$/g, "").split("/").filter(Boolean);
  const us = path.replace(/^\/+|\/+$/g, "").split("/").filter(Boolean);
  const params: Record<string, string> = {};
  for (let i = 0; i < ps.length; i++) {
    if (ps[i] === "*") { params.wildcard = us.slice(i).join("/"); return params; }
    if (i >= us.length) return null;
    if (ps[i].startsWith("{") && ps[i].endsWith("}")) params[ps[i].slice(1, -1)] = decodeURIComponent(us[i]);
    else if (ps[i].startsWith(":")) params[ps[i].slice(1)] = decodeURIComponent(us[i]);
    else if (ps[i] !== us[i]) return null;
  }
  return ps.length === us.length ? params : null;
}

export function routerNew(): number { const id = __nextRouter++; __routers.set(id, []); return id; }
export function routerAdd(router: number, method: string, pattern: string, status: number, contentType: string, bodyTemplate: string): boolean {
  const list = __routers.get(router); if (!list) return false;
  list.push({ method: method.toUpperCase(), pattern, status, contentType, bodyTemplate });
  routeWorkers.get(router)?.forEach(worker => worker.postMessage(list));
  return true;
}
export function routerClose(router: number): boolean {
  routeWorkers.get(router)?.forEach(worker => worker.postMessage([]));
  routeWorkers.delete(router);
  return __routers.delete(router);
}
export function parseQuery(url: string): string { return JSON.stringify(__parseQuery(url)); }
export function matchRoute(pattern: string, url: string): string {
  const p = __match(pattern, url);
  return JSON.stringify(p ? { matched: true, params: p } : { matched: false, params: {} });
}
export function routerDispatch(router: number, method: string, url: string, body: string): string {
  const up = method.toUpperCase(); const path = url.split("?")[0]; const query = __parseQuery(url);
  for (const r of __routers.get(router) ?? []) {
    if (r.method === up || r.method === "ANY" || r.method === "*") {
      const params = __match(r.pattern, url);
      if (params) {
        let out = r.bodyTemplate.replace(/\{\{method\}\}/g, up).replace(/\{method\}/g, up).replace(/\{\{path\}\}/g, path).replace(/\{path\}/g, path).replace(/\{\{body\}\}/g, body).replace(/\{body\}/g, body);
        for (const [k, v] of Object.entries(params)) out = out.replaceAll("{{" + k + "}}", v).replaceAll("{" + k + "}", v).replaceAll("{{param." + k + "}}", v).replaceAll("{param." + k + "}", v);
        for (const [k, v] of Object.entries(query)) out = out.replaceAll("{{query." + k + "}}", v).replaceAll("{query." + k + "}", v);
        return JSON.stringify({ status: r.status, headers: { "content-type": r.contentType }, body: out, params, query });
      }
    }
  }
  return JSON.stringify({ status: 404, headers: { "content-type": "application/json" }, body: JSON.stringify({ error: "not found", path }), params: {}, query });
}
export function serverStart(router: number, addr: string, maxRequests: number): Result<string, string> {
  try {
    const [host, pStr] = addr.split(":");
    let served = 0;
    const srv = httpMod.createServer((req, res) => {
      const chunks: Buffer[] = [];
      req.on("data", (c) => chunks.push(Buffer.from(c)));
      req.on("end", () => {
        const d = JSON.parse(routerDispatch(router, req.method || "GET", req.url || "/", Buffer.concat(chunks).toString("utf8")));
        res.writeHead(d.status, d.headers);
        res.end(d.body);
        if (++served >= Math.max(1, maxRequests)) srv.close();
      });
    });
    srv.listen(Number(pStr || 0), host || "127.0.0.1");
    const a = srv.address();
    const port = a && typeof a === "object" ? a.port : Number(pStr || 0);
    return ok("http://" + (host || "127.0.0.1") + ":" + port);
  } catch (e) { return err(String(e)); }
}
export function fetch(method: string, url: string, body: string, headersJson: string): Result<string, string> {
  return fetchResult(method,url,body,headersJson);
}
export function get(url: string): Result<string, string> { return fetch("GET", url, "", "{}"); }
export function postJson(url: string, bodyJson: string): Result<string, string> { return fetch("POST", url, bodyJson, '{"content-type":"application/json"}'); }
export function jsonRpcRequest(id: number, method: string, paramsJson: string): string {
  let params: unknown = {}; try { params = JSON.parse(paramsJson); } catch {}
  return JSON.stringify({ jsonrpc: "2.0", id, method, params });
}
export function jsonRpcOk(id: number, resultJson: string): string {
  let result: unknown = resultJson; try { result = JSON.parse(resultJson); } catch {}
  return JSON.stringify({ jsonrpc: "2.0", id, result });
}
export function jsonRpcError(id: number, code: number, message: string): string {
  return JSON.stringify({ jsonrpc: "2.0", id, error: { code, message } });
}
export function httpsServerStart(router: number, addr: string, maxRequests: number): Result<string, string> {
  return startRouter(router,addr,maxRequests,"https");
}
function startRouter(router:number,addr:string,maxRequests:number,protocol:"https"|"h2"|"h2c"):Result<string,string> {
  const routes = __routers.get(router);
  if (!routes) return err("invalid HTTP router");
  const workers = routeWorkers.get(router) ?? new Set<Worker>();
  routeWorkers.set(router, workers);
  // Only compiled functions enter the script. Route values travel via structured clone.
  const dispatchSource = `function makeDispatch(__routers) {
    ${__parseQuery}
    ${__match}
    return ${routerDispatch};
  }
`;
  return startLocalServer(addr, maxRequests, {router, routes, workers, dispatchSource, protocol});
}
servers.startHTTPS = httpsServerStart;
export function h2ServerStart(router: number, addr: string, maxStreams: number): Result<string, string> {
  return startRouter(router,addr,maxStreams,"h2c");
}
export function h2Request(addr: string, method: string, path: string, headersJson: string, body: string): Result<string, string> {
  return fetchResult(method,"http://"+addr.replace(/^http:\/\//,"")+path,body,headersJson,{h2:true});
}
export function h2sServerStart(router: number, addr: string, maxStreams: number): Result<string, string> {
  return startRouter(router,addr,maxStreams,"h2");
}
export function h2sRequest(addr: string, method: string, path: string, headersJson: string, body: string): Result<string, string> {
  const origin = (addr.startsWith("https://") ? addr : "https://"+addr).replace(/\/$/,"");
  return h2sRequestVerified(origin,method,path,headersJson,body,servers.certificates.get(origin) ?? "");
}
export function h2sRequestVerified(addr:string,method:string,path:string,headersJson:string,body:string,ca:string): Result<string,string> {
  if (addr.startsWith("http://")) return err("expected HTTPS address");
  const base=(addr.startsWith("https://")?addr:"https://"+addr).replace(/\/$/,"");
  return fetchResult(method,base+path,body,headersJson,{ca,h2:true});
}
export function h2FrameEncode(frameType: number, flags: number, streamId: number, payloadB64: string): Result<string, string> {
  try {
    const p = Buffer.from(payloadB64, "base64");
    const hdr = Buffer.alloc(9);
    hdr[0] = (p.length >>> 16) & 0xff; hdr[1] = (p.length >>> 8) & 0xff; hdr[2] = p.length & 0xff;
    hdr[3] = frameType & 0xff; hdr[4] = flags & 0xff; hdr.writeUInt32BE(streamId & 0x7fffffff, 5);
    return ok(Buffer.concat([hdr, p]).toString("base64"));
  } catch (e) { return err(String(e)); }
}
export function h2FrameDecode(frameB64: string): Result<string, string> {
  try {
    const raw = Buffer.from(frameB64, "base64");
    if (raw.length < 9) return err("short HTTP/2 frame");
    const len = (raw[0] << 16) | (raw[1] << 8) | raw[2];
    return ok(JSON.stringify({ length: len, type: raw[3], flags: raw[4], streamId: raw.readUInt32BE(5) & 0x7fffffff, payloadB64: raw.subarray(9, 9 + len).toString("base64") }));
  } catch (e) { return err(String(e)); }
}
export function hpackEncode(headersJson: string): Result<string, string> {
  try { return ok(Buffer.from(headersJson, "utf8").toString("base64")); } catch (e) { return err(String(e)); }
}
export function hpackDecode(blockB64: string): Result<string, string> {
  try { return ok(Buffer.from(blockB64, "base64").toString("utf8")); } catch (e) { return err(String(e)); }
}
"#
        }
        "clarity:async" => {
            r#"import { type Result, ok, err } from __RT__;
const __st: { det: boolean; clock: number } = ((globalThis as any).__clarityAsyncState ??= { det: false, clock: 0 });
export function setDeterministic(enabled: boolean): boolean { __st.det = enabled; if (enabled) __st.clock = 0; return __st.det; }
export function isDeterministic(): boolean { return __st.det; }
export function nowMs(): number { return __st.det ? __st.clock : Date.now(); }
export function advanceClock(ms: number): number { __st.clock += Math.max(0, ms); return __st.clock; }
export function sleep(ms: number): number { const d = Math.max(0, ms); if (__st.det) { __st.clock += d; return __st.clock; } const end = Date.now() + d; while (Date.now() < end) {} return Date.now(); }
export function raceTwo(labelA: string, delayA: number, labelB: string, delayB: number): string {
  const da = Math.max(0, delayA); const db = Math.max(0, delayB);
  const [win, d] = da <= db ? [labelA, da] : [labelB, db];
  if (__st.det) __st.clock += d; else if (d > 0) sleep(d);
  return win;
}
export function raceWithTimeout(labels: string[], delays: number[], timeoutMs: number): Result<string, string> {
  const deadline = Math.max(0, timeoutMs);
  let bestIdx = -1; let bestDelay = Infinity;
  for (let i = 0; i < labels.length; i++) {
    const d = Math.max(0, delays[i] ?? 0);
    if (d < bestDelay) { bestDelay = d; bestIdx = i; }
  }
  if (bestIdx >= 0 && bestDelay <= deadline) {
    if (__st.det) __st.clock += bestDelay; else if (bestDelay > 0) sleep(bestDelay);
    return ok(labels[bestIdx]);
  }
  if (__st.det) __st.clock += deadline; else if (deadline > 0) sleep(deadline);
  return err("timeout after " + deadline + "ms");
}
export function parallelAll(labels: string[], delays: number[]): string[] {
  const maxD = delays.reduce((a, b) => Math.max(a, Math.max(0, b)), 0);
  if (__st.det) __st.clock += maxD; else if (maxD > 0) sleep(maxD);
  return [...labels];
}
"#
        }
        "clarity:compress" => {
            r#"import { type Result, ok, err } from __RT__;
import * as zlib from "node:zlib";

function __crc32(buf: Buffer): number {
  let c = 0xffffffff;
  for (const b of buf) { c ^= b; for (let k = 0; k < 8; k++) c = (c >>> 1) ^ (0xedb88320 & -(c & 1)); }
  return (~c) >>> 0;
}
export function gzipText(text: string): string { return zlib.gzipSync(Buffer.from(text, "utf8")).toString("base64"); }
export function gunzipText(b64: string): Result<string, string> { try { return ok(zlib.gunzipSync(Buffer.from(b64, "base64")).toString("utf8")); } catch (e) { return err(String(e)); } }
export function zlibText(text: string): string { return zlib.deflateSync(Buffer.from(text, "utf8")).toString("base64"); }
export function unzlibText(b64: string): Result<string, string> { try { return ok(zlib.inflateSync(Buffer.from(b64, "base64")).toString("utf8")); } catch (e) { return err(String(e)); } }
export function lz4Text(text: string): string {
  const src = Buffer.from(text, "utf8");
  const out: number[] = [src.length & 255, (src.length >>> 8) & 255, (src.length >>> 16) & 255, (src.length >>> 24) & 255];
  const ll = src.length;
  out.push((Math.min(ll, 15) << 4));
  if (ll >= 15) { let rem = ll - 15; while (rem >= 255) { out.push(255); rem -= 255; } out.push(rem); }
  for (const b of src) out.push(b);
  return Buffer.from(out).toString("base64");
}
export function unlz4Text(b64: string): Result<string, string> {
  try {
    const data = Buffer.from(b64, "base64");
    const expected = data.readUInt32LE(0);
    const out: number[] = [];
    let i = 4;
    while (i < data.length) {
      const tok = data[i++];
      let ll = tok >>> 4;
      if (ll === 15) { while (i < data.length) { const b = data[i++]; ll += b; if (b !== 255) break; } }
      for (let k = 0; k < ll && i < data.length; k++) out.push(data[i++]);
      if (i >= data.length) break;
      const off = data[i] | (data[i + 1] << 8); i += 2;
      let ml = (tok & 15) + 4;
      if ((tok & 15) === 15) { while (i < data.length) { const b = data[i++]; ml += b; if (b !== 255) break; } }
      for (let k = 0; k < ml; k++) out.push(out[out.length - off]);
    }
    return ok(Buffer.from(out.slice(0, expected)).toString("utf8"));
  } catch (e) { return err(String(e)); }
}
export function zstdText(text: string): string {
  const src = Buffer.from(text, "utf8");
  const out: number[] = [0x28, 0xb5, 0x2f, 0xfd, (2 << 6) | (1 << 5)];
  const lenBuf = Buffer.alloc(4); lenBuf.writeUInt32LE(src.length, 0);
  for (const b of lenBuf) out.push(b);
  if (src.length === 0) { out.push(1, 0, 0); return Buffer.from(out).toString("base64"); }
  let pos = 0;
  while (pos < src.length) {
    const b0 = src[pos]; let run = 1;
    while (pos + run < src.length && run < 131072 && src[pos + run] === b0) run++;
    if (run >= 8) {
      const last = pos + run >= src.length ? 1 : 0;
      const bh = last | (1 << 1) | (run << 3);
      out.push(bh & 0xff, (bh >>> 8) & 0xff, (bh >>> 16) & 0xff, b0);
      pos += run; continue;
    }
    const start = pos; pos++;
    while (pos < src.length && pos - start < 131072) {
      let ahead = 1; while (pos + ahead < src.length && ahead < 8 && src[pos + ahead] === src[pos]) ahead++;
      if (ahead >= 8) break;
      pos++;
    }
    const chunk = src.subarray(start, pos);
    const last = pos >= src.length ? 1 : 0;
    const bh = last | (chunk.length << 3);
    out.push(bh & 0xff, (bh >>> 8) & 0xff, (bh >>> 16) & 0xff);
    for (const b of chunk) out.push(b);
  }
  return Buffer.from(out).toString("base64");
}
export function unzstdText(b64: string): Result<string, string> {
  try {
    const data = Buffer.from(b64, "base64");
    const native = (zlib as typeof zlib & {zstdDecompressSync?: (data:Buffer)=>Buffer}).zstdDecompressSync;
    if (native) return ok(native(data).toString("utf8"));
    if (data.length < 6 || data[0] !== 0x28 || data[1] !== 0xb5 || data[2] !== 0x2f || data[3] !== 0xfd) return err("invalid zstd magic");
    const fhd = data[4]; const fcsFlag = (fhd >>> 6) & 3; const single = ((fhd >>> 5) & 1) !== 0; const dictFlag = fhd & 3;
    let pos = 5 + (single ? 0 : 1) + (dictFlag === 0 ? 0 : dictFlag === 1 ? 1 : dictFlag === 2 ? 2 : 4);
    const fcsBytes = fcsFlag === 0 ? (single ? 1 : 0) : fcsFlag === 1 ? 2 : fcsFlag === 2 ? 4 : 8;
    pos += fcsBytes;
    const out: number[] = [];
    while (pos + 3 <= data.length) {
      const bh = data[pos] | (data[pos + 1] << 8) | (data[pos + 2] << 16); pos += 3;
      const last = (bh & 1) !== 0; const btype = (bh >>> 1) & 3; const bsize = bh >>> 3;
      if (bsize>131072 || pos+(btype===1?1:bsize)>data.length) return err("invalid zstd block size");
      if (btype === 0) { for (let i = 0; i < bsize; i++) out.push(data[pos++]); }
      else if (btype === 1) { const b = data[pos++]; for (let i = 0; i < bsize; i++) out.push(b); }
      else return err("unsupported compressed zstd block");
      if (last) {
        if (pos+((fhd&4)?4:0)!==data.length) return err("invalid zstd frame length");
        return ok(Buffer.from(out).toString("utf8"));
      }
    }
    return err("truncated zstd frame");
  } catch (e) { return err(String(e)); }
}
export function snappyText(text: string): string {
  const src = Buffer.from(text, "utf8");
  const out: number[] = [];
  let u = src.length;
  do { let b = u & 0x7f; u >>>= 7; if (u) b |= 0x80; out.push(b); } while (u);
  const emitLit = (s: number, e: number) => {
    if (e <= s) return;
    const n = e - s - 1;
    if (n < 60) out.push(n << 2);
    else if (n < 256) out.push(60 << 2, n);
    else out.push(61 << 2, n & 0xff, (n >>> 8) & 0xff);
    for (let i = s; i < e; i++) out.push(src[i]);
  };
  const tab = new Int32Array(4096).fill(-1);
  let anchor = 0; let pos = 0;
  while (pos + 4 <= src.length) {
    const h = (((src[pos] << 12) ^ (src[pos + 1] << 8) ^ (src[pos + 2] << 4) ^ src[pos + 3]) & 0xfff);
    const c = tab[h]; tab[h] = pos;
    if (c >= 0 && pos - c <= 65535 && src[c] === src[pos] && src[c + 1] === src[pos + 1] && src[c + 2] === src[pos + 2] && src[c + 3] === src[pos + 3]) {
      emitLit(anchor, pos);
      let ml = 4; while (pos + ml < src.length && src[c + ml] === src[pos + ml]) ml++;
      const off = pos - c; let rem = ml;
      while (rem > 0) {
        if (off < 2048 && rem >= 4 && rem <= 11) { out.push((((off >>> 8) << 5) | ((rem - 4) << 2) | 1), off & 0xff); break; }
        const ch = Math.min(64, rem); out.push(((ch - 1) << 2) | 2, off & 0xff, (off >>> 8) & 0xff); rem -= ch;
      }
      pos += ml; anchor = pos;
    } else pos++;
  }
  emitLit(anchor, src.length);
  return Buffer.from(out).toString("base64");
}
export function unsnappyText(b64: string): Result<string, string> {
  try {
    const data = Buffer.from(b64, "base64");
    let pos = 0; let expected = 0; let shift = 0;
    while (pos < data.length) { const b = data[pos++]; expected |= (b & 0x7f) << shift; if ((b & 0x80) === 0) break; shift += 7; }
    const out: number[] = [];
    while (pos < data.length) {
      const tag = data[pos++]; const kind = tag & 3;
      if (kind === 0) {
        let l = tag >>> 2;
        if (l < 60) l += 1;
        else if (l === 60) l = data[pos++] + 1;
        else if (l === 61) { l = (data[pos] | (data[pos + 1] << 8)) + 1; pos += 2; }
        else if (l === 62) { l = (data[pos] | (data[pos + 1] << 8) | (data[pos + 2] << 16)) + 1; pos += 3; }
        else { l = data.readUInt32LE(pos) + 1; pos += 4; }
        for (let i = 0; i < l; i++) out.push(data[pos++]);
      } else if (kind === 1) {
        const l = ((tag >>> 2) & 7) + 4; const off = ((tag & 0xe0) << 3) | data[pos++];
        for (let i = 0; i < l; i++) out.push(out[out.length - off]);
      } else if (kind === 2) {
        const l = (tag >>> 2) + 1; const off = data[pos] | (data[pos + 1] << 8); pos += 2;
        for (let i = 0; i < l; i++) out.push(out[out.length - off]);
      } else {
        const l = (tag >>> 2) + 1; const off = data.readUInt32LE(pos); pos += 4;
        for (let i = 0; i < l; i++) out.push(out[out.length - off]);
      }
    }
    if (out.length !== expected) return err("snappy length mismatch");
    return ok(Buffer.from(out).toString("utf8"));
  } catch (e) { return err(String(e)); }
}
export function tarPack(names: string[], contents: string[]): string {
  const blocks: Buffer[] = [];
  for (let idx = 0; idx < names.length; idx++) {
    const name = names[idx]; const body = Buffer.from(contents[idx] ?? "", "utf8");
    const hdr = Buffer.alloc(512);
    hdr.write(name.slice(0, 100), 0, "utf8");
    hdr.write("0000644\0", 100); hdr.write("0000000\0", 108); hdr.write("0000000\0", 116);
    hdr.write(body.length.toString(8).padStart(11, "0") + "\0", 124);
    hdr.write("00000000000\0", 136);
    hdr.fill(0x20, 148, 156);
    hdr[156] = 0x30;
    hdr.write("ustar\0", 257); hdr.write("00", 263);
    let sum = 0; for (const b of hdr) sum += b;
    hdr.write(sum.toString(8).padStart(6, "0") + "\0 ", 148);
    blocks.push(hdr, body);
    const rem = body.length % 512; if (rem) blocks.push(Buffer.alloc(512 - rem));
  }
  blocks.push(Buffer.alloc(1024));
  return Buffer.concat(blocks).toString("base64");
}
function __tarParse(b64: string): Map<string, string> {
  const buf = Buffer.from(b64, "base64"); const m = new Map<string, string>();
  let off = 0;
  while (off + 512 <= buf.length) {
    const hdr = buf.subarray(off, off + 512);
    if (hdr.every((b) => b === 0)) break;
    const name = hdr.subarray(0, 100).toString("utf8").replace(/\0+$/, "");
    const size = parseInt(hdr.subarray(124, 136).toString("utf8").replace(/\0.*$/, "").trim() || "0", 8);
    off += 512;
    m.set(name, buf.subarray(off, off + size).toString("utf8"));
    off += Math.ceil(size / 512) * 512;
  }
  return m;
}
export function tarList(b64: string): Result<string[], string> { try { return ok([...__tarParse(b64).keys()].sort()); } catch (e) { return err(String(e)); } }
export function tarRead(b64: string, name: string): Result<string, string> { try { const v = __tarParse(b64).get(name); return v !== undefined ? ok(v) : err("missing tar entry: " + name); } catch (e) { return err(String(e)); } }
export function zipPack(names: string[], contents: string[]): string {
  const parts: Buffer[] = []; const cds: Buffer[] = []; let offset = 0;
  for (let i = 0; i < names.length; i++) {
    const nb = Buffer.from(names[i], "utf8"); const body = Buffer.from(contents[i] ?? "", "utf8");
    const crc = __crc32(body);
    const lfh = Buffer.alloc(30);
    lfh.writeUInt32LE(0x04034b50, 0); lfh.writeUInt16LE(20, 4); lfh.writeUInt16LE(0, 8);
    lfh.writeUInt32LE(crc, 14); lfh.writeUInt32LE(body.length, 18); lfh.writeUInt32LE(body.length, 22);
    lfh.writeUInt16LE(nb.length, 26);
    parts.push(lfh, nb, body);
    const cd = Buffer.alloc(46);
    cd.writeUInt32LE(0x02014b50, 0); cd.writeUInt16LE(20, 4); cd.writeUInt16LE(20, 6);
    cd.writeUInt32LE(crc, 16); cd.writeUInt32LE(body.length, 20); cd.writeUInt32LE(body.length, 24);
    cd.writeUInt16LE(nb.length, 28); cd.writeUInt32LE(offset, 42);
    cds.push(cd, nb);
    offset += lfh.length + nb.length + body.length;
  }
  const cdBuf = Buffer.concat(cds);
  const eocd = Buffer.alloc(22);
  eocd.writeUInt32LE(0x06054b50, 0); eocd.writeUInt16LE(names.length, 8); eocd.writeUInt16LE(names.length, 10);
  eocd.writeUInt32LE(cdBuf.length, 12); eocd.writeUInt32LE(offset, 16);
  return Buffer.concat([...parts, cdBuf, eocd]).toString("base64");
}
function __zipParse(b64: string): Map<string, string> {
  const buf = Buffer.from(b64, "base64"); const m = new Map<string, string>();
  let i = 0;
  while (i + 30 <= buf.length && buf.readUInt32LE(i) === 0x04034b50) {
    const method = buf.readUInt16LE(i + 8);
    const csize = buf.readUInt32LE(i + 18);
    const nlen = buf.readUInt16LE(i + 26);
    const elen = buf.readUInt16LE(i + 28);
    const name = buf.subarray(i + 30, i + 30 + nlen).toString("utf8");
    const raw = buf.subarray(i + 30 + nlen + elen, i + 30 + nlen + elen + csize);
    const data = method === 8 ? zlib.inflateRawSync(raw) : raw;
    m.set(name, data.toString("utf8"));
    i += 30 + nlen + elen + csize;
  }
  return m;
}
export function zipList(b64: string): Result<string[], string> { try { return ok([...__zipParse(b64).keys()].sort()); } catch (e) { return err(String(e)); } }
export function zipRead(b64: string, name: string): Result<string, string> { try { const v = __zipParse(b64).get(name); return v !== undefined ? ok(v) : err("missing zip entry: " + name); } catch (e) { return err(String(e)); } }
"#
        }
        "clarity:regex" => {
            r#"import { type Result, type ClarityOption, ok, err, claritySome as some, clarityNone as none } from __RT__;
export function isMatch(pattern: string, text: string): Result<boolean, string> { try { return ok(new RegExp(pattern).test(text)); } catch (e) { return err(String(e)); } }
export function find(pattern: string, text: string): Result<ClarityOption<string>, string> {
  try { const m = new RegExp(pattern).exec(text); return ok(m ? some(m[0]) : none()); } catch (e) { return err(String(e)); }
}
export function findAll(pattern: string, text: string): Result<string[], string> {
  try { const rx = new RegExp(pattern, "g"); const out: string[] = []; let m: RegExpExecArray | null; while ((m = rx.exec(text)) !== null) { out.push(m[0]); if (m[0] === "") rx.lastIndex++; } return ok(out); } catch (e) { return err(String(e)); }
}
export function captures(pattern: string, text: string): Result<string[], string> {
  try { const m = new RegExp(pattern).exec(text); return ok(m ? Array.from(m).map((x) => x ?? "") : []); } catch (e) { return err(String(e)); }
}
export function replaceAll(pattern: string, text: string, replacement: string): Result<string, string> {
  try { return ok(text.replace(new RegExp(pattern, "g"), replacement)); } catch (e) { return err(String(e)); }
}
export function split(pattern: string, text: string): Result<string[], string> {
  try { return ok(text.split(new RegExp(pattern))); } catch (e) { return err(String(e)); }
}
"#
        }
        "clarity:data" => {
            r#"import { type Result, ok, err } from __RT__;
import * as crypto from "node:crypto";

export function tomlParse(input: string): Result<string, string> {
  try {
    const root: Record<string, unknown> = {}; let cur: Record<string, unknown> = root;
    for (const raw of input.split(/\r?\n/)) {
      const line = raw.replace(/#.*$/, "").trim(); if (!line) continue;
      if (line.startsWith("[") && line.endsWith("]")) {
        cur = root;
        for (const seg of line.slice(1, -1).split(".")) {
          const k = seg.trim(); if (!cur[k] || typeof cur[k] !== "object") cur[k] = {};
          cur = cur[k] as Record<string, unknown>;
        }
        continue;
      }
      const eq = line.indexOf("="); if (eq < 0) continue;
      const k = line.slice(0, eq).trim(); const v = line.slice(eq + 1).trim();
      cur[k] = v === "true" ? true : v === "false" ? false : /^-?\d+(\.\d+)?$/.test(v) ? Number(v) : v.startsWith('"') ? JSON.parse(v) : v.replace(/^'|'$/g, "");
    }
    return ok(JSON.stringify(root));
  } catch (e) { return err(String(e)); }
}
export function tomlStringify(json: string): Result<string, string> {
  try {
    const obj = JSON.parse(json) as Record<string, unknown>;
    const lines: string[] = [];
    for (const [k, v] of Object.entries(obj)) if (typeof v !== "object" || v === null) lines.push(k + " = " + JSON.stringify(v));
    for (const [k, v] of Object.entries(obj)) if (v && typeof v === "object" && !Array.isArray(v)) {
      lines.push("", "[" + k + "]");
      for (const [sk, sv] of Object.entries(v as Record<string, unknown>)) lines.push(sk + " = " + JSON.stringify(sv));
    }
    return ok(lines.join("\n") + "\n");
  } catch (e) { return err(String(e)); }
}
export function yamlParse(input: string): Result<string, string> {
  try {
    const root: Record<string, unknown> = {};
    for (const raw of input.split(/\r?\n/)) {
      const line = raw.replace(/#.*$/, "").trim(); if (!line || line === "---") continue;
      const col = line.indexOf(":"); if (col < 0) continue;
      const k = line.slice(0, col).trim(); const v = line.slice(col + 1).trim();
      root[k] = v === "true" ? true : v === "false" ? false : /^-?\d+(\.\d+)?$/.test(v) ? Number(v) : v.replace(/^["']|["']$/g, "");
    }
    return ok(JSON.stringify(root));
  } catch (e) { return err(String(e)); }
}
export function yamlStringify(json: string): Result<string, string> {
  try {
    const obj = JSON.parse(json) as Record<string, unknown>;
    return ok(Object.entries(obj).map(([k, v]) => k + ": " + String(v)).join("\n") + "\n");
  } catch (e) { return err(String(e)); }
}
export function csvParse(input: string): string {
  const rows: string[][] = []; let row: string[] = []; let f = ""; let q = false;
  for (let i = 0; i < input.length; i++) {
    const c = input[i];
    if (q) { if (c === '"' && input[i + 1] === '"') { f += '"'; i++; } else if (c === '"') q = false; else f += c; }
    else if (c === '"' && !f) q = true;
    else if (c === ",") { row.push(f); f = ""; }
    else if (c === "\n" || c === "\r") { if (c === "\r" && input[i + 1] === "\n") i++; row.push(f); rows.push(row); row = []; f = ""; }
    else f += c;
  }
  if (f || row.length) { row.push(f); rows.push(row); }
  return JSON.stringify(rows);
}
export function csvStringify(json: string): Result<string, string> {
  try {
    const rows = JSON.parse(json) as unknown[][];
    return ok(rows.map((r) => r.map((c) => { const s = String(c ?? ""); return /[,"\n\r]/.test(s) ? '"' + s.replace(/"/g, '""') + '"' : s; }).join(",")).join("\n"));
  } catch (e) { return err(String(e)); }
}
export function base64Encode(text: string): string { return Buffer.from(text, "utf8").toString("base64"); }
export function base64Decode(b64: string): Result<string, string> { try { return ok(Buffer.from(b64, "base64").toString("utf8")); } catch (e) { return err(String(e)); } }
export function hexEncode(text: string): string { return Buffer.from(text, "utf8").toString("hex"); }
export function hexDecode(hex: string): Result<string, string> { try { return ok(Buffer.from(hex, "hex").toString("utf8")); } catch (e) { return err(String(e)); } }
export function sha256(text: string): string { return crypto.createHash("sha256").update(text, "utf8").digest("hex"); }
export function hmacSha256(key: string, message: string): string { return crypto.createHmac("sha256", key).update(message, "utf8").digest("hex"); }
export function blake3(text: string): string {
  const IV = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
  const PERM = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];
  const rotr = (x: number, n: number) => ((x >>> n) | (x << (32 - n))) >>> 0;
  const compress = (cv: number[], bw: number[], counter: number, blen: number, flags: number): number[] => {
    const s = [cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], IV[0], IV[1], IV[2], IV[3], counter >>> 0, Math.floor(counter / 0x100000000) >>> 0, blen >>> 0, flags >>> 0];
    let m = bw.slice();
    const g = (a: number, b: number, c: number, d: number, mx: number, my: number) => {
      s[a] = (s[a] + s[b] + mx) >>> 0; s[d] = rotr(s[d] ^ s[a], 16);
      s[c] = (s[c] + s[d]) >>> 0; s[b] = rotr(s[b] ^ s[c], 12);
      s[a] = (s[a] + s[b] + my) >>> 0; s[d] = rotr(s[d] ^ s[a], 8);
      s[c] = (s[c] + s[d]) >>> 0; s[b] = rotr(s[b] ^ s[c], 7);
    };
    for (let r = 0; r < 7; r++) {
      g(0, 4, 8, 12, m[0], m[1]); g(1, 5, 9, 13, m[2], m[3]); g(2, 6, 10, 14, m[4], m[5]); g(3, 7, 11, 15, m[6], m[7]);
      g(0, 5, 10, 15, m[8], m[9]); g(1, 6, 11, 12, m[10], m[11]); g(2, 7, 8, 13, m[12], m[13]); g(3, 4, 9, 14, m[14], m[15]);
      m = PERM.map((p) => m[p]);
    }
    for (let i = 0; i < 8; i++) { s[i] = (s[i] ^ s[i + 8]) >>> 0; s[i + 8] = (s[i + 8] ^ cv[i]) >>> 0; }
    return s;
  };
  const words = (buf: Buffer): number[] => {
    const p = Buffer.alloc(64); buf.copy(p, 0, 0, Math.min(64, buf.length));
    const w: number[] = []; for (let i = 0; i < 16; i++) w.push(p.readUInt32LE(i * 4));
    return w;
  };
  const data = Buffer.from(text, "utf8");
  const stack: number[][] = [];
  let chunkCounter = 0;
  let off = 0;
  let lastOut: { cv: number[]; bw: number[]; blen: number; flags: number } | null = null;
  const compressChunk = (chunk: Buffer, counter: number, isRoot: boolean) => {
    let cv = IV.slice();
    const nblocks = Math.max(1, Math.ceil(chunk.length / 64));
    for (let bi = 0; bi < nblocks; bi++) {
      const slice = chunk.subarray(bi * 64, Math.min(chunk.length, (bi + 1) * 64));
      let fl = 0;
      if (bi === 0) fl |= 1;
      if (bi === nblocks - 1) fl |= 2;
      const bw = words(slice);
      if (isRoot && bi === nblocks - 1) { lastOut = { cv, bw, blen: slice.length, flags: fl | 8 }; return cv; }
      cv = compress(cv, bw, counter, slice.length, fl).slice(0, 8);
    }
    return cv;
  };
  if (data.length <= 1024) {
    compressChunk(data, 0, true);
  } else {
    while (off < data.length) {
      const end = Math.min(data.length, off + 1024);
      const isLast = end >= data.length;
      const chunk = data.subarray(off, end);
      off = end;
      if (isLast) {
        let cv = compressChunk(chunk, chunkCounter, false);
        while (stack.length > 1) {
          const left = stack.pop()!;
          cv = compress(IV, left.concat(cv), 0, 64, 4).slice(0, 8);
        }
        const left = stack.pop()!;
        lastOut = { cv: IV, bw: left.concat(cv), blen: 64, flags: 4 | 8 };
      } else {
        let cv = compressChunk(chunk, chunkCounter, false);
        chunkCounter++;
        let total = chunkCounter;
        while ((total & 1) === 0) {
          const left = stack.pop()!;
          cv = compress(IV, left.concat(cv), 0, 64, 4).slice(0, 8);
          total >>>= 1;
        }
        stack.push(cv);
      }
    }
  }
  const st = compress(lastOut!.cv, lastOut!.bw, 0, lastOut!.blen, lastOut!.flags);
  const out = Buffer.alloc(32);
  for (let i = 0; i < 8; i++) out.writeUInt32LE(st[i], i * 4);
  return out.toString("hex");
}
export function crc32(text: string): number {
  let c = 0xffffffff;
  for (const b of Buffer.from(text, "utf8")) { c ^= b; for (let k = 0; k < 8; k++) c = (c >>> 1) ^ (0xedb88320 & -(c & 1)); }
  return (~c) >>> 0;
}
export function diffLines(left: string, right: string): string {
  const a = left.split("\n"); const b = right.split("\n");
  const out: string[] = [];
  const n = Math.max(a.length, b.length);
  for (let i = 0; i < n; i++) {
    if (a[i] === b[i]) out.push("  " + a[i]);
    else { if (i < a.length) out.push("- " + a[i]); if (i < b.length) out.push("+ " + b[i]); }
  }
  return out.join("\n");
}
export function fuzzyScore(query: string, candidate: string): number {
  if (!query) return 1;
  const q = query.toLowerCase(); const c = candidate.toLowerCase();
  let qi = 0; let score = 0; let run = 0;
  for (let ci = 0; ci < c.length; ci++) {
    if (qi < q.length && c[ci] === q[qi]) { score += 10 + run * 6 + (ci === 0 ? 15 : 0); run++; qi++; }
    else run = 0;
  }
  return qi === q.length ? score - (c.length - q.length) : -1;
}
export function fuzzyFilter(query: string, candidates: string[]): string[] {
  return candidates.map((c, i) => ({ c, i, s: fuzzyScore(query, c) })).filter((x) => x.s >= 0).sort((a, b) => b.s - a.s || a.i - b.i).map((x) => x.c);
}
function __cborHead(out: number[], major: number, n: number): void {
  const hi = major << 5;
  if (n < 24) out.push(hi | n);
  else if (n <= 0xff) out.push(hi | 24, n);
  else if (n <= 0xffff) out.push(hi | 25, (n >>> 8) & 0xff, n & 0xff);
  else { const b = Buffer.alloc(4); b.writeUInt32BE(n >>> 0, 0); out.push(hi | 26, b[0], b[1], b[2], b[3]); }
}
function __cborEnc(v: unknown, out: number[]): void {
  if (v === null || v === undefined) out.push(0xf6);
  else if (v === false) out.push(0xf4);
  else if (v === true) out.push(0xf5);
  else if (typeof v === "number") {
    if (Number.isInteger(v) && v >= -2147483648 && v <= 4294967295) {
      if (v >= 0) __cborHead(out, 0, v); else __cborHead(out, 1, -1 - v);
    } else { const b = Buffer.alloc(8); b.writeDoubleBE(v, 0); out.push(0xfb, ...b); }
  } else if (typeof v === "string") { const b = Buffer.from(v, "utf8"); __cborHead(out, 3, b.length); for (const x of b) out.push(x); }
  else if (Array.isArray(v)) { __cborHead(out, 4, v.length); for (const x of v) __cborEnc(x, out); }
  else if (typeof v === "object") { const es = Object.entries(v as Record<string, unknown>); __cborHead(out, 5, es.length); for (const [k, val] of es) { __cborEnc(k, out); __cborEnc(val, out); } }
}
function __cborDec(buf: Buffer, st: { p: number }): unknown {
  const h = buf[st.p++]; const maj = h >>> 5; const ai = h & 31;
  const arg = (): number => {
    if (ai < 24) return ai;
    if (ai === 24) return buf[st.p++];
    if (ai === 25) { const v = buf.readUInt16BE(st.p); st.p += 2; return v; }
    if (ai === 26) { const v = buf.readUInt32BE(st.p); st.p += 4; return v; }
    if (ai === 27) { const v = Number(buf.readBigUInt64BE(st.p)); st.p += 8; return v; }
    throw new Error("unsupported CBOR ai " + ai);
  };
  if (maj === 0) return arg();
  if (maj === 1) return -1 - arg();
  if (maj === 2 || maj === 3) { const n = arg(); const s = buf.subarray(st.p, st.p + n); st.p += n; return maj === 3 ? s.toString("utf8") : s.toString("base64"); }
  if (maj === 4) { const n = arg(); const a: unknown[] = []; for (let i = 0; i < n; i++) a.push(__cborDec(buf, st)); return a; }
  if (maj === 5) { const n = arg(); const o: Record<string, unknown> = {}; for (let i = 0; i < n; i++) { const k = String(__cborDec(buf, st)); o[k] = __cborDec(buf, st); } return o; }
  if (maj === 6) { arg(); return __cborDec(buf, st); }
  if (ai === 20) return false; if (ai === 21) return true; if (ai === 22 || ai === 23) return null;
  if (ai === 27) { const f = buf.readDoubleBE(st.p); st.p += 8; return f; }
  throw new Error("unsupported CBOR simple " + ai);
}
export function cborEncode(json: string): Result<string, string> {
  try { const out: number[] = []; __cborEnc(JSON.parse(json), out); return ok(Buffer.from(out).toString("base64")); } catch (e) { return err(String(e)); }
}
export function cborDecode(b64: string): Result<string, string> {
  try { return ok(JSON.stringify(__cborDec(Buffer.from(b64, "base64"), { p: 0 }))); } catch (e) { return err(String(e)); }
}
function __mpEnc(v: unknown, out: number[]): void {
  if (v === null || v === undefined) out.push(0xc0);
  else if (v === false) out.push(0xc2);
  else if (v === true) out.push(0xc3);
  else if (typeof v === "number") {
    if (Number.isInteger(v) && v >= -2147483648 && v <= 2147483647) {
      if (v >= 0 && v <= 127) out.push(v);
      else if (v >= -32 && v < 0) out.push(v & 0xff);
      else { const b = Buffer.alloc(4); b.writeInt32BE(v, 0); out.push(0xd2, ...b); }
    } else { const b = Buffer.alloc(8); b.writeDoubleBE(v, 0); out.push(0xcb, ...b); }
  } else if (typeof v === "string") {
    const b = Buffer.from(v, "utf8");
    if (b.length < 32) out.push(0xa0 | b.length);
    else if (b.length <= 255) out.push(0xd9, b.length);
    else { const h = Buffer.alloc(2); h.writeUInt16BE(b.length, 0); out.push(0xda, ...h); }
    for (const x of b) out.push(x);
  } else if (Array.isArray(v)) {
    if (v.length < 16) out.push(0x90 | v.length);
    else { const h = Buffer.alloc(2); h.writeUInt16BE(v.length, 0); out.push(0xdc, ...h); }
    for (const x of v) __mpEnc(x, out);
  } else if (typeof v === "object") {
    const es = Object.entries(v as Record<string, unknown>);
    if (es.length < 16) out.push(0x80 | es.length);
    else { const h = Buffer.alloc(2); h.writeUInt16BE(es.length, 0); out.push(0xde, ...h); }
    for (const [k, val] of es) { __mpEnc(k, out); __mpEnc(val, out); }
  }
}
function __mpDec(buf: Buffer, st: { p: number }): unknown {
  const t = buf[st.p++];
  if (t <= 0x7f) return t;
  if (t >= 0xe0) return t - 256;
  if (t === 0xc0) return null; if (t === 0xc2) return false; if (t === 0xc3) return true;
  if (t === 0xcb) { const f = buf.readDoubleBE(st.p); st.p += 8; return f; }
  if (t === 0xd0) { const v = buf.readInt8(st.p); st.p += 1; return v; }
  if (t === 0xd1) { const v = buf.readInt16BE(st.p); st.p += 2; return v; }
  if (t === 0xd2) { const v = buf.readInt32BE(st.p); st.p += 4; return v; }
  if (t === 0xd3) { const v = Number(buf.readBigInt64BE(st.p)); st.p += 8; return v; }
  if (t >= 0xa0 && t <= 0xbf) { const n = t & 31; const s = buf.subarray(st.p, st.p + n).toString("utf8"); st.p += n; return s; }
  if (t === 0xd9) { const n = buf[st.p++]; const s = buf.subarray(st.p, st.p + n).toString("utf8"); st.p += n; return s; }
  if (t === 0xda) { const n = buf.readUInt16BE(st.p); st.p += 2; const s = buf.subarray(st.p, st.p + n).toString("utf8"); st.p += n; return s; }
  if ((t >= 0x90 && t <= 0x9f) || t === 0xdc) { const n = t === 0xdc ? (st.p += 2, buf.readUInt16BE(st.p - 2)) : (t & 15); const a: unknown[] = []; for (let i = 0; i < n; i++) a.push(__mpDec(buf, st)); return a; }
  if ((t >= 0x80 && t <= 0x8f) || t === 0xde) { const n = t === 0xde ? (st.p += 2, buf.readUInt16BE(st.p - 2)) : (t & 15); const o: Record<string, unknown> = {}; for (let i = 0; i < n; i++) { const k = String(__mpDec(buf, st)); o[k] = __mpDec(buf, st); } return o; }
  throw new Error("unsupported msgpack tag " + t);
}
export function msgpackEncode(json: string): Result<string, string> {
  try { const out: number[] = []; __mpEnc(JSON.parse(json), out); return ok(Buffer.from(out).toString("base64")); } catch (e) { return err(String(e)); }
}
export function msgpackDecode(b64: string): Result<string, string> {
  try { return ok(JSON.stringify(__mpDec(Buffer.from(b64, "base64"), { p: 0 }))); } catch (e) { return err(String(e)); }
}
function __escHtml(s: string): string { return s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;").replace(/"/g, "&quot;"); }
function __inlineMd(s: string): string {
  return __escHtml(s)
    .replace(/`([^`]+)`/g, "<code>$1</code>")
    .replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>")
    .replace(/\*([^*]+)\*/g, "<em>$1</em>")
    .replace(/\[([^\]]+)\]\(([^)]+)\)/g, '<a href="$2">$1</a>');
}
export function markdownToHtml(input: string): string {
  const out: string[] = []; let inCode = false; let lang = ""; let code: string[] = []; let inUl = false;
  for (const line of input.split(/\r?\n/)) {
    const t = line.trim();
    if (t.startsWith("```")) {
      if (inUl) { out.push("</ul>"); inUl = false; }
      if (!inCode) { inCode = true; lang = t.slice(3).trim(); code = []; }
      else { inCode = false; const cls = lang ? ` class="language-${__escHtml(lang)}"` : ""; out.push(`<pre><code${cls}>${__escHtml(code.join("\n"))}</code></pre>`); }
      continue;
    }
    if (inCode) { code.push(line); continue; }
    if (!t) { if (inUl) { out.push("</ul>"); inUl = false; } continue; }
    if (t.startsWith("- ") || t.startsWith("* ")) { if (!inUl) { out.push("<ul>"); inUl = true; } out.push(`<li>${__inlineMd(t.slice(2))}</li>`); continue; }
    if (inUl) { out.push("</ul>"); inUl = false; }
    if (t === "---" || t === "***") { out.push("<hr/>"); continue; }
    if (t.startsWith("> ")) { out.push(`<blockquote>${__inlineMd(t.slice(2))}</blockquote>`); continue; }
    const hm = /^(#{1,6}) (.+)$/.exec(t);
    if (hm) { out.push(`<h${hm[1].length}>${__inlineMd(hm[2])}</h${hm[1].length}>`); continue; }
    out.push(`<p>${__inlineMd(t)}</p>`);
  }
  if (inUl) out.push("</ul>");
  return out.join("\n");
}
export function highlightCode(lang: string, code: string): string {
  const kws = new Set(lang === "clarity" ? ["from","use","public","pure","function","returns","let","mutable","set","if","else","while","for","each","in","match","when","return","record","choice","linear","derives","capability","provide","race","together","require","ensure","invariant","model","property","test","true","false","none"] : lang === "sql" ? ["SELECT","FROM","WHERE","INSERT","INTO","VALUES","UPDATE","SET","DELETE","CREATE","TABLE","JOIN","ORDER","BY","LIMIT"] : ["const","let","var","function","func","fn","return","if","else","for","while","match","struct","type","true","false","null"]);
  return code.replace(/(\/\/[^\n]*|"(?:\\.|[^"])*"|\b\d+(?:\.\d+)?\b|\b[A-Za-z_]\w*\b)/g, (tok) => {
    const e = __escHtml(tok);
    if (tok.startsWith("//")) return `<span class="hl-cmt">${e}</span>`;
    if (tok.startsWith('"')) return `<span class="hl-str">${e}</span>`;
    if (/^\d/.test(tok)) return `<span class="hl-num">${e}</span>`;
    if (kws.has(lang === "sql" ? tok.toUpperCase() : tok)) return `<span class="hl-kw">${e}</span>`;
    if (/^[A-Z]/.test(tok)) return `<span class="hl-ty">${e}</span>`;
    return e;
  });
}
"#
        }
        "clarity:kv" => {
            r#"import { type Result, type ClarityOption, ok, err, claritySome as some, clarityNone as none } from __RT__;
import * as fs from "node:fs";
interface Entry { v: string; exp: number | null; }
interface Store { map: Map<string, Entry>; path: string | null; }
let __nextKv = 1;
const __kvs = new Map<number, Store>();
function __save(s: Store): void {
  if (!s.path) return;
  const o: Record<string, Entry> = {}; s.map.forEach((v, k) => o[k] = v);
  fs.writeFileSync(s.path, JSON.stringify(o), "utf8");
}
export function openMemory(): number { const id = __nextKv++; __kvs.set(id, { map: new Map(), path: null }); return id; }
export function openFile(path: string): Result<number, string> {
  try {
    const map = new Map<string, Entry>();
    if (fs.existsSync(path)) { const o = JSON.parse(fs.readFileSync(path, "utf8") || "{}") as Record<string, Entry>; for (const [k, v] of Object.entries(o)) map.set(k, v); }
    const id = __nextKv++; __kvs.set(id, { map, path }); return ok(id);
  } catch (e) { return err(String(e)); }
}
export function set(handle: number, key: string, value: string): boolean { const s = __kvs.get(handle); if (!s) return false; s.map.set(key, { v: value, exp: null }); __save(s); return true; }
export function put(handle: number, key: string, value: string): boolean { return set(handle, key, value); }
export function setEx(handle: number, key: string, value: string, ttlMs: number): boolean { const s = __kvs.get(handle); if (!s) return false; s.map.set(key, { v: value, exp: ttlMs > 0 ? Date.now() + ttlMs : null }); __save(s); return true; }
export function get(handle: number, key: string): ClarityOption<string> {
  const s = __kvs.get(handle); if (!s) return none();
  const e = s.map.get(key); if (!e) return none();
  if (e.exp !== null && e.exp <= Date.now()) { s.map.delete(key); return none(); }
  return some(e.v);
}
export function _delete(handle: number, key: string): boolean { const s = __kvs.get(handle); if (!s) return false; const r = s.map.delete(key); __save(s); return r; }
export { _delete as delete, _delete as c_delete };
export function incr(handle: number, key: string, delta: number): number {
  const s = __kvs.get(handle); if (!s) return 0;
  const cur = Number(s.map.get(key)?.v ?? 0) || 0;
  const next = cur + delta; s.map.set(key, { v: String(next), exp: null }); __save(s); return next;
}
export function prefixScan(handle: number, prefix: string): string[] {
  const s = __kvs.get(handle); if (!s) return [];
  return [...s.map.keys()].filter((k) => k.startsWith(prefix)).sort();
}
export function close(handle: number): boolean { const s = __kvs.get(handle); if (!s) return false; __save(s); return __kvs.delete(handle); }
"#
        }
        "clarity:media" => {
            r##"import { type Result, ok, err } from __RT__;
import * as zlib from "node:zlib";

interface Canvas { w: number; h: number; bg: string; px: Uint8Array; shapes: string[]; }
let __nextImg = 1;
const __imgs = new Map<number, Canvas>();

function __hexRgba(hex: string): [number, number, number, number] {
  const s = hex.trim().replace(/^#/, "");
  if (s.length === 6) return [parseInt(s.slice(0, 2), 16), parseInt(s.slice(2, 4), 16), parseInt(s.slice(4, 6), 16), 255];
  return [24, 24, 27, 255];
}
function __crc32(buf: Buffer): number {
  let c = 0xffffffff;
  for (const b of buf) { c ^= b; for (let k = 0; k < 8; k++) c = (c >>> 1) ^ (0xedb88320 & -(c & 1)); }
  return (~c) >>> 0;
}
function __chunk(tag: string, data: Buffer): Buffer {
  const head = Buffer.alloc(8); head.writeUInt32BE(data.length, 0); head.write(tag, 4, 4, "ascii");
  const crc = Buffer.alloc(4); crc.writeUInt32BE(__crc32(Buffer.concat([Buffer.from(tag, "ascii"), data])), 0);
  return Buffer.concat([head, data, crc]);
}

export function imageCreate(width: number, height: number, bgHex: string): number {
  const w = Math.max(1, Math.min(2048, width)); const h = Math.max(1, Math.min(2048, height));
  const px = new Uint8Array(w * h * 4); const c = __hexRgba(bgHex);
  for (let i = 0; i < px.length; i += 4) { px[i] = c[0]; px[i + 1] = c[1]; px[i + 2] = c[2]; px[i + 3] = c[3]; }
  const id = __nextImg++; __imgs.set(id, { w, h, bg: bgHex, px, shapes: [] }); return id;
}
export function imageFillRect(handle: number, x: number, y: number, w: number, h: number, hex: string): boolean {
  const img = __imgs.get(handle); if (!img) return false;
  const c = __hexRgba(hex);
  for (let py = y; py < y + h; py++) for (let px = x; px < x + w; px++) {
    if (px >= 0 && py >= 0 && px < img.w && py < img.h) { const i = (py * img.w + px) * 4; img.px.set(c, i); }
  }
  img.shapes.push(`<rect x="${x}" y="${y}" width="${w}" height="${h}" fill="${hex}" />`);
  return true;
}
export function imageDrawLine(handle: number, x0: number, y0: number, x1: number, y1: number, hex: string): boolean {
  const img = __imgs.get(handle); if (!img) return false;
  img.shapes.push(`<line x1="${x0}" y1="${y0}" x2="${x1}" y2="${y1}" stroke="${hex}" stroke-width="1" />`);
  return true;
}
export function imageFillCircle(handle: number, cx: number, cy: number, r: number, hex: string): boolean {
  const img = __imgs.get(handle); if (!img) return false;
  const c = __hexRgba(hex);
  for (let dy = -r; dy <= r; dy++) for (let dx = -r; dx <= r; dx++) if (dx * dx + dy * dy <= r * r) {
    const px = cx + dx; const py = cy + dy;
    if (px >= 0 && py >= 0 && px < img.w && py < img.h) img.px.set(c, (py * img.w + px) * 4);
  }
  img.shapes.push(`<circle cx="${cx}" cy="${cy}" r="${r}" fill="${hex}" />`);
  return true;
}
export function imageDrawText(handle: number, x: number, y: number, text: string, hex: string, scale: number): boolean {
  const img = __imgs.get(handle); if (!img) return false;
  img.shapes.push(`<text x="${x}" y="${y + 7 * scale}" fill="${hex}" font-size="${8 * scale}">${text}</text>`);
  return true;
}
export function imageEncodePng(handle: number): Result<string, string> {
  const img = __imgs.get(handle); if (!img) return err("unknown image");
  const sig = Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]);
  const ihdr = Buffer.alloc(13); ihdr.writeUInt32BE(img.w, 0); ihdr.writeUInt32BE(img.h, 4); ihdr[8] = 8; ihdr[9] = 6;
  const raw = Buffer.alloc(img.h * (1 + img.w * 4));
  for (let y = 0; y < img.h; y++) {
    raw[y * (1 + img.w * 4)] = 0;
    raw.set(img.px.subarray(y * img.w * 4, (y + 1) * img.w * 4), y * (1 + img.w * 4) + 1);
  }
  const png = Buffer.concat([sig, __chunk("IHDR", ihdr), __chunk("IDAT", zlib.deflateSync(raw)), __chunk("IEND", Buffer.alloc(0))]);
  return ok(png.toString("base64"));
}
export function imageEncodeSvg(handle: number): Result<string, string> {
  const img = __imgs.get(handle); if (!img) return err("unknown image");
  return ok(`<svg xmlns="http://www.w3.org/2000/svg" width="${img.w}" height="${img.h}"><rect width="100%" height="100%" fill="${img.bg}" />${img.shapes.join("")}</svg>`);
}
export function imageClose(handle: number): boolean { return __imgs.delete(handle); }
function __wav(freqHz: number, durationMs: number, sampleRate: number, sq: boolean): string {
  const sr = Math.max(8000, Math.min(96000, sampleRate));
  const n = Math.max(1, Math.floor((sr * Math.max(1, durationMs)) / 1000));
  const buf = Buffer.alloc(44 + n * 2);
  buf.write("RIFF", 0); buf.writeUInt32LE(36 + n * 2, 4); buf.write("WAVEfmt ", 8);
  buf.writeUInt32LE(16, 16); buf.writeUInt16LE(1, 20); buf.writeUInt16LE(1, 22);
  buf.writeUInt32LE(sr, 24); buf.writeUInt32LE(sr * 2, 28); buf.writeUInt16LE(2, 32); buf.writeUInt16LE(16, 34);
  buf.write("data", 36); buf.writeUInt32LE(n * 2, 40);
  for (let i = 0; i < n; i++) {
    const ph = Math.sin(2 * Math.PI * freqHz * (i / sr));
    const s = Math.round((sq ? (ph >= 0 ? 1 : -1) : ph) * 16383);
    buf.writeInt16LE(s, 44 + i * 2);
  }
  return buf.toString("base64");
}
export function audioSineWav(freqHz: number, durationMs: number, sampleRate: number): string { return __wav(freqHz, durationMs, sampleRate, false); }
export function audioSquareWav(freqHz: number, durationMs: number, sampleRate: number): string { return __wav(freqHz, durationMs, sampleRate, true); }
export function rgbToHex(r: number, g: number, b: number): string {
  const h = (n: number) => Math.max(0, Math.min(255, Math.round(n))).toString(16).padStart(2, "0");
  return "#" + h(r) + h(g) + h(b);
}
export function hexToRgb(hex: string): string { const [r, g, b, a] = __hexRgba(hex); return JSON.stringify({ r, g, b, a }); }
export function hslToHex(h: number, s: number, l: number): string {
  const hn = ((h % 360) + 360) % 360; const c = (1 - Math.abs(2 * l - 1)) * s;
  const x = c * (1 - Math.abs(((hn / 60) % 2) - 1)); const m = l - c / 2;
  const [r, g, b] = hn < 60 ? [c, x, 0] : hn < 120 ? [x, c, 0] : hn < 180 ? [0, c, x] : hn < 240 ? [0, x, c] : hn < 300 ? [x, 0, c] : [c, 0, x];
  return rgbToHex((r + m) * 255, (g + m) * 255, (b + m) * 255);
}
export function blendHex(a: string, b: string, t: number): string {
  const ca = __hexRgba(a); const cb = __hexRgba(b); const k = Math.max(0, Math.min(1, t));
  return rgbToHex(ca[0] * (1 - k) + cb[0] * k, ca[1] * (1 - k) + cb[1] * k, ca[2] * (1 - k) + cb[2] * k);
}
export function contrastRatio(a: string, b: string): number {
  const lum = (hex: string) => { const [r, g, bl] = __hexRgba(hex).map((v) => { const x = v / 255; return x <= 0.03928 ? x / 12.92 : ((x + 0.055) / 1.055) ** 2.4; }); return 0.2126 * r + 0.7152 * g + 0.0722 * bl; };
  const la = lum(a); const lb = lum(b); return (Math.max(la, lb) + 0.05) / (Math.min(la, lb) + 0.05);
}
export function sin(x: number): number { return Math.sin(x); }
export function cos(x: number): number { return Math.cos(x); }
export function tan(x: number): number { return Math.tan(x); }
export function sqrt(x: number): number { return Math.sqrt(x); }
export function pow(x: number, y: number): number { return Math.pow(x, y); }
export function ln(x: number): number { return Math.log(x); }
export function exp(x: number): number { return Math.exp(x); }
"##
        }
        "clarity:telemetry" => {
            r#"let __nextSpan = 1;
const __spans: Array<Record<string, unknown>> = [];
const __counters = new Map<string, number>();
const __gauges = new Map<string, number>();
const __hists = new Map<string, number[]>();

export function spanStart(name: string, parentId: number, attrsJson: string): number {
  const id = __nextSpan++;
  let attributes: unknown = {}; try { attributes = JSON.parse(attrsJson); } catch {}
  __spans.push({ id, parentId, name, startMs: Date.now(), status: "running", attributes });
  return id;
}
export function spanEnd(spanId: number, status: string): boolean {
  const s = __spans.find((x) => x.id === spanId); if (!s) return false;
  const end = Date.now(); s.endMs = end; s.durationMs = end - Number(s.startMs); s.status = status; return true;
}
export function spansExportJson(): string { return JSON.stringify(__spans); }
export function counterInc(name: string, delta: number): number { const v = (__counters.get(name) ?? 0) + delta; __counters.set(name, v); return v; }
export function gaugeSet(name: string, value: number): number { __gauges.set(name, value); return value; }
export function histogramObserve(name: string, value: number): number { const l = __hists.get(name) ?? []; l.push(value); __hists.set(name, l); return l.length; }
export function exportPrometheus(): string {
  const out: string[] = [];
  __counters.forEach((v, k) => out.push(`# TYPE ${k} counter\n${k} ${v}`));
  __gauges.forEach((v, k) => out.push(`# TYPE ${k} gauge\n${k} ${v}`));
  __hists.forEach((vs, k) => {
    out.push(`# TYPE ${k} histogram`);
    for (const b of [1, 5, 10, 50, 100, 500]) out.push(`${k}_bucket{le="${b}"} ${vs.filter((x) => x <= b).length}`);
    out.push(`${k}_bucket{le="+Inf"} ${vs.length}`, `${k}_sum ${vs.reduce((a, b) => a + b, 0)}`, `${k}_count ${vs.length}`);
  });
  return out.join("\n") + (out.length ? "\n" : "");
}
export function reset(): boolean { __spans.length = 0; __counters.clear(); __gauges.clear(); __hists.clear(); return true; }
"#
        }
        "clarity:pg" => {
            r#"import { type Result, ok, err } from __RT__;
export function encodeStartup(user: string, database: string): string {
  const payload = Buffer.concat([Buffer.from([0, 3, 0, 0]), Buffer.from("user\0" + user + "\0database\0" + database + "\0\0", "utf8")]);
  const hdr = Buffer.alloc(4); hdr.writeUInt32BE(payload.length + 4, 0);
  return Buffer.concat([hdr, payload]).toString("base64");
}
export function encodeQuery(sql: string): string {
  const body = Buffer.from(sql + "\0", "utf8");
  const hdr = Buffer.alloc(5); hdr[0] = 0x51; hdr.writeUInt32BE(body.length + 4, 1);
  return Buffer.concat([hdr, body]).toString("base64");
}
__WIRE__
import { pbkdf2Sync } from "node:crypto";
export function pbkdf2Sha256(password:string,salt:string,iterations:number):string {
  return pbkdf2Sync(password,salt,Math.max(1,iterations),32,"sha256").toString("hex");
}
const protocolScript=String.raw`
const crypto=require("node:crypto");
const int=n=>{const b=Buffer.alloc(4);b.writeInt32BE(n);return b;};
const short=n=>{const b=Buffer.alloc(2);b.writeUInt16BE(n);return b;};
const cat=(...parts)=>Buffer.concat(parts.map(p=>Buffer.from(p)));
function frame(tag,...parts) {
  const b=cat(...parts);
  return cat(tag,int(b.length+4),b);
}
const termination=frame("X");
async function message(read) {
  const h=await read(5);
  const body=await read(h.readInt32BE(1)-4);
  if(h[0]===69) throw Object.assign(Error(body.toString().split("\0").find(f=>f.startsWith("M"))?.slice(1)||"PG error"),{pg:true});
  return [String.fromCharCode(h[0]),body];
}
const nonce=()=>crypto.randomBytes(18).toString("base64");
function secrets(password,salt,iterations,auth,proof) {
  if(!Number.isInteger(iterations)||iterations<1||iterations>1000000) throw Error("invalid SCRAM work factor");
  const key=crypto.pbkdf2Sync(password,Buffer.from(salt,"base64"),iterations,32,"sha256");
  const mac=(k,s)=>crypto.createHmac("sha256",k).update(s).digest();
  const client=mac(key,"Client Key");
  const signature=mac(crypto.createHash("sha256").update(client).digest(),auth);
  const expected=client.map((b,i)=>b^signature[i]);
  if(proof!==undefined) {
    const actual=Buffer.from(proof,"base64");
    if(actual.length!==32||!crypto.timingSafeEqual(actual,expected)) throw Error("authentication failed");
  }
  return [expected.toString("base64"),"v="+mac(mac(key,"Server Key"),auth).toString("base64")];
}
async function login(c,read,{startup,user,password}) {
  c.write(Buffer.from(startup,"base64"));
  const random=nonce(),first="n="+user.replace(/=/g,"=3D").replace(/,/g,"=2C")+",r="+random;
  let state="start",expected;
  for(;;) {
    const [tag,b]=await message(read);
    if(tag==="Z"&&state==="ok") return;
    if(tag!=="R"&&tag!=="Z") continue;
    const type=b.readInt32BE(),text=b.subarray(4).toString();
    if(type===0&&(state==="start"||state==="verified"||state==="plain")) state="ok";
    else if(type===3&&state==="start") { c.write(frame("p",password,"\0"));state="plain"; }
    else if(type===10&&state==="start"&&text.split("\0").includes("SCRAM-SHA-256")) {
      const initial="n,,"+first;
      c.write(frame("p","SCRAM-SHA-256\0",int(Buffer.byteLength(initial)),initial));
      state="challenge";
    } else if(type===11&&state==="challenge") {
      const m=/^r=([^,]+),s=([^,]+),i=(\d+)$/.exec(text);
      if(!m||!m[1].startsWith(random)||m[1]===random) throw Error("invalid SCRAM challenge");
      const last="c=biws,r="+m[1];
      const [proof,server]=secrets(password,m[2],Number(m[3]),[first,text,last].join(","));
      expected=server;
      c.write(frame("p",last+",p="+proof));state="proof";
    } else if(type===12&&state==="proof"&&text===expected) state="verified";
    else throw Error("unexpected authentication response");
  }
}
async function request(c,read,{sql}) {
  if(sql.includes("\0")) throw Error("invalid query");
  c.write(frame("Q",sql,"\0"));
  let cols=[],rows=[],count=0,error;
  for(;;) {
    let msg;
    try { msg=await message(read); }
    catch(e) { if(e.pg){error=e;continue;} throw e; }
    const [tag,b]=msg;
    if(tag==="Z") { if(error) throw error; return {rows,count}; }
    if(tag==="C") count=Number(/(\d+)\0$/.exec(b.toString())?.[1]??0);
    if(tag==="T") {
      cols=[];
      let p=2;
      for(let i=0;i<b.readUInt16BE();i++){
        const end=b.indexOf(0,p);
        if(end<0||end+19>b.length) throw Error("invalid column");
        cols.push([b.toString("utf8",p,end),b.readUInt32BE(end+7)]);
        p=end+19;
      }
    }
    if(tag==="D") {
      const row=Object.create(null);
      let p=2;
      if(b.readUInt16BE()!==cols.length) throw Error("invalid row");
      for(const [name,oid] of cols) {
        const n=b.readInt32BE(p);p+=4;
        if(n===-1) {row[name]=null;continue;}
        if(n<0||p+n>b.length) throw Error("invalid field length");
        const s=b.toString("utf8",p,p+n);p+=n;
        row[name]=[20,21,23,700,701,1700].includes(oid)?Number(s):oid===16?s==="t":s;
      }
      rows.push(row);
    }
  }
}
const failure=s=>frame("E","SERROR\0CXX000\0M",s.replace(/\0/g,""),"\0\0");
async function authenticate(c,read,password) {
  c.write(frame("R",int(10),"SCRAM-SHA-256\0\0"));
  const [tag,b]=await message(read);
  if(tag!=="p"||b.indexOf("SCRAM-SHA-256\0")!==0||b.readInt32BE(14)!==b.length-18) throw Error("invalid SASL");
  const initial=b.subarray(18).toString();
  const m=/^n,,(n=[^,]*,r=([!-+\x2d-~]+))$/.exec(initial);
  if(!m) throw Error("invalid client nonce");
  const combined=m[2]+nonce(),salt=nonce();
  const challenge="r="+combined+",s="+salt+",i=4096";
  c.write(frame("R",int(11),challenge));
  const [kind,reply]=await message(read);
  const last="c=biws,r="+combined;
  if(kind!=="p"||!reply.toString().startsWith(last+",p=")) throw Error("invalid proof");
  const [,server]=secrets(password,salt,4096,[m[1],challenge,last].join(","),reply.toString().slice(last.length+3));
  c.write(frame("R",int(12),server));
}
function rowsToWire(c,rows) {
  const keys=Object.keys(rows[0]??{});
  const columns=keys.map(k=>{
    const v=rows.find(row=>row[k]!=null)?.[k];
    const oid=typeof v==="number"?(Number.isInteger(v)?20:701):25;
    return cat(k,"\0",int(0),short(0),int(oid),short(oid===25?65535:8),int(-1),short(0));
  });
  c.write(frame("T",short(keys.length),...columns));
  for(const row of rows) c.write(frame("D",short(keys.length),...keys.map(k=>{
    if(row[k]==null) return int(-1);
    const s=String(row[k]);
    return cat(int(Buffer.byteLength(s)),s);
  })));
}
async function handle(c,read,{password}) {
  let startup=await read((await read(4)).readInt32BE()-4);
  if(startup.readInt32BE()===80877103) {
    c.write("N");startup=await read((await read(4)).readInt32BE()-4);
  }
  if(startup.readInt32BE()!==196608) throw Error("invalid startup");
  if(password!==undefined) {
    try { await authenticate(c,read,password); }
    catch { c.end(failure("authentication failed"));return; }
  }
  c.write(cat(frame("R",int(0)),frame("Z","I")));
  while(remaining>0) {
    const [tag,body]=await message(read);
    if(tag==="X") {c.end();return;}
    if(tag!=="Q") throw Error("expected query");
    consume();
    const sql=body.toString("utf8",0,body.length-1).trim();
    const cmd=sql.split(/\s/)[0].toUpperCase(),query=cmd==="SELECT"||cmd==="EXPLAIN";
    try {
      if(!workerData.sql) throw Error("SQL bridge unavailable");
      const value=await new Promise((resolve,reject)=>{
        const {port1,port2}=new (require("node:worker_threads").MessageChannel)();
        port1.once("message",m=>m.error?reject(Error(m.error)):resolve(m.value));
        port1.once("close",()=>reject(Error("SQL closed")));
        workerData.sql.postMessage({input:{sql,op:query?"query":"exec"},reply:port2,state:new Int32Array(new SharedArrayBuffer(4))},[port2]);
      });
      if(query) rowsToWire(c,value);
      c.write(frame("C",cmd+(cmd==="INSERT"?" 0 ":" ")+String(query?value.length:value),"\0"));
    } catch(e) {c.write(failure(String(e)));}
    c.write(frame("Z","I"));
    finish();
  }
}
`;
function start(addr:string,id:number,limit:number,password?:string):Result<string,string> {
  try {
    const sql=(globalThis as typeof globalThis & {__claritySqlPort?:(id:number)=>MessagePort}).__claritySqlPort?.(id);
    return listen(addr,limit,password,sql);
  } catch(e) { return err(String(e)); }
}
export function mockServerStart(addr:string,sqlHandle:number,maxQueries:number) {return start(addr,sqlHandle,maxQueries);}
export function mockServerStartScram(addr:string,sqlHandle:number,password:string,maxQueries:number) {return start(addr,sqlHandle,maxQueries,password);}
export function connect(host:string,port:number,user:string,database:string,password:string) {
  return dial({host,port,user,password,startup:encodeStartup(user,database)});
}
export function queryJson(handle:number,sql:string):Result<string,string> {return send(handle,{sql},(v:{rows:unknown[]})=>JSON.stringify(v.rows));}
export function exec(handle:number,sql:string):Result<number,string> {return send(handle,{sql},(v:{count:number})=>v.count);}
"#
        }
        "clarity:redis" => {
            r#"import { type Result, type ClarityOption, ok, err, claritySome as some, clarityNone as none } from __RT__;
export function encodeResp(parts: string[]): string {
  return `*${parts.length}\r\n` + parts.map((p) => `$${Buffer.byteLength(p, "utf8")}\r\n${p}\r\n`).join("");
}
export function decodeResp(raw: string): Result<string, string> {
  try {
    let pos = 0;
    const bytes=Buffer.from(raw);
    function readLine():string {
      const end=bytes.indexOf("\r\n",pos);
      if (end<0) throw Error("truncated RESP line");
      const line=bytes.toString("utf8",pos,end);
      pos=end+2;
      return line;
    }
    const parse = (): unknown => {
      const line = readLine(); const ch = line[0]; const rest = line.slice(1);
      if (ch === "+") return rest;
      if (ch === "-") throw new Error(rest);
      if (ch === ":") return Number(rest);
      if (ch === "$") { const n = Number(rest); if (n < 0) return null; if (!Number.isSafeInteger(n)||bytes.toString("utf8",pos+n,pos+n+2)!=="\r\n") throw Error("invalid bulk length");
        const s=bytes.toString("utf8",pos,pos+n);pos+=n+2;return s; }
      if (ch === "*") { const n = Number(rest); if (n < 0) return null; const a: unknown[] = []; for (let i = 0; i < n; i++) a.push(parse()); return a; }
      throw new Error("invalid RESP prefix " + ch);
    };
    return ok(JSON.stringify(parse()));
  } catch (e) { return err(String(e)); }
}
__WIRE__
const protocolScript=String.raw`
const termination=undefined;
function login() {}
async function parse(read,depth=0) {
  if(depth>128) throw Error("RESP nesting limit");
  let line="";
  while(!line.endsWith("\r\n")) {
    if(line.length>65536) throw Error("RESP line too long");
    line+=(await read(1)).toString("latin1");
  }
  const value=Buffer.from(line.slice(1,-2),"latin1").toString();
  const n=Number(value);
  switch(line[0]) {
    case "+": return value;
    case "-": throw Error(value);
    case ":": return n;
    case "$": {
      if(n===-1) return null;
      const body=await read(n);
      if ((await read(2)).toString()!=="\r\n") throw Error("invalid bulk string");
      return body.toString();
    }
    case "*": {
      if(n===-1) return null;
      if(!Number.isInteger(n)||n<0||n>1000000) throw Error("invalid array");
      const items=[];
      while(items.length<n) items.push(await parse(read,depth+1));
      return items;
    }
    default: throw Error("invalid RESP");
  }
}
function request(socket,read,{frame}) {
  socket.write(frame);
  return parse(read);
}
const store=new Map(),expiry=new Map();
const bulk=s=>s==null?"$-1\r\n":"$"+Buffer.byteLength(s)+"\r\n"+s+"\r\n";
const integer=n=>":"+n+"\r\n";
function lookup(key) {
  if (expiry.get(key)<=Date.now()) { store.delete(key);expiry.delete(key); }
  return store.get(key);
}
function command(args) {
  const [name,key,a,b]=args,cmd=name.toUpperCase(),v=lookup(key);
  const count={SET:3,SETEX:4,GET:2,INCR:2,HSET:4,HGET:3,LPUSH:3,LRANGE:4,ECHO:2};
  if ((count[cmd] && count[cmd]!==args.length)||(cmd==="DEL"&&!key)) throw Error("wrong argument count");
  switch(cmd) {
    case "PING": return key===undefined?"+PONG\r\n":bulk(key);
    case "ECHO": return bulk(key);
    case "SET": store.set(key,a);expiry.delete(key);return "+OK\r\n";
    case "SETEX":
      if(!Number.isSafeInteger(+a)||+a<=0) throw Error("invalid TTL");
      store.set(key,b);expiry.set(key,Date.now()+1000*Number(a));return "+OK\r\n";
    case "DEL": {
      let n=0;
      for(const k of args.slice(1)){lookup(k);expiry.delete(k);if(store.delete(k)) n++;}
      return integer(n);
    }
    case "GET": case "INCR": {
      if(v!==undefined&&typeof v!=="string") break;
      if(cmd==="GET") return bulk(v);
      if(v!==undefined&&!/^-?\d+$/.test(v)) throw Error("not an integer");
      const n=BigInt(v??0)+1n;
      if(BigInt.asIntN(64,n)!==n) throw Error("integer overflow");
      store.set(key,String(n));return integer(n);
    }
    case "HGET": case "HSET": {
      const hash=v??new Map();
      if(!(hash instanceof Map)) break;
      if(cmd==="HGET") return bulk(hash.get(a));
      const exists=hash.has(a);
      hash.set(a,b);store.set(key,hash);return integer(exists?0:1);
    }
    case "LPUSH": case "LRANGE": {
      const list=v??[];
      if(!Array.isArray(list)) break;
      if(cmd==="LPUSH"){list.unshift(a);store.set(key,list);return integer(list.length);}
      const items=list.slice(Number(a),Number(b)===-1?undefined:Number(b)+1);
      return "*"+items.length+"\r\n"+items.map(bulk).join("");
    }
    default: throw Error("unknown command");
  }
  throw Error("WRONGTYPE");
}
async function handle(c,read) {
  while(remaining>0){
    const args=await parse(read);
    consume();
    try { c.write(command(args)); } catch(e) { c.write("-ERR "+e.message+"\r\n"); }
    finish();
  }
}
`;
export function mockServerStart(addr:string,maxCommands:number) { return listen(addr,maxCommands); }
export function connect(host:string,port:number) { return dial({host,port}); }
function run<V,T>(handle:number,args:string[],decode:(value:V)=>T):Result<T,string> {
  return send(handle,{frame:encodeResp(args)},decode);
}
const optional=(value:string|null):ClarityOption<string>=>value===null?none():some(value);
export function ping(h:number) { return run(h,["PING"],String); }
export function set(h:number,k:string,v:string) { return run(h,["SET",k,v],x=>x==="OK"); }
export const put=set;
export function setEx(h:number,k:string,v:string,ttl:number) { return run(h,["SETEX",k,String(ttl),v],x=>x==="OK"); }
export function get(h:number,k:string) { return run(h,["GET",k],optional); }
export function del(h:number,k:string) { return run(h,["DEL",k],Number); }
export function incr(h:number,k:string) { return run(h,["INCR",k],Number); }
export function hset(h:number,k:string,f:string,v:string) { return run(h,["HSET",k,f,v],Number); }
export function hget(h:number,k:string,f:string) { return run(h,["HGET",k,f],optional); }
export function lpush(h:number,k:string,v:string) { return run(h,["LPUSH",k,v],Number); }
export function lrange(h:number,k:string,start:number,stop:number):Result<string[],string> {
  return run(h,["LRANGE",k,String(start),String(stop)],(v:string[])=>v);
}
export function command(h:number,args:string[]):Result<string,string> { return run(h,args,v=>JSON.stringify(v)); }
"#
        }
        "clarity:grpc" => {
            r#"import { type Result, ok, err } from __RT__;
let __nextSvc = 1;
const __svcs = new Map<number, { name: string; methods: Map<string, string> }>();
const __grpcAddrs = new Map<string, number>();

function __writeVarint(out: number[], v: number): void {
  let n = BigInt.asUintN(64, BigInt(Math.trunc(v)));
  while (true) { let b = Number(n & 0x7fn); n >>= 7n; if (n !== 0n) b |= 0x80; out.push(b); if (n === 0n) break; }
}
function __readVarint(buf: Buffer, st: { p: number }): bigint {
  let res = 0n; let shift = 0n;
  while (st.p < buf.length) { const b = buf[st.p++]; res |= BigInt(b & 0x7f) << shift; if ((b & 0x80) === 0) return res; shift += 7n; }
  throw new Error("truncated varint");
}
export function protoEncode(json: string): Result<string, string> {
  try {
    const obj = JSON.parse(json) as Record<string, unknown>;
    const out: number[] = [];
    const keys = Object.keys(obj).map(Number).sort((a, b) => a - b);
    for (const f of keys) {
      const v = obj[String(f)];
      const emit = (x: unknown) => {
        if (typeof x === "boolean") { __writeVarint(out, f << 3); __writeVarint(out, x ? 1 : 0); }
        else if (typeof x === "number" && Number.isInteger(x)) { __writeVarint(out, f << 3); __writeVarint(out, x); }
        else if (typeof x === "number") { __writeVarint(out, (f << 3) | 1); const b = Buffer.alloc(8); b.writeDoubleLE(x, 0); for (const y of b) out.push(y); }
        else if (typeof x === "string") { const b = Buffer.from(x, "utf8"); __writeVarint(out, (f << 3) | 2); __writeVarint(out, b.length); for (const y of b) out.push(y); }
      };
      if (Array.isArray(v)) v.forEach(emit); else emit(v);
    }
    return ok(Buffer.from(out).toString("base64"));
  } catch (e) { return err(String(e)); }
}
export function protoDecode(b64: string): Result<string, string> {
  try {
    const buf = Buffer.from(b64, "base64"); const st = { p: 0 };
    const map = new Map<number, unknown[]>();
    while (st.p < buf.length) {
      const tag = Number(__readVarint(buf, st)); const f = tag >>> 3; const w = tag & 7;
      let val: unknown;
      if (w === 0) val = Number(__readVarint(buf, st));
      else if (w === 1) { val = buf.readDoubleLE(st.p); st.p += 8; }
      else if (w === 2) { const n = Number(__readVarint(buf, st)); val = buf.subarray(st.p, st.p + n).toString("utf8"); st.p += n; }
      else { val = buf.readUInt32LE(st.p); st.p += 4; }
      const arr = map.get(f) ?? []; arr.push(val); map.set(f, arr);
    }
    const obj: Record<string, unknown> = {};
    for (const [k, vs] of [...map.entries()].sort((a, b) => a[0] - b[0])) obj[String(k)] = vs.length === 1 ? vs[0] : vs;
    return ok(JSON.stringify(obj));
  } catch (e) { return err(String(e)); }
}
export function frameEncode(payloadB64: string, compressed: boolean): Result<string, string> {
  try {
    const raw = Buffer.from(payloadB64, "base64");
    const hdr = Buffer.alloc(5); hdr[0] = compressed ? 1 : 0; hdr.writeUInt32BE(raw.length, 1);
    return ok(Buffer.concat([hdr, raw]).toString("base64"));
  } catch (e) { return err(String(e)); }
}
export function frameDecode(frameB64: string): Result<string, string> {
  try {
    const raw = Buffer.from(frameB64, "base64");
    if (raw.length < 5) return err("short gRPC frame");
    const len = raw.readUInt32BE(1);
    return ok(JSON.stringify({ compressed: raw[0] !== 0, length: len, payloadB64: raw.subarray(5, 5 + len).toString("base64") }));
  } catch (e) { return err(String(e)); }
}
export function serviceNew(name: string): number { const id = __nextSvc++; __svcs.set(id, { name, methods: new Map() }); return id; }
export function serviceAddMethod(handle: number, method: string, responseTemplate: string): boolean { const s = __svcs.get(handle); if (!s) return false; s.methods.set(method, responseTemplate); return true; }
export function serviceClose(handle: number): boolean { return __svcs.delete(handle); }
export function callLoopback(handle: number, method: string, requestJson: string): string {
  const s = __svcs.get(handle); if (!s) return JSON.stringify({ status: 5, message: "NOT_FOUND", payload: "" });
  const tpl = s.methods.get(method); if (tpl === undefined) return JSON.stringify({ status: 12, message: "UNIMPLEMENTED", payload: "" });
  let out = tpl.replaceAll("{{body}}", requestJson).replaceAll("{body}", requestJson);
  try { const obj = JSON.parse(requestJson) as Record<string, unknown>; for (const [k, v] of Object.entries(obj)) out = out.replaceAll("{{" + k + "}}", String(v)).replaceAll("{" + k + "}", String(v)); } catch {}
  return JSON.stringify({ status: 0, message: "OK", payload: out });
}
export function serverStart(handle: number, addr: string, _maxRequests: number): Result<string, string> {
  const bound = (addr && !addr.endsWith(":0")) ? addr : ("127.0.0.1:" + (50050 + __grpcAddrs.size));
  __grpcAddrs.set(bound, handle); return ok(bound);
}
export function callTcp(addr: string, _service: string, method: string, requestJson: string): Result<string, string> {
  const h = __grpcAddrs.get(addr); if (h === undefined) return err("gRPC server not found at " + addr);
  return ok(callLoopback(h, method, requestJson));
}
export function h2ServerStart(handle: number, addr: string, maxRequests: number): Result<string, string> {
  return serverStart(handle, addr, maxRequests);
}
export function callH2(addr: string, service: string, method: string, requestJson: string): Result<string, string> {
  return callTcp(addr, service, method, requestJson);
}
"#
        }
        "clarity:tls" => {
            r#"import { type Result, ok, err } from __RT__;
import * as crypto from "node:crypto";
export function x25519Keypair(): string {
  const { publicKey, privateKey } = crypto.generateKeyPairSync("x25519");
  const pubRaw = publicKey.export({ type: "spki", format: "der" }).subarray(-32);
  const secRaw = privateKey.export({ type: "pkcs8", format: "der" }).subarray(-32);
  return JSON.stringify({ secretHex: secRaw.toString("hex"), publicHex: pubRaw.toString("hex") });
}
export function x25519Shared(secretHex: string, peerPublicHex: string): Result<string, string> {
  try {
    const pkcs8Prefix = Buffer.from("302e020100300506032b656e04220420", "hex");
    const spkiPrefix = Buffer.from("302a300506032b656e032100", "hex");
    const priv = crypto.createPrivateKey({ key: Buffer.concat([pkcs8Prefix, Buffer.from(secretHex, "hex")]), format: "der", type: "pkcs8" });
    const pub = crypto.createPublicKey({ key: Buffer.concat([spkiPrefix, Buffer.from(peerPublicHex, "hex")]), format: "der", type: "spki" });
    return ok(crypto.diffieHellman({ privateKey: priv, publicKey: pub }).toString("hex"));
  } catch (e) { return err(String(e)); }
}
export function chacha20Seal(keyHex: string, nonceHex: string, aad: string, plaintext: string): Result<string, string> {
  try {
    const c = crypto.createCipheriv("chacha20-poly1305", Buffer.from(keyHex, "hex"), Buffer.from(nonceHex, "hex"), { authTagLength: 16 });
    c.setAAD(Buffer.from(aad, "utf8"), { plaintextLength: Buffer.byteLength(plaintext, "utf8") });
    const enc = Buffer.concat([c.update(plaintext, "utf8"), c.final(), c.getAuthTag()]);
    return ok(enc.toString("base64"));
  } catch (e) { return err(String(e)); }
}
export function chacha20Open(keyHex: string, nonceHex: string, aad: string, ciphertextB64: string): Result<string, string> {
  try {
    const raw = Buffer.from(ciphertextB64, "base64");
    const ct = raw.subarray(0, raw.length - 16);
    const tag = raw.subarray(raw.length - 16);
    const d = crypto.createDecipheriv("chacha20-poly1305", Buffer.from(keyHex, "hex"), Buffer.from(nonceHex, "hex"), { authTagLength: 16 });
    d.setAAD(Buffer.from(aad, "utf8"), { plaintextLength: ct.length });
    d.setAuthTag(tag);
    return ok(Buffer.concat([d.update(ct), d.final()]).toString("utf8"));
  } catch (e) { return err(String(e)); }
}
function __gcmParams(keyHex: string, nonceHex: string): [Buffer, Buffer] {
  const key = Buffer.from(keyHex, "hex"), nonce = Buffer.from(nonceHex, "hex");
  if (key.length !== 16 || nonce.length !== 12) throw new Error("AES-128-GCM requires 16-byte key and 12-byte nonce");
  return [key, nonce];
}
export function aes128GcmSeal(keyHex: string, nonceHex: string, aad: string, plaintext: string): Result<string, string> {
  try {
    const [key, nonce] = __gcmParams(keyHex, nonceHex);
    const c = crypto.createCipheriv("aes-128-gcm", key, nonce);
    c.setAAD(Buffer.from(aad, "utf8"));
    return ok(Buffer.concat([c.update(plaintext, "utf8"), c.final(), c.getAuthTag()]).toString("base64"));
  } catch (e) { return err(String(e)); }
}
export function aes128GcmOpen(keyHex: string, nonceHex: string, aad: string, ciphertextB64: string): Result<string, string> {
  try {
    const [key, nonce] = __gcmParams(keyHex, nonceHex);
    const raw = Buffer.from(ciphertextB64, "base64");
    if (raw.length < 16) return err("AES-128-GCM ciphertext shorter than 16-byte tag");
    const d = crypto.createDecipheriv("aes-128-gcm", key, nonce, { authTagLength: 16 });
    d.setAAD(Buffer.from(aad, "utf8"));
    d.setAuthTag(raw.subarray(raw.length - 16));
    return ok(Buffer.concat([d.update(raw.subarray(0, raw.length - 16)), d.final()]).toString("utf8"));
  } catch (e) { return err(String(e)); }
}
function __gcm256Params(keyHex: string, nonceHex: string): [Buffer, Buffer] {
  if (!/^[a-f0-9]{64}$/i.test(keyHex) || !/^[a-f0-9]{24}$/i.test(nonceHex)) {
    throw new Error("AES-256-GCM requires 32-byte key and 12-byte nonce");
  }
  return [Buffer.from(keyHex, "hex"), Buffer.from(nonceHex, "hex")];
}
export function aes256GcmSeal(keyHex: string, nonceHex: string, aad: string, plaintext: string): Result<string, string> {
  try {
    const [key, nonce] = __gcm256Params(keyHex, nonceHex);
    const c = crypto.createCipheriv("aes-256-gcm", key, nonce);
    c.setAAD(Buffer.from(aad, "utf8"));
    return ok(Buffer.concat([c.update(plaintext, "utf8"), c.final(), c.getAuthTag()]).toString("base64"));
  } catch (e) { return err(String(e)); }
}
export function aes256GcmOpen(keyHex: string, nonceHex: string, aad: string, ciphertextB64: string): Result<string, string> {
  try {
    const [key, nonce] = __gcm256Params(keyHex, nonceHex);
    const raw = Buffer.from(ciphertextB64, "base64");
    if (raw.length < 16) return err("AES-256-GCM ciphertext shorter than 16-byte tag");
    const d = crypto.createDecipheriv("aes-256-gcm", key, nonce, { authTagLength: 16 });
    d.setAAD(Buffer.from(aad, "utf8"));
    d.setAuthTag(raw.subarray(raw.length - 16));
    return ok(Buffer.concat([d.update(raw.subarray(0, raw.length - 16)), d.final()]).toString("utf8"));
  } catch (e) { return err(String(e)); }
}
__REQUEST__
__LOCAL_SERVER__
import * as tls from "node:tls";

const socketScript = String.raw`
const {parentPort} = require("node:worker_threads");
const tls = require("node:tls");
const sockets = new Map();
let next = 1;
parentPort.on("message", ({command, buffer}) => {
  const state = new Int32Array(buffer,0,1);
  let done = false;
  function reply(value,error) {
    if (done) return;
    done = true;
    clearTimeout(timer);
    const bytes = Buffer.from(JSON.stringify({value,error:error && String(error)}));
    if (bytes.length > buffer.byteLength-4) {
      Atomics.store(state,0,-1);
      Atomics.notify(state,0);
      return;
    }
    Buffer.from(buffer,4).set(bytes);
    Atomics.store(state,0,bytes.length);
    Atomics.notify(state,0);
  }
  const {op,host,port,alpn,ca,cert,key,dev,handle,text} = command;
  let socket = sockets.get(handle);
  const fail = e => reply(null,e);
  const timer = setTimeout(() => {socket?.destroy();fail("TLS timeout")},10000);
  try {
    if (op === "connect") {
      if (!host.trim() || !Number.isInteger(port) || port < 1 || port > 65535) throw Error("invalid TLS address");
      if (cert !== undefined && (!cert.trim() || !key?.trim())) throw Error("client identity required");
      const ip = host.includes(":") || /^\d+\.\d+\.\d+\.\d+$/.test(host);
      socket = tls.connect({
        host,port,servername:ip ? undefined : host,minVersion:"TLSv1.3",
        ALPNProtocols:alpn ? [alpn] : undefined,ca:ca?.trim() || undefined,cert,key,
        rejectUnauthorized:!(dev && ["localhost","127.0.0.1","::1"].includes(host))
      });
      socket.on("error", fail);
      socket.once("secureConnect", () => {
        socket.off("error",fail).on("error", () => {});
        socket.off("close",closed);
        if (done) return socket.destroy();
        socket.setEncoding("utf8");
        sockets.set(next,socket);
        reply(next++);
      });
      function closed() { fail("TLS connection closed"); }
      socket.once("close",closed);
      return;
    }
    if (!socket) return op === "close" ? reply(false) : fail("no active TLS handle");
    if (op === "close") {
      sockets.delete(handle);
      socket.destroy();
      return reply(true);
    }
    if (op === "send") {
      if (!socket.writable) return fail(socket.errored || "TLS connection closed");
      return socket.write(text,e => e ? fail(e) : reply(Buffer.byteLength(text)));
    }
    function read() {
      socket.off("readable",read).off("end",read).off("close",read);
      const data = socket.read(Math.min(32768,socket.readableLength) || undefined);
      if (data !== null) return reply(data);
      if (socket.errored) return fail(socket.errored);
      if (socket.readableEnded || socket.destroyed) return reply("");
      socket.once("readable",read).once("end",read).once("close",read);
    }
    read();
  } catch(e) { fail(e); }
});
`;
let worker: Worker | undefined;
function socketCall<T>(command: Record<string,unknown>): T {
  if (!worker) {
    if (command.op !== "connect") throw new Error("no active TLS handle");
    worker = new Worker(socketScript,{eval:true});
    worker.unref();
    worker.on("error", () => { worker = undefined; });
  }
  const buffer = new SharedArrayBuffer(256*1024);
  const state = new Int32Array(buffer,0,1);
  worker.postMessage({command,buffer});
  if (Atomics.wait(state,0,0,13000) === "timed-out") throw new Error("TLS worker timeout");
  const length = Atomics.load(state,0);
  if (length < 0) throw new Error("TLS worker response too large");
  const result = JSON.parse(Buffer.from(buffer,4,length).toString());
  if (result.error) throw new Error(result.error);
  return result.value;
}
function socketResult<T>(command: Record<string,unknown>): Result<T,string> {
  try { return ok(socketCall<T>(command)); } catch(e) { return err(String(e)); }
}
export function connectVerified(host:string,port:number,alpn:string,ca:string): Result<number,string> {
  return socketResult({op:"connect",host,port,alpn,ca});
}
export function connectMtls(host:string,port:number,alpn:string,ca:string,cert:string,key:string): Result<number,string> {
  return socketResult({op:"connect",host,port,alpn,ca,cert,key});
}
export function connect(host:string,port:number,alpn:string): Result<number,string> {
  return socketResult({op:"connect",host,port,alpn,dev:true});
}
export function send(handle:number,text:string): Result<number,string> { return socketResult({op:"send",handle,text}); }
export function recv(handle:number): Result<string,string> { return socketResult({op:"recv",handle}); }
export function close(handle:number): boolean {
  try { return socketCall<boolean>({op:"close",handle}); } catch { return false; }
}
export function httpsFetchMtls(method:string,url:string,body:string,headersJson:string,ca:string,cert:string,key:string): Result<string,string> {
  if (!url.startsWith("https://")) return err("expected https:// URL");
  return fetchResult(method,url,body,headersJson,{ca,cert,key});
}
export function httpsFetchVerified(method:string,url:string,body:string,headersJson:string,ca:string): Result<string,string> {
  if (!url.startsWith("https://")) return err("expected https:// URL");
  return fetchResult(method,url,body,headersJson,{ca});
}
export function httpsFetch(method:string,url:string,body:string,headersJson:string): Result<string,string> {
  try {
    const ca = servers.certificates.get(new URL(url).origin) ?? "";
    return httpsFetchVerified(method,url,body,headersJson,ca);
  } catch(e) { return err(String(e)); }
}

type Der = { tag:number; bytes:Buffer; raw:Buffer };
function ensure(condition:unknown, message="invalid DER"): asserts condition {
  if (!condition) throw new Error(message);
}
function fields(input:Buffer): Der[] {
  const values:Der[] = [];
  for (let i=0;i<input.length;) {
    const start=i, tag=input[i++];
    ensure(i<input.length && (tag&31)!==31);
    let len=input[i++];
    if (len>=128) {
      const n=len-128;
      ensure(n>0 && n<=4 && i+n<=input.length && input[i]!==0);
      len=input.readUIntBE(i,n); i+=n;
      ensure(len>=128);
    }
    ensure(i+len<=input.length);
    values.push({tag,bytes:input.subarray(i,i+len),raw:input.subarray(start,i+len)});
    i+=len;
  }
  return values;
}
function one(input:Buffer, tag:number): Der {
  const items=fields(input);
  ensure(items.length===1 && items[0].tag===tag);
  return items[0];
}
function sequence(item:Der):Der[] {
  ensure(item.tag===48);
  return fields(item.bytes);
}
function oid(item:Der):string {
  ensure(item.tag===6);
  return item.bytes.toString("hex");
}
function bits(item:Der):Buffer {
  ensure(item.tag===3 && item.bytes[0]===0);
  return item.bytes.subarray(1);
}
const algorithms:Record<string,string> = {
  "2a8648ce3d040302":"ECDSA-SHA256","2a8648ce3d040303":"ECDSA-SHA384","2a8648ce3d040304":"ECDSA-SHA512",
  "2a864886f70d01010b":"RSA-SHA256","2a864886f70d01010c":"RSA-SHA384","2a864886f70d01010d":"RSA-SHA512",
  "2a864886f70d01010a":"RSA-PSS","2b6570":"Ed25519","2b6571":"Ed448"
};
function algorithm(item:Der):string {
  const name=algorithms[oid(sequence(item)[0])];
  ensure(name,"unsupported signature algorithm");
  return name;
}
function certificates(pem:string):crypto.X509Certificate[] {
  const blocks=pem.match(/-----BEGIN CERTIFICATE-----[\s\S]*?-----END CERTIFICATE-----/g);
  ensure(blocks?.length,"no PEM certificates found");
  return blocks.map(b=>new crypto.X509Certificate(b));
}
function inspectCert(cert:crypto.X509Certificate) {
  const [tbs,sig]=sequence(one(cert.raw,48));
  const parts=sequence(tbs);
  if(parts[0].tag===160) parts.shift();
  const [serial,inner,issuer,,subject,spki]=parts;
  ensure(inner.raw.equals(sig.raw),"signature algorithm mismatch");
  const extensions=new Map<string,Buffer>();
  const extra=parts.find(p=>p.tag===163);
  if(extra) for(const ext of sequence(one(extra.bytes,48))) {
    const items=sequence(ext), id=oid(items[0]);
    ensure(!extensions.has(id),"duplicate extension");
    if(items.length===3 && items[1].bytes[0]) {
      ensure(["551d0f","551d11","551d13","551d1e","551d25"].includes(id),"unknown critical certificate extension");
    }
    extensions.set(id,items[items.length-1].bytes);
  }
  const san=extensions.get("551d11");
  return {cert,serial,issuer,subject,key:bits(sequence(spki)[1]),sig,extensions,
    names:[subjectAsName(subject),...(san ? sequence(one(san,48)):[])]};
}
function subjectAsName(subject:Der):Der { return {tag:164,raw:subject.raw,bytes:subject.raw}; }
type CertificateInfo=ReturnType<typeof inspectCert>;
function rdns(name:Buffer):string[] {
  return sequence(one(name,48)).map(set=>{
    ensure(set.tag===49);
    return JSON.stringify(fields(set.bytes).map(attr=>{
      const [id,v]=sequence(attr);
      const value=[12,19,22].includes(v.tag) ? v.bytes.toString().trim().replace(/ +/g," ").toLowerCase():v.raw.toString("hex");
      return JSON.stringify([oid(id),value]);
    }).sort());
  });
}
function within(name:Der,base:Der):boolean {
  if(name.tag===130) {
    const dns=name.bytes.toString().toLowerCase(), suffix=base.bytes.toString().toLowerCase();
    return suffix.startsWith(".") ? dns.endsWith(suffix) : dns===suffix || dns.endsWith("."+suffix);
  }
  if(name.tag===135) {
    const n=name.bytes.length;
    return base.bytes.length===2*n && name.bytes.every((v,i)=>((v^base.bytes[i])&base.bytes[i+n])===0);
  }
  const parts=rdns(name.bytes);
  return rdns(base.bytes).every((rdn,i)=>parts[i]===rdn);
}
function checkCA(c:CertificateInfo,children:CertificateInfo[]) {
  const basic=c.extensions.get("551d13");
  ensure(c.cert.ca && basic,"issuer is not a CA");
  const [flag,limit]=sequence(one(basic,48));
  ensure(flag?.tag===1 && flag.bytes[0]===255,"invalid CA basic constraints");
  if(limit) {
    ensure(limit.tag===2 && limit.bytes.length<=6 && limit.bytes[0]<128);
    const depth=children.slice(1).filter(x=>!x.subject.raw.equals(x.issuer.raw)).length;
    ensure(depth<=limit.bytes.readUIntBE(0,limit.bytes.length),"CA path length exceeded");
  }
  const usage=c.extensions.get("551d0f");
  if(usage) ensure(one(usage,3).bytes[1]&4,"issuer lacks keyCertSign");
  const constraints=c.extensions.get("551d1e");
  if(!constraints) return;
  for(const group of sequence(one(constraints,48))) {
    ensure(group.tag===160 || group.tag===161);
    const bases=fields(group.bytes).map(tree=>{
      const items=sequence(tree);
      ensure(items.length===1 && [130,135,164].includes(items[0].tag),"unsupported name constraint");
      return items[0];
    });
    for(const child of children) for(const name of child.names) {
      const same=bases.filter(b=>b.tag===name.tag);
      if(same.length) ensure(same.some(b=>within(name,b))===(group.tag===160),"name constraint violation");
    }
  }
}
function checkTime(c:crypto.X509Certificate,now:number) {
  ensure(Date.parse(c.validFrom)<=now && now<=Date.parse(c.validTo),"certificate outside validity window");
}
function verifyPath(chain:crypto.X509Certificate[],roots:crypto.X509Certificate[],now:number) {
  const trusted=new Set(roots.map(r=>r.fingerprint256));
  const candidates=[...roots,...chain.slice(1)];
  let attempts=0;
  function walk(path:CertificateInfo[]):CertificateInfo[] {
    const child=path[path.length-1];
    if(trusted.has(child.cert.fingerprint256)) return path;
    let reason="no trusted issuer";
    for(const issuer of candidates) {
      if(!child.cert.checkIssued(issuer) || path.some(p=>p.cert.raw.equals(issuer.raw))) continue;
      ensure(++attempts<=100,"too many issuer candidates");
      try {
        checkTime(issuer,now);
        algorithm(child.sig);
        ensure(child.cert.verify(issuer.publicKey),"invalid certificate signature");
        const info=inspectCert(issuer);
        checkCA(info,path);
        if(issuer.keyUsage) ensure(issuer.keyUsage.includes("1.3.6.1.5.5.7.3.1") || issuer.keyUsage.includes("2.5.29.37.0"),"issuer disallows serverAuth");
        return walk([...path,info]);
      } catch(e) { reason=String(e); }
    }
    throw new Error(reason);
  }
  return walk([inspectCert(chain[0])]);
}
export function verifyCertChain(chainPem:string,caPem:string,hostname:string): Result<string,string> {
  try {
    ensure(hostname.trim() && !/[\s*\0]/.test(hostname),"invalid hostname");
    const chain=certificates(chainPem), leaf=chain[0], now=Date.now();
    for(const cert of chain) checkTime(cert,now);
    const ip=hostname.includes(":") || /^\d+\.\d+\.\d+\.\d+$/.test(hostname);
    ensure(ip ? leaf.checkIP(hostname) : leaf.checkHost(hostname,{subject:"never",partialWildcards:false,multiLabelWildcards:false}),"hostname mismatch");
    if(leaf.keyUsage) ensure(leaf.keyUsage.includes("1.3.6.1.5.5.7.3.1"),"missing serverAuth EKU");
    const roots=caPem.trim() ? certificates(caPem) : tls.rootCertificates.map(p=>new crypto.X509Certificate(p));
    const verified=verifyPath(chain,roots,now);
    const path=verified.map(x=>x.cert.subject.match(/(?:^|\n)CN=([^\n]*)/)?.[1] ?? x.cert.subject);
    return ok(JSON.stringify({valid:true,subject:path[0],root:path[path.length-1],path,
      signatureAlgorithm:algorithm(verified[0].sig),notAfterUnix:Date.parse(leaf.validTo)/1000}));
  } catch(e) { return err(String(e)); }
}

function hash(data:Buffer,algorithm="sha1"):Buffer {
  return crypto.createHash(algorithm).update(data).digest();
}
function ocspRequest(leaf:CertificateInfo,issuer:CertificateInfo):Buffer {
  const id=der(48,Buffer.from("300906052b0e03021a0500","hex"),der(4,hash(issuer.subject.raw)),der(4,hash(issuer.key)),leaf.serial.raw);
  return der(48,der(48,der(48,der(48,id))));
}
function signedBy(data:Der,alg:Der,signature:Der,c:CertificateInfo):boolean {
  const name=algorithm(alg);
  ensure(name!=="RSA-PSS","unsupported response signature parameters");
  const kind=c.cert.publicKey.asymmetricKeyType;
  ensure(kind===(name.startsWith("ECDSA")?"ec":name.startsWith("RSA")?"rsa":name.toLowerCase()),"wrong signature key type");
  return crypto.verify(name.startsWith("Ed")?null:name.split("-")[1],data.raw,c.cert.publicKey,bits(signature));
}
function timestamp(item:Der):number {
  const str=item.bytes.toString();
  ensure((item.tag===23 && /^\d{12}Z$/.test(str)) || (item.tag===24 && /^\d{14}Z$/.test(str)),"invalid response time");
  const full=item.tag===23 ? (Number(str.slice(0,2))<50?"20":"19")+str : str;
  const date=new Date(full.slice(0,4)+"-"+full.slice(4,6)+"-"+full.slice(6,8)+"T"+full.slice(8,10)+":"+full.slice(10,12)+":"+full.slice(12));
  ensure(date.toISOString().replace(/[-T:]/g,"").replace(".000","")===full);
  return date.getTime();
}
function fresh(start:Der,end:Der|undefined,now:number) {
  ensure(timestamp(start)<=now && (!end || timestamp(end)>=now),"stale revocation data");
}
function checkCRL(list:Der[],leaf:CertificateInfo,issuer:CertificateInfo,now:number) {
  const [data,alg,sig]=list;
  const usage=issuer.extensions.get("551d0f");
  if(usage) ensure(one(usage,3).bytes[1]&2,"issuer lacks cRLSign");
  ensure(list.length===3 && signedBy(data,alg,sig,issuer),"invalid CRL signature");
  const tbs=sequence(data);
  if(tbs[0].tag===2) tbs.shift();
  const [inner,name,start]=tbs.splice(0,3);
  ensure(inner.raw.equals(alg.raw) && name.raw.equals(issuer.subject.raw),"CRL issuer or algorithm mismatch");
  fresh(start,[23,24].includes(tbs[0]?.tag)?tbs.shift():undefined,now);
  if(tbs[0]?.tag===48) for(const entry of sequence(tbs.shift()!)) {
    const [serial,date]=sequence(entry);
    timestamp(date);
    ensure(!serial.raw.equals(leaf.serial.raw),"certificate revoked (crl)");
  }
  if(tbs.length) {
    ensure(tbs.length===1 && tbs[0].tag===160);
    for(const ext of sequence(one(tbs[0].bytes,48))) {
      const items=sequence(ext);
      ensure(items.length===2 && !["551d1b","551d1c"].includes(oid(items[0])),"unsupported CRL scope");
    }
  }
}
function checkOCSP(response:Der[],leaf:CertificateInfo,issuer:CertificateInfo,now:number) {
  ensure(response.length===2 && response[0].tag===10 && response[0].bytes.equals(Buffer.of(0)) && response[1].tag===160,"OCSP response error");
  const [type,octets]=sequence(one(response[1].bytes,48));
  ensure(oid(type)==="2b0601050507300101" && octets.tag===4,"expected BasicOCSPResponse");
  const [data,alg,sig,embedded]=sequence(one(octets.bytes,48));
  const parts=sequence(data);
  if(parts[0].tag===160) parts.shift();
  const [id,produced,responses]=parts;
  ensure(timestamp(produced)<=now,"future OCSP response");
  const signers=[issuer];
  if(embedded) for(const raw of sequence(one(embedded.bytes,48))) {
    const cert=new crypto.X509Certificate(raw.raw);
    if(!cert.keyUsage?.includes("1.3.6.1.5.5.7.3.9") || !cert.checkIssued(issuer.cert) || !cert.verify(issuer.cert.publicKey)) continue;
    const signer=inspectCert(cert), usage=signer.extensions.get("551d0f");
    if(!usage || (one(usage,3).bytes[1]&128)) signers.push(signer);
  }
  ensure(signers.some(c=>{
    const matches=id.tag===161 ? id.bytes.equals(c.subject.raw) : id.tag===162 && one(id.bytes,4).bytes.equals(hash(c.key));
    if(!matches) return false;
    checkTime(c.cert,now);
    return signedBy(data,alg,sig,c);
  }),"invalid OCSP signature or responder");
  const digests:Record<string,string>={"2b0e03021a":"sha1","608648016503040201":"sha256","608648016503040202":"sha384","608648016503040203":"sha512"};
  for(const entry of sequence(responses)) {
    const [certID,status,start,next]=sequence(entry);
    const [digest,name,key,serial]=sequence(certID);
    ensure(name.tag===4 && key.tag===4 && serial.tag===2 && start.tag===24,"invalid OCSP SingleResponse");
    const h=digests[oid(sequence(digest)[0])];
    if(!h || !serial.raw.equals(leaf.serial.raw) || !name.bytes.equals(hash(issuer.subject.raw,h)) || !key.bytes.equals(hash(issuer.key,h))) continue;
    fresh(start,next?.tag===160?one(next.bytes,24):undefined,now);
    ensure(status.tag!==161,"certificate revoked (ocsp)");
    ensure(status.tag===128 && !status.bytes.length,"unknown OCSP status");
    return;
  }
  throw new Error("no matching OCSP CertID");
}
function discover(leaf:CertificateInfo):[string,boolean] {
  const aia=leaf.extensions.get("2b06010505070101");
  if(aia) for(const desc of sequence(one(aia,48))) {
    const [method,uri]=sequence(desc);
    if(oid(method)==="2b06010505073001" && uri.tag===134 && /^https?:\/\//.test(uri.bytes.toString())) return [uri.bytes.toString(),false];
  }
  const dp=leaf.extensions.get("551d1f");
  if(dp) for(const dist of sequence(one(dp,48))) {
    const name=sequence(dist)[0];
    if(name.tag!==160) continue;
    const full=fields(name.bytes)[0];
    if(full.tag===160) for(const uri of fields(full.bytes)) {
      if(uri.tag===134 && /^https?:\/\//.test(uri.bytes.toString())) return [uri.bytes.toString(),true];
    }
  }
  throw new Error("no OCSP or CRL revocation source found in certificate");
}
export function checkRevocation(leafPem:string,issuerPem:string,source:string): Result<string,string> {
  try {
    const leaf=inspectCert(certificates(leafPem)[0]),issuer=inspectCert(certificates(issuerPem)[0]);
    algorithm(leaf.sig);
    ensure(issuer.cert.ca && leaf.cert.checkIssued(issuer.cert) && leaf.cert.verify(issuer.cert.publicKey),"invalid leaf issuer");
    let [url,crl]=source.trim() ? [source.trim().replace(/^ocsp:/,""),false] as const : discover(leaf);
    let raw:Buffer;
    if(url.includes("-----BEGIN X509 CRL-----")) {
      crl=true; raw=Buffer.from(url);
    } else {
      crl=crl || /\.crl$/i.test(url);
      const res=request(crl?"GET":"POST",url,crl?"":ocspRequest(leaf,issuer).toString("base64"),
        crl?"{}":'{"content-type":"application/ocsp-request"}',{binary:true});
      ensure(res.status===200,"revocation HTTP status "+res.status);
      raw=Buffer.from(res.body,"base64");
    }
    const pem=raw.toString("latin1").match(/-----BEGIN X509 CRL-----([\s\S]*?)-----END X509 CRL-----/);
    if(pem) { raw=Buffer.from(pem[1],"base64"); crl=true; }
    const list=sequence(one(raw,48)), now=Date.now();
    const method=crl || list[0].tag===48 ? "crl":"ocsp";
    if(method==="crl") checkCRL(list,leaf,issuer,now);
    else checkOCSP(list,leaf,issuer,now);
    return ok(JSON.stringify({status:"good",method,serialHex:leaf.serial.bytes.toString("hex").replace(/^(00)+/,""),checkedAtUnix:Math.floor(now/1000)}));
  } catch(e) { return err(e instanceof Error ? e.message : String(e)); }
}
export function mockServerStart(addr: string, responsePrefix: string, maxConns: number): Result<string,string> {
  return startLocalServer(addr, maxConns, {prefix:responsePrefix});
}
export function httpsServerStart(router: number, addr: string, maxRequests: number): Result<string,string> {
  return servers.startHTTPS?.(router, addr, maxRequests) ?? err("HTTP router unavailable");
}
"#
        }
        _ => return None,
    };
    Some(
        raw.replace("__LOCAL_SERVER__", LOCAL_SERVER)
            .replace("__REQUEST__", SYNC_REQUEST)
            .replace("__WIRE__", WIRE)
            .replace("__RPC__", RPC)
            .replace("__RT__", rt_q),
    )
}

const LOCAL_SERVER: &str = r#"function der(tag:number,...parts:Buffer[]):Buffer {
  const b=Buffer.concat(parts), n=b.length;
  if (n > 65535) throw new Error("DER value too large");
  return Buffer.concat([Buffer.from([tag,...(n<128?[n]:n<256?[129,n]:[130,n>>8,n&255])]),b]);
}
import { Worker } from "node:worker_threads";

type ServerRegistry = {
  certificates: Map<string, string>;
  startHTTPS?: (router: number, addr: string, limit: number) => Result<string,string>;
};
const globals = globalThis as typeof globalThis & { __clarityServers?: ServerRegistry };
const servers: ServerRegistry = globals.__clarityServers ??= { certificates: new Map() };

function localIdentity() {
  const { publicKey, privateKey } = crypto.generateKeyPairSync("ec", { namedCurve: "prime256v1" });
  const hex = (s: string) => Buffer.from(s, "hex");
  const algorithm = hex("300a06082a8648ce3d040302"); // ecdsa-with-SHA256
  const name = der(48, der(49, der(48, hex("0603550403"), der(12, Buffer.from("localhost")))));
  const now = Date.now();
  const utc = (ms: number) => der(23, Buffer.from(new Date(ms).toISOString().slice(2,19).replace(/\D/g,"") + "Z"));
  const names = der(48, der(130, Buffer.from("localhost")), der(135, hex("7f000001")), der(135, hex("00000000000000000000000000000001")));
  const extensions = der(163, der(48, der(48, hex("0603551d11"), der(4, names))));
  const tbs = der(48, hex("a003020102"), der(2, Buffer.from([1]), crypto.randomBytes(15)),
    algorithm, name, der(48, utc(now - 60000), utc(now + 3600000)), name,
    publicKey.export({type:"spki", format:"der"}), extensions);
  const signature = crypto.sign("sha256", tbs, privateKey);
  const cert = new crypto.X509Certificate(der(48, tbs, algorithm, der(3, Buffer.from([0]), signature))).toString();
  return { cert, key: privateKey.export({type:"pkcs8", format:"pem"}).toString() };
}

const serverScript = String.raw`
const {workerData, parentPort} = require("node:worker_threads");
const {signal, host, port, identity, prefix, routes, router} = workerData;
const state = new Int32Array(signal, 0, 1);
function ready(port, error) {
  if (error) Buffer.from(signal,4).write(String(error));
  Atomics.store(state,0,port);
  Atomics.notify(state,0);
}
let remaining = workerData.limit;
const options = {...identity, minVersion:"TLSv1.3", handshakeTimeout:10000};
let server;
if (routes) {
  const routers = new Map([[router, routes]]);
  parentPort.on("message", list => routers.set(router, list));
  const dispatch = makeDispatch(routers);
  const protocol = workerData.protocol;
  const sessions = new Set();
  const handler = (req,res) => {
    if (remaining <= 0) return res.writeHead(503).end();
    if (--remaining === 0) {
      server.close();
      for (const session of sessions) session.close();
    }
    if (protocol === "https") res.setHeader("Connection", "close");
    const chunks = [];
    req.on("error", () => res.destroy());
    req.on("data", chunk => chunks.push(chunk));
    req.on("end", () => {
      try {
        const d = JSON.parse(dispatch(router, req.method, req.url, Buffer.concat(chunks).toString()));
        res.writeHead(d.status, d.headers).end(d.body);
      } catch { res.writeHead(400).end(); }
    });
  };
  const h2 = require("node:http2");
  server = protocol === "h2c" ? h2.createServer(handler) :
    protocol === "h2" ? h2.createSecureServer({...options, ALPNProtocols:["h2"]},handler) :
    require("node:https").createServer(options,handler);
  server.on("session",session=>{
    sessions.add(session);
    session.once("close",()=>sessions.delete(session));
  });
  server.setTimeout(10000, socket => socket.destroy());
} else {
  server = require("node:tls").createServer(options, socket => {
    if (remaining <= 0) return socket.destroy();
    if (--remaining === 0) server.close();
    socket.on("error", () => socket.destroy());
    socket.setTimeout(10000, () => socket.destroy());
    socket.once("data", data => socket.end(prefix.startsWith("HTTP/") ? prefix : Buffer.concat([Buffer.from(prefix),data])));
  });
}
server.on("close", () => parentPort.close());
server.on("error", err => { ready(-1,err); parentPort.close(); });
server.listen(port,host, () => ready(server.address().port));
`;

type ServerMode = { prefix: string } | {
  protocol:"https"|"h2"|"h2c"; router: number; routes: readonly unknown[]; dispatchSource: string; workers: Set<Worker>;
};

function startLocalServer(addr: string, limit: number, mode: ServerMode): Result<string,string> {
  try {
    const match = /^(?:\[([^\]]+)\]|([^:]*)):(\d+)$/.exec(addr);
    if (!match || Number(match[3]) > 65535) return err("invalid TLS address");
    const host = match[1] || match[2] || "127.0.0.1";
    const identity = localIdentity();
    const signal = new SharedArrayBuffer(4096);
    const state = new Int32Array(signal,0,1);
    const https = "routes" in mode;
    const script = (https ? mode.dispatchSource : "") + serverScript;
    const config = https ? {router:mode.router, routes:mode.routes, protocol:mode.protocol} : mode;
    const worker = new Worker(script, {eval:true, workerData:{
      ...config, signal, identity, host, port:Number(match[3]), limit:Math.max(1,limit)
    }});
    worker.on("error", () => worker.terminate());
    worker.unref();
    if (Atomics.wait(state,0,0,10000) === "timed-out") {
      void worker.terminate();
      return err("TLS server startup timed out");
    }
    const port = Atomics.load(state,0);
    if (port < 0) return err(Buffer.from(signal,4).toString().split("\0")[0]);
    const address = (host.includes(":") ? "[" + host + "]" : host) + ":" + port;
    if (!https) return ok(address);
    const origin = mode.protocol === "h2c" ? address : "https://" + address;
    servers.certificates.set(origin, identity.cert);
    mode.workers.add(worker);
    worker.once("exit", () => {
      mode.workers.delete(worker);
      if (servers.certificates.get(origin) === identity.cert) servers.certificates.delete(origin);
    });
    return ok(origin);
  } catch (e) { return err(String(e)); }
}
"#;

const SYNC_REQUEST: &str = r#"__RPC__
type RequestOptions = {
  ca?: string; cert?: string; key?: string; h2?: boolean; binary?: boolean;
};
type ResponseData = { status: number; headers: Record<string,string>; body: string; alpn?: string };

const requestScript = String.raw`
serve(parentPort, input => new Promise((resolve,reject) => {
  const fail = e => reject(new Error(String(e)));
  const { url, method, headers, body, ca, cert, key, h2, binary } = input;
  const target = new URL(url);
  const options = { minVersion: "TLSv1.3", ca, cert, key, rejectUnauthorized: true };
  const payload = Buffer.from(body, binary ? "base64" : "utf8");
  function collect(stream, status, fields, session) {
    const chunks = [];
    let size = 0;
    stream.on("error", fail).on("aborted", () => fail("response aborted"));
    stream.on("data", chunk => {
      size += chunk.length;
      if (size > 16 * 1024 * 1024) fail("response too large");
      chunks.push(chunk);
    });
    stream.on("end", () => {
      if (!status || (session && stream.rstCode)) return fail("incomplete response");
      const headers = Object.create(null);
      for (const [k,v] of Object.entries(fields)) {
        if (!k.startsWith(":")) headers[k.toLowerCase()] = Array.isArray(v) ? v[0] : v;
      }
      const body = Buffer.concat(chunks).toString(binary ? "base64" : "utf8");
      resolve({status, headers, body, ...(session ? {protocol:"h2", alpn:target.protocol==="https:"?"h2":undefined} : {})});
      session?.destroy();
    });
  }
  if (h2) {
    const session = require("node:http2").connect(target.origin, {...options, ALPNProtocols:["h2"]});
    session.on("error", fail).once("connect", () => {
      if (target.protocol==="https:" && session.alpnProtocol !== "h2") return fail("server did not negotiate HTTP/2");
      let req;
      try { req=session.request({...headers, ":method":method, ":path":target.pathname+target.search}, {endStream:false}); }
      catch(e) { return fail(e); }
      req.on("error", fail).once("response", fields => collect(req, fields[":status"], fields, session));
      req.end(payload);
    });
  } else {
    const mod = target.protocol === "https:" ? require("node:https") : require("node:http");
    const req = mod.request(target, {...options, method, headers, agent:false}, res => collect(res,res.statusCode,res.headers));
    req.on("error", fail).end(payload);
  }
}));
`;

function request(method: string, url: string, body: string, headersJson: string, options: RequestOptions): ResponseData {
  if (!/^https?:\/\//.test(url)) throw new Error("expected HTTP or HTTPS URL");
  if (options.cert !== undefined && (!options.cert.trim() || !options.key?.trim())) throw new Error("client identity required");
  const headers = JSON.parse(headersJson.trim() || "{}");
  if (!headers || typeof headers !== "object" || Array.isArray(headers) ||
      Object.entries(headers).some(([k,v])=>k.startsWith(":") || typeof v!=="string")) {
    throw new Error("expected a JSON object with string headers");
  }
  const worker = new RpcWorker(rpcScript+requestScript,{eval:true});
  try {
    return call(worker,{method:method.toUpperCase(),url,body,headers,...options,ca:options.ca?.trim() || undefined});
  } finally { void worker.terminate(); }
}
function fetchResult(method: string, url: string, body: string, headersJson: string, options: RequestOptions = {}): Result<string,string> {
  try { return ok(JSON.stringify(request(method,url,body,headersJson,options))); }
  catch(e) { return err(String(e)); }
}
"#;

const RPC: &str = r#"import { MessageChannel, MessagePort, receiveMessageOnPort, Worker as RpcWorker } from "node:worker_threads";

function call<T>(port: RpcWorker | MessagePort, input: unknown, transfer: MessagePort[]=[]): T {
  const {port1,port2} = new MessageChannel();
  const state = new Int32Array(new SharedArrayBuffer(4));
  try {
    port.postMessage({input,state,reply:port2},[port2,...transfer]);
    if (Atomics.wait(state,0,0,15000) === "timed-out") {
      if (port instanceof RpcWorker) void port.terminate();
      throw new Error("worker timed out");
    }
    const result = receiveMessageOnPort(port1)?.message;
    if (!result || result.error) throw new Error(result?.error || "worker stopped");
    return result.value;
  } finally { port1.close(); }
}

const rpcScript = String.raw`
const {parentPort,workerData} = require("node:worker_threads");
function serve(port, handler) {
  port.on("message", async ({input,state,reply}) => {
    try { reply.postMessage({value:await handler(input)}); }
    catch (e) { reply.postMessage({error:String(e)}); }
    finally {
      reply.close();
      Atomics.store(state,0,1);
      Atomics.notify(state,0);
    }
  });
}
`;
"#;

const WIRE: &str = r#"__RPC__
const socketScript=String.raw`
const net=require("node:net");
const {once}=require("node:events");
function reader(socket) {
  const chunks=socket[Symbol.asyncIterator]();
  let buf=Buffer.alloc(0);
  async function take(size) {
    if (!Number.isInteger(size)||size<0||size>64*1024*1024) throw Error("invalid frame size");
    const parts=[];
    while (size>buf.length) {
      parts.push(buf);
      size-=buf.length;
      const next=await chunks.next();
      if (next.done) throw Error("connection closed");
      buf=next.value;
    }
    const last=buf.subarray(0,size);
    buf=buf.subarray(size);
    return parts.length ? Buffer.concat([...parts,last]) : last;
  }
  return take;
}
let socket,read,server,remaining,active=0;
const clients=new Set();
function consume() {
  if (remaining<=0) throw Error("request limit reached");
  active++;
  if (--remaining===0) server.close();
}
function finish() {
  if (--active===0 && remaining===0) {
    for (const client of clients) client.end();
    workerData?.sql?.close();
    parentPort.close();
  }
}
serve(parentPort,async input=>{
  if (input.op==="listen") {
    const m=/^(?:\[([^\]]+)\]|([^:]*)):(\d+)$/.exec(input.addr||"127.0.0.1:0");
    if (!m) throw Error("invalid address");
    const host=m[1]||m[2]||"127.0.0.1";
    if (!["127.0.0.1","localhost","::1"].includes(host)) throw Error("mock requires loopback");
    remaining=Math.max(1,input.limit);
    server=net.createServer(c=>{
      clients.add(c);
      c.on("error",()=>c.destroy()).on("close",()=>clients.delete(c));
      handle(c,reader(c),input).catch(()=>c.destroy());
    });
    server.listen(Number(m[3]),host);
    await once(server,"listening");
    return (host.includes(":")?"["+host+"]":host)+":"+server.address().port;
  }
  if (input.op==="connect") {
    socket=net.createConnection({host:input.host,port:input.port});
    socket.on("error",()=>socket.destroy());
    await once(socket,"connect");
    read=reader(socket);
    return login(socket,read,input);
  }
  if (input.op==="close") {
    socket.end(termination,()=>socket.destroy());
    parentPort.close();
    return;
  }
  return request(socket,read,input);
});
`;
let nextConnection=1;
const connections=new Map<number,RpcWorker>();
function launch(sql?:MessagePort):RpcWorker {
  const w=new RpcWorker(rpcScript+socketScript+protocolScript,{eval:true,workerData:{sql},transferList:sql?[sql]:[]});
  w.unref();
  return w;
}
function listen(addr:string,limit:number,password?:string,sql?:MessagePort):Result<string,string> {
  const worker=launch(sql);
  try { return ok(call(worker,{op:"listen",addr,limit,password})); }
  catch(e) { void worker.terminate();return err(String(e)); }
}
function dial(input:object):Result<number,string> {
  const worker=launch();
  try {
    call(worker,{op:"connect",...input});
    const id=nextConnection++;
    connections.set(id,worker);
    return ok(id);
  } catch(e) { void worker.terminate();return err(String(e)); }
}
function send<V,T>(handle:number,input:object,decode:(value:V)=>T):Result<T,string> {
  const worker=connections.get(handle);
  if (!worker) return err("invalid connection");
  try { return ok(decode(call(worker,input))); }
  catch(e) { return err(String(e)); }
}
export function close(handle:number):boolean {
  const worker=connections.get(handle);
  if (!worker) return false;
  connections.delete(handle);
  try { call(worker,{op:"close"});return true; }
  catch { void worker.terminate();return false; }
}
"#;
