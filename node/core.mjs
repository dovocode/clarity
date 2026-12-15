import { execFileSync } from "node:child_process";
import fs from "node:fs";
import moduleApi, { createRequire } from "node:module";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(HERE, "..");
const CLARITY_RUNTIME_URL = "clarity:runtime";
const CLARITY_BUILTIN_PREFIX = "clarity:builtin/";
const CLARITY_PKG_PREFIX = /^clarity:(rust|go|ts|typescript)\/(.+)$/;

let cachedClarityBin = null;
let cachedRuntimeSource = null;
const moduleCache = new Map();
const builtinModuleCache = new Map();
const packageEntryCache = new Map();

function isVirtualClarityUrl(url) {
  return Boolean(url && (url === CLARITY_RUNTIME_URL || url.startsWith(CLARITY_BUILTIN_PREFIX)));
}

function parseClarityQuery(specifier) {
  const qIdx = specifier.indexOf("?");
  if (qIdx === -1) {
    return { clean: specifier, allowWasm: false, allowNative: false, suffix: "" };
  }
  const clean = specifier.slice(0, qIdx);
  const query = specifier.slice(qIdx + 1);
  const parts = query.split("&");
  const allowWasm = parts.some((p) => p === "wasm" || p === "wasm=1" || p === "wasm=true");
  const allowNative = parts.some((p) => p === "native" || p === "native=1" || p === "native=true");
  const tags = [];
  if (allowWasm) tags.push("wasm");
  if (allowNative) tags.push("native");
  return {
    clean,
    allowWasm,
    allowNative,
    suffix: tags.length > 0 ? `?${tags.join("&")}` : "",
  };
}

function isTranspilableFile(filePath) {
  return /\.(?:clarity|rs|go)$/i.test(filePath);
}

function isInsideNodeModules(filePath) {
  return /(?:^|[\\/])node_modules(?:[\\/]|$)/.test(filePath);
}

function parseNodeVersion() {
  const [major, minor] = process.versions.node.split(".").map((n) => Number.parseInt(n, 10) || 0);
  return { major, minor };
}

export function supportsNativeModuleTypeScript() {
  const { major, minor } = parseNodeVersion();
  return major > 22 || (major === 22 && minor >= 15);
}

export function findClarityBinary() {
  if (process.env.CLARITY_BIN) {
    return process.env.CLARITY_BIN;
  }
  if (cachedClarityBin) {
    return cachedClarityBin;
  }
  const exe = process.platform === "win32" ? "clarity.exe" : "clarity";
  const candidates = [
    path.join(REPO_ROOT, "target", "release", exe),
    path.join(REPO_ROOT, "target", "debug", exe),
  ];
  for (const candidate of candidates) {
    if (fs.existsSync(candidate)) {
      cachedClarityBin = candidate;
      return candidate;
    }
  }
  cachedClarityBin = exe;
  return exe;
}

export function resolveEntryFilePath(argv1 = process.argv[1]) {
  if (!argv1) return null;
  try {
    const abs = path.resolve(argv1);
    if (fs.existsSync(abs)) {
      return fs.realpathSync(abs);
    }
    return abs;
  } catch {
    return path.resolve(argv1);
  }
}

function canonicalizePath(filePath) {
  try {
    return fs.realpathSync(filePath);
  } catch {
    return path.resolve(filePath);
  }
}

export function clearCache() {
  moduleCache.clear();
  packageEntryCache.clear();
  cachedRuntimeSource = null;
}

export function getRuntimeTypeScript() {
  if (cachedRuntimeSource !== null) {
    return cachedRuntimeSource;
  }
  const bin = findClarityBinary();
  try {
    cachedRuntimeSource = execFileSync(bin, ["transpile", "--runtime-ts"], {
      encoding: "utf8",
      maxBuffer: 16 * 1024 * 1024,
    });
    return cachedRuntimeSource;
  } catch (err) {
    throw formatClarityExecError(bin, "--runtime-ts", err);
  }
}

export function transpileClarityPackage(
  lang,
  pkgName,
  fromDir = process.cwd(),
  { allowWasm = false, allowNative = false } = {},
) {
  const canonFrom = canonicalizePath(fromDir);
  const pkgKey = `${lang}\u0000${pkgName}\u0000${canonFrom}\u0000${allowWasm ? "1" : "0"}\u0000${allowNative ? "1" : "0"}`;
  const cachedEntry = packageEntryCache.get(pkgKey);
  if (cachedEntry !== undefined) {
    return cachedEntry;
  }

  const bin = findClarityBinary();
  const args = [
    "transpile",
    "--package",
    `${lang}:${pkgName}`,
    "--from-dir",
    canonFrom,
    "--target",
    "ts",
    "--in-place",
    "--no-main",
    "--json",
  ];
  if (allowWasm) {
    args.push("--allow-wasm");
  }
  if (allowNative) {
    args.push("--allow-native");
  }

  let raw;
  try {
    raw = execFileSync(bin, args, {
      encoding: "utf8",
      maxBuffer: 64 * 1024 * 1024,
    });
  } catch (err) {
    throw formatClarityExecError(bin, `clarity:${lang}/${pkgName}`, err);
  }

  const payload = JSON.parse(raw);
  if (typeof payload.runtime === "string") {
    cachedRuntimeSource = payload.runtime;
  }
  if (payload.modules && typeof payload.modules === "object") {
    for (const [modPath, tsSource] of Object.entries(payload.modules)) {
      if (modPath.startsWith(CLARITY_BUILTIN_PREFIX)) {
        builtinModuleCache.set(modPath, tsSource);
        continue;
      }
      const modCanonical = canonicalizePath(modPath);
      moduleCache.set(`${modCanonical}\u00000`, tsSource);
    }
  }

  if (typeof payload.entry !== "string" || !payload.entry) {
    throw new Error(`Clarity compiler did not report an entry file for 'clarity:${lang}/${pkgName}'`);
  }
  const entryCanonical = canonicalizePath(payload.entry);
  packageEntryCache.set(pkgKey, entryCanonical);
  return entryCanonical;
}

export function transpileClarityFile(
  filePath,
  { isEntry = false, allowWasm = false, allowNative = false } = {},
) {
  const canonical = canonicalizePath(filePath);
  const cacheKey = `${canonical}\u0000${isEntry ? "1" : "0"}`;
  const hit = moduleCache.get(cacheKey);
  if (hit !== undefined) {
    return hit;
  }

  const bin = findClarityBinary();
  const args = ["transpile", canonical, "--target", "ts", "--in-place", "--json"];
  if (!isEntry) {
    args.push("--no-main");
  }
  if (allowWasm) {
    args.push("--allow-wasm");
  }
  if (allowNative) {
    args.push("--allow-native");
  }

  let raw;
  try {
    raw = execFileSync(bin, args, {
      encoding: "utf8",
      maxBuffer: 64 * 1024 * 1024,
    });
  } catch (err) {
    throw formatClarityExecError(bin, canonical, err);
  }

  const payload = JSON.parse(raw);
  if (typeof payload.runtime === "string") {
    cachedRuntimeSource = payload.runtime;
  }
  if (payload.modules && typeof payload.modules === "object") {
    for (const [modPath, tsSource] of Object.entries(payload.modules)) {
      if (modPath.startsWith(CLARITY_BUILTIN_PREFIX)) {
        builtinModuleCache.set(modPath, tsSource);
        continue;
      }
      const modCanonical = canonicalizePath(modPath);
      const modIsEntry = modCanonical === canonical && isEntry;
      moduleCache.set(`${modCanonical}\u0000${modIsEntry ? "1" : "0"}`, tsSource);
    }
  }

  const resolved = moduleCache.get(cacheKey);
  if (resolved === undefined) {
    throw new Error(`Clarity compiler did not emit module output for '${canonical}'`);
  }
  return resolved;
}

function formatClarityExecError(bin, target, err) {
  if (err && err.code === "ENOENT") {
    return new Error(
      `Could not find the Clarity compiler binary '${bin}'. Build it with 'cargo build --release', put 'clarity' on PATH, or set CLARITY_BIN.`,
    );
  }
  const stderr = err && err.stderr ? String(err.stderr).trim() : "";
  const msg = stderr || (err && err.message) || String(err);
  return new Error(`Clarity compilation failed for '${target}':\n${msg}`);
}

function needsFullTsTransform(tsSource) {
  // Experimental decorators or TS constructor parameter properties cannot use strip-only mode.
  if (/(?:^|\n)[ \t]*@[A-Za-z_$]/.test(tsSource)) {
    return true;
  }
  if (/constructor\s*\([^)]*\b(?:public|private|protected|readonly)\b/.test(tsSource)) {
    return true;
  }
  return false;
}

function tryTranspileWithProjectTypeScript(tsSource, filePath) {
  try {
    const req = createRequire(filePath);
    const ts = req("typescript");
    const result = ts.transpileModule(tsSource, {
      fileName: filePath,
      compilerOptions: {
        target: ts.ScriptTarget.ES2022,
        module: ts.ModuleKind.ESNext,
        experimentalDecorators: true,
        emitDecoratorMetadata: true,
        esModuleInterop: true,
        inlineSourceMap: true,
      },
    });
    return result.outputText;
  } catch {
    return null;
  }
}

export function prepareModuleLoad(tsSource, filePath) {
  const mustTransform = needsFullTsTransform(tsSource);
  // Node refuses native type stripping for files inside node_modules (ERR_UNSUPPORTED_NODE_MODULES_TYPE_STRIPPING).
  const inNodeModules = Boolean(filePath && isInsideNodeModules(filePath));
  if (!mustTransform && !inNodeModules && supportsNativeModuleTypeScript()) {
    return {
      format: "module-typescript",
      source: tsSource,
    };
  }

  if (mustTransform && filePath && !isVirtualClarityUrl(filePath)) {
    const transpiled = tryTranspileWithProjectTypeScript(tsSource, filePath);
    if (transpiled !== null) {
      return {
        format: "module",
        source: transpiled,
      };
    }
  }

  if (typeof moduleApi.stripTypeScriptTypes === "function") {
    const mode = mustTransform ? "transform" : "strip";
    return {
      format: "module",
      source: moduleApi.stripTypeScriptTypes(tsSource, { mode }),
    };
  }

  if (filePath && !isVirtualClarityUrl(filePath)) {
    const transpiled = tryTranspileWithProjectTypeScript(tsSource, filePath);
    if (transpiled !== null) {
      return {
        format: "module",
        source: transpiled,
      };
    }
  }

  throw new Error(
    `Node ${process.versions.node} cannot strip TypeScript natively and no local 'typescript' package was found. Upgrade to Node >= 22.15 or install 'typescript'.`,
  );
}

function fileExists(p) {
  try {
    return fs.statSync(p).isFile();
  } catch {
    return false;
  }
}

function probeLocalFile(baseDir, specifier) {
  const rawPath = path.resolve(baseDir, specifier);
  if (fileExists(rawPath)) {
    return rawPath;
  }

  const ext = path.extname(rawPath).toLowerCase();
  if (ext === ".js") {
    for (const alt of [".ts", ".tsx", ".clarity"]) {
      const candidate = rawPath.slice(0, -3) + alt;
      if (fileExists(candidate)) return candidate;
    }
    return null;
  }
  if (ext === ".mjs") {
    for (const alt of [".mts", ".clarity"]) {
      const candidate = rawPath.slice(0, -4) + alt;
      if (fileExists(candidate)) return candidate;
    }
    return null;
  }
  if (ext === ".cjs") {
    const candidate = rawPath.slice(0, -4) + ".cts";
    if (fileExists(candidate)) return candidate;
    return null;
  }
  if (ext === "") {
    for (const alt of [
      ".clarity",
      ".ts",
      ".tsx",
      ".mts",
      ".js",
      ".mjs",
      ".cjs",
      `${path.sep}index.clarity`,
      `${path.sep}index.ts`,
      `${path.sep}index.tsx`,
      `${path.sep}index.js`,
    ]) {
      const candidate = rawPath + alt;
      if (fileExists(candidate)) return candidate;
    }
  }
  return null;
}

function resolveBaseDir(parentURL) {
  if (parentURL && parentURL.startsWith("file://")) {
    return path.dirname(fileURLToPath(parentURL));
  }
  return process.cwd();
}

export function createSyncHooks({ entryPath = resolveEntryFilePath() } = {}) {
  const entryCanonical = entryPath ? canonicalizePath(entryPath) : null;

  return {
    resolve(specifier, context, nextResolve) {
      if (specifier === CLARITY_RUNTIME_URL) {
        return {
          url: CLARITY_RUNTIME_URL,
          format: supportsNativeModuleTypeScript() ? "module-typescript" : "module",
          shortCircuit: true,
        };
      }
      if (specifier.startsWith(CLARITY_BUILTIN_PREFIX)) {
        return {
          url: specifier,
          format: supportsNativeModuleTypeScript() ? "module-typescript" : "module",
          shortCircuit: true,
        };
      }

      const { clean: cleanSpec, allowWasm, allowNative, suffix } = parseClarityQuery(specifier);

      const pkgMatch = CLARITY_PKG_PREFIX.exec(cleanSpec);
      if (pkgMatch) {
        const [, lang, pkgName] = pkgMatch;
        const baseDir = resolveBaseDir(context.parentURL);
        const entryAbs = transpileClarityPackage(lang, pkgName, baseDir, {
          allowWasm,
          allowNative,
        });
        const format =
          supportsNativeModuleTypeScript() && !isInsideNodeModules(entryAbs)
            ? "module-typescript"
            : "module";
        return {
          url: pathToFileURL(entryAbs).href + suffix,
          format,
          shortCircuit: true,
        };
      }

      const isDirectTranspilable =
        isTranspilableFile(cleanSpec) ||
        (cleanSpec.startsWith("file://") && isTranspilableFile(cleanSpec));

      if (isDirectTranspilable) {
        const abs = cleanSpec.startsWith("file://")
          ? fileURLToPath(cleanSpec)
          : path.resolve(resolveBaseDir(context.parentURL), cleanSpec);
        if (fileExists(abs)) {
          const canon = canonicalizePath(abs);
          const format =
            supportsNativeModuleTypeScript() && !isInsideNodeModules(canon)
              ? "module-typescript"
              : "module";
          return {
            url: pathToFileURL(canon).href + suffix,
            format,
            shortCircuit: true,
          };
        }
      }

      if (cleanSpec.startsWith("./") || cleanSpec.startsWith("../")) {
        const baseDir = resolveBaseDir(context.parentURL);
        const found = probeLocalFile(baseDir, cleanSpec);
        if (found) {
          const canon = canonicalizePath(found);
          if (isTranspilableFile(canon) || moduleCache.has(`${canon}\u00000`)) {
            const format =
              supportsNativeModuleTypeScript() && !isInsideNodeModules(canon)
                ? "module-typescript"
                : "module";
            return {
              url: pathToFileURL(canon).href + suffix,
              format,
              shortCircuit: true,
            };
          }
          if (/\.(?:ts|tsx|mts|cts)$/i.test(canon)) {
            return {
              url: pathToFileURL(canon).href,
              format: isInsideNodeModules(canon) ? "module" : "module-typescript",
              shortCircuit: true,
            };
          }
          if (found !== path.resolve(baseDir, cleanSpec)) {
            return {
              url: pathToFileURL(canon).href,
              shortCircuit: true,
            };
          }
        }
      }

      return nextResolve(specifier, context);
    },

    load(url, context, nextLoad) {
      if (url === CLARITY_RUNTIME_URL) {
        const prepared = prepareModuleLoad(getRuntimeTypeScript(), CLARITY_RUNTIME_URL);
        return {
          format: prepared.format,
          source: prepared.source,
          shortCircuit: true,
        };
      }
      if (url.startsWith(CLARITY_BUILTIN_PREFIX)) {
        const tsSource = builtinModuleCache.get(url);
        if (tsSource === undefined) {
          throw new Error(`Clarity virtual built-in module '${url}' was not preloaded`);
        }
        const prepared = prepareModuleLoad(tsSource, url);
        return {
          format: prepared.format,
          source: prepared.source,
          shortCircuit: true,
        };
      }

      if (url.startsWith("file://")) {
        const { clean: cleanUrl, allowWasm, allowNative } = parseClarityQuery(url);
        const abs = canonicalizePath(fileURLToPath(cleanUrl));
        if (isTranspilableFile(abs)) {
          const isEntry = entryCanonical !== null && abs === entryCanonical;
          const tsSource = transpileClarityFile(abs, { isEntry, allowWasm, allowNative });
          const prepared = prepareModuleLoad(tsSource, abs);
          return {
            format: prepared.format,
            source: prepared.source,
            shortCircuit: true,
          };
        }
        const cachedMod = moduleCache.get(`${abs}\u00000`);
        if (cachedMod !== undefined) {
          const prepared = prepareModuleLoad(cachedMod, abs);
          return {
            format: prepared.format,
            source: prepared.source,
            shortCircuit: true,
          };
        }
      }

      return nextLoad(url, context);
    },
  };
}
