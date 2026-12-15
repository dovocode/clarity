import moduleApi from "node:module";
import { createSyncHooks, resolveEntryFilePath } from "./core.mjs";

export {
  clearCache,
  findClarityBinary,
  transpileClarityFile,
  transpileClarityPackage,
} from "./core.mjs";

const REGISTERED_KEY = Symbol.for("clarity.node.registered");

export function register(options = {}) {
  if (globalThis[REGISTERED_KEY]) {
    return;
  }
  globalThis[REGISTERED_KEY] = true;

  const entryPath = options.entryPath ?? resolveEntryFilePath();
  if (typeof moduleApi.registerHooks === "function") {
    moduleApi.registerHooks(createSyncHooks({ entryPath }));
  } else if (typeof moduleApi.register === "function") {
    moduleApi.register("./loader.mjs", import.meta.url, {
      data: { entryPath },
    });
  } else {
    throw new Error(
      `Clarity Node register requires Node.js >= 20.6.0 (found ${process.versions.node}).`,
    );
  }
}

register();
