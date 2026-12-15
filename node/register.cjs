"use strict";

const moduleApi = require("node:module");
const path = require("node:path");
const { pathToFileURL } = require("node:url");

const REGISTERED_KEY = Symbol.for("clarity.node.registered");

function register(options = {}) {
  if (globalThis[REGISTERED_KEY]) {
    return;
  }
  globalThis[REGISTERED_KEY] = true;

  if (typeof moduleApi.registerHooks === "function") {
    const core = require("./core.mjs");
    const entryPath = options.entryPath ?? core.resolveEntryFilePath();
    moduleApi.registerHooks(core.createSyncHooks({ entryPath }));
  } else if (typeof moduleApi.register === "function") {
    const loaderUrl = pathToFileURL(path.join(__dirname, "loader.mjs"));
    const entryPath = options.entryPath ?? (process.argv[1] ? path.resolve(process.argv[1]) : null);
    moduleApi.register(loaderUrl, { data: { entryPath } });
  } else {
    throw new Error(
      `Clarity Node register requires Node.js >= 20.6.0 (found ${process.versions.node}).`,
    );
  }
}

register();

module.exports = { register };
