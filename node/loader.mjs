import { createSyncHooks } from "./core.mjs";

let hooks = createSyncHooks();

export async function initialize(data) {
  hooks = createSyncHooks({ entryPath: data?.entryPath ?? null });
}

export async function resolve(specifier, context, nextResolve) {
  return hooks.resolve(specifier, context, nextResolve);
}

export async function load(url, context, nextLoad) {
  return hooks.load(url, context, nextLoad);
}
