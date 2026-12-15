#!/usr/bin/env node
import { spawnSync } from "node:child_process";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const registerUrl = pathToFileURL(path.resolve(here, "..", "register.mjs")).href;

const userArgs = process.argv.slice(2);
if (userArgs.length === 0 || userArgs[0] === "-h" || userArgs[0] === "--help") {
  console.log(
    [
      "clarity-node — Run .clarity (and mixed .ts/.js) files directly in Node.js",
      "",
      "USAGE:",
      "  clarity-node <file.clarity|file.ts|file.js> [args...]",
      "  node --import @clarity/node <file.clarity|file.ts|file.js> [args...]",
      "  node -r @clarity/node <file.clarity|file.cjs> [args...]",
      "",
      "ENVIRONMENT:",
      "  CLARITY_BIN   Optional path to the clarity compiler binary",
    ].join("\n"),
  );
  process.exit(0);
}

const result = spawnSync(process.execPath, ["--import", registerUrl, ...userArgs], {
  stdio: "inherit",
});

if (result.signal) {
  process.kill(process.pid, result.signal);
}
process.exit(result.status ?? 1);
