const vscode = require("vscode");
const { LanguageClient, TransportKind } = require("vscode-languageclient/node");

let client;

function activate(context) {
  const cfg = vscode.workspace.getConfiguration("clarity");
  if (!cfg.get("server.enabled", true)) {
    return;
  }

  const command = cfg.get("server.path", "clarity");
  const serverOptions = {
    run: { command, args: ["lsp"], transport: TransportKind.stdio },
    debug: { command, args: ["lsp"], transport: TransportKind.stdio },
  };

  const clientOptions = {
    documentSelector: [{ scheme: "file", language: "clarity" }],
    synchronize: {
      fileEvents: vscode.workspace.createFileSystemWatcher("**/*.clarity"),
    },
  };

  client = new LanguageClient(
    "clarityLanguageServer",
    "Clarity Language Server",
    serverOptions,
    clientOptions
  );

  client.start();
  context.subscriptions.push({
    dispose: () => {
      if (client) {
        return client.stop();
      }
    },
  });
}

function deactivate() {
  if (!client) {
    return undefined;
  }
  return client.stop();
}

module.exports = { activate, deactivate };
