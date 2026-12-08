# Clarity Language Support for VS Code

Provides TextMate syntax highlighting (`syntaxes/clarity.tmLanguage.json`), bracket/comment rules (`language-configuration.json`), and Language Server Protocol integration via `clarity lsp`.

## Setup

1. Install the Clarity CLI:
   ```bash
   cargo install --path ../..
   ```
2. Install dependencies in this folder:
   ```bash
   npm install
   ```
3. Press `F5` in VS Code to launch an Extension Development Host, or package with `npx @vscode/vsce package` and install the `.vsix`.
