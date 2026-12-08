# Editor Setup (TextMate Syntax & Clarity LSP)

Clarity ships with:
- A complete **TextMate syntax grammar** at [editors/vscode/syntaxes/clarity.tmLanguage.json](../editors/vscode/syntaxes/clarity.tmLanguage.json) (`scopeName: "source.clarity"`), compatible with VS Code, Cursor, Sublime Text, Shiki, and GitHub Linguist.
- A built-in, zero-dependency **Language Server** (`clarity lsp`) communicating over stdio (JSON-RPC 2.0) with:
  - Live multi-file diagnostics (`clarity.toml` project-aware, including unsaved buffers)
  - Hover documentation for actions, records, choices, variants, classes, locals, and built-ins
  - Same-file and cross-module Go to Definition (`LineItem`, `calculateSubtotal`, `BillingError`)
  - Hierarchical Document Outline (`record` fields, `choice` variants, `class` methods, actions)
  - Context-aware autocomplete (including `<Choice>.` variant and `<Record>.` field completion)
  - One-click Quick Fixes for C-style/JS operator transfer errors (`===` -> `==`, `!==` -> `!=`, `&&` -> `and`, `||` -> `or`, `!` -> `not `, `?` -> `or fail`, `??` -> `or default`)
  - Semantic tokens directly from Clarity's lexer

## Install the `clarity` Binary

```bash
cargo install --path .
clarity --help
```

## VS Code / Cursor

The ready-to-use extension lives in `editors/vscode/`:

```bash
cd editors/vscode
npm install
```

Then either:
- Open `editors/vscode` in VS Code and press `F5` to run the Extension Development Host, or
- Package and install locally:
  ```bash
  npx @vscode/vsce package
  code --install-extension clarity-language-0.1.0.vsix
  ```

Configure the binary path if `clarity` is not on your `PATH`:

```json
{
  "clarity.server.path": "/path/to/clarity"
}
```

## Neovim (`nvim-lspconfig` / `vim.lsp.config`)

```lua
vim.filetype.add({ extension = { clarity = "clarity" } })

vim.lsp.config("clarity", {
  cmd = { "clarity", "lsp" },
  filetypes = { "clarity" },
  root_markers = { "clarity.toml", ".git" },
})
vim.lsp.enable("clarity")
```

## Helix (`~/.config/helix/languages.toml`)

```toml
[language-server.clarity-lsp]
command = "clarity"
args = ["lsp"]

[[language]]
name = "clarity"
scope = "source.clarity"
file-types = ["clarity"]
comment-token = "//"
language-servers = ["clarity-lsp"]
```

## Shiki / TextMate / Sublime Text

Point directly at `editors/vscode/syntaxes/clarity.tmLanguage.json` (`scopeName: "source.clarity"`).
