# Clarity Editor Support

Clarity ships a built-in Language Server (`clarity lsp`) supporting diagnostics, hover documentation, go-to-definition, completions (including `derives`, `race`, formal verification keywords, and all `clarity:*` stdlib modules), document outline, and quick fixes.

## Supported Editors

| Editor | Directory | Capabilities |
| --- | --- | --- |
| VS Code | [editors/vscode/](vscode/README.md) | TextMate grammar, language configuration, LSP client extension |
| Zed | [editors/zed/](zed/extension.toml) | Extension manifest, language config, Tree-sitter highlight queries, `clarity lsp` |
| Neovim | [editors/neovim/](neovim/lsp/clarity.lua) | Filetype detection (`ftdetect`), Vim syntax rules, native `vim.lsp.config` / `lspconfig` setup |
| Sublime Text | [editors/sublime/](sublime/Clarity.sublime-syntax) | Sublime YAML syntax definition, indentation settings, LSP package configuration |

## Quick Setup

### VS Code

See [editors/vscode/README.md](vscode/README.md).

### Zed

Install as a dev extension in Zed (`zed: install dev extension` pointing to `editors/zed`), and configure the language server in `~/.config/zed/settings.json`:

```json
{
  "lsp": {
    "clarity-lsp": {
      "binary": {
        "path": "clarity",
        "arguments": ["lsp"]
      }
    }
  }
}
```

### Neovim (0.10+ / 0.11+)

Add `editors/neovim` to your runtimepath (for example via `lazy.nvim` with `dir = "/path/to/clarity/editors/neovim"`), then call `require("clarity").setup()` or source `editors/neovim/lsp/clarity.lua`.

### Sublime Text

Copy `editors/sublime/Clarity.sublime-syntax` and `editors/sublime/Clarity.sublime-settings` into your Sublime `Packages/User/` folder. If using the Sublime `LSP` package, add a `clarity` client entry running `["clarity", "lsp"]` for `source.clarity`.
