-- Neovim native LSP configuration for Clarity (`clarity lsp`).
-- Works with Neovim 0.11+ `vim.lsp.config` and falls back to `vim.lsp.start` on 0.10.

local M = {}

function M.setup(opts)
  opts = opts or {}
  local cmd = opts.cmd or { "clarity", "lsp" }

  if vim.lsp and vim.lsp.config then
    vim.lsp.config("clarity", {
      cmd = cmd,
      filetypes = { "clarity" },
      root_markers = { "clarity.toml", ".git" },
    })
    vim.lsp.enable("clarity")
    return
  end

  vim.api.nvim_create_autocmd("FileType", {
    pattern = "clarity",
    callback = function(args)
      local root = vim.fs.root(args.buf, { "clarity.toml", ".git" })
      vim.lsp.start({
        name = "clarity",
        cmd = cmd,
        root_dir = root or vim.fn.getcwd(),
      })
    end,
  })
end

return M
