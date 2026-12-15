# Clarity Diff GitHub Action

Review pull requests and commits in **TypeScript, Go, and Rust** repositories directly in Clarity's plain-English syntax.

Every run automatically:
1. Compares `.clarity` files directly and translates changes in `.ts`, `.go` and `.rs` files. Single numeric comparisons show example inputs near the boundary.
2. Posts (and updates in-place) a single sticky **PR comment** with both the Clarity diff and collapsible original-language diffs.
3. Writes the Markdown review into the **GitHub Actions Job Summary**.
4. Uploads a self-contained **interactive HTML diff viewer** (`clarity-diff.html`) as a workflow artifact with:
   - Instant **Clarity / Original / Side-by-side** toggle (`c` / `o` / `s`)
   - Intraline word-level diff highlights & syntax highlighting
   - File tree navigation, search filter (`/`), language filter chips, light/dark theme toggle (`t`), line wrapping (`w`), and per-file `Viewed` progress checklist.

## Quick Start (Copy & Paste)

Create `.github/workflows/clarity-diff.yml` in any TypeScript, Go, or Rust repository:

```yaml
name: Clarity Diff Review

on:
  pull_request:

permissions:
  contents: read
  pull-requests: write

jobs:
  clarity-diff:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0

      - uses: dovocode/clarity@main
```

That's it. The Clarity binary is automatically cached per runner/OS using `actions/cache@v4`, so subsequent runs finish in seconds.

## Review Your Entire Current Codebase on Demand

Add `workflow_dispatch` to generate an interactive HTML Clarity view of your entire repository (or any folder) whenever you want:

```yaml
name: Clarity Codebase View

on:
  pull_request:
  workflow_dispatch:
    inputs:
      mode:
        description: "Run 'diff' or 'review'"
        default: "review"
      path:
        description: "Directory or file to review"
        default: "src"

permissions:
  contents: read
  pull-requests: write

jobs:
  clarity:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0

      - uses: dovocode/clarity@main
        with:
          mode: ${{ inputs.mode || 'diff' }}
          path: ${{ inputs.path || 'src' }}
          artifact-name: clarity-review
```

## Inputs

| Input | Default | Description |
| --- | --- | --- |
| `mode` | `diff` | `diff` (PR/commit diff) or `review` (full file/directory Clarity view) |
| `range` | _auto_ | Explicit Git range (e.g. `origin/main...HEAD`). Auto-detected on `pull_request` and `push`. |
| `path` | `.` | File or directory to render when `mode: review`. |
| `language` | `auto` | Filter by language: `auto`, `rust`, `typescript`, or `go`. |
| `context` | `1` | Context lines around each diff hunk. |
| `comment-pr` | `true` | Post or update a single sticky comment on pull requests. |
| `write-summary` | `true` | Append Markdown diff to `$GITHUB_STEP_SUMMARY`. |
| `upload-artifact` | `true` | Upload `clarity-diff.html` as a workflow artifact. |
| `artifact-name` | `clarity-diff` | Name of the uploaded artifact. |
| `artifact-retention-days` | `14` | Days to retain the uploaded HTML artifact. |
| `output-html` | `clarity-diff.html` | Output path for the HTML file. |
| `output-markdown` | `clarity-diff.md` | Output path for the Markdown file. |
| `max-comment-chars` | `58000` | Character cap for PR comments before truncating safely. |
| `github-token` | `${{ github.token }}` | Token for posting PR comments. |

## Outputs

| Output | Description |
| --- | --- |
| `html-path` | Path to the generated interactive HTML file |
| `markdown-path` | Path to the generated Markdown file |
| `has-diff` | `'true'` if supported TypeScript/Go/Rust files or changes were found, `'false'` otherwise |
