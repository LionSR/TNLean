# CI and automation

Everything here lives in `.github/workflows/`; the comments in each file give the details.

| Workflow | When | What it does |
|----------|------|--------------|
| `pr-ci.yml` | every push to a pull request | The light checks below. |
| `pr-review.yml` | PR CI passed | One model review: `.github/prompts/review.md`. |
| `auto-fix.yml` | PR CI failed | The agent repairs the branch: `.github/prompts/auto-fix.md`. |
| `nightly.yml` | nightly at 19:23 UTC on `main`; on dispatch, any branch | The integration pipeline below. |
| `nightly-fix.yml` | Nightly CI failed | The agent repairs `main` through a pull request: `.github/prompts/nightly-fix.md`. |
| `blueprint.yml` | called by `nightly.yml`; on dispatch | Print volumes, web pages, paper-gap PDFs, diagram and browser tests, badges, publication. |
| `docgen.yml` | weekly; on dispatch | API documentation. |
| `campaign-board.yml` | daily; on dispatch | The campaign pages; see `docs/campaign/README.md`. |
| `agent-mention.yml` | `@claude` in an issue, comment or review by someone with write access | A one-off request to the agent. |
| `issue-automation.yml` | issue closed or reopened, pull request opened or merged | Progress comments and the `all-resolved` label on tracking issues; no model. |
| `deploy-pages.yml` | called by the publishing workflows | Assembles the site from the newest artifact of each component. |
| `create-release.yml` | `lean-toolchain` changes on `main` | Tags the commit with the Lean version and creates the release. |

## Pull requests are light, `main` is checked at night

A pull request

- builds the modules it changes and elaborates them with warnings as errors
  (`scripts/ci_lean_checks.py`, 25-minute budget). Past the budget (a cold cache after a
  pin change, a change near the bottom of the import graph) the step stops with a warning
  and leaves the rest to the nightly build;
- fails when a changed module takes 50 seconds or more to compile
  (`scripts/lake_build_hotspots.py`; a warning from 25 seconds). See
  [`lake_build_cache.md`](lake_build_cache.md);
- runs the text linter and the source policies (`scripts/check_policies.sh`);
- lints the blueprint sources and checks their declaration tags against the Lean sources.

Nightly CI runs the root `lake build`, `checkdecls` for the blueprint, the paper-gap notes
and the glossary, the source policies on the merged tree, and `blueprint.yml`. Its build of
`main` is the only writer of the Lean build cache that the other workflows restore: per-run
caches would evict it from the repository's 10 GB budget.

Three consequences:

- **Modules that import the changed ones are not rebuilt in the pull request.** Run
  `scripts/lake_build_locked.sh` (on Linux, `lake build`) before merging a change to a widely
  imported module.
- **No TeX is compiled in the pull request.** What the lint accepts but XeLaTeX or plasTeX
  rejects surfaces at night.
- **`main` can be red for up to a day.** The Nightly CI badge and the open `nightly-fix`
  pull request are the record.

To run the whole pipeline on a branch (it publishes nothing and saves no cache):

```bash
gh workflow run nightly.yml --repo LionSR/TNLean --ref <branch>
```

## Source policies

`scripts/check_policies.sh` runs them all, in a few seconds:

- The import aggregators are the generated ones
  (`python3 scripts/generate_import_aggregators.py` rewrites them).
- Imports respect the layers of
  [`many_body_circuit_architecture.md`](many_body_circuit_architecture.md): none points
  upward, no two directories import each other, and no library module imports a worked
  example (`scripts/check_import_layers.py`).
- `docbuild/lake-manifest.json` pins the same revisions as the root manifest.
- A Lean file has at most 1000 lines; only the generated `TNLean.lean` is exempt. Split by
  mathematical content and name the parts by concept, not `Foo2.lean`.
- There are no Lean test fixtures under `TNLeanTest/`.

CI finds changed modules and new tests by itself. Do not add per-module steps or path
entries to a workflow: every `scripts/test_tenkz_*.py` and `scripts/test_*_diagram.py` is
picked up by `scripts/run_diagram_tests.py`, which reports all failures and uploads the
rendered output of a failed run.

## The agents

- The agents run through `LionSR/agent-ci-actions@v1` with the secret
  `CLAUDE_CODE_OAUTH_TOKEN`. The repository variable `CLAUDE_OPUS_MODEL` selects the model;
  without it that action's default applies.
- Tool lists are the presets of `.github/allowed-tools.json`. The review reads its prompt
  and its tool list from `main`, not from the pull request under review.
- **Auto-fix** pushes commits that start with `[claude-auto-fix]` and stops after five bot
  commits in a row; a human commit resets the count. A person who takes over a branch
  should first let a running repair finish or cancel it.
- **Nightly fix** commits with `[claude-nightly-fix]`; the workflow, not the agent, pushes,
  opens the pull request and dispatches Nightly CI on the branch. A failed verification
  starts the next round. The run fails, as the signal that a person is needed, when the
  agent commits nothing or the branch is ten commits ahead of `main`. A repair that touches
  `.github/` is not pushed. Nothing is merged automatically.
- Pull requests from forks start none of the agents, and logs and comments reach them
  marked as untrusted data.
- `CLAUDE_AUTO_FIX_ENABLED=false` turns off both repair workflows and
  `CLAUDE_REVIEW_ENABLED=false` the review
  (`gh variable set CLAUDE_REVIEW_ENABLED --body false`).

## Layout of `scripts/`

Checks that workflows call by path, and their tests, are at the top level; the rest is
grouped:

| Directory | Contents |
|-----------|----------|
| `scripts/blueprint/` | focused blueprint PDF builds and paper auxiliary files |
| `scripts/tenkz/` | fetching the pinned tenkz package and pruning its render cache |
| `scripts/deploy/` | assembling the Pages site from workflow artifacts |
| `scripts/reports/` | the README badges |
| `scripts/campaign_board/` | the campaign board |
