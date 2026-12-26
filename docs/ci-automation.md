# CI and automation

The workflows are in `.github/workflows/`; two composite actions in `.github/actions/` install
Lean and the blueprint tools.

| Workflow | When | What it does |
|----------|------|--------------|
| `pr-ci.yml` | every push to a pull request | The checks below. |
| `pr-review.yml` | PR CI passed | One model review: `.github/prompts/review.md`. |
| `nightly.yml` | 19:23 UTC on `main`; on dispatch, any branch | `lake build` with the comparison in `verification/area-law`, `checkdecls` for every cited declaration, the source policies, and `blueprint.yml`. |
| `nightly-fix.yml` | Nightly CI failed on `main` | The agent repairs `main` through one pull request: `.github/prompts/nightly-fix.md`. |
| `blueprint.yml` | called by `nightly.yml`; on dispatch | Web pages, a browser check of every page, print volumes, paper-gap PDFs, badges, publication. |
| `docgen.yml` | weekly; on dispatch | API documentation. |
| `campaign-board.yml` | daily; on dispatch | The campaign pages; see `docs/campaign/README.md`. |
| `deploy-pages.yml` | called by the publishing workflows | Assembles the site from the newest artifact of each component. |
| `create-release.yml` | `lean-toolchain` changes on `main` | Tags the commit with the Lean version and creates the release. |

## What a pull request checks

- `scripts/check_policies.sh`: `TNLean.lean` lists every module, imports respect the layers
  (`scripts/check_import_layers.py`), no Lean file has more than 1000 lines, and `docbuild/`
  pins the same dependencies. `scripts/check_policies.sh --fix` rewrites `TNLean.lean`.
- `check_pictures.py` of tenkz on the formulas with pictures, `tenkz_lint.py` on the shared figures.
- `scripts/blueprint_decls.py`: every declaration cited in the blueprint, a paper-gap note or
  the glossary is declared in the sources under its full name. It also finds a cycle of `\uses`,
  a blank line inside `\lean{...}` and a repeated bibliography key, which stop the nightly
  blueprint.
- `scripts/build_changed.sh`: every changed module compiles without a warning and in less than
  50 seconds. After 25 minutes the step stops with a warning.

Modules that import the changed ones are not rebuilt, and no TeX is compiled. Build the library
locally before merging a change to a widely imported module. `main` can therefore be red for up
to a day; the Nightly CI badge and the open `nightly-fix` pull request are the record.

To run everything on a branch (it publishes nothing and saves no cache):

```bash
gh workflow run nightly.yml --repo LionSR/TNLean --ref <branch>
```

Only the nightly build of `main` saves the Lean build cache; per-run caches would evict it from
the repository's 10 GB.

## The agents

- They run through `LionSR/agent-ci-actions@v1` with the secret `CLAUDE_CODE_OAUTH_TOKEN`. The
  variable `CLAUDE_OPUS_MODEL` selects the model; without it that action's default applies.
- Tool lists are the presets of `.github/allowed-tools.json`. The review reads its prompt and
  its tool list from `main`, not from the pull request under review, and runs for no fork.
- The nightly repair makes one attempt. Its workflow, not the agent, pushes, opens the pull
  request and runs Nightly CI on the branch. It fails, as the signal that a person is needed,
  when the agent commits nothing, when a repair touches `.github/`, and while an earlier
  repair is still open. Nothing is merged automatically.
- `CLAUDE_AUTO_FIX_ENABLED=false` turns off the repair and `CLAUDE_REVIEW_ENABLED=false` the
  review (`gh variable set CLAUDE_REVIEW_ENABLED --body false`).
