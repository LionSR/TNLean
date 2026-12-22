# Deploying Blueprint & API Docs

The site at `sirui-lu.com/TNLean/` is assembled from the newest artifact of each component
(blueprint, API documentation, badges, campaign pages) by `deploy-pages.yml`; no build output
enters git. The Pages source must be "GitHub Actions" in the repository settings. Each
publishing workflow uploads its own component, so the others keep their last version.

## Local Preview (no push)

```bash
# Materialize the pinned diagram package.
python3 scripts/tenkz/fetch_tenkz.py

# Build and preview blueprint locally
cd blueprint
leanblueprint web
leanblueprint serve        # opens http://localhost:8000

# Build blueprint PDF
leanblueprint pdf          # output: blueprint/print/print.pdf

# Build the FT-MPS blueprint volume
cd ..
./scripts/blueprint/build_blueprint_ch01_12.sh  # output: blueprint/print/print12.pdf

# Build and preview API docs locally
cd docbuild && lake build TNLean:docs
cd .lake/build/doc && python3 -m http.server 8080   # opens http://localhost:8080
```

## Publishing

| Component | Published by | By hand |
|-----------|--------------|---------|
| Blueprint (homepage, web pages, PDFs, paper-gap notes) and badges | Nightly CI, through `blueprint.yml` | `gh workflow run blueprint.yml --repo LionSR/TNLean --ref main` |
| API documentation, under `/docs/` | `docgen.yml`, weekly | `gh workflow run docgen.yml --repo LionSR/TNLean --ref main` |
| Campaign pages | `campaign-board.yml`, daily | `gh workflow run campaign-board.yml --repo LionSR/TNLean --ref main` |

Local builds do not publish.

`docbuild/` shares the root package directory, so `docbuild/lake-manifest.json` must pin the
same revisions as `lake-manifest.json`. After a dependency bump, run `lake update` inside
`docbuild/` in the same pull request; `scripts/check_docbuild_manifest.py` checks it.
