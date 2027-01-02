# Layer refinement before the product-grid proof

Historical material from [TNLean #11714](https://github.com/LionSR/TNLean/pull/11714).
This archive stays off the library import path. The
[research note](https://github.com/LionSR/TNLean/blob/073f7704bbbefb5c277fda7c5fae42276af4b262/docs/new-results/layer-refinement/README.md)
and [exact Python checker](https://github.com/LionSR/TNLean/blob/073f7704bbbefb5c277fda7c5fae42276af4b262/docs/new-results/layer-refinement/check_roots.py)
already appear in the merged tree.

## The earlier argument

The original proof studied a completely positive root $F$ of a reflection
and shift stack alongside its complementary power $F^{p-1}$. It first
restricted the coordinates on which each factor could act, then used
matrix entries to recover the residual phases. The following files are
the exact sources immediately before the change of proof in `0f8029f`.
Their `.txt` suffix keeps them out of Lean builds.

| Source at `b148118` | Role in the earlier approach |
| --- | --- |
| [ClockSupport](retired/ClockSupport.lean.txt) | Restricts Kraus rows using a supporting face of the four clock values. |
| [SeparatingRow](retired/SeparatingRow.lean.txt) | Uses one independent row to bound the Choi rank of a factor with unital right factor. |
| [Split](retired/Split.lean.txt) | Tracks complementary coordinates of the root and remaining power. |
| [PartialTransfer](retired/PartialTransfer.lean.txt) | Computes the entries for a transfer acting on selected layers. |
| [Phase](retired/Phase.lean.txt) | Extracts a character under the Gram and translation hypotheses of `phase_character`. |

The replacement uses product-grid cuts and unitary symmetries. The five
files were retired together. Their old imports and intermediate statements
belong to that snapshot. The [saved warnings](records/ClockSupport-warnings.txt)
record deprecated names in ClockSupport. There is no archived clean full
build or independent axiom audit of the retired route. No fresh proof
claim is made here.

## Recover all six original commits

Use a full Git clone with this archive branch checked out. The
[incremental bundle](history.bundle) contains only objects missing from
the archive's first commit `8884709015243315c31608e2baac19bb5e487a5a`.
That commit provides the five files above and includes the merged library
in its ancestry. Downloading the bundle alone or a ZIP of a branch omits
Git objects it needs. Run these commands at the repository root.

```sh
archive=docs/research/layer-refinement-history
(cd "$archive" && sha256sum --check SHA256SUMS)
git bundle verify "$archive/history.bundle"
git fetch "$archive/history.bundle" \
  refs/heads/astra/run-i-recovered:refs/heads/local/layer-refinement-history
tip=$(git rev-parse refs/heads/local/layer-refinement-history)
test "$tip" = 2678a1183e4b6fc0c42eb22e67c6f013e5fc9444
git log --reverse --oneline a97f4c3bfd26a2a2bc29c77ae57ea637de3bbd74.."$tip"
git show b1481189cd8503670c00aae2dadc6888eeb30331:TNLean/MPS/Examples/LayerRefinement/Rigidity.lean
```

This creates a local branch without changing the current checkout. The
six original commits are inside the bundle. Their hashes are local Git
identifiers after import. GitHub hosts the bundle on this archive branch.

| Original commit | Recorded content |
| --- | --- |
| `0a8071d` | Independent layers, admissible orders and ranks |
| `9666a87` | Classification, isometries and extensions |
| `b148118` | Bond gap and product-grid cuts, with the old proof still present |
| `0f8029f` | Replacement by product-grid and symmetry arguments |
| `a76bf33` | Cancellation and channel rank profiles |
| `2678a11` | Rank-two criterion |

The [source index](source-index.tsv) lists 29 distinct historical versions
across 24 paths that differ from the merged sources beyond blank lines.
It omits the generated import file. Use `git show COMMIT:PATH` after
importing the bundle to inspect any listed version.

At the recovered tip, the 59 research modules and exact checker agree
with the published versions up to blank lines. The merged note and
checker linked above match the handoff copies byte for byte.

## Validation records and limits

* [Initial records](records/initial/) are for
  [`141cd403`](https://github.com/LionSR/TNLean/commit/141cd4031aa8bc6d9b6b286f2acc94969068e1f6)
  and [CI run 52698312602](https://github.com/LionSR/TNLean/actions/runs/52698312602).
  The [audit output](records/initial/head-audit.log.txt) covers 299
  declarations in five batches plus four individual checks. Only
  `propext`, `Classical.choice` and `Quot.sound` were reported.
* [Integration records](records/integrated/) are for
  [`924a2ff5`](https://github.com/LionSR/TNLean/commit/924a2ff5af2037656f006aa689f182e285bdf54b)
  and [CI run 52700260015](https://github.com/LionSR/TNLean/actions/runs/52700260015).
  This tree matches the merge `073f770`. Only distinct outputs are stored.
  The public and direct examples produced the same output. The integration
  audit, examples, changed build, picture checks and exact checker repeated
  the initial outputs.
* The original [handoff index](records/handoff-index.txt) and
  [checksums](records/handoff-checksums.txt) describe the local ZIP.
  Its two original handoff bundles and duplicated published files are omitted
  here. Use the recovery commands above and this directory's [checksums](SHA256SUMS).
* [The exploratory NumPy probe](validation/probe.py.txt) was found separately
  in the original work area. No saved numerical transcript for it was
  identified. It is a floating-point experiment.
* The legacy whole-library import reached the host's virtual-memory mapping
  limit. The public module import and direct imports passed. Typesetting
  covered the relevant sections. The full website was not tested locally.

The exact root count concerns the reflection and shift stacks. The work
leaves uniqueness of arbitrary rank-two roots, the general bounded-alphabet
selection problem and continuum limits unresolved. None of the archived
validation outputs certifies those claims.

### Replay the saved checks

Copy the archived test files into a separate directory, then work from
a TNLean checkout of the revision being checked, with its pinned Lean
toolchain and dependencies. Use the integration revision for `combined.lean`.
For the initial revision omit that command and use `7714bf88` as the base
for the changed-module build.

```sh
# From the archive checkout
archive=docs/research/layer-refinement-history
checks=$(mktemp -d)
cp "$archive/validation/declarations.txt" "$checks/"
for f in "$archive"/validation/*.lean.txt; do
  cp "$f" "$checks/$(basename "$f" .txt)"
done

# From the chosen published checkout in the same shell
scripts/check_policies.sh
scripts/lake_build_locked.sh TNLean
scripts/lake_build_locked.sh -- scripts/build_changed.sh 762277e0d87808f9529849a694510e79b2095206
python3 scripts/blueprint_decls.py
python3 docs/new-results/layer-refinement/check_roots.py
scripts/lake_build_locked.sh -- lake env bash -c '
  set -e
  cd "$1"
  lean -j2 public-smoke.lean
  lean -j2 direct-smoke.lean
  lean -j2 audit.lean
  lean -j2 combined.lean
' bash "$checks"
```
