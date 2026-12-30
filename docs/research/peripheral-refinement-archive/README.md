# Archived approaches to channel roots and peripheral refinement

Historical sources and checks for [TNLean #664](https://github.com/LionSR/TNLean/issues/664).
This is a recovery branch. Its parent is the original pre-transplant commit
[`1c0ef6e87f98e2b84e40fbd90263be2129996327`](https://github.com/LionSR/TNLean/commit/1c0ef6e87f98e2b84e40fbd90263be2129996327).
The parent and [#11713](https://github.com/LionSR/TNLean/pull/11713) have the same
stable patch ID, `662943884538ad1e8125297f4bf1e244333c6c14`, on different bases.
Only the archive directory was added on top. The historical Lean files use
`.lean.txt` so that older versions of declarations stay outside the library.

## Scope and status

For a channel $F$ on $M_D$, let $X_F$ be the span of its eigenmatrices with
unit-modulus eigenvalues, $P_F$ its peripheral projection and $\chi$ the
Choi rank. The [published proof and reproduction guide](https://github.com/LionSR/TNLean/blob/145eb30a6d63d218bce29799b6bc868f457eb8a7/docs/new-results/peripheral-refinement.md)
gives the sharp worst minimum root rank $\lfloor D^2/4\rfloor$ for $D\ge7$,
$p\ge2$ and targets $E=F^p$ with $\operatorname{ran}E\subseteq X_E$.
Its [numerical check](https://github.com/LionSR/TNLean/blob/145eb30a6d63d218bce29799b6bc868f457eb8a7/docs/new-results/check-peripheral-refinement.py)
includes singular reset states and dimensions below seven.

**No separate draft settling the remaining optima below seven or unrestricted
root selection was found.** The latter asks whether every channel-divisible
$E=F^p$ admits a channel root $G$ with $\chi(G)\le\chi(E)$.
The results below impose hypotheses. The saved examples and numerical ranks
do not certify general optimality. No missing proof has been reconstructed.

## Earlier approaches

- [Classical transitions](classical/SparseCycles.lean.txt) choose sparse
  stochastic matrices along a permutation of sectors. For prescribed $p>0$,
  every $p$-step product resets and the total support is at most
  $\sum_i m_i m_{\pi^p(i)}$. The [channel construction](classical/PeripheralRootRank.lean.txt)
  obtains $G^n=F^nP_F$ for $n\ge p$ and $\chi(G)\le\chi(F^pP_F)$.
  Here $G$ can depend on $p$.
- [A single output filter](order/SectorExtension.lean.txt) chooses a future
  step of minimum transient cost and transports the measured blocks back
  to the first step. The [rank-gap argument](order/TransientRigidity.lean.txt)
  and [shift family](order/TransientShifts.lean.txt) give an earlier
  [idempotent example](order/TransientExample.lean.txt) of rank $4k^2+1$
  for $k>0$, $8k\le D$. Every completely positive root has the same rank.
  Later work used a different family with a stronger lower bound.
- [The graph draft](graph/graph-note.md) uses an invertible action on one
  retained copy of each sector. Its [direct argument](graph/StableCorner.lean.txt)
  uses a matrix whose rank survives squaring. The merged version allows
  more general logical operations. Equation (4) in the fragment refers to
  the sparse preparation formula in the published note.

The two early snapshots share the four files in [common](common). Their other
files are in [classical](classical) and [order](order). [graph](graph) holds
the three earlier graph modules and the corresponding note fragment. Source
and transcript bytes were preserved, except for one terminal blank line
removed from the note. Repeated snapshots, environment configuration,
dependencies, compiled outputs and unrelated diagnostics were excluded.

## Verification records

The [early build logs](checks/classical), [filter and rank-gap checks](checks/order)
and [graph build](checks/graph) predate the PR commits. They record successful
targeted builds during development. The snapshots were uncommitted at that
time, so the logs cannot certify a specific snapshot hash. The early
`entry.txt` survives as output only. No matching input file was found.

| Published revision | Preserved evidence |
| --- | --- |
| [#11708](https://github.com/LionSR/TNLean/pull/11708) at `fb2f29c3b663c36b11b2205b4ccd97b4343ac2e3` | [110 declaration checks, inputs, build and numerical output](checks/11708) and [CI](https://github.com/LionSR/TNLean/actions/runs/52495783338) |
| [#11713](https://github.com/LionSR/TNLean/pull/11713) at `145eb30a6d63d218bce29799b6bc868f457eb8a7` | [31 public theorem checks, seven documented entry points, 88 spectra, policies and CI excerpt](checks/11713) and [CI](https://github.com/LionSR/TNLean/actions/runs/52696595143) |

Both saved PR audits report only `propext`, `Classical.choice` and `Quot.sound`.
The pre-transplant Lake log is labelled separately. A full nightly build is
unverified. No Lean builds or new proof attempts were made during archiving.

## Reproduction

From the archive branch root in Bash, verify the 54 payloads and compare
the earlier numerical experiment to its saved output with Python 3.10+
and NumPy. Its original docstring gives its former path.

```bash
set -euo pipefail
archive="$PWD/docs/research/peripheral-refinement-archive"
(cd "$archive" && sha256sum --check SHA256SUMS)
OPENBLAS_NUM_THREADS=1 python3 "$archive/order/check-peripheral-refinement.py" |
  cmp - "$archive/checks/order/numeric.txt"
```

To inspect one historical snapshot, choose a stage below and use a fresh
detached worktree. The bases are replay suggestions inferred from the
checkout history. Keep the stages separate because they reuse names.
Use TNLean's pinned Lean toolchain and its build wrapper.

```bash
stage=classical  # classical, order or graph
case "$stage" in
  classical) base=a97f4c3bfd26a2a2bc29c77ae57ea637de3bbd74
             parts=(common classical); targets=(PeriodicRefinementOrder) ;;
  order)     base=b6813d20c8dae108df8e34dfc3d611c8a2e700ae
             parts=(common order); targets=(PeriodicRefinementOrder UniformReset TransientExample) ;;
  graph)     base=fb2f29c3b663c36b11b2205b4ccd97b4343ac2e3
             parts=(graph); targets=(SectorGraphRank) ;;
  *) exit 2 ;;
esac
scratch=$(mktemp -d)
git worktree add --detach "$scratch/tree" "$base"
(
  cd "$scratch/tree"
  dest=TNLean/MPS/FundamentalTheorem/Refinement
  for part in "${parts[@]}"; do
    for file in "$archive/$part"/*.lean.txt; do
      name=${file##*/}
      cp "$file" "$dest/${name%.txt}"
    done
  done
  scripts/lake_build_locked.sh "${targets[@]/#/TNLean.MPS.FundamentalTheorem.Refinement.}"
  if [[ "$stage" == classical ]]; then
    scripts/lake_build_locked.sh -- lake env lean --stdin < "$archive/checks/classical/axioms-core.lean.txt"
  fi
)
```

For a published result, use a clean checkout at its PR head instead. Run
the Bash block in `docs/new-results/peripheral-refinement.md` there, then
pass the matching saved audit input to
`scripts/lake_build_locked.sh -- lake env lean --stdin`. The inputs are
[all.lean.txt](checks/11708/all.lean.txt) and
[axioms.lean.txt](checks/11713/axioms.lean.txt).
