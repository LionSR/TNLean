# Audit Note: Wave `T-9b.1` — Retire `DGConstantNodeParent`, `PhysicalDGIntervalTrimming`, and `FrustrationFree` Tree Stacks 1–2

**Date:** 2026-12-15  
**Scope:** `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/{DegenerateGround,FrustrationFree,IntervalTree}/`

## Summary

Following Wave `T-9a` (`#11324`), retired the remaining superseded single-parent DG node files and
the two pure-existence frustration-free merge-tree stacks (`FrustrationFreeTree*`,
`FFPrintedNodeTree`), consolidating onto the canonical query-program frustration-free stack
(`QueryProgram/FFTree*`) and abstract `IntervalTree/CanonicalWordTrim.lean` without retaining
deprecated compatibility aliases (per `docs/project_conventions.md`).

### Deleted Modules (5 files, −2,768 gross LOC)
1. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/DegenerateGround/DGConstantNodeParent.lean` (894L) — 6
   zero-caller Stack-3 single-trim node lemmas retired; 2 live pure-`IntervalTree` lemmas relocated.
2. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/DegenerateGround/PhysicalDGIntervalTrimming.lean` (405L)
   — superseded `D⁶ s³` single-node event retired; general collective trimming theorem relocated.
3. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/FrustrationFreeTreeFamily.lean` (128L,
   **−1 small module** in `MPS/AreaLaw`: `53 → 52`) — superseded by `FFHalfScaleParameters.lean`.
4. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/FrustrationFreeTree.lean` (792L) —
   superseded by `QueryProgram/FFTreeProgramSpec.lean` & `QueryProgram/FFTreeCost.lean`.
5. `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/FFPrintedNodeTree.lean` (549L) —
   superseded by `QueryProgram/FFTreeProgramSpec.lean` & `QueryProgram/FFTreeCost.lean`.

### Relocated Public Declarations (3 live theorems preserved verbatim)
| Declaration | Previous Module | New Canonical Module |
|---|---|---|
| `rankUnitaryHaar_canonical_interval_word_image_failure_le_of_nested_base` | `DegenerateGround/DGConstantNodeParent` | `IntervalTree/CanonicalWordTrim` |
| `rankUnitaryHaar_canonical_interval_word_image_failure_le_of_base` | `DegenerateGround/DGConstantNodeParent` | `IntervalTree/CanonicalWordTrim` |
| `exists_physical_dg_interval_collective_trimming_bound` | `DegenerateGround/PhysicalDGIntervalTrimming` | `DegenerateGround/PhysicalGroundReference` |

### Small-Module Ceiling Update
- `MPS/AreaLaw`: `62 → 52` (capturing `T-9a`'s `−9` plus `T-9b.1`'s `−1` `FrustrationFreeTreeFamily`).
