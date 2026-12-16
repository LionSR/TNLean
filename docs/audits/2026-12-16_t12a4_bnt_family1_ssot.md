# Audit: Wave T-12a4 — Retire `MPS/CanonicalForm/BNT` Legacy Family-1 Leftovers

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/CanonicalForm/BNT/Construction.lean`,
`TNLean/MPS/CanonicalForm/BNT/PhaseCover.lean`,
`TNLean/MPS/CanonicalForm/BNT/SectorOverlap.lean`,
`TNLean/MPS/CanonicalForm/BNTPresentation/Examples.lean`

## Summary

Wave T-12a4 retires the remaining dead Family-1 canonical-form and BNT wrapper
leftovers inside `TNLean/MPS/CanonicalForm/BNT/` and
`TNLean/MPS/CanonicalForm/BNTPresentation/` after Wave T-11c1 (`d53b11832`),
removing ~632 net lines of dead Lean code (plus ~100 lines of matching retired
blueprint prose) while preserving every live declaration and keeping every
modified module at ≥ 3 public declarations.

During on-disk inspection of the T-11c1 base (`d53b11832`), we verified that
T-11c1 folded `BNT/EqualModulus.lean` (`HasEqualModulusWeightLayer`) into
`TNLean/MPS/CanonicalForm/BNTPresentation/Examples.lean` rather than
`BNT/Basic.lean` (which instead absorbed `PermutationRigidityPrimitive.lean`).
Consequently `BNT/Basic.lean` required no edits, and `HasEqualModulusWeightLayer`
was retired directly from `BNTPresentation/Examples.lean` along with the toy
examples that existed solely to exercise it.

Zero external Lean callers existed for any retired declaration across `TNLean/`.

## Trimmed Lean Modules

1. **`TNLean/MPS/CanonicalForm/BNT/Construction.lean`** (563L → 140L, −423L; 3 public decls):
   - Retired `HasOrderedNonzeroWeights` (and its fields `mu_antitone`,
     `mu_ne_zero`; 0 external callers).
   - Retired `exists_normalCanonicalForm_of_primitive_blockDecomp` together with
     its private helpers (`isIrreducibleFamily_block_one`,
     `leftCanonical_block_one`, `common_blocking_primitive`,
     `sort_blocks_by_weight_norm`,
     `exists_blocked_normal_data_of_primitive_blockDecomp`; 0 external callers).
   - Retired `cross_overlap_tendsto_zero_of_separated_bnt_data` (0 external
     callers; superseded by
     `cross_overlap_tendsto_zero_of_separated_normal_bnt_data`).
   - Pruned 12 now-unused imports and consolidated the module docstring.
   - Preserved all 3 live declarations unchanged:
     `exists_ge_not_forall_mpv_eq_mul_of_blocksNotGaugePhaseEquiv_of_irreducible_TP`,
     `exists_eventually_linearIndependent_of_overlap_tendsto_orthonormal`, and
     `cross_overlap_tendsto_zero_of_separated_normal_bnt_data`.

2. **`TNLean/MPS/CanonicalForm/BNTPresentation/Examples.lean`** (288L → 102L, −186L; 4 public decls):
   - Retired `HasEqualModulusWeightLayer` (folded in from `BNT/EqualModulus.lean`
     by T-11c1; 0 external callers outside Example 4).
   - Retired dead toy examples and definitions (`signFlipDecomp`, `phaseDecomp`,
     and Examples 1–4; 0 external callers, 0 blueprint tags) and dropped the
     now-unused `BNTPresentation.SingleSector` import.
   - Preserved all 4 live public declarations unchanged:
     `scalarUnitTensor`, `scalarUnitTensor_evalWord`,
     `scalarUnitTensor_isNormalTensor`, and `SectorBNT.Examples.halvedDecomp`
     (used by `MPS/RFP/BNTWeightCounterexample.lean` and tagged in
     `ch10_bnt_sector_canonical_form.tex`), along with the unequal-modulus
     admissibility example for `halvedDecomp`.

3. **`TNLean/MPS/CanonicalForm/BNT/PhaseCover.lean`** (347L → 326L, −21L; 18 public decls):
   - Retired `MPVCommonPhaseCover` (0 callers anywhere in `TNLean/`).
   - Preserved all 18 live declarations (`MPVBlockPhaseEquiv`, `MPVPhaseEquiv`,
     `mpvPhaseSetoid`, `MPVPhaseClass`, `MPVPhaseClassData`, `mpvPhaseClassData`,
     and all associated lemmas).

4. **`TNLean/MPS/CanonicalForm/BNT/SectorOverlap.lean`** (142L → 140L, −2L; 3 public decls):
   - Removed the stale module-docstring reference to the retired
     `HasEqualModulusWeightLayer` and deleted `SectorBNT/EqualModulus.lean`.

## Blueprint & Paper-Gap Updates

- `blueprint/src/chapter/ch09_canonical_normal_forms_and_support_auxiliary.tex`:
  - Removed `def:is_normal_canonical_form` (`HasOrderedNonzeroWeights`) and
    `thm:cross_overlap_zero_split` (`cross_overlap_tendsto_zero_of_separated_bnt_data`),
    and updated surrounding cross-references.
- `blueprint/src/appendix/ft_mps/ch09_canonical_blocking_and_sectors.tex`:
  - Removed Section `sec:app_canonical_prepared_consequences` containing only
    `thm:exists_normal_canonical_form`
    (`exists_normalCanonicalForm_of_primitive_blockDecomp`) and its scope remark.
- `blueprint/src/chapter/ch10_bnt_sector_canonical_form.tex`:
  - Removed `def:mpv_common_phase_cover` (`MPVCommonPhaseCover`) and updated the
    introductory count ("two definitions").
- `blueprint/src/chapter/ch22_periodic_ft_irreducible_rotation.tex`:
  - Redirected the sole remaining reference to `def:is_normal_canonical_form` to
    `def:cpsv_canonical_form` (0 dangling `\ref`/`\uses` across `blueprint/src/`).
- `docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex`:
  - Replaced `\leanid{MPSTensor.HasOrderedNonzeroWeights.mu_antitone}` with
    prose `\texttt{...}` noting deletion alongside `IsNormalCanonicalFormBNT`.
- `docs/paper-gaps/pgvwc07_ti_canonical_form_scope.tex`:
  - Replaced `\leanid{MPSTensor.exists_normalCanonicalForm_of_primitive_blockDecomp}`
    with prose `\texttt{...}` noting retirement of the conditional corollary.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise
dead declarations solely as deprecated compatibility aliases (`AGENTS.md`,
`docs/project_conventions.md`). None of the retired declarations had live
callers anywhere in `TNLean/`.
