# Audit: Wave T-13hij — MPS/Examples SSOT Consolidation (MultiBlock, ControlledZ, Fibonacci)

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/Examples/{MultiBlock,ControlledZ,Fibonacci}/`, `blueprint/src/chapter/`,
`docs/paper-gaps/`

## Summary

Wave T-13hij combines Waves T-13h, T-13i, and T-13j into one `MPS/Examples` single-source-of-truth
(SSOT) cleanup eliminating ~830 net LOC of duplicated example scaffolding across three directories
while preserving every general theorem and blueprint claim:

1. **T-13h (`MPS/Examples/MultiBlock`):** Retired the hardcoded `z = 1, 2` sharpness module
   `SharpnessOneBlock.lean` (506L) onto the arbitrary-`z` SSOT `SharpnessOneBlockGeneral.lean`,
   moving `blockC` there, removing the `tensorBGen_one`/`tensorBGen_two` bridges, exposing
   `{left,right}_{first,last}CompressionGen`, and updating `OneBlock.lean` to instantiate
   `SharpnessOneBlockGeneral` directly at `z = 1`.
2. **T-13i (`MPS/Examples/{ControlledZ,AbelianPhases}`):** Deleted the duplicate 213-line
   `H²(ℤ₂ × ℤ₂, ℂˣ)` commutator-phase classification in `ControlledZSimpsEndpoints.lean`
   (`commPhase_zmod2Sq_sq_eq_one`, `H2π_eq_zero_iff_commPhase_eq_one`,
   `H2π_eq_iff_commPhase_eq`) and routed `ControlledZSimpsEndpoints` and its four callers
   (`ControlledZSimpsInvariance`, `ControlledZSimpsLSymbolBridge`,
   `ControlledZToffoliDisentangling`, `ControlledZSimpsConversePath`) directly to the canonical
   Klein four-group cohomology SSOT in `TNLean/MPS/Examples/AbelianPhases/AbelianGroupH2.lean`
   (`MPSTensor.MPOSymmetry.commPhase_klein_eq_one_or_neg_one`,
   `MPSTensor.MPOSymmetry.isMulCoboundary₂_klein_of_commPhase_eq_one`,
   `MPSTensor.MPOSymmetry.H2π_eq_iff_commPhase_klein_eq`). Also extracted the private helper
   `exists_charged_left_span_coeffs` inside `ControlledZSimpsEndpoints.lean` so
   `exists_charged_truncZ_endpoints_of_uniformBoundarySpanning` complies with the 200-line
   declaration limit under `-DwarningAsError=true`.
3. **T-13j (`MPS/Examples/Fibonacci`):** Deleted the superseded four-sector raw-gauge module
   `FibonacciLSymbol.lean` (201L, zero Lean callers outside the generated aggregator), which was
   strictly subsumed by the all-sector standard-gauge development in
   `FibonacciActionLMatrix.lean`.

## Deleted Lean Modules (2 files)

1. `TNLean/MPS/Examples/MultiBlock/SharpnessOneBlock.lean` (506L) — retired hardcoded `z = 1`
   and `z = 2` sharpness constructions (`bInt`, `tensorB`, `firstOrd`, `firstTau`, `lastOrd`,
   `lastTau`, `compressionOf`, `gInt`, `gInvInt`, `firstCompression`, `lastCompression`,
   `not_exists_left_eq_smul`, `left_mul_evalWord_eq`, `right_eq`, and the `*Two` duplicates).
   Superseded by `TNLean/MPS/Examples/MultiBlock/SharpnessOneBlockGeneral.lean`.
2. `TNLean/MPS/Examples/Fibonacci/FibonacciLSymbol.lean` (201L) — retired raw-gauge `L_{ττx}^y`
   four-sector computation (`fibSequentialAnalysisGolden`, `fibFusionActionSynthesisGolden`,
   `fibLGolden`, `fib_actionLMatrix_eq`, `fibLGauge*`, `fib_actionLMatrix_eq_gauge_fSymbol`).
   Superseded by `TNLean/MPS/Examples/Fibonacci/FibonacciActionLMatrix.lean`.

## Blueprint, Paper-Gap, and Aggregator Updates

- `blueprint/src/chapter/ch25_asymmetric_ft_uniqueness.tex`: removed the four retired `z = 1, 2`
  `\lean{}` tags from `cor:asym_uniq_one_block`, retaining the arbitrary-`z` sharpness tags
  `exists_rowOnes_mul_pow_eq_smul_iff` and `exists_length_eq_sub_one_not_exists_smul`.
- `blueprint/src/chapter/ch29_mpu_cocycles_czx.tex`: narrowed `lem:mpug_z2z2_h2_comm_phase` to
  the charged edge-operator construction (`exists_charged_truncZ_endpoints_of_uniformBoundarySpanning`)
  and cross-referenced `lem:mpo_sec6_klein_h2` in `ch30_mpo_sec6_completeness.tex` (avoiding
  duplicate `\lean{}` tags across chapters); updated `thm:mpug_simps_fdlu_invariance` `\uses` and
  proof citations accordingly.
- `blueprint/src/chapter/ch29_controlled_z_relative_l.tex`: redirected the `H²(ℤ₂ × ℤ₂, ℂˣ)`
  commutator-phase `\uses` and proof references in `thm:mpug_simps_relative_l_bridge` and
  `lem:mpug_block_isometry_and_disentangled_rep` from `lem:mpug_z2z2_h2_comm_phase` to
  `lem:mpo_sec6_klein_h2`.
- `blueprint/src/chapter/ch30_mpo_symmetry_fibonacci_decomposition.tex`: removed the redundant
  raw-gauge lemma `lem:mpo_symmetry_fibonacci_l_symbol`, leaving the all-sector standard-gauge
  lemma `lem:mpo_symmetry_fibonacci_l_all_sectors`.
- `docs/paper-gaps/fbc25_controlled_z_split_index_class_scope.tex`: updated the `\leanid` for
  commutator-phase classification to `MPSTensor.MPOSymmetry.H2π_eq_iff_commPhase_klein_eq`.
- Regenerated `TNLean/MPS/Examples/MultiBlock.lean` and `TNLean/MPS/Examples/Fibonacci.lean` via
  `scripts/generate_import_aggregators.py`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). All live
callers were migrated directly to the surviving SSOT declarations.
