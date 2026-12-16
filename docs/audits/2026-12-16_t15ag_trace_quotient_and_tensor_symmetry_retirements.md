# Audit: Wave T-15a+g — Retire Orphaned `TraceQuotient` Continuous-Realization Cone, `GlobalSymmetry`, and `PeriodicProjectiveRep`

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/CanonicalForm/TraceQuotient/`, `TNLean/MPS/Tensor/`

## Summary

Wave T-15a+g combines Waves `T-15a` and `T-15g` into a single `TNLean/MPS/` retirement pass that
deletes 5 dead Lean modules (1,354 LOC, 31 declarations, 0 external Lean callers outside generated
import aggregators) and prunes their obsolete blueprint sections and paper-gap references while
leaving every live SSOT module untouched (following `docs/project_conventions.md`, which specifies
that TNLean does not promise a stable public Lean API and does not retain otherwise dead
declarations solely as deprecated compatibility aliases):

1. **T-15a (`MPS/CanonicalForm/TraceQuotient`):** Retires the 3-file continuous-realization cone
   orphaned when `ContinuousMinimalRealization.lean` was retired in Wave T-12b3 (`#11358`) —
   `TraceQuotientAlgebraRecovery.lean` (200L), `TraceQuotientTripleContinuity.lean` (594L), and
   `TraceQuotientLetterCoordinates.lean` (217L). The live finite-ring reconstruction module
   `TNLean/MPS/CanonicalForm/TraceQuotient/FiniteRingTraceAlgebra.lean` (141L) is preserved
   untouched.
2. **T-15g (`MPS/Tensor`):**
   - Retires `TNLean/MPS/Tensor/GlobalSymmetry.lean` (155L), a 2025 stepping-stone for scalar
     gauge uniqueness and projective multiplication of injective symmetry gauges strictly
     superseded by `TNLean/MPS/Tensor/Gauge/GaugeUniqueness.lean` (`MPSTensor.gauge_unique_up_to_scalar`)
     and `TNLean/MPS/Symmetry/OnSite/VirtualRepresentation.lean`
     (`MPSTensor.exists_projectiveRepresentation_of_virtual_covariance`,
     `MPSTensor.virtual_rep_of_symmetric_injective`).
   - Retires `TNLean/MPS/Tensor/PeriodicProjectiveRep.lean` (188L), a tautological conditional
     wrapper (`PeriodicProjectiveRigidity` assumes the coherent projective multiplication law
     directly and reindexes by `g ↦ g⁻¹`). The faithful source symmetry corollary of
     arXiv:1708.00029 Section 4.2 remains in
     `TNLean/MPS/FundamentalTheorem/Refinement/PhysicalSymmetry.lean` and
     `TNLean/MPS/Transfer/Irreducible/PeriodicRotation.lean`
     (`MPSTensor.exists_diagonal_unitary_of_irreducibleForm_physical_symmetry`).

## Deleted Lean Modules (5 files, 1,354 LOC, 31 declarations)

### Wave T-15a (`TNLean/MPS/CanonicalForm/TraceQuotient/`, 3 files, 1,011 LOC, 24 declarations)

1. `TNLean/MPS/CanonicalForm/TraceQuotient/TraceQuotientAlgebraRecovery.lean` (200L, 0 non-aggregator
   external callers; 6 declarations):
   - `TNLean.MPS.CanonicalForm.traceQuotientSection_pair`
   - `TNLean.MPS.CanonicalForm.traceQuotientProductColumns_triple`
   - `TNLean.MPS.CanonicalForm.traceQuotientProductCoordinates_recover`
   - `TNLean.MPS.CanonicalForm.exists_linearEquiv_traceQuotientSection`
   - `TNLean.MPS.CanonicalForm.traceQuotientProductCoordinates_algebraRecovery`
   - `TNLean.MPS.CanonicalForm.traceQuotientProductCoordinates_algebraRecovery_of_two_three_trace_eq`
2. `TNLean/MPS/CanonicalForm/TraceQuotient/TraceQuotientTripleContinuity.lean` (594L, 0 non-aggregator
   callers; 14 declarations):
   - `rank_traceGram_of_pair` (private)
   - `TNLean.MPS.CanonicalForm.exists_local_continuous_traceQuotientAlgebra`
   - `LinearMap.exists_local_continuous_unit`
   - `LinearMap.exists_local_continuous_unit_of_matrixAlgebra`
   - `TNLean.MPS.CanonicalForm.exists_local_continuous_traceQuotientUnit`
   - `Matrix.leftRegularMatrix`, `Matrix.leftRegularMatrix_mulVec`, `Matrix.leftRegularMatrix_mul`,
     `Matrix.leftRegularMatrix_injective`, `Matrix.exists_leftRegularAlgHom`,
     `Matrix.leftRegularMatrix_recover_of_mem_adjoin`, `Matrix.rightRegularMatrix_idempotent`,
     `Matrix.exists_local_continuous_idempotent_element`
   - `TNLean.MPS.CanonicalForm.exists_local_continuous_traceQuotientPrimitive`
3. `TNLean/MPS/CanonicalForm/TraceQuotient/TraceQuotientLetterCoordinates.lean` (217L, 0 non-aggregator
   callers; 4 declarations):
   - `MPSTensor.gaugeEquiv_leftIdealFrameAction`
   - `TNLean.MPS.CanonicalForm.traceQuotientLetterCoordinates_recover`
   - `MPSTensor.gaugeEquiv_traceQuotientLetters`
   - `TNLean.MPS.CanonicalForm.traceQuotientLetters_of_normalized_linearEquiv`

### Wave T-15g (`TNLean/MPS/Tensor/`, 2 files, 343 LOC, 7 declarations)

4. `TNLean/MPS/Tensor/GlobalSymmetry.lean` (155L, 0 non-aggregator callers; 3 declarations):
   - `MPSTensor.gauge_ratio_commutes`
   - `MPSTensor.gauge_ratio_isScalar`
   - `MPSTensor.gaugeMatrix_projective_mul`
   Superseded by `TNLean/MPS/Tensor/Gauge/GaugeUniqueness.lean` and
   `TNLean/MPS/Symmetry/OnSite/VirtualRepresentation.lean`.
5. `TNLean/MPS/Tensor/PeriodicProjectiveRep.lean` (188L, 0 non-aggregator callers; 4 declarations):
   - `MPSTensor.PeriodicProjectiveRigidity`
   - `MPSTensor.cor_4_1_projective_rep`
   - `MPSTensor.cor_4_1_projective_rep_cocycle`
   - `MPSTensor.projectiveRep_of_symmetry`
   Conditional wrapper beyond arXiv:1708.00029 Section 4.2; the source symmetry corollary remains in
   `TNLean/MPS/FundamentalTheorem/Refinement/PhysicalSymmetry.lean`.

## Regenerated Aggregators, Blueprint, and Documentation Updates

- Regenerated `TNLean/MPS/CanonicalForm/TraceQuotient.lean` and `TNLean/MPS.lean` via
  `python3 scripts/generate_import_aggregators.py`.
- `blueprint/src/chapter/ch12_symmetry_spt_virtual_paths.tex` and
  `blueprint/src/chapter/ch12_symmetry_spt_virtual_paths_chapter.tex`: pruned the retired
  continuous trace-quotient algebra, primitive left-ideal, and letter-coordinate blueprint cone
  (including the orphaned QICLean-only auxiliary nodes that had no remaining callers anywhere in
  `blueprint/src/`), preserving `thm:spt_finite_two_site_trace_quotient`,
  `thm:spt_finite_three_site_trace_algebra`, `thm:spt_finite_ring_reconstruction`, the
  stationary-support results, and `thm:spt_positive_ray_finite_traces`.
- `blueprint/src/appendix/ft_mps/ch12_symmetry_algebra.tex` and
  `blueprint/src/chapter/ch23_algebraic_ft_direct_sums_and_symmetry.tex`: removed the superseded
  Section `sec:app_symmetry_gauge_ratios` (`lem:gauge_ratio_commutes`, `lem:gauge_ratio_isScalar`,
  `thm:gaugeMatrix_projective_mul`) and repointed `ch23_algebraic_ft_direct_sums_and_symmetry.tex`
  to `sec:injective_symmetry_cocycle` (`lem:gauge_unique_up_to_scalar`,
  `lem:projective_rep_from_virtual_covariance`, `thm:virtual_rep_injective`).
- `blueprint/src/chapter/ch22_periodic_ft_physical_symmetries.tex`: pruned the conditional
  `def:periodic_projective_rigidity`, `thm:cor_4_1_projective_rep`,
  `thm:cor_4_1_projective_rep_cocycle`, `rem:cor_4_1_projective_rep_spt`, and
  `thm:projectiveRep_of_symmetry`, keeping `thm:periodic_block_families_unitary_matching` and
  `thm:irreducible_form_physical_symmetry`.
- `docs/paper-gaps/spc11_spt_interpolation_upper_range.tex`: removed the stale citation to
  `TNLean.MPS.CanonicalForm.exists_local_continuous_traceQuotientUnit`.
- `docs/tactic_patterns.md`: annotated the historical `TraceQuotientAlgebraRecovery` /
  `TraceQuotientTripleContinuity` references as retired in Wave T-15a.
