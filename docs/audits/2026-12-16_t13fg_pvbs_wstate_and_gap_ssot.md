# Audit: Wave T-13fg — Retire Factorial W-State Blocking & Collapse 1-Species PVBS Gap onto SSOTs

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/Examples/PVBS/`

## Summary

Wave T-13fg combines Waves `T-13f` and `T-13g` into a single `MPS/Examples/PVBS` single-source-of-truth
cleanup, eliminating ~1,895 net LOC of superseded Lean code while preserving all live public theorems
and strictly strengthening the surviving proof architecture:

1. **Retire superseded factorial/quartic W-state blocking stack (`T-13f`):**
   `WStatePolynomialBound.lean` unconditionally proves `N < 36 D^3` (`D = Ω(N^{1/3})`) for every
   positive length `N > 0` via smallest-sector cyclic propagation and direct periodic multi-block
   cyclic separation — strictly sharpening both the review's `D^3 log D = Ω(N)` bound and the
   intermediate factorial (`D! B_D`), least-common-multiple, squarefree, and prime-power quartic
   (`O(D^4)`) bounds derived in `WStateBlocking.lean`, `WStateDivisorBound.lean`, and
   `WStateUnconditionalBound.lean`. None of those three files had external Lean callers.
   `WState.lean`, `WStatePeriodic.lean`, `WStateCanonicalBound.lean`, and
   `WStatePolynomialBound.lean` are retained intact.
2. **Collapse 1-species `PVBSOpenChainGap` and retire `PVBSGapAttainment` (`T-13g`):**
   - `PVBSComplexPhaseGap.lean` already proves exact finite-ring gap attainment
     (`hamiltonian_parentRingInteraction_pvbs_complex_gap_exact_of_phase_pow_eq_one`) for all
     complex `q = μ e^{iθ}` satisfying `(q / ‖q‖)^N = 1`. Specializing to `θ = 0` recovers
     `hamiltonian_parentRingInteraction_pvbs_gap_exact` with its exact signature in 13 lines,
     retiring the 108-line zero-phase leaf `PVBSGapAttainment.lean`.
   - `PVBSMultiSpecies.lean` (`pvbsMultiLocalMatrix_one_eq_parentInteraction`) identifies the
     `n = 1`, `η = 1` multi-species open-chain interaction identically with
     `parentChainInteraction (pvbsTensor q) 2 N`, and `PVBSMultiSpeciesOpenGap.lean` proves the
     uniform multi-particle open-chain spectral gap and complete `‖q‖ ≠ 1` phase-diagram dichotomy
     for every `n : ℕ`. Deleting the 660-line standalone 1-species Nachtergaele martingale C3 engine
     from `PVBSOpenChainGap.lean` (902L → 264L) and instantiating `PVBSMultiSpeciesOpenGap` at
     `n = 1` preserves every public theorem signature (`q = 0` exact gap `= 1`, `q ↔ q⁻¹`
     site-reversal duality, `1 < ‖q‖`, `‖q‖ ≠ 1`, `‖q‖ = 1`, and the `↔` phase dichotomy).

## Deleted Lean Modules (4 files, 1,255 LOC)

1. `TNLean/MPS/Examples/PVBS/WStateBlocking.lean` (416L) — retired `norm_sq_wIndicator`,
   `norm_wIndicator`, `norm_normalized_wIndicator`, `wBlockEncoding`,
   `wBlockEncoding_conjTranspose_mul_self`, `piKronecker_wBlockEncoding_isometry`,
   `piKronecker_wBlockEncoding_mulVec_wIndicator`, `piKronecker_wBlockEncoding_mulVec_normalized`,
   `mpv_wBlockCompression_of_eq_wIndicator`, `exists_wBlockCompression_of_dvd`,
   `prime_divisor_lt_of_mpv_eq_smul_wIndicator`, and
   `exists_primitive_blocks_of_mpv_eq_smul_wIndicator` (only called by the two retired bound files).
2. `TNLean/MPS/Examples/PVBS/WStateUnconditionalBound.lean` (639L) — retired
   `lt_of_sum_mpv_eq_smul_wIndicator_blocked`, `lt_gcd_factorial_mul_of_mpv_eq_smul_wIndicator`,
   `lt_factorial_mul_of_mpv_eq_smul_wIndicator`, `lt_factorial_mul_of_isPeriodicWState`,
   `exists_length_forall_bondDim_gt_of_isPeriodicWState`,
   `lt_mul_of_mpv_eq_smul_wIndicator_of_dvd_periods`,
   `lt_lcm_divisors_mul_of_mpv_eq_smul_wIndicator`,
   `lt_mul_of_mpv_eq_smul_wIndicator_of_prime_pow`, and
   `prime_pow_divisor_lt_of_mpv_eq_smul_wIndicator` (0 external Lean callers; strictly subsumed by
   `WStatePolynomialBound.lean`).
3. `TNLean/MPS/Examples/PVBS/WStateDivisorBound.lean` (92L) — retired
   `divisor_lt_of_mpv_eq_smul_wIndicator_of_no_small_divisor`,
   `lt_gcd_factorial_mul_of_mpv_eq_smul_wIndicator_of_squarefree`, and
   `lt_factorial_mul_of_mpv_eq_smul_wIndicator_of_squarefree` (0 external Lean callers; strictly
   subsumed by `WStatePolynomialBound.lean`).
4. `TNLean/MPS/Examples/PVBS/PVBSGapAttainment.lean` (108L) — retired
   `toEuclideanLin_hamiltonian_parentRingInteraction_pvbs_uniformParticle` and
   `hamiltonian_parentRingInteraction_pvbs_gap_le`, relocating
   `hamiltonian_parentRingInteraction_pvbs_gap_exact` (exact same signature) to
   `PVBSComplexPhaseGap.lean` as the `θ = 0` corollary of
   `hamiltonian_parentRingInteraction_pvbs_complex_gap_exact_of_phase_pow_eq_one`.

## Modified Lean Modules

- `TNLean/MPS/Examples/PVBS/PVBSOpenChainGap.lean` (902L → 264L): replaced the duplicate 1-species
  Nachtergaele martingale C3 engine (`pvbsGeomSum`,
  `norm_openChainTail_comp_martingaleDifference_pvbs_le`,
  `ker_hamiltonian_parentChainInteraction_pvbs_of_two_le`, `pvbs_fixedAmbient_c3_bound`,
  `exists_pvbs_martingale_overlap`, `hamiltonian_parentChainInteraction_pvbs_long_gap`,
  `isGapped_hamiltonian_parentChainInteraction_pvbs_of_local_comparison`) with a 1-line `n = 1`
  interaction identity into `PVBSMultiSpeciesOpenGap.lean`, preserving all 11 public theorems
  (including `q = 0` exact gap and `q ↔ q⁻¹` site-reversal duality).
- `TNLean/MPS/Examples/PVBS/PVBSComplexPhaseGap.lean`: added the `θ = 0` specialization
  `hamiltonian_parentRingInteraction_pvbs_gap_exact`, updated its module docstring, and cleared
  pre-existing deprecation warnings and numeric projections.
- `TNLean/MPS/Examples/PVBS/WStatePolynomialBound.lean`: dropped the stale docstring mention of
  `WStateDivisorBound`, removed redundant file-local `set_option` lines, and replaced numeric
  projections.
- `TNLean/MPS/Examples/PVBS.lean`: regenerated via `scripts/generate_import_aggregators.py`.

## Blueprint & Documentation Updates

- `blueprint/src/chapter/ch15_examples_w_state.tex`: trimmed the 8 retired factorial/quartic/blocking
  stepping-stone nodes (`lem:w_state_block_encoding` through `thm:w_state_prime_pow_divisor_bound`)
  and updated `rem:w_state_ti_bound`, retaining `thm:w_state_canonical_bound`,
  `thm:w_state_no_small_divisor_bound`, `thm:w_state_prime_bound`, and
  `thm:w_state_polynomial_all_lengths_bound`.
- `blueprint/src/chapter/ch22_periodic_ft_refinement_divisibility.tex`: retired
  `lem:w_state_finite_length_primitive_blocks` (`exists_primitive_blocks_of_mpv_eq_smul_wIndicator`).
- `blueprint/src/chapter/ch15_examples_pvbs_gap.tex`: folded
  `hamiltonian_parentRingInteraction_pvbs_gap_exact` into `thm:pvbs_complex_periodic_exactness`
  (retiring `thm:pvbs_exact_periodic_gap`), retired the intermediate 1-species martingale nodes
  `lem:pvbs_martingale_c3_bound` and `lem:pvbs_open_martingale_quantitative`, and pointed
  `thm:pvbs_open_chain_uniform_gap` directly to `lem:pvbs_multi_local_and_conservation` and
  `thm:pvbs_multi_open_uniform_gap`.
- `docs/paper-gaps/rmp_w_state_ti_bound.tex` and `docs/paper-gaps/bn12_pvbs_periodic_gap.tex`:
  removed retired intermediate `\leanid` citations and sections.
- `docs/tactic_patterns.md`: removed the retired `PVBSOpenChainGap.lean:833` call site from the
  eventual-gap combinator candidate entry.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). None of
the retired declarations had external Lean callers, and all surviving public PVBS gap endpoints
retain their exact theorem names and signatures.
