# Audit: Wave T-14b — Retire Abandoned Algebraic C3-Telescope Prototype onto FNW Projector-Defect SSOT

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/ParentHamiltonian/BoundaryMap/`

## Summary

Wave T-14b retires the five-file abandoned algebraic C3-telescope prototype stack in
`TNLean/MPS/ParentHamiltonian/BoundaryMap/` (1,869 LOC, 48 public and 6 private declarations,
0 live Lean callers outside the five files and the generated `BoundaryMap.lean` aggregator)
onto the live FNW projector-defect route (`FNWProjectorDefect` → `FNWGeometricDefect` →
`C3Threshold` in `TNLean/MPS/ParentHamiltonian/ProjectorDefect/`).

All five modules reconstructed inverse-Gram projector-residual identities and bounds around the
nonidentity limiting Gram metric $K_\infty = \mathscr R(P_\rho)$ from TNLean's boundary-map
algebra rather than from the cited sources (`Fannes1992Finitely`, `Nachtergaele1996Spectral`,
`Cirac2021Matrix`):

- `C3CorrectionBounds.lean` (L11–14), `MixedGram.lean` (L18–23), `ProjectorCancellation.lean`
  (L20–22), and `docs/paper-gaps/cpgsv21_martingale_overlap.tex` (L1597–1600) already documented
  that these formulas are reconstructed operator algebra not stated in FNW, Nachtergaele, or
  CPGSV21.
- The assembly that previously combined these five files into a reconstructed $C_* r^l/(1-cr^l)$
  projector-defect estimate had already been deleted in favor of the faithful FNW Lemma 6.2
  route (`wholeIncrement_groundProjection_defect_le_fnw`,
  `exists_wholeIncrement_groundProjection_defect_le_fnw_geometric`,
  `exists_openChain_groundProjection_defect_le_fnw_geometric`,
  `exists_openChain_groundProjection_defect_lt_c3_threshold`, and
  `exists_uniform_wholeIncrement_defect_le_seven_sixteenths`).
- The multi-block residual-window modules under
  `TNLean/MPS/ParentHamiltonian/ProjectorDefect/Residual/` (`ResidualWindowCancellation`,
  `ResidualWindowOverlapFactors`, `ResidualWindowMixedGramDecay`,
  `ResidualWindowJointProjectionDecay`) are completely independent of these five files and
  remain untouched.
- Surviving `BoundaryMap/` infrastructure (`SpectatorBoundaryGram.lean`, `GramConvergence.lean`,
  `GramInverseConvergence.lean`, including `MPSTensor.boundaryFiberwiseMap_sub` and
  `MPSTensor.tailVirtualMapES_adjoint_apply` / `leftVirtualMapES_adjoint_apply`) remains live
  and untouched.

## Deleted Lean Modules (5 files, 1,869 LOC, 48 public / 6 private declarations)

1. `TNLean/MPS/ParentHamiltonian/BoundaryMap/MixedGram.lean` (317L, `in=1`: only
   `ProjectorCancellation`; 5 public, 2 private) — retired
   `MPSTensor.{inner_tailBoundaryMapES_adjoint_leftBoundaryMapES_q,
   inner_tailBoundaryMapES_adjoint_leftBoundaryMapES,
   inner_reassocTailBoundaryMapES_adjoint_leftBoundaryMapES,
   inner_reassocTailBoundaryMapES_adjoint_leftBoundaryMapES_centered,
   inner_tailBoundaryMapES_adjoint_leftBoundaryMapES_centered}` (plus private
   `cfgAppendThreeEquiv`, `cfgAppendThreeEquiv_apply`).
2. `TNLean/MPS/ParentHamiltonian/BoundaryMap/TailVirtualGram.lean` (242L, `in=1`: only
   `CenteredOverlapFactor`; 4 public, 2 private) — retired
   `MPSTensor.{tailVirtualMapES_adjoint_comp_self_apply,
   tailVirtualMapES_norm_four_pow_le_transferMap_pow_one_entry_norm_sq}` and
   `Kraus.HasComplementaryFixedPointGap.{tailVirtualMapES_norm_four_pow_uniform,
   tailVirtualMapES_norm_uniform}` (plus private `frobeniusEquivEuclidean_norm_sq`,
   `frobenius_vec_mul_norm_sq_le`).
3. `TNLean/MPS/ParentHamiltonian/BoundaryMap/ProjectorCancellation.lean` (259L, `in=1`: only
   `CenteredOverlapFactor`; 4 public, 0 private) — retired
   `MPSTensor.{c3_virtualResidual_eq_centered_sub_gramErrors,
   inner_limitingMixedGramIntertwining, inner_c3_centeredVirtualResidual_eq_gramError,
   c3_injectiveRangeProjector_residual_eq_centered_sub_gramErrors}`.
4. `TNLean/MPS/ParentHamiltonian/BoundaryMap/CenteredOverlapFactor.lean` (552L, `in=1`: only
   `C3CorrectionBounds`; 21 public, 1 private) — retired
   `MPSTensor.{wholeIncrementLeftOverlapFactorES, wholeIncrementRightOverlapFactorES,
   boundaryFamilyEquiv_wholeIncrementLeftOverlapFactorES_apply,
   boundaryFamilyEquiv_wholeIncrementRightOverlapFactorES_apply,
   wholeIncrementLeftOverlapFactorES_norm_le, wholeIncrementRightOverlapFactorES_norm_le,
   c3LeftOverlapFactorES, c3RightOverlapFactorES,
   boundaryFamilyEquiv_c3LeftOverlapFactorES_apply,
   boundaryFamilyEquiv_c3RightOverlapFactorES_apply, c3LeftOverlapFactorES_norm_le,
   c3RightOverlapFactorES_norm_le, wholeIncrementCenteredResidualES,
   wholeIncrementCenteredResidualES_eq_overlapFactors,
   wholeIncrementCenteredResidualES_norm_le,
   wholeIncrementCenteredResidualES_norm_le_of_leftCanonical, c3CenteredVirtualResidualES,
   c3_centeredVirtualResidualES_eq_overlapFactors, c3_centeredVirtualResidualES_norm_le}` and
   `Kraus.HasComplementaryFixedPointGap.{wholeIncrementCenteredResidualES_norm_le,
   c3_centeredVirtualResidualES_norm_sq_le_geometric}` (plus private
   `c3CenteredVirtualResidualES_eq_wholeIncrementCenteredResidualES`).
5. `TNLean/MPS/ParentHamiltonian/BoundaryMap/C3CorrectionBounds.lean` (499L, `in=0`; 14 public,
   1 private) — retired `MPSTensor.{groundSpaceGram_isUnit_of_groundSpaceMapES_injective,
   inverseGram_sub_limitingInverse_eq_resolvent, c3TailFiniteGramCorrectionES,
   c3FullInverseGramCorrectionES, c3LeftFiniteGramCorrectionES,
   leftFiniteGramCancellation_eq_groundSpaceMapES_adjoint,
   c3TailFiniteGramCorrectionES_eq_factored, c3FullInverseGramCorrectionES_eq_factored,
   c3LeftFiniteGramCorrectionES_eq_factored, norm_tailBoundaryMapES_comp_inverseGram_le_sqrt,
   norm_inverseGram_comp_leftBoundaryMapES_adjoint_le_sqrt,
   c3TailFiniteGramCorrectionES_norm_le, c3FullInverseGramCorrectionES_norm_le,
   c3LeftFiniteGramCorrectionES_norm_le}` (plus private `norm_comp_le_of_le`).

## Aggregator, Blueprint & Documentation Updates

- Regenerated `TNLean/MPS/ParentHamiltonian/BoundaryMap.lean` via
  `python3 scripts/generate_import_aggregators.py` (removing the 5 deleted module imports).
- Pruned the 26 dead environments (and their proofs, −775L) from
  `blueprint/src/chapter/ch13_parent_hamiltonian_spectral_gap_martingale.tex`:
  `thm:spectator_boundary_mixed_gram`, `thm:spectator_boundary_mixed_gram_centered`,
  `thm:c3_projector_gram_error_telescope`, `thm:primitive_tail_virtual_map_norm_uniform`,
  `thm:whole_increment_mixed_gram`, `thm:whole_increment_mixed_gram_centered`,
  `def:whole_increment_left_overlap_factor`, `def:whole_increment_right_overlap_factor`,
  `thm:whole_increment_left_overlap_factor_apply`,
  `thm:whole_increment_right_overlap_factor_apply`,
  `thm:whole_increment_overlap_factor_norms`, `def:whole_increment_centered_residual`,
  `thm:whole_increment_centered_factorization`, `thm:whole_increment_centered_residual_bound`,
  `thm:whole_increment_centered_residual_bound_left_canonical`,
  `thm:primitive_whole_increment_centered_residual_bound`,
  `def:c3_centered_overlap_factors_residual`,
  `thm:c3_centered_overlap_factorization_geometric`,
  `thm:ground_space_gram_is_unit_of_injective`, `thm:inverse_gram_limiting_resolvent`,
  `thm:left_finite_gram_cancellation`, `thm:tail_spectator_pseudoinverse_bound`,
  `thm:left_spectator_pseudoinverse_bound`, `def:c3_correction_sandwiches`,
  `thm:c3_correction_factorizations`, and `thm:c3_correction_bounds`.
  Retained the surviving neighboring entries (`thm:limiting_metric_inverse_virtual_adjoints`,
  `thm:boundary_fiberwise_map_sub`, `thm:primitive_whole_increment_defect_decay`). Formatted
  with `scripts/latexindent -l blueprint/latexindent.yaml -w -s` and verified byte-for-byte
  with `scripts/check_latexindent_formatting.sh --one` (0 dangling `\uses`/`\ref`/`\eqref`
  across all of `blueprint/src/`).
- Updated `docs/paper-gaps/cpgsv21_martingale_overlap.tex` to remove all 40 retired `\leanid`
  citations from the algebraic C3-telescope prototype and record its retirement onto the live
  FNW projector-defect route (`FNWProjectorDefect` → `FNWGeometricDefect` → `C3Threshold`),
  while keeping `MPSTensor.boundaryFiberwiseMap_sub` and all 147 surviving `\leanid` citations
  verified.
- Updated `docs/tactic_patterns.md` (entry for `left finite-Gram cancellation in spectator
  coordinates`) to record retirement of `leftFiniteGramCancellation_eq_groundSpaceMapES_adjoint`
  with `C3CorrectionBounds.lean`.

## Why No `@[deprecated]` Aliases Were Retained

TNLean does not promise a stable public Lean API and does not retain otherwise dead declarations
solely as deprecated compatibility aliases (`AGENTS.md`, `docs/project_conventions.md`). None of
the 48 retired public declarations had live callers outside the five deleted files and the
generated `BoundaryMap.lean` aggregator.

## Verification

- Isolated symlink-overlay compilation in `/tmp/wt-t14b-olean` (excluding all 5 deleted
  `.olean`s) with `-DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true
  -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3 -DwarningAsError=true`:
  `TNLean/MPS/ParentHamiltonian/BoundaryMap.lean` and `TNLean/MPS/ParentHamiltonian.lean`
  both compiled cleanly with exit 0.
- All 7 repo policy checks passed:
  - `python3 scripts/generate_import_aggregators.py --check` (337 aggregators, 3,582 modules)
  - `python3 scripts/check_small_lean_modules.py --base-ref origin/main` (35/35, none above ceiling)
  - `python3 scripts/check_oversized_lean_files.py` (0 violations across 3,927 `.lean` files)
  - `python3 scripts/check_import_layers.py --base-ref origin/main` (0 violations)
  - `python3 scripts/check_pass_through_declarations.py --base-ref origin/main` (0 violations)
  - `python3 scripts/paper_gap_leanid_sync.py --root .` (0 missing `\leanid` in
    `cpgsv21_martingale_overlap.tex`, 147/147 verified; `test_paper_gap_leanid_sync.py` passed)
  - `python3 scripts/blueprint_lean_sync.py --root . --report-duplicate-tags` (0 `ch13_`
    missing declarations, 0 TNLean missing declarations, 0 duplicate tags;
    `test_blueprint_lean_sync.py` passed)
- `CHECK_TMPDIR=/tmp bash scripts/check_latexindent_formatting.sh --one
  blueprint/src/chapter/ch13_parent_hamiltonian_spectral_gap_martingale.tex`: exit 0.
