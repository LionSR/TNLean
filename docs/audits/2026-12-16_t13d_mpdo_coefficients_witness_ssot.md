# Audit: Wave T-13d — Retire Pre-`BNTAlgebraTensorClause` Abstract Witness Layer and Unused `NormalizedMPOProportionality`

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/MPDO/Coefficients/`, `TNLean/MPS/MPDO/Entropy/`

## Summary

Wave T-13d retires the dead pre-`BNTAlgebraTensorClause` abstract blocked-basis comparison and
existential-witness stack (`BNTTheoremWitness.lean`, the dead `BNTLabelTheoremData` section of
`BNTTheoremData.lean`, and the dead `BNTBlockedBasis{LabelAssignment,CoefficientComparison}`
sections of `BNTCoefficients.lean`), folds the surviving `BNTAlgebraClause` structure and its
sole lemma (`idempotent_coefficient_form_ofChi`) directly into `BNTCoefficients.lean` so no new
small module (≤ 2 public declarations) is created, and deletes the unused leaf module
`TNLean/MPS/MPDO/Entropy/NormalizedMPOProportionality.lean`.

The tensor-attached `BNTAlgebraTensorClause` (`BNTAlgebraTensorClause.lean`) and
`BNTFusionTensorClauseFromRFP` (`Fusion/BNTFusionTensorClauseFromRFP.lean`) stack remains the
faithful single source of truth for Theorem 4.14(ii) of arXiv:1606.00608.

## Deleted Lean Modules (3 files, 1,362 LOC)

1. `TNLean/MPS/MPDO/Coefficients/BNTTheoremWitness.lean` (688L) — 0 non-aggregator Lean callers.
2. `TNLean/MPS/MPDO/Coefficients/BNTTheoremData.lean` (571L) — lines 85–571 (`BNTLabelTheoremData`
   + 35 forwarding defs/lemmas) had 0 callers outside `BNTTheoremWitness.lean`; lines 32–83
   (`BNTAlgebraClause` + `BNTAlgebraClause.idempotent_coefficient_form_ofChi`) were folded
   verbatim into `TNLean/MPS/MPDO/Coefficients/BNTCoefficients.lean` to prevent creating a
   2-declaration small module.
3. `TNLean/MPS/MPDO/Entropy/NormalizedMPOProportionality.lean` (103L) — 0 non-aggregator Lean
   callers; `CyclicActiveAdjacentCoefficientExtraction.lean` already carries the 12-line
   private `reducedBlockState_eq_of_mpo_eq_smul` helper used by
   `selectedFixedProduct_reducedBlockState_eq_changePhysicalBasis`.

## Relocated Surviving Declarations (2 moved cleanly, identical Lean names)

- `MPOTensor.BNTAlgebraClause` and `MPOTensor.BNTAlgebraClause.idempotent_coefficient_form_ofChi`
  moved from `TNLean/MPS/MPDO/Coefficients/BNTTheoremData.lean` into
  `TNLean/MPS/MPDO/Coefficients/BNTCoefficients.lean` (trimmed + folded net: 732L → 444L).

## Retired Dead Declarations (no `@[deprecated]` aliases)

Per TNLean's no-alias policy (`AGENTS.md`, `docs/project_conventions.md`), all dead abstract
witness and unused proportionality declarations were removed without deprecated aliases:

- **Blocked-basis comparison primitives** (`BNTCoefficients.lean`, −360L gross):
  `BNTBlockedBasisLabelAssignment`, `BNTBlockedBasisLabelAssignment.blockedLabel`,
  `BNTBlockedBasisCoefficientComparison`, `sourceLabel`, `targetLabel`, `blocked_coeff_eq`,
  `blockedLabel`, `blocked_coeff_eq_trace_pow`, `blocked_coeff_eq_ofChi_trace_pow`,
  `pulledBlockedChiFamily`, `pulledBlockedChiFamily_toDiagonal_of_pos`,
  `pulledBlockedChiFamily_toDiagonal_posEntries`, `pulledBlockedChi_tracePowerCoeff_of_pos`,
  `pulledBlockedChi_dim_of_pos`, `pulledBlockedChi_trace_matrix_pow_of_pos`,
  `blocked_coeff_eq_pulledBlockedChi_trace_pow`, `toPositiveBlockedStructureChiTracePowerForm`.
- **Abstract theorem-data bundle** (`BNTTheoremData.lean`):
  `BNTLabelTheoremData` and its 35 forwarding defs/lemmas (`positiveChi`, `ofChi`,
  `same_length_product_form`, `idempotent_coefficient_form`, `positive_chi_pos_entries`,
  `positive_chi_trace_power`, `labelAssignment`, `sourceLabel`, `targetLabel`,
  `coeff_eq_trace_pow`, `coeff_eq_ofChi_coeff`, `same_length_product_form_ofChi`,
  `same_length_product_eq_sum_ofChi`, `idempotent_coefficient_form_ofChi`,
  `idempotent_eq_sum_ofChi`, `chi_entry_pos`, `same_length_product_eq_sum`,
  `idempotent_eq_sum`, `blocked_coeff_eq`, `blockedComparison_ofChi`,
  `blocked_coeff_eq_ofChi`, `same_length_product_eq_sum_chi_trace_pow`,
  `idempotent_eq_sum_chi_trace`, `blocked_coeff_eq_trace_pow`,
  `toPositiveBlockedStructureChiTracePowerForm`, `positiveBlockedChi`,
  `positiveBlockedChi_toDiagonal_of_pos`, `positiveBlockedChi_tracePowerCoeff_of_pos`,
  `positiveBlockedChi_dim_of_pos`, `positiveBlockedChi_trace_matrix_pow_of_pos`,
  `positiveBlockedChi_tracePower`, `positiveBlockedChi_posEntries`,
  `positiveBlockedChi_entry_pos`, `blocked_coeff_eq_positiveBlockedChi_trace_pow`).
- **Abstract existential witness layer** (`BNTTheoremWitness.lean`):
  `BNTLabelTheoremWitness`, `HasBNTLabelTheoremWitness`, and all 43 forwarding defs/lemmas
  (including `HasBNTLabelTheoremWitness.exists_source_chi_trace_equations`,
  `positive_blocked_chi_witness`, `exists_blocked_chi_trace_power_form`, and
  `exists_blocked_coeff_eq_trace_pow`).
- **Unused proportionality transport lemmas** (`NormalizedMPOProportionality.lean`):
  `MPOTensor.normalizedMPO_eq_of_nonzeroProportionalMPV₂_at`,
  `MPOTensor.reducedBlockState_eq_of_nonzeroProportionalMPV₂_at`,
  `MPTensor.EventuallyNonzeroProportionalMPV₂.eventually_normalizedMPO_eq`,
  `MPTensor.EventuallyNonzeroProportionalMPV₂.eventually_reducedBlockState_eq`.

*(Retained intact: `BNTLabel{Coefficient,Operator,TraceScalar}Family`,
`PositiveBNTLabelChiTracePowerForm`, `BNTAlgebraClause`, and `RFP/AlgebraStructure.lean`'s
`BlockedStructureChiFamily`, which is live in `Examples/Dimer/RescalingStableChiUniformity.lean`.)*

## Caller, Aggregator, Blueprint & Paper-Gap Updates

- Updated the 3 direct Lean importers of `BNTTheoremData` to import `BNTCoefficients`:
  - `TNLean/MPS/MPDO/Coefficients/BNTAlgebraTensorClause.lean`
  - `TNLean/MPS/MPDO/Coefficients/BNTMultiplicityNormalization.lean`
  - `TNLean/MPS/MPDO/Fusion/BNTFusionIsometries.lean`
- Regenerated `TNLean/MPS/MPDO/Coefficients.lean` and `TNLean/MPS/MPDO/Entropy.lean` via
  `python3 scripts/generate_import_aggregators.py`.
- Blueprint updates (all formatted with `scripts/latexindent -l blueprint/latexindent.yaml` and
  verified with `check_latexindent_formatting.sh --one`, 0 dangling `\uses`/`\ref`/`\eqref`/`\input`,
  0 missing TNLean declaration tags, 0 duplicate tags):
  - Deleted `blueprint/src/chapter/ch21_mpdo_rfp_bnt_witnesses.tex` (196L) and removed its
    `\input` from `blueprint/src/chapter/ch21_mpdo_rfp_algebra_structure.tex`.
  - Updated `blueprint/src/chapter/ch21_mpdo_rfp_algebraic_chapter.tex` to reference the live
    `def:mpdo_bnt_algebra_tensor_clause` and `thm:mpdo_bnt_multiplicity_trace_normalization`.
  - Trimmed the retired `BNTLabelTheoremData` entries (`def:mpdo_bnt_label_theorem_data`,
    `thm:mpdo_bnt_label_theorem_data_source_formulas`,
    `thm:mpdo_bnt_label_theorem_data_to_positive_blocked_chi_trace_power_form`,
    `cor:mpdo_bnt_label_theorem_data_blocked_coeff_eq_positive_blocked_chi_trace_pow`) from
    `blueprint/src/chapter/ch21_mpdo_rfp_bnt_theorem_data_idempotence_comparison.tex`.
  - Trimmed the retired `BNTBlockedBasis*` entries
    (`def:mpdo_bnt_blocked_basis_label_assignment`,
    `def:mpdo_bnt_blocked_basis_coefficient_comparison`,
    `lem:mpdo_bnt_blocked_basis_coefficient_eq_trace_pow`,
    `thm:mpdo_bnt_blocked_basis_to_positive_blocked_chi_trace_power_form`) from
    `blueprint/src/chapter/ch21_mpdo_rfp_bnt_coefficients_definitions.tex`.
  - Trimmed the 4 retired `NormalizedMPOProportionality` entries
    (`thm:mpdo_finite_chain_normalized_proportionality`,
    `thm:mpdo_finite_chain_reduced_proportionality`,
    `thm:mpdo_eventual_normalized_proportionality`,
    `thm:mpdo_eventual_reduced_proportionality`) and the dead `\uses` reference from
    `blueprint/src/chapter/ch21_mpdo_rfp_commuting_form_cyclic_active_markov.tex`.
- Updated `docs/paper-gaps/cpgsv17_blocked_chi_uniformity.tex` inside
  `\section{BNT-label coefficient objects}` to retire the dead `BNTBlockedBasis*`,
  `BNTLabelTheoremData`, and `BNTLabelTheoremWitness`/`HasBNTLabelTheoremWitness` `\leanid`
  inventories while leaving `\section{Length-independent zipper specialization}` untouched
  (0 missing `\leanid`s across all 66 remaining citations).

## Verification

- Isolated overlay Lean compilation (`-DautoImplicit=false -DrelaxedAutoImplicit=false
  -Dpp.unicode.fun=true -Dweak.linter.mathlibStandardSet=true -DmaxSynthPendingDepth=3
  -DwarningAsError=true`) succeeded with 0 errors and 0 warnings across all modified modules,
  direct callers, and aggregators (`BNTCoefficients`, `BNTAlgebraTensorClause`,
  `BNTMultiplicityNormalization`, `BNTAssociativity`, `LengthIndependentCoefficients`,
  `VerticalTransportCoefficientCovariance`, `Coefficients`, `Entropy`, `MPDO`,
  `BNTFusionIsometries`, `BNTFusionCoisometries`, `BNTFusionTensorClause`, plus
  `BNTCoefficientRescaling` with 0 errors; each file 1.77s–4.80s).
- Repo policy checks all pass:
  - `python3 scripts/generate_import_aggregators.py --check`
  - `python3 scripts/check_small_lean_modules.py --base-ref origin/main` (unchanged: 35/35)
  - `python3 scripts/check_oversized_lean_files.py` (0 files > 1000L; `BNTCoefficients.lean` = 444L)
  - `python3 scripts/check_import_layers.py --base-ref origin/main` (0 violations)
  - `python3 scripts/check_pass_through_declarations.py --base-ref origin/main` (0 violations)
  - `python3 scripts/paper_gap_leanid_sync.py` (0 missing `\leanid`s in `cpgsv17_blocked_chi_uniformity.tex`)
  - `python3 scripts/blueprint_lean_sync.py --root . --ci --report-duplicate-tags` (0 TNLean-namespaced / `ch21_` / duplicate-tag issues)
