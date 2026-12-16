# Audit: Wave T-12a7 — Simple-Module Flag Generalization and GSNNCH Orthogonal Sector SSOT

**Date:** 2026-12-16
**Scope:** `TNLean/MPS/FundamentalTheorem/WordModule/Flag.lean`, `TNLean/MPS/FundamentalTheorem/Compression/AdmissibleBlock.lean`, `TNLean/MPS/FundamentalTheorem/Arbitrary/FlagExistence.lean`, `TNLean/MPS/FundamentalTheorem/PhysicalSupport/GSNNCHOrthogonalSectors.lean`, `TNLean/MPS/MPDO/CommutingForm/GSNNCHSectorRescaling.lean`, `TNLean/MPS/MPDO/BNTSectors/{OrthogonalSectorAreaLaw,BNTSectorCommutingFamily,UncompressedSupportedBond}.lean`, `blueprint/src/chapter/ch21_mpdo_rfp_gsnnch_definitions.tex`, `docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`

## Summary

1. **Simple-module flag and trace-vanishing SSOT (`WordModule/Flag` ↔ `Arbitrary/FlagExistence` and `Compression/AdmissibleBlock`):**
   Generalized the base case (`finset_eq_empty_of_isSimpleModule_of_forall_sum_trace_evalWord_eq_zero`) and inductive flag construction (`exists_flagData_of_isSimpleModule`) in `TNLean/MPS/FundamentalTheorem/WordModule/Flag.lean` to any finite family of blocks whose word modules are simple with nontrivial letter actions, plus shared `exists_ofWord_smul_ne_zero_of_exists_ne_zero`. All existing public theorems (`exists_flagData`, `finset_eq_empty_of_forall_sum_trace_evalWord_eq_zero`, `exists_flagData_of_isIrreducibleAction`, `eq_empty_of_isIrreducibleAction_of_forall_sum_trace_evalWord_eq_zero`) retain their exact signatures and become short corollaries.
2. **Orthogonal commuting sector family SSOT (`PhysicalSupport/GSNNCHOrthogonalSectors`):**
   Unified `MPOTensor.OrthogonalCommutingSectorFamily` and `MPOTensor.ProportionalOrthogonalCommutingSectorFamily` into the single structure `MPOTensor.OrthogonalCommutingSectorFamily` with positive proportional `realizes_mpo` (matching `MPOTensor.CommutingForm`). Rescaling each sector bond by `scale ^ (N : ℝ)⁻¹` in `toGSNNCHData` (and `coefficient * scale` in `toCoefficientRescaledGSNNCHData`) lifts all GSNNCH and SAL results directly to the unified structure without any exact-to-proportional bridge.

## Retired Duplicate Declarations (no `@[deprecated]` aliases)

Per TNLean's no-alias policy (`CLAUDE.md`, `docs/project_conventions.md`), the superseded parallel proportional structure, its exact-to-proportional conversion, and its duplicate methods were retired without deprecated aliases:

- `MPOTensor.ProportionalOrthogonalCommutingSectorFamily` → unified into `MPOTensor.OrthogonalCommutingSectorFamily`
- `MPOTensor.OrthogonalCommutingSectorFamily.toProportional` → unnecessary after unification
- `MPOTensor.ProportionalOrthogonalCommutingSectorFamily.mpo_posSemidef_of_two_le` → `MPOTensor.OrthogonalCommutingSectorFamily.mpo_posSemidef_of_two_le`
- `MPOTensor.ProportionalOrthogonalCommutingSectorFamily.isMPDO_of_mpo_one_pos` → `MPOTensor.OrthogonalCommutingSectorFamily.isMPDO_of_mpo_one_pos`
- `MPOTensor.ProportionalOrthogonalCommutingSectorFamily.firstSiteMatrix_mul_normalizedMPO` → `MPOTensor.OrthogonalCommutingSectorFamily.firstSiteMatrix_mul_normalizedMPO`
- `MPOTensor.ProportionalOrthogonalCommutingSectorFamily.firstSiteMatrix_mul_reducedBlockState` → unified with `MPOTensor.OrthogonalCommutingSectorFamily.firstSiteMatrix_mul_reducedBlockState`
