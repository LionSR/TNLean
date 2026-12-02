# QICLean `2b43b3ae` Pin-Bump & PEPS/QCcc Deduplication Audit (2026-12-02)

This audit note records the removal of seven public TNLean declarations from the deleted modules
`TNLean/PEPS/Approximation/Local/RankReduction.lean` and
`TNLean/PEPS/Approximation/Local/MarginalPurification.lean` in PR #11144 (closing #11118 and
#11132), in accordance with `docs/project_conventions.md`.

All non-`Archive` Lean call sites and all blueprint `\lean{...}` tags
(`blueprint/src/chapter/ch24_peps_ft_foundations.tex`, entries `lem:peps_local_rank_reduction`
and `thm:peps_purified_tile`) have been migrated to the upstream QICLean declarations at
`QICLean@2b43b3aeb6e512dce9b0939c2036da1d4511ec04` (upstreamed in QICLean #1397).

## Removed Public Declarations and QICLean Replacements (#11118)

| Removed TNLean declaration | Deleted TNLean module | Upstream QICLean replacement | QICLean module |
|---|---|---|---|
| `TNLean.PEPS.Approximation.finrank_selfAdjoint_matrix` | `TNLean/PEPS/Approximation/Local/RankReduction.lean` | `Matrix.finrank_selfAdjoint_matrix` | `QICLean/Channel/PSDConeAutomorphism/MeasurementRankReduction.lean` |
| `TNLean.PEPS.Approximation.exists_lower_rank_same_measurements` | `TNLean/PEPS/Approximation/Local/RankReduction.lean` | `Matrix.exists_lower_rank_same_measurements` | `QICLean/Channel/PSDConeAutomorphism/MeasurementRankReduction.lean` |
| `TNLean.PEPS.Approximation.exists_rank_sq_le_same_measurements` | `TNLean/PEPS/Approximation/Local/RankReduction.lean` | `Matrix.exists_rank_sq_le_same_measurements` | `QICLean/Channel/PSDConeAutomorphism/MeasurementRankReduction.lean` |
| `TNLean.PEPS.Approximation.regionMatrix_eq_on_subset` | `TNLean/PEPS/Approximation/Local/MarginalPurification.lean` | `ManyBody.regionMatrix_eq_on_subset` | `QICLean/ManyBody/Sites/RegisterPurification.lean` |
| `TNLean.PEPS.Approximation.regionMatrix_empty_eq_of_trace_eq` | `TNLean/PEPS/Approximation/Local/MarginalPurification.lean` | `ManyBody.regionMatrix_empty_eq_of_trace_eq` | `QICLean/ManyBody/Sites/RegisterPurification.lean` |
| `TNLean.PEPS.Approximation.exists_gram_on_register` | `TNLean/PEPS/Approximation/Local/MarginalPurification.lean` | `Matrix.exists_gram_on_register` | `QICLean/ManyBody/Sites/RegisterPurification.lean` |
| `TNLean.PEPS.Approximation.exists_unit_purification_on_register` | `TNLean/PEPS/Approximation/Local/MarginalPurification.lean` | `Matrix.exists_unit_purification_on_register` | `QICLean/ManyBody/Sites/RegisterPurification.lean` |

### Retained TNLean-Specific Wrapper & Private Helpers

- `TNLean.PEPS.Approximation.exists_lowRank_same_marginals` (the regional marginal specialization
  used by `TilePurification` and `SparsePurification`) was moved unchanged into
  `TNLean/PEPS/Approximation/Local/TilePurification.lean`.
- Private helpers `branchSiteOutcome`, `resetSeqCircuit`,
  `isSequentialSiteLOCC_resetSeqCircuit`, `kraus_singleSiteMeasureLayer_apply`, and
  `exists_outcome_kraus_resetSeqCircuit` in
  `TNLean/MPS/Preparation/Measurement/MPSQCccClassification.lean` were deleted in favor of
  QICLean's `QuantumCircuit.seqMeasureCircuit`,
  `QuantumCircuit.isSequentialSiteLOCC_seqMeasureCircuit`, and
  `QuantumCircuit.exists_outcome_kraus_seqMeasureCircuit` (#11132).
