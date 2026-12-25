# Repeated statements in the two-dimensional area law, bond products and thermal networks

This note lists the public declarations removed in #11487 and what replaces them. In every case
the removed conclusion is an instance of, or a consequence of, the replacement; no hypothesis was
added. The names of the hypothesis lists introduced there are in `docs/glossary.md`.

## Scanner of the two-dimensional area law

| Removed | Replacement |
|---------|-------------|
| `eventually_bad_history_probability_le` | `bad_history_probability_le_of_threshold_le`, valid from the explicit `badHistoryThreshold` on |
| `eventually_regionEntropy_positiveDepthPrefix_le` | `regionEntropy_positiveDepthPrefix_le_of_truncationEntropyThreshold_le`, valid from the explicit `truncationEntropyThreshold` on |
| `exists_statusMarginal_cutLogBudget_le_log` | `statusMarginal_cutLogBudget_le_log` at the explicit `statusMarginalBudgetConstant` |
| `finalSharp_source_error_le_of_finalSharpErrorThreshold_le` | `finalSharp_error_le_of_finalSharpErrorThreshold_le` with `finalSharp_traceDistance_power` |
| `exists_actualScan_suppliedPrevector_rough_lower` | `exists_actualScan_suppliedPrevector_rough_lower_of_weight` at the weight `4 / K` |
| `terminalPartition_statusMarginalMoments` | `CollarScan.ForallStatusMarginal.terminalPartition` |
| `initialRegion_frontier_small_closedBall_iff_active_radial` | `initialRegion_frontier_near_mark_iff_active_radial`, on the larger open ball |

## Bond products and counting on graphs

| Removed | Replacement |
|---------|-------------|
| `graphBoundaryBondMatrix F` | `graphBoundaryBondFamilyMatrix (fun _ ↦ F)` |
| `graphExteriorBondCoefficient F` | `graphExteriorBondFamilyCoefficient (fun _ ↦ F)` |
| `regionOperatorBlock_graphNumberedBondMatrix` | `regionOperatorBlock_graphNumberedBondFamilyMatrix` at a constant family |
| `sum_boundaryRestriction_translations_eq_card` | `sum_boundaryRestriction_filtered_translations_eq_card` for the full group |
| `sum_regionBoundary_translations_eq_card` | `sum_regionBoundary_filtered_translations_eq_card` for the full group |
