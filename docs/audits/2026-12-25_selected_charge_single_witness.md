# One selected-charge statement for the rough and the sharp comparisons

`TNLean/PEPS/AreaLaw/CollarEntropy/` proved the selection of a charge round twice: once for the
rough comparison at arbitrary scanner exponents, and once for the sharp comparison at the final
exponents. Both constructed the same truncated ground vector, typical set and label sequence, and
both applied the same selection theorem on the same interval. The sharp statement is now a
consequence of the rough one: the marginal moments of the supplied truncated vector and the smallness
of the round weight are added to the point already selected. The scanner of Proposition 9.2, the
final-scale information bound and the box exponent bootstrap are unchanged as statements.

Names are in `TNLean.PEPS.AreaLaw.Scan.CollarScan` unless a longer name is given.

| Removed | Replacement |
|---------|-------------|
| `HasSourceRoughReplicaWitness`, `SourceLabelMassAndDim`, `HasSharpSourceWitness`, `HasTruncatedTargetWitness` | `HasSourceReplicaWitness`, which contains the projected mass and the label-dimension rate and does not mention the size of `K` |
| `HasFullTruncatedTargetWindow` | written out in `TargetTypicalWindowAt`, its one remaining use |
| `targetSharpMomentThreshold`, `TargetSharpMomentsAt`, `truncated_target_sharp_moments_explicit` | `suppliedTarget_statusMarginal_moment_bounds` with `ScannerExponents.mul_a_sqrt_budget_le_of_momentRadiusThreshold_le` |
| `HasSharpReplicaRemainders`, `SourceSelectedSharpComparisonAt`, `sourceTarget_selected_actualCharge_sharp_comparison_explicit`, `sourceSelectedSharpThreshold` | `SourceSelectedSharpEnergyAt`, `sourceTarget_selected_actualCharge_sharp_energy_explicit` |
| `ForallSourceSelectedDensityScan`, `SourceSelectedDensityPoints`, `exists_sourceTarget_selected_actualCharge_source_density` | `SourceSelectedDensityEnergyAt`, `exists_sourceTarget_selected_actualCharge_source_density_energy` |
| `exists_suppliedTarget_statusMarginal_moment_bounds`, `exists_suppliedTarget_actualCharge_norm_bounds` | the same names without `exists_`, at the constant `statusMarginalBudgetConstant q R Cr` |
| `ScannerExponents.a_le_moment_radius_of_momentRadiusThreshold_le` | `sharpSmallness_le_moment_radius` |
| `sourceRoundedInformationThreshold`, `sourceTarget_finalScale_mutualInformation_of_rounded_scales_explicit` | `sourceTarget_finalScale_mutualInformation_explicit` with `finalScanner_admissibility_of_threshold_le`, applied in the template theorem |

The tail power `P` of the sharp selection and of the final-scale information bound entered only their
size thresholds; it is now `1`, the value used by the template theorem.

`SourceRoughDensityEnergyAt` assumes `1 ≤ K` and `SourceRoughComparisonAt` assumes `8 ≤ K`, instead of
deriving `8 ≤ K` from a larger size threshold; `SourceSelectedDensityEnergyAt` and the scanner
derive it from the rounded scales. `SourceSelectedSharpEnergyAt` no longer states the bound of the
energy defect by the cap, which only its own proof used.
