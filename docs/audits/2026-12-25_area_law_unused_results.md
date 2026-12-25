# Unused results in the area-law and approximation chapters

The following results of Chapter 24 were used by no other result, in Lean or in the blueprint, and
are not statements of the cited manuscripts. Their blueprint entries are removed. Where the Lean
theorem belongs to this repository it is removed too; the declarations of QICLean remain there.

Removed from this repository:

| Declaration | Remark |
|-------------|--------|
| `TNLean.PEPS.AreaLaw.Geometry.cellFanRun_all_equal` | the run of a fan of one color; five private lemmas on the perimeter of the fan served only it |
| `TNLean.PEPS.AreaLaw.Scan.CollarScan.source_actualScan_suppliedPrevector_endpoint_budget_of_threshold_le` | the selection theorem applies `eventually_actualScan_suppliedPrevector_endpoint_budget` directly |
| `TNLean.PEPS.AreaLaw.exists_regionEntropy_safe_rect_le_rpow` | restates `exists_boxEntropy_le_rpow` (Proposition 3.3) through `regionEntropy_le_boxEntropy`; the form for real clearance is `exists_regionEntropy_safe_rect_le_boxError` |
| `TNLean.Network.card_distributedLinkParties` | restates `card_gateLinkParties` |
| `TNLean.Network.DistributedOperatorContraction.card_alphabet_le`, `QuantumCircuit.Party.SourceCircuit.card_alphabet_source_density_le` | the density alphabets are bounded by `card_alphabet_source_density_le_of_power_bounds`, from the exact dimensions |
| `QuantumCircuit.Party.GateMapConstruction.exists_uniform_exact_message_sampled_network` | the case of exact expansions of `exists_uniform_message_sampled_network` |
| `TNLean.PEPS.AreaLaw.Scan.continuityCost_le_of_continuityCostThreshold_le` | the case of coefficient one; its proof is now part of `continuityCost_le_of_fixed_coefficient_of_threshold_le`, its only use |

Blueprint entries removed for declarations of QICLean: the weight-four rough remainder limit, the
quadratic volume of the compact collar, the two reductions from birth-target and neighborhood
information to boundary entropy, the clipping of a unit segment, the accuracy of approximate
original gates at a real power, the counts of source endpoints, corrected parties and touching
gates with their definitions, the retained norm of the protocol, the absolute continuity of the
logarithmic patch minimum (its Lipschitz bound stays), and the regional coordinate isometries.

## Conditional and existential forms of Lemmas 11.3–11.5

Lemmas 11.3, 11.4 and 11.5 of the area-law manuscript were each stated several times: as a
proposition asserting that suitable constants exist, as an implication from the preceding lemma, and
with explicit constants and thresholds. The explicit theorems are stronger, and only they are used in
the proof of the area law. The other forms are removed; all names are in
`TNLean.PEPS.AreaLaw.Geometry`.

| Removed | Theorem that remains |
|---------|----------------------|
| `InitialIsolatedStarsStatement`, `initialIsolatedStarsStatement_holds` | `initialRepairStage_hasIsolatedStars` |
| `exists_repairMetricHypotheses` | `repairMetricHypotheses_of_le` |
| `UniformRepairInductionStatement`, `uniformRepairInductionStatement_of_initialIsolatedStars`, `uniformRepairInductionStatement_holds`, `isUniformRepairInduction_of_repairMetricHypotheses` | `isUniformRepairInduction_of_le` |
| `exists_repairBirth_separation` | `repairBirth_separation` |
| `exists_isInitialBirthSeparated` | `isInitialBirthSeparated_birthTemplateSeparationConstant` |
| `isRepairBirthSeparated_of_isUniformRepairInduction`, `exists_threshold_isRepairBirthSeparated_of_uniformRepairInductionStatement` | `isRepairBirthSeparated_of_le` |
| `exists_threshold_birthSeparation`, `exists_threshold_birthSeparation_of_uniformRepairInductionStatement`, `exists_threshold_birthSeparation_of_initialIsolatedStars`, `IsBirthSeparationConstant` and its four theorems | `birthSeparated_of_le` |
| `IsIsolatedStar.mono`, `RepairStage.HasIsolatedStars.mono`, `IsInitialBirthSeparated.mono`, `IsRepairBirthSeparated.mono` | none; they served only the forms above |

The constant `twoFamilyDecompositionConstant` no longer takes the separation constant as an argument.

## Restatements

| Removed | Theorem that remains |
|---------|----------------------|
| `TNLean.PEPS.Approximation.sublinearCollarBoundAt_closed` | `TNLean.PEPS.AreaLaw.sublinearCollarBound_real_explicit`, of which it is the case of template constant 24 |
| `TNLean.PEPS.AreaLaw.Geometry.exists_nat_eq_repairHalfSide` | `TNLean.PEPS.AreaLaw.Geometry.exists_natPow_repairHalfSide`, now under the weaker hypothesis `1 ≤ repairHalfSide S` |
