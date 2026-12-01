# Mathlib Group-Cohomology Migration Audit (2026-12-01)

Records every TNLean declaration removed or renamed (without compatibility aliases, per `docs/project_conventions.md`) during the migration of third group cohomology ($H^3(G, \mathbb{C}^\times)$), permutation-coefficient $L$-symbols, and all TNLean MPO/MPU/MPS/PEPS consumers onto Mathlib's `groupCohomology` API pinned at QICLean `8b584aa6c0c27eac62f104c87a76d8c6d6ab85f6` (`LionSR/QICLean#1357`, `LionSR/QICLean#1359`).

Closes TNLean `#8319`, `#8320`, `#8321`, and tracker `#8315`.

## Upstream QICLean Replacements (`QICLean#1357`, `QICLean#1359`)

All legacy QICLean degree-3 / $L$-symbol / generalized-cocycle types and bridges (`ScalarThreeCochain`, `ScalarThreeCocycleGroupCohomology`, `LSymbol`, `ActionTensorGauge`, `GeneralizedThreeCochain`, `GeneralizedFourCochain`) were removed in `QICLean#1359` and replaced directly by:

- 3-cochains `ω : G × G × G → ℂˣ`, `groupCohomology.IsMulCocycle₃ ω`, `groupCohomology.IsMulCoboundary₃ ω`, `groupCohomology.H3π (Rep.ofMulDistribMulAction G ℂˣ)`, `ScalarCohomology.IsNormalized₃`, `ScalarCohomology.cyclicInvariant`, `ScalarCohomology.cyclicCocycle`, `ScalarCohomology.cyclicTwoCocycle`, `ScalarCohomology.kleinCocycle`, `ScalarCohomology.kleinCocycleFamily`.
- Permutation-coefficient cochains `F : G × G → PermutationCochains.representation G X ℂˣ`, `PermutationCochains.oneCochainEquiv`, `PermutationCochains.twoCochainEquiv`, `PermutationCochains.constCochain`, `groupCohomology.d₁₂`, `groupCohomology.d₂₃`, `PermutationCochains.IsNormalized₂`, `PermutationCochains.IsBlockIndependent`.

## TNLean Declaration Removals and Replacements

All non-`Archive` call sites, blueprint `\lean{...}` tags (34,990 compiled declarations), paper-gap `\leanid{...}` citations, and `docs/glossary.md` entries (4,823 compiled declarations) have been migrated.

### `TNLean/Algebra/RestrictedScalarGauge.lean` (`TNLean.Algebra`)
| Removed declaration | Replacement |
|---|---|
| `ActionTensorGauge.isNormalized_one` | Deleted (`ActionTensorGauge` removed; `0 : G → PermutationCochains.representation G X ℂˣ` satisfies `action 1 = 0` by `rfl`) |
| `ActionTensorGauge.IsNormalized.mul` | Deleted (sum of additive 1-cochains with `action 1 = 0` via `add_zero`) |
| `ActionTensorGauge.IsNormalized.inv` | Deleted (negation of additive 1-cochain with `action 1 = 0` via `neg_zero`) |
| `RestrictedFusionGauge.fusionGauge_one` | `RestrictedFusionGauge.d₂₃_one_mul` |
| `RestrictedFusionGauge.isNormalized_fusionGauge` | `RestrictedFusionGauge.isNormalized₃_d₂₃_mul` |
| `RestrictedFusionGauge.isCocycle_fusionGauge` | `RestrictedFusionGauge.isMulCocycle₃_d₂₃_mul` |
| `RestrictedFusionGauge.fusionGauge_mul` | `RestrictedFusionGauge.d₂₃_mul_mul` |
| `RestrictedFusionGauge.fusionGauge_inv` | `RestrictedFusionGauge.d₂₃_inv_mul` |
| `RestrictedScalarGauge.isNormalized_gauge` | `RestrictedScalarGauge.isNormalized₂_gauge` |
| `RestrictedScalarGauge.isCompatible_gauge` | `RestrictedScalarGauge.d₂₃_gauge` |

### `TNLean/MPS/FundamentalTheorem/OperatorGroup/` (`MPOTensor.GroupFamily`)
| File | Removed declaration | Replacement |
|---|---|---|
| `Associator.lean` | `FusionData.isCocycle_omega` | `FusionData.isMulCocycle₃_omega` |
| `Associator.lean` | `FusionData.isCocycle_omega_of_isRepresentation` | `FusionData.isMulCocycle₃_omega_of_isRepresentation` |
| `Associator.lean` | `FusionData.omega_eq_fusionGauge` | `FusionData.omega_eq_d₂₃_mul` |
| `Associator.lean` | `FusionData.omega_cohomologousTo` | `FusionData.isMulCoboundary₃_omega_div` |
| `AssociatorCohomology.lean` | `FusionData.anomalyClass_omega_eq` | `FusionData.H3π_omega_eq` |
| `AssociatorCohomology.lean` | `FusionData.anomalyClass_omega` | `FusionData.H3π_omega` |
| `AssociatorCohomology.lean` | `FusionData.isTrivialGaugeClass_omega_iff` | `FusionData.isMulCoboundary₃_omega_iff` |
| `AnomalyObstruction.lean` | `ActionData.isCompatible_lSymbol` | `ActionData.d₂₃_lSymbol` |
| `AnomalyObstruction.lean` | `IsNormalRepresentation.isTrivialGaugeClass_omega_of_invariant` | `IsNormalRepresentation.isMulCoboundary₃_omega_of_invariant` |
| `AnomalyObstruction.lean` | `IsNormalRepresentation.not_exists_invariant_of_not_isTrivialGaugeClass` | `IsNormalRepresentation.not_exists_invariant_of_not_isMulCoboundary₃` |
| `PermutedBlocks.lean` | `BlockActionData.isCompatible_lSymbol` | `BlockActionData.d₂₃_lSymbol` |
| `PermutedBlocks.lean` | `IsNormalRepresentation.isTrivialGaugeClass_comap_omega_of_fixed` | `IsNormalRepresentation.isMulCoboundary₃_comap_omega_of_fixed` |

### `TNLean/MPS/MPDO/`, `TNLean/MPS/MPU/`, `TNLean/MPS/Symmetry/MPOSymmetry/`, `TNLean/PEPS/`
| File | Removed declaration | Replacement |
|---|---|---|
| `MPDO/MPOAction/BoundaryGroupSpecialization.lean` | `MPOTensor.exists_lSymbol_isCompatible_of_group` | `MPOTensor.exists_d₂₃_eq_constCochain_of_group` |
| `MPDO/MPOAction/BoundaryGroupSpecialization.lean` | `MPOTensor.isTrivialGaugeClass_of_group_of_forall_smul_eq` | `MPOTensor.isMulCoboundary₃_of_group_of_forall_smul_eq` |
| `MPU/Representation/DaggerFusionScalars.lean` | `MPOTensor.GroupFamily.FusionData.omega_eq_fusionGauge_daggerZeta` | `MPOTensor.GroupFamily.FusionData.omega_eq_d₂₃_mul_daggerZeta` |
| `MPU/Representation/GroupCocycleMPO/ArbitraryBoundaryCosetMPS.lean` | `MPOTensor.GroupCocycle.exists_isCompatible_lSymbol_quotient` | `MPOTensor.GroupCocycle.exists_d₂₃_eq_constCochain_quotient` |
| `MPU/Representation/GroupCocycleMPO/ArbitraryBoundaryCosetMPS.lean` | `MPOTensor.GroupCocycle.exists_cosetMPS_of_isTrivialGaugeClass_comap` | `MPOTensor.GroupCocycle.exists_cosetMPS_of_isMulCoboundary₃_comap` |
| `MPU/Representation/GroupCocycleMPO/ArbitraryBoundaryCosetDistinctness.lean` | `MPOTensor.GroupCocycle.isCompatible_separatingLSymbol` | `MPOTensor.GroupCocycle.d₂₃_separatingLSymbol` |
| `MPU/Representation/GroupCocycleMPO/ArbitraryBoundaryCosetDistinctness.lean` | `MPOTensor.GroupCocycle.exists_distinct_cosetMPS_of_isTrivialGaugeClass_comap` | `MPOTensor.GroupCocycle.exists_distinct_cosetMPS_of_isMulCoboundary₃_comap` |
| `Symmetry/MPOSymmetry/Anomaly/PermutedBlocksGauge.lean` | `MPOTensor.GroupFamily.BlockActionData.exists_rescale_omega_eq_one_lSymbol_eq_one` | `MPOTensor.GroupFamily.BlockActionData.exists_rescale_omega_eq_one_lSymbol_eq_zero` |
| `Symmetry/MPOSymmetry/Anomaly/TimeReversalAnomaly.lean` | `MPOTensor.GroupFamily.FusionData.omega_cohomologousTo_star_of_timeReversal` | `MPOTensor.GroupFamily.FusionData.isMulCoboundary₃_omega_div_star_of_timeReversal` |
| `Symmetry/MPOSymmetry/Anomaly/TimeReversalAnomaly.lean` | `MPOTensor.GroupFamily.FusionData.exists_real_cohomologousTo_omega_of_timeReversal` | `MPOTensor.GroupFamily.FusionData.exists_isMulCoboundary₃_div_omega_star_eq_self_of_timeReversal` |
| `Symmetry/MPOSymmetry/Fusion/ClosedFusion.lean` | `MPOTensor.GroupFamily.FusionData.isTrivialGaugeClass_omega_of_closed_fusion` | `MPOTensor.GroupFamily.FusionData.isMulCoboundary₃_omega_of_closed_fusion` |
| `PEPS/Examples/CZX/CZXBoundaryAnomaly.lean` | `TNLean.PEPS.not_isTrivialGaugeClass_omega_czxBoundaryFamily` | `TNLean.PEPS.not_isMulCoboundary₃_omega_czxBoundaryFamily` |

### `TNLean/MPS/Examples/`
| File | Removed declaration | Replacement |
|---|---|---|
| `CZX/CZXAnomalyClass.lean` | `CZXCompression.not_isTrivialGaugeClass_omega_czx` | `CZXCompression.not_isMulCoboundary₃_omega_czx` |
| `CZX/Gauging/CZXPermutedBlocks.lean` | `MPOTensor.CZX.not_isTrivialGaugeClass_omega` | `MPOTensor.CZX.not_isMulCoboundary₃_omega` |
| `CZX/Gauging/CZXPermutedBlocks.lean` | `MPOTensor.CZX.blockActionData_isCompatible` | `MPOTensor.CZX.blockActionData_d₂₃_lSymbol` |
| `ControlledZ/ControlledZGauging.lean` | `ControlledZGauging.isTrivialGaugeClass_omega_czFamily` | `ControlledZGauging.isMulCoboundary₃_omega_czFamily` |
| `GHZCluster/GHZClusterLSymbol.lean` | `MPSTensor.z4z2LSymbol_isCompatible` | `MPSTensor.z4z2LSymbol_mem_cocycles₂` |
| `GHZCluster/GHZClusterLSymbol.lean` | `MPSTensor.z4z2LSymbol_isNormalized` | `MPSTensor.z4z2LSymbol_isNormalized₂` |
| `Z2Z2/KleinSymmetryAnomaly.lean` | `KleinSymmetry.not_isTrivialGaugeClass_omega_printedFamily` | `KleinSymmetry.not_isMulCoboundary₃_omega_printedFamily` |
| `Z2Z2/KleinSymmetryAnomaly.lean` | `KleinSymmetry.anomalyClass_omega_printedFamily_ne_zero` | `KleinSymmetry.H3π_omega_printedFamily_ne_zero` |
| `Z2Z2/KleinSymmetryAnomaly.lean` | `KleinSymmetry.omega_printedFamily_cohomologousTo` | `KleinSymmetry.H3π_omega_printedFamily_eq_kleinCocycleFamily` |
| `Z2Z2/KleinSymmetryAnomaly.lean` | `KleinSymmetry.diagonal_of_cohomologousTo_omega_printedFamily` | `KleinSymmetry.diagonal_of_isMulCoboundary₃_div_omega_printedFamily` |
| `Z2Z2/KleinSymmetryAnomaly.lean` | `KleinSymmetry.kleinH3Equiv_anomalyClass_omega_printedFamily` | `KleinSymmetry.kleinH3Equiv_H3π_omega_printedFamily` |
| `Z2Z2/Z2Z2AnomalyClass.lean` | `Z2Z2Condensation.omega_cohomologousTo_kleinCocycle` | `Z2Z2Condensation.H3π_omega_kleinFamily_eq_kleinCocycle` |
| `Z2Z2/Z2Z2AnomalyClass.lean` | `Z2Z2Condensation.not_isTrivialGaugeClass_omega_kleinFamily` | `Z2Z2Condensation.not_isMulCoboundary₃_omega_kleinFamily` |
| `Z2Z2/Z2Z2AnomalyClass.lean` | `Z2Z2Condensation.anomalyClass_omega_kleinFamily_ne_zero` | `Z2Z2Condensation.H3π_omega_kleinFamily_ne_zero` |
| `Z2Z2/Z2Z2BlockedAnomaly.lean` | `Z2Z2Condensation.omega_blockedFamily_cohomologousTo_kleinCocycle` | `Z2Z2Condensation.H3π_omega_blockedFamily_eq_kleinCocycle` |
| `Z2Z2/Z2Z2BlockedAnomaly.lean` | `Z2Z2Condensation.not_isTrivialGaugeClass_omega_blockedFamily` | `Z2Z2Condensation.not_isMulCoboundary₃_omega_blockedFamily` |
| `Z3/Z3AnomalyClass.lean` | `Z3Anomalous.not_isTrivialGaugeClass_omega_z3` | `Z3Anomalous.not_isMulCoboundary₃_omega_z3` |
| `Z3/Z3AnomalyDomainWall.lean` | `Z3Anomalous.not_cohomologousTo_cyclicCocycle_omega_z3` | `Z3Anomalous.H3π_omega_z3_ne_cyclicCocycle` |
| `Z3/Z3AnomalyDomainWall.lean` | `Z3Anomalous.cohomologousTo_cyclicCocycle_two_omega_z3` | `Z3Anomalous.H3π_omega_z3_eq_cyclicCocycle_two` |
| `Z3/Z3ClockAnomalyClass.lean` | `Z3Clock.isTrivialGaugeClass_omega_clockFamily` | `Z3Clock.isMulCoboundary₃_omega_clockFamily` |
