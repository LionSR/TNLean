# QICLean `#1419` Upstreaming and `ReductionFamily` / `FusionData` Unification Audit (2026-12-02)

This audit note records every public TNLean declaration removed, renamed, or relocated (without
deprecated compatibility aliases, per `docs/project_conventions.md`) in this PR when:

1. Unifying `MPOTensor.GroupFamily.ReductionFamily` onto `MPOTensor.GroupFamily.FusionData` and
   deduplicating `ReductionFamily.smul` onto `FusionData.rescale` (closes `#11185`).
2. Bumping QICLean to `QICLean@66c722100a6908b85555b5c7f8304d989d7a5a27` (which includes
   `QICLean#1415` and `QICLean#1419`) and deleting the 4 upstreamed `TNLean/Algebra/` modules
   (18 public declarations).

All non-`Archive` Lean call sites, blueprint `\lean{...}` tags, paper-gap `\leanid{...}`
citations, `docs/glossary.md`, and `docs/formalization/toric-code-boundary-gibbs.md` entries
have been updated accordingly.

> **Note on `QICLean#1415` and TNLean `#11191`:** The bump to
> `QICLean@66c722100a6908b85555b5c7f8304d989d7a5a27` pulls in `QICLean#1415`
> (`19d60064ed6b243844eccb4e223e2f3a16496068`), which generalizes `isOrthogonalProjection_posSemidef`
> (along with `IsOrthogonalProjection.isStarProjection`, `IsStarProjection.isOrthogonalProjection`,
> and `IsOrthogonalProjection.one_sub`) in `QICLean/Algebra/Hermitian/OrthogonalProjection.lean` to
> arbitrary `{n : Type*} [Fintype n]`. However, TNLean `#11191` targets a private lemma in
> `TNLean/MPS/MPDO/BNTSectors/UncompressedSupportedBond.lean`, which is introduced by the still-open
> PR `#11187` and does not yet exist on `main`. Consequently, no TNLean declaration is deleted for
> `#11191` in this PR, and `#11191` remains open until `#11187` lands.

## 1. `ReductionFamily` / `FusionData` Unification (`#11185`)

### `TNLean/MPS/MPU/Representation/ReductionCommonBlocking.lean` (`MPOTensor.GroupFamily`)

| Removed or renamed declaration | Replacement |
|---|---|
| `ReductionFamily` | `FusionData` (`TNLean/MPS/FundamentalTheorem/OperatorGroup/Associator.lean`) |
| `ReductionFamily.V` | `FusionData.V` (`Associator.lean`) |
| `ReductionFamily.W` | `FusionData.W` (`Associator.lean`) |
| `ReductionFamily.isReduction` | `FusionData.isReduction` (`Associator.lean`) |
| `IsRepresentation.nonempty_reductionFamily` | `IsRepresentation.nonempty_fusionData` |
| `ReductionFamily.nilpotencyLength` | `FusionData.nilpotencyLength` |
| `ReductionFamily.HasExteriorBufferLength` | `FusionData.HasExteriorBufferLength` |
| `ReductionFamily.isReductionExteriorBufferLength_nilpotencyLength` | `FusionData.isReductionExteriorBufferLength_nilpotencyLength` |
| `ReductionFamily.hasExteriorBufferLength_of_le` | `FusionData.hasExteriorBufferLength_of_le` |
| `ReductionFamily.block` | `FusionData.block` |
| `ReductionFamily.block_hasExteriorBufferLength_one` | `FusionData.block_hasExteriorBufferLength_one` |
| `ReductionFamily.commonBufferLength` | `FusionData.commonBufferLength` |
| `ReductionFamily.commonBufferLength_pos` | `FusionData.commonBufferLength_pos` |
| `ReductionFamily.nilpotencyLength_le_commonBufferLength_add_one` | `FusionData.nilpotencyLength_le_commonBufferLength_add_one` |
| `ReductionFamily.block_commonBufferLength_hasExteriorBufferLength_one` | `FusionData.block_commonBufferLength_hasExteriorBufferLength_one` |
| `IsRepresentation.exists_block_reductionFamily_one` | `IsRepresentation.exists_block_fusionData_one` |
| `ReductionFamily.smul` | `FusionData.rescale` (relocated to `Associator.lean`, generalized to `{α : Type*} [Fintype α]`) |
| `ReductionFamily.hasExteriorBufferLength_smul` | `FusionData.hasExteriorBufferLength_rescale` |
| `ReductionFamily.block_smul` | `FusionData.block_rescale` |

### `TNLean/MPS/MPU/Representation/ActionStabilizerClassification.lean` (`MPOTensor.GroupFamily`)

| Removed or changed declaration | Replacement |
|---|---|
| `ReductionFamily.toFusionData` | Deleted (no longer needed after unifying onto `FusionData`) |
| `FusionData.toReductionFamily` | Deleted (no longer needed after unifying onto `FusionData`) |
| `FusionData.block` (forwarding definition) | Direct `FusionData.block` in `ReductionCommonBlocking.lean` |
| `FusionData.interior` (moved) | `FusionData.interior` in `ReductionCommonBlocking.lean` |
| `FusionData.hasExteriorBufferLength_rescale` (`Fin d` specialization) | General `FusionData.hasExteriorBufferLength_rescale` in `ReductionCommonBlocking.lean` for arbitrary `{α : Type*} [Fintype α]` |
| `jointCommonBufferLength`, `jointCommonBufferLength_pos` | Parameter updated from `(rf : F.ReductionFamily)` to `(fd : FusionData F)` |

### `TNLean/MPS/FundamentalTheorem/OperatorGroup/PermutedBlocksGauge.lean` → `Associator.lean`

| Relocated declaration | Destination and generalization |
|---|---|
| `FusionData.rescale` | Moved to `Associator.lean`, generalized from `{d : ℕ} {F : GroupFamily G (Fin d)}` to `{α : Type*} [Fintype α] {F : GroupFamily G α}` |
| `FusionData.isDressedProportional_rescale` | Moved to `Associator.lean`, generalized to `{α : Type*} [Fintype α]` |
| `FusionData.relativeScalar_rescale` | Moved to `Associator.lean`, generalized to `{α : Type*} [Fintype α]` |
| `FusionData.omega_rescale` | Moved to `Associator.lean`, generalized to `{α : Type*} [Fintype α]` |

## 2. Binary Spin Parity (`TNLean/Algebra/BinarySpinParity.lean`, QICLean `#1419`)

Deleted `TNLean/Algebra/BinarySpinParity.lean` (7 public declarations plus 1 private lemma) in
favor of `QICLean/ManyBody/Sites/BinarySpinParity.lean` (`namespace ManyBody`; upstreamed in
`QICLean#1419` at `QICLean@66c722100a6908b85555b5c7f8304d989d7a5a27`). Migrated caller
`TNLean/PEPS/Examples/ToricCode/IsingBoundaryInteraction.lean`, blueprint chapter
`blueprint/src/chapter/ch24_peps_two_cell_ising_logarithm.tex`
(`def:peps_ising_spin_parity_sum`, `lem:peps_ising_spin_parity_support`,
`def:peps_even_ising_orbit_expectation`, `lem:peps_even_ising_orbit_support`), and
`docs/formalization/toric-code-boundary-gibbs.md`.

| Removed TNLean declaration | Deleted TNLean module | Upstream QICLean replacement | QICLean module |
|---|---|---|---|
| `TNLean.BinarySpin.isingSpinSign` | `TNLean/Algebra/BinarySpinParity.lean` | `ManyBody.isingSpinSign` | `QICLean/ManyBody/Sites/BinarySpinParity.lean` |
| `TNLean.BinarySpin.spinParitySum` | `TNLean/Algebra/BinarySpinParity.lean` | `ManyBody.spinParitySum` | `QICLean/ManyBody/Sites/BinarySpinParity.lean` |
| `TNLean.BinarySpin.spinParitySum_eq_zero_of_dependsOn` | `TNLean/Algebra/BinarySpinParity.lean` | `ManyBody.spinParitySum_eq_zero_of_dependsOn` | `QICLean/ManyBody/Sites/BinarySpinParity.lean` |
| `TNLean.BinarySpin.spinParitySum_sum_eq_zero_of_dependsOn` | `TNLean/Algebra/BinarySpinParity.lean` | `ManyBody.spinParitySum_sum_eq_zero_of_dependsOn` | `QICLean/ManyBody/Sites/BinarySpinParity.lean` |
| `TNLean.BinarySpin.evenOrbitExpectation` | `TNLean/Algebra/BinarySpinParity.lean` | `ManyBody.evenOrbitExpectation` | `QICLean/ManyBody/Sites/BinarySpinParity.lean` |
| `TNLean.BinarySpin.dependsOn_evenOrbitExpectation` | `TNLean/Algebra/BinarySpinParity.lean` | `ManyBody.dependsOn_evenOrbitExpectation` | `QICLean/ManyBody/Sites/BinarySpinParity.lean` |
| `TNLean.BinarySpin.evenOrbitExpectation_sum` | `TNLean/Algebra/BinarySpinParity.lean` | `ManyBody.evenOrbitExpectation_sum` | `QICLean/ManyBody/Sites/BinarySpinParity.lean` |

## 3. Two-Marker Middle Factors and Cardinality (`TNLean/Algebra/TwoMarkerMiddleFactors.lean`, `TNLean/Algebra/TwoMarkerMiddleIndexCardinality.lean`, QICLean `#1419`)

Deleted `TNLean/Algebra/TwoMarkerMiddleFactors.lean` (7 public declarations) and
`TNLean/Algebra/TwoMarkerMiddleIndexCardinality.lean` (1 public declaration) in favor of
`QICLean/Algebra/Word/TwoMarkerMiddleWords.lean` (`namespace WordMultiplicity`) and
`QICLean/Algebra/OperatorSchmidt/TwoMarkerMiddleFactors.lean` (`namespace Matrix`), upstreamed in
`QICLean#1419` at `QICLean@66c722100a6908b85555b5c7f8304d989d7a5a27`. Migrated callers
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/RegionalFactors/SelectedMiddleData.lean`,
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/RegionalFactors/SelectedCoefficientDecomposition.lean`,
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/MPO/SelectedMiddleMPOFamily.lean`,
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/MPO/CommonMiddleMPOFamily.lean`, and
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/MPO/TwoWindowPolynomialMPOFamily.lean`, plus blueprint
chapters `blueprint/src/chapter/ch35_two_marker_middle_factors.tex` and
`blueprint/src/chapter/ch35_two_marker_middle_index_cardinality.tex`.

| Removed TNLean declaration | Deleted TNLean module | Upstream QICLean replacement | QICLean module |
|---|---|---|---|
| `TNLean.MPS.AreaLaw.TwoMarkerMiddleIndex` | `TNLean/Algebra/TwoMarkerMiddleFactors.lean` | `WordMultiplicity.TwoMarkerMiddleIndex` | `QICLean/Algebra/Word/TwoMarkerMiddleWords.lean` |
| `TNLean.MPS.AreaLaw.twoMarkerMiddleFactor` | `TNLean/Algebra/TwoMarkerMiddleFactors.lean` | `WordMultiplicity.twoMarkerMiddleFactor` | `QICLean/Algebra/Word/TwoMarkerMiddleWords.lean` |
| `TNLean.MPS.AreaLaw.twoMarkerCoefficient` | `TNLean/Algebra/TwoMarkerMiddleFactors.lean` | `WordMultiplicity.twoMarkerCoefficient` | `QICLean/Algebra/Word/TwoMarkerMiddleWords.lean` |
| `TNLean.MPS.AreaLaw.card_twoMarkerMiddleIndex_square_le` | `TNLean/Algebra/TwoMarkerMiddleFactors.lean` | `WordMultiplicity.card_twoMarkerMiddleIndex_square_le` | `QICLean/Algebra/Word/TwoMarkerMiddleWords.lean` |
| `TNLean.MPS.AreaLaw.operatorBlock_sum` | `TNLean/Algebra/TwoMarkerMiddleFactors.lean` | `Matrix.operatorBlock_sum` | `QICLean/Algebra/OperatorSchmidt/TwoMarkerMiddleFactors.lean` |
| `TNLean.MPS.AreaLaw.operatorBlock_kronecker_eq_smul` | `TNLean/Algebra/TwoMarkerMiddleFactors.lean` | `Matrix.operatorBlock_kronecker_eq_smul` | `QICLean/Algebra/OperatorSchmidt/TwoMarkerMiddleFactors.lean` |
| `TNLean.MPS.AreaLaw.exists_sum_twoMarkerCoefficient_decomposition` | `TNLean/Algebra/TwoMarkerMiddleFactors.lean` | `Matrix.exists_sum_twoMarkerCoefficient_decomposition` | `QICLean/Algebra/OperatorSchmidt/TwoMarkerMiddleFactors.lean` |
| `TNLean.MPS.AreaLaw.card_twoMarkerMiddleIndex_two_binomial_le` | `TNLean/Algebra/TwoMarkerMiddleIndexCardinality.lean` | `WordMultiplicity.card_twoMarkerMiddleIndex_two_binomial_le` | `QICLean/Algebra/Word/TwoMarkerMiddleWords.lean` |

## 4. Two-Window Polynomial Recovery (`TNLean/Algebra/TwoWindowPolynomialRecovery.lean`, QICLean `#1419`)

Deleted `TNLean/Algebra/TwoWindowPolynomialRecovery.lean` (3 public declarations) in favor of
`QICLean/Algebra/Word/TwoWindowPolynomialRecovery.lean` (`namespace WordMultiplicity`; upstreamed
in `QICLean#1419` at `QICLean@66c722100a6908b85555b5c7f8304d989d7a5a27`). Migrated callers
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/MPO/TwoWindowPolynomialMPOFamily.lean` and
`TNLean/MPS/AreaLaw/Spectral/TwoWindowPolynomialRank.lean`, plus blueprint chapter
`blueprint/src/chapter/ch35_two_window_polynomial_recovery.tex`.

| Removed TNLean declaration | Deleted TNLean module | Upstream QICLean replacement | QICLean module |
|---|---|---|---|
| `TNLean.MPS.AreaLaw.crossingFrequencyIndex` | `TNLean/Algebra/TwoWindowPolynomialRecovery.lean` | `WordMultiplicity.crossingFrequencyIndex` | `QICLean/Algebra/Word/TwoWindowPolynomialRecovery.lean` |
| `TNLean.MPS.AreaLaw.frequency_bin_eq_weighted_slice` | `TNLean/Algebra/TwoWindowPolynomialRecovery.lean` | `WordMultiplicity.frequency_bin_eq_weighted_slice` | `QICLean/Algebra/Word/TwoWindowPolynomialRecovery.lean` |
| `TNLean.MPS.AreaLaw.exists_global_two_window_polynomial_recovery` | `TNLean/Algebra/TwoWindowPolynomialRecovery.lean` | `WordMultiplicity.exists_global_two_window_polynomial_recovery` | `QICLean/Algebra/Word/TwoWindowPolynomialRecovery.lean` |
