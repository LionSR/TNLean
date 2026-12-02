# QICLean `#1411` & `#1412` Upstreaming and Deduplication Cleanup Audit (2026-12-02)

This audit note records every public TNLean declaration removed or renamed (without compatibility
aliases, per `docs/project_conventions.md`) in this PR when migrating TNLean onto the upstreamed
QICLean modules at `QICLean@5a9f90c28f5c500f878df6760eb308b2af8d3371` (QICLean `#1411` and `#1412`,
closing TNLean `#11178`) and retiring the superseded finite-range sector-weight matching declarations
(closing TNLean `#11176`). (The earlier QICLean `#1408` / AKLT `#11162` deduplication was already
merged separately via `#11177`.) All non-`Archive` Lean call sites, blueprint `\lean{...}` tags,
and paper-gap notes have been updated accordingly.

## 1. Restricted Scalar Gauges (`TNLean/Algebra/RestrictedScalarGauge.lean`, QICLean `#1411`)

Deleted `TNLean/Algebra/RestrictedScalarGauge.lean` (22 public named declarations plus the 8 unnamed
`One`/`Mul`/`Inv`/`Group` instances on `RestrictedFusionGauge` and `RestrictedScalarGauge`) in favor
of `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` (which drops the `TNLean.Algebra.`
namespace prefix). Blueprint entries in `blueprint/src/chapter/ch29_mpu_cocycles_permuted_blocks.tex`
(`def:mpug_restricted_scalar_gauge`, `thm:mpug_restricted_scalar_gauge_action`) were updated
accordingly.

| Removed TNLean declaration | Deleted TNLean module | Upstream QICLean replacement | QICLean module |
|---|---|---|---|
| `TNLean.Algebra.ScalarCocycle.IsInverseNormalized` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `ScalarCocycle.IsInverseNormalized` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.ScalarCocycle.isInverseNormalized_one` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `ScalarCocycle.isInverseNormalized_one` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.ScalarCocycle.IsInverseNormalized.mul` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `ScalarCocycle.IsInverseNormalized.mul` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.ScalarCocycle.IsInverseNormalized.inv` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `ScalarCocycle.IsInverseNormalized.inv` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedFusionGauge` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedFusionGauge` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedFusionGauge.one` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedFusionGauge.one` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedFusionGauge.mul` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedFusionGauge.mul` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedFusionGauge.inv` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedFusionGauge.inv` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedFusionGauge.d₂₃_one_mul` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedFusionGauge.d₂₃_one_mul` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedFusionGauge.isNormalized₃_d₂₃_mul` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedFusionGauge.isNormalized₃_d₂₃_mul` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedFusionGauge.isMulCocycle₃_d₂₃_mul` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedFusionGauge.isMulCocycle₃_d₂₃_mul` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedFusionGauge.d₂₃_mul_mul` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedFusionGauge.d₂₃_mul_mul` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedFusionGauge.d₂₃_inv_mul` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedFusionGauge.d₂₃_inv_mul` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedScalarGauge` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedScalarGauge` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedScalarGauge.one` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedScalarGauge.one` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedScalarGauge.mul` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedScalarGauge.mul` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedScalarGauge.inv` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedScalarGauge.inv` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedScalarGauge.gauge_one` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedScalarGauge.gauge_one` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedScalarGauge.isNormalized₂_gauge` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedScalarGauge.isNormalized₂_gauge` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedScalarGauge.d₂₃_gauge` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedScalarGauge.d₂₃_gauge` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedScalarGauge.gauge_mul` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedScalarGauge.gauge_mul` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |
| `TNLean.Algebra.RestrictedScalarGauge.gauge_inv` | `TNLean/Algebra/RestrictedScalarGauge.lean` | `RestrictedScalarGauge.gauge_inv` | `QICLean/Algebra/Cohomology/RestrictedScalarGauge.lean` |

## 2. Fixed-Point-Free Involution Signs (`TNLean/Algebra/FixedPointFreeInvolutionSign.lean`, QICLean `#1411`)

Deleted `TNLean/Algebra/FixedPointFreeInvolutionSign.lean` (7 public declarations plus 3 private
lemmas) in favor of `QICLean/Algebra/Combinatorics/FixedPointFreeInvolutionSign.lean` (which drops
the `TNLean.Algebra.` namespace prefix). Blueprint entries in
`blueprint/src/chapter/ch29_mpu_cocycles_l_symbol_classification.tex`
(`def:mpug_anomalous_involution_sign`, `thm:mpug_anomalous_involution_sign_iff`) were updated
accordingly.

| Removed TNLean declaration | Deleted TNLean module | Upstream QICLean replacement | QICLean module |
|---|---|---|---|
| `TNLean.Algebra.IsComplexUnitSign` | `TNLean/Algebra/FixedPointFreeInvolutionSign.lean` | `IsComplexUnitSign` | `QICLean/Algebra/Combinatorics/FixedPointFreeInvolutionSign.lean` |
| `TNLean.Algebra.HasAnomalousInvolutionSign` | `TNLean/Algebra/FixedPointFreeInvolutionSign.lean` | `HasAnomalousInvolutionSign` | `QICLean/Algebra/Combinatorics/FixedPointFreeInvolutionSign.lean` |
| `TNLean.Algebra.hasAnomalousInvolutionSign_of_fixedPointFree` | `TNLean/Algebra/FixedPointFreeInvolutionSign.lean` | `hasAnomalousInvolutionSign_of_fixedPointFree` | `QICLean/Algebra/Combinatorics/FixedPointFreeInvolutionSign.lean` |
| `TNLean.Algebra.not_hasAnomalousInvolutionSign_of_fixedPoint` | `TNLean/Algebra/FixedPointFreeInvolutionSign.lean` | `not_hasAnomalousInvolutionSign_of_fixedPoint` | `QICLean/Algebra/Combinatorics/FixedPointFreeInvolutionSign.lean` |
| `TNLean.Algebra.hasAnomalousInvolutionSign_iff_fixedPointFree` | `TNLean/Algebra/FixedPointFreeInvolutionSign.lean` | `hasAnomalousInvolutionSign_iff_fixedPointFree` | `QICLean/Algebra/Combinatorics/FixedPointFreeInvolutionSign.lean` |
| `TNLean.Algebra.involutive_smul_of_mul_self_eq_one` | `TNLean/Algebra/FixedPointFreeInvolutionSign.lean` | `involutive_smul_of_mul_self_eq_one` | `QICLean/Algebra/Combinatorics/FixedPointFreeInvolutionSign.lean` |
| `TNLean.Algebra.hasAnomalousInvolutionSign_smul_iff` | `TNLean/Algebra/FixedPointFreeInvolutionSign.lean` | `hasAnomalousInvolutionSign_smul_iff` | `QICLean/Algebra/Combinatorics/FixedPointFreeInvolutionSign.lean` |

## 3. Protocol Density Error (`TNLean/Algebra/ProtocolDensityError.lean`, QICLean `#1411`)

Deleted `TNLean/Algebra/ProtocolDensityError.lean` (6 public theorems plus 1 private lemma) in
favor of `QICLean/Channel/PartialTrace/ProtocolDensityError.lean` (`namespace Matrix`; upstreamed
in QICLean `#1411`). Callers in `TNLean/MPS/AreaLaw/SweepPreparation/ProtocolSweepMiddle.lean` and
`TNLean/PEPS/Approximation/Protocol/DyadicProtocol.lean`, blueprint entries in
`blueprint/src/chapter/ch24_peps_ket_column.tex` (`lem:peps_protocol_telescoping`,
`thm:peps_protocol_density`, `thm:peps_protocol_retained_norm`), and the footnote in
`docs/paper-gaps/polypeps_product_reference_column.tex` were updated accordingly. In addition,
`Matrix.protocol_norm_and_trace_deficit_le` drops three unused hypotheses (`hC_hole`, `hr₀`,
and `hΞ`) compared to the removed TNLean version.

| Removed TNLean declaration | Deleted TNLean module | Upstream QICLean replacement | QICLean module |
|---|---|---|---|
| `TNLean.norm_trajectory_sub_reference_le` | `TNLean/Algebra/ProtocolDensityError.lean` | `Matrix.norm_trajectory_sub_reference_le` | `QICLean/Channel/PartialTrace/ProtocolDensityError.lean` |
| `TNLean.norm_trajectory_le` | `TNLean/Algebra/ProtocolDensityError.lean` | `Matrix.norm_trajectory_le` | `QICLean/Channel/PartialTrace/ProtocolDensityError.lean` |
| `TNLean.norm_protocol_sub_reference_le` | `TNLean/Algebra/ProtocolDensityError.lean` | `Matrix.norm_protocol_sub_reference_le` | `QICLean/Channel/PartialTrace/ProtocolDensityError.lean` |
| `TNLean.rectangularTraceNorm_protocol_density_sub_le` | `TNLean/Algebra/ProtocolDensityError.lean` | `Matrix.rectangularTraceNorm_protocol_density_sub_le` | `QICLean/Channel/PartialTrace/ProtocolDensityError.lean` |
| `TNLean.protocol_norm_and_trace_deficit_le` | `TNLean/Algebra/ProtocolDensityError.lean` | `Matrix.protocol_norm_and_trace_deficit_le` (drops unused `hC_hole`, `hr₀`, `hΞ`) | `QICLean/Channel/PartialTrace/ProtocolDensityError.lean` |
| `TNLean.rectangularTraceNorm_compressed_density_sub_le` | `TNLean/Algebra/ProtocolDensityError.lean` | `Matrix.rectangularTraceNorm_compressed_density_sub_le` | `QICLean/Channel/PartialTrace/ProtocolDensityError.lean` |

## 4. Endpoint Embedding Matrix (`TNLean/Algebra/EndpointEmbeddingMatrix.lean` & `SemiRegularBondSparseAction.lean`, QICLean `#1411`)

Deleted `TNLean/Algebra/EndpointEmbeddingMatrix.lean` (5 public declarations) and the duplicate
public adjoint-action lemma `TNLean.PEPS.endpointEmbeddingMatrix_conjTranspose_mulVec` in
`TNLean/PEPS/Injectivity/Multiplicity/SemiRegularBondSparseAction.lean` (plus the private lemma
`endpointEmbedding_equiv_mulVec` in
`TNLean/PEPS/Examples/QuantumDouble/QuantumDoubleGlobalRenormalization.lean`) in favor of
`QICLean/Algebra/Unitary/MatrixCoordinateInclusion.lean` (`namespace Matrix`; extended in QICLean
`#1411`). All 10 PEPS Lean callers were migrated to `Matrix.coordinateInclusion` and its QICLean
laws (including `Matrix.conjTranspose_coordinateInclusion_equiv` and
`Matrix.coordinateInclusion_equiv_mulVec`), and
`TNLean.PEPS.physicalProductMatrix_endpointEmbeddingMatrix` in
`TNLean/PEPS/Injectivity/Multiplicity/SemiRegularBondProductIsometry.lean` was renamed to
`TNLean.PEPS.physicalProductMatrix_coordinateInclusion`. Blueprint entries in
`blueprint/src/chapter/ch24_peps_semiregular_bond_support.tex`
(`lem:peps_matching_sector_bond_inclusion`, which delegates `Matrix.coordinateInclusion` and
`Matrix.coordinateInclusion_isometry` via `\uses{def:spt_coordinate_inclusions}` in
`ch12_symmetry_spt.tex` to avoid duplicate blueprint tags),
`blueprint/src/chapter/ch24_peps_semiregular_parent_support.tex`
(`thm:peps_parent_support_sparse_action`), and
`blueprint/src/chapter/ch24_peps_graph_open_semiregular_support.tex`
(`thm:peps_open_sector_coordinate_support`) were updated accordingly.

| Removed TNLean declaration | Source / deleted TNLean module | Upstream QICLean replacement | QICLean module |
|---|---|---|---|
| `TNLean.PEPS.endpointEmbeddingMatrix` | `TNLean/Algebra/EndpointEmbeddingMatrix.lean` | `Matrix.coordinateInclusion` | `QICLean/Algebra/Unitary/MatrixCoordinateInclusion.lean` |
| `TNLean.PEPS.endpointEmbeddingMatrix_isIsometry` | `TNLean/Algebra/EndpointEmbeddingMatrix.lean` | `Matrix.coordinateInclusion_isometry` | `QICLean/Algebra/Unitary/MatrixCoordinateInclusion.lean` |
| `TNLean.PEPS.endpointEmbeddingMatrix_mulVec_image` | `TNLean/Algebra/EndpointEmbeddingMatrix.lean` | `Matrix.coordinateInclusion_mulVec_image` | `QICLean/Algebra/Unitary/MatrixCoordinateInclusion.lean` |
| `TNLean.PEPS.endpointEmbeddingMatrix_mulVec_eq_zero_of_notMem_range` | `TNLean/Algebra/EndpointEmbeddingMatrix.lean` | `Matrix.coordinateInclusion_mulVec_eq_zero_of_notMem_range` | `QICLean/Algebra/Unitary/MatrixCoordinateInclusion.lean` |
| `TNLean.PEPS.mem_range_endpointEmbeddingMatrix_iff` | `TNLean/Algebra/EndpointEmbeddingMatrix.lean` | `Matrix.mem_range_coordinateInclusion_iff` | `QICLean/Algebra/Unitary/MatrixCoordinateInclusion.lean` |
| `TNLean.PEPS.endpointEmbeddingMatrix_conjTranspose_mulVec` | `TNLean/PEPS/Injectivity/Multiplicity/SemiRegularBondSparseAction.lean` | `Matrix.conjTranspose_coordinateInclusion_mulVec` | `QICLean/Algebra/Unitary/MatrixCoordinateInclusion.lean` |

Renamed TNLean declaration (no compatibility alias retained):

| Old TNLean declaration | New TNLean declaration | Module |
|---|---|---|
| `TNLean.PEPS.physicalProductMatrix_endpointEmbeddingMatrix` | `TNLean.PEPS.physicalProductMatrix_coordinateInclusion` | `TNLean/PEPS/Injectivity/Multiplicity/SemiRegularBondProductIsometry.lean` |

## 5. Operator-Schmidt Rank Lower Bound (`TruncationRankCounterexample.lean`, QICLean `#1412`, closes `#11178`)

Deleted the local complex-only copy `TNLean.MPS.AreaLaw.card_le_operatorSchmidtRank_of_linearIndependent`
from `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/TruncationRankCounterexample.lean` in
favor of the arbitrary-field theorem `Matrix.card_le_operatorSchmidtRank_of_linearIndependent` in
`QICLean/Algebra/OperatorSchmidt/Basic.lean` (upstreamed in QICLean `#1412`). The call site in
`TNLean.MPS.AreaLaw.operatorSchmidtRank_physicalFrustrationFreeTruncation_ffRankCounterexample` and
the blueprint entry `lem:physical_ff_rank_linear_independent_lower` in
`blueprint/src/chapter/ch35_physical_ff_rank.tex` were updated accordingly.

| Removed TNLean declaration | Source TNLean module | Upstream QICLean replacement | QICLean module |
|---|---|---|---|
| `TNLean.MPS.AreaLaw.card_le_operatorSchmidtRank_of_linearIndependent` | `TNLean/MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/TruncationRankCounterexample.lean` | `Matrix.card_le_operatorSchmidtRank_of_linearIndependent` (generalized to `[Field R]`) | `QICLean/Algebra/OperatorSchmidt/Basic.lean` |

## 6. Finite-Range Sector-Weight Matching Declarations (`NormalizedPowerSumComparison.lean`, closes `#11176`)

Deleted the 4 superseded public declarations in `section FiniteRangePowerSum` (along with its 3
private lemmas) from `TNLean/MPS/FundamentalTheorem/SectorBNT/NormalizedPowerSumComparison.lean`
in favor of the tail power-sum matching declarations in `TNLean/MPS/FundamentalTheorem/Sectors/`.
The corresponding blueprint entries in `blueprint/src/chapter/ch10_bnt_sector_canonical_form.tex`
and references in `docs/paper-gaps/cpsv16_cf_normalization_and_proportional_comparison.tex` were
updated accordingly.

| Removed TNLean declaration | Source TNLean module | Replacement TNLean declaration | Target TNLean module |
|---|---|---|---|
| `MPSTensor.matched_sector_weight_equiv_of_finite_range` | `TNLean/MPS/FundamentalTheorem/SectorBNT/NormalizedPowerSumComparison.lean` | `MPSTensor.matched_sector_weight_equiv` | `TNLean/MPS/FundamentalTheorem/Sectors/WeightEquiv.lean` |
| `MPSTensor.matched_sector_weight_equiv_of_shifted_finite_range` | `TNLean/MPS/FundamentalTheorem/SectorBNT/NormalizedPowerSumComparison.lean` | `MPSTensor.matched_sector_weight_equiv` | `TNLean/MPS/FundamentalTheorem/Sectors/WeightEquiv.lean` |
| `MPSTensor.SectorBNTCopyWeightMatching.of_finite_range_coeff_identity` | `TNLean/MPS/FundamentalTheorem/SectorBNT/NormalizedPowerSumComparison.lean` | `MPSTensor.SectorBNTCopyWeightMatching.of_coeff_identity` | `TNLean/MPS/FundamentalTheorem/Sectors/Fundamental.lean` |
| `MPSTensor.SectorBNTCopyWeightMatching.of_shifted_finite_range_coeff_identity` | `TNLean/MPS/FundamentalTheorem/SectorBNT/NormalizedPowerSumComparison.lean` | `MPSTensor.SectorBNTCopyWeightMatching.of_coeff_identity` | `TNLean/MPS/FundamentalTheorem/Sectors/Fundamental.lean` |
