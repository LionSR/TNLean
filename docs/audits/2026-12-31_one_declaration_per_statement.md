# One declaration per statement

The branch `refactor/one-proof-each` keeps one declaration for each statement or definition that
TNLean stated more than once, or that QICLean or Mathlib already states, and moves the uses to it.
QICLean is pinned at `b377c35bc`. The lists compare `origin/main` with the branch: 89 public
declarations are removed, 5 move to another namespace or library, and 79 private
declarations are removed.

## Removed public declarations

The last column is filled when the replacement does not have the same statement: `instance` means
that the removed declaration is a value or special case of the replacement, `inverse` that it is the
inverse of the replacement, `composed` that the replacement is applied twice, and `generalized` that
the replacement assumes less.

| Removed declaration | Replacement | Reason |
|---------------------|-------------|--------|
| `ManyBody.norm_heisenberg_commutator_swap` | `ManyBody.norm_commutator_heisenbergEvolution_neg` (QICLean) |  |
| `MPSTensor.SectorDecomposition.withBasis` | `MPSTensor.SectorDecomposition.replaceBasis` (TNLean) |  |
| `MPSTensor.akltGaugeMat` | `QuantumCircuit.quarterTwo` (QICLean) |  |
| `MPSTensor.akltSpinRotationY` | `MPSTensor.akltPhysP1` (TNLean) |  |
| `MPOTensor.CZX.gen` | `Multiplicative.zmodTwoGen` (TNLean) |  |
| `MPOTensor.czBond` | `Fin.twoProdEquiv` (TNLean) |  |
| `ControlledZGauging.czSign` | `Fin.bitSign` (TNLean) |  |
| `MPOTensor.RescalingStableLengthDependentRFP.hadamard2` | `Matrix.walshHadamard` (TNLean) |  |
| `MPOTensor.RescalingStableLengthDependentRFP.hadamard2_mul_self` | `Matrix.walshHadamard_mul_self` (TNLean) |  |
| `MPOTensor.RescalingStableLengthDependentRFP.hadamard2_mul_half_hadamard2` | `Matrix.walshHadamard_mul_half_smul_walshHadamard` (TNLean) |  |
| `MPOTensor.RescalingStableLengthDependentRFP.half_hadamard2_mul_hadamard2` | `Matrix.half_smul_walshHadamard_mul_walshHadamard` (TNLean) |  |
| `MPOTensor.RescalingStableLengthDependentRFP.bondEquiv` | `Fin.twoProdEquiv` (TNLean) |  |
| `FibonacciCompression.fibAdjacency` | `FibonacciCompression.fibFusionMatrix` (TNLean) |  |
| `MPSTensor.pauliX` | `SpinCover.pauli` (QICLean) | instance |
| `MPSTensor.pauliX_literal` | `SpinCover.pauli_zero` (QICLean) |  |
| `MPSTensor.pauliX_sq` | `PauliDissipation.pauli_sq` (QICLean) | instance |
| `MPSTensor.pauliZ` | `SpinCover.pauli` (QICLean) | instance |
| `MPSTensor.pauliZ_sq` | `PauliDissipation.pauli_sq` (QICLean) | instance |
| `MPSTensor.z2Label` | `Multiplicative.zmodTwoEquivFin` (TNLean) |  |
| `MPSTensor.isingZBlocks` | `MPSTensor.ghzSectorTensor` (TNLean) |  |
| `MPSTensor.z4z2GHZClusterPauliY` | `SpinCover.pauli` (QICLean) | instance |
| `MPOTensor.CPSVExample412Literal.fourCycleMiddleBits` | `Fin.twoProdEquiv` (TNLean) | inverse |
| `MPSTensor.kitaevTwist` | `QuantumCircuit.quarterTwo` (QICLean) |  |
| `MPSTensor.kitaevTwist_mul_self` | `QuantumCircuit.quarterTwo_mul_self` (TNLean) |  |
| `MPSTensor.kitaevSiteZ` | `Matrix.siteZ` (TNLean) |  |
| `MPOTensor.KatoDeformedRFPObstruction.pauliZ` | `SpinCover.pauli` (QICLean) | instance |
| `MPOTensor.TimeReversalExamples.pauliX` | `SpinCover.pauli` (QICLean) | instance |
| `MultiBlockExamples.Multiplicity.σx` | `SpinCover.pauli` (QICLean) | instance |
| `MultiBlockExamples.Multiplicity.mul_eq_one_entries` | `Matrix.mul_eq_one_entries_fin_two` (TNLean) |  |
| `MultiBlockExamples.Worked.toC` | `MPSTensor.complexOfInt` (TNLean) |  |
| `MultiBlockExamples.Worked.pxInt` | `MultiBlockExamples.Worked.permInt` (TNLean) |  |
| `ManyBody.onSitePerm` | `ManyBody.uniformSitePerm` (TNLean) |  |
| `MPSTensor.wRaising` | `Matrix.qubitLowering` (QICLean) |  |
| `MPSTensor.wRaising_mul_wRaising` | `Matrix.qubitLowering_mul_self` (QICLean) |  |
| `MPOTensor.shiftTwoSitePhysicalEquiv` | `MPOTensor.pairPairEquiv` (TNLean) |  |
| `MPOTensor.BellPairWeakHopf.unitTensor` | `MPSTensor.matrixUnitPhysicalTensor` (TNLean) |  |
| `KleinSymmetry.aHom` | `Multiplicative.zmodTwoInl` (TNLean) |  |
| `KleinSymmetry.pairDeltaOneInt` | `CZXCompression.identityIntTensor` (TNLean) |  |
| `KleinSymmetry.bHom` | `Multiplicative.zmodTwoInr` (TNLean) |  |
| `Z2Z2Condensation.xHom` | `Multiplicative.zmodTwoInl` (TNLean) |  |
| `Z2Z2Condensation.yHom` | `Multiplicative.zmodTwoInr` (TNLean) |  |
| `Z3Anomalous.udGaugeEis` | `Z3Anomalous.scalarGaugeEis` (TNLean) |  |
| `Z3Anomalous.udGaugeInvEis` | `Z3Anomalous.scalarGaugeInvEis` (TNLean) |  |
| `Z3Anomalous.udTarget` | `Z3Anomalous.scalarTarget` (TNLean) |  |
| `Z3Anomalous.udTarget_eq` | `Z3Anomalous.scalarTarget_eq` (TNLean) |  |
| `Z3Anomalous.udRemainderSupport` | `Z3Anomalous.scalarRemainderSupport` (TNLean) |  |
| `Z3Anomalous.duGaugeEis` | `Z3Anomalous.scalarGaugeEis` (TNLean) |  |
| `Z3Anomalous.duGaugeInvEis` | `Z3Anomalous.scalarGaugeInvEis` (TNLean) |  |
| `Z3Anomalous.duTarget` | `Z3Anomalous.scalarTarget` (TNLean) |  |
| `Z3Anomalous.duTarget_eq` | `Z3Anomalous.scalarTarget_eq` (TNLean) |  |
| `Z3Anomalous.duRemainderSupport` | `Z3Anomalous.scalarRemainderSupport` (TNLean) |  |
| `MPOTensor.GroupFamily.orderTwoGen` | `Multiplicative.zmodTwoGen` (TNLean) |  |
| `MPSTensor.choiRank_pow_le` | `Channel.choiRank_pow_le` (QICLean) |  |
| `MPSTensor.pauliY` | `SpinCover.pauli` (QICLean) | instance |
| `MPOTensor.fourCycleMiddlePair` | `finProdFinEquiv` (Mathlib) | inverse |
| `MPOTensor.FusionBondSpace` | `Matrix` (Mathlib) |  |
| `MPOTensor.tensorProductPairEquiv` | `MPOTensor.pairProdEquiv` (TNLean) |  |
| `MPUCircuit.RankTwo.pauliX` | `SpinCover.pauli` (QICLean) | instance |
| `MPOTensor.matrix_reindex_comp` | `Matrix.reindex_trans` (Mathlib) | composed |
| `MPOTensor.HalfBlockConfig` | `MPSTensor.Cfg` (TNLean) |  |
| `MPOTensor.GroupCocycle.bitEquiv` | `Multiplicative.zmodTwoEquivFin` (TNLean) |  |
| `MPOTensor.twoBlockGateRankEquiv` | `MPOTensor.pairPairEquiv` (TNLean) |  |
| `MPOTensor.threeSiteOverlappingEquiv` | `MPSTensor.threeSiteEquiv` (TNLean) |  |
| `MPSTensor.threeSiteParentInteractionEquiv` | `MPSTensor.threeSiteEquiv` (TNLean) |  |
| `ManyBody.trace_sub_regionExpectation_mul` | `ManyBody.trace_conjTranspose_sub_regionExpectation_mul` (TNLean) |  |
| `MPSTensor.sum_range_pow_le` | `geom_sum_Ico_le_of_lt_one` (Mathlib) | instance |
| `MPSTensor.residualFamilyPhysicalIsometryMatrix` | `MPSTensor.blockPhysicalMatrix` (TNLean) |  |
| `MPSTensor.IsResidualIsometryFamily.residualFamilyPhysicalIsometryMatrix_isometry` | `MPSTensor.IsResidualIsometryFamily.blockPhysicalMatrix_isometry` (TNLean) |  |
| `MPSTensor.sptPair` | `finProdFinEquiv` (Mathlib) | inverse |
| `MPOTensor.pairMatrix` | `MPOTensor.productBoundary` (TNLean) |  |
| `MPSTensor.MPOSymmetry.commute_toEuclideanLin_iff_matrix` | `Matrix.commute_toEuclideanLin_iff` (QICLean) |  |
| `MPSTensor.MPOSymmetry.fin2_eq` | `Fin.two_eq_zero_or_one` (TNLean) |  |
| `MPSTensor.zmod2_cases` | `ZMod.eq_zero_or_one` (QICLean) |  |
| `MPSTensor.WordGrowth.Long.eigen_in` | `MPSTensor.WordGrowth.Regular.eigen_mem` (TNLean) |  |
| `Kraus.IsNormal.exists_isUnit_mem_wordSpan_one_two` | `Kraus.IsNormal.exists_isUnit_mem_wordSpan_one_fin_two` (QICLean) |  |
| `MPSPreparation.finRotate_val` | `Fin.val_finRotate` (QICLean) |  |
| `TNLean.PEPS.Approximation.CellPartition.cellIndex` | `TNLean.PEPS.Approximation.AngularGrid.owner` (TNLean) |  |
| `TNLean.PEPS.Approximation.latticePos` | `TNLean.PEPS.Approximation.sitePosition` (TNLean) |  |
| `TNLean.PEPS.czxBond` | `Fin.twoProdEquiv` (TNLean) |  |
| `TNLean.PEPS.honeycombBrickVertical` | `TNLean.PEPS.honeycombVertical` (TNLean) |  |
| `TNLean.PEPS.labelledTorusSiteTensor` | `TNLean.PEPS.torusLabelledSiteTensor` (TNLean) |  |
| `TNLean.PEPS.orderedUp` | `TNLean.PEPS.orderedTorusUpElement` (TNLean) | generalized |
| `TNLean.PEPS.squareLatticeCoordinateInterval` | `Fin.window` (TNLean) |  |
| `TNLean.PEPS.mem_squareLatticeCoordinateInterval` | `Fin.mem_window` (TNLean) |  |
| `TNLean.PEPS.regularEdgeRegion` | `TNLean.PEPS.edgePairRegion` (TNLean) |  |
| `TNLean.PEPS.translatedFluxInsertionElement` | `TNLean.PEPS.orderedTorusUpElement` (TNLean) | generalized |
| `TNLean.PEPS.regionPhysicalConfigOf` | `TNLean.PEPS.restrictRegionσ` (TNLean) |  |
| `TNLean.PEPS.VertexBell.ends` | `TNLean.PEPS.edgePairRegion` (TNLean) |  |
| `TNLean.PEPS.ThreeBlockDependent.CoreVertex` | `TNLean.PEPS.ThreeBlockDependent.Core` (TNLean) |  |

QICLean also has a `ManyBody.trace_sub_regionExpectation_mul`, with a different statement (no
conjugate transpose), and a `ManyBody.onSitePerm`, which takes one permutation per site. The TNLean
declarations of those names are the ones listed above.

## Moved declarations

| Old name | New name |
|----------|----------|
| `MPSPreparation.window` | `Fin.window` (TNLean) |
| `KWExample.bitSign` | `Fin.bitSign` (TNLean) |
| `KWExample.siteZ` | `Matrix.siteZ` (TNLean) |
| `MPOTensor.ConjugationExamples.regroupedR` | `Matrix.regroupedR` (TNLean) |
| `ManyBody.regionExpectation_inter` | `ManyBody.regionExpectation_inter` (QICLean) |

## A generalized lemma

`MPSTensor.swapSites_swapSites` was private, for the physical alphabet `Fin 2`, and was stated twice.
It is now a public lemma next to `MPSTensor.swapSites`, for an arbitrary physical alphabet.

## What `redundant.lean` still lists

QICLean's `scripts/redundant.lean`, run on TNLean, lists 18 groups.

| Group | Reason it stays |
|-------|-----------------|
| `Z3Anomalous.ud_dim_eq`, `du_dim_eq` | dimension identities of two different fusion compressions |
| `Z3Anomalous.dd_dim_eq`, `uu_dim_eq` | dimension identities of two different fusion compressions |
| `CZXCompression.czxSquare_dim_eq`, `CZYCompression.czySquare_dim_eq` | dimension identities of two different examples |
| `MPSTensor.G`, `MPUCircuit.projectionMergeKernel` | same matrix, unrelated roles |
| `MPSTensor.akltPhysP2`, `MPSTensor.majumdarGhoshGrading` | same matrix, unrelated models |
| `ActiveGate`, `RegionVertex` | subtypes of a finite set for unrelated objects |
| `sigmaZZ`, `physicalInvolution` | same matrix, unrelated models |
| `Matrix.EtaSiteIndex`, `JointEndpointLeftIndex` | sigma types indexing unrelated data |
| `MPSTensor.BlockMatrices`, private `BlocksOf` | merging would make a PEPS file import an MPS parent-Hamiltonian file for one abbreviation |
| `Worked.dims`, `repeatedBlockMult` | bond dimensions of unrelated examples |
| `geometryEll`, `scannerEll`, `amplificationEpsilon` | three parameters that happen to take the same value |
| `pairSlots`, `fibSlots` and the other `Finset.univ` index sets | block labels of unrelated examples |
| `kwSquareBlockDim`, `Multiplicity.dims`, `parDim` | constant bond dimensions of unrelated examples |
| `Columns`, `SquarePlaquette`, `OpenRectVertex` | `Fin m × Fin n` as three different geometric objects |
| `sectorMult`, `PlusD` and the other constant-one families | multiplicities and dimensions of unrelated examples |
| `squareDim`, `scalarDim` | bond dimensions of unrelated examples |
| `BondTwoSingletonBaseModel.I`, `GHZIx` | `Fin 2` as the index type of unrelated examples |
| `TNLean.PEPS.Overlap.Boundary.neg_exp_mul` | QICLean proves it, but its lemma is private |
