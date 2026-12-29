/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeAdmissible
public import TNLean.MPS.Examples.PVBS.DickeCommuting
public import TNLean.MPS.Examples.PVBS.DickeComplement
public import TNLean.MPS.Examples.PVBS.DickeCubicGap
public import TNLean.MPS.Examples.PVBS.DickeDirichlet
public import TNLean.MPS.Examples.PVBS.DickeEdgeBounds
public import TNLean.MPS.Examples.PVBS.DickeExponential
public import TNLean.MPS.Examples.PVBS.DickeField
public import TNLean.MPS.Examples.PVBS.DickeFluctuationProjection
public import TNLean.MPS.Examples.PVBS.DickeFluctuations
public import TNLean.MPS.Examples.PVBS.DickeGap
public import TNLean.MPS.Examples.PVBS.DickeHypergeometric
public import TNLean.MPS.Examples.PVBS.DickeLayerGap
public import TNLean.MPS.Examples.PVBS.DickeLocalSupport
public import TNLean.MPS.Examples.PVBS.DickeMaximum
public import TNLean.MPS.Examples.PVBS.DickeMoments
public import TNLean.MPS.Examples.PVBS.DickeOmission
public import TNLean.MPS.Examples.PVBS.DickeOmissionBlocks
public import TNLean.MPS.Examples.PVBS.DickeOmissionCoefficients
public import TNLean.MPS.Examples.PVBS.DickeOmissionKernel
public import TNLean.MPS.Examples.PVBS.DickeOmissionScaling
public import TNLean.MPS.Examples.PVBS.DickeParent
public import TNLean.MPS.Examples.PVBS.DickePolarized
public import TNLean.MPS.Examples.PVBS.DickeRange
public import TNLean.MPS.Examples.PVBS.DickeRewardCriterion
public import TNLean.MPS.Examples.PVBS.DickeRewardWaves
public import TNLean.MPS.Examples.PVBS.DickeRewards
public import TNLean.MPS.Examples.PVBS.DickeRigidity
public import TNLean.MPS.Examples.PVBS.DickeRingGap
public import TNLean.MPS.Examples.PVBS.DickeRowSums
public import TNLean.MPS.Examples.PVBS.DickeSchmidt
public import TNLean.MPS.Examples.PVBS.DickeSectors
public import TNLean.MPS.Examples.PVBS.DickeSymmetrization
public import TNLean.MPS.Examples.PVBS.DickeVariance
public import TNLean.MPS.Examples.PVBS.DickeWindowCounts
public import TNLean.MPS.Examples.PVBS.PVBS
public import TNLean.MPS.Examples.PVBS.PVBSEnergyGap
public import TNLean.MPS.Examples.PVBS.PVBSGroundSpace
public import TNLean.MPS.Examples.PVBS.PVBSHamiltonian
public import TNLean.MPS.Examples.PVBS.PVBSLocalization
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpecies
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesDecoupling
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesEdgeGapBound
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesEdgeSpinWave
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesMartingale
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesOpenGap
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPartition
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPeriodicBounds
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPeriodicExactGap
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPeriodicGap
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPeriodicObstruction
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesSectorBounds
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesSingleSector
public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesZeroParameters
public import TNLean.MPS.Examples.PVBS.PVBSOneParticleWindow
public import TNLean.MPS.Examples.PVBS.PVBSOpenChainGap
public import TNLean.MPS.Examples.PVBS.PVBSOpenOneParticle
public import TNLean.MPS.Examples.PVBS.PVBSOpenQuadratic
public import TNLean.MPS.Examples.PVBS.PVBSOpenSpectrum
public import TNLean.MPS.Examples.PVBS.PVBSPeriodicDispersion
public import TNLean.MPS.Examples.PVBS.PVBSPeriodicGroundSpace
public import TNLean.MPS.Examples.PVBS.PVBSPressure
public import TNLean.MPS.Examples.PVBS.PVBSPureWindowHamiltonian
public import TNLean.MPS.Examples.PVBS.PVBSPureWindowMatchingVolume
public import TNLean.MPS.Examples.PVBS.PVBSRingApproximation
public import TNLean.MPS.Examples.PVBS.PVBSRingComparison
public import TNLean.MPS.Examples.PVBS.PVBSRingDistribution
public import TNLean.MPS.Examples.PVBS.PVBSRingExponents
public import TNLean.MPS.Examples.PVBS.PVBSRingField
public import TNLean.MPS.Examples.PVBS.PVBSRingFourier
public import TNLean.MPS.Examples.PVBS.PVBSRingGap
public import TNLean.MPS.Examples.PVBS.PVBSRingKinetic
public import TNLean.MPS.Examples.PVBS.PVBSRingNumber
public import TNLean.MPS.Examples.PVBS.PVBSRingOrder
public import TNLean.MPS.Examples.PVBS.PVBSRingPlateau
public import TNLean.MPS.Examples.PVBS.PVBSRingQuadratic
public import TNLean.MPS.Examples.PVBS.PVBSRingScaling
public import TNLean.MPS.Examples.PVBS.PVBSRingSectorGap
public import TNLean.MPS.Examples.PVBS.PVBSRingSectorGapScaling
public import TNLean.MPS.Examples.PVBS.PVBSRingSectorLimit
public import TNLean.MPS.Examples.PVBS.PVBSRingSharpness
public import TNLean.MPS.Examples.PVBS.PVBSRingSpectrum
public import TNLean.MPS.Examples.PVBS.PVBSRingThresholds
public import TNLean.MPS.Examples.PVBS.PVBSThermal
public import TNLean.MPS.Examples.PVBS.PVBSThermalScaling
public import TNLean.MPS.Examples.PVBS.WState
public import TNLean.MPS.Examples.PVBS.WState.Asymptotics
public import TNLean.MPS.Examples.PVBS.WState.Construction
public import TNLean.MPS.Examples.PVBS.WState.ContactRecurrence
public import TNLean.MPS.Examples.PVBS.WState.ContactTest
public import TNLean.MPS.Examples.PVBS.WState.CubicConstants
public import TNLean.MPS.Examples.PVBS.WState.CubicLoss
public import TNLean.MPS.Examples.PVBS.WState.CubicMaximum
public import TNLean.MPS.Examples.PVBS.WState.CubicMinimum
public import TNLean.MPS.Examples.PVBS.WState.FixedAspect
public import TNLean.MPS.Examples.PVBS.WState.GeneralPairTrial
public import TNLean.MPS.Examples.PVBS.WState.LatticeBound
public import TNLean.MPS.Examples.PVBS.WState.LongBounds
public import TNLean.MPS.Examples.PVBS.WState.LongWindows
public import TNLean.MPS.Examples.PVBS.WState.LossUpper
public import TNLean.MPS.Examples.PVBS.WState.OmissionLower
public import TNLean.MPS.Examples.PVBS.WState.OmissionProfile
public import TNLean.MPS.Examples.PVBS.WState.OmissionRows
public import TNLean.MPS.Examples.PVBS.WState.OmissionScaling
public import TNLean.MPS.Examples.PVBS.WState.OmissionTrial
public import TNLean.MPS.Examples.PVBS.WState.OmissionUpper
public import TNLean.MPS.Examples.PVBS.WState.ProfileComparison
public import TNLean.MPS.Examples.PVBS.WState.RangeComparison
public import TNLean.MPS.Examples.PVBS.WState.Saturation
public import TNLean.MPS.Examples.PVBS.WState.Shape
public import TNLean.MPS.Examples.PVBS.WState.ShapeBounds
public import TNLean.MPS.Examples.PVBS.WState.ShapeFactor
public import TNLean.MPS.Examples.PVBS.WState.ShapeOmissions
public import TNLean.MPS.Examples.PVBS.WState.SharpDeficit
public import TNLean.MPS.Examples.PVBS.WState.ShortUpper
public import TNLean.MPS.Examples.PVBS.WState.Shortening
public import TNLean.MPS.Examples.PVBS.WState.SineComparison
public import TNLean.MPS.Examples.PVBS.WState.SineRows
public import TNLean.MPS.Examples.PVBS.WState.SingleOffsets
public import TNLean.MPS.Examples.PVBS.WState.StiffnessCorrection
public import TNLean.MPS.Examples.PVBS.WState.UniformBounds
public import TNLean.MPS.Examples.PVBS.WState.UniformConstruction
public import TNLean.MPS.Examples.PVBS.WState.UniformCriterion
public import TNLean.MPS.Examples.PVBS.WState.UniformDispersion
public import TNLean.MPS.Examples.PVBS.WState.UniformProfile
public import TNLean.MPS.Examples.PVBS.WState.UniformScaling
public import TNLean.MPS.Examples.PVBS.WState.WindowCounts
public import TNLean.MPS.Examples.PVBS.WStateAchievable
public import TNLean.MPS.Examples.PVBS.WStateBlocking
public import TNLean.MPS.Examples.PVBS.WStateBond
public import TNLean.MPS.Examples.PVBS.WStateBondTwo
public import TNLean.MPS.Examples.PVBS.WStateCanonicalBound
public import TNLean.MPS.Examples.PVBS.WStateCoordinates
public import TNLean.MPS.Examples.PVBS.WStateCubicScaling
public import TNLean.MPS.Examples.PVBS.WStateFieldGap
public import TNLean.MPS.Examples.PVBS.WStateFiniteBounds
public import TNLean.MPS.Examples.PVBS.WStateOptimalGap
public import TNLean.MPS.Examples.PVBS.WStateOptimalScaling
public import TNLean.MPS.Examples.PVBS.WStatePairTest
public import TNLean.MPS.Examples.PVBS.WStatePairs
public import TNLean.MPS.Examples.PVBS.WStatePeriodic
public import TNLean.MPS.Examples.PVBS.WStatePolynomialBound
public import TNLean.MPS.Examples.PVBS.WStateQuadraticBound
public import TNLean.MPS.Examples.PVBS.WStateQuantization
public import TNLean.MPS.Examples.PVBS.WStateRadial
public import TNLean.MPS.Examples.PVBS.WStateReduction

/-!
# Product vacua with boundary states and the W state

The one-species product vacua with boundary states of Bachmann–Nachtergaele (arXiv:1112.4097,
Section II, equations (1)–(8)), the tensor `A⁰ = diag(q, 1)`, `A¹ = |0⟩⟨1|`, whose open space is
spanned by the vacuum and the one-particle state with amplitude `qᵏ`; at `q = 1` the excitation
is the W state. The modules resolve both many-body spectra for arbitrary complex `q`.
The open gap is `1 - v cos(π/N)` with `v = 2 ‖q‖ / (1 + ‖q‖²)`. The periodic gap equals
`1 - v cos(arg(qᴺ)/N)` except at `qᴺ = 1`, where the zero mode joins the ground space
and the first positive energy is `2 (1 - cos(π/N))`. Both geometries admit explicit
finite-size errors, thermodynamic limits and critical scaling laws. For irrational
phase in turns the ring gap is below `2π²/(5N⁴)` infinitely often, with this constant
sharp at the golden ratio. The scaled gaps have a squared uniform distribution.
At fixed particle number the modules give the entire characteristic polynomial, the
minimum and the excitation gap. Dilute critical fillings have a cubic energy law.
At positive density the sector gaps are bounded by `2π/N` for nonflat, nontrivial
sectors on `N ≥ 3` sites. Interlacing gives a factor-two comparison of spectral
counts. In a uniform field, particle-addition thresholds give the full
magnetization staircase and the multiplicities at crossings. On each
plateau with small residual twist, the gap is the distance to the
nearest threshold. Both log partition functions per site have a uniform error at most
`log 2 / N`. After removing the open zero mode, their errors carry the activation
factor. A single estimate gives the critical and activated low-temperature
regimes including the prefactors. The modules also treat boundary localization (with the
right-boundary threshold corrected as a local fix) and the general `n`-species PVBS model (two-site
orthogonal projector, `n = 1` recovery, species-number conservation, single-species dispersions and
critical gaplessness, exact `2^n`-dimensional open ground space for `N ≥ n`, small-ring vacuum
non-uniqueness for `2 ≤ N ≤ n`, bound-pair refutation of the linear particle-number lower bound
for `n ≥ 2`, `N ≥ 3`, the full multi-particle uniform open-chain spectral gap and complete
open-chain phase-diagram dichotomy via Nachtergaele's martingale method and zero-parameter
reduction, and the general multi-species periodic zero-parameter elimination, exact periodic vacuum
uniqueness for all `N > n`, uniform multi-particle periodic spectral gap across all `N ≥ 2`, and
complete periodic phase-diagram dichotomy for every `n`, every admissible exchange phase `η`, and
every `q : Fin n → ℂ`; the conjectured gap value `min_i (‖q i‖ - 1)² / (1 + ‖q i‖²)` is exact on
long rings and false on open chains for `n ≥ 2`, `docs/paper-gaps/bn12_pvbs_periodic_gap.tex`).
For the W state, the open-boundary representation has bond two. With a single tensor
closed by a trace, the least bond dimension is asymptotic to `√N` and is exactly `N`
if the letters commute. These results sharpen arXiv:2011.12127, Appendix A, lines 2348–2362,
and arXiv:quant-ph/0608197, lines 2163–2225. The weight-`k` Dicke state with `0 < k < N`
requires `max k (N - k) < D²`. A cyclic counter attains the square-root order for fixed `k`.

The exact spectrum on every subset is hypergeometric. A unique frustration-free
Dicke ground state requires a support of size at least `max k (N-k) + 1`. Two
overlapping projectors attain this size. On connected families the full ground
space of the Schmidt parent is an explicit interval of Dicke weights.
On a ring, the least range for a unique ground state without frustration
freeness is `m + 1`, where `m = min k (N-k)`. Below this range all Dicke
weights are ground states. A weak uniform field attains the threshold.
For total centered strength at most `JN` and range `2L < N` the gap above
a unique ground state is at most `JL (2L/N)^m`. The independent variational
estimate `Dicke.gap_mul_sq_le_of_unique` gives inverse-square decay for
bounded range and strength density, even at `m = 1`.
For the nearest-neighbour W problem the optimum under total centered
strength `N/2` is `WState.optimalGap N`. The unrestricted upper bound and a
repeated positive contraction agree exactly. A scalar boundary equation
determines the answer by a reduction to the interacting two-particle
sector. The optimal gap strictly exceeds `1 - cos (π/N)` for every `N ≥ 2`.
The advantage is `π⁴/(2N⁵)` with an explicit one-sided error of order `N⁻⁷`.

## General theorems instantiated

* `MPSTensor.contiguous_mem_of_restriction_intersection_submodules` (open-segment iteration):
  the open ground space of the nearest-neighbour parent; PGVWC07, Theorem 12.
* `MPSTensor.map_groundSpace_le_ker_hamiltonian_parentChainInteraction` (open-chain parent
  Hamiltonian): the open matrix product space lies in the kernel; Nachtergaele,
  arXiv:cond-mat/9410110, equation (3.12).
* `MPSTensor.ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace` (periodic parent
  kernel): the periodic kernel is the chain ground space, for vacuum uniqueness and the gap.
* `ManyBody.isGapped_zero_iff_inner` (gap above the kernel, companion library): the uniform
  periodic gap.
* `ZMod.exists_large_cycleFourierGap_pos_lt` (cycle Laplacian, companion library): the critical
  one-particle energies `1 - cos(2π/N)` tend to zero.
* `MPSTensor.toEuclideanLin_hamiltonian_translationInvariant_eq_zero_iff_sections` and
  `MPSTensor.eq_zero_of_overlapping_one_dimensional_sections` (local sections): the pure
  one-particle window Hamiltonian; SPWC10, Theorem 5 proof, lines 850–880.
* `MPSTensor.wordTupleSpanTop_of_ge_of_isNBlkInjective` and
  `MPSTensor.sum_sq_dim_le_finrank_of_forall_mem` (direct-sum lemma and cut rank): the W-state
  inequality `N < 2 max(L₀, 3(b-1)(L₀+1))`; arXiv:quant-ph/0608197, lines 1314–1349.
* `MPSTensor.exists_normal_blocks_of_no_small_divisor`, `Kraus.wielandtIndex_le_general` and
  `Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit` (normal blocks and Wielandt bounds): the
  bounds at lengths without small divisors and for invertible first letters; SPWC10, Theorem 5
  proof, and Wolf, Theorem 6.9.
-/
