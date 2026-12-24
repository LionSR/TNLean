/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBS
public import TNLean.MPS.Examples.PVBS.PVBSComplexPhaseGap
public import TNLean.MPS.Examples.PVBS.PVBSCriticalGap
public import TNLean.MPS.Examples.PVBS.PVBSCriticalMagnon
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
public import TNLean.MPS.Examples.PVBS.PVBSPeriodicGroundSpace
public import TNLean.MPS.Examples.PVBS.PVBSPureWindowHamiltonian
public import TNLean.MPS.Examples.PVBS.PVBSPureWindowMatchingVolume
public import TNLean.MPS.Examples.PVBS.WState
public import TNLean.MPS.Examples.PVBS.WStateCanonicalBound
public import TNLean.MPS.Examples.PVBS.WStatePeriodic
public import TNLean.MPS.Examples.PVBS.WStatePolynomialBound

/-!
# Product vacua with boundary states and the W state

The one-species product vacua with boundary states of Bachmann–Nachtergaele (arXiv:1112.4097,
Section II, equations (1)–(8)), the tensor `A⁰ = diag(q, 1)`, `A¹ = |0⟩⟨1|`, whose open space is
spanned by the vacuum and the one-particle state with amplitude `qᵏ`; at `q = 1` the excitation
is the W state. The modules prove the open ground space, uniqueness of the periodic vacuum for
`qᴺ ≠ 1`, the uniform periodic gap lower bound `(μ - 1)²/(1 + μ²)` for arbitrary complex parameter
`q = μ e^{iθ}` (attained exactly at finite `N` under phase resonance `(q / ‖q‖)ᴺ = 1` for `μ ≠ 1`
and asymptotically tight as `N → ∞`), the exact one-particle periodic Fourier dispersion and
open-chain Dirichlet spectrum, the full one-species multi-particle open-chain uniform spectral gap
for all `‖q‖ ≠ 1` with critical gaplessness on `‖q‖ = 1`, boundary localization (with the
right-boundary threshold corrected as a local fix), and the general `n`-species PVBS model (two-site
orthogonal projector, `n = 1` recovery, species-number conservation, single-species dispersions and
critical gaplessness, exact `2^n`-dimensional open ground space for `N ≥ n`, small-ring vacuum
non-uniqueness for `2 ≤ N ≤ n`, bound-pair refutation of the linear particle-number lower bound
for `n ≥ 2`, `N ≥ 3`, the full multi-particle uniform open-chain spectral gap and complete
open-chain phase-diagram dichotomy via Nachtergaele's martingale method and zero-parameter
reduction, and the general multi-species periodic zero-parameter elimination, exact periodic vacuum
uniqueness for all `N > n`, uniform multi-particle periodic spectral gap across all `N ≥ 2`, and
complete periodic phase-diagram dichotomy for every `n`, every admissible exchange phase `η`, and
every `q : Fin n → ℂ`; only the conjectured exact thermodynamic gap value
`min_i (‖q i‖ - 1)² / (1 + ‖q i‖²)` for `n ≥ 2` remains a recorded scope restriction). For the W
state they prove the
open-boundary representation and the failure of its periodic closure (arXiv:2011.12127, Appendix A,
lines 2348–2362), and the bond-dimension bounds of arXiv:quant-ph/0608197, lines 2182–2225, with
the canonical form and condition C1 as hypotheses or at lengths without small divisors.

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
