# Parallel variants of one theorem

Several developments in the tensor-network core stated the same theorem several times under
slightly different hypotheses. Each now has one statement, from which the printed forms follow.

## Symmetry of the isometric deformation

Source: Schuch, Pérez-García and Cirac, lines 645–676. The source works with several blocks, a
symmetry up to phase, and trace-preserving normalization. Beside that development stood a copy
for one block, exact symmetry and the unital normalization, which
`docs/paper-gaps/spc11_isometric_symmetry_unitary_virtual.tex` already described as not needed for
the source assertion. It was removed, together with four theorems asserting that a sum of
symmetric local terms is symmetric when the symmetry of the terms is supplied; the two summation
lemmas give these directly.

Removed from `MPS/ParentHamiltonian/Deformation/IsometricDeformationSymmetry.lean`:

- the `SingleBlockUnitalCovariance` section: `exists_unitary_virtual_of_isOnSiteSymmetric`,
  `exists_blockPhysicalMatrix_unitary_covariance_of_isOnSiteSymmetric`,
  `commute_leftPolarPhysicalFactor_of_isOnSiteSymmetric`,
  `exists_isometricDeformationBlocks_unitary_covariance_of_isOnSiteSymmetric`;
- the supplied-symmetry sums: `isometricDeformation_hamiltonian_translationInvariant_commute`,
  `isometricDeformation_hamiltonian_chainTranslates_commute`,
  `hamiltonian_parentRingInteraction_isometricDeformation_commute`,
  `hamiltonian_parentChainInteraction_isometricDeformation_commute`;
- the single-block theorems with suffix `_of_isOnSiteSymmetric` for the ground space, the local
  interaction, the translation-invariant and open sums, and the parent Hamiltonians.

## Compression of a family of distributed constructions

Source: polynomial-PEPS manuscript, Theorem 5.2 and Remark 5.3. The theorem was stated for
explicit or existential constants, for bounds on each coefficient or on the coefficient sum, and
for equal or separate arity and lifetime bounds. The general statement has explicit constants, a
bound on the coefficient sum, and separate arity `a` and lifetime `b`. The arity is now carried
through the whole argument, so the incidence bound `2 b (a - 1)` is no longer proved a second time
for the finished network. A bound on each coefficient gives one on the sum by multiplying with the
number of monomials. The printed Theorem 5.2 remains as `exists_uniform_sampled_network`.

Removed from `Network/SampledApproximation/`:

- `UniformApproximateNetworkBounds`: `exists_uniform_sampled_approximate_network_bounds`;
- `UniformApproximateSampledNetwork`: `compressionPrefactor`, `compressionExponent`, their
  positivity lemmas and their comparisons with `sumCompressionPrefactor` and
  `sampledNetworkExponent`, and `uniform_approximate_sampled_network_of_le`;
- `DistributedGateMapConstruction`: `uniform_sampled_network_of_le`,
  `exists_uniform_sampled_network_of_arity_lifetime`,
  `exists_uniform_sampled_network_sub_pure_le`, the equal-bound form of
  `uniform_sampled_network_of_sum_le` (the name now denotes the former
  `uniform_sampled_network_of_sum_le_of_arity_lifetime`),
  `card_incidentSourceDensityLinks_le_of_arity_lifetime` and
  `card_incidentPhysicalFirstDensityLinks_le_of_arity_lifetime` (now the statements without the
  suffix in `ActualNetworkResourceCoupling`);
- `ActualNetworkResourceCoupling`: `card_sourceNetworkAlphabet_le_of_power_bounds`,
  `card_physicalFirstNetworkAlphabet_le_power`, `card_incidentPhysicalFirstLinks_le`,
  `exists_original_gate_of_physicalFirst_link`. These treated an arbitrary retained set of gate
  occurrences; only the set of occurrences with a participant is ever used.

## Unique ground state of an open parent Hamiltonian

Source: Pérez-García, Verstraete, Wolf and Cirac, Theorem 9. The induction of the source was carried
out for a common physical alphabet, and the theorem for site-dependent alphabets was derived by
extending every tensor by zero to a common alphabet, transporting the Hamiltonian, and showing that
its kernel is supported on the original configurations. The induction uses nothing about the
alphabets, so it now runs on the chain itself, with configurations as dependent functions and
boundary matrices that are functions of the configuration independent of the active letters. The
normalization of the chain state no longer assumes two sites.

Removed from `MPS/ParentHamiltonian/OpenBoundary/`: the modules `DependentPairCoordinates`,
`PhysicalAlphabetEmbedding`, `VaryingOBCBoundaryStates`, `VaryingOBCIntersection`,
`VaryingOBCParentUniqueness`, `VaryingOBCProjectorKernel`, `VaryingOBCReconstruction` and
`VaryingPhysicalKernelSupport` with all their declarations, except `pairConfigurationEquiv`,
`pairConfigurationReindex` and `rectangularPairBoundary`, which moved to
`VaryingPhysicalParentHamiltonian`; from the two surviving modules, the transport theorems with
suffix `_extend_physical` or `_extend_eq_zero_iff`, `adjacentLeft`, `adjacentRight` and
`commonPhysicalSiteFamily`.

Uses were checked in this repository only. The downstream repositories were not accessible.

## The case `2 ≤ D` of the quadratic Wielandt bounds

For `2 ≤ D` the bound `max 1 (D ^ 2 + 2 * D - 3)` equals `D ^ 2 + 2 * D - 3` by arithmetic. Each quadratic
bound was nevertheless stated twice. The second statement is removed from `MPS/Transfer/Primitivity/ShitovBounds`:
`isNBlkInjective_shitov_of_isNormal_of_two_le`, `iIndex_le_shitov_of_isNormal_of_two_le`,
`qIndex_le_shitov_of_isNormal_of_two_le`, `qIndex_le_shitov_of_isPrimitive_of_two_le` and
`normality_tfae_shitov_of_two_le`. None had a use. The blueprint keeps the remark that the maximum
is attained by the quadratic term when `2 ≤ D`.

## One representative per gauge-phase class

Two modules, `Sector/PrimitiveSectorRepresentatives.lean` and
`Sector/PeriodicSectorRepresentatives.lean`, proved the same statement for primitive and for
periodic families: a finite family has pairwise inequivalent representatives, and the ground
spaces of the direct sum do not change. Both selected representatives by proportionality of the
periodic vectors and then used a fundamental theorem to recover the gauge.

The detour is unnecessary. The conclusion speaks only about gauge-phase equivalence, which is an
equivalence relation and preserves ground spaces by itself. One selects a representative of each
class of that relation. Neither normalization nor primitivity nor periodicity is used, and since
the representatives are members of the family they keep those properties.

`exists_gaugePhase_representatives` (`Sector/GaugePhaseRepresentatives.lean`) replaces

* `exists_primitive_sector_representatives`, `exists_periodic_sector_representatives`;
* `MPVPhaseClassData.map_groundSpace_toTensorFromBlocks_eq_representatives` and its
  `_of_isPeriodic` form;
* `MPVBlockPhaseEquiv.map_groundSpace_eq_of_isNormalTensor`,
  `MPVBlockPhaseEquiv.map_groundSpace_eq_of_isPeriodic`,
  `MPVBlockPhaseEquiv.dim_eq_and_gaugePhaseEquiv_of_isPeriodic`, which only served that route.

## The one-step intersection for a periodic tensor

`BlockGroundSpace/CyclicBoundaryIntersection.lean` with `Sector/PeriodicOpenIntersection.lean`, and
`Sector/PeriodicCyclicWordSpan.lean`, each developed the same argument: boundary matrices of the
opposite cyclic degree, compression onto them, the adjoint exchanging the two degrees, injectivity
of the boundary map on that degree, and the one-step intersection. They also each derived the
cyclic word span of a periodic tensor, once with an unspecified threshold and once at `6 * D ^ 2`.

The algebraic part now lives only in `CyclicBoundaryIntersection.lean`, the word span only in
`exists_cyclic_wordSpan_eq_of_isPeriodic`. Removed:

* the module `Sector/PeriodicOpenIntersection.lean` with
  `IsPeriodic.exists_eventually_cyclic_wordSpan`; its other theorem,
  `IsPeriodic.exists_eventually_groundSpace_restriction_intersection`, moved to
  `Sector/PeriodicCyclicWordSpan.lean` and follows from the quantitative span;
* `dualCyclicMatrixSubspace` (equal to `cyclicBoundarySpace`), `dualCyclicProject` and its lemmas
  (now `cyclicBoundaryProj`, `cyclicBoundaryProj_mem`, `trace_cyclicBoundaryProj_mul`);
* `sum_cyclicBoundary_mem`, `groundSpaceMap_sum_cyclicBoundary` (now
  `groundSpaceMap_cyclicBoundaryProj`) and the one-directional
  `conjTranspose_mem_cyclicMatrixSubspace_of_cyclicBoundary`;
* `groundSpace_succ_of_shift_mem`, now
  `PeriodicCyclicSpanData.groundSpace_eq_restriction_intersection`.

## Repeated proofs reduced to one

* `parentInteraction_matrix_commute_blockKron` repeated the proof of
  `toMatrix'_parentInteraction_commute_blockKron_of_invariant` for one way of obtaining the
  invariance of the ground space. It is now an application of it; the general statement moved to
  `Deformation/ParentHamiltonianSymmetry.lean`.
* The Euclidean form of the comparison between the coarse and the original open Hamiltonian is
  `toEuclideanLin_hamiltonian_chainTranslates_blockedInteractionMatrix_comparison`; the kernel
  comparison and the gap transport both derived it.

## The counting bound for commuting projections

The bound `Re ⟨(∑ P a) v, v⟩ ≤ m ‖v‖²`, for commuting projections whose `m`-fold products annihilate
`v`, was proved through the joint spectral decomposition indexed by all subsets of the family.
`norm_sum_starProjection_apply_le` (`Stationary/UpperTriangularDecomp.lean`) proves the norm bound
by induction on `m`, for bounded operators on any Hilbert space. Removed with the old proof:
`listCommProd`, `subsetProj`, `listCommProd_mul_listCommProd`, `subsetProj_eq_mul_proj`,
`commuting_starProjections_sum_inner_le` and the private lemmas on joint spectral projections. In
the same module the orthogonality of the isometries and the dimension count of
`exists_upperTriangular_irreducible_decomp` now follow from completeness instead of being carried
through the induction. In `Stationary/PeriodicTranslationAverage.lean` local copies of
`Kraus.evalWord_block`, `Kraus.transferMap_block` and `Matrix.posSemidef_sum` are gone.

## Private copies of library lemmas

Four private lemmas repeated existing ones and were removed in favour of
`Matrix.exists_entry_ne_zero_of_ne_zero` and `ManyBody.interval_mono` (QICLean), and
`Matrix.right_inv_eq_left_inv` and `Matrix.conjTranspose_transpose_eq_transpose_conjTranspose`
(Mathlib). They were found by running `exact?` on 38 selected short private lemmas of the area. This
was a sample, not a complete comparison: about ten of the 38 did not elaborate outside their
modules or exceeded the time limit, and `exact?` does not find matches up to rearrangement.

## Phase of proportional matrix-product vectors

`MPS/Transfer/Spectrum/GaugePhase.lean` stated each overlap identity at one length, at all lengths
and at positive lengths, and then deduced `‖ζ‖ = 1` from a scaling law of the self-overlaps in
three versions. The two identities `mpvOverlap_cross_scale_of_mpv_eq_pow_mul` and
`mpvOverlap_eq_star_pow_mul_self_of_mpv_eq_pow_mul` now hold at a given length, and
`norm_eq_one_of_mpv_eq_pow_mul` takes the proportionality at positive lengths and any nonzero
common limit. Removed: the `_pos` forms of both identities,
`mpvOverlap_self_scale_of_mpv_eq_pow_mul(_pos)`, `norm_eq_one_of_selfOverlap_scale(_pos)` and
`norm_eq_one_of_selfOverlap_scale_at_nonzero_limit`.

Removed because nothing used or cited them: `exists_evalWord_factor_of_letter_compatibility` and
`map_bondStateDensity_eq_of_dualNormalization_eq_one`, the latter an instance of
`map_bondStateDensity_eq_leftBondDensity_dualNormalization`. Kept although unused in Lean: the two
zipper identities `pairLetter_mul_synthesis` and `analysis_mul_pairLetter` (statements of
arXiv:1511.08090) and `PartyNetwork.coeff_eq_network`, which relates two definitions.
