# Long proofs in the one-dimensional area law

This note records a reading of the proofs of 80 lines or more in `TNLean/MPS/AreaLaw/ChebyshevAGSP/`,
`SweepPreparation/`, `ProjectorFactorization/` and `Entropy/`. No existing statement was changed.

## Shortened

- `Entropy/AreaLaw.lean`. Information at logarithmic separation was proved twice, for the chain and for
  a finite integer domain. The choice of the two buffers and the comparison of distances is now one
  private lemma on an arbitrary graph, `mutualInformation_le_of_information_reset`. The chain is the
  path graph and the domain is its line graph. The constant of the chain changes from
  `3 C (2 + b) + 3` to `3 C (2 + b) + 4`; it is existentially quantified in the theorem.
- `ChebyshevAGSP/OptimizedInitialScale.lean`. The two choices of the initial width, with and without the
  logarithm of the inverse gap, share the bounds on the width and on its logarithmic rank cost. These
  are now the private lemma `aklv_initial_width_core`.
- `SweepPreparation/BandDissolution.lean`. The owners after the first and the second death are
  `main₅_owner_eq` and `main₆_owner_eq`, both from the normal form of the owner after the exchange. The
  first was derived twice, once by a longer case distinction in `ProtocolSweepLocalCircuits.lean`.
- `ProjectorFactorization/RelativeEntropyGain.lean`. Two steps cite QICLean: the support of an adjoint,
  and the projection onto a unit vector.
- `ChebyshevAGSP/ChebyshevProjector.lean`. One positivity statement serves the three cut blocks.

## Read and left alone

The length of the following comes from independent estimates, each used once. Cutting them into
private lemmas would only move lines.

- `ChebyshevAGSP/`: `exists_aklv_cut_scaled_low_cluster`, `exists_cut_product_filtered_output`,
  `aklvFrustrationFreeRankBound_log_le`, `exists_aklv_frustrationFree_scalar_parameters`. The last two
  bound explicit constants by explicit constants, so an estimate up to an unspecified constant does
  not replace them.
- `SweepPreparation/`: `exists_protocol_isOpenMPS_norm_sub_phase_le`,
  `circuits_of_primitive_information`, `local_stage_circuits_of_primitive_information`,
  `exists_preparation_of_local_circuits`.
- `ProjectorFactorization/`: `cutoffPair_bounds`, `exists_supported_interactionAverage_approx`,
  `one_sub_kyFanNorm_le_of_factorization`.

## Left for a later change

In `ChebyshevAGSP/FrustrationFree/FrustrationFreeMPSApproximation.lean` the filter of degree `s²` on a
window of width `s`, with its fixed vector, rank bound and contraction, is assembled three times, for
the initial and the enlarged window and for the entropy bound. One lemma would serve all three. The
file is being changed elsewhere.
