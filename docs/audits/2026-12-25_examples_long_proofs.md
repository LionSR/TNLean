# Audit: long proofs in the matrix product examples

**Date:** 2026-12-25
**Scope:** the proofs of at least 70 lines in `TNLean/MPS/Examples/` that are not treated in
`docs/audits/2026-12-25_preparation_and_pvbs_digest.md`. The Fibonacci examples and the modules of
the controlled-phase and CZX examples under revision elsewhere were not examined.

## Summary

Eleven modules were changed, and together they are about 300 lines shorter. No theorem changed its statement and no public declaration was removed.

## Changes

- `AbelianPhases/CyclicTwoPhaseCounts.lean`. Each second cohomology group in the sum has one element,
  so the count of phases is the count of admissible subgroups.
- `ControlledZ/ControlledZSimpsEndpoints.lean`. The left span coefficients are obtained by projecting
  onto the words of the required sign. The second commutator phase is the inverse of the first by
  `ScalarCocycle.commPhase_swap`, instead of a second computation.
- `MultiBlock/OneBlock.lean`. A reduction with two flag members is determined by its middle member.
  The two cases of the classification use this one statement.
- `NonCartesianSectors/NonCartesianActiveSectorCounterexample.lean`. The left-canonical representative
  is cited from `exists_leftCanonical_normalTensor_scale_of_isNormal` instead of being constructed
  again. Only the bound on the scalar is specific to the example.
- `PVBS/PVBSMultiSpeciesPartition.lean`. The one-site extension formula is checked at each label of
  the last site. The states on one site no longer have to be determined for every set of species.
- `PVBS/PVBSMultiSpeciesEdgeSpinWave.lean`, `PVBS/PVBSMultiSpeciesPeriodicObstruction.lean`. On `n + 1`
  sites the configurations of the ring spin wave are those of the edge spin wave. Their existence,
  the occupation of every site, the invariance under exchanges and the uniqueness of the repeated
  species are proved once.
- `PVBS/PVBSMultiSpeciesPeriodicBounds.lean`. A configuration with a given species at the first site
  and the last site vacant is obtained from any configuration carrying the same species by two
  exchanges, instead of an explicit construction.
- `Shift/ShiftAncillaSymmetricPhases.lean`. The paths for time reversal and transposition are cases
  of one family, whose operators and unitarity are computed once. The layer of ancilla swaps is a
  permutation matrix, so multiplication by it relabels the configuration.
- `Shift/ShiftSourceCutIdentification.lean`. The same remark on permutation matrices is used for the
  obstruction to a tensor-network form of the blocked shift. The two half factors follow directly
  from the regrouping equivalences.

## Read and left alone

Each of the following uses its steps once. Private lemmas would only move lines.

- `isAdaptedFactorization_gOne_redSwap` (`MultiBlock/RunningFactorization.lean`): the conclusion is a
  conjunction of more than ten explicit identities, each with a short verification.
- `exists_cut_factorization` (`Shift/ShiftLocalEvolution.lean`): the evolution estimate is cited; what
  remains is the division of the interaction terms by the two cuts.
- `joinedIn_sameMPOSet_collapseDiagRankOne` and `joinedIn_sameMPOSet_ancillaEndpoint_one`
  (`Shift/ShiftAncillaSymmetricPhases.lean`): three successive deformations, and the entries of one
  explicit tensor.
- `exists_charged_truncZ_endpoints_of_uniformBoundarySpanning`
  (`ControlledZ/ControlledZSimpsEndpoints.lean`): the two endpoint operators act in different places
  of one trace.
- `sum_internal_bonds_leftEdgeSpinWave`, `re_inner_pvbsMultiOpen_leftEdgeSpinWave_of_add_two_le` and
  `toEuclideanLin_pvbsMultiRing_spinWave_exact_eigenvector` (`PVBS/`): the action of each kind of bond
  on an explicit state. The open and the periodic amplitudes satisfy different identities.
- `norm_sq_starProjection_tailGroundSpace_dup_le` (`PVBS/PVBSMultiSpeciesSectorBounds.lean`): the cases
  `|q| < 1` and `|q| > 1` use different members of a pair of terms.
- `not_ge_two_mul_periodicMultiBlockSpanLength_of_blocks` and `lt_periodic_wState_poly_bound`
  (`PVBS/WStatePolynomialBound.lean`): the reduction to periodic blocks, then a count of their sector
  dimensions.
- `kitaevRingHamiltonian_unique_groundState` (`KitaevChain/KitaevRing.lean`): positivity, uniqueness,
  nonvanishing and parity form one statement, and each has its own argument.
- `not_commute_placedGaussOperator` (`CZX/Gauging/CZXGaugedMPS.lean`): one matrix entry of the
  commutator at an explicit configuration.
