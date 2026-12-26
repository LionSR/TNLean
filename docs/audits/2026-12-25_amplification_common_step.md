# Amplification: one common step for the two routes

The library proves the conclusion of Proposition 10.2 of the area-law manuscript twice: for every
gapped Hamiltonian, with Poisson clocks on the time-filtered constraints
(`amplificationBoundAt_explicit`), and for frustration-free terms, with a sweep of range
projections (`frustrationFreeAmplificationBound`). Both proofs built the typical projections, the
restoring operator, the polar correction and the entropy comparison. They differ in one step only:
the local operator `L` that takes `ζ = B (Ω ⊗ ξ)` close to its ground component and whose adjoint
nearly fixes `Ω`.

`amplifiedEstimate_of_approximate_groundProjection`
(`TNLean/PEPS/AreaLaw/AmplificationFromLocalApproximation.lean`) states what such an `L` gives.
Each route now proves only that its `L` exists. The statements of both routes are unchanged.

| Removed | Now |
|---|---|
| `norm_truncated_restoring_le` | `norm_truncated_restoring_sub_le`, which bounds the distance to the ground component and implies the old bound |
| `exists_unitary_kronecker_sub_le_of_good_realization` | `Matrix.exists_unitary_kronecker_sub_le` (QICLean) for the product `L' R₀` |
| `exists_supported_unitary_of_good_realization` | `exists_supported_unitary_sub_le`, for any operator acting on the region |
| `exists_ancilla_unitary_of_good_realization` | used once, inside the common step |
