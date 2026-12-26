# Shorter proofs in the graph and square-lattice tensor files

This note lists the public declarations removed or restated together with the proofs that no longer
need them. No hypothesis was added and no conclusion was weakened.

## Edge scalars on a connected graph

`exists_edgeScalars_of_connected` was proved by deleting a vertex and transferring edges to the
remaining graph. It now follows from the observation that oriented incidence products form a
subgroup of the vertex scalars, which contains `c` at `u` times `c⁻¹` at `v` for adjacent and hence
for all `u`, `v`. The statements of `exists_edgeScalars_of_connected` and
`prod_orientedIncidence_eq_one` are unchanged.

Removed from `TNLean/PEPS/Graph/Region/EdgeScalarSolve.lean`:

| Removed | Replacement |
|---------|-------------|
| `incVertex`, `sigmaSwap`, `prod_incVertex_endpoint` | `prod_incident_eq_prod_edge`, now for every commutative monoid, and its additive form `sum_incident_eq_sum_edge` |
| `liftEdge`, `liftEdge_ne_fst`, `liftEdge_ne_snd`, `restrictEdge`, `v0Inc`, `incEquiv`, `edgeScalarUnit_incEquiv`, `prod_free_eq`, `v0Inc_pair`, `v0Inc_subsingleton`, `edge0`, `edge0_inc_v0`, `edge0_inc_w0`, `edge0_v0Inc`, `v0Inc_prod_ne`, `v0Inc_prod_w0`, `orientedIncidence_split`, `orientedIncidence_v0`, `unit_at_v0`, `unit_at_w0`, `exists_edgeScalars_aux` | none; they served only the vertex deletion |

## Horizontal blocking of square-lattice tensors

The unitary, isometry and blocking hypotheses repeated in five theorems are now the structure
`IsPEPSHorizontalBlocking`, and `IsPEPSBoundaryRFP` extends it by `tr(B B†) = 1`. The following take
one hypothesis of that form, with the tensor and the matrices implicit:
`conj_physClose2_localBoundaryMPOTensor_eq_kronecker`,
`physTraceTransfer_sq_localBoundaryMPOTensor_eq_smul`, `trace_insert_eq_one_of_isRFPViaTS`,
`isPEPSBoundaryRFP_rescaled_of_blocking`, `localBoundaryMPOTensor_rescaled_isRFPViaTS_of_blocking`.
