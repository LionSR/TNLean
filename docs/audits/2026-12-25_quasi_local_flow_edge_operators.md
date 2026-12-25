# Edge operators in the quasi-local flow

This note records a reading of `TNLean/MPS/Symmetry/QuasiLocalFlow/` along the route from the
existence of edge operators to the invariance of the class: existence, transport by quasi-local
unitaries, uniqueness of the factor system. No statement of an existing theorem was changed, except
for the two removed duplicates below.

## One argument for limits and for explicit errors

Edge operators occur twice: with errors that tend to zero along a filter (`IsApproxEdgeFamily`, for
tensors and for the class of a sequence of ground states) and with explicit errors on one ring
(`IsEdgeFamily`, for chains of states whose number grows with the ring). The two notions are both
needed: the first allows edge operators of arbitrary bounded norm and arbitrary factor systems, the
second requires contractions and gives constants. Their proofs were separate copies of the same
argument. The estimates at one ring are now lemmas that both use.

| Estimate | Used for |
|----------|----------|
| `norm_dress_apply_sub_le`, `norm_dress_mul_sub_le` | unitaries at the two ends |
| `norm_apply_sub_smul_apply_le`, `norm_conj_conj_sub_conj` | symmetric unitaries |
| `norm_apply_sub_apply_conj_le` | moving `R g` past the first algebra |
| `abs_norm_apply_apply_sq_sub_le_of_clustering` | the vectors `R g L h φ` are not small |
| `MPSTensor.exists_mem_ballAlgebra_norm_conj_sub_le` | quasi-locality for operators on the ring |

## Removed

| Removed | Replacement |
|---------|-------------|
| `ContinuousLinearMap.norm_le_one_of_mem_unitary` | `CStarRing.norm_le_one_of_mem_unitary` (QICLean) |
| `ApproxEq.of_tendsto_norm_sub` | `norm_apply_sub_smul_apply_le` |

`RingClustering.lean` cites `exists_eigenvalue_norm_le_of_isNormal` for the gap of the transfer map
instead of reproving it, `GroundStateFlow.lean` cites `card_graphBall_cycleGraph_le`, and the
coboundary relation is turned into an equality of classes once, in `H2π_eq_of_mul_eq`.

## Read and left alone

- The two ends of an arc are already treated together: `exists_unitary_norm_sub_regionOp_le` gives one
  unitary on both balls, and `exists_contractions_norm_sub_sq_le` splits it. No step is written once
  for each end, so a reflection would remove nothing.
- The localization estimates come from QICLean (`exists_cut_spectralFlow_cycleGraph`), and
  `exists_isSymmetricCutFactorization_of_norm_sub_le` only checks its hypotheses.
- `exists_edgeOperators`, `exists_unitary_norm_sub_regionOp_le`, `exists_factorClose_of_continuousOn`:
  assembly of estimates used once; the length is in the geometry of the ring and in the constants.
- `IsSymmetricCircuit.exists_isSymmetricCutFactorization`: one induction over the layers.
- `regionOp_Icc_mulVec_mpv`: the cases are the positions of a site relative to the arc.
