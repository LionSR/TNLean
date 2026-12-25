# Weaker hypotheses and shorter proofs in the matrix product state core

## Slope of the uncle Hamiltonian wall

The slope of the squared norm of a domain wall between tensors of bond dimensions `a` and `b`
was shown to be positive for some wall when the physical dimension `d` exceeds `b ^ 2`: the letters
of the second tensor are then linearly dependent, and a relation among them gives a wall without
correlation seed. The bound on `d` came from a perturbation of full span. A nonzero wall without
seed exists as soon as `d ≥ 2`, since the seed is a linear map from walls (`d` matrices of size
`a × b`) to one such matrix (`uncleWallSeedLinear`), so it has a kernel.

| Statement | Before | Now |
|---|---|---|
| `exists_uncleWallNormSlope_pos` | `b ^ 2 < d` | `1 < d` |
| `uncleWallSlopeQuadratic_ne_zero` | a perturbation of full span | `1 < d` |
| `uncleWallSlopeQuadratic_radical_ne_top`, `uncleWallSlopeQuadratic_positive_open_dense`, `uncleWallSlopeQuadratic_zero_measure`, `uncleWallNormSlope_ae_pos` | a perturbation of full span | `1 < d` |

Removed: `uncleWallSlopeQuadratic_ne_zero_of_bond_sq_lt`,
`exists_uncleWallNormSlope_pos_of_injective_perturbation` (special cases);
`uncleWallSeed_smul_of_annihilator`, `exists_uncleWall_adjoint_annihilator`,
`card_gt_bond_sq_of_injective_perturbation` (steps of the former proof).

## Quadratic reconstruction of PGVWC07

The solution of the quadratic system over a physical window was constructed twice, for a tensor in
canonical form and for any nonzero tensor satisfying condition C1. The second contains the first,
since a canonical tensor is nonzero.

| Removed | Replacement |
|---|---|
| `exists_quadraticSolution_physicalCutWindow` | `exists_quadraticSolution_physicalCutWindow_of_isNBlkInjective` |
| `quadraticWindow_cutRank_eq` | `quadraticWindow_cutRank_eq_of_isNBlkInjective` |
| `quadraticWindowCutBases` | `prescribedOBCWindowCutBases` |
| `exists_quadraticSolution_cutSiteWindow` | `exists_quadraticSolution_prescribedOBCWindow` |
| `quadraticPhysicalCutWindow_cutSiteMatrix` | `quadraticPrescribedOBCWindow_eq_physicalCutWindow` |

The replacements in the last three rows hold for every open-boundary representation with bonds
at most `D ^ 2`, of which the minimal one is a case.

## Irreducibility next to normality

A normal family is irreducible. The separate hypothesis of irreducibility is dropped from
`exists_residualIsometryFamily_of_isTransferIdempotent_directSum`,
`isTransferIdempotent_directSumTensor_iff` and
`wordTupleSpanTop_one_of_isTransferIdempotent_directSum`.

## Proofs with a shorter argument

* `geom_sum_eventually_zero`: if `∑ c_i w_i ^ N`, with nonzero `w_i`, vanishes for all `N ≥ M`, it
  vanishes for every exponent. Take a polynomial `b` with `b(w_i) = w_i ^ (-M)`; the sum with
  exponent `k` is then a combination of sums with exponents at least `M`.
* `coeff_mul_not_eventually_zero`: no longer assumes `0 < p`; `coeff_not_eventually_zero` is its
  case `p = 1`.
* `adjoint_pow_fixed_iff_gcd`: proved first: `t ^ p - 1 = (t ^ gcd(m, p) - 1) q(t)`, no root of `q` is an
  eigenvalue, so `q` of the map is invertible;
  `adjoint_pow_fixed_of_pow_fixed` follows.
* The scaling lemmas of `Transfer/Scaling` share one identity for `∑ (c A_i)ᴴ X (c A_i)`.

## Arguments examined and left

The following long proofs were read for a shorter argument, without success: the chain of rank
bounds for bond dimension four in the periodic refinement, `isMulCocycle₃_omega`,
`d₂₃_lSymbol`, `leftHalfOperator_triple_crossing_eq`,
`isCanonicalFormII_block_toTensorFromBlocks`, `finrank_le_of_line`,
`isIrreducibleFamily_twoSiteCell_iff`, `isNBlkInjective_succ_of_cyclicSector_ne` (the version with
ideals of the matrix algebra in place of single words is as long).
