# One theorem for programs on a merge tree?

The three algorithms of arXiv:1602.08828v2 in
`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/QueryProgram/` (low density of states, Theorem 6.3;
degenerate gapped ground space, Theorem 6.1; frustration-free chains) run a program on a balanced
tree of intervals and then refine the space at the root. This note asks how much of the three proofs
is one argument.

## The specification: already one theorem

| Step | Common statement | Low density | Degenerate gapped | Frustration-free |
|------|------------------|:---:|:---:|:---:|
| Values, bonds and cost of the program on the tree | `genericMergeTreeProgram`, `energyMergeTreeProgram` and their lemmas | yes | yes | yes, without energies |
| Failure probability `β` at a node gives `(L - 1) β` at the root | `energyTree_joint_failure_le` | yes | yes | the version without energies |
| Refinement at the root and Ritz vectors | `treeFilterRitzProgram` and its lemmas | yes | yes | proved separately for one vector |

"A specification at each node gives a specification of the tree" is therefore proved once. What is
left in `valid_oracle_soft_ld_tree_good` and `valid_oracle_dg_tree_good` is the choice of the
parameters and the estimate at one node. The estimates at a node are different: the low-density node
samples once and applies words of length `⌈log_D s⌉`, the degenerate node samples `⌈log_D s⌉ + 1`
times and applies words of length one. The second scheme is needed for a polynomial cost
(`docs/paper-gaps/alvv16_approximation_parameters.tex`), so the nodes should not be unified.

## The cost: one calculus instead of one theorem

A statement "node cost at most `C s^a` implies polynomial total cost" would be a multiplication by
`L`. The length of the three cost proofs came from elsewhere: each carried the constants of about ten
parameters through every sum and product. The constants play no role in the theorems, only the
exponents do.

`IsPolyBigO X a f` is Mathlib's `f =O[⊤] X^a`: `f ≤ C X^a` with one constant for all instances.
Degrees add under products and take the maximum under sums, and the tactic `poly_growth` computes
the degree of an expression from those of its atoms. The low-density algorithm uses `IsExpBigO` for
the parameters that grow exponentially and `=O[⊤]` for the exponents. The latter are bounds by `Λ^a
(log Λ)^b` in two scales, so `poly_growth` does not apply to them. For the degenerate gapped
algorithm the proof is now:

1. the degree in `L + 2` of each parameter, on the type `DGCostData` of instances: sample size
   `p_r + 1`, inverse trimming radii `2 p_r + 2` and `2 p_r + p_δ + 5`, number of steps `2`, bond
   dimension of the output `6 p_r + 2 p_δ + 12`, bond dimension of the operators `P_B`;
2. the cost as a polynomial in the parameters, of degree at most `max (3 P + 40 t) (3 F + 10 t)`
   (`isPolyBigO_dgAlgorithm_cost`).

The statements of `dgAlgorithmCostBound_le_poly` and `exists_dgAlgorithmProgram_success_poly_cost`,
with their exponents, are unchanged.

| Removed intermediate estimates | Replaced by |
|---|---|
| `one_le_add_two_pow`, `pow_add_two_mono`, `le_mul_add_two_pow_of_const`, `mul_le_mul_add_two_pow`, `pow_le_mul_add_two_pow`, `ceil_le_mul_add_two_pow` | closure rules of `IsPolyBigO` |
| `dg_sampling_size_le_poly` | `DGCostData.isPolyBigO_sampleSize` |
| `dgTree_step3_bout_le_poly` | `DGCostData.isPolyBigO_refinement`, `DGCostData.isPolyBigO_trimRadius_inv` |
| `dgTree_node_and_loop_bonds_le_poly`, `dgMergeNodeCost_le_mul_pow`, `dgStep3Cost_le_mul_pow`, `max_mul_energyEstimateCost_le_mul_pow`, `dgAlgorithmCostBound_assemble_poly`, `dgAlgorithmCostBound_le_poly_of_bounds` | `isPolyBigO_dgAlgorithm_cost` |
| `dg_log_inv_beta_le` | `dgAlgorithm_inv_sq_beta_bounds`, which states the same bound |

## Left for later

- **Frustration-free cost** (`FFTreeCostBounds.lean`, `FFTreeMergeCostBounds.lean`). The same calculus
  applies. The exponents contain an arbitrarily small `ε`; with the scale `X = (L + 2)^{1/N}` they
  are natural numbers, so no second predicate is needed. These files are being changed in other work.
- **Frustration-free refinement**. The last step repeats `eval_treeFilterRitzProgram_of_valid` for one
  vector.

## Read and left alone

- `exists_dgAlgorithmProgram_valid_oracle_spec` and `exists_ldAlgorithmProgram_valid_oracle_spec`
  apply the tree theorem twice, first to the honest oracle to obtain inequalities between the
  parameters, which do not depend on the oracle. Stating those inequalities as separate lemmas
  repeats the list of parameters once more and saves nothing.
- `forallQueries_isBondBounded_energyMergeTreeProgram_of_valid`, `energyTree_joint_failure_le` and
  `isIntervalOpenMPS_adjacentIntervalMerge`: about half of each is the statement, and the proofs are
  one induction, one application of the tree theorem, and one computation with coordinates.
