# Long proofs of the successive construction of LVV

Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`, lines 379--678; the modules
`TNLean/MPS/AreaLaw/GroundStateAlgorithm/`. The rational contraction, gluing and search modules of
this directory are not covered. No theorem of the paper changes its statement.

## Shortened

- **One sampled step** (`SampledSuccessiveConstruction.lean`). The exact and the rational step
  repeated extension, size trimming, bond trimming, sampled error reduction and the count of factors,
  at output precisions `δ` and `δ / 2`. They now use one private step whose output precision may be
  smaller than its input precision. The rational step is this step at `δ / 2` followed by rounding.
- **Iteration over the cuts** (same file). Both inductions use one lemma: a choice of successor that
  preserves an invariant can be iterated along the chain.
- **Extension and the two trimmings** (`SuccessiveStep.lean`).
  `isViableMPS_bondTrimSet_sizeTrimmingSelection` states the first three operations for a
  nearest-neighbour chain. It serves the Gaussian and the sampled error reduction.
- **Uniform budgets** (`SuccessiveBudgets.lean`). The five bounds of
  `exists_lvvSuccessive_uniform_polynomial` follow from the closure rules of
  `IsNatPolynomialBounded`: the sum of the five quantities is polynomially bounded and dominates each.
- **Trimming radius** (`BondTrimmingBound.lean`).
  `exists_max_one_bondTrimmingRadius_lvvReferenceBond_le` replaces five conversions of the real
  bound into a bound by natural numbers.
- **Number of sampled words** (`SampledProjectorPolynomial.lean`). The degree is computed by
  `poly_growth` from the degrees of the inverse precision, of the power of the normalization and of
  the logarithm.
- `IsViable.mono_error` repeated `IsViable.mono`; one statement remains, next to the definition.

## Read and left alone

- `ManyBody.ChainInteraction.leading_bounds_of_approximate_boundary_solution`: 50 of 130 lines are
  the statement, which carries both the constants of the paper and the sharper bounds used for
  approximate solutions. The proof converts the errors to one budget and applies three estimates.
- `ManyBody.ChainInteraction.isViable_sizeTrimmingSelectionWith`: the marginal of the witness is a
  density, a net point is near it, and the leading vector of the program at that point is viable.
- `re_inner_normalized_chainTrim_le`: passage to cut coordinates, then one bipartite estimate.
- `one_sub_le_measureReal_sampledProjector`: two failure events, one tail bound for each.
- `positiveChainGaussianApproximant_spec`: quadrature error plus propagator error, then the rank of
  a sum.
- `exists_sampledProjectorLetterBound_logarithmic_explicit_slope`: the slope is part of the
  statement, so the computation of the constant cannot be replaced by a degree.
- `exists_uniform_positive_chain_successive_accuracy`: the padded chain and the choice of the
  accuracy; each step is used once.
