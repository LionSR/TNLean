# Long proofs of the successive construction of LVV

Landau, Vazirani and Vidick, arXiv:1307.5143v1, `algo53.tex`, lines 379--678; the modules
`TNLean/MPS/AreaLaw/GroundStateAlgorithm/`. The rational contraction modules of this directory are
not covered. No theorem of the paper changes its statement.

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
- **Leading vector in compressed coordinates** (`ViableVector/`). The passage from a compressed
  density `σ` to `Z σ Zᴴ`, its leading eigenvector and the coordinates of that vector was carried out
  in three proofs. It is one theorem now,
  `exists_leading_coordinates_of_compressed_boundary_solution_with_slack`; the exact, the
  finite-precision and the rational form apply it.
- **Errors weighted by the norms `4 L` and `2 L`** (same directory).
  `compressed_certificate_error_le` serves the two forms of the certificate, and
  `two_mul_deficit_add_boundary_le` the three proofs that needed `14 (Δ / 169)`.
- **Hypotheses of the size-trimming program** (same directory). The witness, the boundary point, the
  isometry and the tolerances of the canonical search are section variables; they were written out in
  eighteen theorems. The mathematical hypotheses are the same; some arguments change places.
- **Rational output of a leading vector** (`RationalTensor/RationalOutput.lean`). Seven theorems, for a
  general mesh, for the target error and for the exact and the coordinate form, are four with shared
  hypotheses. The removed ones are the case `δ + 2 ξ` of the target error.
- **One-dimensional left blocks** (`ViableSet/Basic.lean`). Sites with one state and the empty chain were
  treated separately. Both only use that the left block is one-dimensional.
- **Hamiltonians in cut coordinates** (`BoundaryState/`). The splitting `A ⊗ 1 + 1 ⊗ A' + K` was derived in
  the trimming estimate and in the gluing estimate; it is
  `exists_cutOperator_eq_kronecker_add_kronecker`.
- `boundaryMinimizer_spec` wrote out the definition of `IsBoundaryProgramSolution`; only
  `isBoundaryProgramSolution_boundaryMinimizer` remains.

## Read and left alone

- `exists_viable_vector_of_canonical_rational_search`: 70 of 100 lines are the conclusion, which
  records the codes, their sizes and the cost of the search. The proof cites one lemma for each part.
- `exists_trimmed_witness_chain`: one bipartite lemma, moved to the cut coordinates and back; each
  conversion is used once.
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
