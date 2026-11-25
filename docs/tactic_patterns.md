# Tactic Pattern Ledger

### Destructuring large existentials in let-heavy goals — candidate (2026-11-18)

- **Seen:** Seven slow `MPS/AreaLaw` proofs: `PhysicalLDTree`,
  `DyadicRegionalLowDensityFamily`, `CanonicalLowDensityFamily`,
  `PhysicalDGCanonicalApproximation`, `PhysicalLowEnergyFamily`,
  `SharpRegionalScalarBudgets` and `SharpRegionalLowDensityFamily`.
- **Pattern:** `obtain ⟨...⟩ := f args` on a family whose statement has many `let`
  binders type-checks the instantiated statement, and inside a large dependent goal
  each `obtain` also re-checks the goal; profiles showed 1–2 s per step. Binding first,
  `have hf := f args` and then `obtain ⟨...⟩ := hf`, halves that. Inside a large goal,
  `refine h.elim fun x hx ↦ ?_` with projections `hx.1`, `hx.2.1`, … avoids the goal
  check altogether; `PhysicalLDTree` went from 30 s to 17 s.
- **Related:** when an `ActualClippedPolynomialFamily` decomposition is passed to the
  nested Chebyshev filter, the coordinate types `ManyBody.RegionConfig β J` and
  `J → Fin q` agree only after unfolding; `have hconj := hM.2; with_reducible exact hconj`
  stops the unifier from unfolding the continuous-linear composition instead.
- **Abstraction:** none yet; a lint or a short `obtain`-like macro that eliminates and
  projects could follow if new slow modules show the same profile.

### Extending mixed-path identities to the endpoints — candidate (2026-11-17)

- **Seen:** The integral-average formula and local commutation in
  `MPS/Symmetry/MPOSymmetry/MixedPath/MPO/MixedWeakHopfAverage.lean` hold first on `(0,1)`.
- **Pattern:** Both sides are continuous, so `Set.EqOn.closure` and `closure_Ioo`
  extend the identities to `[0,1]`. Use this existing Mathlib theorem instead of
  separately constructing a closed equalizer and applying `closure_minimal` each time.
- **Decision:** No custom tactic or new generic topological lemma is needed.
- **Notes:** The older parent-commutation module has the same pattern and was
  intentionally left unchanged during the concurrent #10763 work. The scoped
  tactic-pattern scan reported only existing repetitions outside the new modules.

### Sitewise tensor powers of a one-site matrix — promoted (2026-11-16)

- **Seen:** five local definitions of the configuration-indexed product
  `∏ n, V (s n) (t n)`: `MPOTensor.sitewisePhysicalMatrix` (MPDO, MPU, Symmetry and
  RFP, 36 files), `MPOTensor.sitewiseMatrixFamily` (site-dependent factors), and the
  MPU copies `chainPower`, `siteProduct` and `rectangularProduct`, each with its own
  multiplication, identity, adjoint and isometry lemmas.
  The earlier candidate entry "sitewise Kronecker power in configuration
  coordinates" (2026-10-06) recorded the first two MPU copies, `siteProduct` in
  `MPU/FundamentalTheoremGates.lean` and `chainPower` in
  `MPU/Examples/ShiftStrictEquivalence.lean`; this entry supersedes it.
- **Abstraction:** `Matrix.piKronecker` (`QICLean/Algebra/Kronecker/PiKronecker.lean`,
  QICLean dependency), the Kronecker product of a finite family of matrices: a constant
  family `fun _ : Fin N ↦ V` for one factor at every site, a general family for
  site-dependent factors, with `Matrix.piKronecker_apply`, `Matrix.piKronecker_mul`,
  `Matrix.IsIsometry.piKronecker`, `Matrix.IsUnitaryBetween.piKronecker` and
  `Matrix.piKronecker_mem_unitaryGroup`. The local definitions and their duplicated
  lemmas are deleted; the lemmas that remain are named after `piKronecker`.
- **Notes:** The products of identity entries in the deleted proofs close with
  `simp [Finset.prod_boole, funext_iff]`, the idiom of the PEPS and circuit files.
  The earlier parallel definitions of the shared layer (a tensor power, a Kronecker
  product over `Fin N`, a rectangular one and a product operator) are merged into
  `Matrix.piKronecker`.
- **Remaining case:** `MPOTensor.sitewise_prod_conjTranspose_mul_self`
  (`MPS/MPDO/CyclicActiveSector/LemmaC5CaseI.lean`) still restates the isometry of a sitewise product in
  entrywise form; it is a candidate for `Matrix.IsIsometry.piKronecker`.

### Disjoint summands of `Fin (m + n)` — promoted (2026-11-16)

- **Seen:** `MPS/Symmetry/MPOSymmetry/MixedPath/Joint/JointMixedEndpointEdgeFactors.lean`,
  `MixedEndpointEmbedding.lean`, `MixedEndpointSwap.lean`,
  `MPS/MPU/Circuit/Merging/SingleSiteCircuit.lean` and the former `Circuit/ZeroRegisterConjunction.lean`,
  now QICLean's `Circuit/Protocol/ZeroRegister/Conjunction.lean` (five copies, found by `scripts/tactic_pattern_scan.py` over the MPO-symmetry modules).
- **Pattern:**
  ```lean
  intro h
  have hval := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega
  ```
  proving `Fin.castAdd n a ≠ Fin.natAdd m b`.
- **Abstraction:** `Fin.castAdd_ne_natAdd` and `Fin.natAdd_ne_castAdd` in
  QICLean's `Algebra/FinCastAddNatAdd.lean` (moved from TNLean); all five call sites use them.
- **Notes:** Net line delta +18 across the seven Lean files: the call sites lose
  23 lines and the new module with its imports adds 41. The gain is one statement
  of the fact instead of five proofs of it.
- **Decision:** A lemma removes the duplication; no tactic is needed.

### Regional lift and inclusion of sites — promoted (2026-11-03)

- **Seen:** `Circuit/EntropySupport.lean` (deleted), `MPS/AreaLaw/LowEnergyAlgorithm/RegionalFactors/SelectedMiddleData.lean`,
  and the native middle approximation in `MPS/AreaLaw/LowEnergyAlgorithm/MPO/SoftGeneratedMiddleApproximation.lean`.
- **Pattern:** Compare the entries of a regional local lift with placement
  along the inclusion of the same sites, then identify the exterior matching
  condition with agreement away from the inclusion.
- **Helper:** `ManyBody.placeAlong_subtype` in QICLean `ManyBody/Sites/PlaceAlong.lean`.
- **Decision:** The existing coordinate identity is stated once and reused;
  the support characterization and selected singleton calculation retain their
  mathematical statements.

### Matrix positivity on the Euclidean operator space — promoted (2026-10-29)

- **Seen:** `MPS/AreaLaw/ChebyshevAGSP/HighEnergyMass.lean`, `ProjectionEnergy.lean`,
  `LowSpectrumGap.lean`, and `Robustness.lean`.
- **Pattern:** Combine `Matrix.isPositive_toEuclideanLin_iff` and
  `ContinuousLinearMap.isPositive_toLinearMap_iff` to transport a matrix order bound.
- **Abstraction:** `Matrix.PosSemidef.isPositive_toEuclideanCLM` in
  `QICLean/Spectral/Filter/EnergyTruncation.lean` (QICLean dependency); all four repeated
  positivity proofs use it.
- **Decision:** A mathematical transport lemma removes the repeated coercion proof.

### Exponential weights and energy windows — candidate (2026-10-29)

- **Seen:** `MPS/AreaLaw/Spectral/SpectralTail.lean` and `GroundStateTail.lean`.
- **Pattern:** Express a Hermitian exponential and a threshold projection in
  the scalar functional calculus, multiply there, and apply `norm_cfc_le`.
- **Abstraction:** `Matrix.IsHermitian.exp_real_smul_eq_cfc` centralizes the
  exponential identity. The high and low weight bounds are public lemmas in
  `SpectralTail.lean`; a future ownership cleanup can move these general
  matrix results to QICLean together with the adjacent weighted-projection API.
- **Decision:** Mathematical lemmas suffice; no new tactic is needed.

### Overlap and residual of a vector near a unit target — candidate (2026-11-04)

- **Seen:** `MPS/AreaLaw/ChebyshevAGSP/VariableWindowRefinement.lean`,
  `Initialization.lean` and `FrustrationFreeMPSApproximation.lean`.
- **Pattern:** From `‖x‖ = ‖φ‖ = 1` and `‖x - φ‖ ^ 2 ≤ c`, expand `norm_sub_sq`,
  compare the real part with `Complex.re_le_norm`, and conclude
  `1 / 2 ≤ ‖⟪φ, x⟫_ℂ‖`; bound `‖x - ⟪φ, x⟫_ℂ • φ‖` by the norm of the projection
  onto `(span {φ})ᗮ`.
- **Abstraction:** A proposed lemma giving both the overlap lower bound
  `1 - ‖x - φ‖ ^ 2 / 2 ≤ ‖⟪φ, x⟫_ℂ‖` and the residual bound, for use with
  `Matrix.exists_phase_normalized_filter_output`.
- **Notes:** Two occurrences of each half; promote at the third.

### Dimension and gap bounds from an actual excitation — candidate (2026-11-04)

- **Seen:** `MPS/AreaLaw/ChebyshevAGSP/SharpPerCutApproximation.lean`
  (`aklv_chain_dimension_and_gap_bounds`) and
  `FrustrationFreeMPSApproximation.lean`
  (`aklv_frustrationFree_dimension_and_gap_bounds`, ground energy zero).
- **Pattern:** Two spectral values give `2 ≤ q` and a nonempty chain; the
  gapped-ground-state predicate then gives `g ≤ 1`.
- **Abstraction:** Derive the frustration-free statement from the general one at
  `μ = 0`, or move the general one beside
  `ManyBody.BondInteraction.gap_le_one_of_nonneg_of_le_one`.
- **Notes:** Kept separate while the general file was being edited elsewhere.

Living registry of repeated proof patterns, maintained under the process in
[`docs/tactic_development.md`](tactic_development.md). Agents and contributors:
**consult the promoted section before writing proofs; append candidates when
you meet repetition; promote when the criteria are met.**

Entry format:

```markdown
### <short-name> — <status>
- **Pattern:** the repeated tactic block (fenced code)
- **Seen:** N occurrences (representative `file:line` list, or scanner output date)
- **Abstraction:** the promoted declaration, or the proposed one for candidates
- **Notes:** goal shape, caveats, line delta after refactor
```

Statuses: `candidate` (recorded, below promotion threshold or not yet
implemented), `promoted` (abstraction exists; call sites refactored),
`retired` (abstraction removed), `rejected` (examined and deliberately not
abstracted — record why, so it is not re-proposed).

---

## Promoted

### Even-family adjoint equality from time-reversal invariance — promoted (2026-11-16)

- **Seen:** four five-line `have hEq` blocks deriving `mpo U N = mpo (physicalAdjointTensor U) N`
  on even lengths from `hTR : ∀ N, 1 < N → Even N → mpo U N = (mpo U N)ᴴ`, in
  `MPS/MPU/Symmetry/TimeReversal/CanonicalTwistedTransfer.lean`, `SuppliedFourSpinSourceComparison.lean`,
  `TimeReversalLocalNecessity.lean` and `TwoSiteStandardFormSourceCuts.lean`.
- **Abstraction:** none needed; the existing `mpo_physicalAdjointTensor_eq_conjTranspose` gives
  the term `fun N hN heven ↦ (hTR N hN heven).trans (mpo_physicalAdjointTensor_eq_conjTranspose
  U N).symm`, now used at all four sites.
- **Decision:** a term-mode composition of an existing lemma is the weakest mechanism; no new
  lemma or tactic.
- **Net line delta:** −8 Lean lines (four 5-line blocks → 3-line terms; #10700).

### Polynomial AKLV threshold above the logarithmic one — promoted (2026-11-15)

- **Pattern:** From `0 < g ≤ 1`, `0 ≤ E0` and `(1024/g)*(E0/g+1) ≤ t`, derive
  `aklvLogarithmicThreshold g ≤ t` by `aklvLogarithmicThreshold_le_div` and
  `nlinarith` with the positivity of `E0/g` and `1024/g`.
- **Helper:** `aklvLogarithmicThreshold_le_of_polynomial` in
  `MPS/AreaLaw/ChebyshevAGSP/PhysicalRobustness.lean`.
- **Occurrences:** Three polynomial-threshold corollaries, two in
  `AKLV/PhysicalRobustness.lean` and one in `AKLV/ClippedFilter.lean`, now use
  the helper.
- **Decision:** The common content is a scalar inequality, so a lemma replaces
  the repeated four-line argument.

### Reduced coordinate heights from a common denominator — promoted (2026-11-04)

- **Pattern:** Convert a common Gaussian-integer denominator and a norm bound
  into a decoded height bound, then use `decode_height_iff` to obtain heights
  of the two rational fractions actually stored in the code.
- **Helper:** `RationalComplexCode.coordinate_heights_of_common_denominator`
  in `MPS/AreaLaw/GroundStateAlgorithm/RationalTensor/RationalCodeHeights.lean`.
- **Occurrences:** Eight conversions in
  `BoundarySDP/WeightedTransferAccumulationBounds.lean`,
  `ContractionIntermediateBounds.lean`, `WeightedTransferBounds.lean`,
  `RationalAccumulationBounds.lean`, `WeightedOverlapBounds.lean`, and
  `RationalLocalEnergyBounds.lean` now use the helper.
- **Decision:** The conversion is a mathematical consequence of denominator
  and norm control, so a lemma replaces the repeated two-step argument.

### Left compressed Hamiltonian norm bound — promoted (2026-11-04)

- **Pattern:** From `h.hamiltonian = HL + B`, `‖h.hamiltonian‖ ≤ 2L`, and `‖B‖ ≤ 2L`,
  derive `‖HL‖ ≤ 4L` and pass the bound through restriction to the left cut,
  tensoring with the bond identity, and isometric compression.
- **Helper:** `ManyBody.ChainInteraction.leftObjective_norm_bounds` in
  `MPS/AreaLaw/GroundStateAlgorithm/ViableVector/CompressedSolutions.lean` returns the
  full-chain and cut-and-bond objective bounds. Existing
  `l2_opNorm_isometricCompression_le` gives the compressed bound.
- **Occurrences:** Seven repeated arguments in the split modules
  `SizeTrimming/CompressedSolutions.lean`, `ApproximateCertificates.lean`,
  `RationalSearch.lean`, and `LeadingVectorPrecision.lean` now use the helper.
- **Decision:** The common content is a norm estimate, so a mathematical lemma
  removes the duplication without introducing a tactic.

### Spectral tolerances from cone-order bounds — promoted (2026-11-04)

- **Pattern:** Convert tolerances of size
  `Δ / (129792 * L * nMax)` into the realized inequalities
  `2 * n * ε ≤ Δ / (64896 * L)`, using `n ≤ nMax`, and similarly for the
  auxiliary cone order.
- **Helper:** `fullyApproxSDP_scaled_errors_of_order_bounds` in
  `MPS/AreaLaw/GroundStateAlgorithm/BoundarySDP/ErrorBudgets.lean`.
- **Occurrences:** The general LVV margin theorem and the physical uniform-certificate
  theorem in `SizeTrimming.lean`; the helper treats both cone orders simultaneously.
- **Decision:** The scaling is a mathematical lemma.  It replaces repeated denominator
  positivity and nonlinear-arithmetic arguments; no tactic is introduced.

### Full short-interval size bounds — promoted (2026-11-03)

- **Pattern:** Bound the full interval dimension by `q ^ width`, then use
  its orthonormal basis to obtain the recorded weighted-rank bound. The
  physical leaf count also compares `q ^ (4 * ell)` with `D ^ 6 * s ^ 3`.
- **Helpers:** `interval_top_dimension_and_rank_bounds` in
  `MPS/AreaLaw/LowEnergyAlgorithm/IntervalTrimming/IntervalGenerators.lean` and the Mathlib-only
  `Nat.viable_tree_leaf_count_le` in QICLean's `Analysis/ViableNodeLeafCount.lean`.
- **Refactored occurrences:** `IntervalSamplingTree.lean`,
  `PhysicalDGIntervalTree.lean` and `PhysicalDGInterleavedTree.lean` use the
  corresponding helper without changing public signatures. The actual
  canonical sampled-tree invariant and its physical data construction
  reuse these same lemmas.
- **Decision:** Physical-coordinate dimension and recorded-rank reasoning
  stays in TNLean; pure natural-number arithmetic belongs to QICLean.
  Neither helper assumes viability, and no new tactic is needed.


### Retaining the same calibrated physical parameters — existing construction (2026-11-03)

- **Seen:** `PhysicalDGInterleavedFamily.lean`, `PhysicalDGInterleavedIteration.lean`,
  `PhysicalDGInterleavedNode.lean` and `PhysicalDGInterleavedTree.lean`.
- **Pattern:** Unpack the shared scalar and reference data, retain their bounds,
  and introduce the local names for the reference estimate. The scanner matches
  the type exposure and tuple introduction in the earlier three consumers.
- **Reuse:** `exists_physical_dg_interleaved_filter_family` constructs the analytic
  parameters once. The iteration, sampled node and tree retain those same data;
  none repeats the tail, suppression or reference proof.
- **Decision:** This is forwarding through different mathematical conclusions,
  not repeated analytic reasoning. No tactic is introduced. The tree omits
  unnecessary type-exposure steps for the count and sampling size. The stronger
  constructions also retain the ordered-word bounds of their same family;
  the former public conclusions are projections of those shared proofs.

### Lower bound for the interleaved logarithmic scale — promoted (2026-11-03)

- **Pattern:** Derive `1 ≤ 1 + log m + log (1/g) + log (1+w)` from
  `m ≥ 2`, `0 < g ≤ 1`, and `w ≥ 1` by logarithm monotonicity.
- **Helper:** `Real.one_le_interleaved_log_scale` in
  `MPS/AreaLaw/LowEnergyAlgorithm/DegenerateGround/InterleavedFilterParameters.lean`, previously private.
- **Occurrences:** the count and width estimates in that module and the
  actual cutoff estimate in `InterleavedFilterSuppression.lean`.
- **Decision:** Expose the existing mathematical lemma with its unchanged
  statement and proof; the new consumer reuses it directly.

### Nonempty bond from a trace-one matrix — promoted (2026-10-31)

- **Pattern:** `have ha : a ≠ 0 := by intro ha; subst a; simp at htr` followed by
  `let : NeZero a := ⟨ha⟩`, where `htr : Matrix.trace ρ = 1`.
- **Helper:** `Matrix.neZero_of_trace_eq_one` in
  `TNLean/MPS/CanonicalForm/FixedPointApproximation/SecondOrderOverlap.lean`.
- **Occurrences:** about ten Preparation modules, and seven sites in
  `UncleGroundGram.lean`, `UncleNormGrowth.lean` and `UncleFiniteGaplessness.lean`,
  all now one `have : NeZero a := Matrix.neZero_of_trace_eq_one htr`.
- **Decision:** The lemma stays in `SecondOrderOverlap.lean` because that module is
  near the changed-module compile-time limit; the parent-Hamiltonian modules import it.
  A move to a leaf algebra module is a later cleanup.

### Positive dimensions of canonical blocks — promoted (2026-10-30)

- **Pattern:** `let : NeZero (h.dim k) := ⟨(h.dim_pos k).ne'⟩` before using a
  canonical block as a tensor of positive bond dimension.
- **Helper:** the instance `MPSTensor.PGVWC07CanonicalFormData.neZero_dim` in
  `TNLean/MPS/CanonicalForm/TranslationInvariant.lean`.
- **Occurrences:** two in `WeightedCanonicalSectors.lean` and one in
  `WeightedCanonicalPhysicalLimit.lean`, all removed; the two local `have`s in
  `TNLean/MPS/Examples/PVBS/WStateCanonicalBound.lean` are now redundant.
- **Decision:** An instance lets typeclass search supply positivity for every
  block, instead of a local assumption at each use.

### One-site MPO blocking as physical relabeling — promoted (2026-10-29)

- **Pattern:** Expand one-site blocking into singleton words and identify
  its decoded physical letter with the original alphabet.
- **Defined in:** `MPS/Operator/Product/PhysicalBlocking.lean`,
  `MPOTensor.blockTensor_one_eq_reindexPhysical`.
- **Refactored occurrences:** remove the identical private helpers from
  `IdentityIndex.lean` and `InjectiveSourceIndex.lean`; both use the public
  theorem, as does the new exact coarse-rank proof.
- **Notes:** This is an actual MPO blocking identity at its existing owner;
  no deprecated aliases or additional matrix layer is introduced.

### Conjugating a rectangular unitary identity — promoted (2026-10-29)

- **Pattern:** Commute entrywise complex conjugation with the adjoint and
  matrix multiplication, then transport the two identities `Aᴴ * A = 1`
  and `A * Aᴴ = 1` through conjugation.
- **Seen:** The two gates in `TwoSiteStandardFormData.mapStar` in
  `MPS/MPU/StandardForm/ConjugationSymmetry.lean`, and the supplied source gate in
  `IsMPUCanonicalFormII.exists_local_conjugation_gauges` in
  `MPS/MPU/StandardForm/ConjugationSourceFactors.lean`.
- **Abstraction:** `Matrix.IsUnitaryBetween.map_star` in
  `MPS/MPU/StandardForm/ConjugationSymmetry.lean` transports both identities at once.
- **Notes:** No new matrix predicate or parallel standard-form structure was
  introduced. The supplied half factors and gates are conjugated directly.

### Adjoint simplicity from the canonical rank product — promoted (2026-10-29)

- **Pattern:** Convert simplicity to `r*ℓ=d*d`, exchange the ranks under
  physical adjunction and convert back using canonical form II.
- **Defined in:** `MPS/MPU/Simple/SourceFactorsPhysicalAdjoint.lean`,
  `IsMPUCanonicalFormII.isMPUSimple_physicalAdjointTensor`.
- **Refactored occurrences:** the private helper in
  `InverseCompatibleFamilyProperties.lean` and the inline proof in
  `Index.lean`; both now use the theorem. The supplied Y-Gram and adjoint
  factor constructions also use it, eliminating an adjoint-simplicity premise.
- **Notes:** The theorem derives the premise from actual canonical data;
  it does not introduce a new admissibility predicate or a witness supplier.

### Faithful bipartite matrix embeddings — promoted (2026-10-29)

- **Pattern:** Convert a left or right Kronecker embedding through ordered
  bipartite finite-region coordinates and then into the quasi-local algebra.
  Previously the local-inclusion identity and inverse-equivalence cancellation
  were written separately for both factors at each use.
- **Defined in:** `QCA/QuasiLocal/BipartiteQuasiLocalEmbedding.lean`, the canonical
  `bipartiteMatrixToQuasiLocalObservable`, its injectivity and left/right
  evaluation and full-factor range theorems.
- **Refactored occurrences:** `QCA/SupportAlgebra/SupportAlgebraGeneration.lean`,
  `QCA/SupportAlgebra/CanonicalAdjacentSupportGeneration.lean`, and the direct shift-image
  calculations in `QCA/SupportAlgebra/GNVWShift.lean`. The actual finite-image range identity
  is exposed once as
  `evenPairLocalImage_map_bipartiteMatrixToQuasiLocalObservable`.
- **Status:** Source-written helper promotion, with hosted elaboration pending;
  no local Lean invocation. No new support predicate or alternate local image
  is introduced.

### Identity site translation — promoted (2026-10-28)

- **Pattern:** Unfold the matrix of a site permutation and rewrite the identity
  laws of its two group homomorphisms.
- **Helper:** `Matrix.sitePermMatrix_one` in `TNLean/Lattice/SiteSymmetry.lean`;
  moved to QICLean as `ManyBody.sitePermOp_one` in
  `QICLean/ManyBody/Sites/Relabel.lean`.
- **Occurrences:** the arbitrary-observable ground-space power formula in
  `TranslationGroundSpace.lean`, and the two translation-orbit arguments in
  `TranslationFiniteOrbitCommutator.lean`.
- **Decision:** The third occurrence across two files was replaced by the same
  identity lemma. The statement records the mathematical unit law directly.

### From a support budget to an anchor budget — promoted (2026-10-28)

- **Pattern:** An index whose chosen anchor is a site has support containing that
  site. Monotonicity of finite sums of nonnegative weights therefore bounds the
  anchor sum by the support sum.
- **Helper:** `sum_weight_anchor_le_of_support_budget` in
  `TNLean/Lattice/GraphDegreeGrowth.lean`; moved to QICLean in
  `QICLean/ManyBody/Dynamics/GraphGrowth.lean`.
- **Refactored occurrences:** the two-dimensional basis sum in `LowEnergyBasisUniform.lean`,
  the arbitrary-dimensional sum in `LowEnergyBasisUniformGeneral.lean`, and
  the actual truncated-term sum in `LowEnergyBasisTruncatedUniform.lean`.
- **Decision:** The 2026-10-28 scan found the third occurrence. The common
  inequality is stated for arbitrary nonnegative real weights; the applications
  specialize it to the original interaction norms.

### Norm of a ground-space compression — promoted (2026-10-28)

- **Seen:** `Lattice/LowEnergyBasisConstruction.lean`,
  `Lattice/LowEnergyBasisUniform.lean`, and the normalization of the general
  recursive basis theorem in `Lattice/LowEnergyBasisUniformGeneral.lean`.
- **Pattern:** Restrict a ground compression to its invariant ground eigenspace,
  compare its operator norm with the ambient compression, and then with the
  original term norm.
- **Helper:** `norm_groundSpaceCompression_le` in
  `TNLean/Lattice/LowEnergyBasisConstruction.lean`; moved to QICLean, where the
  ground compression is a `subspaceCompression` and the bound is the
  `subspaceCompression` norm lemma.
- **Decision:** The normalized basis arguments use this mathematical norm bound
  rather than repeat the subspace coercion and operator-norm calculation.

### Retained vectors in nested operator ranges — promoted (2026-10-28)

- **Pattern:** from `P * Q = Q` and `Q φ = φ`, deduce `P φ = φ`, previously
  proved by substituting the second equality into the first matrix action.
- **Abstraction:** `Matrix.toEuclideanLin_eq_of_mul_eq`
  in `QICLean/Spectral/LowEnergy/HierarchicalProjection.lean` (QICLean dependency).
- **Call sites:** the compressed-window and child-projection arguments in
  `FinalStateEnergy.lean`, and the child and closing-window arguments in
  `HierarchyNesting.lean`. The matrix identities still state the particular
  nesting relation; the common argument on retained vectors is shared.

### Diameter of a chain support in graph distance — promoted (2026-10-28)

- **Pattern:** Convert the range condition of `ChainSupport L R` to an upper
  bound on the path-graph distance between two sites of the support.
- **Defined in:** `QICLean/ManyBody/Sites/Lattice/Chain.lean` (QICLean dependency),
  `ManyBody.ChainSupport.edist_le`.
- **Refactored occurrences:** the former chain propagation and localization proofs
  (the localization one now in QICLean's `ManyBody/Dynamics/GraphLocalization.lean`)
  and the finite-support numerical
  propagation proof in `MPS/AreaLaw/ProjectorFactorization/LiebRobinson.lean`;
  the TNLean copy of the lemma was deleted in favour of the QICLean one.
- **Notes:** The existing private proof is now a public theorem; the new
  propagation estimate uses it instead of repeating the conversion to natural
  distance. The mathematical range condition is unchanged.

### Eventual equality of scalar cocycle classes — promoted (2026-10-29)

- **Pattern:** transport eventual equality of `H2π` classes to eventual coboundary
  ratios using the same pointwise equivalence.
- **Defined in:** `QICLean/Algebra/Cohomology/CocycleCohomology.lean` (QICLean dependency),
  `eventually_H2π_eq_iff_isMulCoboundary₂_div`, a direct application of Mathlib's
  `Filter.eventually_congr` to the existing scalar-cocycle equivalence.
- **Refactored occurrences:** nine conversions in `CompactMinimalClassStability`,
  `ExactGroundPathTransferClass`, `LocalInvariantCompression`,
  `StationarySupportedDensityPhaseInvariance`, `UnitalSupportedPathInvariance`,
  and `SupportedDensityPhaseInvariance`. Both directions use the same theorem;
  public hypotheses and conclusions are unchanged.
- **Validation status:** the original head `9e813c1d3` passed hosted strict
  checks for all seven changed modules. Current-main integration is written
  without local Lean builds; refreshed-head validation and repository integration
  remain pending, tracked in issue #10258.

### Matrices of submodule orthogonal projections — promoted (2026-10-26)

- **Pattern:** Form `Matrix.toEuclideanLin.symm W.starProjection.toLinearMap`
  and prove that it is Hermitian and idempotent, either separately or by
  transporting `isStarProjection_starProjection` through `Matrix.toEuclideanCLM`.
- **Defined in:** `QICLean/Analysis/Projection/MatrixStarProjection.lean` (QICLean dependency),
  `Submodule.starProjectionMatrix`, `Submodule.isStarProjection_starProjectionMatrix`,
  and the evaluation lemma `Submodule.toEuclideanLin_starProjectionMatrix`.
- **Refactored occurrences:** six existing modules:
  `MPS/Tensor/VaryingBond/SequentialTruncation.lean`,
  `MPS/AreaLaw/ViableSet/Basic.lean`,
  `MPS/ParentHamiltonian/QuasiLocalState/PrimitiveQuasiLocalUniqueness.lean`,
  `MPS/FundamentalTheorem/Compression/StationarySplitting.lean`,
  `PEPS/ParentHamiltonian/Placement/CoordinateRangeProjector.lean`, and
  `PEPS/ParentHamiltonian/Region/RegionParentInteraction.lean`.
- **Notes:** The helper keeps the linear-map definition used by rank and range
  calculations. Public wrappers retain their existing linear- or continuous-map
  definitions for downstream explicit rewrites; their star-projection proofs use
  the same helper by definitional equality. Public statements are unchanged.
  The six consumer files shrink by 34 lines; the 41-line helper and one generated
  aggregator import give a net production increase of 8 lines, plus regression
  coverage. The `ViableSet/Basic.lean` consumer introduced by PR #10182 is included;
  its former candidate entry is consolidated here. Tracked in #10192.

### Tensor forms from product generators — promoted (2026-10-23)

- **Pattern:** Establish a linear tensor form for every product generator,
  then extend it to all operators supported on the same set.
- **Seen:** Four tensor-form proofs in
  `Lattice/Sheet/Splitting.lean` and
  `Lattice/Sheet/RegionalOperatorForms.lean`.
- **Abstraction:** The existing
  `TNLean.Lattice.Sheet.exists_eq_of_mem_supportedOperators` extends the
  generator statement by linearity.
- **Notes:** All four proofs use this declaration. The first- and last-region
  forms require only the two off-support identity restrictions; they do not
  repeat the linear-span induction or introduce another tactic.

### Raising a time bound inside a light-cone exponential — promoted (2026-10-25)

- **Pattern:**
  ```lean
  Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left hs hv) _)
  ```
  turning `hs : |s| ≤ T` and `hv : 0 ≤ v` into
  `Real.exp (v * |s| - c) ≤ Real.exp (v * T - c)`.
- **Defined in:** `QICLean/Analysis/Real/ExplicitThresholds.lean` (QICLean dependency),
  `Real.exp_mul_sub_le_exp_mul_sub (hv : 0 ≤ v) (hx : x ≤ T) :
  exp (v * x - c) ≤ exp (v * T - c)`.
- **Use when:** A Lieb–Robinson factor `exp (v |t| - c)` must be bounded
  uniformly on `[-T, T]`; pass `x = |t|`.
- **Refactored occurrences:** four terms across three files:
  `MPS/AreaLaw/Entropy/SupportedGaussianIntegral.lean` (two, in the graph statement that the
  chain and domain statements specialize),
  `MPS/AreaLaw/ProjectorFactorization/ChainLocalizedParts.lean` and
  `MPS/AreaLaw/ProjectorFactorization/BoundaryLocalization.lean`.
- **Notes:** The variants without the subtracted constant in
  `QICLean/ManyBody/Dynamics/GraphPropagation.lean` and
  `PEPS/AreaLaw/Operators/ChannelWords/GraphChannelSpatialOmission.lean` bound
  `exp (v x)` with a further step and are not rewritten.

### Replica-swap entropy comparison — promoted (2026-10-21)

- **Pattern:** Two identical normalized replicas, a regional swap, and a unitary supported away from two cores imply a mutual-information bound from the vector approximation error.
- **Defined in:** QICLean (dependency), `ManyBody.regionMutualInformation_cores_le_of_reset_unitary`.
- **Refactored occurrences:** Both the contiguous-chain and arbitrary finite-domain information-reset proofs use the shared finite-site theorem. The former loses its repeated 80-line local entropy argument.
- **Notes:** Replica normalization and the product marginal after the swap are proved internally. No product-marginal hypothesis is supplied by either caller. The theorem is independent of a Hamiltonian, gap, dimension of the underlying lattice, and connectedness.

### Supported Gaussian averaging — promoted (2026-10-21)

- **Pattern:** Factor the two-Hamiltonian integrand into an evolved observable and relative evolution, localize the two factors on possibly different regions, and integrate against the restricted Gaussian measure.
- **Defined in:** `QICLean/ManyBody/Dynamics/SupportedGaussianIntegral.lean`, `ManyBody.exists_supported_gaussian_integral_of_projection_bounds`.
- **Use when:** Actual observable and generator projection estimates give scalar errors on a symmetric time interval. The theorem constructs one supported path before the observable and averaging data, retains the two projection regions and a common containing output region, and supplies support, norm and error bounds for the average.
- **Refactored occurrences:** `MPS/AreaLaw/Entropy/SupportedGaussianIntegral.lean` and `PEPS/AreaLaw/Operators/Interactions/SupportedGaussianIntegral.lean`. Their physical localization estimates and constants remain at the callers; their repeated integration arguments are removed. The finite-domain caller in `MPS/AreaLaw/DomainSupportedGaussianIntegral.lean` uses the same theorem with intrinsic graph neighborhoods.
- **Notes:** The restricted measure is not renormalized. Zero variance, zero cutoff and the empty site set are retained. The bound is `‖W‖ (εobs + T εgen)`, without an additional factor of two. The two caller files lose 146 lines in total.

### Hermitian partial sums of terms Hermitian on a set — promoted (2026-10-25)

- **Pattern:** `Matrix.isHermitian_sum T fun i hi ↦ hh i (hT hi)` for `hT : T ⊆ S`.
- **Seen:** Five occurrences across three files: three in
  `TNLean/Lattice/ClusterExpansion/ClusterPart.lean` and one each in
  `TNLean/Lattice/ClusterExpansion/ThermalProduct.lean` and
  `TNLean/Lattice/ClusterExpansion/TruncatedPositivity.lean`, all three since
  moved to QICLean's `Analysis/ClusterExpansion`.
- **Abstraction:** `Matrix.isHermitian_sum_of_subset` in
  `QICLean/Algebra/Hermitian/HermitianPartSum.lean` (QICLean dependency); all five occurrences use the theorem.
- **Notes:** Retains the additive/star assumptions of `Matrix.isHermitian_sum`;
  no finiteness assumption on the matrix index type is needed. The source line count
  at these call sites is unchanged. The fifth occurrence was integrated from #10155;
  its mathematical statements and original authorship are unchanged.

### Hermitian sum of pointwise-Hermitian terms — promoted (2026-10-23)
- **Pattern:**
  ```lean
  isSelfAdjoint_sum Finset.univ fun j _ => (hHerm j).isSelfAdjoint
  ```
- **Seen:** 5 occurrences across 3 files: three in
  `TNLean/Lattice/GaussianFilteredTermLocalization.lean` (since moved to
  QICLean), one each in
  `QICLean/ManyBody/Dynamics/GraphLocalization.lean` and
  `QICLean/ManyBody/Dynamics/CommutatorRecursion.lean`.
- **Abstraction:** `Matrix.isHermitian_sum` in
  `QICLean/Algebra/Hermitian/HermitianPartSum.lean` (QICLean dependency); all five call sites refactored.
- **Notes:** where the goal is `IsSelfAdjoint`, append `.isSelfAdjoint`. The
  sums with a case split in each term (`CommutatorRecursion.lean`, the second
  skew-adjoint goal) keep `isSelfAdjoint_sum` with an `intro`.

### Gaussian absolute first moment — promoted (2026-10-23)

- **Pattern:** Bound the integral of `|t|` against a centred Gaussian, either
  by `√(2h/π)` or by the simpler `√h`.
- **Seen:** The tail specialization in `Lattice/GaussianFilteredIncrement.lean`
  and the independent variance argument in `MPS/AreaLaw/ProjectorFactorization/GaussianTimeAverage.lean`.
  The additional proof reported in #9945 is already absent from main.
- **Abstraction:** `GaussianFilter.integral_abs_gaussianReal_le_sqrt_two_mul_div_pi`
  specializes the existing tail bound to zero; `integral_abs_gaussianReal_le`
  follows by `2 ≤ π`. Both live in `Lattice/GaussianTailMoment.lean`.
- **Notes:** The filtered increment, time average, interaction picture and
  boundary localization use these shared facts. Zero variance needs no extra
  assumption. No new tactic or independent moment proof is introduced.

### A configuration from a unit vector — promoted (2026-10-23)

- **Pattern:** Prove the configuration type nonempty by contradiction: an empty index
  type makes the vector space a subsingleton, so a unit vector would have norm zero.
- **Seen:** Three occurrences in `MPS/AreaLaw/ProjectorFactorization/IntervalMutualInformation.lean`,
  `RelentAssembly.lean`, and `SchmidtDiagonalChain.lean`.
- **Abstraction:** Use the existing Mathlib results `Function.ne_iff`,
  `WithLp.ofLp_eq_zero`, and `norm_ne_zero_iff` directly:

  ```lean
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp
    ((WithLp.ofLp_eq_zero (x := Ω)).not.mpr (norm_ne_zero_iff.mp (by simp [hΩ])))
  ```

- **Notes:** All three five-line contradiction arguments are replaced by this
  two-line idiom. No new generic or chain-specific declaration is needed; the
  unit-norm hypothesis supplies the nonzero coefficient function.

### Counting supports in short windows — promoted (2026-10-21)

- **Pattern:** Bound the number of supports contained in a window of at most `n`
  sites by `2^n`.
- **Seen:** `ManyBody.card_crossingTerms_interval_le`,
  `ManyBody.ChainInteraction.sum_norm_terms_containing_le`, and
  `ManyBody.card_crossingTerms_le_mul_card_boundaryEdges`, now in QICLean.
- **Abstraction:** `ManyBody.ChainSupport.card_filter_subset_le_pow_of_card_le` in
  QICLean's `ManyBody/Sites/Lattice/ChainCut.lean`, combining the powerset count with
  monotonicity of powers.
- **Notes:** All three arguments use the shared lemma. Their separate interval-length
  estimates and the finite-union bound remain at their respective uses.

### Squared logarithms of bounded support dimensions — promoted (2026-10-21)

- **Pattern:** Compare `log (exp 1 * d_X)^2` with
  `log (exp 1 * q^(R+1))^2` for a support of range `R`.
- **Seen:** `ManyBody.cutLogBudget_interval_le` and
  `ManyBody.ChainInteraction.cutLogBudget_interval_le_of_consecutive_terms`.
- **Abstraction:** `ManyBody.ChainSupport.log_sq_supportDim_le` in QICLean's
  `ManyBody/Sites/Lattice/ChainCut.lean`.
- **Notes:** Both the full support family and its nonzero-term subtype use this lemma.

### Monotone range-R patch radii — promoted (2026-10-21)

- **Pattern:** cast `i ≤ j` to `ℝ`, note `0 ≤ s_R`, unfold the radius
  `u + s_R j` and close with `nlinarith`.
- **Seen:** 3 occurrences across 2 files (`rangeNestedPatch_mono` in
  `TNLean/PEPS/AreaLaw/Polygons/Squares/RangeNestedPatches.lean`, and
  `uniform_rangeNestedPatch_cylinders` and `rangeAdaptivePatchSupply` in
  `TNLean/PEPS/Approximation/NestedPatches/RangeNestedPatchApproximation.lean`).
- **Abstraction:** `TNLean.PEPS.AreaLaw.Geometry.rangeNestedPatchRadius_mono`.
- **Notes:** each call site is now one line; on `Fin m` indices write
  `fun _ _ hij ↦ rangeNestedPatchRadius_mono R u hij`.

### Nonnegative interaction bound at a site — promoted (2026-10-18)

- **Pattern:** At an actual site, use its admissible singleton support and
  `norm_nonneg` followed by the interaction norm bound to derive `0 ≤ J`.
- **Seen:** `ManyBody.ChainInteraction.sum_norm_terms_containing_le` in
  QICLean's `ManyBody/Hamiltonian/Models.lean`, the nonempty-chain branch of
  `ManyBody.ChainInteraction.partialSwap_boundary_spec` in
  QICLean's `ManyBody/Hamiltonian/Chain/Doubled.lean`, and the logarithmic-separation proof in
  `MPS/AreaLaw/Entropy/LogarithmicSeparation.lean`.
- **Abstraction:** `ManyBody.ChainInteraction.norm_bound_nonneg` in
  QICLean's `ManyBody/Hamiltonian/Models.lean`; all three arguments use this lemma.
  For finite induced domains, `ManyBody.DomainInteraction.norm_bound_nonneg` in
  QICLean's `ManyBody/Hamiltonian/Models.lean` uses the admissible singleton
  and is reused by the domain per-site budget. The domain swapped and
  per-replica perturbation proofs also use it at a member of each original
  nonempty support.
- **Notes:** An actual site is essential. The empty-chain branch retains
  the original real interaction bound. No positivity hypothesis on the
  interaction bound is added to the logarithmic-separation theorem.

### Collar and amplification constants from the existential collar bound — promoted (2026-10-18)

- **Pattern:**

  ```lean
  obtain ⟨C, N, hcol⟩ := hcol
  obtain ⟨Ca, Na, hamp⟩ := amplificationBound (q := q) (R := 1) (J := J) hΔ (max C 1)
    (lt_of_lt_of_le one_pos (le_max_right _ _)) 1 le_rfl
  ```

- **Seen:** Six occurrences across six files: `TNLean/PEPS/Approximation/Information/CoarseInformation.lean`,
  `CellConditionalInformation.lean`, `SquareCellConditionalInformation.lean`,
  `AngularWholeCellInformationFromCollar.lean`, `AngularSingleScaleReset.lean` and
  `AngularInformationFromCollar.lean`.
- **Abstraction:** `TNLean.PEPS.Approximation.exists_sublinearCollarBoundAt_amplificationBoundAt
  (hΔ : 0 < Δ) (hcol : SublinearCollarBound q R J Δ D₀ Ctpl) : ∃ C N Ca Na,
  SublinearCollarBoundAt q R J Δ D₀ Ctpl C N ∧ AmplificationBoundAt q R J Δ (max C 1) 1 Ca Na`
  in `CoarseInformation.lean`, built on `amplificationBoundAt_collarAmplification` in the same
  file.
- **Refactor:** each of the six existential corollaries of a named-constant theorem now
  opens with the single line `obtain ⟨C, N, Ca, Na, hcol, hamp⟩ :=
  exists_sublinearCollarBoundAt_amplificationBoundAt hΔ hcol`, replacing three lines.

### Real initial-box scale exceeds one — promoted (2026-10-18)

- **Pattern:** cast `1 < initialBoxScale q R J Δ` from the natural bound
  `sixteen_le_initialBoxScale` to obtain positivity of its real logarithm.
- **Seen:** Three occurrences across `InitialBoxEstimate.lean`
  (`initialBoxExponent_pos_and_lt_one`) and `InitialExponentGain.lean`
  (`one_sub_initialBoxExponent_eq`, `initialBoxExponent_gain_bounds`).
- **Abstraction:** `TNLean.PEPS.AreaLaw.one_lt_initialBoxScale` in
  `TNLean/PEPS/AreaLaw/Polygons/SafeRectangles/InitialBoxEstimate.lean`, beside `sixteen_le_initialBoxScale`.
- **Notes:** All three call sites use the shared real-valued bound. The helper
  retains explicit `q, R, J, Δ` parameters and requires no additional hypotheses.

### Independent gate arity and party lifetime — promoted (2026-10-18)

- **Pattern:** Count the tagged links meeting a party by summing the two link
  kinds over its actual gate occurrences, keeping arity and lifetime separate.
- **Seen:** The general incidence estimate and the former common-bound proof
  in `PEPS/Approximation/DistributedLinks.lean`; its transports occur in
  `PEPS/Approximation/SeparateArityCompression.lean`.
- **Abstraction:** `card_incidentDistributedLinks_le_of_arity_lifetime` gives
  `2 * lifetime * (arity - 1)`. The old common-bound theorem is its specialization,
  and the source-circuit and replacement estimates call it.
- **Notes:** Occurrence tags and both link kinds remain distinct. The counting
  proof occurs once; numerical specialization does not repeat the finite union.

### Product-basis vectors on concatenated register lists — promoted (2026-10-18)

- **Pattern:** Split a product basis vector at a list boundary, retaining the
  specified equalities of register lists and their canonical memory maps.
- **Seen:** The former concatenation inductions `rawAppend_siteVec`
  in `MPS/AreaLaw/SweepPreparation/ProtocolTerminalWord.lean` and `append_siteVec_transport`
  in `MPS/AreaLaw/SweepPreparation/ProtocolTerminalReference.lean`.
- **Abstraction:** `TNLean.Lattice.Sheet.siteVec_append` in
  `PEPS/Approximation/SiteVectorAppend.lean`.
- **Refactor:** `packMain_siteVec` and `append_siteVec_heq` apply the shared
  identity directly; their two private aliases have been removed.
- **Notes:** The identity permits repeated sites and owners. The empty list
  contributes the scalar one. The separate mapped-label identities below
  are not further copies of this concatenation induction; no third identical
  occurrence is claimed.

### Unit logarithm from a threshold at least three — promoted (2026-10-18)

- **Pattern:**

  ```lean
  have hlogn : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast hn3)
  ```

- **Seen:** Four occurrences across four files: `Scan/RadiusAsymptotics.lean`,
  `Scan/FixedWeightTransportSmallness.lean`, `Scan/SourceSelectedSharpEnergy.lean`
  and `Scan/GenericChargeEnergy.lean`.
- **Abstraction:** `Real.one_le_log_natCast_of_three_le {n : ℕ} (hn : 3 ≤ n) :
  1 ≤ Real.log n` in `QICLean/Analysis/Real/ExplicitThresholds.lean` (QICLean dependency), next to
  `Real.one_le_log_of_ceil_logRpowThreshold_le`, which covers only thresholds of
  the form `⌈logRpowThreshold C η u v L⌉₊`.
- **Notes:** `RadiusAsymptotics.lean`, `FixedWeightTransportSmallness.lean` and
  `GenericChargeEnergy.lean` call the lemma, as do the later
  `ActualChargeEnergyCoefficients.lean` and `SourceBootstrapEntropy.lean`. The
  inline proof in `SourceSelectedSharpEnergy.lean` is replaced by the open
  pull request that names that file's thresholds.

### Nonnegative interaction bound at a site — promoted (2026-10-18)

- **Pattern:** At an actual site, use its admissible singleton support and
  `norm_nonneg` followed by the interaction norm bound to derive `0 ≤ J`.
- **Seen:** `ManyBody.ChainInteraction.sum_norm_terms_containing_le` in
  QICLean's `ManyBody/Hamiltonian/Models.lean`, the nonempty-chain branch of
  `ManyBody.ChainInteraction.partialSwap_boundary_spec` in
  QICLean's `ManyBody/Hamiltonian/Chain/Doubled.lean`, and the logarithmic-separation proof in
  `MPS/AreaLaw/Entropy/LogarithmicSeparation.lean`.
- **Abstraction:** `ManyBody.ChainInteraction.norm_bound_nonneg` in
  QICLean's `ManyBody/Hamiltonian/Models.lean`; all three arguments use this lemma.
- **Notes:** An actual site is essential. The empty-chain branch retains
  the original real interaction bound. No positivity hypothesis on the
  interaction bound is added to the logarithmic-separation theorem.

### Labels introduced by the edge operations — promoted (2026-10-16)

- **Pattern:** the case analysis showing that one of the seven births and deaths of an
  edge construction introduces a single label.
- **Seen:** the aggregate `edgeOperations_insertsOne` and the per-operation chains of
  `DyadicEdgeOperationChains.lean`.
- **Abstraction:** the seven lemmas `auxBirthB_insertsOne`, …, `mainDeathB_insertsOne` in
  `Approximation/DyadicTrueVertices.lean`; the aggregate is derived from them.

### Sites separated from guide holes — promoted (2026-10-16)

- **Pattern:** recover the patch of a guide hole, turn membership in its outer sample
  into a weak distance bound, and contradict strict separation of the changed sites.
- **Seen:** three copies in `centralBirth_hasFrameChange_of`,
  `bandBirth_hasFrameChange`, and `bandDeath_hasFrameChange`.
- **Abstraction:** `TNLean.PEPS.Approximation.disjoint_outerHoles_guideFrame` in
  `DyadicGuideFrames.lean`, reusing `disjoint_footprint_of_forall`; all three callers
  now supply their separation estimate to this lemma.
- **Notes:** the lemma permits any site set, guide, owners and finite patch family
  with pairwise-disjoint outer samples. It uses each patch's own center and scale.
  The marked-set and true-vertex adapters stay at the callers, including the
  after-reading to before-reading conversion for band death. No Hamiltonian,
  supplied-patch or positive local-dimension assumption is added to the lemma.

### Non-root dyadic side bound — promoted (2026-10-16)

- **Pattern:** for `R : RepaintedSquare k` and `hk2 : 2 ^ k < 2 * L`, derive
  `(2 : ℝ) ^ (R.1.1 : ℕ) ≤ (L : ℝ)` from the non-root level bound.
- **Promoted helper:** `RepaintedSquare.side_le` in
  `TNLean/PEPS/Approximation/Guides/DyadicProtocolParties.lean`.
- **Consumers:** `centralBirth_hasFrameChange`, `edgeExchange_hasPairChange`,
  `bandBirth_hasFrameChange`, and `bandDeath_hasFrameChange`.
- **Notes:** keep the caller-specific factor `A₀ ≥ 1` outside the helper. The helper
  needs only the non-root square and the root-size inequality; no protocol constants,
  Hamiltonian or lower bound on `L` are added.

### The two labels near a treated central birth — promoted (2026-10-16)

- **Pattern:** use the central separation floor to show that the surrounding
  guide is the old label near the changed region, then split according to
  whether the point is changed to bound the central guide by two labels.
- **Seen:** two proof copies, in `RepaintingBaseline.isTrueVertex_central_treated`
  (`DyadicTrueVertices.lean`) and `RepaintingBaseline.central_treated_mem`
  (`DyadicCentralBirthChange.lean`).
- **Abstraction:** the existing `RepaintingBaseline.central_treated_mem` is
  placed in `DyadicTrueVertices.lean`; the true-vertex theorem uses its two
  conclusions, and the central-birth frame proof keeps the same call.
- **Notes:** this reuses an existing public lemma without changing its signature
  or proof. Two copies were verified; no third occurrence is claimed.

### Owner change of a sampled guide frame — promoted (2026-10-16)

- **Pattern:** the frame of a reading equals the frame of another reading with
  the owners of the differing sites handed to one label, from equal true
  vertices, equal incident labels and the label at the differing sites
  (`06-geometry.tex`, lines 375–387).
- **Seen:** the band birth and death of `DyadicBandStepChanges.lean` and the
  central birth of `DyadicCentralBirthChange.lean`.
- **Abstraction:** `TNLean.PEPS.Approximation.guideFrame_eq_changeOwner_of_ne`
  (`Approximation/DyadicBulkFrames.lean`); the three call sites use it.
- **Notes:** the helper itself is generic in the guides and chosen finite centers;
  it requires equal center sets and incident labels, the exact differing-site set,
  and one target label there. Its three protocol uses have readings and exact
  true-vertex sets, but those are not extra hypotheses of the abstraction. The
  documentation correction changes no proof or call site.

### Fixed-circuit bounded-change lifts beside spectator sheets — promoted (2026-10-16)

- **Pattern:** Assemble the five `OriginalCircuit.IsBoundedChange` fields for
  `liftOne` or `liftTwo`: transport the nonprivate count, participants, expansion
  bound, monomial bound and error estimate through untouched spectator sheets.
- **Seen:** `hasBoundedChange_liftOne`, `hasBoundedChange_liftTwo`
  (`Lattice/Sheet/StackChange.lean`) and their source-bounded forms
  (`Lattice/Sheet/StackSourceBoundedChange.lean`).
- **Abstraction:** `TNLean.Lattice.isBoundedChange_liftOne` and
  `isBoundedChange_liftTwo` in `Lattice/Sheet/StackChange.lean`, stated for the fixed
  lifted circuit over any type of sheets; all four results now use them, and the
  encoded-frame forms in `PEPS/Approximation/Frames/SheetStackChange.lean` read them at the
  frames.

### Positive part of a polynomial constant — promoted (2026-10-16)

- **Pattern:** Replace a constant `C` of a polynomial bound `x ≤ C * L ^ k` by `max C 0`, so that
  a theorem needs no sign hypothesis on `C`, and transport the given bound along
  `C * L ^ k ≤ max C 0 * L ^ k` for `0 ≤ L`.
- **Seen:** the compression theorems and the dyadic protocol, in
  `UniformApproximateSampledNetwork.lean`, `UniformMessageGateCompression.lean` and
  `DyadicProtocolCompression.lean` under `TNLean/PEPS/Approximation/`.
- **Abstraction:** `TNLean.Lattice.Compression.mul_pow_le_max_zero_mul_pow` in
  `UniformApproximateSampledNetwork.lean`.
- **Notes:** The sign of `max C 0` is `le_max_right`. Net Lean line delta: +9 (20 added, 11
  removed) across the three changed modules, since the new lemma and its docstring outweigh the
  shortened call sites.

### Euclidean norm and nonvanishing in augmented replica coordinates — promoted (2026-10-16)

- **Pattern:** Reindex a replica prevector from the physical and two auxiliary
  site coordinates to the scanner coordinates, preserve its Euclidean norm,
  and transfer nonvanishing or a norm upper bound.
- **Seen:** Three nonvanishing arguments and three norm arguments across
  `AugmentedReplicaPrevectorProperties.lean`, `ActualRoughLowerPrevector.lean`,
  `ActualSharpLowerPrevector.lean`, and `ActualEndpointRoughBudget.lean`, under
  `PEPS/AreaLaw/Scan/`.
- **Abstraction:** `norm_augmentedReplicaPrevector_eq_global` and
  `augmentedReplicaPrevector_ne_zero_iff_global` in
  `AugmentedReplicaPrevectorProperties.lean`, using Mathlib's
  `LinearIsometryEquiv.piLpCongrLeft` and the characterization of zero by its
  norm. The existing larger coordinate theorem and all three comparison
  consumers use these declarations.
- **Notes:** Both statements are unconditional in the dimensions and replica
  count. No ground-state or eigen-equation premise is added. The six existing
  arguments lose 31 lines; coordinate identities still used by the auxiliary
  label and eigen-equations are retained. Existing theorem statements are
  unchanged. The same coordinate isometry preserves the norm for every
  replica count, so downstream estimates share one mathematical identity.

### Scanner prevector coordinates and selected density — promoted (2026-10-15)

- **Pattern:** Transfer nonvanishing, copy symmetry and a mean-energy
  eigen-equation from global replica coordinates to augmented site coordinates;
  then bound the selected normalized density using the rough endpoint estimate.
- **Seen:** Two identical private copies of each proof in
  `SourceRoughSelection.lean` and `SourceSelectedSharpComparison.lean`, under
  `PEPS/AreaLaw/Scan/`, plus the new consumer `SourceChargeSelection.lean`.
  The two copies were extracted; the new consumer uses the shared declarations.
- **Abstraction:** `augmented_prevector_properties_of_global` in
  `AugmentedReplicaPrevectorProperties.lean` and
  `selected_density_of_rough_endpoint` in `RoughSelectionBudget.lean`.
  All three comparisons use these shared declarations.
- **Notes:** The coordinate result requires the supplied global eigen-equation
  and a nonzero prevector, with no normalization, Hermiticity or positive
  dimension assumption. The scalar result assumes positivity only for the
  denominator factors in its statement. Both proof bodies and all seven
  existing public theorem signatures are preserved.

### Rough lower comparisons at a prescribed metric weight — promoted (2026-10-15)

- **Pattern:** Prove the actual rough lower comparison and its vanishing
  remainder for an arbitrary per-band weight, then specialize to total weight
  four by substituting `a = 4 / K`.
- **Seen:** The finite-copy comparison, remainder limit and supplied-prevector
  comparison in `ActualRoughLower.lean` and `ActualRoughLowerPrevector.lean`,
  under `PEPS/AreaLaw/CollarEntropy/NormComparisons/`, and the remainder limit in
  `QICLean/Representation/Bell/LabelDimensionRemainder.lean`.
- **Abstraction:** `exists_actualScan_rough_lower_norm_of_weight`,
  `tendsto_roughLowerRemainderAtWeight_of_label_dimension` and
  `exists_actualScan_suppliedPrevector_rough_lower_of_weight` retain the weight
  as a parameter. Each general proof occurs once, and the original
  weight-four statements invoke these results.
- **Notes:** The total weight is `a * K`; the lower comparison retains its
  factor `a * K / 4`. The original remainder is the specialization of
  `roughLowerRemainderAtWeight` at `4 / K`. Positivity of the band count
  justifies this substitution. All original theorem signatures are preserved.

### Patch net covers in the plane conditions — promoted (2026-10-15)

- **Pattern:** From `exists_netCover`, turn the cover of a set `K` by the net `u ℤ²` into a cover
  by the inner squares of the patches at the net points, and bound the outer square of a patch at
  a net point within `3 u` of `K`.
- **Seen:** the direct repainting, the resize and the local rewrite, in
  `DyadicDirectRepaintingRewrite.lean`, `DyadicResizeRewrite.lean` and `LocalGuideRewrite.lean`
  under `TNLean/PEPS/Approximation/`.
- **Abstraction:** `exists_mem_image_dist_le_scale` and `exists_dist_lt_of_mem_image` in
  `GuideFrameRewrite.lean`.
- **Notes:** The patches are assumed centered at their net points with radius `u`.

### Positional factors in reversed finite lists — promoted through Mathlib

- **Pattern:** Recover an index of a factor in a reversed finite list, transfer
  its indexed assumptions, and express descending nesting by the original
  increasing index order.
- **Seen:** `isPatchMinimizer_regularizedPatchFactorList` in
  `PEPS/AreaLaw/RegionalStates/RegionalFilters/RegularizedPatchListCoordinates.lean` and
  `normalizedRegularizedPatchMarginal_stationarity_of_isMinOn` in
  `PEPS/AreaLaw/RegionalStates/RegionalFilters/RegularizedPatchMinimizerStationarity.lean`.
- **Abstraction:** Existing `List.mem_reverse`, `List.mem_ofFn`,
  `List.pairwise_reverse` and `List.pairwise_ofFn` give the positional
  membership and order statements. The stationarity proof shares its local
  index witness when transferring exponent and density assumptions.
- **Notes:** No injectivity of the regions or factors is required; equal
  regions retain independent positions in the minimizing comparison.

### Ambient dilation in coordinate inequalities — promoted (2026-10-14)

- **Pattern:** Expand the finite union of integer squares, their Cartesian
  products and interval membership to obtain coordinate inequalities.
- **Seen:** The original membership lemma in `Geometry/TemplateRows.lean`,
  `ManyBody.ambientDepth_le_iff_mem_ambientDilation` (now in QICLean's
  `ManyBody/Sites/Lattice/SupDistance.lean`), and
  `exterior_union_subset_graphNeighborhood_compl_of_clearance` in
  `GraphNeighborhoodCutClearance.lean`, under `TNLean/PEPS/AreaLaw/`.
- **Abstraction:** QICLean's `ManyBody.mem_ambientDilation_iff` follows
  `ManyBody.ambientDilation` in `QICLean/ManyBody/Sites/Lattice/Plane.lean`. The ambient-depth
  equivalence and the whole-remote exclusion proof simplify with this lemma.
  No alias, new tactic, global attribute or geometric hypothesis is added.
- **Remaining occurrences:** Direct expansions remain in `BufferedRectangles.lean`
  and `Geometry/DistanceLayers.lean`, `Geometry/DummyContacts.lean`,
  `Geometry/DyadicExhaustion.lean` and `Geometry/DyadicLayers.lean`. They are
  retained for a focused follow-up. The private dyadic-layer lemma has a
  different absolute-value formulation and is not a duplicate declaration.
- **Notes:** The helper allows every finite target and natural radius, including
  the empty target and radius zero. The ambient-depth replacement removes one
  proof line and preserves the statement and remaining proof. The relocated
  helper and the production proofs passed the full project build, strict Lean
  checks, the named standard-axiom test, and blueprint declaration checks.

### Finite virtual coordinates — promoted through Mathlib (2026-10-14)

- **Pattern:** Enumerate each finite virtual alphabet independently, then
  transport the finite contraction sum through the product bijection.
- **Seen:** `Routing.toTensor_stateCoeff` in `RoutedContraction.lean` and
  `DistributedOperatorContraction.operatorCoeff_toPartyNetwork` in
  `DistributedPartyNetwork.lean`, both under `PEPS/Approximation/`.
- **Abstraction:** Mathlib's `Equiv.piCongrRight` forms the product bijection;
  `Equiv.sum_comp` transports the whole sum. Local factors reduce by
  `Equiv.symm_apply_apply`. Both proofs use these existing declarations.
- **Notes:** No new tactic or parallel finite-network structure is needed.
  The distributed conversion retains all original link occurrences and their
  endpoints, including parallel links and empty alphabets. Its equality is
  entrywise under prescribed physical readouts; those readouts do not, in
  general, preserve trace norms. The new declaration awaits hosted verification.

### Named comparison of arbitrary word evaluations — promoted (2026-10-14)

- **Pattern:** Retain two constructed words and their own layouts in a named
  proposition defined literally by heterogeneous equality of their evaluations.
- **Seen:** `preparedWordEvalComparison` in `IncidentSourceWordComparison.lean`,
  `wordEvalComparison` in `IncidentSampledEndpointComparison.lean`, the generic
  coordinate and original-word comparisons in `IncidentSampledPhysicalFactor.lean`,
  and the sampled-to-incident comparison in
  `SampledEndpointIncidentComparison.lean`, under `PEPS/Approximation/`.
- **Abstraction:** `Word.IsEvalComparison` in `WordEvalComparison.lean` states this
  common comparison. The two existing private predicates delegate to it with
  unchanged signatures; their theorem statements and proofs are unchanged.
  `Word.IsEvalComparison.eval_eq` reuses Core `eq_of_heq` on fixed layouts.
  `Word.isEvalComparison_of_eval_eq` reuses Core `heq_of_eq` with both word
  arguments explicit; the three physical component comparisons use it before
  the actual operator-equality proof is supplied.
- **Purpose:** Match propositions on arbitrary words before evaluating concrete
  original-circuit or sampled-operator expressions. The physical-coordinate
  argument derives all three component comparisons from the existing word
  results and converts them to ordinary equality only for abstract words.
- **Notes:** Four files now use the shared predicate; no third copy is added.
  The promotion adds no original hypothesis or proof limit. It does not use the
  different selected-local-part predicate. Hosted verification and timing remain
  pending. The new provider has 45 lines; the two delegate body replacements and
  imports add two lines in total to those existing files.

### Restriction of equal words with dependent source proofs — promoted (2026-10-13)

- **Pattern:** Transport the word together with its source-free proof before
  comparing restrictions. Ordinary rewriting may keep a generated proof fixed
  while changing the word on which it depends.
- **Seen:** The unequal-owner source case of `WordSelectedOwnerLocalPart`,
  the two actual gate words in `AllPartySingletonComparison`, and the fixed-layout
  sampled-word comparison in `SampledEndpointIncidentComparison`.
- **Abstraction:** The existing `congrArg` and `congrArg₂` transport the complete
  comparison proposition. For source-free words on a fixed layout, `Subtype.ext`
  transports the word together with its proof before `congrArg` is applied.
  Changes of layouts use the existing `Word.restrict_castLayouts`.
- **Refactor:** Each comparison now applies these existing congruence lemmas
  before the circuit expressions are specialized. No additional tactic or
  alias for a general equality lemma is introduced. Public hypotheses and
  proof limits are unchanged; Lean verification remains pending.

- **Shared selected-word comparison:** `Word.IsSelectedLocalPartComparison` in
  `AllPartySingletonComparison` records the exact selected remaining evaluation.
  Its single-gate theorem supplies the circuit comparison directly from the
  existing incident and nonincident arguments. The circuit's superseded private
  lifting lemma is removed. Two named axiom checks and two unmarked blueprint
  entries accompany the new declarations; Lean verification remains pending.

### Actual sampled local physical matrices — promoted (2026-10-12)

- **Pattern:** The same mixed physical trace, with independent chronological
  choices and one original sample assignment, appeared in
  `ActualSampledPhysicalFactors`, `ActualSampledPhysicalScalar` and
  `ActualPureSampledPhysicalSum`.
- **Promotion:** `SourceCircuit.sampledPhysicalFactor` records this matrix once
  in `ActualSampledPhysicalFactors`. All three statements use that definition;
  its physical indices are the original indices and its private basis is the
  actual selected private basis. No scalar or norm is cancelled.
- **Verification:** The existing physical-trace fixture checks the definition
  by name, and its blueprint definition is marked complete.

### Reflected marked-chain scalar and gauge cancellation — promoted (2026-10-12)

- **Pattern:** conjugate a double sum `∑ i j, star (x i) * K i j * y j`
  through `star_sum`/`star_mul'`/`Finset.sum_comm`, cancel a positive
  self-conjugate scalar from a conjugate identity by `mul_left_cancel₀`, and
  cancel a vertical gauge by conjugating a reflected identity with the
  adjoint gauge (`hCov`/`hLeft`/`hRight`).
- **Seen:** each of the three blocks twice, in
  `TNLean/MPS/MPDO/Vertical/ReflectedMarkedChain.lean` and
  `TNLean/MPS/MPDO/Vertical/TwoSitePrefixReflectedMarkedChain.lean` (the gauge block
  also in `FigureEightPairwise.lean`); 150 lines in total.
- **Abstraction:** `Finset.sum_sum_star_mul_mul_eq_star` and
  `MPOTensor.markedChainCoefficient_eq_reflectedAdjoint_of_mul_eq_star` in
  `ReflectedMarkedChain.lean`;
  `MPOTensor.markedChainCoefficient_gramDressing_eq_of_bondMul_reflected` in
  `FigureEightPairwise.lean`. The self-conjugacy of a positive scalar is
  Mathlib's `IsSelfAdjoint.of_nonneg`.
- **Refactor:** the public `IsMPDO.coordinateCompression_star` keeps its
  statement and becomes a two-line instance of the generic identity and
  Hermiticity; the private `blockTwoPrefixCoordinateCompression_star` is
  deleted, and both `_eq_reflectedAdjoint` proofs reduce to that instance
  and the scalar cancellation; both Gram-dressed theorems apply the gauge
  lemma. The private `hslice` copy is replaced by
  `horizontalSlice_twoSidedCompression`, now in `ReflectedMarkedChain.lean`.
  No statement or tag changes.

### Membership in composed gate expansions — promoted (2026-10-08)

- **Pattern:** Decompose membership in the ordered Cartesian gate expansion
  into membership of the first and second original monomials.
- **Seen:** `PartyGateComposition.isAllowed_comp`,
  `PartyGateComposition.effectCount_comp_le`, and
  `MessageMonomial.isAllowed_effectCount_expand` use the same decomposition.
- **Abstraction:** `TNLean.Lattice.PartyCircuit.PartyGate.mem_comp`, using Mathlib's
  `List.mem_flatMap` and `List.mem_map` once at the defining composition.
- **Refactor:** All three consumers use this characterization directly;
  no custom tactic or extra membership definition is introduced.

### Telescoping two contraction compositions — promoted (2026-10-08)

- **Pattern:** Expand `B ∘ A - D ∘ C` as `B ∘ (A - C) + (B - D) ∘ C`,
  then apply the triangle inequality and operator-norm submultiplicativity.
- **Seen:** The identical 17-line proof in `EffectCircuitError` and the
  approximate-gate error development; both chronological induction proofs use it.
- **Abstraction:** The existing `TNLean.Lattice.PartyCircuit.norm_comp_sub_comp_le_one`
  is public in `EffectCircuitError`; `ApproximateCircuitError` imports it.
- **Refactor:** Removed the second proof. The original signature and proof are
  unchanged. The related three-factor estimate in the symmetry development has
  different hypotheses and is outside this two-factor statement.

### Canonical initial sector assignment — promoted (2026-10-09)

- **Pattern:** name the same unique assignment of the eight working sectors
  to actual initial identifiers in a theorem statement and its proof.
- **Seen:** twenty-one bindings in theorem statements and proofs:
  - `TNLean/PEPS/AreaLaw/BirthRegions/InitialRegions/InitialSectorColors.lean`: two bindings.
  - `TNLean/PEPS/AreaLaw/BirthRegions/InitialRegions/InitialSectorRuns.lean`: four bindings.
  - `TNLean/PEPS/AreaLaw/BirthRegions/InitialRegions/InitialSectorComponents.lean`: six bindings.
  - `TNLean/PEPS/AreaLaw/BirthRegions/InitialRegions/InitialActiveRayCount.lean`: three bindings.
  - `TNLean/PEPS/AreaLaw/BirthRegions/InitialRegions/InitialSectorCycle.lean`: two bindings.
  - `TNLean/PEPS/AreaLaw/BirthRegions/InitialRegions/InitialActiveRays.lean`: four bindings.
- **Abstraction:** `initialSectorAssignment` in
  `TNLean/PEPS/AreaLaw/BirthRegions/InitialRegions/InitialSectorAssignment.lean` is exactly the
  choice from `exists_unique_initialRegion_sector_assignment`, with the
  original parameters and cell/mark hypotheses.
- **Refactor:** the sector-color, run-assignment and no-active-sector
  statements and proofs, together with the sector-cycle, active-ray,
  ray-count and both initial-component declarations, use the same definition
  for their local assignment. The existing
  `Classical.choose_spec` arguments are unchanged.
- **Notes:** this names an existing assignment and introduces no new
  geometric premise, identifier family or quotient of separated runs.

### Nonfar sites remain in the compact truncation set — promoted (2026-10-10)

- **Pattern:** persistence of the initial far assignment forces a nonfar site
  into the color and below the initial upper cutoff, which is at most `8Km`.
- **Seen:** The previous private near-containment proof in `SideSeparation.lean`,
  the non-contained-support proof in `SplitSupportSize.lean`, and the common
  five-region budget in `StatusMarginalBudget.lean`.
- **Abstraction:** `CollarScan.mem_truncationSet_of_not_far` in
  `TNLean/PEPS/AreaLaw/Scanner/Statuses/StatusContainment.lean`, with completed and
  pre-charge far-complement inclusions. Both previous proof copies are removed.
- **Notes:** There is no time-horizon, row, good-history, or positive-band premise.
  The far side itself is not asserted to be compact.

### Ambient depth variation in an actual charge ball — promoted (2026-10-09)

- **Pattern:** unfold charge-ball membership, identify the induced domain graph,
  apply the ambient-depth variation bound, and reverse the absolute difference.
- **Seen:** Four copies in `Scan/GoodSampling.lean`, `Scan/SplitIntervals.lean`,
  `Scan/PhysicalChargeAncestry.lean`, and `Scan/BadHistoryProbability.lean`.
- **Abstraction:** `CollarScan.abs_depth_sub_anchor_le_planeDomainGraph_of_mem_ball`
  in `TNLean/PEPS/AreaLaw/Scanner/Histories/GoodSampling.lean`.
- **Refactor:** All five callers use the shared lemma; the private copy in
  `SplitIntervals.lean` is removed. No import edge or theorem hypothesis changes.

### Uniform norm lower bound on a tail over a compact parameter set — promoted (2026-10-10)

- **Pattern:** `apply hS.exists_uniform_pos_nat_bounds` with the predicate
  `fun δ N₀ x => ∀ N, N₀ ≤ N → ∀ v ∈ V x N, δ * ‖v‖ ≤ ‖H x N v‖`, then the two monotonicity
  bullets (shrinking `δ` by `mul_le_mul_of_nonneg_right`, enlarging `N₀` by `le_trans`)
  before the local bound.
- **Seen:** `IsCompact.exists_uniform_norm_lower_bound_on_tail` itself and three
  parent-Hamiltonian gap theorems that inlined it:
  `exists_uniform_parentHamiltonianES_gap_of_strict_openWindows`
  (`CompactParentGap.lean`),
  `exists_uniform_parentHamiltonianES_gap_of_compact_isNBlkInjective`
  (`CompactNormalParentGap.lean`) and
  `exists_uniform_parentHamiltonianES_toTensorFromBlocks_gap_of_compact`
  (`CompactBlockParentGap.lean`), all under `TNLean/MPS/ParentHamiltonian/`.
- **Abstraction:** `IsCompact.exists_uniform_norm_lower_bound_on_tail` in
  `QICLean/Spectral/Gap/CompactKernelGap.lean` (QICLean dependency); pass `H := fun x N => …` and
  `V := fun x N => (LinearMap.ker …)ᗮ` and prove only the local bound.
- **Notes:** the three call sites were refactored on 2026-10-10. The open-chain variant in
  `CompactOpenParentGap.lean` fixes the tail at `R ≤ N` and the kernel-gap lemma in
  `CompactKernelGap.lean` has no tail, so both keep the direct call to
  `exists_uniform_pos_nat_bounds`, now in QICLean
  (`QICLean/Analysis/Topology/CompactUniformBounds.lean`).

### Remainder-absorbing block lengths — promoted (2026-10-10)

- **Pattern:** write `N / q = m + 1`, take `m` blocks of length `q` and one
  of length `q + N % q`, and prove the sum is `N` by separating the last
  summand with `Fin.sum_univ_castSucc`, summing the constants, and applying
  `Nat.div_add_mod`; then prove `q ≤ ℓ k ≤ 2 q` by `split_ifs <;> omega`.
- **Seen:** nine occurrences, one each in `LogDepthPreparation`,
  `LogLogDepthEveryLength`, `SupportedLogLogPreparation`, `UnequalTreeMERA`,
  `OverlappingMeasurementPreparation`, `RectangularPreparation`,
  `VaryingReferencePreparation`, `CoherentGroundspaceConversion` and
  `ZeroSubleadingPreparation` under `TNLean/MPS/Preparation/`.
- **Abstraction:** `MPSPreparation.exists_remainderBlocks` in
  `TNLean/MPS/Preparation/Circuit/RemainderBlocks.lean`: for `0 < q ≤ N` it supplies
  `m`, `ℓ : Fin (m + 1) → ℕ`, `N / q = m + 1`, `∑ k, ℓ k = N` and both
  bounds. Each call site is one `obtain`. Use `remainderBlockLengths` instead
  when the block family must be indexed by `Fin (N / q)` with a definitional
  formula.
- **Notes:** the lemma adds 22 lines and the call sites lose 113, for a net
  delta of −91 Lean lines.

### Order-two family with a bond-two generator — promoted (2026-10-10)

- **Pattern:** a `ℤ₂`-indexed family `1 ↦ E`, `g ↦ A` (bond dimensions one and two) written
  out with `Fin 2` label matches for tensors and fusion tensors, together with the cast and
  associator lemmas that reduce the two fusion trees of three generators to `V ⊗ 1` and
  `1 ⊗ V` and make `ω(g,1,g) = 1`.
- **Seen:** `Examples/CZX/CZXAnomalyClass.lean` (`czxFamily`),
  `Examples/AnomalousCondensation/Z2Z2AnomalyClass.lean` (`pairFamily`, two uses), and
  `Examples/KleinSymmetryAnomaly.lean` (the restriction to `{e, a}`).
- **Abstraction:** `MPOTensor.GroupFamily.orderTwoFamily`,
  `MPOTensor.GroupFamily.FusionData.orderTwo`, and
  `MPOTensor.GroupFamily.FusionData.cyclicInvariant_orderTwo_of_isAssociator` in
  `TNLean/MPS/FundamentalTheorem/OperatorGroup/AssociatorOrderTwo.lean`. State the generator as
  `orderTwoGen`: a bare `Multiplicative.ofAdd 1` may elaborate through a different instance
  path for `ZMod 2` and then fail to match in `rw`.
- **Notes:** `Z2Z2AnomalyClass` and `KleinSymmetryAnomaly` use it; `czxFamily` keeps its
  printed labels and can switch when next edited. The step "restrict along `f`, transport the
  cyclic invariant, read off the associator scalar" is
  `FusionData.cyclicInvariant_omega_map_of_comap_eq_orderTwo`, used by three callers.

### Boundary on one Kronecker factor of a letter sum — promoted (2026-10-10)

- **Pattern:** unfold `kronId`/`idKron`, collapse the boundary into the index space of the
  `finProdFinEquiv` submatrix with `Matrix.submatrix_mul_equiv`, distribute with
  `Matrix.mul_sum`/`Matrix.sum_mul`, then `congr 1`, `Finset.sum_congr rfl`, and push the
  boundary onto one factor with `← Matrix.mul_kronecker_mul` and
  `Matrix.one_mul`/`Matrix.mul_one`.
- **Seen:** fifteen occurrences across four files: `MPSTensor.IsReduction.mulTensor_kronId`,
  `mulTensor_idKron`, `kronId_mul_evalWord_toMPSTensor_mulTensor_ofFn`,
  `idKron_mul_evalWord_toMPSTensor_mulTensor_ofFn` and
  `MPOTensor.mulTensor_mul_kronId_of_intertwine`
  (`TNLean/MPS/Operator/ReductionComposition.lean`); `MPSTensor.IsReduction.actTensor_idKron`,
  `actTensor_kronId`, `MPOTensor.actTensor_mul_kronId_of_intertwine`,
  `MPSTensor.IsDressedProportional.actTensor_idKron` and `actTensor_kronId`
  (`TNLean/MPS/Operator/ActionTensorReduction.lean`); and the four `hres` steps of
  `MPOTensor.isReductionResidualNilpotencyBound_mulTensor_kronId`, `_mulTensor_idKron`,
  `_actTensor_kronId` and `_actTensor_idKron`
  (`TNLean/MPS/FundamentalTheorem/Reduction/ReductionResidualComposition.lean`), the last four added by #8244.
- **Abstraction:** `MPOTensor.kronId_mul_submatrix_sum`, `submatrix_sum_mul_kronId`,
  `idKron_mul_submatrix_sum` and `submatrix_sum_mul_idKron` in
  `TNLean/MPS/Operator/ReductionComposition.lean`: a boundary `X ⊗ 1` or `1 ⊗ X` on either side
  of `(∑ j, A j ⊗ B j)` in the `finProdFinEquiv` bond order acts on one factor of every
  summand. Each call site rewrites with one or two of them and closes by
  `simp only [h.evalWord]` (or the intertwining or proportionality hypothesis).
- **Notes:** `kronId_mul`, `idKron_mul` and `kronId_mul_idKron` multiply two boundaries
  without a letter sum and keep their direct proofs. The four lemmas add 44 lines and
  the call sites lose 52, for a net delta of −8 lines.

### Chosen nonzero dressed-proportionality scalar — promoted (2026-10-10)

- **Pattern:**
  ```lean
  open Classical in
  ... if hz : ∃ z : ℂ, z ≠ 0 ∧ MPSTensor.IsDressedProportional B X Y z
  then Units.mk0 hz.choose hz.choose_spec.1 else 1
  ```
  with the spec lemma closing by
  `simp only [_, hex, ↓reduceDIte, Units.val_mk0]; exact hex.choose_spec.2`.
- **Seen:** four occurrences across three files: `FusionData.omega` (through
  `IsAssociator`) and `FusionData.relativeScalar`
  (`TNLean/MPS/FundamentalTheorem/OperatorGroup/Associator.lean`), `ActionData.lSymbol`
  (`TNLean/MPS/FundamentalTheorem/OperatorGroup/AnomalyObstruction.lean`), and
  `BlockActionData.lSymbol` (`TNLean/MPS/FundamentalTheorem/OperatorGroup/PermutedBlocks.lean`).
- **Abstraction:** `MPSTensor.dressedScalar B X Y : Units ℂ` and
  `MPSTensor.isDressedProportional_dressedScalar` in
  `TNLean/MPS/Operator/ReductionComposition.lean`. The four definitions are
  `dressedScalar` of their boundaries, and each spec lemma ends with
  `exact MPSTensor.isDressedProportional_dressedScalar hex`. The one external proof that
  unfolded the `dite` of `omega`, `MPOTensor.GroupCocycle.fusionData_omega`
  (`TNLean/MPS/MPU/Representation/GroupCocycleMPO/FusionTensors.lean`), uses the same lemma.
- **Notes:** statements of `omega`, `relativeScalar`, both `lSymbol`s and their spec
  lemmas are unchanged. The shared definition and lemma add 18 lines; the four call
  sites lose 13, for a net delta of +5 lines, and four `open Classical in` blocks with
  their `dite` unfoldings are gone.

### Empty final tensor memory — promoted (2026-10-09)

- **Pattern:** identify the tensor product with an empty final memory with
  scalar multiplication on the preceding memory.
- **Seen:** `WordAppendTail.lean` and `UnitMemoryCoordinates.lean` contained
  the same induction on the register list and its tensor vectors.
- **Abstraction:** `Layout.memCongr_append_nil_appendIso_symm_tmul` in
  `UnitMemoryCoordinates.lean`.
- **Refactor:** the spectator-register construction imports and uses this
  public theorem; its duplicate private proof is removed.
- **Notes:** the statement includes arbitrary complex scalars and arbitrary
  register lists, including the empty list. No additional hypothesis is needed.

### Tensor memory identifications under equality — promoted (2026-10-09)

- **Pattern:** identify equal tail register lists before adjoining a fixed head,
  or identify equal selected and complementary lists before applying the head
  associativity/exchange maps; addition respects the same identification.
- **Seen:** the head congruence proof occurred in `LayoutOwnerMap.lean`,
  `WordAppendTail.lean`, and `UnitMemoryCoordinates.lean`; the partition
  congruences occurred in `PartyPartition.lean` and `PartyPartitionAppend.lean`.
- **Abstraction:** `Layout.memCongr_cons_tmul`, `Layout.selectedHead_heq`,
  `Layout.complementaryHead_heq`, and `Layout.add_heq` in `PartyPartition.lean`.
- **Refactor:** remove the duplicate private proofs and use the shared
  declarations. The more general private Hilbert-space congruences in
  `PartitionOwnerNaturality.lean` retain their cross-owner applications.
- **Notes:** no additional hypothesis or compatibility alias. The public
  lemmas and callers pass the full native build; the strict imported-lemma
  audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

### Local contractions on the first prepared pair — promoted (2026-10-09)

- **Pattern:** use `Word.mapPair_spec` to obtain an allowed source-free word,
  use `Word.eval_mapPair_source` to transform the first pair vector, and compose
  the identity on the right with the unchanged tail preparation.
- **Seen:** former private proofs `pair_cons_mapIsometry_expands` in
  `TNLean/Lattice/PartyCircuit/FiniteSourcePreparation.lean` and
  `common_pair_cons_expands` in
  `TNLean/Lattice/PartyCircuit/CommonSourcePreparation.lean`.
- **Abstraction:** the theorem
  `TNLean.Lattice.PartyCircuit.SourceInventory.Expands.cons_mapL` in
  [SourcePairMaps.lean](../TNLean/Lattice/PartyCircuit/SourcePairMaps.lean) takes the two
  continuous linear maps and their operator-norm bounds. Issue #8973 requests
  the common lemma; the two private copies are removed, rather than retained
  as aliases. Both existing family theorem statements remain unchanged.
- **Refactor:** `SourceInventory.common_ofSlots_expands` and
  `SourceInventory.ofSlots_mapIsometry_expands` specialize the shared lemma.
- **Notes:** the lemma retains the same tail for every spectator layout, and requires no
  source normalization, finite dimension or nonzero space. No tactic or new
  simp attribute is introduced.

### Integer quotient-interval cardinality — promoted (2026-10-09)

- **Pattern:** bound the cardinality of an integer quotient interval by
  monotonicity of division and the two endpoint remainder inequalities.
- **Seen:** two coordinate estimates in each of
  `Geometry/TemplateDyadicRows.lean` and `Geometry/RectangleMixedSquares.lean`.
- **Abstraction:** `TNLean.PEPS.AreaLaw.Geometry.quotient_interval_card` in
  `TNLean/PEPS/AreaLaw/Polygons/Squares/QuotientIntervals.lean`.
- **Notes:** the divisor is positive and the endpoints are ordered; negative
  endpoints are allowed. The existing statement and proof are unchanged,
  and both counting modules use the shared theorem.

### Separation of pair-conjugacy classes by extracting functionals — promoted (2026-10-11)

- **Pattern:** prove linear independence of a family indexed by
  simultaneous-conjugacy classes by rescaling, for each pair, a functional that
  vanishes on the other classes and not on its own, then applying
  `LinearIndependent.of_pairwise_dual_eq_zero_one` (SCP10, arXiv:1001.3807,
  Theorem 5.9, lines 1595–1610).
- **Seen:** three identical 25-line proofs: `linearIndependent_pairConjugacyClassOperator`
  (`PairConjugacyOperators.lean`),
  `DependentTorus.linearIndependent_closureClass_canonical`
  (`DependentTorusClosureIndependence.lean`) and
  `NativeTorus.linearIndependent_closureClass_canonical`
  (`NativeTorusClosureIndependence.lean`).
- **Abstraction:** `TNLean.PEPS.PairConjugacyClass.linearIndependent_of_extraction`
  in `TNLean/PEPS/Injectivity/Closure/PairConjugacy.lean`.
- **Notes:** part of the PEPS refactor that also promoted the coherent-sum
  expansion and the three-block cover below (−225 Lean lines in all). No
  theorem statement changed.

### Coherent-sum expansion after a mixed physical product map — promoted (2026-10-11)

- **Pattern:** after a mixed product map expands each boundary factor of a
  coherent sum as `∑ z, c b z * x b a z`, exchange sums and products to write
  the result as a combination of fixed-label coherent sums with weights
  `∏ b, c b (ζ b)`.
- **Seen:** four copies of the same 12-line sum manipulation, in
  `graphRegionCoordinateMatrix_open`, `graphOrientedRegionCoordinateMatrix_open`
  and the two copy-transport counterparts
  (`GraphOpenBondCoordinateTransport.lean`, `GraphOrientedCoordinateTransport.lean`,
  `GraphOpenCopyTransport.lean`, `GraphOrientedCopyTransport.lean`).
- **Abstraction:** `TNLean.PEPS.sum_prod_sum_mul_eq_sum_prod_smul` in
  `TNLean/PEPS/ParentHamiltonian/GInjective/MixedPhysicalProductMap.lean`.

### Complementary block of a three-block cover — promoted (2026-10-11)

- **Pattern:** a six-line case split on the three-block cover showing that a
  vertex outside the red and blue blocks lies in the complementary block.
- **Seen:** five copies in `RegionBlock/UnionInjectivityGeneral.lean` and
  `RegionBlock/UnionInjectivityGeneral2.lean`.
- **Abstraction:** `TNLean.PEPS.ThreeBlockGeometry.mem_complement_of_notMem` in
  `TNLean/PEPS/Injectivity/Region/DisjointUnionSetup.lean`.

### Shared rectangle, midpoint and partial-row entropy steps — promoted (2026-10-11)

- **Pattern:** (a) intersect the two halves of a segment at its midpoint;
  (b) write the interior or closure of a dyadic cell through its extreme
  corners; (c) bound the change of regional entropy by `|Y| log q` when the
  actual sites of a disjoint `Y` are added (Lemma 9.4, partial-row step,
  `08-scanner.tex` lines 666–667).
- **Seen:** (a) two private copies, in `Geometry/FanRunContacts.lean` (equality
  under `a ≠ b`) and `Geometry/ActualSideMatching.lean` (subsingleton only);
  (b) private copies of `rectangleCorner` and the midpoint formula plus four
  local `have`s in `Geometry/ElementarySideOpponentUniqueness.lean`; (c) the
  same proof in `template_partial_row_entropy_le` and
  `IntRect.partial_row_entropy_le`.
- **Abstraction:** in `TNLean.PEPS.AreaLaw.Geometry`:
  `segment_midpoint_inter_segment` (`Geometry/SideSubdivisionMask.lean`, no
  hypothesis `a ≠ b`); `interior_dyadicCell_eq_corners`,
  `closure_dyadicCell_eq_corners`, `dyadicCellCorner_lt`,
  `rectangleCorner`, `midpoint_prod_eq` and
  `rectangleCorner_eq_dyadicCellCorner`, now public in
  `Geometry/ElementarySideOpponents.lean`. In `TNLean.PEPS.AreaLaw`:
  `abs_regionEntropy_filter_union_sub_le` (`Geometry/TemplateEntropy.lean`).
- **Notes:** about −110 lines over 10 files, together with local compressions
  of `CellContacts.rectangles_contact` and two per-case tactic blocks.

### Designated support at a truncated middle — promoted (2026-10-11)

- **Pattern:** show that a designated support meeting a receiving side and a
  partition middle in the truncation set is the base-radius ball
  (`08-scanner.tex`, lines 225–233).
- **Seen:** re-proved independently in `designatedSupport_eq_ball_of_split` and
  `designatedSupport_eq_ball_of_state_split` (`Scan/DesignatedDilution.lean`).
- **Abstraction:** `TNLean.PEPS.AreaLaw.Scan.CollarScan.designatedSupport_eq_ball_of_incidence`
  in `TNLean/PEPS/AreaLaw/Scanner/Histories/DesignatedSampling.lean`.
- **Notes:** the same refactor replaced a residue step by Mathlib's
  `Nat.ModEq.eq_of_abs_lt` and folded chunk-position and slice-gluing copies
  into private helpers of `SafeBoxChildren.lean` and `Cylinder.lean`; about
  −60 lines over 7 files.

### Integer row as an interval — promoted (2026-10-11)

- **Pattern:** an `ext`/`min'`/`max'` argument showing that a nonempty finite
  set of integers containing every integer between two of its members is the
  interval between its least and greatest members.
- **Seen:** `Template.latticeRow_eq_Icc` and
  `Template.latticeRow_dilation_eq_Icc` (`Geometry/TemplateLayers.lean`).
- **Abstraction:** `TNLean.PEPS.AreaLaw.Geometry.finset_eq_Icc_min'_max'_of_between`
  in `TNLean/PEPS/AreaLaw/Polygons/Templates/TemplateRows.lean`.
- **Notes:** with two local contraction steps for `‖√a‖ ≤ 1` and Hermitian
  parts, −6 lines over 4 files.

### Dyadic footprint scaling, templates and band rim — promoted (2026-10-11)

- **Pattern:** (a) hand-written norm computations identifying
  `‖t⁻¹ • (q - v)‖ < ρ` (or `≤ ρ`) with membership in the open (or closed)
  square of radius `t ρ` about `v`; (b) a twelve-line identification of a
  block guide near a block corner with the unit block template read through
  the similarity; (c) the case split placing both hole radii `h_n`, `h_{2n}`
  in `[ε₀ n, 2 ε₀ n]`; (d) slot lifting and injectivity of a relabelled
  footprint template near a corner; (e) a 35-line argument that the guide and
  its band update are locally constant at a rim point of the closed band
  (`06-geometry.tex`, lines 227–241, 321–326, 464–541).
- **Seen:** (a) five computations in `image_similarity_closedBall`,
  `HasTwoOwnerFootprints.of_template` and `exists_template_eq`; (b) two
  identical blocks in `exists_blockGuide_footprintRatio` and
  `exists_blockGuide_footprintRatio_reading`; (c) the resizing ratio and its
  reading version; (d) three copies, in `exists_pointTreatment_footprintRatio`
  and twice in `DyadicReadingFootprints.lean`; (e) `hasTwoLabelsNear_bandUpdate`
  and `eventually_bandUpdate_eq` (`DyadicRimPatterns.lean`).
- **Abstraction:** in `TNLean.PEPS.Approximation`: (a)
  `norm_smul_inv_sub_lt_iff`, `norm_smul_inv_sub_le_iff` and (b)
  `blockGuide_eq_classRep` (`DyadicFootprintScaling.lean`); (c)
  `mem_Icc_of_mem_holeRadius_pair` (`DyadicBlockFootprints.lean`); (d)
  `exists_template_injOn` (`DyadicFootprintTemplates.lean`); (e)
  `exists_eventuallyEq_bandUpdate_of_mem_closedEdgeBand`
  (`DyadicUnmodifiedVertices.lean`).
- **Notes:** −26 net lines together with the memory-identification entry
  below. No theorem statement changed and no import was added.

### Backward layout memory identification — promoted (2026-10-11)

- **Pattern:** the symmetric form of `Layout.memCongr`, identifying the memory
  of `b` with that of `a` along `a = b` (`04-compression.tex`, lines 246–267).
- **Seen:** a public copy in `UnitMemoryCoordinates.lean` and private copies in
  `GroupedBlockMap.lean` and `WordOwnerMap.lean`.
- **Abstraction:** `TNLean.Lattice.PartyCircuit.Layout.memCongr_symm`, moved next to
  `memCongr` in `TNLean/Lattice/PartyCircuit/PartyPartition.lean`; the duplicates
  are deleted.
- **Notes:** the full name is unchanged, so the existing blueprint reference
  still resolves.

### Homogeneous birth ownership and inner-square membership — promoted (2026-10-11)

- **Pattern:** (a) the four ownership facts of handing a region `T` owned by
  `P∘` to `Q∘` (Lemma 6.5, `05-frames.tex`, lines 396–446); (b) the membership
  of a site outside the untouched outer footprints in an inner square of a
  hole of the rewritten patch (Lemma 6.3, `05-frames.tex`, lines 282–300).
- **Seen:** (a) derived by hand in both `birth_bounded` and `death_bounded`;
  (b) the old-frame and new-frame membership lemmas.
- **Abstraction:** in `TNLean.PEPS.EncodedFrame`:
  `Frame.changeOwner_birth_owners` (`Approximation/HomogeneousOwnership.lean`) and
  `SmallPatchRewrite.exists_mem_inner_of_notMem_untouched`
  (`Approximation/PatchRewriteExpansion.lean`).
- **Notes:** the same refactor gave the five numeric side conditions of
  `BandOperation` the default `by norm_num`; −43 lines in all.

### Copy-map block as a scalar multiple — promoted (2026-10-11)

- **Pattern:** a nine-line `have` showing that each block of the global
  copy-restoring map is the block scalar times the regional copy map (SCP10,
  arXiv:1001.3807, Section 7, lines 2977–3019).
- **Seen:** four verbatim copies in the unoriented and oriented copy parent
  transports (`CopyCanonicalParentTransport.lean`,
  `OrientedCopyParentTransport.lean`).
- **Abstraction:** `TNLean.PEPS.regionOperatorBlock_fullMultiplicityBondMap_eq_smul`
  in `TNLean/PEPS/ParentHamiltonian/SemiRegular/CopyCanonicalLocalTransport.lean`.
- **Notes:** the same refactor used `regionInjectivityDataOf_isInjective`
  definitionally (forty three-line blocks over 14 files became terms) and
  named `verticalTwoPlaquetteCycleBond_zero_ne_one`; −61 Lean lines over 21
  files.

### Twisted sites, cyclic coordinates, centralizers, virtual equivalences and unitary inversion — promoted (2026-10-11)

- **Pattern:** (a) inserting the identity on every regular bond leaves the
  twisted site coefficient unchanged (SCP10, `eq:2d:peps-with-ug-uh`);
  (b) inequalities such as `(3 : ZMod height) ≠ 2` from a small integer
  difference; (c) an element fixes a pair under simultaneous conjugation
  exactly when it lies in the common centralizer (SCP10, proof of Theorem 5.9,
  lines 1595–1610); (d) transporting G-injectivity along a linear equivalence
  of virtual spaces that intertwines the representations (local consequence of
  SCP10, Definition 5.1); (e) for a unitary `U`, `U x = y` gives `Uᴴ y = x`.
- **Seen:** (a) a private copy in `ParentHamiltonian/RegularRegionFlatness.lean`
  and three local proofs in `RegularRegionGaugeContraction.lean` and
  `RegularClosedChargePairPreparation.lean`; (b) fifty-seven inequalities in the
  string-movement files (`TorusTwoStepStringRouteHolonomy.lean`,
  `TorusSecondStringPhysicalCrossing.lean`,
  `TorusInitialStringRightPhysicalStep.lean`,
  `TorusInitialStringPhysicalCrossing.lean`, `TorusSweptHorizontalStep.lean`);
  (c) three local proofs in the pair-operator and closure-extraction diagonals;
  (d) the two numbered-graph G-injectivity proofs
  (`GraphAveragingGInjective.lean`, `GraphOrientedGInjective.lean`); (e) eight
  three-line Gram rewrites in the flux-move and bidirectional-permutation
  files.
- **Abstraction:** (a) `TNLean.PEPS.regularTwistedSite_one`
  (`TNLean/PEPS/Tensor/GraphState/RegularTwistedRegion.lean`); (b)
  `ZMod.intCast_ne_intCast_of_natAbs_sub_lt`
  (`QICLean/Algebra/Combinatorics/ZModIntCast.lean`, QICLean dependency), with the bound discharged by
  `omega`; (c) `TNLean.PEPS.conj_fixed_iff_mem_centralizer`
  (`TNLean/PEPS/Injectivity/Closure/PairConjugacy.lean`); (d)
  `TNLean.PEPS.IsGInjective.comp_virtualEquiv`
  (`TNLean/PEPS/Injectivity/Regular/GInjectivePhysicalMap.lean`); (e)
  `Matrix.conjTranspose_mulVec_eq_of_mulVec_eq`
  (`QICLean/Analysis/Isometry/UnitaryMulVecInner.lean`, QICLean dependency).
- **Notes:** −111 Lean lines over 22 files. `TNLean/PEPS/ParentHamiltonian/SemiRegular/TorusOrientedIncidentGInjectivity.lean`
  keeps its direct G-injectivity proof: there (d) forces a costly
  definitional check of the intertwining relation, which pushed the module
  past the compilation-time limit. A later pass applied (b) to six proofs of
  `2 ≠ 0` in `ZMod n` for a torus period `n ≥ 3` that went through `ZMod.val`
  or divisibility (`TorusJointFluxGeometry.lean`, `TorusVerticalFluxMove.lean`,
  `TorusTranslatedFluxMove.lean`, `TorusCorrelatedChargeFluxCrossing.lean`,
  `TorusGaugeUniqueness.lean`); every such inequality outside `PEPS/AreaLaw`
  now uses it.

### Incident edges that are not internal — promoted (2026-10-12)

- **Pattern:** an edge with an endpoint in a region `R` but not both endpoints
  in `R` crosses the boundary of `R`, proved by a case split on which endpoint
  lies in `R`, either as a private lemma or inline when splitting incident
  configurations into internal and boundary edges.
- **Seen:** nine call sites in nine files: three private copies
  (`boundary_of_incident_not_internal` in `RegularRegionProjectorCoordinates.lean`,
  `ParentHamiltonian/RegionGroundSpaceNesting.lean` and
  `ParentHamiltonian/RegularRegionOrbitCoordinates.lean`) and six inline case
  splits (`GraphOpenRegionContraction.lean`,
  `ParentHamiltonian/GraphDependentRegionSupport.lean`,
  `GraphInsertedRegionSupport.lean`, `RegularRegionCoordinates.lean`,
  `ParentHamiltonian/RegularLiftedRegionRange.lean`,
  `RegularEdgeChargeContraction.lean`).
- **Abstraction:** `ManyBody.IsRegionIncidentEdge.isRegionBoundaryEdge` in
  `QICLean/ManyBody/Sites/Lattice/Edge.lean` (QICLean dependency), combined with
  `isRegionIncidentEdge_of_regionVertex` for an edge at a region vertex.
- **Notes:** part of a −101 line refactor over 17 files, which also shared the
  plaquette-seam lemma `torusPlaquetteRegion_ne_add_two`.

### Fan endpoints, capped-partition moments and closed-cell convexity — promoted (2026-10-12)

- **Pattern:** (a) `change` blocks spelling out the coordinates of the
  endpoints of an elementary fan segment of a dyadic cell, one per side
  (Section 11, lines 299–310); (b) grouping a capped dyadic partition by scale,
  summing the geometric series and comparing powers to bound its moment of
  order `1 + e` (Lemma 9.4, `08-scanner.tex`, lines 656–664); (c) an inline
  proof that the closed rectangle of a dyadic cell is convex.
- **Seen:** (a) six files under `PEPS/AreaLaw/Geometry`: `SideEndpoints.lean`,
  `CellContacts.lean`, `SideSubdivision.lean`, `SideSubdivisionMask.lean`,
  `ActualSideMatching.lean` and `FanRuns.lean`; (b) three weighted cover
  estimates, in `TemplateCoreCover.lean`, `TemplateShellCover.lean` and
  `RectangleShellWeightedCover.lean`; (c) four files: `DummyCorners.lean`,
  `ElementarySideOpponents.lean`, `ElementarySideReciprocity.lean` and
  `SideSubdivision.lean`.
- **Abstraction:** in `TNLean.PEPS.AreaLaw.Geometry`: (a) `cellFanStart_eq`,
  `cellFanEnd_eq` (`Geometry/CellFans.lean`), used as
  `simp [cellFanStart_eq, cellFanEnd_eq, cellFanCenter, cellFanSideVector]`
  after `fin_cases`; (b) `sum_rpow_cappedDyadicPartition_le`
  (`Geometry/CappedDyadicPartitionByScale.lean`); (c)
  `convex_closure_dyadicCell` (`Geometry/DyadicClosure.lean`).
- **Notes:** both endpoint lemmas hold by definition. Together with local
  compressions, −206 lines over 11 files and −170 lines over 20 files in two
  passes; no theorem statement changed.

### Endpoint-membership splits closed by `grind` — promoted (2026-10-12)

- **Pattern:** a propositional classification of an edge relative to two
  disjoint vertex sets, closed by a sixteen-way `by_cases` split on the
  membership of both endpoints in both sets followed by `simp_all`.
- **Seen:** six classifications in
  `PEPS/Approximation/WholeGroupContraction.lean` (proof of Lemma 6.2,
  `05-frames.tex`, lines 143–157); under `PEPS/RegionBlock/`,
  `CoarseThreeSiteCoherentFrame.lean`, `CoarseThreeSite4.lean`,
  `UnionInjectivityGeneral.lean`, `UnionInjectivityGeneral2.lean`,
  `UnionInjectivityOverlapSetup.lean`, `UnionInjectivityOverlap3.lean`,
  `UnionInjectivityOverlapBridge.lean`, `InsertResidual.lean` and
  `ScalarExtraction.lean`; and `PEPS/FundamentalTheorem/Torus/Window/EndPairBoundary.lean`.
- **Abstraction:** `grind` (no annotations added), after the same unfolding;
  for region-block edge classifications, the endpoint lemmas
  `TNLean.PEPS.IsCrossingEdge.of_incident`, `IsCrossingEdge.not_incident`
  (`PEPS/FundamentalTheorem/Normal/CoarseThreeSite/CoherentFrame.lean`) and
  `boundary_right_mem`, `boundary_right_not_mem`
  (`PEPS/FundamentalTheorem/Normal/RegionInsertion/InsertedCoefficientExpansion.lean`).
- **Notes:** the module elaborates slightly faster (about 7 s against 8 s
  locally). Use `grind` for further endpoint-membership splits of this shape
  rather than a macro. Unfold first with
  `simp only [ManyBody.IsRegionBoundaryEdge, ManyBody.IsRegionIncidentEdge] at *`, adding the
  membership lemmas of the regions involved (`Finset.mem_union`,
  `Finset.mem_inter`, `Finset.mem_sdiff`, `Finset.mem_insert`);
  supply disjointness as `have := @Finset.disjoint_left.mp h`, and a
  three-block cover as `grind [hP.mem_complement_iff]`.

### Parent ground-space equivalences and ordered transports — promoted (2026-10-13)

- **Pattern:** (a) a parent ground-space equivalence built as
  `LinearEquiv.ofBijective` of a `codRestrict`ed transport, with injectivity
  proved by cancelling a left inverse by hand; (b) an ordered-edge parent
  transport statement proved in parallel with its oriented counterpart
  (SCP10, arXiv:1001.3807, Theorem 5.7 and Section 7, lines 2938–3019).
- **Seen:** (a) five equivalences, in `CopyCanonicalParentTransport.lean`,
  `OrientedCopyParentTransport.lean`,
  `GraphCoordinateCanonicalParentTransport.lean`,
  `OrientedCoordinateParentTransport.lean` and
  `RangePhysicalParentTransport.lean` under `PEPS/ParentHamiltonian/`;
  (b) the ordered statements of `CopyCanonicalParentTransport.lean` and
  `GraphCoordinateCanonicalParentTransport.lean`.
- **Abstraction:** (a) `LinearMap.submoduleEquivOfInjOn`
  (`PEPS/ParentHamiltonian/Region/RegionPhysicalGroundSpaceTransport.lean`), with
  injectivity from Mathlib's `Set.LeftInvOn.injOn`; (b) state the ordered
  result as the oriented one at `o = fun _ => false`, through
  `numberedGraphOrientedAveragingTensor_false` and
  `graphNumberedBondFamilyMatrix_orientedBondCoordinateMatrix_false`.
- **Notes:** the ordered modules import the oriented ones. No theorem
  statement changed.

### Single-qubit plus-state positivity — promoted (2026-10-08)

- **Pattern:** Identify the all-halves two-by-two density matrix with one half
  of the outer product of the vector `![1, 1]`, then apply
  `Matrix.posSemidef_vecMulVec_self_star` and nonnegative scalar multiplication.
- **Seen:** Three copies in `TNLeanTest/RegularizedPatchStationarity.lean`,
  `RegularizedPatchNoncommuting.lean`, and `RegularizedPatchZeroWeight.lean`.
- **Abstraction:** `TNLeanTest.SingleQubitConfig.plusDensity` and
  `plusDensity_posSemidef` in `TNLeanTest/Support/SingleQubitConfig.lean`.
  The three regressions use the shared density and positivity result directly.
- **Removed (2026-10-28):** the abstraction and its three call sites were
  deleted with the rest of `TNLeanTest/`.
- **Notes:** The former private `density`/`density_psd`,
  `secondDensity`/`secondDensity_psd`, and `plusDensity`/`plusDensity_posSemidef`
  pairs are removed. The singularity, noncommutation, first-variation, and
  zero-weight assertions are unchanged after unfolding the shared density.
  The four fixture files shrink by 14 lines. No new tactic or compatibility
  alias is introduced.

### Crossing edge on a walk that leaves a region — promoted (2026-10-09)

- **Pattern:** a walk in the induced domain starts in a region and ends outside it; take
  its boundary dart, cut the walk at the first endpoint of the dart, and show that the
  dart is an edge of the edge boundary no farther from the start than the walk is long.
- **Seen:** `subset_of_isSafe` (now QICLean's `ManyBody.subset_of_isSafe`),
  `card_crossingTerms_le_edgeBoundary` in `TNLean/PEPS/AreaLaw/Polygons/SafeRectangles/TailParameter.lean`, and
  `TNLean/PEPS/AreaLaw/Scanner/Histories/SupportLocalization.lean`.
- **Abstraction:** the lemma `ManyBody.exists_edgeBoundary_of_walk` in
  `QICLean/ManyBody/Sites/GraphBoundary.lean` (QICLean dependency) returns the boundary
  edge, its endpoint in the region and the shortened walk, for any graph; the three call
  sites use it.
- **Notes:** `ManyBody.exists_edgeBoundary_near` in the same file is the analogue in the
  extended graph distance.

### Retained pieces of the all-midpoint fan — promoted (2026-10-09)

- **Pattern:** repeat the region of a fan triangle after deleting the actual
  successor color-change radials and intersecting with the open ball of
  radius equal to the cell's half-side.
- **Seen:** three descriptions across `FanInactiveSeams.lean` (the statement
  and its local proof expression) and `FanRunConnectedness.lean`.
- **Abstraction:** `cellFanCutPiece` in
  `TNLean/PEPS/AreaLaw/BirthRegions/Fans/FanInactiveSeams.lean` names this common set.
- **Refactor:** the inactive-radial statement and proof refer directly to the
  definition; the connected-run proof uses it for its family of pieces and
  unfolds it only in the final union identity.
- **Notes:** the fan has all side midpoints, the colors lie in `Fin 2`, and
  the radius and deleted radials are derived from the same actual cell and
  coloring. No added hypothesis or more general construction is introduced.

### Rectangular sandwich of a matrix product operator word — promoted (2026-10-08)

- **Pattern:** replace every letter `U i j` of a nonempty word by `A * U i j * B` with
  `B * A = 1` and telescope, so that the word evaluation is `A * evalWord U is js * B`.
- **Seen:** `evalWord_padBond` (an isometry and its adjoint) and `evalWord_virtualSandwich`
  (a bond similarity) in `TNLean/MPS/MPU/`, beside the Kraus form
  `Kraus.evalWord_compress_of_left_absorb`.
- **Abstraction:** `MPOTensor.evalWord_sandwich` in `TNLean/MPS/MPU/CanonicalForm/VirtualSandwich.lean`, for
  rectangular `A` and `B`.
- **Refactor:** `evalWord_padBond` and `evalWord_virtualSandwich` are one-line instances.

### Rank from a factorization and an identity minor — promoted (2026-10-08)

- **Pattern:** prove `rank M = k` from `M = P * Q` through `k` (upper bound) and a `k × k`
  submatrix equal to the identity (lower bound).
- **Seen:** four cut-rank proofs in `TNLean/MPS/Examples/ControlledZ/ControlledZ.lean` and
  `leftRank_oddRingTensor` in `TNLean/MPS/Examples/OddRing.lean`.
- **Abstraction:** `Matrix.rank_eq_card_of_eq_mul_of_submatrix_eq_one` in
  `QICLean/Algebra/Matrix/MatrixRankOfFactor.lean` (QICLean dependency).
- **Refactor:** all five call sites use the lemma; the private helpers are deleted.

### Functional calculus under a unitary conjugation — promoted (2026-10-08)

- **Pattern:** `f (x * A * xᴴ) = x * f A * xᴴ` for a unitary `x` and Hermitian `A`, and the same
  for `PosSemidef.supportInvSqrt`.
- **Seen:** general `Matrix` lemmas that had been placed in `TNLean/MPS/MPU/Simple/SourceFactorChoice.lean`.
- **Abstraction:** `Matrix.IsHermitian.cfc_eq_of_eq_unitary_conj`,
  `Matrix.PosSemidef.supportInvSqrt_eq_of_eq_unitary_conj` and
  `Matrix.conjTranspose_mul_unitary` in `QICLean/Analysis/FunctionalCalculus/CfcUnitaryConjugation.lean` (QICLean dependency).
- **Refactor:** the MPU module imports the algebra module.

### Connectivity from two run-support memberships — promoted (2026-10-08)

- **Pattern:** Convert membership of two fan slots in one run's support into
  equality of their connected-component identifiers before applying colour
  constancy.
- **Seen:** Three transfers in `BeltRunInterfaces.lean` and one in
  `DummyRunInterfaces.lean`.
- **Abstraction:** Mathlib already provides
  `SimpleGraph.ConnectedComponent.reachable_of_mem_supp` and
  `SimpleGraph.ConnectedComponent.eq`. Their composition replaces all four
  manual pairs of support-membership equalities. No additional theorem or
  tactic is needed.
- **Notes:** The two existing belt-interface statements are unchanged. Both
  receive fresh whole-file verification with the dummy-interface contribution.

### Boundary geometry of an elementary side — promoted (2026-10-07)

- **Pattern:** Derive nondegeneracy and the constant square-boundary coordinate
  of an elementary side, allowing arbitrary midpoint subdivisions.
- **Seen:** The two opposing-region existence cases in
  `ElementarySideOpponents.lean` and the opposing-region uniqueness proof in
  `ElementarySideOpponentUniqueness.lean`.
- **Abstraction:** `cellFan_elementary_geometry` promotes the existing private
  statement and proof unchanged in `ElementarySideOpponents.lean`. The two
  existing callers and the new uniqueness proof use this common theorem.
- **Notes:** No compatibility alias or additional hypothesis is introduced.
  The existing existence statement is unchanged; its complete source file
  receives fresh verification with the two new declarations.

### Four orientations of fine-cell endpoints — promoted (2026-10-07)

- **Pattern:** Identify the ordered whole-side endpoints from the cell center
  and side vectors, then recognize the two endpoints as binary cell corners.
- **Seen:** The coordinate calculation in `CellContacts`, the full-mesh
  witnesses in `DummyCorners`, and the corner witnesses in `ActualSideMatching`.
- **Abstraction:** `cellFan_unsplit_endpoints_coordinates` and
  `cellFan_unsplit_endpoints_are_corners` in `SideEndpoints.lean`. The existing
  coordinate statement and proof move unchanged to their shared owner; the
  corner witnesses follow from that formula.
- **Refactor:** All three callers use the shared lemmas. The promotion removes
  38 net lines from `CellContacts`, 30 from `DummyCorners`, and the 25-line
  private corner table from `ActualSideMatching`; the shared owner has 88
  lines. The five older public statements stay unchanged.
- **Notes:** A scoped pattern scan of the five completed proof modules finds
  the remaining whole-side and half-side rectangle conversions only within
  `CellContacts`, below the threshold across two files. No new tactic or
  compatibility alias is introduced.

### Actual fine-cell containment in a layer — promoted (2026-10-07)

- **Pattern:** Rewrite the exact union over actual fine-layer indices and insert
  the indexed cell as one summand.
- **Seen:** Three copies in `NonbeltPrimaries.lean`,
  `FineMarkSeparation.lean` and `SideSubdivision.lean`.
- **Abstraction:**
  `TNLean.PEPS.AreaLaw.Geometry.dyadicCell_subset_dyadicLayer_of_mem_fineLayerIndices`
  in `LayerPartition.lean`. It requires only the aligned exponents and actual
  index membership, including empty layers and arbitrary origins and radii.
- **Refactor:** All three callers use the lemma. The closure callers apply
  `closure_mono` to the same containment conclusion. No theorem statement changes.

### Pointwise comparison of finite-chain symmetries — promoted
- **Pattern:** compare invariance at every applicable chain length by proving
  equivalent operator equations pointwise, for symmetries with the same
  applicable lengths.
- **Seen:** six uses across
  `TNLean/MPS/Examples/Shift/SwapSymmetryTransport.lean` and
  `TNLean/MPS/Examples/Shift/SwapBlockedSymmetryTransport.lean`, in the adjunction,
  transposition and conjugation comparisons (2026-10-03).
- **Abstraction:** `MPOTensor.isInvariantUnderSymmetry_iff_of_pointwise` in
  `TNLean/MPS/MPU/Equivalence/Equivalence.lean` performs the common quantifier reduction once.
- **Notes:** the original four-line `forall_congr'`/`imp_congr_right` block is
  removed from all six sites. The helper requires equality of the applicable
  lengths and pointwise equivalence of the actual operator fixed equations;
  it assumes no path or canonical-form certificate.

### Quasi-local MPS expectation on an interval — promoted (2026-10-07)

- **Pattern:** Rewrite the quasi-local MPS expectation of an interval
  observable by unfolding the interval inclusion, applying the interval
  formula, and cancelling the coordinate equivalence.
- **Seen:** Six parent-Hamiltonian modules repeated the same three-step
  rewrite.
- **Abstraction:** `MPSTensor.quasiLocalExpectation_quasiLocalIntervalObservable`
  in `LocalObservableQuasiLocalState`, next to the interval formula it uses.
- **Refactor:** All known callers use the lemma.

### A positive binary measurement from an orthogonal projector — promoted (2026-10-03)

- **Pattern:** Derive Hermiticity, positivity, idempotence, orthogonality and
  completeness for a projector and its complement.
- **Occurrences:** The return measurement in `PEPS/Injectivity/Charge/RegularChargePair.lean`,
  the physical charge measurement in `PEPS/Injectivity/Charge/RegularTwoSitePhysicalChargeMeasurement.lean`,
  and the physical transport in `QICLean/Algebra/Hermitian/BinaryProjectionFamily.lean`.
- **Abstraction:** `Matrix.binaryProjectionFamily_complete` in
  `QICLean/Algebra/Hermitian/BinaryProjectionFamily.lean` (QICLean dependency); all three calculations use this lemma.
- **Related reuse:** `Matrix.scaledProjectionTransport_properties` replaces the
  private transported-projection calculation in the two-site charge measurements.
  It proves positivity and the coefficient-map intertwiner from the explicit
  scaled Gram identity, support identity and commuting virtual projector.

### Absorption of the regional regular projector — promoted (2026-10-03)

- **Pattern:** Expand the product physical map, apply local absorption of the
  regular averaging projector, and reassemble the product to obtain AP=A.
- **Abstraction:** `regionPhysicalProductMatrix_mul_regularLocalProjector` in
  `PEPS/Injectivity/Regular/RegularPhysicalUnitaryTransport.lean` states this regional identity once.
- **Reuse:** The physical charge-pair image proof and original-spin return
  measurement use it directly. The two-site local data calculation already uses
  `regularSiteMap_projector_coefficients`, the same underlying local identity.
  The return measurement also uses `Matrix.exists_binaryProjectionFamily_transport`
  for the complete positive measurement on the full physical space.

### Column selection identified with a fixed-input contraction — promoted (2026-10-07)

- **Pattern:** Select a nonzero column with
  `exists_column_ne_zero_of_traceNorm_sub_pure_le`, rewrite it as the
  contraction of the network with the input fixed, and repackage.
- **Seen:** Two sites in `TNLean/PEPS/Approximation/Routing/VectorColumn.lean` and two
  in `TNLean/PEPS/Approximation/Routing/SquareGridColumn.lean`.
- **Abstraction:** `exists_eq_column_ne_zero_of_traceNorm_sub_pure_le` in
  `ColumnSelection`, taking a family `ψ z` identified with the columns `σ|z⟩`.
- **Refactor:** Both square-grid sites use it. The two `VectorColumn` sites
  already state their conclusion for the column itself and take the base lemma
  directly, with no rewrite step.

### Periodic norm as transfer trace — promoted (2026-10-06)

- **Pattern:** Apply the physical expectation trace identity to the identity
  observable and simplify its action to obtain the periodic squared norm.
- **Seen:** The canonical norm limit and two finite full-ring proofs repeated
  the same calculation, in addition to the existing `WindowClustering` lemma.
- **Abstraction:** The existing public
  `MPSTensor.inner_mpvState_self_eq_trace` is moved unchanged to its lower owner
  `WindowCorrelator`; no alias or second declaration is added.
- **Refactor:** All three new callers use the existing identity. The clustering
  owner still imports it transitively through `WindowOperatorSupport`.

### Canonical purity consequences — promoted (2026-10-05)

- **Pattern:** From a faithful canonical stationary density and the simple
  peripheral eigenspace property, derive irreducibility and peripheral
  primitivity before applying a twisted-transfer theorem.
- **Seen:** The source spectral theorem and physical selection rule repeated
  this reduction; finite physical endpoints need the same consequences.
- **Abstraction:** `MPSTensor.pureCanonical_isIrreducibleMap_and_isPrimitive`
  in `PureTwistedSpectrum`; the existing two consumers and the new canonical
  endpoint theorem use it without altering their mathematical hypotheses.
- **Notes:** Actual-import validation of the combined analytic refactor is
  recorded separately in the String Order integration audit.

### Logarithmic normalization cutoff — promoted (2026-10-05)

- **Pattern:** Turn `(log K - log ε) / r ≤ x` into `K exp(-rx) ≤ ε`.
- **Seen:** The three eventual-nonvanishing proofs in
  `InhomogeneousMixingPreparation`, `VaryingReferencePreparation`, and
  `RectangularPreparation`.
- **Abstraction:** `mul_exp_neg_mul_le_of_div_log_le` in
  `InjectivityCutoff`, using the existing exponential threshold theorem.
- **Refactor:** Three copied arithmetic blocks become calls to the shared bound.

### Sites in a one-block partition — promoted (2026-10-05)

- **Pattern:** Proving that the site map of a singleton partition is the identity
  by finite-index extensionality and unfolding the block offset.
- **Seen:** Five uses in `RectangularPreparation`, `VaryingReferencePreparation`,
  `InhomogeneousMixingPreparation`, and `OrderedMixingPairRate`.
- **Abstraction:** `MPSPreparation.blockSite_singleton` in `BlockSites`.
- **Refactor:** All five consumers use the shared identity.

### Uniform Gram/transfer reshuffling — promoted (2026-10-05)

- **Pattern:** Reshuffle the transfer-matrix error into the physical Gram
  error, bound the reshuffling by its operator norm, and reverse the same
  involution when starting from a Gram estimate.
- **Seen:** `InhomogeneousOverlap`, `VaryingReferenceOverlap`, and
  `InhomogeneousChoiResidual` repeated this fixed-dimensional argument.
- **Abstraction:** `MPSTensor.exists_norm_gram_transferMatrix_sub_le` in
  `PositivePartRate` proves both directions with one constant chosen before
  the physical dimension, tensor, and positive semidefinite reference.
- **Notes:** Both polar estimates and the actual-site/window Choi consumers
  use the same comparison; the fixed-reference inverse wrapper is removed.
  No generic channel definition or new import is introduced.

### Transported-reference Choi residual estimate — promoted (2026-10-05)

- **Pattern:** Subtract trace-preparation terms from actual block channels,
  compose the completely positive residuals, and bound their normalized Choi
  traces before reshuffling to the physical Gram matrix.
- **Seen:** `InhomogeneousPositivePartRate` and `WindowMixing` previously needed
  the same residual/trace bookkeeping with different reference hypotheses.
- **Abstraction:**
  `MPSPreparation.norm_gram_blockTensor_sub_transport_le_of_choi_domination`
  in `InhomogeneousChoiResidual` handles varying strengths and minorizers.
- **Notes:** This is a substantive transported-reference estimate, not a new
  tactic. The common faithful theorem preserves its signature and exponent;
  the new fixed-window consumer supplies its own compatible references.

### Simultaneous permutation invariance of matrix entries — promoted (2026-10-03)

- **Pattern:** Convert simultaneous invariance of matrix entries into commutation
  with the associated permutation matrix.
- **Seen:** Regular cycle flux creation, two-site charge-projector commutation,
  and regional charge-reference preparation.
- **Abstraction:** `Matrix.commute_permMatrix_of_entry_invariant` in
  `QICLean/Algebra/Matrix/PermutationMatrixCommute.lean` (QICLean dependency), over an arbitrary semiring.
- **Refactor:** The old private theorem is removed, and all three consumers
  use the shared entry argument.

### Induced walks after extension by exterior operators (promoted, 2026-10-03)

`regularRegionInternalOperators_bondExtension` restricts an extended assignment
back to its original internal operators. `regularWalkHolonomy_induced_bondExtension`
then evaluates an induced-region walk directly with the original assignment.
They are defined in `TNLean/PEPS/Injectivity/Flux/RegularTwoCycleGlobalFluxMove.lean` and replace
repeated restriction proofs in the two-plaquette joint measurement, the
three-plaquette output measurement, and the routed reunion measurement.

### Local projector commutation from independent vertex translations — promoted (2026-10-02)

- **Pattern:** Express the product of local regular averaging projectors as the
  scalar average of independent vertex translations, then move commutation
  through the finite sum and scalar action.
- **Seen:** `RegularCycleControlledSupport.lean`,
  `RegularTwoCyclePhysicalFluxMove.lean`, and
  `RegularCyclePhysicalFluxCreation.lean`.
- **Abstraction:** `commute_regionLocalProjector_of_vertexTranslation` in
  `TNLean/PEPS/Injectivity/Regular/RegularCycleControlledSupport.lean` gives the mathematical
  commutation criterion for the actual regional projector.
- **Notes:** All three consumers retain their derived translation commutation.
  The helper adds no state or Gram assumption, and all public signatures remain
  unchanged.

### Adjoint of dependent block diagonals (promoted, 2026-10-02)

- **Pattern:** Expand dependent block-diagonal entries to move conjugate
  transpose through the block construction.
- **Occurrences:** `QICLean/Representation/Permutation/FiniteGroupCommutant.lean`,
  `QICLean/Algebra/MatrixAlgebra/ScalarCommutant.lean`, and
  `QICLean/Algebra/Matrix/DependentBlockDiagonal.lean`.
- **Promotion:** Reuse Mathlib's `Matrix.blockDiagonal'_conjTranspose`.
  The finite-group commutant proof removes its private entrywise copy and
  rewrites directly with this theorem; the companion-library consumers
  already use it.
- **Notes:** No new helper or tactic is needed.

### Weighted isotypic scalar action (promoted, 2026-10-02)

- **Pattern:** Expand a weighted character-projector sum on an irreducible
  summand, replace each projector by its character-equality indicator,
  and retain the weight of that summand.
- **Occurrences:** `RepresentationDelta.deltaOperator_apply_of_mem`,
  `CharacterProjectorTwirl.averageMap_linHom_rep`, and the reciprocal
  coefficient in `RepresentationDeltaInverse.deltaOperatorInverse_apply_of_mem`.
- **Promotion:** `Representation.sum_smul_charProjector_apply_of_mem` in
  `QICLean/Representation/Character/Projector.lean` (QICLean dependency). All three calculations
  use this mathematical helper. The same module proves that every such
  isotypic scalar operator commutes with the group action.
- **Notes:** The helper imports only the character-projector foundation,
  so the weighted trace operator and its inverse share it without an
  import cycle. The two earlier calculations lose their indicator-sum proofs.

### Positivity of weighted character projectors (promoted, 2026-10-02)

- **Pattern:** Express a weighted sum through occurring irreducible characters,
  obtain the corresponding subrepresentation, inherit unitarity there, and
  sum its positive character projectors with nonnegative coefficients.
- **Occurrences:** `RepresentationDeltaPositive.isPositive_deltaOperator_of_unitary`
  and `RepresentationThetaPositive.isPositive_thetaOperator_of_unitary`.
  Positive representation weights require the same argument in subsequent
  bond constructions.
- **Promotion:** `Representation.isPositive_sum_smul_charProjector_of_nonneg`
  in `QICLean/Representation/Character/DeltaPositive.lean` (QICLean dependency). Both calculations use
  this lemma and retain only their scalar nonnegativity arguments.
- **Notes:** This is a mathematical positivity statement, not a tactic wrapping
  finite-sum induction; the orthogonal character-projector argument is proved once.

### Equality on irreducible summands (promoted, 2026-10-02)

- **Pattern:** Choose Maschke's internal direct sum, compare endomorphisms
  on each summand, and install its irreducibility instance from the atom witness.
- **Occurrences:** `CharacterProjector.sum_charProjector_irreducibleCharacters`,
  `CharacterProjectorWeighted.sum_smul_charProjector_commute` and
  `charProjector_mul_self`, `CharacterProjectorTwirl.averageMap_linHom_rep`,
  `RepresentationDeltaInverse.deltaOperatorInverse_mul`,
  `SemiRegularGroupAlgebra.isSemiRegular_of_linearIndependent`, and
  `RepresentationTheta.thetaOperator_pow_four`.
- **Promotion:** `Representation.linearMap_ext_on_irreducible` in
  `QICLean/Representation/Character/Projector.lean` (QICLean dependency); the listed calculations use this
  finite-dimensional mathematical extensionality lemma.
- **Notes:** The chosen-decomposition calculation in
  `exists_mem_character_eq_of_mem_irreducibleCharacters` remains on the existing
  `DirectSum.IsInternal.linearMap_ext`: its hypothesis concerns that specific
  family, not every irreducible subrepresentation. Replacing it by the stronger
  quantified criterion would require the character-occurrence theorem being proved.

### Product maps on coherent finite sums — promoted (2026-10-02)

- **Helper:** `TNLean.PEPS.physicalProductMap_sum_prod` in
  `TNLean/PEPS/Injectivity/Multiplicity/TorusPhysicalCoherentMap.lean`.
- **Use:** apply one rectangular coefficient matrix independently to the
  factors of a finite coherent sum. Interchange the configuration sum and
  coherent-label sum, then use Mathlib `Fintype.prod_sum` once.
- **Consumers:** actual multiplicity restoration of the weighted torus state
  and transport of coherent bond coefficients between orthonormal coordinates.

### Transport of coherent bond products — promoted (2026-10-02)

- **Pattern:** Rewrite the coherent contraction, transform every one-bond
  vector, and reconstruct the finite sum of bond products.
- **Seen:** Six coefficient calculations across
  `PEPS/Injectivity/Multiplicity/TorusMultiplicityBondState.lean`,
  `PEPS/Injectivity/Multiplicity/TorusBlockMultiplicityState.lean`,
  `PEPS/Injectivity/Multiplicity/TorusBondCoordinateTransport.lean`, and
  `PEPS/Injectivity/Multiplicity/GraphAveragingBondState.lean`.
- **Abstraction:** `physicalProductMap_sum_prod_eq` in
  `PEPS/Injectivity/Multiplicity/PhysicalCoherentTransport.lean` reduces each consumer directly to its
  mathematical single-bond vector identity. It reuses
  `physicalProductMap_sum_prod` and replaces the repeated product congruence.
- **Related helper:** `physicalProductMap_eq_on_inclusion_range` in the same
  module extends equality after one inclusion to the product inclusion range.
  The torus and general-graph full-domain isometry proofs use this shared lemma.
- **Notes:** No custom tactic is needed. The remaining coefficient-level
  congruences outside transport use Mathlib's `congr!` where appropriate.

### Weighted blocks and actual torus multiplicity restoration — promoted (2026-10-02)

- **Pattern:** rewrite the coherent dressed-state expansion, reconstruct weighted
  diagonal blocks with matching-sector inclusion, and apply the multiplicity map
  to each factor of every vertex-label summand.
- **Sites:** the orthonormal-sector and explicit fourth-root block constructions
  in `PEPS/Injectivity/Multiplicity/TorusMultiplicityBondState.lean` and
  `PEPS/Injectivity/Multiplicity/TorusBlockMultiplicityState.lean` contained four repeated congruence blocks.
- **Promotion:** `torusBondRegrouping_dressedAveragingSite_of_weightedBlocks`
  proves support and the actual state equality from the single-bond matrix identity.
  Both constructions derive that identity and commutation before using the helper;
  their duplicated coherent-state arguments have been removed.

### Common bond operators outside a region — promoted (2026-10-02)

- **Pattern:** show an incident edge at an exterior vertex is not internal,
  derive equality of exterior twisted site tensors, and apply the identity
  vertex gauge to obtain one common crossing-boundary transport.
- **Seen:** the global movement and coherent global creation arguments in
  `PEPS/Injectivity/Flux/RegularTwoCycleGlobalFluxMove.lean` and
  `PEPS/Injectivity/Flux/RegularCycleGlobalFluxCreation.lean`; four incident-edge exclusions
  and three twisted-site expansions in the 130-file PEPS scan.
- **Abstraction:**
  `regularTwistedSite_regularRegionBondExtension_eq_outside` and
  `openRegionWeight_regularTreeCycleBondExtension` in the global movement
  module. Both movement and creation consumers apply these shared identities;
  their public statements are unchanged.
- **Notes:** the boundary transport is independent of the internal cycle
  assignment. It is derived from the actual crossing operators, rather than
  supplied as a contraction hypothesis. No new tactic is needed.

### Uniform open-column action on an actual cut — promoted (2026-10-02)

- **Pattern:** obtain the same scalar action on every boundary column, assemble
  the open-region matrix identity, and multiply by the complementary matrix.
- **Seen:** the private plaquette measurement argument in
  `PEPS/Injectivity/Flux/TorusPlaquetteFluxMeasurement.lean` and the joint-flux measurement in
  `PEPS/Injectivity/Flux/TorusJointFluxMeasurement.lean`; the cycle-permutation global consumer
  requires the same actual cut implication.
- **Abstraction:**
  `mul_regularPhysicalCutMatrix_eq_smul_of_openRegion_eigen` in
  `PEPS/Tensor/GraphState/RegularOpenRegion.lean` proves the implication from the
  actual cut factorization. Both measurement consumers now use it.
- **Notes:** this is a mathematical statement about all actual boundary columns,
  not an assumed global eigenstate identity. No unitarity hypothesis is needed.

### Combining commuting representation weights — promoted (2026-10-02)

- **Pattern:** move a power of a commuting weight past a representation factor,
  then combine the two representation factors.
- **Seen:** `PEPS/Injectivity/Multiplicity/TorusThetaBondState.lean`, `PEPS/Injectivity/Multiplicity/GraphAveragingBondState.lean`,
  and `PEPS/Injectivity/Multiplicity/GraphOpenAveragingBondState.lean`.
- **Abstraction:** `MonoidHom.mul_commuting_pow_mul` and its adjacent-weight
  specialization `MonoidHom.mul_weight_mul_weight_mul` in
  `QICLean/Algebra/MonoidAux.lean` (QICLean dependency); all three callers use these results.
- **Notes:** the proof uses the existing commutation and homomorphism laws.
  No additional representation or contraction hypothesis is introduced.

### Conjugation leaves the conjugacy-class quotient unchanged — promoted (2026-10-02)

- **Pattern:** exhibit the conjugating element, use symmetry of conjugacy,
  and conclude equality in the conjugacy-class quotient.
- **Seen:** the former private class calculation in
  `PEPS/Injectivity/Flux/RegularCycleFluxMeasurement.lean` and the two component class
  calculations in `PEPS/Injectivity/Flux/RegularThreePlaquetteDoubleExchange.lean`.
- **Abstraction:** `ConjClasses.mk_conjugate` in
  `QICLean/Algebra/MonoidAux.lean` (QICLean dependency) proves the group identity once.
  The measurement module uses it at both former call sites; the exchange
  module uses it on the two derived conjugate component formulas.
- **Notes:** the result requires only a group, with no finiteness or
  representation hypothesis. The former private helper is removed.

### Ordered non-tree bonds under graph isomorphisms — promoted (2026-10-02)

- **Pattern:** split the two possible sorted endpoint orders, cancel the
  graph isomorphism, and contradict adjacency in the original tree.
- **Seen:** the native chord constructions in
  `PEPS/Graph/Plaquette/TwoPlaquetteGeometry.lean`,
  `PEPS/Graph/Plaquette/TranslatedTwoPlaquetteGeometry.lean`, and
  `PEPS/Graph/Plaquette/ThreePlaquetteGeometry.lean`.
- **Abstraction:** `Edge.comap_adj_map_iff` in
  `PEPS/Graph/Region/EdgeMapSubgraph.lean` proves the adjacency equivalence for any
  transported graph. All three certificate proofs now use its negation.
- **Notes:** the result requires only the ordered vertex sets and the graph
  isomorphism, with no finiteness or tree hypothesis. The endpoint sorting
  argument is removed from every known caller; no auxiliary tactic is needed.

### Conditional group-column action on the actual cut — promoted (2026-10-02)

- **Pattern:** encode group-valued boundary configurations, introduce the common
  indicator scalar, and transport a conditional column identity to the cut.
- **Seen:** `PEPS/Injectivity/Flux/TorusPlaquetteFluxMeasurement.lean`,
  `PEPS/Injectivity/Flux/TorusJointFluxMeasurement.lean`, and
  `PEPS/Injectivity/Flux/TorusThreePlaquetteOutputMeasurement.lean`.
- **Abstraction:** `mul_regularPhysicalCutMatrix_eq_ite_of_openRegion_eigen` in
  `PEPS/Tensor/GraphState/RegularOpenRegion.lean` derives the numbering and scalar
  internally from the existing uniform scalar action theorem. All three
  consumers now apply the conditional implication directly.
- **Notes:** the condition is uniform over actual group-valued boundary labels.
  Neither unitarity nor a nonzero global-state assumption is needed. Public
  measurement statements are unchanged; their repeated numbering and scalar
  calculations are removed.

### Coherent weighted-block multiplicity restoration (promoted, 2026-10-02)

- Pattern: derive matching-sector support and multiplicity restoration from a
  coherent product of square-root weighted diagonal matrix blocks.
- Promotion: `coherentWeightedBlocks_support_restore` and
  `exists_isometric_coherentWeightedBlocks` in
  `TNLean/PEPS/Injectivity/Multiplicity/CoherentMultiplicityTransport.lean`.
- Consumers: the actual graph and torus weighted-state support theorems, and
  the actual group-inserted closed-graph isometry theorem. The ordinary matrix
  hypothesis remains distinct from an assumed contraction identity; every
  actual-state consumer derives its coherent expansion.

### Native plaquette transport — promoted (2026-10-02)

- **Pattern:** unfold the four actual plaquette steps, reverse the top and left
  transports, and evaluate the resulting ordered group product.
- **Seen:** `PEPS/Injectivity/Flux/TorusPlaquetteFluxMeasurement.lean`,
  `PEPS/Injectivity/Flux/TorusTwoPlaquetteFluxHolonomy.lean`,
  `PEPS/Graph/Plaquette/TorusJointFluxGeometry.lean`, and
  `PEPS/Graph/Plaquette/TorusThreePlaquetteFluxGeometry.lean`; both orientations are also
  required by the four-endpoint string calculation.
- **Abstraction:** `regularWalkHolonomy_torusPlaquetteWalk` and
  `regularWalkHolonomy_torusPlaquetteWalk_reverse` beside the defining walk
  in the measurement module. The native consumers use the common formulas.
- **Notes:** each directed edge is retained, including seam reversals. The
  formulas require a group, with no finite-group, physical-state, or supplied
  holonomy hypothesis. The outer six-step walks still have their own ordered
  products. No tactic or separate compatibility module is needed.

### Sorted-edge endpoint comparison — promoted (2026-10-02)

- **Pattern:** compare the two endpoint orders of native sorted edges, or
  distinguish them by a coordinate constant on one pair of endpoints.
- **Seen:** repeated plaquette and translated-movement edge inequalities in
  `PEPS/Injectivity/Flux/TorusPlaquetteFluxMeasurement.lean` and
  `PEPS/Injectivity/Flux/TorusTranslatedFluxMove.lean`; the vertical movement needs the same
  endpoint comparison.
- **Abstraction:** `Edge.ofAdj_eq_iff_endpoints` and
  `Edge.ofAdj_ne_of_endpoint_coordinates` in `PEPS/Graph/Region/EdgeMapSubgraph.lean`.
  Both former private coordinate helpers are removed and their callers use
  the common result.
- **Notes:** the coordinate function is arbitrary. The argument does not
  impose a lattice orientation or a finite vertex set.

### Sparse cycle assignments — promoted (2026-10-02)

- **Pattern:** reconstruct an internal assignment from identity on a spanning
  tree and a small explicit list of non-tree bonds.
- **Seen:** the two private horizontal support proofs in
  `PEPS/Injectivity/Flux/TorusTranslatedFluxMove.lean` and
  `PEPS/Injectivity/Flux/TorusTwoPlaquetteFluxHolonomy.lean`, and the vertical movement proof.
- **Abstraction:** `regularTreeCycleAssignment_eq_of_support` and its
  two-bond specialization `regularTreeCycleAssignment_twoSupport`, beside
  the defining assignment in `PEPS/Injectivity/Flux/RegularTwoCycleFluxMove.lean`.
- **Notes:** the support conditions concern the actual bond assignment,
  rather than a supplied contraction identity. The single-flux consequence
  `regularTwoCycleMove_single` is also public in the defining module and is
  used by horizontal and common-gauge vertical movement. Its former private
  name is removed; no compatibility alias is retained.

### Native seven-edge transport reconstruction — promoted (2026-10-03)

- **Pattern:** compare the seven directed transports of a two-plaquette
  induced graph, then recover its ordered bond coefficients.
- **Seen:** the first rightward physical string step and the two upward
  physical crossing steps in `TorusInitialStringRightPhysicalStep.lean`,
  `TorusInitialStringPhysicalCrossing.lean`, and
  `TorusSecondStringPhysicalCrossing.lean`.
- **Abstraction:** `twoPlaquette_internal_eq_of_edgeTransports` compares
  the abstract seven-edge graph once. Its horizontal and vertical
  corollaries use the actual induced-graph isomorphisms. The helpers in
  `RegularInternalGaugeTransport.lean` recover coefficients from directed
  transports and extend equality across one actual regional cut.
- **Refactor:** all three consumers supply only their seven scalar
  transport equalities. The two upward reconstruction proofs lose 175
  and 185 lines; the rightward module loses 27 lines. The geometry and
  the actual group coefficients remain explicit.
- **Validation:** the shared table and all three consumers pass the
  package Lean options at the default heartbeat limit. Their theorem
  audits use only the ordinary logical axioms.

### Physical coordinate permutations from translation equivariance — promoted (2026-10-03)

- **Pattern:** Conjugate a coordinate permutation by the actual spanning-tree
  equivalence, transport its vertex-translation commutation, and apply the
  permutation-matrix homomorphism. Average the translations to obtain
  commutation with the product local invariant projector.
- **Seen:** The controlled-boundary argument in
  `PEPS/Injectivity/Regular/RegularCycleControlledSupport.lean`, the cycle argument in
  `PEPS/Injectivity/Flux/RegularCyclePermutation.lean`, and the charge-reference operation in
  `PEPS/Injectivity/Charge/RegularChargeFluxCoordinateTransport.lean`.
- **Abstraction:** `regularRegionCoordinatePhysicalPermutation` and its
  `_commute_vertexTranslation` and `_commute_localProjector` theorems in
  `PEPS/Injectivity/Regular/RegularCycleControlledSupport.lean`. All three consumers supply only
  their derived coordinate equivariance.
- **Notes:** This is the rule-of-three promotion. The two existing proof bodies
  decrease from 33 to 7 nonblank lines, excluding the shared theorem and the
  newly added charge consumer. Their public signatures remain unchanged.
  The criterion supplies no Gram or contraction assumption and introduces no
  import cycle.
### Averaged left inverse of a G-injective MPS tensor (promoted, 2026-10-02)

- **Pattern:** Extract the invariant tensor and its averaged left inverse from
  general G-injectivity, then rewrite map invariance as conjugation invariance
  of every physical tensor coefficient.
- **Seen:** The concatenation proof in `PEPS/Injectivity/GInjective/GInjectiveMPS.lean`, both original
  intersection and closure proofs in `PEPS/Injectivity/GInjective/GInjectiveMPSIntersection.lean`,
  and the inhomogeneous intersection proof in
  `PEPS/Injectivity/GInjective/GInjectiveStripIntersection.lean`.
- **Abstraction:** `IsGInjective.exists_mpsLeftInverse` in
  `TNLean/PEPS/Injectivity/GInjective/GInjectiveMPS.lean` combines the existing general left-inverse
  theorem with the conjugation-invariance characterization.
- **Notes:** All four consumers use this mathematical helper. The repeated
  conjugation rewrite is removed; the helper adds no mathematical hypothesis
  and does not require a finite physical alphabet.

### Regional PEPS subspace inclusion by open contraction columns — promoted (2026-10-02)

- **Pattern:** Rewrite the regional ground space as the span of its actual
  open contraction columns, apply `Submodule.span_le`, and extract each
  crossing configuration from the generator range.
- **Seen:** Twice in `PEPS/ParentHamiltonian/Regular/RegularRegionFlatness.lean`
  (exposure into canonical coordinates and recovery through the inverse),
  and once in `RegularRegionBondRightInvariance.lean`
  (exposed shared-bond right invariance).
- **Abstraction:** `TNLean.PEPS.regionGroundSpace_le_iff` in
  `TNLean/PEPS/Tensor/Region/RegionGroundSpace.lean` gives the universal
  subspace property of the actual regional contraction.
- **Notes:** All three consumers use this mathematical equivalence. It
  composes Mathlib's `Submodule.span_le` and `Set.range_subset_iff`, adds no
  hypotheses, and leaves the consumer theorem signatures unchanged.

### Finite linear combinations in a supported subspace — promoted (2026-10-02)

- **Pattern:** prove membership of a sum by `Submodule.sum_mem`, then prove
  each scalar multiple belongs by `Submodule.smul_mem`.
- **Seen:** regional support transport in
  `PEPS/ParentHamiltonian/Region/RegionPhysicalGroundSpaceTransport.lean`,
  `VertexInverseRegionSlice.lean`, and `VertexVirtualParentTransport.lean`.
- **Abstraction:** existing Mathlib `Submodule.sum_smul_mem`; all three
  consumers now apply it directly. No new lemma or tactic is needed.
- **Notes:** the summands are actual regional slices, transformed by regional
  site maps or site inverses. The scalar coefficients come from the
  complementary region; no positivity assumption is involved.

### injectivity under translations of a torus region — promoted
- **Pattern:** transport blocked-region injectivity along a torus translation,
  then replace the transported tensor by the original translation-invariant tensor.
- **Seen:** four uses in `TorusWitnessTranslate.lean`,
  `TorusTranslatedScalarComparison.lean`, and `TorusWindowGaugeUniqueness.lean`.
- **Abstraction:** the existing `regionBlockedTensorInjective_translate` now lives in
  `TorusTranslationInvariant.lean`, so the witness, scalar and uniqueness arguments
  can use it without importing the later torus Fundamental Theorem.
- **Notes:** the statement and proof are unchanged. Four duplicated uses are replaced;
  the move has no line cost, consumer proofs lose five lines, and the necessary
  `RegionTransport` import adds one line (net Lean line delta: -4).

### propagation of two PEPS reference witnesses — promoted
- **Pattern:** translate horizontal and vertical coefficient witnesses to every edge,
  absorb their boundary gauges, and prove covariance by composition of translations.
- **Seen:** the rectangle construction in `PEPS/FundamentalTheorem/Torus/TorusReferenceAbsorbedFamily.lean`
  and the normal-window construction in `PEPS/FundamentalTheorem/Torus/TorusArcWindowFundamentalTheorem.lean`.
- **Abstraction:** `exists_torusCovariantAbsorbedGaugeFamily_of_edgeReferenceWitnesses`
  in `PEPS/FundamentalTheorem/Torus/TorusReferenceAbsorbedFamily.lean` accepts arbitrary witnessing regions.
- **Notes:** both constructions use the same proof; the rectangle module loses
  139 lines while retaining its theorem statement.

### Integer-cell collar offset decomposition (promoted, 2026-10-02)

- **Pattern:** Split the displacement from an occupied integer center into
  two equal offsets; use one in the closed unit cell and one in the
  radius-three-quarters enlargement.
- **Occurrences:** `PEPS/Graph/Cell/IntegerCellExteriorCollar.lean` and
  `PEPS/Graph/Cell/TorusRegionBoundaryLift.lean`, formerly the private
  `unitStep_mem_collar` placement proof. Actual edge and boundary-endpoint
  geometry both need the same numerical placement.
- **Promotion:** `mem_integerClosedCell_add_of_abs_le_one` in
  `TNLean/PEPS/Graph/Cell/IntegerCellExteriorCollar.lean`. The generic theorem already
  serves edge-segment containment and the integer-center collar
  characterization; the torus boundary-lift consumer uses it after reducing
  its unit-step hypothesis to coordinate distance at most one.
- **Notes:** The scanner does not identify this mathematical repetition:
  one proof begins with absolute coordinate bounds and the other with
  unit-step cases. The shared theorem avoids repeating the offset split.

### continuous argument along slit-plane paths — promoted (2026-10-02)

- **Pattern:** Reduce continuity of a principal-argument path to continuity at
  each point, use `Complex.continuousAt_arg`, and compose with the path.
- **Seen:** three angular-branch constructions in `PEPS/Graph/Cell/IntegerCellNoHoles.lean`.
- **Abstraction:** Mathlib's `Complex.continuousOn_arg.comp_continuous`.
- **Notes:** all three constructions now use the existing composition theorem
  directly. No new helper or tactic is introduced.

### Flat spectral entropy reduction (promoted, 2026-10-02)

- **Pattern:** Apply a quadratic matrix identity to a nonzero eigenvector,
  cancel the vector coefficient, and conclude that each eigenvalue is zero
  or the reciprocal flatness parameter.
- **Occurrences:** The von Neumann calculation in `QICLean/Entropy/Renyi/FlatDensityEntropy.lean`
  and the spectral real-power trace calculation in
  `QICLean/Entropy/Renyi/FlatDensityEntropy.lean`; the same spectral argument would otherwise
  precede each Rényi order and each boundary-density specialization.
- **Promotion:**
  `Matrix.IsHermitian.eigenvalues_eq_zero_or_inv_of_mul_self_eq_inv_smul` in
  `QICLean/Entropy/Renyi/FlatDensityEntropy.lean` (QICLean dependency). Both entropy calculations consume
  this lemma, with no repeated eigenvector cancellation proof.

### finite compact cell quotients — promoted (2026-10-02)

- **Pattern:** Map a finite disjoint union of compact locally path connected
  cells continuously onto its realized union, use compactness and the Hausdorff
  property to obtain a closed quotient map, and pass local path connectedness
  to the quotient.
- **Seen:** the original torus-cell proof in
  `PEPS/Graph/Cell/TorusRegionRealization.lean` and the planar integer-cell construction in
  `PEPS/Graph/Cell/IntegerCellNoHoles.lean`.
- **Abstraction:** `locallyPathConnectedSpace_iUnion_range` in
  `PEPS/Graph/Cell/TorusRegionRealization.lean`. Both geometric instances now use the shared
  theorem; the torus instance no longer repeats the quotient argument.
- **Notes:** the hypothesis is a genuine finite family of compact continuous
  cell images, not a collar connectivity or disk hypothesis. No tactic is added.

### Integer unit-step seam arithmetic (promoted, 2026-10-02)

- **Pattern:** Split an integer unit step into its four orientations; apply
  Euclidean division at a seam, and negate the crossing pair for reverse steps.
- **Occurrences:** Exterior walk approximation in
  `PEPS/Graph/Cell/TorusExteriorPathApproximation.lean` and boundary endpoint lifting in
  `PEPS/Graph/Cell/TorusRegionBoundaryLift.lean`; the four-case argument is shared by
  exterior walks and native boundary crossings.
- **Promotion:** `torusIntegerDeckCoordinate` and
  `torusDirectedWinding_eq_of_integerUnitStep` in
  `PEPS/Graph/Walk/TorusIntegerStepWinding.lean`. The exterior approximation now uses
  this lemma, and the boundary endpoint theorem uses the same arithmetic.
  No region or path assumption enters the shared step identity.

### Fixed complementary walk control (promoted, 2026-10-02)

- **Pattern:** Reread each crossing edge from the complementary side, evaluate
  the cycle word of its fixed native walk, and conjugate the resulting boundary
  permutation into the original physical half-edge basis.
- **Occurrences:** `RegularCycleControlledBoundary`,
  `RegularControlledBoundaryFactor`, `TorusComplementDisentangling`, and
  `TorusControlledBoundaryFactor`; the same construction appeared in matrix
  definitions, native contraction identities, and sector-independent unitary
  witnesses.
- **Promotion:** `regularComplementWalkControlMatrix` and
  `regularComplementWalkControlMatrix_mem_unitaryGroup` in
  `TNLean/PEPS/Injectivity/Regular/RegularCycleControlledBoundary.lean`. The matrix depends only on
  the fixed trees and actual walks, before any bond assignment or closure label.
  Known consumers use this definition directly; there is no compatibility alias.

### integer fibers and affine lifts of additive circles — promoted
- **Pattern:** extract an integer fiber from `AddCircle.coe_eq_zero_iff`,
  or compare a continuous lift of a projected affine interval path with
  the affine lift by `IsCoveringMap.eq_of_comp_eq`.
- **Seen:** the two coordinate constructions in
  `PEPS/Graph/Cell/TorusRegionRealization.lean` and
  `PEPS/Graph/Cell/TorusRegionLiftRealization.lean` (2026-10-02); the integer-fiber
  proofs were identical, and the affine-lift proofs differed only in
  their final use of function extensionality.
- **Abstraction:** `exists_intCast_eq_of_addCircle_eq_zmod_val` and
  `eq_affine_of_addCircle_eq` in `PEPS/Graph/Cell/TorusRegionRealization.lean`.
- **Notes:** both modules now use the shared mathematical lemmas. The
  integer statement uses the explicit standard residue representative;
  the affine statement allows any real period and is available to
  subsequent plane-path lifting arguments. No tactic is introduced.

### products of finite indicator sums — promoted
- **Pattern:** after separating scalar factors, expand a product of sums by
  `Fintype.prod_sum` and collapse each product of zero-one indicators by
  `Fintype.prod_boole`.
- **Seen:** `regularProjectorOpenRegionMatrix_apply`,
  `regularProjectorTwistedRegionMatrix_apply`, and
  `prod_torusSiteGram_eq_sum_translation` in the corresponding three PEPS
  modules (2026-10-02).
- **Abstraction:** `Fintype.prod_sum_boole` in
  `QICLean/Algebra/Combinatorics/DependentProducts.lean` (QICLean dependency), for dependent finite choice types
  over an arbitrary commutative semiring.
- **Notes:** all three proofs now use the combined counting identity. The
  abstraction is a lemma rather than a tactic or a new simplification rule.

### equality of labels under a boundary numbering — promoted
- **Pattern:** prove equality of two functions on a numbered boundary by
  evaluating an equality of their pullbacks at the inverse numbering, and
  prove the converse by function extensionality.
- **Seen:** three occurrences in
  `PEPS/Tensor/GraphState/RegularRegionGram.lean`, `PEPS/Tensor/GraphState/RegularTwistedRegionGram.lean`, and
  the private projector-numbering lemma in
  `PEPS/Injectivity/Regular/RegularRegionInjectivity.lean` (2026-10-02).
- **Abstraction:** Mathlib's `Function.Surjective.right_cancellable`,
  applied to the surjective boundary equivalence.
- **Notes:** all three proofs now use this equivalence directly, with
  `Function.comp_def`, `Pi.smul_apply`, and `smul_eq_mul` identifying
  precomposition and simultaneous regular translation. No additional
  theorem or tactic is required.

### recovering site coefficients from a composed site map — promoted
- **Pattern:** apply `LinearMap.toMatrix'` to a composition identity, expand
  the matrix of the four-leg site map, and read one physical and virtual entry.
- **Seen:** the former forward local inverse and reverse projector action in
  `PEPS/Injectivity/TorusSector/RegularGInjectiveTorus.lean`, and their generalization to arbitrary
  virtual representations in `PEPS/Injectivity/TorusSector/GInjectiveTorusProjector.lean`
  (2026-10-02).
- **Abstraction:** `siteMap_injective` and
  `physicalMapSite_eq_iff_siteMap_comp` in
  `PEPS/Injectivity/TorusSector/GInjectiveTorusProjector.lean` recover coefficient equality from
  equality or physical composition of site maps.
- **Notes:** both general physical-map identities now use the composition
  equivalence and the existing `siteMap_physicalMapSite`; the repeated
  coefficient-extraction proofs in the regular module were removed.

### equality of boundary functions under incident-edge indexing — promoted
- **Pattern:** compare boundary functions after pulling them back to the
  boundary subtype of incident edges, then recover their equality by
  function extensionality at the canonical incident-edge inclusion.
- **Seen:** four occurrences in `PEPS/Graph/Holonomy/RegularRegionCounting.lean` and
  `PEPS/Graph/Holonomy/RegularTwistedRegionCounting.lean`, detected by the tactic pattern
  scan on 2026-10-02.
- **Abstraction:** `regionBoundaryLabel_eq_iff` in
  `PEPS/Graph/Holonomy/RegularRegionCounting.lean`.
- **Notes:** both the fixed-boundary condition and the translated-boundary
  condition now use the same equality lemma; all four copies were removed.

### finite sums supported on constant functions — promoted
- **Pattern:** when a summand indexed by vertex labels vanishes unless the
  label function is constant, replace the sum by a sum over its common value.
- **Seen:** `sum_regionLabelCompatible_eq_sum_translation` in
  `PEPS/Graph/Holonomy/RegularRegionConnectivity.lean`,
  `sum_torusClosureCompatible_eq_sum_intertwiner` in
  `PEPS/Graph/Holonomy/RegularTorusCompatibility.lean`, and
  `sum_twistedRegionLabelCompatible_eq_sum_translation` in
  `PEPS/Graph/Holonomy/RegularTwistedRegionConnectivity.lean` (2026-10-02).
- **Abstraction:** Mathlib's `Fintype.sum_of_injective`, applied to the
  constant-function injection. All three proofs already use it.
- **Notes:** nonemptiness of the vertex set makes the injection faithful;
  no uniqueness from an incident edge is required, so isolated singletons
  remain covered. No additional tactic or local sum theorem is needed.

### Finite contour winding gradients — promoted (2026-10-02)

- **Pattern:** Sum a finite signed vertical edge flow along a horizontal ray,
  then compute its east and north increments by finite telescoping.
- **Occurrences:** `PEPS/Graph/Cell/IntegerContourRayPotential.lean` and the actual exposed
  orbit flow in `PEPS/Graph/Cell/IntegerCellBoundaryContour.lean`. The contour proof's
  former specialized horizontal and vertical contribution calculations have
  been removed.
- **Promotion:** `integerContourRayPotential_east` and
  `integerContourRayPotential_north`; the actual contour constructs its finite
  horizontal and vertical flows, proves conservation from successor endpoint
  continuity, and applies these shared mathematical identities.
- **Notes:** The shared statements concern finite integer flows. They do not
  assume contour connectivity or a geometric boundary relation.

### Functions constant on graph edges — promoted (2026-10-02)

- **Pattern:** Induct on a graph walk to propagate equality of a function at
  adjacent vertices. Two such inductions occurred for occupied and missing
  cells in the exposed-contour proof.
- **Promotion:** Mathlib's
  `Relation.reflTransGen_le_of_equivalence_of_le`, applied to the kernel
  equivalence of the function, together with
  `SimpleGraph.reachable_iff_reflTransGen`. The contour module has one private
  application of these existing results, reused for both cell graphs.
- **Notes:** No new public graph API or tactic is introduced; the two walk
  inductions were removed.

### compact finite-volume kernel gaps — promoted
- **Pattern:** obtain a positive lower norm bound on a finite-dimensional
  kernel complement at each parameter, preserve half of it in a neighborhood
  using continuity of the operator and its kernel projection, and pass to a
  finite subcover of a compact parameter set.
- **Seen:** the finite-volume argument in
  `TNLean/MPS/ParentHamiltonian/Continuity/PeriodicShortGapContinuity.lean` and the
  fixed-injectivity-length extension in
  `TNLean/MPS/ParentHamiltonian/Continuity/CompactNormalParentGap.lean`, the multiblock
  fixed-volume theorem in `BlockPeriodicGroundSpaceContinuity.lean`, and the
  local positive-interaction comparison in `CompactParentInteractionGap.lean`
  (2026-10-02).
- **Abstraction:**
  `ContinuousLinearMap.exists_uniform_norm_gap_of_compact` in
  `QICLean/Spectral/Gap/CompactKernelGap.lean` (QICLean dependency).
- **Notes:** the bound follows from finite dimensionality; positivity,
  self-adjointness, and a supplied pointwise gap are unnecessary.

### scalar cancellation in the fixed-point physical action — promoted
- **Pattern:** replace an invertible virtual matrix by a nonzero scalar
  multiple in `Wᵀ ⊗ W⁻¹`; the scalar and its reciprocal cancel.
- **Seen:** three uses across two files: the identity and multiplication
  proofs of `sptFixedPointAction` in `SPTFixedPoint.lean`, and
  `sptFixedPointAction_eq_of_forall_eq_smul` in
  `CohomologousFixedPointPath.lean`, under `TNLean/MPS/Symmetry/`.
- **Abstraction:** `MPSTensor.sptKron_eq_of_eq_smul` was already the private
  helper for the first two uses. It is now public and serves the third use.
- **Notes:** no new cancellation proof or tactic is needed.

### Gram left inverses of injective matrix sections — promoted
- **Pattern:** cancel the product of an injective section with its Hermitian
  Gram left inverse.
- **Seen:** quotient algebra recovery, letter-coordinate recovery, and
  continuous range frames.
- **Abstraction:** `Matrix.gramLeftInverse_mul` in
  `QICLean/Analysis/Topology/ContinuousIdempotentFrames.lean` (QICLean dependency).
- **Notes:** all three proofs use the common lemma.

### Continuity of Gram left inverses — promoted
- **Pattern:** prove continuity of `(Cᴴ * C)⁻¹ * Cᴴ` for a continuous injective
  rectangular matrix family.
- **Seen:** trace-quotient multiplication coordinates, reconstructed letter
  coordinates, and continuous range frames.
- **Abstraction:** `Matrix.continuous_gramLeftInverse` in
  `QICLean/Analysis/Topology/ContinuousIdempotentFrames.lean` (QICLean dependency).
- **Notes:** all three proofs use the common lemma. Inversion is handled by
  `Matrix.nonsing_inv_eq_ringInverse` and `NormedRing.inverse_continuousAt`.
  The local-unit argument uses those Mathlib results directly as well.

### Bilinear maps in pair-indexed coordinates — promoted
- **Pattern:** expand a bundled bilinear map into the matrix acting on
  coordinates `(a,b) ↦ x a * y b`.
- **Seen:** quotient algebra recovery, continuous quotient units, and
  continuous primitive elements.
- **Abstraction:** `Matrix.toLinearMap₂'_apply_mulVec_prod` in
  `QICLean/Algebra/MatrixAlgebra/MatrixAlgebraCoordinates.lean` (QICLean dependency).
- **Notes:** the three private coordinate-expansion proofs are removed.

### Restricting continuous data to an open subtype neighborhood — promoted
- **Pattern:** transfer an open neighborhood in an open subtype to its image
  in the ambient space, then restrict the chosen continuous data.
- **Seen:** continuous quotient units, continuous canonical normalization,
  continuous range frames, and minimal tensor reconstruction.
- **Abstraction:** Mathlib's `IsOpen.isOpenMap_subtype_val` and
  `Topology.IsInducing.subtypeVal.continuousOn_image_iff`.
- **Notes:** the repeated ambient-intersection constructions are removed;
  no additional theorem or tactic is required.

### Associativity and units from an injective multiplicative map — promoted
- **Pattern:** transfer associativity and the two unit identities through a
  bijective coordinate identification with a matrix algebra.
- **Seen:** the associative product in
  `TNLean/MPS/CanonicalForm/TraceQuotient/TraceQuotientAlgebraRecovery.lean` and both unit
  identities in `TNLean/MPS/CanonicalForm/TraceQuotient/ContinuousTraceQuotientUnit.lean`.
- **Abstraction:** install the coordinate product as a local `Mul` and the
  recorded unit as a local `One`. Use Mathlib's
  `Function.Injective.semigroup` and `Function.Injective.mulOneClass`, then
  `mul_assoc`, `one_mul`, and `mul_one`. No additional transport lemma is needed.
- **Refactor:** these three identities use the existing Mathlib transfers.

### bilinear extension from spanning tensor letters — promoted
- **Pattern:** extend an identity on pairs of tensor letters first in one
  matrix argument and then in the other.
- **Seen:** four successive single-argument extensions in the two proofs
  `MPS/Tensor/Words/LinearExtension.lean` and
  `MPS/CanonicalForm/TraceQuotient/FiniteRingTraceAlgebra.lean` (2026-10-02).
- **Abstraction:** Mathlib's `LinearMap.mul`, `LinearMap.compr₂`,
  `LinearMap.compl₁₂`, and two nested `LinearMap.ext_on_range` calls express
  the identity as equality of bundled bilinear maps.
- **Notes:** both proofs use the existing Mathlib operations. No new tactic
  or helper theorem is needed; the original theorem signatures are unchanged.

### physical-matrix covariance from tensor letters — promoted
- **Pattern:** rewrite the physical rotation as left multiplication of
  the physical matrix, then vectorize the two bond factors; for a unitary
  general linear factor, replace its inverse by its adjoint.
- **Seen:** seven occurrences across
  `MPS/Symmetry/GappedPath/PolarDeformation.lean`,
  `MPS/Symmetry/GappedPath/PolarFrameEmbedding.lean`,
  `MPS/Symmetry/GappedPath/PolarFixedPointEmbedding.lean`,
  `MPS/Symmetry/SPTClassification/CommonPhysicalEndpointPaths.lean`, and
  `MPS/Symmetry/SPTClassification/CommonPhysicalExactPhase.lean` (2026-10-02).
- **Abstraction:** `MPSTensor.physicalMatrix_covariance_of_rotatePhysical`
  in `MPS/Symmetry/GappedPath/PolarDeformation.lean`, with
  `MPSTensor.physicalMatrix_mul_eq_sptKron_of_unitary_covariance` in
  `MPS/Symmetry/SPTClassification/PhysicalMatrixBondCovariance.lean` for unitary virtual actions.
- **Notes:** all seven callers use the common lemmas. The general identity
  allows arbitrary left and right bond matrices; neither requires the
  physical action matrix to be unitary.

### summing on-site symmetric local interactions — promoted
- **Pattern:** expand the periodic interaction Hamiltonian, prove that each
  embedded two-site term commutes with the full on-site tensor power, and
  sum the commutation identities.
- **Seen:** four occurrences in `MPS/Symmetry/GappedPath/CanonicalInjectiveGappedPath.lean`,
  `MPS/Symmetry/SPTClassification/WeightedMatrixUnitParentPath.lean`, and
  `MPS/Symmetry/SPTClassification/CommonPhysicalFixedPointPath.lean` (2026-10-02).
- **Abstraction:** `MPSTensor.hamiltonian_translationInvariant_commute_onSiteTensorPow`
  in `MPS/ParentHamiltonian/Deformation/ParentHamiltonianSymmetry.lean`.
- **Notes:** all four callers use the common lemma. The on-site matrix need
  not be unitary; local commutation alone gives commutation of the sum.

### orthogonal matrix projections as symmetric linear projections — promoted
- **Pattern:** map a star projection through the orthonormal matrix-coordinate
  equivalence, then apply
  `LinearMap.isStarProjection_iff_isSymmetricProjection`.
- **Seen:** three occurrences in
  `MPS/Symmetry/FixedPoint/BondProductParentHamiltonian.lean`,
  `MPS/Symmetry/GappedPath/PhysicalInteractionGap.lean`, and
  `MPS/Symmetry/GappedPath/PhysicalInteractionGroundSpace.lean` (2026-10-02).
- **Abstraction:** `MPSTensor.bondMatrixEquiv_symm_isSymmetricProjection` in
  `MPS/Symmetry/FixedPoint/BondProductParentHamiltonian.lean`.
- **Notes:** all three callers use the shared conversion. Mathlib supplies
  the projection equivalence; the helper supplies its matrix-coordinate
  application. No mathematical assumptions are added.

### reindexing an orthogonal matrix projection — promoted
- **Pattern:** transport idempotence by the matrix reindexing equivalence
  and self-adjointness by the conjugate-transpose reindexing identity.
- **Seen:** three uses in `MPS/Symmetry/FixedPoint/TwoSiteBondInteraction.lean`,
  `MPS/Symmetry/FixedPoint/FixedPointGappedPath.lean`, and
  `MPS/Symmetry/GappedPath/PhysicalInteractionGap.lean` (2026-10-02).
- **Abstraction:** `Matrix.isStarProjection_reindex` in
  `QICLean/Analysis/Projection/MatrixStarProjection.lean` (QICLean dependency).
- **Notes:** all three callers use the shared lemma. It applies to matrices
  over any additive commutative monoid with multiplication and a star;
  no decidable-equality hypothesis is needed in its statement.

### inverse of a unitary general linear matrix — promoted
- **Pattern:** identify the general linear inverse with the matrix inverse,
  then use the unitary adjoint as a left inverse.
- **Seen:** three uses in `MPS/Symmetry/FixedPoint/SPTFixedPoint.lean`,
  `MPS/Symmetry/SPTClassification/CommonPhysicalEndpoints.lean`, and
  `MPS/Symmetry/SPTClassification/CommonPhysicalEndpointPaths.lean` (2026-10-02).
- **Abstraction:** `Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup`
  in `QICLean/Algebra/Unitary/IsometricFrameEmbedding.lean` (QICLean dependency).
- **Notes:** all callers use the shared matrix identity; the virtual gauge
  convention is unchanged.

### Unit-vector inner-product deficit — promoted
- **Pattern:** expand a squared distance, substitute both unit norms, and
  orient the real inner product to obtain its quadratic deficit.
- **Seen:** three checked uses in `MPS/Preparation/SecondOrderOverlap.lean:337`,
  `MPS/Preparation/SecondOrderBlockOverlap.lean:357`, and
  `MPS/Preparation/PolarCompression.lean:95` (2026-10-03).
- **Abstraction:** `one_sub_re_inner_eq_norm_sub_sq_div_two` in
  `MPS/Preparation/SecondOrderOverlap.lean:55` specializes Mathlib's
  `norm_sub_sq` to two unit vectors over a real or complex inner-product
  space. All three callers use the same identity.
- **Notes:** no custom tactic or positivity hypothesis is needed. The
  abstraction and three substitutions add ten lines, including the helper's
  mathematical documentation; future uses require one application.

### positivity of the cyclic step-orbit length — promoted
- **Pattern:** derive `0 < m / m.gcd p` from `0 < m`.
- **Seen:** four uses across `FinStepOrbit.lean`, `SectorPhaseWord.lean`, and
  `StepOrbitSectors.lean` (2026-09-29).
- **Abstraction:** the core Lean theorem `Nat.div_gcd_pos_of_pos_left p hm`
  (`Init/Data/Nat/Gcd.lean`) provides the result directly; the phase
  construction and prescribed-blocking sectors use it.
- **Notes:** no local theorem or extra positivity hypothesis is needed.

### fixed-volume C3 from a physical open-chain bound — promoted
- **Pattern:** split a martingale index into `n < l`, `n = l`, and `l < n`;
  the first two products vanish, while the last is bounded by its physical
  open-chain representative after adjoining the right spectator sites.
- **Seen:** the original threshold theorem in
  `TNLean/MPS/ParentHamiltonian/Gap/Filtration/FixedAmbientMartingaleBound.lean`
  and the prescribed-gap theorem in
  `TNLean/MPS/ParentHamiltonian/Gap/PrescribedGap.lean` (2026-09-28).
- **Abstraction:** `fixedAmbient_martingaleDifference_norm_le_of_openChain`
  in `FixedAmbientMartingaleBound.lean` retains the chosen nonnegative bound
  without tying it to the threshold `1 / sqrt (l + 1)`.
- **Notes:** both uses share the original three-case proof; no new tactic is
  needed.

### passing a scalar grading through a matrix word — promoted
- **Pattern:** move a grading matrix through each letter and multiply the
  letter-dependent scalars.
- **Seen:** three occurrences across `MPS/Tensor/GroundSpace/ParentHamiltonianBasic.lean`,
  `MPS/Examples/MajumdarGhosh/MajumdarGhoshGroundSpace.lean`, and
  `MPS/Examples/MultiBlock/ParityAmplitudes.lean`.
- **Abstraction:** `MPSTensor.mul_evalWord_of_mul_eq_smul_letter` in
  `MPS/Tensor/Words/Basic.lean`; the constant-scalar theorem is a specialization.
- **Notes:** all three matrix-word inductions now share one proof. The parity
  example only retains the scalar identity combining occupation signs.
  The promotion adds 21 Lean lines including the helper module and imports.

### virtual-leg cancellation in source-gate contractions — promoted
- **Pattern:** cancel the adjacent factors $z^\dagger z=I$ between two
  rectangular matrices, leaving the site-specific Kronecker expansions intact.
- **Seen:** three occurrences across two files: `transported_source_u_contraction`
  in `TNLean/MPS/MPU/StandardForm/VirtualSourceFactorTransport.lean`, and `rawU_virtual_cancel`
  and `rawV_virtual_cancel` in `TNLean/MPS/MPU/StandardForm/SelectedSourceGateVirtualGauge.lean`.
- **Abstraction:** `Matrix.mul_unitary_adjoint_mul_cancel` in
  `QICLean/Analysis/FunctionalCalculus/CfcUnitaryConjugation.lean` (QICLean dependency).
- **Notes:** all three sites use the helper. Net Lean line delta: -2, including
  the helper module and its imports.

### bilinear identities on operators with disjoint supports — promoted
- **Pattern:** prove an identity `f A B = g A B`, bilinear in operators `A`, `B` acting on
  sets of sites `S`, `S'`, by nested `Submodule.span_induction` on
  `A ∈ supportedOperators d S` and `B ∈ supportedOperators d S'`: a product-generator case
  `Matrix.piKronecker m`, `Matrix.piKronecker m'` settled site by site, and eight zero, addition and
  scalar cases.
- **Seen:** 4 occurrences in 3 files (2026-09-27): `commute_of_mem_supportedOperators`
  `expect_productVector_mul` and `trace_piKronecker_mul_mul_mul_trace` in
  the supported-operator module (now in QICLean, the last as
  `ManyBody.trace_piKronecker_mul_mul_mul_trace` in
  `QICLean.ManyBody.Sites.ProductOperatorTrace`), and `OnsiteChannel.dual_mul` in
  `TNLean/Circuit/Channel/Conversion.lean` (deleted; onsite channels are now QICLean
  layers without cells).
- **Abstraction:** `ManyBody.eq_of_mem_supportedOperators₂` in QICLean
  (formerly `QuantumCircuit.eq_of_mem_supportedOperators₂`): two bilinear maps
  `f g : M →ₗ[ℂ] M →ₗ[ℂ] P` agree on supported pairs once they agree on pairs of product
  generators (`LinearMap.eqOn_span'` applied in each argument). A call site builds the two
  maps from `LinearMap.mul`, `LinearMap.compr₂` and `LinearMap.compl₁₂`, then proves only the
  product-generator case after a `change`.
- **Notes:** all four call sites are refactored (2026-09-28).

### injectivity lengths below the error cutoff — promoted
- **Pattern:** in an error bound `ε ≤ C u e^{C u}` with `u = M x^q`, dispose of
  `C u ≥ 1` by `ε ≤ 1`, then derive `x < 1` and `L_j ≤ q` for every injectivity
  length `L_j` from `C u < 1` and `C ≥ 1 + ∑ⱼ x^{-L_j}`.
- **Seen:** three occurrences across three files (2026-09-27):
  `exists_approximationError_le` in `ApproximationError.lean` (one length),
  `exists_approximationError_le_blockSum` in `OrthogonalBlockError.lean`, and
  `exists_approximationError_le_repeatedBlockSum` in `RepeatedBlockError.lean`,
  all under `TNLean/MPS/Preparation/`. The last two are now corollaries of the
  repeated-overlapping bound in `BlockSumError.lean` and no longer use the cutoff.
- **Abstraction:** `le_mul_mul_exp_of_forall_le` (the whole case split, built
  on `lt_one_and_forall_le_of_mul_mul_pow_lt_one`) and
  `Real.exp_neg_mul_div_eq_pow` (the rewrite `e^{-γ q/ξ} = (e^{-γ/ξ})^q`), in
  `TNLean/MPS/Tensor/InjectivityCutoff.lean`; the single-length site
  instantiates the index type with `Unit`.
- **Notes:** all three call sites are refactored. The block-by-block bound
  `C₁ u e^{S₁ u} + K₅ u` that follows is still duplicated between the two
  block-sum files and is a candidate for the same treatment.

### error from a logarithmic block-length threshold — promoted
- **Pattern:** close `K * (M * Real.exp (-x)) ≤ ε` from a threshold
  `log K + log M - log ε ≤ x` by a hand-written `calc` through
  `Real.exp_log`, `Real.exp_add`/`Real.exp_sub` and `Real.exp_le_exp`.
- **Seen:** three occurrences across three files (2026-09-30):
  `DepthLogBound.lean`, `LogDepthPreparation.lean` and `TreeMERA.lean`, all
  under `TNLean/MPS/Preparation/`.
- **Abstraction:** `mul_mul_exp_neg_le_of_log_le` in
  `TNLean/MPS/Tensor/InjectivityCutoff.lean`.
- **Notes:** all three call sites use the helper; each now proves only the
  threshold inequality.

### error from a block-length threshold with a logarithmic offset — promoted
- **Pattern:** from `a log(M q/ε) + b ≤ q` with `b ≥ a max(log K, 0)`, expand
  `log(M q/ε)`, discard `a log q ≥ 0`, and pass `log K + log M - log ε ≤ q/a`
  to `mul_mul_exp_neg_le_of_log_le`.
- **Seen:** two occurrences across two files (2026-10-01):
  `DepthLogBound.lean` and `NonNormalMeasurementPreparation.lean`, under
  `TNLean/MPS/Preparation/`.
- **Abstraction:** `mul_mul_exp_neg_div_le_of_le` in
  `TNLean/MPS/Tensor/InjectivityCutoff.lean`.
- **Notes:** promoted at two sites because the second copy was verbatim; the
  remaining threshold steps in `LogDepthPreparation.lean` and `TreeMERA.lean`
  have different offsets and keep `mul_mul_exp_neg_le_of_log_le`.

### depth from the window of block lengths — promoted
- **Pattern:** from `q ≤ 2 (a log(N/ε) + b)`, `N ≥ 2`, `0 < ε ≤ 1`, `b ≥ 1`,
  a `calc` through `log(N/ε) ≥ log 2` giving
  `C q ≤ C (2a + 2b/log 2) log(N/ε)`.
- **Seen:** two verbatim occurrences across two files (2026-10-01):
  `DepthLogBound.lean` and `NonNormalMeasurementPreparation.lean`.
- **Abstraction:** `MPSPreparation.natCast_mul_le_mul_log_of_le_two_mul` in
  `TNLean/MPS/Preparation/Normal/DepthLogBound.lean`.
- **Notes:** both call sites are one line.

### gap of the transfer map of a normal tensor — promoted
- **Pattern:** `uniform_eigenvalue_gap_of_finite_lt_one` with
  `Kraus.isChannel_mapLM … |>.eigenvalue_norm_le_one` and
  `primitive_transfer.unique_peripheral`, then `t := max (1 - δ) (1 / 2)`.
- **Seen:** three occurrences across three files (2026-10-01):
  `ApproximationError.lean`, `DepthLogBound.lean` and
  `NonNormalMeasurementPreparation.lean`, under `TNLean/MPS/Preparation/`.
- **Abstraction:** `MPSTensor.exists_eigenvalue_norm_le_of_isNormal` in
  `TNLean/MPS/CanonicalForm/FixedPointApproximation/ApproximationError.lean`; the family version
  `MPSPreparation.exists_forall_eigenvalue_norm_le` takes the maximum over the
  blocks.
- **Notes:** all three call sites use the helper.

### kernel projection under a right-spectator fiberwise conjugacy — promoted
- **Pattern:** from a right-spectator conjugacy `U G U⁻¹ = rightFiberwiseMap H`,
  conclude `U P_{ker G} U⁻¹ = rightFiberwiseMap P_{ker H}` by combining
  `LinearIsometryEquiv.conj_starProjection_ker_of_conj` (QICLean) with
  `ContinuousLinearMap.ker_starProjection_rightFiberwiseMap` and a `change`.
- **Seen:** five occurrences across two files:
  `openPrefixGroundProjectionES_conj_rightSpectatorConfigLinearIsometryEquiv`,
  `openPrefixWholeGroundProjectionES_conj_rightSpectatorConfigLinearIsometryEquiv`,
  and `openIntervalGroundProjectionES_conj_rightSpectatorConfigLinearIsometryEquiv`
  in `TNLean/MPS/ParentHamiltonian/Gap/Filtration/SpectatorTransport.lean`, and
  both `hP` and `hQ` in
  `norm_suffixGroundProjection_comp_prefixDifference_le_active` in
  `TNLean/MPS/ParentHamiltonian/Gap/Filtration/GroupedSpectatorNorm.lean`.
- **Abstraction:** `MPSTensor.ker_starProjection_conj_of_rightFiberwiseMap` in
  `SpectatorTransport.lean`, stated in the composition form of the Hamiltonian
  conjugacy lemmas; each call site is one application. The grouped estimate
  ascribes the `LinearEquiv.conj` form, which is definitionally equal.

### common positive simple blocking of two or three MPUs — promoted
- **Pattern:** choose a positive simple blocking for each MPU, add the chosen
  lengths, and use persistence of simplicity at every later direct blocking.
- **Seen:** three occurrences across three developments (2026-09-26):
  `IsMPUCanonicalFormII.index_eq_of_mpo_eq` in `RepresentativeIndex.lean`
  (two tensors), `IsMPUCanonicalFormII.index_tensorProduct` in
  `TensorProductIndex.lean` (three tensors), and
  `IsMPUCanonicalFormII.index_eq_add_of_mpo_eq_mulTensor` in
  `CompositionIndex.lean` (three tensors).
- **Abstraction:** `MPOTensor.IsMPU.exists_common_blockTensor_isMPUSimple`
  and `MPOTensor.IsMPU.exists_common_blockTensor_isMPUSimple_three` in
  `TNLean/MPS/CanonicalForm/SimpleMPU/SimpleBlocking.lean`.
- **Notes:** the two- and three-tensor forms allow different physical and bond
  dimensions without an indexed-family abstraction. All three known call
  sites are refactored on their respective dependent branches: representative
  index at `008464fc4`, tensor-product index at `86217104a`, and composition
  index at `4a9bbc2f5`. No fourth copy is introduced.

### fixed-range block parent gap from an open-chain kernel identity — promoted
- **Pattern:** obtain a gapped range `W ≥ 2 * R` for a primitive block sum, then transfer the
  gap to range `R` through the open-chain kernel identity at `W`; the uniform form then
  converts the eventual gap into a gap for every chain length with
  `Filter.Eventually.exists_forall_of_atTop` and `parentHamiltonianES_gap_of_eventual_gap`.
- **Seen:** the transfer step three times, in
  `TNLean/MPS/ParentHamiltonian/Gap/PrimitiveBlockGapThreshold.lean`,
  `TNLean/MPS/ParentHamiltonian/Gap/PrimitiveBlockGapThreshold.lean`, and
  `TNLean/MPS/ParentHamiltonian/Gap/PrimitiveBlockGapThreshold.lean`; the
  eventual-to-uniform step twice, in
  `TNLean/MPS/ParentHamiltonian/Gap/PrimitiveBlockGapThreshold.lean` and
  `BlockGapAtSimultaneousInjectivity.lean`.
- **Abstraction:** `exists_parentHamiltonianES_toTensorFromBlocks_gap_of_ker_openParentHamiltonianES_eq`
  and its uniform companion
  `exists_parentHamiltonianES_toTensorFromBlocks_uniform_gap_of_ker_openParentHamiltonianES_eq`
  in `PrimitiveBlockGapThreshold.lean`. Both take the primitive block data, a positive range
  `R`, and `∀ W, R ≤ W → ker (openParentHamiltonianES B R W) = groundSpaceES B W`; each call
  site supplies only its kernel identity.

### every list is a `List.ofFn` — promoted
- **Pattern:**
  ```lean
  obtain ⟨L, u, rfl⟩ : ∃ L, ∃ u : Fin L → Fin (d * d), w = List.ofFn u :=
    ⟨_, _, (List.ofFn_get w).symm⟩
  ```
- **Seen:** eight occurrences across two files: four in
  `TNLean/MPS/Operator/ReductionComposition.lean` (the `kronId`/`idKron` lifts of reductions and
  dressed proportionality) and four in `TNLean/MPS/Operator/ActionTensorReduction.lean` (the
  action-tensor lifts).
- **Abstraction:** `List.exists_eq_ofFn` in `QICLean/Algebra/Word/OrderedProduct.lean` (QICLean dependency); call sites write
  `obtain ⟨L, u, rfl⟩ := List.exists_eq_ofFn w`.
- **Notes:** used before rewriting with `evalWord_ofFn`-style lemmas that are stated on
  `List.ofFn` words. The `l = List.ofFn (fun k ↦ l[k])` variants in
  `ResidualAlgebra.lean`, `ThreeFormSpan.lean`, and `ReductionResidual.lean` keep the explicit
  indexing function and are not refactored.

### operator identity from a word-trace identity — promoted
- **Pattern:**
  ```lean
  rw [← MPOTensor.mpo_mulTensor]
  ext σ τ
  have hw : (List.ofFn fun k => finProdFinEquiv (σ k, τ k)) ≠ [] := by
    simp only [ne_eq, List.ofFn_eq_nil_iff]
    omega
  have h := ‹trace identity› (List.ofFn fun k => finProdFinEquiv (σ k, τ k)) hw
  unfold ‹stack› ‹targets› at h
  rw [MPOTensor.evalWord_toMPSTensor_pairConfig, ...] at h
  simpa [MPOTensor.mpoMatrixEntry] using h
  ```
- **Seen:** six occurrences across four files (2026-09-17): `fibonacci_fusion_rule` in
  `TNLean/MPS/Examples/Fibonacci/Fibonacci.lean`, `mpo_uu` and `mpo_dd` in
  `Examples/Z3Anomalous/Z3AnomalousFusion.lean`, `mpo_ud` and `mpo_du` in
  `Examples/Z3Anomalous/Z3AnomalousInverseFusion.lean`, `mpo_defect_mul_defect` in
  `Examples/Z3Anomalous/Z3AnomalousDefectCompression.lean`.
- **Abstraction:** `MPOTensor.mpo_apply_toMPSTensor`, `MPOTensor.ofFn_pairConfig_ne_nil`,
  `MPOTensor.mpo_eq_of_trace_evalWord` and `MPOTensor.mpo_mul_eq_of_trace_evalWord` in
  `TNLean/MPS/Operator/Periodic/OperatorFromWordTrace.lean`.
- **Notes:** a fusion rule with a single target is one application of
  `mpo_mul_eq_of_trace_evalWord`; sums or scalar multiples of operators rewrite the matrix
  elements with `mpo_apply_toMPSTensor` and apply the trace identity entrywise. All call sites
  are refactored; each loses six to nine lines.

### span of all matrix units is everything — promoted
- **Pattern:**
  ```lean
  refine top_unique fun X _ => ?_
  rw [Matrix.matrix_eq_sum_single X]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using T.smul_mem (X i j) (hunit i j)
  ```
- **Seen:** seven occurrences across six files (2026-09-17):
  `TNLean/MPS/Examples/CZX/CZXTensor.lean`, `Examples/Fibonacci/Fibonacci.lean`
  (twice), `Examples/MultiBlock/ParityGraded.lean`, `Examples/KramersWannier/KramersWannier.lean`,
  `Examples/MultiBlock/StackedPairGauge.lean`, `Examples/Rings/EisensteinCertificates.lean`.  A later sweep
  (2026-09-19) found nine further occurrences outside the `Reduction/Examples` directory that
  the promotion had missed: `Examples/Rings/Zsqrt2Ring.lean`, `Examples/Rings/GoldenCompression.lean`,
  `Examples/MultiBlock/OneSlotGauge.lean`, `TNLean/MPS/MPDO/CZX/CZXTensor.lean`,
  `TNLean/MPS/Examples/BondTwoSingleton/BondTwoSingletonGramBoundary.lean`,
  `TNLean/MPS/CanonicalForm/DiagonalRestrictionCounterexample.lean`,
  `TNLean/MPS/Examples/MPDOCounterexamples/PositiveMinimalRealizationCounterexample.lean`,
  `TNLean/MPS/RFP/BellPairCIDObstruction.lean` and
  `TNLean/PEPS/FundamentalTheorem/Torus/TorusRowColumnReductionObstruction.lean`.
- **Abstraction:** `Submodule.eq_top_of_forall_single_mem` in
  `QICLean/Algebra/Matrix/MatrixSingleSpan.lean` (QICLean dependency).
- **Notes:** the goal is `T = ⊤` for a submodule `T` of matrices, or `Kraus.IsInjective A`
  unfolded to it; the hypothesis is membership of every matrix unit.  The 2026-09-17 entry
  claimed that every call site had been refactored, which was wrong for the nine sites listed
  above; those were refactored on 2026-09-19, after which the claim holds.  A site loses
  between three and nine lines.  A second spelling of the same argument, rewriting the
  goal with `(Matrix.stdBasis ℂ _ _).span_eq` and `Submodule.span_le`, survived in four
  `TNLean/MPS/MPDO/` files (`RescalingStableExplicitVerticalBNT`,
  `RescalingStableLengthDependentRFPCanonicalForm`, `TwistedDimerHorizontalCF`,
  `TwistedDimerVerticalCF`); those were refactored on 2026-10-10.

### cancelling a nonzero scalar in a submodule membership — rejected (Mathlib)
- **Pattern:**
  ```lean
  have h' := Submodule.smul_mem _ c⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h'
  ```
- **Seen:** eight occurrences across seven files (2026-10-10): `Examples/AKLT.lean` (twice),
  `Examples/MultiBlock/OneSlotGauge.lean`, `FundamentalTheorem/Reduction/RingEmbedding.lean`,
  and the four `TNLean/MPS/MPDO/` injectivity proofs listed in the previous entry.
- **Abstraction:** none needed: Mathlib's `Submodule.smul_mem_iff (p) (hc : c ≠ 0)` states
  `c • x ∈ p ↔ x ∈ p`; write `(Submodule.smul_mem_iff _ hc).mp hmem`.  All eight sites
  were rewritten that way on 2026-10-10.

### simplicity with the recorded canonical fixed pair — promoted
- **Pattern:** specialize supplied-witness `simple2` to the canonical transfer
  power at `max (D * D - 1) 1`, deriving physical nonvanishing from canonical
  form II and using the recorded vectorized right boundary and identity left boundary.
- **Seen:** three occurrences across three files (2026-09-06):
  `IsMPUCanonicalFormII.sourceV_isIsometry` in
  `TNLean/MPS/MPU/Simple/SourceVCompleteNetwork.lean`,
  `IsMPUCanonicalFormII.doubleLayer_boundary_contractions` in
  `TNLean/MPS/MPU/Simple/AdjointSimpleContraction.lean`, and
  `IsMPUCanonicalFormII.oneLetter_physical_contraction` in
  `TNLean/MPS/MPU/Simple/SourceYPhysicalContractions.lean`.
- **Abstraction:** `MPOTensor.IsMPUCanonicalFormII.simple2_recorded_fixed_pair`
  in `TNLean/MPS/MPU/Simple/SuppliedFixedWitnesses.lean`.
- **Notes:** all three callers use the helper; the source-V proof retains its
  explicit transpose-symmetry conversion. The boundary-contraction proof gives
  the local hypothesis its original vector-shaped type to preserve rewriting
  through the local `ρ` and `Φ` definitions. No new imports, structures, or
  `simple1` wrapper are introduced; caller proof bodies lose one line overall.

### reciprocal scalar cancellation across a matrix product — promoted
- **Pattern:** move scalars out of a matrix product and cancel nested actions
  by a nonzero scalar and its inverse, in either order.

  ```lean
  simp (disch := exact hβ) only [matrix_reciprocal_smul]
  ```
- **Seen:** three declarations across three files (2026-09-04):
  `MPSTensor.IsReduction.reciprocal_smul` in `TNLean/MPS/Tensor/Reduction/Reduction.lean`
  (two goals), `MPSTensor.reductionResidual_reciprocal_smul` in
  `TNLean/MPS/Tensor/Reduction/ReductionResidual.lean`, and
  `MPSTensor.IsReductionExteriorBufferLength.reciprocal_smul_iff` in
  `TNLean/MPS/Tensor/Reduction/ReductionBlocking.lean`.
- **Abstraction:** the `matrix_reciprocal_smul` simp set, registered in
  [`TNLean/Tactic/Attr.lean`](../TNLean/Tactic/Attr.lean) and populated in
  [`TNLean/Tactic/MatrixReciprocalSmul.lean`](../TNLean/Tactic/MatrixReciprocalSmul.lean)
  with Mathlib's `Matrix.smul_mul`, `Matrix.mul_smul`, `inv_smul_smul₀`, and
  `smul_inv_smul₀`. No new cancellation theorem or tactic is needed.
- **Notes:** all three declarations now use the set (four proof lines removed).
  An explicit discharger supplies the nonzero premise to the conditional
  cancellation lemmas; `simp only [matrix_reciprocal_smul, hβ]` alone does not
  discharge it on the pinned toolchain. Do not add `smul_smul`: the intended
  normal form preserves nested actions until reciprocal pairs cancel.

### source-rank nonvanishing from a trace equation — promoted
- **Pattern:** derive `rank ≠ 0` from `htrace : coefficient * rank = d` and
  `hd : d ≠ 0` by assuming the rank is zero and simplifying the trace equation.
- **Seen:** four occurrences across three files (2026-09-06):
  `IsMPUCanonicalFormII.sourceY₁_mul_conjTranspose` in
  `TNLean/MPS/MPU/Simple/SourceYOneNormalization.lean`,
  `IsMPUCanonicalFormII.sourceY₂_weighted_mul_conjTranspose` in
  `TNLean/MPS/MPU/Simple/SourceYTwoNormalization.lean`, and
  `IsMPUCanonicalFormII.sourceX₁_physical_contraction` and
  `IsMPUCanonicalFormII.sourceX₂_physical_contraction` in
  `TNLean/MPS/MPU/Simple/SourceXPhysicalNormalization.lean`.
- **Abstraction:** existing Mathlib `right_ne_zero_of_mul`, applied as
  `right_ne_zero_of_mul (htrace.trans_ne hd)`.
- **Notes:** resolved by direct library reuse at all four sites, removing twelve
  proof lines. No new helper, tactic, import, or public statement is needed.

### nested finite-sum congruence under two binders — promoted
- **Pattern:** two successive `apply Finset.sum_congr rfl` steps, each
  followed by an index and membership introduction.
- **Seen:** the 2026-09-05 scan at `00ff0ec40` reports 11 literal
  three-line `i`/`_` prefixes across six surviving files, and seven fully
  literal `i`/`j` four-line blocks across those same files. The deleted
  `ReflectedTransferKernel.lean` is excluded. Counting alpha-renamed
  four-line windows using the scanner's consecutive runs gives 77 windows
  across 40 files; overlapping windows in three-binder descents count twice.
- **Abstraction:** `Finset.sum_congr₂` in
  `QICLean/Algebra/Combinatorics/FinSumPermutation.lean` (QICLean dependency), with
  `{κ : ι → Type*}`, `{t : (i : ι) → Finset (κ i)}`, and an
  `AddCommMonoid` codomain. Both the inner index type and its finite set may
  depend on the outer index. Two applications of Mathlib's `sum_congr`
  prove it; no macro, product API, or additional typeclass is needed.
- **Result:** 19 nonoverlapping descents replaced across the six primary
  files: `CompleteZipperFusionPentagon.lean` (10), including its dependent
  fusion multiplicities; `CPSVBlockingChannelCounterexample.lean` (3);
  `VerticalCF.lean` (1); `ReflectedMarkedChain.lean` (2);
  `TwoSitePrefixReflectedMarkedChain.lean` (2); and
  `MPU/DoubleLayerContraction.lean` (1). All 11 primary literal sites are
  covered. No adjacent two-descent block remains in these files; intervening
  rewrites and single descents remain explicit. The global alpha-renamed
  window count is now 53 across 34 files, outside this bounded refactor.
- **Notes:** caller proofs shrink by 38 lines; four direct imports and the
  general helper/documentation give a net Lean reduction of 20 lines.
  All existing declarations and paper anchors are unchanged. The related
  commutation-first pattern still uses `Finset.sum_comm`; this lemma only
  replaces two adjacent congruence descents after any permutation.

- **2026-11-04 sweep:** the scanner still found the literal four-line
  descent `apply Finset.sum_congr rfl` / `intro i _` / `apply Finset.sum_congr
  rfl` / `intro j _` at 93 sites in 65 files, counting each adjacent pair of a
  three-binder descent once. Every one is now
  `refine Finset.sum_congr₂ fun i _ j _ ↦ ?_`; a third binder keeps its single
  descent. 62 files gained the import. Net Lean change: 190 lines
  removed. Statements are unchanged.
### three-block configuration extensionality — promoted
- **Pattern:** prove equality of vectors indexed by a concatenated three-block
  configuration by splitting an arbitrary configuration through the canonical
  three-block equivalence.
- **Seen:** five occurrences in
  `TNLean/MPS/ParentHamiltonian/ProjectorDefect/FNWProjectorDefect.lean` before promotion
  (2026-09-02).
- **Abstraction:** the private theorem `euclideanSpace_threeBlock_ext` in
  `TNLean/MPS/ParentHamiltonian/ProjectorDefect/FNWProjectorDefect.lean`.
- **Notes:** callers now provide the pointwise equality on the three separate
  blocks; the helper performs the repeated extensionality and configuration
  decomposition.

### torus-translation bond uniformity — promoted
- **Pattern:** use a translation carrying one right (respectively up) edge to
  another to prove constancy of a bond-dimension function, then reduce an
  arbitrary horizontal or vertical edge to the corresponding reference edge.
- **Seen:** six occurrences across two files before promotion (2026-08-31):
  the right-edge, up-edge, and orientation-uniformity proofs in
  `TNLean/PEPS/Tensor/Torus/TorusTranslationInvariant.lean` and
  `TNLean/PEPS/FundamentalTheorem/Torus/TorusStateTranslationInvariant.lean`.
- **Abstraction:** `bondDim_torusRightEdge_const_of_translate`,
  `bondDim_torusUpEdge_const_of_translate`, and
  `torusUniformBondDim_of_translate` in
  `TNLean/PEPS/Tensor/Torus/TorusTranslationInvariant.lean`.
- **Notes:** the helpers assume only invariance of the bond-dimension function
  under every torus translation.  Both the tensor-level and state-level
  wrappers now supply their respective translated-edge equality theorem.

### torus shift of a product over sites — promoted
- **Pattern:** reindex a product over torus sites by `Equiv.addRight (1, 0)`
  (or `(0, 1)`), rewrite `u + (1, 0)` as `(u.1 + 1, u.2)` and cancel with
  `add_sub_cancel_right`, turning factors on the left (or down) leg of each
  site into factors on the right (or up) leg of its neighbour.
- **Seen:** six occurrences across three files before promotion (2026-09-26):
  `TNLean/PEPS/Examples/Cluster/Cluster.lean` (`stateCoeff_clusterPEPS`),
  `TNLean/PEPS/Examples/AKLT.lean` (`stateCoeff_akltPEPS`), and
  `TNLean/PEPS/Examples/RVB.lean` (`stateCoeff_rvbPEPS`), one horizontal and
  one vertical shift each.
- **Abstraction:** `TNLean.PEPS.prod_torus_sub_fst` and
  `TNLean.PEPS.prod_torus_sub_snd` in `TNLean/PEPS/Tensor/Torus/TorusSiteTensor.lean`.
- **Notes:** pass the two-site factor `f` explicitly, since the product
  `∏ v, f v (v.1 - 1, v.2)` is not a higher-order pattern; a symmetric factor
  written in the other order needs one `Finset.prod_congr` with `mul_comm`.

### permutation-matrix unitarity — promoted
- **Pattern:** unfold unitary-group membership, rewrite the conjugate transpose
  of a permutation matrix as the inverse permutation matrix, and reduce their
  product to the identity permutation.
- **Seen:** three occurrences before promotion (2026-08-30):
  `TNLean/MPS/Examples/Shift/Shift.lean` (`rightShiftTensor_isMPU`),
  `TNLean/MPS/FundamentalTheorem/Sectors/FundamentalCoord.lean`
  (`permGL_mem_unitaryGroup`), and
  `TNLean/MPS/Examples/Shift/ShiftTilde.lean`
  (`shiftPhysicalSwap_mem_unitaryGroup`).
- **Abstraction:** `Equiv.Perm.permMatrix_mem_unitaryGroup` in
  `QICLean/Algebra/Unitary/MatrixUnitaryBetween.lean` (QICLean dependency).
- **Notes:** all three call sites now use the common theorem; the
  fundamental-theorem consumer simplifies the coercion of `permGL` to its
  underlying permutation matrix. The theorem moved to QICLean on 2026-10-26
  with its name and proof unchanged; the TNLean copy was deleted to avoid
  declaring the same theorem twice after the dependency update.

### non-injectivity from an annihilating linear functional — promoted
- **Pattern:** exhibit a matrix outside the span of a finite Kraus family by
  running `Submodule.span_induction` over an entrywise linear condition
  (`M 0 1 = 0`, `M 0 0 = M 1 1`), discharging the `zero`, `add`, and `smul`
  cases by `simp`/`linear_combination`, then contradicting the membership of a
  chosen witness supplied by `span_eq_top ▸ Submodule.mem_top`.
- **Seen:** eight occurrences before promotion (2026-08-26):
  `TNLean/MPS/Examples/AKLT/AKLT.lean` (`aklt_not_isInjective`),
  `TNLean/MPS/Examples/GHZ/GHZ.lean` (`ghz_not_isInjective`),
  `TNLean/MPS/Examples/Cluster/Cluster.lean` (`cluster_not_isInjective`),
  `TNLean/MPS/Examples/EvenParity.lean` (`evenParity_span_diag_eq` and
  `evenParity_not_isInjective`),
  `TNLean/MPS/Examples/MajumdarGhosh/MajumdarGhosh.lean` (`majumdarGhosh_not_isInjective`,
  `majumdarGhosh_not_isNBlkInjective_of_odd`,
  `majumdarGhosh_not_isNBlkInjective_of_even`), and
  `TNLean/MPS/CanonicalForm/DiagonalRestrictionCounterexample.lean`
  (`diagBlock_diagonalRestrictionUnits_not_isNormal`).
- **Abstraction:** `Kraus.not_isInjective_of_linearMap` and
  `Kraus.not_isNBlkInjective_of_linearMap` in
  `QICLean/Kraus/Injectivity.lean`.
- **Notes:** the caller supplies the functional (typically a signed sum of
  `Matrix.entryLinearMap`), the vanishing proof on the generators, and one
  witness on which the functional is nonzero; the span induction disappears.
  Both lemmas are channel-generic finite-Kraus results and are owned by
  QICLean's injectivity file.

### Kronecker product of matrix isometries — promoted
- **Pattern:** expand `Matrix.IsIsometry`, commute conjugate transpose and
  multiplication with the Kronecker product, and substitute the two constituent
  isometry identities.
- **Seen:** two source-factor proofs in
  `TNLean/MPS/MPU/Simple/SourceFactorsTensorProduct.lean`, private copies in
  `TNLean/MPS/FundamentalTheorem/PhysicalSupport/IsometricAdjacentBondTransport.lean` and
  `TNLean/MPS/Examples/CorrelatedFlip/Spectrum.lean`, and reindexed hand proofs in
  `TNLean/MPS/MPDO/Fusion/BNTRightTripleFusion.lean` and
  `TNLean/MPS/MPDO/Fusion/BNTLeftTripleFusion.lean` before promotion (2026-08-24).
- **Abstraction:** `Matrix.IsIsometry.kronecker` in
  `TNLean/Algebra/MatrixIsometryKronecker.lean`.
- **Notes:** the theorem is rectangular and assumes only the finite row
  coordinates and decidable column coordinates required by the two complex
  matrix isometry identities. All cited copies now use the common theorem; the
  four first- and second-stage fusion proofs compose it with
  `Matrix.IsIsometry.reindex`.

### rectangular isometry entries — promoted
- **Pattern:** extract either scalar-product orientation of column
  orthonormality from `Vᴴ * V = 1` by applying the matrix equality at two
  column indices and unfolding matrix multiplication, conjugate transpose,
  and the identity matrix.
- **Seen:** nineteen entry extractions across fourteen TNLean files before
  promotion (2026-08-29): `PhysicalIndexMixing.lean`,
  `PhysicalIsometricEmbedding.lean`, `SitewisePhysicalMatrix.lean`,
  `PhysicalSectorCoordinateTransport.lean`,
  `PhysicalSectorBondTransport.lean`, `RFP/Defs.lean`,
  `RFP/StructuralFull.lean`, `RFP/BeigiLoopInjectivity.lean`,
  `Symmetry/StringOrderAux.lean`, `MPU/MatchingContractions.lean`,
  `MPU/SourceFactors.lean`, `Periodic/Applications.lean`,
  `MPDO/LemmaC5CaseI.lean`, and
  `MPDO/NonCartesianActiveSectorObstruction.lean`.
- **Abstraction:**
  `Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one` and
  `Matrix.sum_mul_star_eq_ite_of_conjTranspose_mul_eq_one` in
  `QICLean/Algebra/Unitary/MatrixIsometryEntries.lean` (QICLean dependency).
- **Notes:** both complex scalar orientations are owned by QICLean's generic
  rectangular matrix layer. All cited TNLean consumers now invoke them
  directly; no MPS- or MPO-specific wrapper is retained.

### rectangular coisometry entries — promoted
- **Pattern:** extract either scalar-product orientation of row
  orthonormality from `V * Vᴴ = 1` by applying the matrix equality at two row
  indices and unfolding matrix multiplication, conjugate transpose, and the
  identity matrix.
- **Seen:** eight entry extractions across seven TNLean files before promotion
  (2026-08-29): `MPU/MatchingContractions.lean`,
  `MPU/SourceFactorContraction.lean`, `MPDO/BNTFixedFinalUnitarity.lean`,
  `MPDO/PhysicalSectorCoordinateTransport.lean`,
  `MPDO/NonCartesianActiveSectorObstruction.lean`,
  `MPDO/NonCartesianActiveSectorRigidity.lean` (two extractions), and
  `MPDO/BlockedCompleteZipper.lean`.
- **Abstraction:**
  `Matrix.sum_mul_star_eq_ite_of_mul_conjTranspose_eq_one` and
  `Matrix.sum_star_mul_eq_ite_of_mul_conjTranspose_eq_one` in
  `QICLean/Algebra/Unitary/MatrixIsometryEntries.lean` (QICLean dependency).
- **Notes:** both complex scalar orientations are owned by QICLean's generic
  rectangular matrix layer. All eight TNLean consumers now invoke the public
  row-entry API directly; no tensor-network-specific wrapper is retained.

### positive-definite trace pairing with a nonzero positive matrix — promoted
- **Pattern:** prove `0 < Matrix.trace (A * B)` or its cyclic orientation from
  `A.PosDef`, `B.PosSemidef`, and `B ≠ 0` by combining nonnegativity with
  faithfulness of the positive-definite weighted trace.
- **Seen:** three occurrences across two TNLean files before promotion
  (2026-08-23): two in
  `TNLean/MPS/Examples/NonCartesianSectors/NonCartesianActiveSectorCounterexample.lean` and one in
  `TNLean/MPS/CanonicalForm/NormalBlocks/NormalTensorGauge.lean`. QICLean also contained
  two private copies before the upstream promotion.
- **Abstraction:** `Matrix.PosDef.trace_mul_pos_of_posSemidef_of_ne_zero` and
  `Matrix.PosSemidef.trace_mul_pos_of_ne_zero_of_posDef` in
  `QICLean/Algebra/Matrix/MatrixAux.lean` (QICLean dependency).
- **Notes:** QICLean owns the canonical statement and derives the cyclic
  product orientation by trace commutativity. All three TNLean derivations
  now use the public theorem directly; no companion API is duplicated locally.

### matrix-reindex entry transport — direct
- **Pattern:** package an entrywise formula as a `Matrix.reindex` equality with
  `ext` and `Matrix.reindex_apply`, or restate an entry in the reindexing
  coordinates by destructuring both index arguments through `Equiv.surjective`
  and discharging the inverse equivalences with `Equiv.symm_apply_apply`.
- **Seen:** four coordinate-restatement proofs in
  `TNLean/MPS/Examples/Shift/ShiftSourceBlockedFormulas.lean` (lines 25, 44, 121,
  and 140). Locations re-derived 2026-09-03 after the source-cut file split and
  recounted 2026-09-04: the eight packaging proofs formerly counted in the
  mixed-kernel example module went with its deletion.
- **Abstraction:** none. The former project wrappers were retired with
  `QICLean.Algebra.Matrix.MatrixReindex`; the direct extensionality and evaluation
  proofs are the canonical pattern.
- **Notes:** the source-gate call sites retain the paper's four-spin coordinate
  order explicitly in their local arguments.

### multiplication of compatibly reindexed matrices — Mathlib API
- **Pattern:** replace the product of two `Matrix.reindex` operations with one
  reindexing of the matrix product along the common middle equivalence.
- **Seen:** eight occurrences in
  `TNLean/MPS/Examples/Shift/ShiftSourceFactors.lean` and four in
  `TNLean/MPS/MPU/Simple/SourceFactorsTensorProduct.lean`.
- **Abstraction:** Mathlib's `Matrix.reindexLinearEquiv_mul`; instantiate the
  row, middle, and column equivalences explicitly and use
  `Matrix.coe_reindexLinearEquiv` when coercion normalization is needed.
- **Notes:** the source-factor call sites keep all three equivalences explicit,
  so the source-cut orientations remain visible and no searching tactic is
  used. The former `Matrix.reindex_mul_reindex` wrapper is retired.

### blocked-coordinate transport of a channel — promoted
- **Pattern:** relabel the source matrix index along one equivalence, conjugate
  by a rectangular isometry, and relabel the target index back along a second
  equivalence; then assemble trace-preserving complete positivity from the two
  reindexings and the single-Kraus conjugation.
- **Seen:** four defining occurrences and four accompanying positivity proofs
  in `TNLean/MPS/MPDO/PhysicalSector/PhysicalSectorPhysicalTransport.lean` before promotion
  (2026-08-27).
- **Abstraction:** the private `blockTransportMap` and
  `blockTransportMap_isKrausCPTP` at the head of that file.
- **Notes:** the four blocked physical-sector transports and their inverses now
  differ only in the two coordinate equivalences and the isometry, so the
  blocking convention stays explicit at each call site.

### periodic operator entry along a forced bond configuration — promoted
- **Pattern:**
  ```lean
  rw [MPOTensor.mpo_apply, MPOTensor.mpoMatrixEntry, MPOTensor.evalWord_ofFn]
  have h := MPSTensor.trace_evalWord_eq_sum_cyclic M.toMPSTensor
    (fun n ↦ finProdFinEquiv (s n, t n))
  rw [MPSTensor.evalWord_ofFn_eq_prod] at h
  have h' : ... := by simpa only [MPOTensor.toMPSTensor, ...] using h
  rw [h', Fintype.sum_eq_single g0]
  ...
  · intro g hg
    obtain ⟨n, hn⟩ := Function.ne_iff.mp hg
    refine Finset.prod_eq_zero (Finset.mem_univ n) ?_
  ```
- **Seen:** seven occurrences across seven files: `mpo_czxTensor_apply` in
  `TNLean/MPS/Examples/CZX/CZXUnitary.lean`,
  `mpo_reviewCZXTensor_apply` in `Examples/CZX/CZXReviewTensor.lean`,
  `mpo_czxDecoratedTensor_apply` in `Examples/CZX/CZXDecoratedTensor.lean`,
  `mpo_uTensor_apply` in `Examples/Z3Anomalous/Z3AnomalousUnitary.lean`, `mpo_symTensor_apply` in
  `Examples/AnomalousCondensation/AnomalousCondensationZ2Z2Unitary.lean`, `mpo_tensor_apply` in
  `TNLean/MPS/MPDO/CZX/CZXTensor.lean`, and `mpo_rightShiftTensor_apply` in
  `TNLean/MPS/Examples/Shift/Shift.lean`.
- **Abstraction:** `MPOTensor.mpo_apply_eq_sum_cyclic` and
  `MPOTensor.mpo_apply_eq_prod_of_forced_bond` in `TNLean/MPS/Operator/Periodic/OperatorCyclicSum.lean`;
  for monomial tensors, `MPOTensor.mpo_apply_of_forced_right_bond` and
  `MPOTensor.mpo_apply_of_forced_left_bond` in the same file.
- **Notes:** the caller of `mpo_apply_eq_prod_of_forced_bond` supplies the surviving bond
  configuration `g₀` and, for every other configuration, one site with a vanishing entry. When
  the entry has the form `if i = π j ∧ r = β i j then φ i j l else 0` (or `l = β i j` with
  phase `φ i j r`), the forced-bond lemmas take the tensor's `_apply` lemma as their only
  hypothesis and return `if s = π ∘ t then ∏ n, ... else 0`; the caller only rewrites its phase
  exponent as a sum. The six monomial call sites above and `mpo_tensor_apply` in
  `TNLean/MPS/MPU/Representation/GroupCocycleMPO.lean` use these, each in two to five lines (net about
  `-150` lines). The shift uses only `mpo_apply_eq_sum_cyclic`, because its surviving
  configuration is the input configuration and exists only when the output is its rotation.

### SAL nonvanishing of the physical-trace transfer — promoted
- **Pattern:** contradict the positive-length trace clause in `IsSAL` at one
  site by rewriting the periodic trace as the trace of the vertical loop and
  then setting the physical-trace transfer equal to zero.
- **Seen:** two duplicated proofs in `TNLean/MPS/MPDO/BNTSectors/BNTSectorAreaLaw.lean`
  and `TNLean/MPS/MPDO/RFP/RFPViaTSSAL.lean`; the literal-idempotence bridge in
  `TNLean/MPS/MPDO/Entropy/SALTraceTransfer.lean` supplied the third use at promotion
  (2026-08-21).
- **Abstraction:** `MPOTensor.IsSAL.physTraceTransfer_ne_zero` in
  `TNLean/MPS/MPDO/Entropy/SALTraceTransfer.lean`.
- **Notes:** the two duplicated proofs now use the common theorem. The same
  module records the immediate bridge from SAL and literal idempotence to
  source zero correlation length.

### Powers on an eigenspace — promoted
- **Pattern:** prove `(f ^ n) x = μ ^ n • x` from `x ∈ f.eigenspace μ`, either by induction
  using `Module.End.mem_eigenspace_iff` or by splitting on `x = 0` before applying
  `HasEigenvector.pow_apply`.
- **Seen:** 3 occurrences across `TNLean/Channel/Peripheral/WeightedCesaro.lean`,
  `TNLean/Channel/Peripheral/CesaroRecurrence.lean`, and
  `TNLean/Kraus/Wielandt/Primitivity/VectorSpreadToPrimitive.lean`.
- **Abstraction:** `Module.End.pow_apply_of_mem_eigenspace` in
  `QICLean/Spectral/Eigenvalue/EigenspaceMap.lean` (QICLean dependency) handles the zero vector directly and is used by all
  three consumers.

### finite-Kraus transfer-power trace pairing — promoted
- **Pattern:** expand a Kraus-map or MPS transfer-map power as a sum over words,
  distribute matrix multiplication through the sum, reduce multiplication by a
  matrix unit to entries, and identify the resulting product of diagonal sums
  with a trace times its complex conjugate.
- **Seen:** two exact proofs, each over 90 lines, in
  `TNLean/Kraus/Wielandt/Primitivity/StronglyIrreducibleToFullWordSpan.lean` and
  `TNLean/Wielandt/Primitivity/TracePairing.lean` before promotion (2026-08-20).
- **Abstraction:** `Kraus.sum_normSq_trace_conjTranspose_mul_evalWord` in
  `QICLean/Kraus/TracePairing.lean` (QICLean dependency).
- **Notes:** the Kraus theorem owns the generic identity. The established
  `MPSTensor.sum_normSq_trace_conjTranspose_mul_evalWord` statement is a direct
  reformulation by definitional equality; the primitive full-word-span
  proof applies the Kraus theorem directly.

### contiguous restriction of open-boundary MPS vectors — promoted
- **Pattern:** split a full-chain configuration into the words left of, inside,
  and right of a nonwrapping window; absorb both outside words into the boundary
  matrix; then use trace cyclicity to identify the restricted vector.
- **Seen:** duplicate private proofs in
  `TNLean/MPS/ParentHamiltonian/ParentInteraction/OpenHamiltonian.lean` and
  `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/BNTBlockDiagonalChain.lean` before promotion
  (2026-08-14).
- **Abstraction:** `MPSTensor.contiguousRestrictₗ_groundSpaceMap_mem_groundSpace`
  in `TNLean/MPS/Tensor/GroundSpace/CyclicWindow.lean`.
- **Notes:** the candidate met the ledger's long-pattern two-file promotion
  criterion: both copies exceeded 70 lines and the nonwrapping restriction is
  shared ParentHamiltonian infrastructure. Both callers now use the public
  theorem, removing 70 Lean source lines net without changing their statements.

### ambient compression eigenbasis equations — promoted
- **Pattern:** derive that a compression eigenbasis vector is fixed by the first
  projection from subtype range membership, and recover its ambient compression
  eigenvalue equation by applying `Subtype.val` to the compressed equation.
- **Seen:** six paired occurrences across
  `TNLean/Analysis/TwoProjectionCompressionSpectrum.lean` and
  `TNLean/Analysis/TwoProjectionAngleOrthogonality.lean` before promotion
  (2026-08-13).
- **Abstraction:** `LinearMap.IsSymmetricProjection.rangeCompressionEigenbasis_apply_self`
  and `LinearMap.IsSymmetricProjection.rangeCompressionEigenbasis_apply_compression`
  in `QICLean/Analysis/Projection/TwoProjectionCompressionSpectrum.lean` (QICLean dependency).
- **Notes:** all six motivating call sites now use the public ambient equations;
  later two-projection block assembly can use the same facts without repeating
  subtype coercion arguments.

### fixed point from idempotent range membership — promoted
- **Pattern:** derive `P x = x` from `x ∈ LinearMap.range P` when `P` is
  idempotent.
- **Seen:** the two range-subtype arguments in
  `TNLean/Analysis/TwoProjectionAngleBlock.lean` and the compression-eigenbasis
  argument in `TNLean/Analysis/TwoProjectionCompressionSpectrum.lean` before
  cleanup (2026-08-14).
- **Abstraction:** `LinearMap.IsIdempotentElem.mem_range_iff` in Mathlib.
- **Notes:** use the forward implication directly rather than unpacking a range
  witness and applying idempotency by hand.

### pointwise idempotent endomorphism application — promoted
- **Pattern:** apply an equality `P * P = P` to a vector with `congrArg`, then
  simplify `Module.End.mul_apply` to obtain `P (P x) = P x`.
- **Seen:** nine occurrences across
  `TNLean/Analysis/ProjectionGeometry.lean` and
  `TNLean/Analysis/TwoProjectionAngleBlock.lean` before promotion (2026-08-12).
- **Abstraction:** `LinearMap.IsIdempotentElem.apply_apply` in
  `QICLean/Algebra/Hermitian/IdempotentEndomorphism.lean` (QICLean dependency).
- **Notes:** all motivating call sites now use the generic pointwise lemma. The
  abstraction assumes only a semiring, an additive commutative monoid, and a
  module; it does not depend on inner-product or projection symmetry.

### two-site cyclic local-embedding reindexing — promoted
- **Pattern:** reindex a cyclic two-site embedding by the equivalence between
  two-site configurations and ordered pairs, prove agreement outside the full
  window by finite index cases, and identify the extracted coordinates.
- **Seen:** the sector-specific public proof in
  `TNLean/MPS/Operator/PhysicalSector/PhysicalSectorBondTwoSite.lean` and the private generic proof
  in `TNLean/MPS/FundamentalTheorem/PhysicalSupport/IsometricAdjacentBondTransport.lean` before promotion
  (2026-08-12).
- **Abstraction:** `MPOTensor.reindex_placeAlong_ringWindow_two_zero` and
  `MPOTensor.reindex_placeAlong_ringWindow_two_one` in
  `TNLean/MPS/Operator/Simple/PlaceAlongRingWindowTwoSite.lean`.
- **Notes:** the promoted theorems apply to arbitrary two-site matrices. The
  site-one conclusion states the factor exchange directly with
  `Matrix.reindex (Equiv.prodComm ...)`. The two
  `PhysicalSectorFactorization.reindex_placeAlong_ringWindow_two_*` declarations
  remain public sector-specific specializations, while the isometric
  calculation uses the generic identities directly.

### Hayashi state evaluation in middle-sector coordinates — promoted
- **Pattern:** evaluate `EtaStructure.h_state` at decomposed middle-site coordinates,
  identify both inverse reindexings, apply the lifted-conjugation entry formula, and
  simplify the dependent block-state conditional.
- **Seen:** five occurrences in `HayashiSectorComparison.lean`,
  `BNTMarkovKeyFormula.lean`, `SectorFactorization.lean`,
  `BNTMarkovSectorProjectors.lean`, and `InverseMapActiveSectorRecurrence.lean`
  before promotion (2026-08-11).
- **Abstraction:** `HayashiMarkovDecomposition.h_state_apply_middle_sector` in
  `QICLean/Entropy/StrongSubadditivity/EntropyMarkovReverse.lean` (QICLean dependency).
- **Notes:** the theorem routes the coordinate evaluation through
  `HayashiMarkov.liftB_conj_apply` and `HayashiMarkov.blockState_apply` while retaining
  the dependent conditional for equal versus unequal sectors. Diagonal and off-diagonal
  consumers perform their respective specializations locally, while the mixed-sector
  consumer uses the full formula.

### retained vertical-copy dependent-cast evaluation — promoted
- **Pattern:** unfold the multiplicity-expanded assembled tensor at two coordinates
  in the same retained copy, identify the round-tripped dependent copy index, and
  transport both matrix coordinates across the resulting bond-dimension equality.
- **Seen:** three 30-line occurrences in
  `TNLean/MPS/MPDO/Fusion/VerticalCopyBlocks.lean`,
  `TNLean/MPS/MPDO/Fusion/VerticalProductRetainedBlocks.lean`, and
  `TNLean/MPS/MPDO/SectorMaps/BNTAlgebraTensorClausePositivity.lean` before promotion
  (2026-08-11).
- **Abstraction:** `MPOTensor.verticalAssembledTensor_apply_copy_same` in
  `TNLean/MPS/MPDO/SectorMaps/VerticalSectorCoordinates.lean`.
- **Notes:** the shared theorem is generic only in the existing dimension,
  multiplicity, weight, and tensor families. The structure-specialized caller
  supplies its fields directly, and all existing public declarations retain
  their statements. The refactor removes 98 lines and adds 38 Lean source lines.

### left finite-Gram cancellation in spectator coordinates — promoted
- **Pattern:** cancel the fiberwise finite Gram against its inverse Gram, then use
  the left-boundary common-map identity to recover the adjoint of the full
  ground-space map.
- **Seen:** duplicate 28-line arguments in the tail and full inverse-Gram C3
  correction factorizations before promotion (2026-08-10).
- **Abstraction:** `MPSTensor.leftFiniteGramCancellation_eq_groundSpaceMapES_adjoint`
  in `TNLean/MPS/ParentHamiltonian/BoundaryMap/C3CorrectionBounds.lean`.
- **Notes:** both factorizations retain their statements and tail-after-left
  orientation; the shared theorem records only the exact finite-dimensional
  cancellation and makes no FNW or Nachtergaele numerical claim.

### single-Kraus Kronecker and isometric multiplication identities — promoted
- **Pattern:** unfold `singleKrausMap`, reassociate matrix products, and use
  Kronecker multiplication or the identity `Vᴴ * V = 1`.
- **Seen:** duplicate 7-line and 8-line helpers in
  `TNLean/MPS/FundamentalTheorem/PhysicalSupport/IsometricAdjacentBondTransport.lean` and
  `TNLean/MPS/FundamentalTheorem/PhysicalSupport/PhysicalSupportProductTransport.lean` before promotion
  (2026-08-10).
- **Abstraction:** `Matrix.singleKrausMap_kronecker` and
  `Matrix.singleKrausMap_mul_of_isometry` in
  `QICLean/Channel/KrausMap/SingleKrausPositivity.lean` (QICLean dependency).
- **Notes:** both consumer modules now invoke the two matrix identities directly;
  the private helper copies were removed.

### finite-sum submatrix distribution — promoted
- **Pattern:** prove that taking a submatrix commutes with a finite sum by
  extensionality and entrywise simplification.
- **Seen:** duplicate 6-line helpers in `TNLean/MPS/CanonicalForm/RenormalizationFixedPoint/BNTOrthogonality.lean`
  and `TNLean/MPS/RFP/PhysicalObservableRealization.lean` before promotion
  (2026-08-10).
- **Abstraction:** `Matrix.submatrix_sum` in `QICLean/Algebra/Combinatorics/FinSum.lean` (QICLean dependency).
- **Notes:** the theorem is polymorphic over the entry additive commutative
  monoid. Its four motivating calls now share the neutral matrix identity.

### transfer-map irreducibility in Kraus-map notation — promoted
- **Pattern:** use the definitional equality of `Kraus.transferMap` and `Kraus.mapLM` to view
  `IsIrreducibleMap (MPSTensor.transferMap F)` as
  `IsIrreducibleMap (Kraus.mapLM F)` before applying generic peripheral
  theorems.
- **Seen:** the five transfer-map compatibility declarations in
  `TNLean/Channel/Peripheral/{ClosureFixedPoint,CyclicGroup}.lean` (2026-08-09).
- **Abstraction:** no conversion theorem is needed: `Kraus.transferMap` and
  `Kraus.mapLM` are definitionally equal.
- **Notes:** generic theorems use `Kraus.mapLM`; transfer-map hypotheses are
  passed directly to them without an equality rewrite or compatibility wrapper.

### Transfer-map spectral arguments in Kraus-map notation — promoted
- **Pattern:** prove eigenvector, fixed-point, and channel-power statements for
  `MPSTensor.transferMap` by repeating the same argument already available for
  `Kraus.mapLM`.
- **Seen:** eleven compatibility declarations in
  `TNLean/Wielandt/Primitivity/ImpliesStronglyIrreducibleAux.lean` duplicated
  the channel argument in
  `TNLean/Kraus/Wielandt/Primitivity/VectorSpreadToPrimitive.lean` before
  promotion (2026-08-20).
- **Abstraction:** the reusable channel statements are public in
  `Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive`; the established MPS
  declarations apply them directly by definitional equality.
- **Notes:** construction details for Hermitian parts remain private to the
  channel theorem. Only the compound MPS conclusion remains; exact pass-through declarations were removed.

### weighted word traces of a compression — promoted
- **Pattern:**
  ```lean
  have h := P.trace_evalWord_eq_sum w hw
  have hs : ∀ s, Matrix.trace (Kraus.evalWord (μ s • A s) w) =
      μ s ^ w.length * Matrix.trace (Kraus.evalWord (A s) w) := by
    intro s
    rw [show μ s • A s = fun i => μ s • A s i from rfl,
      Kraus.evalWord_smul, Matrix.trace_smul, smul_eq_mul]
  rw [h, show S = Finset.univ from rfl, Fin.sum_univ_two, hs 0, hs 1]
  ```
- **Seen:** at least ten occurrences of the `Kraus.evalWord_smul, Matrix.trace_smul,
  smul_eq_mul` step after `MultiBlockCompression.trace_evalWord_eq_sum` across the worked
  examples (2026-09-25), among them `Examples/RFP/TwistedDimer.lean`,
  `Examples/RFP/OneLabelCandidate.lean`, `Examples/Ising/IsingWeightedTwist.lean`,
  `Examples/MultiBlock/OneSlotGauge.lean` and `Examples/KramersWannier/KramersWannier.lean`.
- **Abstraction:** `MPSTensor.MultiBlockCompression.trace_evalWord_eq_sum_smul` in
  `TNLean/MPS/FundamentalTheorem/Compression/MultiBlockTrace.lean`: a compression onto weighted
  blocks `μ_s • A_s` gives `tr(B^w) = ∑_s μ_s^{|w|} tr(A_s^w)`.
- **Notes:** the two RFP example sites now call it directly. The remaining example sites can
  switch when next edited; the one-block form `MPSTensor.trace_evalWord_smul` in
  `MPDO/OperatorProduct.lean` covers a single rescaled tensor.

### CFC square-root Hermiticity — promoted
- **Pattern:** derive `(CFC.sqrt ρ)ᴴ = CFC.sqrt ρ` from `CFC.sqrt_nonneg`,
  `Matrix.nonneg_iff_posSemidef`, and positive-semidefinite Hermiticity.
- **Seen:** six occurrences across `Channel/FixedPoint/Weighted/WeightedFixedPoints.lean`,
  `MaximalRank.lean`, and `WeightedCornerFixedPoints.lean` before promotion
  (2026-08-09).
- **Abstraction:** `Matrix.conjTranspose_cfc_sqrt` in
  `QICLean/Analysis/FunctionalCalculus/MatrixSqrt.lean` (QICLean dependency).
- **Notes:** the helper needs no positivity hypothesis because `CFC.sqrt_nonneg`
  is unconditional. All six motivating proofs are now one-line applications;
  the caller files lose fifteen lines.

### positive-definite CFC square-root determinant unit — promoted
- **Pattern:** combine `CFC.isUnit_sqrt_iff`, `Matrix.PosDef.isUnit`, and
  `Matrix.isUnit_iff_isUnit_det` to prove `IsUnit (CFC.sqrt ρ).det`.
- **Seen:** four occurrences across `Channel/FixedPoint/Weighted/WeightedFixedPoints.lean` and
  `WeightedCornerFixedPoints.lean` before promotion (2026-08-09).
- **Abstraction:** `Matrix.PosDef.isUnit_det_cfc_sqrt` in
  `QICLean/Analysis/FunctionalCalculus/MatrixSqrt.lean` (QICLean dependency).
- **Notes:** the theorem retains the caller's `DecidableEq` instance so the
  determinant does not require proof-irrelevance transport. The four proof
  blocks become one-line applications.

### transfer-map trace-adjoint pairing — promoted
- **Pattern:** rewrite a linear map equality `E = transferMap K`, apply the
  finite-Kraus trace-adjoint identity, and unfold the adjoint transfer family.
- **Seen:** three occurrences across `Channel/Irreducible/FromSpectral.lean`,
  `PerronFrobenius.lean`, and `SpectralRadius.lean` before promotion
  (2026-08-09).
- **Abstraction:** `Kraus.trace_mul_mapLM_adjoint` in
  `QICLean/Channel/KrausMap/KrausMap.lean` (QICLean dependency).
- **Notes:** transfer-map callers use this canonical finite-Kraus theorem directly,
  relying on the definitional equality of `Kraus.mapLM` and `Kraus.transferMap`.

### matrix-family irreducibility in transfer-map notation — promoted
- **Pattern:** convert between irreducibility of a finite matrix family and
  irreducibility of its MPS transfer map by passing through the definitionally equal `Kraus.mapLM`.
- **Seen:** nine forward conversions and three converse conversions across
  `MPS/Transfer/Irreducible/DiagonalFixedPoint.lean`, `Spectral/TransferOperatorGap{NT,Injective}.lean`,
  and `Wielandt/Primitivity/{PrimitiveBridge,ToNormal}.lean` before promotion
  (2026-08-20).
- **Abstraction:**
  `Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily` and
  `Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM` in
  `QICLean/Channel/Irreducible/InvariantProjection.lean` (QICLean dependency).
- **Notes:** QICLean owns the equivalence canonically in `mapLM` notation.
  Transfer-map callers use it directly by definitional equality, without an
  equality conversion or compatibility wrapper.

### pure gauge to heterogeneous repeated blocks — promoted
- **Pattern:** convert `GaugeEquiv A B` to `HetRepeatedBlocks A B` by passing
  through `EquivalentBlocks`, choosing unit phase, and embedding the
  equal-dimension repeated-block relation.
- **Seen:** four occurrences across
  `TNLean/MPS/FundamentalTheorem/Periodic/RepeatedBlocks.lean` and
  `TNLean/MPS/FundamentalTheorem/Periodic/ProportionalOverlap.lean` in the sectorwise-normalization
  draft (2026-08-02).
- **Abstraction:** `MPSTensor.GaugeEquiv.toHetRepeatedBlocks` in
  `TNLean/MPS/FundamentalTheorem/Periodic/RepeatedBlocks.lean`.
- **Notes:** the lemma fixes the otherwise easy-to-reverse orientation between
  pure gauges and `RepeatedBlocks`, while `HetRepeatedBlocks.trans` absorbs all
  bond-dimension casts. It replaces four explicit conversion chains with
  one-line calls; the source delta is four added lines after documentation.

### spectral-radius-one matrix dimension — promoted
- **Pattern:** exclude zero matrix dimension by observing that every
  endomorphism of the zero-dimensional square-matrix space has spectral radius
  zero.
- **Seen:** three occurrences across `CanonicalForm/Definitions.lean`,
  `CanonicalForm/NormalTensorGauge.lean`, and `Periodic/Defs.lean` before
  promotion.
- **Abstraction:** `matrix_dim_ne_zero_of_spectralRadius_eq_one` in
  `QICLean/Channel/Peripheral/Spectrum/Spectrum.lean` (QICLean dependency).
- **Notes:** the shared lemma is independent of positivity and transfer-map
  structure; callers supply only the spectral-radius-one identity. Net source
  delta: 0 lines relative to the unabstracted draft (14 removed, 14 added).

### positive-semidefinite support congruence — promoted
- **Pattern:** transport the support projection across an equality of positive
  semidefinite matrices while identifying the two positivity proofs by proof
  irrelevance.
- **Seen:** three occurrences across `MatrixFamilySupport.lean` and
  `WeightedHilbertSchmidt.lean` before promotion.
- **Abstraction:** `Matrix.PosSemidef.supportProj_congr` in
  `QICLean/Analysis/Projection/PosSemidefSupport.lean` (QICLean dependency).
- **Notes:** the lemma isolates the dependent proof transport that ordinary
  rewriting does not resolve directly.

### mpv_ext — promoted
- **Pattern:** `intro N σ` / `intro N hN σ` prelude for `SameMPV₂` /
  `SameMPV₂Pos` goals.
- **Abstraction:** `mpv_ext` (elab tactic, `TNLean/MPS/Tensor/Tactic.lean`).
- **Notes:** elab rather than macro because it inspects the goal to
  distinguish the two predicate forms.

### rho-weighted matrix instance preamble — promoted
- **Pattern:** open a statement or a proof body with the three-line or
  four-line `letI` block activating the rho-weighted normed group, seminormed
  group, inner-product space, and (in the four-line form) norm instances on
  the virtual matrix algebra:

  ```lean
  letI : NormedAddCommGroup Mat := Matrix.toMatrixNormedAddCommGroup ρ hρ
  letI : SeminormedAddCommGroup Mat :=
    (Matrix.toMatrixNormedAddCommGroup ρ hρ).toSeminormedAddCommGroup
  letI : InnerProductSpace ℂ Mat := Matrix.toMatrixInnerProductSpace ρ hρ.posSemidef
  letI : Norm Mat := (Matrix.toMatrixNormedAddCommGroup ρ hρ).toNorm
  ```

- **Seen:** 122 blocks across eight modules before the refactor
  (`TNLean/MPS/ParentHamiltonian/`): `FNWOverlapCoordinates.lean` (28),
  `FNWLowerBoundary.lean` (23), `FNWOverlapEstimate.lean` (20),
  `FNWAggregateOrthogonality.lean` (16), `FNWProjectorDefect.lean` (13),
  `WeightedVirtualHilbert.lean` (12), `FNWTransferDecay.lean` (6), and
  `FNWBoundaryEstimate.lean` (4).
- **Abstraction:** the `weighted_matrix_instances` and
  `weighted_matrix_norm_instances` macros in
  `TNLean/MPS/ParentHamiltonian/ProjectorDefect/WeightedVirtualHilbert.lean`. Each is declared
  twice, once in term position (`weighted_matrix_instances ρ hρ in` prefixing a
  statement) and once in tactic position, because the block is repeated in both
  the statement and the proof of nearly every weighted-norm theorem. The norm
  variant expands to the plain one followed by the norm binding, so the two
  stay in step.
- **Notes:** a macro rather than a lemma or a simp set, because activating a
  non-global instance is a binding, not a rewrite; the instances cannot be made
  global without changing every matrix norm in every importing file. The
  expansion is textual, and it ascribes the instance types with a placeholder
  matrix type, so the elaborated statements are unchanged from the hand-written
  blocks. All 122 blocks were refactored in the same change. Two shorter
  prefixes of the pattern remain hand-written where they occur: the single
  normed-group binding (22 sites) and the normed-group-plus-seminormed-group
  pair (8 sites, all in `FNWOverlapCoordinates.lean`).

### transfer_simp — promoted
- **Pattern:** unfolding `transferMap A X` to `∑ i, A i * X * (A i)ᴴ`.
- **Abstraction:** `@[mps_transfer]` simp set + `transfer_simp` macro
  (`TNLean/MPS/Tensor/Tactic.lean`).

### generalize_decide — promoted
- **Pattern:** abstract finitely many finite-type values occurring inside a
  goal (`x 0`, `(s j).1.1`, `γ k`) into fresh variables, revert them, and
  close the closed bit identity by `decide`:

  ```lean
  generalize x 0 = x0
  generalize x 1 = x1
  generalize x 2 = x2
  generalize x 3 = x3
  revert x0 x1 x2 x3
  decide +revert
  ```

- **Seen:** fourteen occurrences across four files before promotion
  (2026-09-03): the phase-table rows and bar-flip exponent identities in
  `TNLean/MPS/MPDO/CZX/CZXGaussCircuitTuple.lean`, the involution, holonomy, fiber
  coordinate, and label lemmas in
  `TNLean/MPS/MPDO/CZX/CZXGaussInvariantSubspace.lean`, hypercube connectivity in
  `QICLean/Algebra/Combinatorics/HypercubePhasePotential.lean`, and the characteristic-two
  identity in `QICLean/Algebra/Matrix/MonomialFixedSubspace.lean`.
- **Mathlib replacement:** the characteristic-two identity in
  `MonomialFixedSubspace.lean` now uses `CharTwo.add_self_eq_zero` pointwise;
  finite-case automation is no longer needed at that call site.
- **Abstraction:** `generalize_decide t₁, …, tₙ` macro
  (`QICLean/Algebra/Combinatorics/GeneralizeDecide.lean`, QICLean dependency); the terms are abstracted in order
  and `decide +revert` quantifies over the fresh variables.
- **Notes:** all call sites now use the macro. The macro is meant for goals
  whose only free data are values in small finite types with decidable
  equality (`ZMod 2`, `ZMod 4`); a goal that still depends on other free
  variables after abstraction fails with the usual `decide` message.

### finite-sum common-left-factor normalization — promoted
- **Pattern:** a finite sum differs from a factored form only by pulling one
  index-independent left factor through summands of the form `a * f i * g i`.
  The original proofs used `rw`, `simp_rw`, or `simp only` with
  `Finset.mul_sum`, a `Finset.sum_congr` binder (tactic, functional, or
  semicolon form), and `ring`.
- **Seen:** 25 current call sites across 20 files. The promotion pass
  recorded 37 sites across 27 files; of those, eight moved to QICLean with
  the quantum-channel extraction and two were deleted as dead weight, while
  three further files adopted the lemma afterwards. Current consumers:
  `TNLean/MPS/MPDO/Fusion/BNTFusionTensorClauseFromRFP.lean`,
  `TNLean/MPS/MPDO/Fusion/BNTLeftTripleFusion.lean`,
  `TNLean/MPS/CanonicalForm/SimpleMPO/BNTProjectorSelection.lean`,
  `TNLean/MPS/MPDO/Fusion/BNTRightTripleFusion.lean`,
  `TNLean/MPS/MPDO/BNTSectors/BNTSectorAreaLaw.lean`,
  `TNLean/MPS/CanonicalForm/SimpleMPO/BNTThreeSiteReducedClosure.lean`,
  `TNLean/MPS/Operator/Fusion/CompleteZipperFusionPentagon.lean`,
  `TNLean/MPS/MPDO/CyclicActiveSector/CyclicActiveFourthRegionFormula.lean`,
  `TNLean/MPS/Examples/MPDOCounterexamples/KatoDeformedRFPObstruction.lean`,
  `TNLean/MPS/CanonicalForm/BlockSeparation/PerCopyHorizontalCF.lean`,
  `TNLean/MPS/Operator/PhysicalSector/PhysicalSectorCoordinateTransport.lean`,
  `TNLean/MPS/CanonicalForm/BlockSeparation/RepresentativeGroupedLemmaL.lean`,
  `TNLean/MPS/MPDO/TopologicalForm/TopologicalProjectorRecursion.lean`,
  `TNLean/MPS/MPDO/TopologicalForm/TopologicalTerminalSpectral.lean`,
  `TNLean/MPS/MPDO/Fusion/VerticalProductRetainedBlocks.lean`,
  `TNLean/MPS/RFP/AppendixBTwoSiteBasicSupport.lean`,
  `TNLean/MPS/RFP/BellPairCIDObstruction.lean`,
  `TNLean/MPS/RFP/CPSVCIDNotRFPExample.lean`,
  `TNLean/MPS/CanonicalForm/RenormalizationFixedPoint/StructuralFull.lean` and
  `TNLean/PEPS/FundamentalTheorem/Torus/Window/CornerExtensionTransitivity.lean`.
- **Abstraction:** `Fintype.sum_mul_mul_eq_mul_sum_mul` in
  `QICLean/Algebra/Combinatorics/FinSum.lean` (QICLean dependency).
- **Result:** every call site uses the shared lemma, and all 20 current
  consumer files import `QICLean.Algebra.Combinatorics.FinSum` directly. The promotion's
  broad final passes found 18 sites in 13 then-new files, including
  functional binders, one-line semicolon proofs,
  both levels of the nested `distribute` identity in
  `CyclicActiveFourthRegionFormula.lean`, and the two commutative-factor forms
  in `WolfProps.lean`. They replaced 47 old tactic source lines; together with
  the earlier 76, the promotion removes 123 repeated tactic lines. The broad
  final passes have 85 additions and 50 deletions in Lean source.
  Cumulatively, the promotion has 164 additions and 128 deletions, for a net
  36 Lean-source lines added; the increase comes from explicit factors in
  theorem applications rather than repeated per-summand proofs.
- **Audit scope:** at reviewed head `2231755c7`, the final audit examined all
  453 textual occurrences of `Finset.mul_sum` across 445 Lean source lines,
  without assuming a tactic head, rewrite direction, binder spelling, line
  breaks, or semicolon layout. Eight lines contain the token twice. The audit
  therefore used token occurrences for the broad population, but source-line
  windows and enclosing proof blocks for classification; duplicated tokens on
  one line were not counted as separate proofs. The forward-window triage
  retained 109 source-line windows across 55 files having `sum_congr` and
  `ring` within the next 16 lines. Two windows were the directly equivalent
  commutative-factor forms in `WolfProps.lean` and are now migrated. Among the
  remaining audited windows, 21 are token/nearby-step false positives, 60
  perform nested, two-sided, or reordered sums, and 26 use additional
  per-summand mathematics. These residual windows are category (B), not further
  instances identified as the promoted identity. Representative proofs
  simultaneously distribute both left and right factors or reorder nested sums
  (`EntropyMarkovReverse.lean`,
  `ProjectionGeometry.lean`, `BNTMarkovKeyFormula.lean`,
  `HayashiSectorComparison.lean`); rewrite each summand using mathematical
  hypotheses, field identities, indicators, or case splits
  (`Proportional.lean`, `CyclicActiveThreeBoundaryTrace.lean`, and the PEPS
  kernel-descent files); or combine subtraction, division, real-part, and
  two-sided sum transformations (the relative-entropy files). Some windows
  are deliberate false positives where the `ring` belongs to a later proof
  step, such as `TorusWindowChain4.lean`. The indicator expansion in
  `UnionInjectivityOverlap3.lean` remains in this class: it is part of a sum
  expansion and permutation, and replacing its inner reassociation by the
  shared lemma increases AC-normalization cost without removing that
  transformation. A stricter command-only screen leaves nine syntactic
  occurrences, forming six nested or indicator proof blocks, all among these
  category-(B) cases. Accordingly, this entry reports the 37 sites actually
  migrated and the residual candidate classification at the audited head; it
  does not claim repository-wide completeness or the absence of further
  `Finset.mul_sum`/`sum_congr`/`ring` combinations.

### dependent finite-sum flattening — promoted
- **Pattern:** pass between the double sum over `j` and `q : Fin (mult j)` and the
  single sum over `Fin (∑ j, mult j)` reindexed by `finSigmaFinEquiv.symm`.
- **Seen:** five proofs across `VerticalCanonicalForm.lean`,
  `CPSVVerticalCanonicalForm.lean`, `RFPPositiveFusionDecomposition.lean`,
  `CPSVVerticalDecomposition.lean`, and `PooledKrausFamily.lean` before promotion.
- **Abstraction:** `Fintype.sum_finSigmaFinEquiv` in
  `QICLean/Algebra/Combinatorics/FinSum.lean` (QICLean dependency).
- **Notes:** the shared lemma is polymorphic over the additive commutative monoid,
  so callers retain only their application-specific summand.

### finite-sum coefficient isolation after complement substitution — promoted
- **Pattern:** split a finite sum into a chosen subfamily and its complement,
  replace each complementary vector by a scalar multiple of a vector in a
  second family, collect coefficients along the resulting finite map, and use
  linear independence of the combined family to isolate a chosen coefficient.
- **Seen:** three proof sites across
  `TNLean/MPS/CanonicalForm/BNTPresentation/Characterization.lean`,
  `TNLean/MPS/FundamentalTheorem/Sectors/ProportionalMatchCore.lean`, and
  `TNLean/MPS/FundamentalTheorem/Periodic/ProportionalOverlap.lean` (2026-08-02).
- **Abstraction:** `LinearIndependent.coefficient_eq_zero_of_sum_eq_of_complement_smul`
  in `QICLean/Algebra/Combinatorics/FinSum.lean` (QICLean dependency).
- **Notes:** the lemma is polymorphic over the scalar ring and module. The first
  two callers now retain only their decomposition-specific total-sum and
  complementary-state identities; the periodic overlap bridge is the third
  consumer that triggered promotion. The two existing caller files lose 145
  lines net.

### suffix marginal sector-block expansion — promoted
- **Pattern:** reindex a normalized reduced state into physical-sector
  coordinates, change the discarded-site sum to dependent sector fibers, and
  identify equal retained-sector words with a dependent block-diagonal entry.
- **Seen:** three suffix lengths in
  `CyclicActiveFourthRegionContraction.lean` and
  `CyclicActiveAdjacentCoefficientExtraction.lean` before promotion.
- **Abstraction:**
  `PhysicalSectorFactorization.reindex_reducedBlockState_add_eq_suffixSectorContraction`
  in `TNLean/MPS/MPDO/CyclicActiveSector/CyclicActiveFourthRegionContraction.lean`.
- **Notes:** the arbitrary suffix length is the mathematical parameter; the
  source-facing three-suffix theorem is a specialization.

### partial trace under product reindexing — promoted
- **Pattern:** split a simultaneous relabelling of both tensor factors into
  left- and right-factor submatrices, change the summation index in the traced
  factor, and compose the resulting submatrices.
- **Seen:** three occurrences across `PartialTrace.lean`,
  `RelativeEntropyDataProcessing.lean`, and `StrongSubadditivityPosDef.lean`
  before promotion.
- **Abstraction:** `Matrix.partialTraceRight_submatrix_prod_equiv` in
  `QICLean/Algebra/PartialTrace.lean` (QICLean dependency).
- **Notes:** the two data-processing proofs now call the shared covariance
  theorem; the same theorem is also used to transport partial-trace Petz
  recovery from finite cyclic coordinates to arbitrary finite products.

### tripartite right partial trace after reassociation — promoted
- **Pattern:** reassociate a matrix indexed by
  \(A\times(B\times C)\) to \((A\times B)\times C\), expand the right
  partial trace, and identify the result with the direct tripartite trace over
  \(C\).
- **Seen:** three occurrences across `StrongSubadditivityPosDef.lean` and
  `SSAEqualityPetzRecovery.lean` before promotion.
- **Abstraction:** `Matrix.partialTraceRight_submatrix_prodAssoc` in
  `QICLean/Entropy/VonNeumann/Entropy.lean` (QICLean dependency).
- **Notes:** the two strong-subadditivity data-processing proofs and the HJPW
  product-reference recovery proof now use the shared reassociation identity.

### eventual word-tuple span from selectors — promoted
- **Pattern:** propagate block injectivity from a positive length to the prefix remaining after
  a fixed selector suffix, concatenate the prefix and suffix, and simplify their total length.
- **Seen:** four occurrences across `PostBlockedRepresentativeSpan.lean` and
  `SourceBNTBlocking.lean` before promotion.
- **Abstraction:**
  `eventually_wordTupleSpanTop_of_blockSelectorWords_of_isNBlkInjective` in
  `TNLean/MPS/CanonicalForm/BlockSeparation/PostBlockedRepresentativeSpan.lean`.
- **Notes:** the shared theorem gives the explicit eventual threshold `s + p`; all four
  source-facing theorem statements and their selector-plus-injective-prefix proof route remain
  unchanged.

### invariant MPDO first-site action — promoted
- **Pattern:** extract the two doubled-index matrix entries from
  `P₁ H = P₁ H P₁` and `P₁ H = H P₁`, rewrite them as first-site action identities,
  and compose through the common left action.
- **Seen:** formerly handwritten in the BNT-basis and per-block proofs in
  `InvariantProjection.lean` and the representative proof in `HorizontalBNT.lean`; the
  literal CPSV original-space invariant proof uses the same identity.
- **Abstraction:**
  `MPOTensor.firstSiteActionAgree_braRight_ketLeftBraRight_of_invariant` in
  `TNLean/MPS/CanonicalForm/SimpleMPO/InvariantProjection.lean`.
- **Notes:** the abstraction concludes the physical positive-length identity before any
  canonical-form separation. The BNT-basis, representative, per-block, and literal CPSV
  original-space callers now supply it to their respective forms of Lemma L.

### peps_prod_entry_congr — promoted
- **Pattern:** product congruence followed by component-function extensionality:
  `refine Finset.prod_congr rfl (fun w _ => ?_); congr 1; funext ie`.
- **Seen:** 12 expanded occurrences across 10 PEPS files before promotion. Nine call sites
  now use the shared lemma; one expanded occurrence is its proof, while the two occurrences
  in `RegionBlock/Recovery.lean` remain for the #4522 owner (2026-07-22).
- **Abstraction:** `regionProd_subtype_congr` in
  `TNLean/PEPS/Tensor/Region/RegionBlock.lean`, supported by
  `ManyBody.isRegionBoundaryEdge_of_disjoint_incident` for the repeated disjoint-region side goal.
- **Notes:** the abstraction is a lemma rather than a tactic and quantifies over arbitrary
  region physical configurations. The existing `regionProd_congr` statement is preserved
  as a wrapper. The migrated PEPS slice loses 60 source lines (92 additions,
  152 deletions); all existing theorem statements are unchanged.

### eta_cyclic_local_operator_transport — promoted
- **Pattern:** reindexing a translated two-site bond into cyclic edge coordinates, then
  proving it is block diagonal with a single active edge factor.
- **Seen:** two implementations: 269 declaration/proof lines in
  `PhysicalSectorProductRealization.lean` and 250 in
  `CommutingBondEtaCyclicTransport.lean` before the refactor.
- **Abstraction:** `MPOTensor.reindex_placeAlong_ringWindow_etaPairBond` in
  `TNLean/MPS/Operator/PhysicalSector/CommutingBondEtaCyclicCore.lean`; the physical-sector route supplies
  only its coordinate equivalence and local block-decomposition law.
- **Notes:** the physical specialization is 10 proof lines. Its two coordinate bridges
  are 30 and 44 declaration/proof lines. Including the dependency-neutral module split,
  the refactor removes 364 source lines overall (865 additions, 1229 deletions).

### physical-sector virtual-matrix transport — promoted
- **Pattern:** absorb two virtual matrices into the left and right tensor
  families of a physical-sector factorization, expand the transported physical
  slice, and discharge the equal- and unequal-sector blocks separately.
- **Seen:** two implementations exceeding 70 proof lines each in
  `PhysicalSectorGaugeTransport.lean` and
  `PhysicalSectorVirtualCompression.lean`; both also expanded the same
  neighboring contraction.
- **Abstraction:** `MPOTensor.PhysicalSectorFactorization.ofVirtualMatrices`
  and `ofVirtualMatrices_neighboringOperator` in
  `TNLean/MPS/MPDO/PhysicalSector/PhysicalSectorVirtualTransport.lean`.
- **Notes:** gauge transport specializes the two matrices to an invertible
  gauge and its inverse; virtual compression specializes them to an adjoint
  and its coordinate map.  The source-facing definitions and theorem
  statements remain unchanged.

### list_ofFn_products — promoted
- **Pattern:** induction on the length to distribute an ordered `List.ofFn` product over
  finite sums, or to extract scalar coefficients from such a product.
- **Seen:** the sum identity occurred in `SitewisePhysicalMatrix.lean`,
  `PhysicalSectorProductTransport.lean`, `CornerContraction.lean`,
  `MPS/Tensor/Gauge/OnSiteSymmetry.lean`, and `MPS/FundamentalTheorem/Refinement/IsometryTensor.lean`;
  the scalar identity also occurred in `TopologicalDensityDecomposition.lean`.
- **Abstraction:** `List.prod_ofFn_sum` and `List.prod_ofFn_smul` in
  `QICLean/Algebra/Word/OrderedProduct.lean` (QICLean dependency).
- **Notes:** the common statements hold over arbitrary semirings, and each application
  imports the algebra module directly.  The two older symmetry proofs now pass through
  `evalWord_ofFn_eq_prod` and these shared identities.

### ofCommutingInvolutions_mul_conjTranspose — promoted
- **Pattern:** split a `Z₂ × Z₂` element into four cases, expand the representation,
  and prove unitarity from two unitary commuting involutions.
- **Seen:** the cluster-state and AKLT examples each used a four-case finite-matrix
  proof for their physical action.
- **Abstraction:** `ofCommutingInvolutions_mul_conjTranspose` in
  `TNLean/MPS/Examples/ZMod2.lean`.
- **Notes:** each example now supplies only the involution, commutation, and generator
  unitarity facts. The public action and unitarity theorem statements are unchanged.

### critical-scalar uniqueness for positive-definite fixed points — promoted
- **Pattern:** given two positive-definite fixed points $\rho$ and $\sigma$ of
  the same linear map, choose a critical scalar $c$, set
  $\tau=\sigma-c\rho$, and use the hypothesis that every nonzero
  positive-semidefinite fixed point is positive definite to force $\tau=0$.
- **Seen:** three occurrences in
  `TNLean/Channel/Irreducible/FixedPointUniqueness.lean`, theorem
  `posSemidef_fixedPoint_unique_of_irreducible_cp`, and
  `QICLean/Kraus/Wielandt/Primitivity/VectorSpreadToPrimitive.lean`, theorem
  `Kraus.posSemidef_pow_fixedPoint_unique`, and
  `TNLean/Wielandt/Primitivity/ImpliesStronglyIrreducibleAux.lean`, before direct reuse
  (2026-08-20).
- **Abstraction:**
  `exists_smul_eq_of_posDef_fixedPoints_of_fixedPoint_posDef`
  in `QICLean/Channel/Irreducible/FixedPointUniqueness.lean` (QICLean dependency).
- **Notes:** the shared theorem includes the load-bearing hypothesis that every
  nonzero positive-semidefinite fixed point is positive definite; without this
  hypothesis the proportionality statement is false for the identity map. The
  three callers establish it respectively from irreducibility or from
  fixed-length vector spreading.

### off-edge delta collapse to the consistent-off-`e` subtype — promoted
- **Pattern:** a sum over all open local configurations of a three-factor
  summand whose first factor is the product of the per-edge consistency deltas
  away from a distinguished edge, collapsed by `prod_off_delta_eq` into an
  `if … then … else 0`, then re-expressed as a sum over the subtype of
  configurations consistent off that edge via `Finset.sum_ite` followed by
  `Finset.sum_subtype_eq_sum_filter`.
- **Seen:** four occurrences across `PEPS/FundamentalTheorem/Injective/GaugeAction.lean`
  (`edgeInsertedCoeff_eq_sum_local`),
  `PEPS/FundamentalTheorem/Injective/EdgeInsertion.lean` (`open_gauge_sum_over_outer`),
  `PEPS/FundamentalTheorem/Injective/OneVertexComparison.lean`
  (`edgeInsertedCoeff_eq_doubled`), and `PEPS/FundamentalTheorem/Normal/RegionInsertion/InsertedCoefficientExpansion.lean`
  (`regionInsertedCoeff_eq_smul_edgeInsertedCoeff`) before promotion — four
  files, clearing the rule of three.
- **Abstraction:** `TNLean.PEPS.sum_off_delta_eq_sum_consistentOff` in
  `TNLean/PEPS/FundamentalTheorem/Injective/GaugeAction.lean`. The trailing factor is
  taken as an arbitrary function of the configuration, which is what lets the
  four callers pass their own per-vertex tensor product, gauge-matrix product,
  or region-assembled component product.
- **Notes:** the decidability of consistency off the edge is an explicit
  `DecidablePred` instance argument rather than an `open scoped Classical in`
  on the lemma; this is load-bearing, since each caller derives its own
  instance from a `classical` in its proof and those must unify with the
  lemma's. Each call site collapses a twenty-odd-line `calc` to a two- to
  five-line term. Net source delta over the four sites: −69 lines against +37
  for the lemma.

### bit-indexed Kraus support fibre sums — promoted
- **Pattern:** a Kraus operator supported on the indicator of a condition
  prescribing some bits of a bit-encoded physical index; a sum against it is
  rewritten into the indicator of the fibre condition by `ite_eq_left` /
  `ite_eq_right` under `Finset.sum_congr`, and the fibre sum is then collapsed
  to the single index (all bits prescribed) or to a sum over the free bits.
- **Seen:** four occurrences across two files (2026-09-02):
  `MPS/Examples/Dimer/TwistedDimerRefine.lean` (`refineKraus_col_sum`, `refineKraus_row_sum`) and
  `MPS/Examples/Dimer/TwistedDimerViaTS.lean` (`coarseKraus_row_sum`, `coarseKraus_res_term`).
- **Abstraction:** `MPOTensor.TwistedDimer.one_site_fiber_sum`,
  `left_fiber_sum`, `right_fiber_sum`, and `pair_fiber_sum` in
  `TNLean/MPS/Examples/Dimer/TwistedDimerRefine.lean`, all stated for an arbitrary
  summand so that each caller supplies its own Kraus amplitude and contracted
  vector.
- **Notes:** the pair version is proved from the two one-index versions rather
  than by expanding sixty-four terms, which keeps its proof independent of the
  prescribed bits. The one-index versions are proved by transporting the sum
  along the bit encoding (`sum_fin_eight`) and deciding the eight resulting
  cases.

---

### twisted-dimer bit-encoding destructuring — promoted
- **Pattern:** rewriting an index of the eight-valued physical or bond
  alphabet of the twisted dimer as its bit encoding before case analysis:
  ```lean
  obtain ⟨p, p', k, rfl⟩ : ∃ p p' k, a = physIdx p p' k := ⟨_, _, _, (physIdx_bits a).symm⟩
  ```
- **Seen:** 4 occurrences across 2 files before promotion
  (`TNLean/MPS/Examples/Dimer/TwistedDimerFlagSectors.lean`,
  `TNLean/MPS/Examples/Dimer/TwistedDimerHorizontalCF.lean`).
- **Abstraction:** `MPOTensor.TwistedDimer.exists_eq_physIdx`
  (`TNLean/MPS/Examples/Dimer/TwistedDimerMPDO.lean`); call sites read
  `obtain ⟨p, p', k, rfl⟩ := exists_eq_physIdx a`.
- **Notes:** the inline existential statement and its witness are removed at
  every call site; one line each.

### ground-space invariance under nonzero tensor rescaling — promoted
- **Pattern:** identify the local MPS spaces of `ζ • A` and `A` for `ζ ≠ 0`
  by rewriting `groundSpaceMap (ζ • A) L X` as
  `groundSpaceMap A L ((ζ ^ L) • X)`, then use multiplication by
  `ζ ^ L` and its inverse for the two range inclusions.
- **Seen:** three occurrences before promotion (2026-09-04): the private
  `groundSpace_smul_eq` in
  `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/CoisometricReconstruction.lean`, the private
  `groundSpace_smul_eq_of_ne_zero` in
  `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/CPSVOriginalRange.lean` (both 2026-08-31), and
  the normalized primitive gauge of a normal tensor in
  `TNLean/MPS/ParentHamiltonian/Gap/Comparison/PrimitiveGaugeExistence.lean`.
- **Abstraction:** `MPSTensor.groundSpace_smul_eq` in
  `TNLean/MPS/Tensor/GroundSpace/GroundSpace.lean`, placed beside
  `MPSTensor.GaugeEquiv.groundSpace_eq` so that the scalar and the gauge half
  of the normalization are available together.
- **Notes:** both private copies are deleted and their call sites now pass the
  nonzero scalar to the public theorem; the third consumer chains it with the
  gauge half to identify the local MPS spaces of a tensor and of its
  normalized representative.

### bond-space product and action of tensors over a ring — promoted
- **Pattern:** an example defines the bond-space product of two matrix product
  operator tensors over an exact ring,
  `(M · N)^{ik} = ∑_j M^{ij} ⊗ N^{jk}` in the bond order of `finProdFinEquiv`,
  or the bond-space action `(M · A)^i = ∑_j M^{ij} ⊗ A^j`, and then reproves
  that it commutes with the entrywise image of the ring in the complex numbers,
  so that a stacked product tensor over the complexes reduces to a decidable
  identity between matrices over that ring.
- **Seen:** first three occurrences over the integers (2026-09-17): a public
  copy in `TNLean/MPS/Examples/CZX/CZXTensor.lean`, a
  private copy in
  `TNLean/MPS/Examples/KramersWannier/KramersWannier.lean`, and a
  third needed by the renormalization fixed points of
  `TNLean/MPS/Examples/MultiBlock/StackedPairGauge.lean`; then
  one copy per example ring, over the integers, over `ℤ√2`, over `ℤ[σ]` and over
  `ℤ[ω]`, each with its own product, action and compatibility lemma.
- **Abstraction:** `MPSTensor.mulTensorR` and `MPSTensor.actTensorR` over an
  arbitrary commutative ring, with `MPSTensor.mulTensor_complexOfRing`, its
  rescaled form `MPSTensor.mulTensor_smul_complexOfRing` and
  `MPSTensor.actTensor_complexOfRing`, in
  `TNLean/MPS/FundamentalTheorem/Compression/RingEmbedding.lean`, beside
  the entrywise image `Matrix.complexOfRing` of
  `QICLean/Algebra/Matrix/ComplexOfRing.lean` that they belong to.
- **Notes:** the rescaled form is what the P6 fixed points need, since their
  tensors are integer matrices divided by a common denominator; the unscaled
  form is the instance at one. Each ring keeps only a one-line abbreviation of
  the general product or action, and the compatibility lemmas are used in their
  general form, since their left sides are headed by the complex product and
  action rather than by the entrywise image. A new example ring therefore
  contributes its ring homomorphism, two abbreviations and the one-line
  instantiations of the arithmetic lemmas its proofs rewrite with.

### exact-ring layer: word evaluation, gauge inverses and matrix-unit certificates — promoted
- **Pattern:** each example ring re-proved the entrywise `Matrix.map` ladder
  (`_mul`, `_one`, `_zero`, `_sub`, `_transpose`, `_injective`,
  `_blockDiagonal'`), defined its own word evaluation with its own
  compatibility lemma, turned a decided `G * H = 1` into the complex identity by
  `rw [← complexOfR_mul, h, complexOfR_one]`, and repeated the span argument
  that makes a tensor normal from a decided table of scaled matrix units.
- **Seen:** the golden and Eisenstein rings (`Examples/Rings/GoldenRing.lean`,
  `Examples/Rings/EisensteinRing.lean`), the golden action tensor of
  `Examples/Rings/GoldenCompression.lean`, the two normality certificates of
  `GoldenCompression.lean` and `EisensteinCertificates.lean`, and about thirty
  gauge-inverse rewrites across the CZX, Ising, multi-block, Fibonacci and
  `ℤ[ω]` examples.
- **Abstraction:** `Matrix.complexOfRing_sub`, `_transpose`,
  `_blockDiagonal'`, `_injective`, `_ne_zero` and
  `Matrix.complexOfRing_mul_eq_one` in
  `QICLean/Algebra/Matrix/ComplexOfRing.lean`; `MPSTensor.evalWordR` with
  `MPSTensor.evalWord_complexOfRing`, and the certificates
  `MPSTensor.isNBlkInjective_of_complexOfRing_smul_single` and
  `MPSTensor.isNormal_of_complexOfRing_smul_single`, in
  `TNLean/MPS/FundamentalTheorem/Compression/RingEmbedding.lean`.
- **Notes:** `complexOfGolden` and `complexOfEisenstein` are now same-name
  `abbrev`s of `Matrix.complexOfRing`, and `evalWordGolden` and `mulGoldenTensor` of
  `evalWordR` and `mulTensorR`, so their blueprint tags and statements stay;
  the ring-specific lemmas the proofs rewrite with are one-line instances. A
  term such as `Matrix.complexOfRing_mul_eq_one _ hG` elaborates against a goal
  stated with the abbreviation, because the abbreviation unfolds reducibly;
  a forward `rw` with a general lemma does not match the abbreviated head, so
  rewriting keeps the ring-specific names. Kernel `decide` costs are unchanged,
  since the general definitions have the same recursion as the ones they
  replace.

### golden compression datum from a decided gauge — promoted
- **Pattern:** an example over `ℤ[σ]` records the letters of the source and of
  the targets, a change of bond coordinates and its inverse, and the conjugated
  letters as explicit matrices, decides `G G⁻¹ = 1`, `B^i G⁻¹ = G⁻¹ K^i` and the
  block structure of every `K^i`, and then assembles the multi-block
  compression datum by transporting each decided identity along
  `complexOfGolden` in the three structure fields, and separately reproves that
  the remainder vanishes from the block diagonality of the `K^i`.
- **Seen:** seven occurrences (2026-09-17): the `τ ⊗ τ` datum of
  `TNLean/MPS/Examples/Fibonacci/Fibonacci.lean`, the three
  unit laws of `Examples/Fibonacci/FibonacciUnit.lean`, and the three action tensors of
  `Examples/Fibonacci/FibonacciAction.lean`.
- **Abstraction:** `MPSTensor.MultiBlockCompression.ofGolden` in
  `TNLean/MPS/Examples/Rings/GoldenRing.lean`, since 2026-09-25 an
  instance of the ring-generic `MPSTensor.MultiBlockCompression.ofRing` of
  `TNLean/MPS/FundamentalTheorem/Compression/ExplicitGauge.lean` (see the entry
  on the ring-generic compression datum), with `MPSTensor.unitOrd` and
  `MPSTensor.unitCoord` for the block ordering and bond coordinates of a datum
  with one target placed before the zero slots.
- **Notes:** each example now supplies only its matrices and four decided
  identities; the matched clause is stated with the target indices quantified
  before the letter (`revert i; revert p q; decide +kernel`), since with the
  letter first the instance search for the decidability of the clause fails on
  the first-order unification of the target family against a matrix. The
  triangular clause is read off the off-diagonal one by
  `MultiBlockCompression.triangular_of_offDiag`, and the remainder by
  `MultiBlockCompression.remainder_ofRing` after unfolding the datum.

### ring-generic compression datum — promoted
- **Pattern:** a worked example of the multi-block compression theorem
  hand-builds `MultiBlockCompression` field by field: a gauge, its conjugation
  lemma, and the triangular, matched and unmatched clauses each transported
  from a decided identity over `ℤ`, `ℤ√2`, `ℤ[σ]` or `ℤ[ω]` along the entrywise
  embedding; the remainder is then reproved from block diagonality or by
  expanding the single-slot sum `Finset.sum_eq_single_of_mem`.
- **Seen:** `ofGolden`, `ofEisenstein`, `ofConjMatrix`, `ofScalarFlagFour`,
  the Kramers–Wannier data `kwSquare_compression`, `plusCompression`,
  `kwGHZCompression`, `czxPlusIdentity_compression`, the Ising data
  `isingCompression` and `sectorCompression`, the seven Fibonacci data,
  `parityGraded_compression` and `czxSquare_compression` (2026-09-25).
- **Abstraction:** `MPSTensor.MultiBlockCompression.ofRing` (any gauge whose
  conjugation of every letter is the image of a matrix `K i` over `R`,
  relabelled along `τ`; a scaled gauge such as the Kramers–Wannier `G/2`
  enters through its own conjugation lemma), `ofRingBlockDiagonal` (the
  conjugated letters are the image of one block-diagonal matrix),
  `remainder_ofRing`, `remainder_ofRingBlockDiagonal`,
  `remainder_eq_zero_of_offDiag`, `remainder_oneSlot`, `triangular_of_offDiag`,
  `MPSTensor.gaugeOfRingMatrix` and `MPSTensor.conjMatrix_gaugeOfRingMatrix` in
  `TNLean/MPS/FundamentalTheorem/Compression/ExplicitGauge.lean`, together with
  the single-slot set `MPSTensor.oneSlot`.
- **Notes:** `remainder_ofRing` takes the proof arguments of the datum
  implicitly; elaborating it against a named datum leaves them unassigned
  (proof irrelevance closes the unification without assigning them), so unfold
  the named datum first. `ParityGraded.parityGraded_compression` and
  `CZXCompression.czxSquare_compression` are migrated too, and the `ℤ₃` fusion
  examples and `CZXSquare` use `MPSTensor.oneSlot`/`MPSTensor.oneSlotMem` for
  their single slot.

### normality from a golden matrix-unit table — promoted
- **Pattern:** a tensor over `ℤ[σ]` is shown normal by deciding, for every
  matrix unit, a combination of words of one positive length with coefficients
  in `ℤ[σ]`, transporting the identity along `complexOfGolden`, and closing the
  span argument by `Matrix.matrix_eq_sum_single`.
- **Seen:** four occurrences (2026-09-17): the two blocks of
  `TNLean/MPS/Examples/Fibonacci/Fibonacci.lean` and the two
  normal states of `Examples/Fibonacci/FibonacciAction.lean`.
- **Abstraction:** `MPSTensor.isNormal_of_complexOfRing_single` in
  `TNLean/MPS/FundamentalTheorem/Compression/RingEmbedding.lean`, the unscaled
  instance of `MPSTensor.isNormal_of_complexOfRing_smul_single`, applied along
  `goldenToComplex` (the golden-specific wrapper was removed on 2026-09-25).
  The single-letter certificates `P6Compression.isNormal_of_single_eq_smul`
  and `MPSTensor.isNormal_of_single_eq_smul_zsqrt2` are instances of
  `MPSTensor.isNormal_of_complexOfRing_letter_eq_smul_single`, which keeps the
  complex prefactor.
- **Notes:** the words are given as functions `Fin ℓ → Fin d` so that the
  length is fixed by the type; the two former proofs of the Fibonacci blocks
  became one-line applications, for a net loss of about forty lines.
### stacked-letter lookup-table identification by kernel decision — promoted
- **Pattern:** identify the pair-alphabet stacked-letter function of two
  integer tensors, `stackedInt A B`, with an explicit sixteen-entry lookup
  table `C`, for a private `Fin 16`-indexed theorem `stackedInt A B b = C b`,
  by reverting the index and deciding the resulting closed proposition by
  kernel reduction:

  ```lean
  revert b
  decide +kernel
  ```

- **Seen:** sixteen occurrences across two files (2026-09-17): `xX_int`,
  `xXy_int`, `xyX_int`, `xyXy_int` in
  `TNLean/MPS/Examples/Z2Z2/AnomalousCondensationZ2Z2NonSplit.lean`,
  and `eE_int`, `eY_int`, `eX_int`, `eXy_int`, `yE_int`, `yY_int`, `yX_int`,
  `yXy_int`, `xE_int`, `xyE_int`, `xY_int`, `xyY_int` in
  `TNLean/MPS/Examples/Z2Z2/AnomalousCondensationZ2Z2Split.lean`.
  Each theorem differs only in its statement, never in its proof.
- **Abstraction:** the `revert_decide_kernel x₁, …, xₙ` tactic macro, in
  `QICLean/Algebra/Combinatorics/GeneralizeDecide.lean` (QICLean dependency) beside the sibling `generalize_decide`
  macro it is modeled on.
- **Notes:** all sixteen call sites now read `revert_decide_kernel b`. The
  macro is deliberately narrower than `generalize_decide`: it reverts a
  named local hypothesis already in context (a bound table index) rather
  than generalizing a term occurring inside the goal, and it decides with
  the kernel evaluator, needed here because plain `decide` elaboration is
  slow on the sixteen-entry tables.

### no sitewise intertwiner from a certificate over an exact ring — promoted
- **Pattern:** show that `X = 0` whenever `B i * X = X * C i` for all letters
  (or `Y * B i = C i * Y`, or the bond-one vector forms `B i *ᵥ v = C i 0 0 • v`
  and `u ᵥ* B i = C i 0 0 • u`) by expanding the entrywise equations and
  eliminating the unknowns by hand:

  ```lean
  have h₀ := congrFun (congrFun (hX 0) p) q
  have h₁ := congrFun (congrFun (hX 1) p) q
  simp [Matrix.mul_apply, Fin.sum_univ_succ, ...] at h₀ h₁ ...
  linear_combination ... * h₀ + ... * h₁ + ...
  ```

- **Seen:** six hand-written eliminations across three files before promotion
  (2026-09-25, #8092): `ParityGraded.parNeg_right_intertwiner_eq_zero` and
  `parNeg_left_intertwiner_eq_zero` in
  `TNLean/MPS/Examples/MultiBlock/ParityGraded.lean` (about 110 lines),
  `MPSTensor.ghzC0_right_intertwiner_eq_zero` and
  `ghzC0_left_intertwiner_eq_zero` in
  `TNLean/MPS/Examples/MultiBlock/GHZSectors.lean`, and
  `CZXCompression.czxSquare_right_intertwiner_eq_zero` and
  `czxSquare_left_intertwiner_eq_zero` in
  `TNLean/MPS/Examples/CZX/CZXSquare.lean`.
- **Abstraction:** `MPSTensor.right_intertwiner_eq_zero_of_ringCertificate`,
  `MPSTensor.left_intertwiner_eq_zero_of_ringCertificate`,
  `MPSTensor.mulVec_eq_zero_of_ringCertificate` and
  `MPSTensor.vecMul_eq_zero_of_ringCertificate` in
  `TNLean/MPS/FundamentalTheorem/Compression/AssemblyLemmas.lean`, wrapping
  `right_intertwiner_eq_zero_of_certificate` and
  `left_intertwiner_eq_zero_of_certificate`.
- **Notes:** the letters are given as images `Matrix.complexOfRing f (BR i)` of
  matrices over a ring `R` with `f : R →+* ℂ` (usually `Int.castRingHom ℂ`),
  and the certificate is a matrix `N` over `R` with
  `N * (sitewiseEqMatrix BR CR).submatrix rows id = c • 1` and `f c ≠ 0`, where
  `rows` selects a full-rank set of the sitewise equations; the identity `hN`
  is closed by `decide` over `R`. The right forms
  (`right_intertwiner_eq_zero_of_ringCertificate`,
  `mulVec_eq_zero_of_ringCertificate`) take a certificate of
  `sitewiseEqMatrix BR CR`; the left forms
  (`left_intertwiner_eq_zero_of_ringCertificate`,
  `vecMul_eq_zero_of_ringCertificate`) take one of the transposed letters.
  Compute `N` offline by exact rational
  inversion of the selected equations and clear denominators into `c`. All six
  call sites use the wrappers; the helper evaluation lemmas they needed were
  deleted.

### Ising fusion rule from a signed-permutation gauge — promoted
- **Pattern:** a fusion rule `O_L(X) O_L(Y) = O_L(T)` of the Ising
  fusion-tree tensors, proved by applying
  `MPSTensor.mpo_mul_eq_of_zsqrt2_conj` to an orthogonal gauge `G` over `ℤ√2`,
  reducing the letter identity to the sectors of the middle label with
  `isingConj_of_rho_eq`, and expanding the stacked letters as short sums with
  `mul_mulTensorR_mul_transpose_eq_list`.
- **Seen:** eight copies of this proof body across three files before
  promotion (2026-09-25, #8092): four in
  `TNLean/MPS/Examples/Ising/IsingFusionAlgebraOnePsi.lean`, two in
  `IsingFusionAlgebraOneSigma.lean`, two in `IsingFusionAlgebraPsiSigma.lean`.
- **Abstraction:** `IsingTwist.isingFusion_of_signedPerm` in
  `TNLean/MPS/Examples/Ising/IsingFusionAlgebra.lean`.
- **Notes:** the caller supplies the scaled-matrix-unit form of each letter
  (`*_eq_smul_single`), a duplicate-free list `next h` containing every right
  label `h'` at which the first factor's coefficient `a h h'` may be nonzero
  (any such superset of the support works; labels outside it must have
  `a h h' = 0`), the vanishing of the letters across the middle
  label, the gauge `G` with `G * Gᵀ = 1` and `Gᵀ * G = 1`, and the sector
  identity `hdiag`; the last three are `decide +kernel` checks over `ℤ√2`.
  The lemma is specific to the ten fusion-tree labels of the Ising category;
  a fusion rule of other tensors related by a bond similarity uses
  `mpo_mul_eq_of_zsqrt2_conj` directly.

### normality from a table of two-letter words — promoted
- **Pattern:** prove `IsNormal A` for a small complex tensor by showing that
  every matrix unit `E_ij` is a combination of two words of length two, via a
  chain of private product lemmas `A i * A j = ...` and matrix-unit
  identities, and then concluding with a span argument.
- **Seen:** four call sites across two directories (2026-09-25):
  `CZXDecoratedTensor.lean`, `CZXReviewTensor.lean` and `CZXTensor.lean` in
  `TNLean/MPS/Examples/CZX/`, and `ParityGraded.parA_isNormal` in
  `TNLean/MPS/Examples/MultiBlock/ParityGraded.lean` (which dropped eight
  private product and matrix-unit lemmas in #8092).
- **Abstraction:** `MPSTensor.isNormal_of_single_eq_two_words` in
  `TNLean/MPS/Tensor/Words/NormalityFromTwoWords.lean`.
- **Notes:** the caller supplies, for each pair `(i, j)`, letters `a, b, c, e`
  and scalars `u, v` with
  `Matrix.single i j 1 = u • (A a * A b) + v • (A c * A e)`, typically by
  `fin_cases` on `(i, j)` or through one table decided over the integers and
  transported by `Matrix.complexOfRing`. When more words or another length are
  needed, use `MPSTensor.isNormal_of_complexOfRing_single` instead.

### inner product of combinations of orthogonal sequences — promoted
- **Pattern:**
  ```lean
  rw [sum_star_sum_mul_sum (fun j τ => a j * F j τ) (fun j τ => b j * G j τ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · calc _ = star (a j) * b j * ∑ τ, star (F j τ) * G j τ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ => by rw [star_mul']; ring
      _ = _ := ...
  ```
- **Seen:** eight occurrences across two files (2026-09-26): six in
  `TNLean/MPS/Preparation/OrthogonalBlockError.lean` (the norm, target-norm and
  overlap sums of `norm_nonNormalApproxOverlap_blockSum`, diagonal and cross terms)
  and two in `TNLean/MPS/Preparation/BlockSum/DiagonalPolar.lean`.
- **Abstraction:** `MPSTensor.sum_star_mul_mul_mul`, `MPSTensor.sum_star_mul_mul`
  (scalars out of `∑_τ conj(a F τ) (b G τ)`), and
  `MPSTensor.sum_star_sum_mul_sum_of_orthogonal` (the whole inner product
  `∑ⱼ conj(aⱼ) bⱼ cⱼ` from `⟨Fⱼ, Gⱼ'⟩ = δⱼⱼ' cⱼ`) in
  `TNLean/MPS/Preparation/BlockSum/DiagonalPolar.lean`.
- **Notes:** all eight call sites are refactored; the three sums of
  `norm_nonNormalApproxOverlap_blockSum` each became two lines. That lemma and
  `OrthogonalBlockError.lean` were later deleted, when the orthogonal-block bound
  became a corollary of the repeated-overlapping bound.

### Homogeneous ceiling bound — promoted (2026-10-13)

- **Pattern:** for `0 ≤ x ≤ A * s` and `1 ≤ s`, absorb rounding into the
  coefficient by `(Nat.ceil x : ℝ) ≤ (A + 1) * s`, before taking any
  nonnegative real powers of the scale.
- **Seen:** three elementary ceiling estimates in
  `PEPS/AreaLaw/CollarEntropy/BoxExponent/BootstrapRoundedClearance.lean`,
  `PEPS/AreaLaw/Collar/Scales/RoundedScalePower.lean`, and
  `PEPS/Approximation/PartyCircuit/UniformMessageGateCompression.lean`.
- **Abstraction:** `Nat.ceil_le_add_one_mul_of_le_mul` in
  `QICLean/Analysis/Real/ExplicitThresholds.lean` (QICLean dependency), proved from Mathlib's
  `Nat.ceil_lt_add_one`, monotonicity of addition, and distributivity.
- **Refactor:** the three estimates apply the shared lemma; the existing
  scale-power and clearance statements are unchanged. Their proof bodies
  lose eight lines in total; including the new message-module import, the
  three callers are seven lines shorter.
- **Notes:** no separate nonnegativity hypothesis on `A` is needed. The
  estimate includes `x = 0` and `s = 1`, applies to a quantity only bounded
  by `A * s`, and imposes no geometric or private-dimension condition.
  Mathlib's multiplicative ceiling bound uses a reciprocal-ceiling threshold
  and is not the homogeneous estimate used here. No custom tactic is added.

### Final comparison after restricted simplification — promoted (2026-10-14)

- **Pattern:** simplify a supplied equality with a fixed list of lemmas, then
  compare its result with the goal when ordinary definition unfolding is
  needed to identify coordinate aliases or an equivalence's forward function.
- **Seen:** four final comparisons in
  `PEPS/Approximation/IncidentSampledPhysicalFactor.lean`,
  `PEPS/Approximation/IncidentPureSampledPhysicalSum.lean`,
  `PEPS/Approximation/SourceNetworkDimensions.lean`, and
  `PEPS/Approximation/OriginalGateSamplePhysicalSum.lean`.
- **Abstraction:** reuse Lean's existing `simpa only [...] using! h`. Its
  simplification is identical to `simpa only [...] using h`; only the final
  comparison uses default transparency. The pinned implementation is
  `Lean/Elab/Tactic/Simpa.lean`, lines 50–54 and 168–177.
- **Refactor:** all four occurrences use the existing command directly. No
  helper lemma, simp set, macro, option increase, or compatibility alias is
  introduced.
- **Notes:** the supplied equality and the goal must already describe the
  same mathematical objects after the stated rewrites. This command does not
  repair incompatible index data or prove an additional hypothesis.

### Exact commutation across an infinite graph distance — promoted (2026-10-21)

- **Pattern:** Finite interaction-support diameter makes the sites not reachable
  from the final site interaction-closed. This set contains the entire initial
  support and is disjoint from the final site. Exact locality then gives zero
  commutator for every time.
- **Abstraction:**
  `ManyBody.heisenberg_commutator_eq_zero_of_forall_edist_eq_top` in
  `QICLean/ManyBody/Dynamics/GraphPropagation.lean` states the arbitrary-support result.
  It needs neither anchors nor Hermiticity, a norm budget, a support-cardinality
  bound, positive local dimension, or nonempty initial support.
- **Seen:** The anchored theorem
  `heisenberg_commutator_eq_zero_of_edist_eq_top`, the infinite-distance branch of
  `norm_heisenberg_commutator_le_graph_kernel_sum` in `GraphLocalization.lean`,
  and `norm_heisenberg_commutator_le_graphDistance_inf`, formerly in
  a TNLean chain module and now in QICLean's `GraphPropagation.lean`.
- **Notes:** Both existing closed-region arguments and the finite-domain
  specialization use the shared theorem. The existing public statements are
  retained. No tactic or global attribute is introduced.

## Completed refactors

### Chain neighborhood of a region — completed (2026-10-21)

- **Pattern:** The radius-`ρ` neighbourhood of a set of chain sites, written
  inline as `Finset.univ.filter (fun y : Fin L ↦ ∃ x ∈ S, (Nat.dist x.val y.val : ℝ) ≤ ρ)`,
  often under a local `let` with `dsimp only` or `change` steps to match the
  `let` of a statement with the one in its proof.
- **Seen:** Fourteen occurrences in seven files of `MPS/AreaLaw/`:
  `IntervalNeighborhoodEntropy.lean` (four), `RelativeGeneratorLocalization.lean`
  (four), `LiebRobinson.lean` (two), `InformationReset.lean`,
  `LogarithmicSeparation.lean`, `ResetSupportSeparation.lean` and
  `SupportedGaussianIntegral.lean`.
- **Abstraction:** `ManyBody.graphNeighborhood (SimpleGraph.pathGraph L) S ⌊ρ⌋₊`, the
  path-graph neighborhood of QICLean's `ManyBody/Sites/GraphBall.lean` (it agrees with
  the filter above for `ρ ≥ 0`; for `ρ < 0` it is `S`). The chain copy that first
  abstracted the pattern was deleted when the chain lemmas moved to QICLean.
  Membership proofs use `ManyBody.mem_graphNeighborhood`,
  `SimpleGraph.pathGraph_edist`, `ENat.natCast_le_natCast` and, for `ρ ≥ 0`,
  `Nat.le_floor_iff`.

### Common coordinate shells for polynomial and logarithmic discounts — completed cleanup

- **Pattern:** The logarithmic finite-family discount and the source-exact polynomial
  discount use the same nested clipped coordinate shells, single-splitting argument,
  uniform weights, tail admissibility and scalar error bounds.
- **Cleanup:** A single private mathematical lemma,
  `two_mul_condEntropy_interval_le_of_energy_estimate` in
  `TNLean/MPS/AreaLaw/Entropy/BufferDiscount.lean`, contains this common proof. Its two explicit
  energy alternatives invoke the existing QIC quadratic comparison at coefficient two
  or the logarithmic comparison. Each public theorem derives its own original energy
  estimate before applying the lemma.
- **Scope:** Both public theorems retain their own energy constants and physical
  hypotheses. The logarithmic constants remain those of the existing definitions.

### Literal one- and two-bond assignment specialization — resolved (2026-10-02)

- **Pattern:** specialize the literal-to-tree-cycle assignment identity at
  `false` and `true`, normalize the Boolean conditions, and rewrite both
  actual contractions with the resulting assignments.
- **Seen:** the local and global consumers in
  `PEPS/Injectivity/Flux/TorusTranslatedFluxMove.lean`,
  `PEPS/Injectivity/Flux/TorusTwoPlaquettePhysicalFluxMove.lean`, and
  `PEPS/Injectivity/Flux/TorusTwoPlaquetteGlobalFluxMove.lean`; four occurrences in the
  124-file PEPS scan at window three, count three.
- **Reuse:** the existing literal-to-tree-cycle assignment theorems contain
  the common mathematical identity. All four consumers now normalize both
  specialized equalities in one `simp only` step, then rewrite the actual
  contractions with those equalities. Public statements are unchanged.
- **Notes:** simplification stays on the assignment equalities: simplifying
  the entire dependent contraction exceeds the default heartbeat allowance.
  A new helper wrapping Boolean simplification would not add a mathematical
  assertion. The repeated two-step normalization block is removed.

### Weighted projector calculations with constant-weight recovery — resolved (2026-10-03)

- **Pattern:** Expand the actual regional projector into independent vertex
  translations and solve the compatibility equations in spanning-tree
  coordinates, retaining a scalar weight on the incident labels.
- **Seen:** The original and weighted formulas in
  `PEPS/Injectivity/Regular/RegularProjectorTwistedRegion.lean` and
  `PEPS/Injectivity/Regular/RegularTwistedRegionProjectorCoordinates.lean`.
- **Reuse:** `regularProjectorWeightedTwistedRegionMatrix_apply` and
  `_coordinates` prove the general weighted identities once. Both former
  unweighted formulas follow by setting the weight to one. The reconstructed
  incident labels are the public `regularRegionTreeReferenceLabels`.
- **Notes:** The generalized calculation replaces the existing calculation;
  its long proof is not copied. There is no remaining repeated weighted
  compatibility argument requiring a candidate or a tactic. Literal scalar
  weights are retained; diagonal insertions are not inferred from a span of
  group-representation matrices.

### Appending a tuple endpoint under `List.ofFn`
- **Pattern:** four proofs expanded `List.ofFn (Fin.snoc f x)` by repeating the
  same `List.ofFn_succ'`, `Fin.snoc_castSucc`, and `Fin.snoc_last` calculation.
- **Reuse:** `List.ofFn_snoc` in `QICLean/Algebra/Word/OrderedProduct.lean` (QICLean dependency) owns the generic
  list identity.
- **Result:** the parent-Hamiltonian word lemmas and FNW boundary estimate import
  the layer-0 result, while `MPOTensor.evalWord_ofFn_cons_snoc` uses it for both
  endpoint words. Across Lean sources the refactor adds 31 lines and removes 21,
  for a net increase of 10 lines.

### Successor under one-step finite rotation
- **Pattern:** both closed-chain MPO calculations proved that `finRotate (N + 1)`
  sends `i.castSucc`, for `i : Fin N`, to `i.succ` by the same cast-heavy
  specialization of `finRotate_of_lt`.
- **Reuse:** `Fin.finRotate_succ_castSucc` in
  `QICLean/Algebra/Combinatorics/IndexInduction.lean` (QICLean dependency) is the shared finite-index lemma.
- **Result:** the public example-specific lemma and the duplicated local proof
  are removed; both closed-chain calculations use the algebra lemma.

### Full support across tensor-equality casts
- **Pattern:** `PhysicalAncilla.lean` and `TensorProductCanonicalForm.lean` each
  carried the same local proof that casting canonical-form-II witness data along
  an equality of ambient tensors preserves the retained-dimension sum.
- **Reuse:** `CPSVCanonicalFormIIData.hasFullSupport_cast` in
  `TNLean/MPS/CanonicalForm/SimpleMPU/FullSupport.lean` is the single canonical-form
  infrastructure lemma used by both constructions.
- **Result:** both five-line local proofs are removed, and each caller states
  only its operation-specific tensor equality and full-support witness.

### Continuous-linear-map extensionality via Mathlib
- **Pattern:** nine call sites used `ContinuousLinearMap.coe_injective`,
  `DFunLike.ext`, and `intro` to prove equality of continuous linear maps.
- **Refactor:** use Mathlib's `ContinuousLinearMap.ext`, followed by `intro`.
- **Scope:** one site in `C3CorrectionBounds.lean`, one in
  `Martingale/SpectatorTransport.lean`, and seven in
  `SpectatorBoundaryGram.lean`.
- **Result:** the scanner no longer reports this pattern; no project-specific
  tactic was introduced.

### Nonempty products in generated subsemigroups
- **Pattern:** induct over subsemigroup closure to express each element as a
  nonempty list product of generators.
- **Reuse:** `Subsemigroup.exists_nonempty_list_prod_of_mem_closure` in
  `QICLean/Algebra/Word/OrderedProduct.lean` (QICLean dependency) replaces the three local proofs in the MPU
  residual algebra, MPU three-form span, and MPS reduction-residual modules.

### Four-site composition sum normalization
- **Pattern:** expand a four-site product cut into eight finite indices, permute
  those indices once, and compare only the resulting scalar summands modulo
  associativity and commutativity of multiplication.
- **Reuse:** the private `sum_eight_cut_factorization` lemma in
  `TNLean/MPS/MPU/Index/CompositionRanks.lean` performs the distributivity step on
  abstract scalar functions.  Its proof descends through all eight sums by
  explicit congruences and closes the scalar identity with `ac_rfl`; the
  concrete source-cut composition proof now instantiates this lemma without
  constructing a distributed matrix-entry expression.
- **Performance:** the cached target build before the refactor reported 25 s.
  Profiler-reported cumulative module-elaboration totals fell from 16,129,355
  heartbeats before the refactor to 13,899,455 after it, a 13.8% reduction.
  These are module-level cumulative measurements, not per-proof costs.
  Post-refactor local wall runs reported 72--89 s while unrelated checkouts were
  rebuilding dependencies and saturating the host, so they are not comparable;
  the heartbeat reduction projects the uncontended target below 22 s, with the
  isolated PR check serving as the authoritative verification of the 25 s limit.

### Block entropy from real characteristic roots
- **Pattern:** derive a block entropy from a known real multiset of characteristic roots.
- **Reuse:** `MPOTensor.blockEntropy_of_charpoly_roots_eq` in
  `TNLean/MPS/Operator/DensityOperator/AreaLaw.lean` owns the shared entropy argument.
- **Result:** both CPSV16 Example 4.10 and 4.11 entropy modules reuse the theorem instead of
  duplicating private wrappers around the matrix entropy API.

### Reversing `List.ofFn` by `Fin.rev`
- **Seen:** five former proofs in `Kraus.Blocking`, `Kraus.Wielandt.RankOne.Construction`,
  `Kraus.Wielandt.RectangularSpan.Basic`, `MPS.MPDO.Defs`, and the MPU
  reflected-kernel module deleted on 2026-09-04.
- **Abstraction:** `List.ofFn_reverse` in `QICLean/Kraus/Word.lean` (QICLean dependency).
- **Result:** the four surviving consumers use the shared theorem directly.

### Finite Kraus setup for channels
- **Seen:** 2 occurrences in `Channel/Peripheral/Irreducible/IrreducibleChannel.lean` and
  `Channel/Semigroup/Primitivity/Helpers.lean` before promotion (issue #6576).
- **Abstraction:** `IsChannel.exists_kraus_map_eq_and_normalized` in
  `QICLean/Channel/KrausMap/KrausMap.lean` (QICLean dependency) packages a finite Kraus family, the equality with
  its Kraus linear map, and the trace-preserving normalization.
- **Notes:** issue #6576 deliberately promoted this two-copy pattern before a third
  occurrence because both peripheral arguments require the complete setup. Each
  caller now uses one `obtain`; the refactor has a net Lean-source delta of
  6 lines (22 added, 16 removed).

### Literal-span form of block injectivity
- **Pattern:** recover the span of fixed-length word generators as `⊤` from an
  `IsNBlkInjective` hypothesis after the predicate was single-sourced through
  `Kraus.wordSpan`.
- **Reuse:** `MPSTensor.IsNBlkInjective.span_eq_top` in
  `QICLean/MPS/Core/Injectivity.lean` (QICLean dependency) supplies the literal span equality.
- **Call sites:** the odd- and even-length Majumdar-Ghosh obstructions and the
  diagonal-restriction non-normality counterexample.

### Euclidean linear-map multiplicativity
- **Pattern:** prove that `Matrix.toEuclideanLin (A * B)` is the composition of the
  Euclidean linear maps represented by `A` and `B` by expanding both sides through
  `Matrix.toLin_mul` in the standard orthonormal basis.
- **Reuse:** `Matrix.toEuclideanLin_mul` in `QICLean/Analysis/TraceNorm/TraceNormAbs.lean` (QICLean dependency) is the shared
  layer-0 statement.
- **Result:** `QICLean/Analysis/Support/ReducedProjection.lean` uses the shared theorem directly,
  and `PositiveOnAbelian.Internal.toEuclideanLin_mul` remains as a compatibility wrapper for
  its three existing QICLean Channel call sites. The two-copy candidate was promoted early as required
  by issue #6525, preventing a third layer-crossing copy.

### One-step cyclic-forward offset
- **Identity:** `MPSTensor.cyclicForwardSite_one_offset` states that the old starting site has
  offset `N - 1` from its one-step cyclic successor.
- **Call sites:** `MPSTensor.cyclicRestrictₗ_restrictFirst` in `ParentHamiltonian/CyclicWindow.lean`,
  `MPSTensor.replaceWindow_three_replaceWindow_two_right` in
  `ParentHamiltonian/LocalSupportTransport.lean`, and
  `offset_from_finRotate` in `MPDO/PhysicalSectorBondTransport.lean` after identifying
  `finRotate N i` with `MPSTensor.cyclicForwardSite i 1`.

### Unequal retained vertical-copy evaluation
- **Pattern:** unfold an assembled vertical tensor at two retained coordinates whose copy
  indices differ, then reduce the cross-copy matrix entry to zero through the block-diagonal
  assembly.
- **Reuse:** `MPOTensor.verticalAssembledTensor_apply_copy_ne` in
  `TNLean/MPS/MPDO/SectorMaps/VerticalSectorCoordinates.lean` owns the shared unequal-copy argument.
- **Result:** the call sites in `TNLean/MPS/MPDO/Fusion/VerticalCopyBlocks.lean` and
  `TNLean/MPS/MPDO/Fusion/VerticalProductRetainedBlocks.lean` now invoke the shared owner
  directly; the private forwarders that formerly stood between them and it have been
  removed.
  Unlike `MPOTensor.verticalAssembledTensor_apply_copy_same`, this theorem handles distinct
  retained copy indices and proves that the assembled tensor entry vanishes.

### Block-diagonal boundary assembly
- **Pattern:** decompose membership in a finite supremum of open-boundary block spaces into
  finitely supported components, choose one boundary matrix per component, rescale by the
  inverse block weight, and reconstruct one block-diagonal boundary matrix.
- **Reuse:** `BlockSumGroundSpace.exists_blockDiagonal_boundary_of_mem_iSup_groundSpace` in
  `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BlockSumGroundSpace.lean` performs the construction without
  any BNT, dual-fixed-point, or simultaneous-word-span hypotheses.
- **Result:** four public wrappers in `BNTBlockDiagonalChain.lean`,
  `BNTBlockDiagonalSourceNormalization.lean`, and `RFP/NNCPHMultiSector.lean` retain their
  statements and specialized interfaces while delegating the shared construction to the
  neutral theorem. The Lean source loses 36 lines net.

### Injective one-site trace-pairing zero detection
- **Pattern:** put a matrix in the kernel of `MPSTensor.traceMulRightPi`, expand the
  map pointwise, and use `traceMulRightPi_ker_eq_bot` to conclude that the matrix is zero.
- **Reuse:** `MPSTensor.eq_zero_of_forall_trace_mul_right_eq_zero` in
  `TNLean/MPS/Tensor/Words/TracePairing.lean` accepts the pointwise vanishing trace pairings directly.
- **Result:** all six known expansions now invoke the shared consequence of injectivity:
  the three public selected-sector visibility proofs, the injective invariant-projection
  argument, the per-block Gram-map injectivity proof, and the one-site boundary block-window
  reconstruction. Their public statements are unchanged.

### Matched BNT coefficient comparison with an eventual scalar
- **Pattern:** expand both sector decompositions in MPV state space, substitute a full matched
  `Q`-basis into the full `P`-basis, reindex along the basis equivalence, and compare exact
  coefficients using eventual BNT linear independence.
- **Reuse:** the private file-local lemma
  `coeff_identity_via_matched_mpv_phase_scalar` in
  `TNLean/MPS/FundamentalTheorem/Sectors/CoeffIdentity.lean` carries an arbitrary eventual
  length-dependent scalar through the comparison.
- **Result:** the equal theorem specializes the scalar to one, while the proportional theorem
  retains its selected eventually nonzero scalar. The two public theorem names and statements
  are unchanged, and the Lean source loses 58 lines net.

### Boundary-crossing trace-family reuse
- **Pattern:** choose boundary-crossing matrices independently for every interval and
  complementary word, then separate the trace identity blockwise using the corresponding
  simultaneous word span.
- **Reuse:** `MPSTensor.blockDiagonal_boundary_crossing_trace_decompositions_of_boundary`
  supplies the global family, and
  `MPSTensor.pgvwc07_fixed_complementary_word_compatibility_of_trace_decomposition`
  performs the blockwise comparison.
- **Result:** `blockDiagonal_boundary_crossing_pgvwc_comparison_of_chainGroundSpace`
  now composes these two existing theorems instead of repeating the interval assignment,
  local crossing configuration, and choice bookkeeping. Its public statement is unchanged,
  and the proof body loses 41 lines.

### MPS word-factor extension
- **Pattern:** extend a one-letter identity `Z a * A i = F a * Y` to a nonempty
  physical word by multiplying the witness by the remaining suffix product.
- **Reuse:** `MPSTensor.exists_evalWord_factor_of_letter_compatibility` in
  `TNLean/MPS/Tensor/Words/Basic.lean` handles arbitrary index types and matrix families.
- **Result:** `ParentHamiltonian/BlockStrip.lean` and
  `ParentHamiltonian/ExtendRight.lean` use the neutral shared theorem instead of
  maintaining specialized inductions. The existing public parent-Hamiltonian statements
  are unchanged, and `ExtendRight.lean` does not import the larger `BlockStrip.lean` cone.

### Boundary-crossing word split
- **Pattern:** split `List.ofFn σ` at the boundary-crossing index `N - i` into the
  segment before the cut followed by the wrapped segment after the cut.
- **Reuse:** `MPSTensor.ofFn_eq_boundary_crossing_tail_append_head` in
  `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/BNTBlockDiagonalCrossing.lean` records the index
  arithmetic once.
- **Result:** the crossing-matrix and crossing-trace proofs call the shared list
  identity. Their theorem statements and the Chapter 13 endpoints are unchanged.

### Dependent sector projections and structural map congruences
- **Pattern:** cyclic-sector proofs duplicated the same heterogeneous projection lemmas,
  local-operator constructions duplicated scalar compatibility, and three entropy modules
  wrapped equality rewriting solely to erase Hermiticity witnesses.
- **Reuse:** `PhysicalSectorFactorization.sectorIndex_fst_heq_of_heq` and
  `PhysicalSectorFactorization.sectorIndex_snd_heq_of_heq` now belong to the neutral
  sector-index API, while scalar compatibility of the placement is QICLean's
  `ManyBody.placeAlong_smul`. `Entropy.mutualInformation_congr` in the basic entropy API
  handles the proof-dependent Hermiticity witnesses for all mutual-information callers.
- **Result:** the two cyclic-active modules and the two local-embedding consumers retain their
  existing propositions and declaration names with one proof body per shared fact. The local
  wrappers in `LocalPurificationAreaLaw.lean` and `RFPViaTSSAL.lean` were removed, and the
  pre-existing third wrapper in `MutualInformationDataProcessing.lean` now also uses
  `Entropy.mutualInformation_congr`.
- **Further evidence (2026-08-27):** four more copies of the same matrix-entry
  congruence — `cyclicActiveLeftBoundary_entry_eq_of_heq` and
  `cyclicActiveRightBoundary_entry_eq_of_heq` in `CyclicActiveCutRegrouping.lean`,
  `rightTensor_eq_of_heq` and `leftTensor_eq_of_heq` in
  `CyclicActiveFourthRegionContraction.lean` — were replaced by the single
  index-family lemma `Matrix.entry_eq_of_heq` in
  `TNLean/MPS/Operator/PhysicalSector/PhysicalSectorFactorization.lean`. The family goes in as an
  explicit lambda, so the per-boundary weight or virtual-index argument is
  captured rather than threaded through the lemma signature.
  `neighboringOperator_entry_eq_of_heq` stays: its conclusion is indexed by a
  sector pair, not a single index family.
- **Upstream reuse (2026-10-05):** the unchanged generic `Matrix.entry_eq_of_heq`
  now belongs to `QICLean/Algebra/Matrix/MatrixReindex.lean`. The original MPDO
  module imports it, preserving the same name and binders for every existing consumer.
  Actual varying-bond interval identification uses the same coordinate transport.

### MPDO pair-trace separation duality — upstream reuse (2026-10-29)

- **Pattern:** conclude that a family or product matrix subspace is the whole
  algebra from trace separation, or that a boundary family is zero from a
  full word span and vanishing pairings.
- **Reuse:** QICLean's `Matrix.eq_top_of_pi_trace_separating`,
  `Matrix.eq_top_of_prod_trace_separating`,
  `Matrix.eq_zero_of_forall_sum_trace_mul_eq_zero`, and
  `Matrix.eq_zero_of_forall_trace_mul_add_eq_zero` in
  `QICLean/Algebra/Matrix/TraceFormDuality.lean`. Generator vanishing extends to the
  span by `Submodule.span_le` into the kernel of `piTraceForm` or `prodTraceForm`.
- **Refactored occurrences:** the homogeneous, cumulative and all-word MPDO
  pair criteria, simultaneous word-family separation, joint parent-boundary
  injectivity, and joint inserted-boundary spanning. The remaining single
  trace representation uses Mathlib's `LinearMap.BilinForm.toDual` directly.
- **Deletion:** the three local public matrix-family wrappers and four private
  pair-trace wrappers have no surviving call sites. The audit is
  `docs/audits/2026-10-29_trace_form_duality_reuse.md` (#7850).
- **Validation status:** source and deterministic import checks only; the user
  requested writing without local Lean compilation. The change remains a draft.

### Martingale coefficient upper bound
- **Pattern:** prove `((1 : ℝ) / (4 * (L : ℝ))) ≤ 1` from `hL : 1 < L` by
  deriving positivity of `L`, casting `1 ≤ L`, and clearing the positive denominator.
- **Reuse:** the private file-local lemma `martingale_coefficient_le_one` in
  `TNLean/MPS/ParentHamiltonian/ParentInteraction/Reduction.lean` uses Mathlib's
  `div_le_one` to reduce the estimate to `1 ≤ 4 * L`.
- **Result:** four explicit gap-bound reductions now share the same coefficient
  estimate. Public theorem statements and proof routes are unchanged.

### Vanishing-complement subtype sums
- **Pattern:** replace a finite sum by the sum over a predicate subtype after proving that every
  term outside the predicate is zero.
- **Reuse:** apply Mathlib's `Finset.sum_congr_set` directly, with reflexivity on the predicate
  and the existing proof that the summand vanishes off it.
- **Result:** the two private copies were deleted, and all four call sites now use the Mathlib
  theorem directly: three in `CyclicActiveAdjacentCoefficientExtraction.lean` and one in
  `CyclicActiveFourthRegionFormula.lean`. The complete diff has 23 insertions and 34 deletions
  across three files.

### Cyclic offset inverse identity
- **Pattern:** adding the residue `(b + N - a) % N` to `a` modulo `N` recovers `b`
  when `a` and `b` are both less than `N`.
- **Reuse:** the public lemma `MPSTensor.add_offset_mod_eq` in
  `TNLean/MPS/Tensor/GroundSpace/ParentHamiltonian.lean` records this inverse identity.
- **Result:** `MPOTensor.windowComplementEquiv` in `CommutingForm.lean` and the shared
  `MPSTensor.cyclicShiftEquiv` in `ParentHamiltonian/CyclicWindowIndex.lean` apply the lemma
  directly, as does its original `MPSTensor.replaceWindow_extractWindow` caller. The initial
  promotion reduced the Lean sources by 41 lines net (6 insertions and 47 deletions).

### Cyclic window index and product decomposition
- **Pattern:** two physical-product modules privately defined the same cyclic shift,
  window/complement index equivalence, its two evaluation lemmas, and the resulting
  product factorization.
- **Reuse:** `MPSTensor.cyclicShiftEquiv`, `MPSTensor.cyclicWindowIndexEquiv`,
  `MPSTensor.cyclicWindowIndexEquiv_inl`, `MPSTensor.cyclicWindowIndexEquiv_inr`, and
  `MPSTensor.prod_cyclicWindow_complement` in
  `TNLean/MPS/Tensor/CyclicWindowIndex.lean` provide the shared API; the
  product theorem holds for every commutative monoid. Isolating these declarations from
  `ParentHamiltonian/Defs.lean` avoids invalidating its broad downstream import cone.
- **Result:** the exact call sites are the shared public lemma
  `MPOTensor.reindex_piKronecker_windowComplement` in
  `PhysicalSectorProductTransport.lean`, used from both that file and
  `PhysicalSupportProductTransport.lean`, and
  `placeAlong_twoSiteSectorProjection_eq_piKronecker` in
  `PhysicalSupportProductTransport.lean`. Across the four changed Lean files, including
  the generated ParentHamiltonian aggregator, the final diff is 90 insertions and 87
  deletions, a net increase of 3 lines.

### Product-marginal support kernel
- **Pattern:** the simultaneous marginal-support whitening proof and the
  mutual-information estimate both need the support inclusion
  $\ker(\rho_A\otimes\rho_B)\subseteq\ker\rho_{AB}$ for a positive
  semidefinite bipartite operator.
- **Reuse:** `Matrix.PosSemidef.productMarginals_kernel_le` in
  `QICLean/Channel/PartialTrace/MarginalSupportAbsorption.lean` (QICLean dependency) records this support-kernel
  fact once, using the two marginal support absorptions.
- **Result:** `MarginalSupportWhitenedChoi` and the new entropy theorem
  `Entropy.mutualInformation_le_log_operatorSchmidtRank` both use the shared
  semantic support statement instead of repeating support-projector algebra.
  The source-facing theorem `Matrix.product_marginal_support` used in the
  strong-subadditivity argument is a direct corollary of the same statement.

### Support-correct tensor logarithm
- **Pattern:** `QICLean/Entropy/StrongSubadditivity/SSAEqualityDPI.lean` carried a local
  simultaneous-diagonalization proof of the support-correct tensor logarithm.
- **Reuse:** `Matrix.log_kronecker_posSemidef` in
  `QICLean/Analysis/FunctionalCalculus/CfcKronecker.lean` (QICLean dependency) is the canonical low-layer theorem.
- **Result:** the duplicate proof was removed from
  `QICLean/Entropy/StrongSubadditivity/SSAEqualityDPI.lean`; the faithful entropy comparison
  uses the Analysis declaration directly.

### Transpose covariance of the continuous functional calculus
- **Pattern:** `TNLean/Analysis/LiebConcavity.lean` carried a private copy of
  the conjugation star-algebra homomorphism and its functional-calculus
  covariance proof solely to commute real powers with transpose.
- **Reuse:** `Matrix.cfc_transpose` in `QICLean/Analysis/FunctionalCalculus/CfcConjugation.lean` (QICLean dependency)
  supplies the public covariance theorem.
- **Result:** `rpow_transpose` keeps its private interface and now reduces to
  the public theorem after rewriting both powers as continuous functional
  calculi; the duplicated private conjugation stack was removed.

### Positive-semidefinite sandwich by real powers
- **Pattern:** three sandwiched Rényi proofs separately proved that a real power
  of the reference matrix is positive semidefinite and used Hermiticity to
  identify the resulting congruence with an equal-factor sandwich.
- **Reuse:** `_root_.Matrix.PosSemidef.rpow_mul_mul_rpow` in
  `QICLean/Entropy/Renyi/SandwichedRenyiTwo.lean` (QICLean dependency) proves
  `(ω ^ r * ρ * ω ^ r).PosSemidef` from `ρ.PosSemidef` and
  `ω.PosSemidef`, for arbitrary real `r`.
- **Result:** `sandwichedRenyiTwoTrace_nonneg`, `sandwichedRenyiTrace_nonneg`,
  and `sandwichedRenyiTrace_two` retain their statements and each obtain the
  sandwich positivity in one application.

### Hermitian spectral quadratic-form weights
- **Pattern:** two Jensen proofs separately diagonalized a Hermitian matrix, evaluated vector
  quadratic forms as eigenvalue-weighted sums, and proved that the squared eigenbasis
  coordinates of a unit vector form a probability distribution.
- **Reuse:** `Matrix.IsHermitian.spectralWeight`, `sum_spectralWeight`,
  `re_dotProduct_mulVec_eq_sum`, and `re_dotProduct_cfc_mulVec_eq_sum` in
  `QICLean/Analysis/FunctionalCalculus/SpectralQuadraticForm.lean` (QICLean dependency) provide the basis-independent API used by both
  `SupportLogJensen.lean` and `Channel/Schwarz/DiagonalJensen.lean`.
- **Result:** the Channel proof imports the lowest-layer Analysis helper instead of carrying its
  own spectral calculation, while the support-aware logarithmic proof uses the same formulas and
  removes zero-eigenvalue terms explicitly through its support-weight vanishing lemma.

### Distinguished grouped reference corner
- **Pattern:** the horizontal BNT-refined and literal CPSV actual-grouped Figure~8 proofs
  both select the zero-index copy, use its identity gauge, and transport its physical corner
  through the equality of bond dimensions with a chosen copy.
- **Reuse:** `MPOTensor.exists_distinguished_grouped_reference_corner` in
  `TNLean/MPS/MPDO/Vertical/GroupedSectorGram.lean` constructs the transported positive corner
  without any canonical-form hypothesis. The two Figure~8 theorems supply only their own
  pairwise marked-separation result.
- **Result:** the existing horizontal theorem keeps its statement, the literal theorem uses
  the same dimension-dependent construction, and neither canonical-form surface is adapted
  to the other.

### Grouped-sector Figure Eight and Gram rigidity
- **Pattern:** the horizontal BNT-refined and literal CPSV grouped-sector proofs repeated the
  distinguished-corner comparison and the subsequent normal-commutant argument, differing
  only in the theorem that equates two positive-corner Gram dressings.
- **Reuse:** `MPOTensor.HasGroupedCornerGramDressing`,
  `grouped_sector_gram_conj_eq_of_dressing`, and
  `grouped_sector_gram_eq_pos_smul_one_of_dressing` in
  `TNLean/MPS/MPDO/Vertical/GroupedSectorGram.lean` isolate the predicate-neutral Figure Eight and
  Gram-rigidity steps.
- **Result:** the Figure Eight and Gram-normalization steps are stated once, over the
  Gram-dressing property, and each canonical form supplies that property through
  `MPOTensor.IsHorizontalCF.hasGroupedCornerGramDressing` or
  `MPSTensor.IsCPSVCanonicalForm.hasGroupedCornerGramDressing` in
  `TNLean/MPS/MPDO/Vertical/VerticalCanonicalForm.lean`. No implication between the two canonical-form
  predicates is used.

### Positive-Gram provider for normalized grouped sectors
- **Pattern:** the horizontal BNT-refined and literal CPSV grouped-sector theorems
  differed only in how they obtained a positive scalar Gram identity for each
  copy gauge.
- **Reuse:** `MPOTensor.exists_normalized_grouped_sector_maps_of_gram` takes this
  positive-Gram provider as its sole canonical-form-specific input and proves the
  common isometry, orthogonality, intertwining, and exact reconstruction clauses.
- **Result:** `MPOTensor.exists_normalized_grouped_sector_maps_of_dressing` is the single
  public statement; it takes the Gram-dressing property, which each canonical form supplies
  on its own, so neither canonical-form hypothesis is adapted to the other.

### Vertical canonical form from grouped sectors
- **Pattern:** the literal CPSV and horizontal capstones both unpacked the same grouped BNT
  witness, built the vertical BNT, normalized its sector maps, and reindexed the same dependent
  double sum before applying the grouped-sector coisometry theorem.
- **Reuse:** `MPOTensor.verticalCF_of_grouping_and_gramDressing` in
  `TNLean/MPS/MPDO/Vertical/VerticalCanonicalForm.lean` takes
  `HasVerticalBNTGroupingWithIsometry M` and `HasGroupedCornerGramDressing M`; it does not require
  an unused `IsMPDO M` hypothesis.
- **Result:** `verticalCF_of_cpsvCanonicalForm` and `verticalCF_of_horizontalCF` are thin,
  source-facing wrappers over `MPOTensor.HasVerticalBNTGroupingInputs`, the pair of grouping
  and Gram-dressing inputs defined in `TNLean/MPS/MPDO/Vertical/VerticalCanonicalForm.lean`. Each
  canonical form proves that pair from its own grouping theorem and pairwise Figure Eight
  theorem, preserving the strict separation of their canonical-form predicates.

### Canonical-form sector-compression separation
- **Pattern:** the horizontal BNT-refined and literal CPSV surfaces separately turned
  vanishing finite-chain compressions into zero first-site insertions, then converted
  the insertion equality back into vanishing vertical corners.
- **Reuse:**
  `MPOTensor.exists_sectorCompression_ne_zero_of_corner_of_insertedTensor_eq` accepts
  the original-space Lemma L provider; each canonical-form surface supplies its own
  insertion-equality theorem.
- **Result:** both public sector-compression separation statements are thin wrappers,
  and the shared argument uses no positivity, grouping, or weight normalization.

### Displaced-projector periodic contradiction
- **Pattern:** two canonical-form surfaces separately derived first-site insertion equality
  from hypothetical all-length commutation, then repeated the same periodic-vector
  contradiction at the resulting noncommuting length.
- **Reuse:** `MPOTensor.exists_not_commute_of_displaced_of_insertedTensor_eq` accepts the
  original-tensor Lemma L provider, and
  `MPOTensor.hasNoPeriodicVectors_verticalTensor_of_exists_not_commute_of_displaced` accepts
  the resulting displaced-idempotent noncommutation provider.
- **Result:** the horizontal BNT-refined and literal CPSV public theorems are thin wrappers;
  their statements and existential chain-length quantifiers are unchanged.

### Blocked-basis coercion reconstruction
- **Pattern:** blocked support-algebra coordinate proofs coerced finite sums
  into ambient matrices with unrestricted `simp`, which launched an expensive
  and irrelevant search for a `Nonempty` instance on the basis index.
- **Reuse:** `coe_reconstructFromBlockedCoefficients_apply` now transports the
  reconstruction equation through the subalgebra subtype map explicitly with
  `map_sum` and `map_smul`; the product formula composes the two reconstruction
  equations directly.
- **Result:** the worst reconstruction declaration falls from 1.68 seconds to
  below one second in the declaration profiler, and a clean full-source check
  completes in 15.39 seconds.

### Fourfold F-move entry normalization
- **Pattern:** five fourfold synthesis proofs separately took one matrix entry of
  `rightTripleSynthesis_mul_printedFMatrix` and ran the same dependent-sum
  normalization.
- **Reuse:** the private theorem
  `rightTripleSynthesis_mul_printedFMatrix_entry` records the normalized scalar
  identity once; each fourfold proof specializes it to the relevant subtree.
- **Result:** across five forced isolated rebuilds on one warm dependency cache,
  median Lake time falls from 5.60 to 5.50 seconds, wall time from 7.37 to
  7.24 seconds, and user CPU from 15.23 to 14.91 seconds.

### Bilinear closure of cumulative word spans
- **Pattern:** the cumulative-span multiplication proof expanded binary span
  induction into seven branches, then normalized linearity with broad `simp`
  calls.
- **Reuse:** `LinearMap.BilinMap.apply_apply_mem_of_mem_span` extends matrix
  multiplication from pairs of word generators to both spans; only the
  generator-product lemma remains local.
- **Result:** across five forced isolated rebuilds on one warm dependency cache,
  median Lake time falls from 4.40 to 2.80 seconds, wall time from 6.74 to
  4.55 seconds, and user CPU from 6.54 to 3.17 seconds. No event in the optimized
  file exceeds the profiler's 100-millisecond reporting threshold.

### Positive-congruence similarity evaluation
- **Pattern:** the spectral-radius proof repeatedly unfolded `similarityMap`
  and asked broad `simp` calls to rediscover the same inverse and Hermitian
  square-root identities.
- **Reuse:** the local `hsim_apply` equation records that evaluation once.
  The transformed eigenvector proof then cancels the two inverse pairs through
  an explicit matrix identity instead of normalizing the whole expression.
- **Result:** the main Wolf 6.3 declaration falls from 6.21 to 5.60 seconds in
  the declaration profiler, and the clean full-source check completes in
  15.34 seconds.

### Inverse physical action from a twisted companion
- **Pattern:** the virtual-unitary construction in `StringOrderAux.lean`
  combined scalar normalization, transfer-map scaling, and the full inverse
  physical-action calculation in one large proof.
- **Reuse:** `inverse_physical_action_of_twisted_companion` isolates the
  unitary change-of-basis calculation, while `transferMap_smul` replaces
  the entrywise scaled-Kraus expansion.
- **Result:** `virtualUnitary_of_gaugePhaseEquiv_twisted` falls from 13.3 to
  6.7 seconds in the declaration profiler. The full profiled source check falls
  below 25 seconds locally, with every declaration below 7 seconds.

### Unit-norm scalar invariance of the transfer map
- **Pattern:** three modules separately expanded `transferMap_smul` and proved
  that the factor $c\overline c$ is one from `‖c‖ = 1`.
- **Reuse:** `MPSTensor.transferMap_smul_eq_of_norm_eq_one` in
  `MPS/Transfer/Scaling.lean` states the map equality once.
- **Result:** periodicity transport, periodic repeated-block spectrum
  comparison, and Beigi-loop transfer idempotence now use the shared theorem.

### Anticommuting-involution projective multiplication
- **Pattern:** split both `Z₂ × Z₂` inputs into sixteen cases, expand two concrete
  `2 × 2` matrices entrywise, and normalize every resulting scalar expression.
- **Reuse:** `mul_of_anticommuting_involutions` in `MPS/Examples/ZMod2.lean`
  proves the multiplication table once from the two involution laws and their
  anticommutation law. `clusterProjRep` now supplies only those three relations.
- **Result:** the concrete sixteen-case proof in `MPS/Examples/Cluster/Cluster.lean`
  is replaced by one exact application; its previously profiled 31-second
  declaration falls below the 200-millisecond profiler threshold.

### Scalar invariance of the MPU double layer — promoted
- **Pattern:** expand the double layer of a scalar multiple entrywise and
  cancel the scalar against its conjugate.
- **Reuse:** `MPOTensor.physicalAdjointTensor_smul` and
  `MPOTensor.doubleLayerTensor_smul_of_star_mul_self` reduce this to
  `mulTensor_smul_smul`. The parity witness specializes the latter at `-1`.
- **Result:** the parity example no longer splits over physical and bond
  coordinates. Its identity simplicity proof and the shift identity proof
  share `MPOTensor.isMPUSimple_idTensor` in `MPS/Operator/Unitary/Simple.lean`.
  Net Lean line delta: -6 across the four changed modules.

### Unit-norm complex scalars are nonzero
- **Pattern:** proofs repeatedly converted `h : ‖z‖ = 1` into `z ≠ 0` with
  `norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)`.
- **Reuse:** `Complex.ne_zero_of_norm_eq_one` in
  `QICLean/Analysis/Order/ComplexPhasePositivity.lean` (QICLean dependency) now states this scalar fact once.
- **Result:** a repository-wide semantic audit migrated 32 call sites across
  18 files, including nested `inv_ne_zero` uses and tactic-form contradiction
  proofs. No exact-hypothesis conversion from `h : ‖z‖ = 1` to `z ≠ 0`
  remains outside the shared lemma itself. The related proof from
  `star α * α = 1` in `PeripheralUnitary.lean` remains separate because its
  premise is not the helper's norm equality. All theorem statements and
  mathematical scopes are unchanged.

### Support left-right and relative-modular intertwining
- **Pattern:** `supportRelativeModular_sourceB_solution` and
  `supportLeftRightSupportInv_mulVec_sourceB_eq_projected_relativeModular`
  each proved positive definiteness of
  `t • 1 + A ⊗ₖ hB.supportInvᵀ` and expanded the same matrix calculation
  \(S(1 \otimes P_B^{\mathsf T}) = (1 \otimes B^{\mathsf T})R\).
- **Reuse:** Both proofs now use `supportRelativeModular_resolvent_posDef` and
  `supportLeftRightSuperoperator_mul_supportProj_eq` from
  `Channel/Schwarz/SupportRelativeModular.lean`. The intertwining theorem only
  assumes positivity of `B`; positivity of `A` is confined to the positive-definiteness
  theorem.
- **Result:** The two Lean files have 49 insertions and 45 deletions: the repeated
  derivations are replaced by two source-facing algebraic lemmas and their call sites.
  All pre-existing public theorem statements and mathematical scope are unchanged.

### Concrete two-block injectivity through the standard matrix basis
- **Pattern:** prove that an arbitrary `2 × 2` matrix lies in a range span by
  expanding its four entries as a hand-written linear combination of matrix units.
- **Reuse:** `cluster_isNBlkInjective_two` and `aklt_isNBlkInjective_two` now use
  `Submodule.eq_top_iff_forall_basis_mem` with `Matrix.stdBasis`, discharging the
  four basis cases from their existing matrix-unit membership lemmas.
- **Result:** both theorem statements are unchanged, and their previously profiled
  multi-second declarations fall below the one-second profiler threshold.

### Blocked physical-dimension nonzeroness and explicit-gap specialization
- **Pattern:** four local calculations in `Martingale/BlockedGap.lean` repeated the same
  three-line construction of `NeZero (blockPhysDim d p)`, and the qualitative blocked-gap
  theorem repeated the anticommutator route already used by the preceding explicit-gap theorem.
- **Reuse:** QICLean's `Kraus.instNeZeroBlockPhysDim` provides the instance,
  replacing exactly those four local calculations in `Martingale/BlockedGap.lean`.
  The former TNLean instance `MPSTensor.instNeZeroBlockPhysDim` was an exact
  duplicate and has been retired, and blocked dimensions are written
  `Kraus.blockPhysDim`, so the canonical instance applies directly.
  `Kraus.HasComplementaryFixedPointGap.exists_blockTensor_parentHamiltonianES_gapped` is now a thin
  corollary of `Kraus.HasComplementaryFixedPointGap.exists_blockTensor_parentHamiltonianES_gap_eighth`,
  using `1 / 8` as the positive gap witness.
- **Result:** The public theorem signatures and order in
  `TNLean/MPS/ParentHamiltonian/Gap/Filtration/BlockedGap.lean` are unchanged.

### Non-decaying-overlap dimension and gauge-phase dichotomy
- **Pattern:** The `hDim`/`hGPE` tails of
  `exists_state_scalar_of_nondecaying_overlap` (`MatchAux.lean`) and
  `exists_block_match_exact_of_eventuallyProportional`
  (`ProportionalMatch/Core.lean`) each re-ran the same two by-contradiction
  applications of the irreducible-TP overlap dichotomies
  (`mpvOverlap_tendsto_zero_of_dim_ne_of_irreducible_TP` and
  `mpvOverlap_tendsto_zero_of_not_gaugePhaseEquiv_cast_left_of_irreducible_TP`),
  about 22 lines verbatim in both files.
- **Reuse:** Both proofs now obtain `⟨hDim, hGPE⟩` from
  `dim_and_gaugePhase_of_nondecaying_overlap` in `SectorBNT/MatchAux.lean`,
  with the two `NeZero` instances moved inside the shared lemma.
- **Result:** 2 files changed, 22 insertions against 30 deletions (8 lines
  net). All public theorem statements and blueprint links are unchanged.

### Exact-sector matching through the proportional core
- **Pattern:** The equal-MPV sector matcher repeated the eventually-proportional
  matcher's fixed-length linear-independence and coefficient-comparison proof
  instead of specializing it at scalar `1`.
- **Reuse:** `exists_block_match_exact` now applies
  `exists_block_match_exact_of_eventuallyProportional` through
  `SameMPV₂Pos.toNonzeroProportionalMPV₂` and
  `NonzeroProportionalMPV₂.eventually`. The two low-level overlap lemmas used
  by the surviving proof live in `SectorBNT/MatchAux.lean`.
- **Result:** Across `ExactMatch.lean`, `ProportionalMatch/Core.lean`, and
  `MatchAux.lean`, the declaration count fell from 7 to 6. The
  exact-match-specific proof bodies fell from 195 lines to 2 lines, counting
  from the first tactic after `:= by` through the last tactic. Total source
  lines fell from 666 to 481 (185 lines net). The public theorem statement and
  blueprint link are unchanged.

### Bijective sector matching from directional existentials
- **Pattern:** The equal-MPV (`bijective_match_of_sameMPV`) and proportional
  (`bijective_match_of_eventuallyProportional`) bijection constructions each
  rebuilt the same injective-map-plus-cardinality argument (the `φ₀`-centred
  rebase, `Fintype.card_le_of_injective`, `Equiv.ofBijective`), about 75
  lines verbatim in both files.
- **Reuse:** Both theorems now call `bijection_from_matches` in
  `SectorBNT/MatchAux.lean`, parameterized by the forward and backward
  existential-match hypotheses. The equal-MPV existentials are obtained from
  the proportional matcher through
  `SameMPV₂Pos.toNonzeroProportionalMPV₂.eventually`, and the proportional
  matcher itself moved down to `ProportionalMatch/Core.lean` so both routes
  sit above it in the import graph.
- **Result:** `StrongMatch.lean` fell from 259 to 72 lines and
  `ProportionalMatch.lean` from 267 to 140; `MatchAux.lean` grew by 85 lines
  and `ProportionalMatch/Core.lean` by 34. Net 176 insertions against 320
  deletions (144 lines net). All public theorem statements and blueprint
  links are unchanged.

### Cyclic-sector compression transport
- **Pattern:** the transfer-intertwining branch in
  `exists_compressedTensor_of_supported_projection_with_letter_and_isometry`
  manually reopened both reindexed block coordinate systems to prove the
  per-letter identity.
- **Reuse:** prove the already-returned letter-expansion identity before
  packaging the existential, then compose `cornerCompressionExpand_mul` and
  `cornerCompressionExpand_conjTranspose`.
- **Result:** the theorem proof decreased from 421 to 362 lines (59 lines net),
  with no new declaration; the file diff is 18 insertions and 77 deletions.

### Three-way merge collapse through the regionMerge calculus
- **Pattern:** each of the three `triMerge` product lemmas re-proved the per-vertex
  read-back of a nested `mergeVirtualConfig` by hand: `Finset.prod_congr`,
  `congr 1; funext ie`, a `by_cases` ladder over each region's incidence, and
  `mergeVirtualConfig_of_pos`/`mergeVirtualConfig_of_neg` rewrites, with the
  crossing-agreement step inlined at each leaf.
- **Reuse:** `redProd_triMerge` is a one-line `regionProd_eq_merge` application
  (`triMerge` is definitionally the nest
  `regionMerge red (ζr, regionMerge blue (ζb, ζc))`); `blueProd_triMerge` chains
  `regionProd_eq_merge` with `regionProd_p2_eq_merge_of_incident_agree` at the red
  merge region, the agreement being `TripleAgrees.rb` through
  `isCrossing_rb_of_incident`; `complProd_triMerge` chains two
  `regionProd_p2_eq_merge_of_incident_agree` applications (blue, then red), the
  red step reading `ζc` from the inner merge via the new partition fact
  `not_isRegionIncidentEdge_blue_of_crossing_rc` (a red-to-complement
  crossing edge misses the blue region).
- **Result:** `RegionBlock/CoarseThreeSite5.lean` loses 2 source lines net
  (34 insertions, 36 deletions across two commits): the three product-lemma
  proofs fall from 33 tactic lines to 13 term lines while the new crossing lemma
  adds 18 lines. Every declaration name and statement, including the `triMerge`
  body, is unchanged; the `triFiber_card`, `agreeing_summand_eq`, and
  `agreeingTripleSum_collapse` consumers compile untouched.

### Gauge-extraction ladder packaged for matrix-algebra endomorphisms
- **Pattern:** three sites re-ran the same four-step gauge ladder —
  simplicity-bijectivity (`linear_mul_endomorphism_bijective`) →
  `linearMapToAlgHom` → `AlgEquiv.ofBijective` → `skolemNoether_matrix` → inner —
  plus per-site shims unwrapping the algebra equivalence back to the linear map:
  four `change`-shims in `fundamentalTheorem_singleBlock`
  (`MPS/Tensor/Gauge/FundamentalTheorem.lean`), a 7-line `f`↦`Φ` unwrap in
  `exists_conjugation_of_sameState` (`PEPS/FundamentalTheorem/Cycle/CycleMPSChainOverlapInsertion.lean`),
  and three `show … from rfl` rewrites in
  `forward_det_one_implies_unitaryChannel`
  (`Channel/Determinant/UnitaryCharacterization.lean`). Two sites also
  duplicated a 5–6-line unital⇒nonzero inline proof.
- **Reuse:** `Matrix.exists_inner_of_linear_mul_endomorphism` relocated from
  `FundamentalTheorem/Basic.lean` to `Algebra/SkolemNoether.lean` beside its
  three ingredients; all three sites now obtain the gauge matrix in one
  `obtain`, and the unital⇒nonzero duplications use the new
  `Matrix.linearMap_ne_zero_of_map_one` (`T 1 = 1 → T ≠ 0`).
  `Chain/AlgebraIsomorphism.lean` now imports `Algebra.SkolemNoether` directly
  (its `FundamentalTheorem.Basic` import existed solely for the lemma).
- **Result:** 5 files changed, 51 insertions against 64 deletions (13 lines
  net; 29 lines net at the three migration sites). All theorem statements and
  blueprint links unchanged. This finishes #4595's migration and discharges
  the last open item of #4518 (ledger D2).

### UnionInjectivity ↔ UnionInjectivityGeneral2 mirror kill
- **Pattern:** three `NormalEdgeBlockingData`-parametrized theorems
  (`complCoeff_combination_eq_zero`,
  `regionBlockedWeight_complement_eq_smul_constrained`,
  `regionBlockedTensorInjective_union`) duplicated their
  bare-`ThreeBlockGeometry` twins in `UnionInjectivityGeneral2` as
  rename-identical 108/166/117-line proof bodies; the D-versions derive
  blue/compl injectivity internally, so the g-versions' injectivity arguments
  come for free.
- **Reuse:** `NormalEdgeBlockingData.toThreeBlockGeometry` (a structure literal
  whose projections reduce definitionally) plus re-proof of each D-theorem as a
  2–3-line wrapper over its `ThreeBlockGeometry` twin. All data conversions
  (`threeBlockComplPhysical`, `threeBlockComplCoeff` through the
  `swapBlueComplement` abbrev, `blueRedCrossingBondProd`) close by plain defeq —
  no bridge lemmas. Statements byte-identical, including the unused
  `_hblue`/`_hcompl` hypotheses.
- **Result:** `RegionBlock/UnionInjectivity.lean` drops from 906 to 244 lines
  (net −662), landed together in #4817 in two stages: the wrapper migration
  (906 → 628, +34/−312, net −278, 4 commits) and the deletion of the 12
  orphaned D-side helper declarations with their docstrings and the orphaned
  section docs (+7/−391, net −384). The sole external consumer
  `regionBlockedTensorInjective_compl_red` and the blueprint ch24 `\lean{}` tags
  are untouched; the two surviving docstring citations are re-pointed at the
  `ThreeBlockGeometry` twins.
- **Follow-up (#4822):** the two surviving wrappers were code-dead (no Lean
  consumers; all call sites use the `ThreeBlockGeometry` twins), so they were
  dropped together with their section docs, and the `IsBlueRedCrossingEdge` +
  `blueRedCrossingBondProd` D-side support chain cascaded with them (its only
  consumer was the deleted collapse wrapper; the live consumers all use the
  `ThreeBlockGeometry` versions). The vestigial `_hblue`/`_hcompl` hypotheses
  came off `regionBlockedTensorInjective_union`'s signature (the proof already
  re-derives both internally via `regionBlockedTensorInjective_blue`/
  `regionBlockedTensorInjective_complement`), and the sole consumer
  `regionBlockedTensorInjective_compl_red` stops passing them.
  `UnionInjectivity.lean` is now 133 lines (net −110 on the follow-up).

### Irreducibility transfer to the conjugate-transposed family
- **Pattern:** the MPS transfer-map proofs repeated the invariant-projection
  argument already proved for finite Kraus maps.
- **Reuse:** callers use `Kraus.isIrreducibleMap_mapLM_conjTranspose`, its `iff`
  companion, and `Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose` directly.
- **Result:** the two MPS pass-through declarations and their duplicated
  conjugate-transpose projection arguments are removed.

### Closed-sector rectangular trace factorization
- **Pattern:** three MPDO proofs promoted a physical-sector isometry to a unitary,
  expanded `physTraceTransfer` as a closed-sector sum, and identified that sum
  with a rectangular product of sector-trace matrices. The active-sector proofs
  additionally filtered away zero-weight sectors.
- **Reuse:** `physTraceTransfer_eq_leftTraceMatrix_mul_rightTraceMatrix` owns the
  all-sector factorization, while the layer-0 lemma
  `Finset.sum_eq_sum_subtype_ne_zero` owns the filtered-sum step.
- **Result:** the duplicated `hphys` blocks in
  `ActiveSectorTraceMatrixZCL.lean` and `LemmaC5CaseI.lean` are short
  specializations of these two lemmas. This completes the promotion tracked in
  issue #6931.

### Complex squares of real square roots
- **Pattern:** finite matrix computations repeatedly converted
  $((\sqrt{x}:\mathbb R):\mathbb C)^2$ back to $x$ through
  `Complex.ofReal_pow` and `Real.sq_sqrt`.
- **Reuse:** the layer-0 lemma `Complex.ofReal_sqrt_sq` owns the coercion and
  nonnegative-square-root identity.
- **Result:** the five occurrences in the corrected CPSV16 Example 4.10 tensor
  and spectrum proofs, together with the two older AKLT helpers, now reuse the
  same lemma.

### Complex inverse squares of real square roots
- **Pattern:** small example modules each proved the scalar identity
  $((\sqrt{x}:\mathbb R):\mathbb C)^{-1}\cdot((\sqrt{x}:\mathbb R):\mathbb C)^{-1}
  = (x:\mathbb C)^{-1}$ at $x = 2$, in six different spellings of $1/\sqrt 2$.
- **Reuse:** the layer-0 lemma `Complex.ofReal_sqrt_inv_mul_self` owns the
  identity; each spelling is one `simpa [one_div]` away from it.
- **Result:** the six private lemmas in `Cluster.lean`, `EvenParity.lean`,
  `MajumdarGhosh.lean`, `LocalPurificationRFP.lean`,
  `CaseIIAbsorptionCounterexample.lean` and `CPSVCIDNotRFPExample.lean` now have
  one- or two-line bodies, and the two normalized-ancilla cancellations of
  `TNLean/MPS/MPU/CanonicalForm/PhysicalAncilla.lean` route through the owner lemma as of
  2026-09-23.  The three private constants naming $1/\sqrt 2$ and the
  general-`d` `sourceSqrt` cancellations of
  `TNLean/MPS/Examples/Shift/ShiftSourceFactors.lean` are retained: they have
  different carriers or fixed associativity shapes and are consumed as rewrite
  rules in their own spellings.  The two pass-throughs
  `sourceSqrt_mul_inv`/`sourceSqrt_inv_mul` of that family, plain
  `mul_inv_cancel₀` wrappers outside the owner lemma's shape, were retired on
  2026-09-23.

### Scalar identity matrix positivity and trace
- **Pattern:** proofs repeatedly derived positivity or positive-definiteness of
  `c • (1 : Matrix n n R)` from the corresponding scalar order hypothesis and
  computed its trace by rewriting `Matrix.trace_smul` and `Matrix.trace_one`.
- **Reuse:** the generic lemmas `Matrix.PosSemidef.smul_one`,
  `Matrix.PosDef.smul_one`, and `Matrix.trace_smul_one` in
  `QICLean/Algebra/Hermitian/MatrixScalarIdentity.lean` (QICLean dependency) own these arguments under the
  weakest assumptions used by the underlying Mathlib results.
- **Result:** the repeated proofs in `Theorem49RepeatedCopyCounterexample.lean`,
  `AKLTStringOrder.lean`, `Cluster.lean`, and
  `ShiftPaperSourceFactors.lean` now use the shared matrix API.

---

### Orthogonal-resolution multiplication table — promoted
- **Pattern:** split equality of two indices; use idempotence in the equal
  case and `orthogonalProjection_mul_eq_zero_of_sum_eq_one` otherwise.
- **Seen:** three occurrences in `stepOrbitProjection_mul_original`,
  `hasEigenvalue_adjoint_compressed_stepOrbit`, and the private
  `exists_root_of_orbit_phase`, in `StepOrbitSectors.lean`,
  `BlockingEigenvalues.lean`, and `OrbitUnitary.lean` under
  `TNLean/MPS/Periodic/` (2026-09-30).
- **Abstraction:** `orthogonalProjection_mul_eq_ite_of_sum_eq_one` in
  `QICLean/Algebra/Hermitian/OrthogonalProjection.lean` (QICLean dependency) gives the full multiplication
  table. All three consumers use it; no custom tactic is needed.

### finite-volume continuity from the local interaction — promoted
- **Pattern:** express a translated parent term as the finite average of
  restriction–interaction–adjoint products, prove each product continuous,
  and sum the terms over the chain.
- **Seen:** the injective-family and direct-sum-family continuity theorems in
  `MPS/ParentHamiltonian/BoundaryMap/GroundSpaceMapContinuity.lean` and
  `MPS/ParentHamiltonian/BlockGroundSpace/BlockGroundSpaceMapContinuity.lean` (2026-10-02).
- **Abstraction:** `continuous_parentInteractionES_family_of_groundProjection`,
  `continuous_localTermES_family_of_groundProjection`,
  `continuous_openParentHamiltonianES_family_of_groundProjection`, and
  `continuous_parentHamiltonianES_family_of_groundProjection` take
  continuity of the local ground-space projection as their analytic input.
- **Notes:** both tensor-family arguments use the same finite-volume proof;
  the injectivity and simultaneous-word-span conditions are confined to
  the construction of the local projector.

### contracting a two-site bond penalty — promoted
- **Pattern:** reindex the two-site configuration sum by `twoSiteBondEquiv`,
  contract the two exterior identity factors, and evaluate the remaining
  middle-register sum.
- **Seen:** three contractions across `BondProductEndpointGroundSpace.lean`,
  `FixedPointParentIdentification.lean`, and `WeightedMatrixUnitParent.lean`,
  under `TNLean/MPS/Symmetry/`.
- **Abstraction:** `twoSiteBondInteraction_mulVec_apply` gives the coefficient
  formula for an arbitrary two-site vector. Its separable specialization
  `twoSiteBondInteraction_mulVec_separable` and the unit-vector consequence
  `twoSiteBondPenalty_mulVec_separable` are in `TwoSiteBondContraction.lean`.
- **Refactoring:** both earlier contractions and the weighted contraction
  use these lemmas. The two earlier files lose 33 lines in total, while the
  shared module contributes 87 lines, including documentation and four
  declarations: net +54 lines. The exterior-index reduction now occurs once.
- **Notes:** the existing boundary-coefficient formulas remain local; the
  arbitrary-vector formula also handles the complementary projection without
  assuming separable coefficients.

### canonical-parent comparison with a normalized bond interaction — promoted

- **Pattern:** compare positive two-site projections, identify the bond
  Hamiltonian's periodic ground line with the tensor's periodic vector,
  and apply affine interpolation with common zero modes and endpoint symmetry.
- **Seen:** the weighted comparison in `MPS/Symmetry/SPTClassification/WeightedMatrixUnitParentPath.lean`
  and the two embedded endpoint comparisons in `MPS/Symmetry/SPTClassification/EmbeddedFixedPointParent.lean`.
- **Abstraction:** `normalizedBondCanonicalParentComparisonPath`, with the
  periodic-vector comparison in
  `ker_hamiltonian_translationInvariant_normalizedBondInteraction_le_parent_of_mpv_eq`
  and the local comparison in
  `twoSiteBondInteraction_le_parentInteraction_of_groundSpaceMap`.
- **Notes:** the three constructors share the spectral and symmetry proof.
  Bond dimension may differ from the dimension of the normalized bond.
  No injectivity assumption is used in the comparison itself.

### gauge covariance along the polar deformation — promoted

- **Pattern:** regard a unitary bond matrix as an invertible matrix and
  apply the preserved polar covariance letter by letter.
- **Seen:** the parent-symmetry proof in `MPS/Symmetry/GappedPath/PolarDeformation.lean`
  and the path constructors in `MPS/Symmetry/GappedPath/PolarDeformation.lean`
  and `MPS/Symmetry/GappedPath/EmbeddedInjectiveGappedPath.lean`.
- **Abstraction:** `gaugeEquiv_polarDeformation_of_unitary_covariance`
  in `MPS/Symmetry/GappedPath/PolarDeformation.lean`.
- **Notes:** the same virtual matrix implements the covariance at every
  parameter. All three uses now share the conversion to gauge equivalence.

### boundary spaces under rectangular physical maps — promoted

- **Pattern:** expand the rotated letters, collect the product of their
  physical coefficients, and identify the boundary space as the range
  of the tensor power composed with the original boundary map.
- **Seen:** the three square-map boundary identities in
  `MPS/ParentHamiltonian/ParentInteraction/PhysicalDeformation.lean` and their rectangular
  counterparts in `MPS/ParentHamiltonian/ParentInteraction/PhysicalEmbedding.lean`.
- **Abstraction:** `groundSpaceMap_rotatePhysical_rectangular`,
  `groundSpace_rotatePhysical_rectangular`, and
  `groundSpaceES_rotatePhysical_rectangular`.
- **Notes:** the square-map statements now use these shared results.
  Neither invertibility nor injectivity is required for boundary transport.
  Isometric projection transport additionally uses
  `LinearIsometry.starProjection_map_eq_comp_adjoint`.

### adjoint transfer along a stationary support — promoted

- **Pattern:** stationary support invariance makes expansion of a compressed
  matrix intertwine the two adjoint transfer maps.
- **Helper:** `MPSTensor.adjointMap_compression_lift` in
  `TNLean/MPS/Symmetry/ContinuousFamily/StationarySupportedDensityPhaseInvariance.lean`.
- **Call sites:** normalized stationary uniqueness in that module, and
  adjoint eigenvector lifting in
  `TNLean/MPS/Symmetry/ContinuousFamily/StationarySupportPreparation.lean` (2026-10-03).
- **Decision:** expose the existing mathematical identity and remove its
  duplicate proof. No new tactic or additional hypothesis is needed.

### normalized adjoint fixed-matrix uniqueness — promoted

- **Pattern:** trace-adjoint duality identifies a one-dimensional adjoint fixed space;
  a trace-one fixed matrix spans it, and traces determine the scalar of any other
  trace-one fixed matrix.
- **Helper:** `MPSTensor.normalized_adjoint_fixed_unique_of_transfer_fixed_finrank_one`
  in `MPS/Symmetry/ContinuousFamily/StationarySupportLimitIdentification.lean`.
- **Call sites:** stationary-support identification in that module and the convergent
  sequence argument in `MPS/Symmetry/ContinuousFamily/CompactSupportedSequenceClass.lean` (2026-10-03).
- **Decision:** expose the existing proof unchanged and reuse it. Positivity of the
  comparison matrix is not needed.

### Operator norm in orthonormal coordinates — promoted (2026-10-08)

- **Pattern:** Pass between a continuous linear map and its matrix in arbitrary
  finite orthonormal input and output bases without changing operator norm.
- **Helper:** `ContinuousLinearMap.norm_toMatrix_orthonormal` in
  `QICLean/Analysis/Norm/KroneckerOperatorNorm.lean` (QICLean dependency).
  The proof uses Mathlib's norm invariance under composition with linear
  isometric equivalences and its Euclidean matrix norm identification.
- **Call sites:** `Word.norm_preparedMatrix_le_one` in
  `PEPS/Approximation/PartyCircuit/PreparedMatrixNorm.lean`,
  `Word.norm_freeSourceMatrix_le_one` in
  `PEPS/Approximation/PartyCircuit/SourceBlockMatrix.lean`, and
  `Word.norm_physicalOutputMatrix_le_one` in
  `PEPS/Approximation/ExteriorSourceContraction.lean`.
- **Decision:** The exterior-word estimate is the third independent application.
  The two earlier coordinate-vector arguments use this equality, and the
  private free-source coordinate-norm helper is deleted. All public statements
  remain unchanged. The general lemma permits rectangular matrices and empty bases.

### reordering words of a party layout — promoted

- **Pattern:** a word of exchanges of tensor factors, built by recursion or
  composition, gets a lemma that it is allowed, uses any given parties and has
  no pair source, followed by three one-line projections.
- **Helper:** the predicate `PartyCircuit.Word.IsReordering` with the simp lemmas
  `isReordering_id`, `isReordering_swap`, `isReordering_comp_iff`,
  `isReordering_frame_iff`, `isReordering_frameList_iff` and the projections
  `IsReordering.isAllowed`, `IsReordering.usesOnly` and
  `IsReordering.sourceCount_eq`, in
  `TNLean/Lattice/PartyCircuit/SiteRegisters.lean`.
- **Call sites:** `SiteRegisters.lean`, `Lattice/Sheet/Reordering.lean`,
  `Lattice/Sheet/Registers.lean`, `Lattice/Sheet/TwoRegisters.lean`,
  `RegisterReordering.lean`, `TwoSheetRegisters.lean` and
  `FrameBoundedChanges.lean` (2026-10-09). A composite of reorderings closes
  by `simp [w]`; a word with local maps passes the projections to `simp` as
  conditional rewrites.
- **Notes:** when a recursive word's type differs from the type of its
  unfolding only up to definitions such as `siteRegs`, `simp` cannot match
  `isReordering_comp_iff`; apply `IsReordering.comp` as a term instead.

## Candidates

### Transporting three decoded Gram-factor bounds — candidate (2026-11-04)

- **Pattern:** After identifying decoded rational matrices with the rounded
  density and two auxiliary Gram factors, rewrite the three identities and
  discharge their entrywise approximation bounds componentwise.
- **Seen:** Three occurrences in
  `MPS/AreaLaw/GroundStateAlgorithm/BoundarySDP/ApproximateCertificates.lean` near the explicit,
  uniform, and accepted-certificate constructions (scanner output,
  2026-11-04).
- **Abstraction:** A mathematical helper packaging the three transported
  entrywise bounds is preferable if the pattern appears in a second file.
- **Notes:** All current occurrences are local to one module, so this remains
  below the project promotion threshold.

### Entrywise proof that a matrix is diagonal — candidate (2026-11-04)

- **Pattern:** `ext x y`, `by_cases hxy : x = y`, `· subst y`, then a diagonal
  computation and an off-diagonal vanishing argument.
- **Seen:** 13 sites in 7 files by the 2026-11-04 scan, after the five sites of four
  `Circuit/` modules moved to QICLean, as `x y` with `hxy`
  (`MPS/Examples/IdentityPlusZString/FourCycleEntropy.lean` four times,
  `MPS/FundamentalTheorem/PhysicalSupport/PhysicalSupportProductTransport.lean`,
  `MPS/Examples/Shift/ShiftSourceFactors.lean`) and as `σ τ` with `hστ`
  (`MPS/Examples/IdentityPlusZString/Literal.lean` twice,
  `MPS/Examples/MPDOCounterexamples/CaseIIAbsorptionCounterexample.lean`, `MPS/Operator/Periodic/FirstSite.lean`,
  `MPS/Examples/MPDOCounterexamples/KatoDeformedRFPObstruction.lean`,
  `MPS/Examples/MPDOCounterexamples/ThermodynamicLimitCounterexample.lean`,
  `MPS/MPDO/TopologicalForm/TopologicalGibbsHamiltonian.lean` twice).
- **Abstraction:** most goals have the form `M = Matrix.diagonal f` or compare
  two matrices that are both diagonal. A lemma
  `Matrix.eq_diagonal_of_apply (hd : ∀ x, M x x = f x)
  (ho : ∀ x y, x ≠ y → M x y = 0) : M = diagonal f` would replace the three
  lines and the two bullets by two named obligations. Mathlib has
  `Matrix.diagonal_eq_diagonal_iff` for two diagonal matrices but no
  entrywise characterization of equality with a diagonal matrix.
- **Notes:** the diagonal and off-diagonal computations differ at every site,
  so only the case split is shared. Promotion needs the lemma and a rewrite of
  the 18 sites; it is below the weight of the sum-congruence sweep above.

### Equality of indicator propositions through `propext` — candidate (2026-11-04)

- **Pattern:** `congr 1`, `apply propext`, `constructor`, then two
  implications proved by hand.
- **Seen:** 8 sites in 6 files (`Circuit/Channel/PortMatching.lean`, since deleted,
  `MPS/AreaLaw/ViableSet/Basic.lean`, `PEPS/Approximation/Frames/RankOneBlocks.lean`,
  `PEPS/FundamentalTheorem/Injective/EdgeMiddleKernelDescent.lean` twice,
  `PEPS/Injectivity/Region/RegionKernelDescent.lean` twice,
  `PEPS/Injectivity/Regular/RegularBoundaryLocalAlgebra.lean`).
- **Abstraction:** the goals are `(if P then a else b) = (if Q then a else b)`
  or a set-builder equality, where `P` and `Q` differ by a transported
  coordinate. `if_congr`, `Set.ext` or `congr 1; exact propext ⟨_, _⟩` state the
  same thing in one line; no new tactic is proposed.
- **Notes:** the two implications carry the mathematical content and are not
  shared between sites.

### Identity bond cast of a trivial fusion datum — rejected (2026-11-04)

- **Pattern:** `rw [GroupFamily.castMat_eq_finCongr]`,
  `exact finCongr_toMatrix_eq_one _`, then
  `rw [GroupFamily.FusionData.rightV, hc]`.
- **Seen:** 8 sites in 2 files (`MPS/Examples/Z3/Z3AnomalyClass.lean`
  twice, `MPS/MPDO/CZX/CZXPermutedBlocks.lean` six times), each proving
  `family.castMat e = 1` for an equation `e` between group elements whose bond
  dimensions reduce to the same numeral.
- **Reason:** a lemma `castMat e = 1` cannot be stated without the cast, since
  the matrix has type `Matrix (Fin (bondDim b)) (Fin (bondDim a)) ℂ` and `1`
  needs `a` and `b` to have definitionally equal bond dimensions. The two
  rewrites are the minimal spelling of that definitional check.

### Generic closing sequences — rejected (2026-11-04)

- **Pattern:** `congr 1` / `push_cast` / `ring` (14 sites), `cases h` /
  `cases h'` / `rfl` and `cases ha` / `cases hb` / `rfl` for cast lemmas
  (19 sites in `Lattice/PartyCircuit/`), and `ext x` / `constructor` /
  `· intro hx` for set extensionality (10 sites).
- **Reason:** each is a sequence of standard tactics with no shared
  mathematical content and no shorter spelling (`subst h h'; rfl` saves one
  line per cast lemma and is left to the owners of those files). Recorded so
  the scanner's top entries are not re-proposed; `apply Units.ext` /
  `push_cast` / `field_simp` is already in the rejected section.
### Supplied standard-form source-cut contraction — candidate (2026-10-29)

- **Pattern:** Preserve the external physical coordinates by Kronecker deltas,
  expand the actual supplied half factors, and reorder the virtual sum once
  to identify the middle gate.
- **Seen:** `MPS/MPU/StandardForm/TwoSiteStandardFormSourceCuts.lean`, both cut
  factorizations and both four-spin gate contractions.
- **Abstraction:** Existing `Finset.sum_congr₂` handles consecutive two-index
  descents. The cut identities are the reusable mathematical statements;
  no new contraction tactic or parallel source-factor predicate is needed.
- **Notes:** The sum over the virtual bond is consumed only by the actual
  `v_apply` relation. No gauge or symmetry premise enters these identities.
  The canonical construction now derives both coarse normalizations by
  Kronecker products and actual cut ranks by existing blocking saturation.
  Full row rank gives right inverses through Mathlib's matrix surjectivity
  theorem; no duplicate inverse-construction tactic is introduced.

### Exact small indices from their defining sets — candidate (2026-10-29)

- **Pattern:** supply a small admissible positive length, use `Nat.sInf_mem`
  and `Nat.sInf_le`, exclude any smaller positive length, and finish the
  resulting natural-number bounds with `omega`.
- **Seen:** the two concrete index computations `threePauliTensor_qIndex`
  and `threePauliTensor_iIndex` in `MPS/Examples/Wielandt/PauliWielandt.lean`.
- **Abstraction:** the existing Mathlib infimum lemmas already do the main
  work. Two occurrences in one file are below the promotion threshold;
  no specialized index tactic is introduced.

### Completing an orthonormal family by its cardinality — candidate (2026-10-29)

- **Pattern:** Use
  `hv.linearIndependent.span_eq_top_of_card_eq_finrank' hcard`, then
  `OrthonormalBasis.mk hv hspan.ge`, to turn an orthonormal family with as
  many vectors as the dimension into an orthonormal basis.
- **Seen:** The zero and successor cases of
  `LinearIsometry.exists_paired_orthonormalBasis` in
  `QICLean/Analysis/Isometry/OrthogonalComplexStructure.lean`.
- **Abstraction:** Mathlib already supplies both mathematical steps. Two
  occurrences in one proof do not justify a local wrapper or tactic.
- **Notes:** The empty-index form of the spanning lemma handles dimension
  zero without assuming a nontrivial space. The successor case combines an
  invariant orthonormal pair with a basis of its orthogonal complement.

### Eliminating a geometric prefactor from a spectral rate — reused Mathlib (2026-10-29)

- **Seen:** `norm_transfer_spectrum_le_of_limitCorrelator_bound` in
  `MPS/CanonicalForm/Correlation/DecayingCorrelations.lean`.
- **Pattern:** An exact eigenvalue correlator `λ^n` and an eventual bound
  `C r^n` imply `|λ| ≤ r`, even when `C` and the starting separation depend
  on the observables.
- **Reuse:** `pow_unbounded_of_one_lt` for the ratio `|λ|/r`, then
  `pow_le_pow_right₀` to shift past the starting separation.
- **Decision:** Reuse the existing Archimedean power lemmas and physical
  eigenvalue-observer construction; no new asymptotic tactic is introduced.

### Identifying the ground energy of two physical conditions — candidate (2026-10-29)

- **Seen:** `ExactMPSGroundPath.exists_uniform_ground_line_spectral_gap` in
  `MPS/Symmetry/GroundPath/ExactGroundPathGaussianFilter.lean`.
- **Pattern:** The path gap and the exact ground-line condition each supply
  a least spectral value. Apply each minimality inequality to the other's
  spectral witness, identify the energies by antisymmetry, and transport the
  spectral dichotomy to the actual MPS ground line.
- **Decision:** One use. Keep the mathematical extraction in its named helper
  and reuse the existing Gaussian spectral and ground-space estimates; no
  new tactic or duplicate eigenbasis calculation is needed.

### Robustness assembly with a sharper cutoff — resolved (2026-10-30)

- **Seen:** `MPS/AreaLaw/ChebyshevAGSP/Robustness.lean`, `NormalizedChain.lean`,
  and `InverseGapRobustness.lean`.
- **Pattern:** Build the minimizing ground vector from an absolute excited-energy
  lower bound, combine its gap with the projected residual and tail, and reconstruct
  the normalized regional sums from the two removed bonds.
- **Decision:** Extracted as cutoff-independent lemmas shared by both cutoffs:
  `exists_ground_gap_twoSidedEnergyTruncation_of_orthogonal` (ground vector and gap
  from the orthogonal energy bound), `robust_ground_of_clipped_ground_gap` (residual,
  tail and phase assembly, with the now public `phase_budget_le_exp`), and
  `exists_normalizedCutBlock_eq_sum_sub` (regional sums away from the removed bonds).
  A fourth extraction, `posSemidef_gap_twoSidedEnergyTruncation_of_quadratic` in
  `NormalizedChain.lean`, turns the quadratic gap bound of the clipping into the
  operator gap inequality for both normalized-chain theorems.
  Each cutoff proves only its orthogonal energy bound. No new tactic is needed.

### Boundary operator norm from its positive cap — promoted (2026-10-30)

- **Seen:** `MPS/AreaLaw/ChebyshevAGSP/HighEnergyMass.lean`, `ProjectionEnergy.lean`,
  and `InverseGapRobustness.lean`; the targeted pattern scan reports three uses.
- **Pattern:** Convert `0 ≤ A ≤ 2I` to `‖A‖ ≤ 2` with
  `CStarAlgebra.norm_le_iff_le_algebraMap` and the scalar-matrix identity.
- **Abstraction:** `Matrix.PosSemidef.norm_le_of_le_smul_one`
  (`0 ≤ A ≤ c • 1 → ‖A‖ ≤ c`) in `HighEnergyMass.lean`; the three call
  sites now apply it. No tactic or alternate operator norm is introduced.

### Constancy of a continuous trace sign — candidate (2026-10-29)

- **Pattern:** A finite matrix-product/trace expression is continuous by
  `Continuous.matrix_mul`, `Continuous.matrix_kronecker` and
  `Continuous.matrix_trace`. A local identity puts its value in `{1,-1}`.
- **Seen:** `MPS/MPU/Symmetry/TimeReversal/TimeReversalSignIntrinsic.lean`,
  `intrinsicTimeReversalSign_eq_on_path`.
- **Abstraction:** Mathlib's
  `IsPreconnected.eq_one_or_eq_neg_one_of_sq_eq` already supplies the
  topological step; no local connectedness tactic or parallel sign predicate
  is needed.
- **Notes:** Continuity of all gate, source-factor and sign witnesses is unnecessary.
  The trace equals an intrinsic polynomial in the actual tensor, so only
  tensor continuity and pointwise local certificates are used.

### Diagonal hard-truncation spectral values — candidate (2026-10-29)

- **Pattern:** Rewrite a diagonal Hamiltonian's functional calculus with
  `Matrix.cfc_diagonal` and finite-range continuity, then evaluate a basis state.
- **Seen:** `MPS/Examples/HardTruncationCutoff.lean`, for the actual clipping
  and its closed low-energy projection.
- **Decision:** Existing diagonal functional calculus suffices; no new tactic.

### Canonical matrix spectral spans after reindexing — candidate (2026-10-29)

- **Pattern:** Unfold the actual matrix eigenbasis/eigenvalue reindexing and
  identify the two spectral spans by image inclusions.
- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/Truncation/HardTruncationResidual.lean`, both actual residuals.
- **Decision:** One private span identity suffices. The basis application uses
  `OrthonormalBasis.reindex_apply`, rather than definitional equality.

### Recovering letters by an identity contraction — candidate (2026-10-29)

- **Seen:** `isInjective_uncleTensor_of_isInjective_perturbation` in
  `MPS/ParentHamiltonian/Uncle/UncleInjectivity.lean`.
- **Pattern:** Full one-site span gives coefficients of the identity.
  Contracting one physical leg of a bilinear two-site family with those
  coefficients recovers every one-site letter, so its span is full too.
- **Reuse:** `Submodule.mem_span_range_iff_exists_fun`, block-matrix
  injectivity and finite-sum scalar/matrix distribution.
- **Decision:** Use one full-identity contraction in place of four separate
  block witnesses. One occurrence does not justify a new tactic.

### Counting nearest-neighbour bonds that meet a region — candidate (2026-10-28)

- **Pattern:** Bound the number of nearest-neighbour bonds meeting a finite
  region by a linear function of its size: either inject the meeting bonds
  into a `Fin` of the target size by an affine relabelling such as
  `i ↦ i.val + m + 1 - c`, closing the bounds with `omega`, or cover them by
  the region and its translate and count the union.
- **Seen:** QICLean's `ManyBody/Hamiltonian/Chain/ConsecutiveRegions.lean`
  (`card_bonds_meeting_enlarged_interval_le`, clipped linear intervals, by
  injection). The ring occurrence (`card_bonds_meeting_le` in
  `MPS/Preparation/FiniteRingLiebRobinson.lean`) was deleted when that estimate
  became a corollary of the graph bound; its site budget now counts the two bonds
  `{x, x - 1}` meeting one site. One occurrence remains.
- **Abstraction:** A shared counting lemma in `TNLean/Algebra/`, stated for
  bonds `{i, i + 1}` meeting a finite set of sites, from which both the
  clipped-interval and ring bounds follow.
- **Notes:** Below the rule-of-three threshold.

### Local residuals over a bounded assignment fibre — candidate (2026-10-28)

- **Pattern:** centre a sum of local terms, pass its action through the sum,
  and apply a norm bound using the actual number of assigned centres.
- **Seen:** `residual_periodicCoarseOperator_le` in `PeriodicCoarsening.lean`
  and `residual_roundedPeriodicOperator_le` in `RoundedPeriodicCoarsening.lean`.
- **Abstraction:** both already use `norm_edgePartition_le_of_fibre_card`;
  a residual version of that lemma would remove the remaining three-line
  passage through centring and matrix action if another application appears.

### Simultaneous regional factors for a supported family — candidate (2026-10-26)

- **Pattern:** Classify each ordinary term into one of three regions, choose
  its single-region factor and put zero in the other two positions. Choose
  these factors over the entire finite family at once.
- **Seen:** `MPS/AreaLaw/Chain/TwoCutEdgeSupports.lean` and
  `MPS/AreaLaw/Chain/TwoCutEdgeSupports.lean`.
- **Abstraction:** Both use the existing three regional factor lemmas and
  `choose`; there are two occurrences across two files.
- **Notes:** The latter family has three independently supplied bulk terms.
  A third occurrence would justify separating this common finite-family
  argument from its geometric support classification.

### Uniform bounds for sums of natural powers — candidate (2026-10-26)

- **Pattern:** Bound each term by monotonicity of natural powers, then replace
  a finite sum by its cardinality times that bound.
- **Seen:** The degree sum in `QICLean/Algebra/Combinatorics/TwoWindowCounts.lean` and the iterated
  sum in `QICLean/Algebra/Combinatorics/TwoWindowCounts.lean`.
- **Abstraction:** Existing Mathlib lemmas suffice: `Finset.sum_le_sum`,
  `Finset.sum_le_card_nsmul` and `Finset.sum_const`.
- **Notes:** Two arguments across two files; no new tactic is needed. The
  degree sum and the three nested ranges have different cardinality factors.

### Splitting a chain Hamiltonian at one cut — candidate (2026-10-26)

- **Pattern:** From `H = HL + HR + K` with `HL` supported on `leftBlock L k`, `HR` on its
  complement, `0 ≤ K ≤ 1` and `H ≥ E₀`, pass to the cut coordinates with
  `cutOperator_eq_kronecker_one` and `cutOperator_eq_one_kronecker`, obtain
  `cutOperator H = A ⊗ₖ 1 + 1 ⊗ₖ A' + cutOperator K`, and derive
  `(1 - cutOperator K).PosSemidef` and `(cutOperator H - E₀ • 1).PosSemidef`.
- **Seen:** 2 occurrences in 2 files: `TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/ConstantRankCut.lean`
  (energy of a trimmed low-energy state) and `TNLean/MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/Gluing.lean`
  (`exists_trimmed_witness_chain`).
- **Abstraction:** proposed: one lemma returning `A`, `A'`, the Kronecker split and the two
  positivity facts from the six hypotheses on `H`, `HL`, `HR`, `K` and `E₀`.
- **Notes:** about 25 lines per occurrence. Promote when a third consumer at a cut of the chain
  lands (the later steps of the same source argument are the expected one).

### Regional expectation compared with a supported approximant — candidate (2026-10-21)

- **Pattern:** For a contractive regional expectation fixing a supported approximant, rewrite the projection error as the difference between the approximation error and its expectation.
- **Defined in:** QICLean `ManyBody/Sites/RegionExpectation.lean`, `ManyBody.norm_sub_regionExpectation_le_two_mul_norm_sub`.
- **Use when:** An approximant is supported on the output region; the error of projecting the original operator is at most twice its distance to that approximant.
- **Refactored occurrences:** The chain relative-generator proof and the finite-domain relative-generator proof use this same inequality. The finite-family bounds use the existing `map_sum` and `norm_sum_le` lemmas.
- **Notes:** No state, Hermiticity or nonempty-region assumption is required.
- **Status:** Two occurrences in two files; the shared lemma is kept, and the entry is promoted when a third consumer lands.

### Infimum over walk lengths under graph maps — candidate (2026-10-21)

- **Pattern:** Rewrite extended graph distance as the infimum of walk lengths,
  bound the target distance for each source walk, and preserve the length by
  mapping or inducing that walk.
- **Seen:** `SimpleGraph.Hom.edist_le` maps walks;
  `SimpleGraph.ConnectedComponent.edist_eq` induces ambient walks after
  proving that their support remains in the component. The isomorphism
  theorem applies the homomorphism result twice.
- **Existing lemmas:** Public Mathlib `Walk.length_map`, `Walk.induce` and
  `Walk.map_induce` supply the transport identities. The component argument
  uses public `Walk.takeUntil`, not the private component-walk construction.
- **Notes:** These are two related comparisons in one module, below the
  promotion threshold. The mathematical transport theorems should be reused;
  no additional tactic or abstraction is proposed. Both comparisons are in
  `QICLean/Algebra/Combinatorics/GraphDistanceTransport.lean` (QICLean dependency).

### Passing from a natural localization radius to a real radius — resolved (2026-11-17)

- **Pattern:** Use the floor inequality to bound
  `exp (a - (⌊ℓ⌋₊ : ℝ) / 2)` by `exp (1 / 2) * exp (a - ℓ / 2)`;
  combine this factor with the coefficient of the natural-radius estimate.
- **Seen:** The chain localization theorem, now in QICLean's
  `ManyBody/Dynamics/GraphLocalization.lean`,
  and the domain localization theorem formerly in
  `MPS/AreaLaw/DomainLiebRobinson.lean`.
- **Existing lemmas:** `Nat.lt_floor_add_one`, `Nat.floor_lt`,
  `Real.exp_le_exp` and `Real.exp_add`.
- **Notes:** Both occurrences now go through the one graph localization
  theorem `ManyBody.norm_heisenberg_sub_regionExpectation_graphNeighborhood_le_of_sphere_le_two`
  in QICLean's `ManyBody/Dynamics/GraphLocalization.lean`, so the rounding step occurs once. A new
  occurrence elsewhere would warrant extracting the scalar inequality.

### Restricting an operator Schmidt decomposition at a fixed configuration — candidate (2026-10-23)

- **Pattern:** Choose an actual configuration in the region carrying an identity
  factor, restrict each outside matrix to that configuration, and retain the
  same number of summands in the operator Schmidt decomposition.
- **Seen:** The left-factor argument in
  `TNLean/Lattice/Sheet/LeftSupportedSchmidtRank.lean` and the right-factor
  argument in `TNLean/Lattice/Sheet/SupportedSchmidtRank.lean` (PR #10029).
- **Abstraction (proposed):** If another use appears, first seek a lemma saying
  that restriction by separate coordinate maps preserves a product
  decomposition with the same number of summands.
- **Notes:** The left and right arguments use different cuts. Both treat empty
  global configuration spaces separately; no identity factor is cancelled.

### Mass of a cut beyond its leading eigenvalues — candidate
- **Pattern:**
  ```lean
  1 - (Entropy.regionState_isHermitian (n := fun _ : Fin L ↦ q) (leftBlock L k)
    ψ).kyFanNorm n
  ```
- **Seen:** 5 occurrences (2026-10-22), in statements and proofs of
  `TNLean/MPS/Tensor/VaryingBond/SequentialTruncation.lean` and
  `TNLean/MPS/AreaLaw/ProjectorFactorization/SchmidtTail/SchmidtTailMPS.lean`.
- **Abstraction:** proposed definition of the mass of the left marginal at the
  cut `k` beyond its `n` largest eigenvalues, with a lemma rewriting it as the
  sum of the trailing eigenvalues.
- **Notes:** a term pattern rather than a tactic; promote together with the next
  statement that uses it, so the definition lands with its rewriting lemma.

### Reflected sum over the internal cuts of a sequential truncation — candidate
- **Pattern:**
  ```lean
  rw [Finset.sum_Ico_eq_sum_range]
  conv_lhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_   -- or `Finset.sum_le_sum`
  have hi' : i < L - 1 := Finset.mem_range.mp hi
  rw [show L - 1 - (L - 1 - 1 - i) = 1 + i by omega, hmass]
  ```
- **Seen:** 2 occurrences (2026-10-22): `TNLean/MPS/Tensor/VaryingBond/SequentialTruncation.lean`,
  in `sequentialTruncation_prefix_rank_error` and
  `norm_sequentialTruncation_leadingEigenprojection_sub_sq_le`.
- **Abstraction:** proposed lemma rewriting `∑ i ∈ range (L - 1), f (L - 1 - i)` as
  `∑ k ∈ Ico 1 L, f k`, which matches the step order of `sequentialTruncation`.
- **Notes:** promote at the third occurrence.

### A maximal finite support fills its coordinate interval — candidate

The minimum-coordinate image argument occurs twice in `Hamiltonian.lean`, in
`IsChainSupport.card_le` and `IsChainSupport.exists_eq_interval_of_card_eq`. Both map
site labels injectively to natural coordinates and compare with the same closed
interval. The latter additionally uses equality of cardinalities to identify the
whole interval. These are two occurrences in one file, below the promotion threshold;
no additional helper is proposed.

### A marginal tail under an upper bound for its cut budget — candidate

- **Pattern:** apply the finite-family marginal tail theorem to a reduced state,
  then enlarge its denominator using an upper bound for the cut logarithmic budget
  and nonnegativity of the width.
- **Seen:** the general prefix-tail estimate and its consecutive-window version in
  `TNLean/MPS/AreaLaw/Approximation/MPSApproximation.lean`.
- **Abstraction:** the private theorem `surprisalTail_region_le_of_family_budget`
  performs the finite-family estimate and scalar comparison once. The two prefix
  estimates supply their respective interaction families and budget bounds.
- **Notes:** restricting to the nonzero interactions uses
  `Finset.sum_eq_sum_subtype_ne_zero` and preserves the Hamiltonian and its original
  gap. The two occurrences are in one file; no new tactic or global simp rule is
  needed.

### Restricting a cut configuration after adjoining one site — candidate (2026-10-18)

- **Pattern:** The inverse of the one-site extension restricts the configuration
  and evaluates it at the cut site. Its inverse proof separates sites before
  the cut from the cut site and reduces subtype equality to the site value.
- **Seen:** `prefixStepEquiv` and `suffixStepEquiv` in
  `MPS/Tensor/OpenMPS/CutMatrixGrowth.lean`.
- **Abstraction:** Two occurrences in one file do not meet the promotion
  threshold. The coefficient identity itself reuses the existing
  `MPSPreparation.cutCoefficientMatrix_adjacent`; it is not reproved.

### Interval membership in the chain stage assignments — candidate (2026-10-18)

- **Pattern:** Unfold a half-open target interval, separate its endpoint
  inequalities, and use the stage index bounds to establish membership or
  nonmembership before simplifying an owner change.
- **Seen:** Three occurrences each of remainder-target nonmembership,
  block-target membership and right-band-target nonmembership within
  `MPS/AreaLaw/SweepPreparation/ProtocolSweepFrames.lean`.
- **Abstraction:** The existing `mem_interval` and arithmetic tactics suffice
  for these occurrences in one file. If the same inequalities recur in another
  file, first state the common interval assertion as a lemma.
- **Notes:** The repeated list-erasure normalization in
  `MPS/AreaLaw/SweepPreparation/ProtocolSweepPath.lean` already uses one private lemma
  `erase_eq_eraseP_decide`; it adds no global tactic or simp attribute.

### Two-sheet lists in a finite family of bounded changes — candidate (2026-10-18)

- **Pattern:** Before selecting a circuit witness, identify the two consecutive
  sheet lists with the explicit lists used by the one-sheet or two-sheet lift.
  Associate list append while the statement is still a bounded-change
  proposition; then extract the circuit and its bounds.
- **Seen:** The eight cases of
  `OneBand.circuits_of_primitive_information` in
  `TNLean/MPS/AreaLaw/SweepPreparation/BandDissolution.lean`. Five cases use the same
  two-element-list and spectator-list identification in the source and target.
- **Existing tools:** The construction uses `hasSourceBoundedChange_liftOne`,
  `isBoundedChange_liftTwo` and their source-count lemmas. The repeated part is
  only the equality of the ordered sheet lists.
- **Next step:** This occurs in one file. If a second file needs the same list
  identification, first seek a list lemma or a bounded-change transport lemma;
  no new tactic is warranted by the present occurrences alone.

### Nonnegativity of a natural remainder in arithmetic bounds — candidate (2026-10-18)

- **Pattern:** Supply `Nat.zero_le (L % (20 * w))` explicitly to `nlinarith`
  after Euclidean division of the chain length.
- **Seen:** Two occurrences in `MPS/AreaLaw/SweepPreparation/ProtocolSweepGeometry.lean`, in
  `stage_right_margin` and `twenty_mul_stageCount_le`.
- **Abstraction:** The existing `Nat.zero_le` supplies the needed fact. The
  two occurrences in one file do not justify another arithmetic lemma or tactic.

### Product-basis vectors under a map of labels — candidate (2026-10-18)

- **Pattern:** Induct on a register list to identify the product basis vector
  of its mapped labels with the vector whose owner and configuration are
  precomposed with the same map.
- **Seen:** Two occurrences across two files: `auxiliaryRaw_siteVec` in
  `MPS/AreaLaw/SweepPreparation/ProtocolTerminalWord.lean` and `mapped_siteVec_heq` in
  `MPS/AreaLaw/SweepPreparation/ProtocolTerminalReference.lean`.
- **Abstraction:** Both use the existing canonical tensor transport lemmas.
  A third occurrence should prompt a shared label-map identity; the present
  two do not require another abstraction.
- **Notes:** The mapped labels retain their actual owners. This pattern is
  distinct from concatenation, now covered by `siteVec_append`.

### Partial trace under a change of discarded basis — candidate (2026-10-18)

- **Pattern:** Apply `OrthonormalBasis.tensorProduct_rankOne_basisChange` with
  the physical basis fixed, then
  `Matrix.partialTraceRight_kronecker_conj_of_right_isometry`; the matrix of
  the physical basis against itself is the identity.
- **Seen:** Two occurrences across two files: the private
  `partialTrace_mixed_private_basis_eq` in
  `TNLean/PEPS/Approximation/SelectedPhysicalPrivateTrace.lean` and
  `physicalDensity_terminalRegrouping` in
  `TNLean/MPS/AreaLaw/SweepPreparation/ProtocolTerminalCoordinates.lean`.
- **Abstraction:** The existing basis-change and partial-trace theorems suffice
  for the present proofs. If a third occurrence needs this exact identity,
  consider moving the mixed-vector statement to QICLean.
- **Notes:** Both proofs compare the actual orthonormal bases. They do not
  identify distinct bases by equality or add a normalization assumption.
  Two occurrences are below the promotion threshold; no new public theorem,
  tactic or simp attribute is introduced.

### Symmetric two-index uniqueness reduced to `i < j` — candidate (2026-10-21)

- **Pattern:**

  ```lean
  wlog hij : i < j generalizing i j
  · rcases lt_trichotomy i j with h | h | h
    · exact this hi hj h
    · exact h
    · exact (this hj hi h).symm
  ```

- **Seen:** 2 occurrences
  (`TNLean/PEPS/AreaLaw/Polygons/Squares/NestedPatches.lean:141`,
  `TNLean/PEPS/AreaLaw/Polygons/Squares/RangeNestedPatches.lean:179`).
- **Abstraction:** proposed lemma deriving `i = j` for a symmetric property of
  two indices in a linear order from the case `i < j` leading to a
  contradiction.
- **Notes:** both uses show that at most one selected square splits a support.

### Coordinate distance from an ordered diameter bound — candidate (2026-10-18)

- **Pattern:** Use the two ordered support inequalities, unfold `Nat.dist`,
  and apply `omega` to bound the coordinate distance by the interaction range.
- **Seen:** Two former occurrences: `chainSupport_edist_le` in the chain
  Lieb–Robinson module (now `ManyBody.ChainSupport.edist_le` in QICLean) and the common
  local margin argument of the former chain reset-support lemma (deleted in favour of
  `ManyBody.reset_graphNeighborhood_disjoint_cores`).
- **Abstraction:** Consider a minimal `IsChainSupport` distance lemma if a
  third consumer appears; no additional helper is needed at two occurrences.
- **Notes:** The geometric reset argument uses one local margin proof for both
  crossing witnesses. A boundary-endpoint summary can lose an extra site and
  does not replace the direct diameter estimate.

### Conjugation by a contraction — candidate (2026-10-18)

- **Pattern:** Bound `‖F * A * Fᴴ‖` by a supplied bound on `‖A‖`, using
  `‖F‖ ≤ 1`, invariance of the norm under adjoints, and two applications
  of `norm_mul_le_of_le`.
- **Seen:** Two chain occurrences: the common local argument in
  `ManyBody.ChainInteraction.partialSwap_term_difference_spec` in
  QICLean's `ManyBody/Hamiltonian/Chain/Doubled.lean`, and the norm field of the former chain
  swapped doubled interaction, now `ManyBody.Interaction.norm_conj_term`.
- **Abstraction:** The standard norm inequalities suffice for these short
  arguments; no new lemma or tactic is introduced at two occurrences.
- **Notes:** Contraction is enough for the local norm estimate; spectral
  transport uses the actual unitarity of the same swap.

### Coordinate changes in projector-gap inequalities — candidate (2026-10-18)

- **Pattern:** Transport a positive projector defect along a configuration
  bijection and identify the resulting scalar, identity and rank-one terms.
- **Seen:** The complete gap passages in the companion library's
  `Analysis/GaussianFilter/PhysicalBuffer.lean`, `PEPS/Approximation/DoubledHamiltonian/ResetUnitary.lean`
  and QICLean's `ManyBody/Hamiltonian/Chain/Doubled.lean`. A related rank-one-only
  calculation occurs in the companion `Analysis/ReplicaLowDefectCoordinateCovariance.lean`.
- **Abstraction:** Positivity already uses `Matrix.PosSemidef.submatrix`.
  The new chain proof uses the existing `Matrix.reindexAlgEquiv` with
  `map_sub`, `map_smul` and `map_one` to normalize the whole defect; the
  rank-one equality is then definitional. It adds no entrywise proof.
- **Notes:** Two complete legacy gap arguments still normalize entries
  directly. They, together with the related covariance calculation, should
  use algebraic reindexing when those companion and regional modules are
  next revised. No new spectral theorem or tactic is required.

### Reversal of time in graph commutator bounds — candidate (2026-10-17)

- **Pattern:** Apply the nonnegative-time estimate to the interaction family
  `fun k ↦ -h k` at time `-t`, preserve its Hermiticity, supports and norm
  budget, and rewrite with `heisenbergCommutatorNorm_neg_time`.
- **Seen:** Three occurrences in `QICLean/ManyBody/Dynamics/GraphPropagation.lean`,
  in `heisenbergCommutatorNorm_le_graphDistance`,
  `heisenbergCommutatorNorm_le_graphDistance_finset`,
  and `heisenbergCommutatorNorm_le_graphDistance_finsets_numeric`
  (updated 2026-10-25).
- **Abstraction:** The common identity is already the public lemma
  `heisenbergCommutatorNorm_neg_time`. The applications have different
  support and distance hypotheses. Keep their short arguments explicit until
  the pattern occurs in a second file and meets the promotion threshold.

### Dyadic padding bounds — candidate (2026-10-16)

- **Pattern:** Combine the lower and strict upper bounds for
  `2 ^ Nat.clog 2 L`, then add positivity of the ceiling logarithm.
- **Seen:** The bounds in `DyadicAnchors.lean` and their former rederivation
  in `le_two_pow_clog_lt` in `DyadicProtocolConsequences.lean`.
- **Abstraction:** Reuse the existing `le_paddedSide` and
  `paddedSide_lt_two_mul`; the public wrapper packages them with `Nat.clog_pos`.
- **Notes:** The duplicate proof is removed by existing-lemma reuse. These
  two locations are below the promotion threshold of three occurrences
  across two files; no new helper, tactic or global attribute is introduced.

### Treated-to-level frame equality — candidate (2026-10-16)

- **Pattern:** Identify true vertices from a guide equality, replace the constant
  treated radius by the equal level radius, transport disjointness, and change
  the reference party map.
- **Seen:** Two occurrences in one file: `levelFrame_eq_treatedFrame_guide`
  and `treatedFrame_completedGuide_eq_levelFrame` in
  `TNLean/PEPS/Approximation/Protocol/DyadicTreatedFrameBoundary.lean`.
- **Abstraction:** The private `treatedFrame_eq_levelFrame_of_guide_eq` takes
  the baseline stage, the output stage, an unmodified guide and its equality
  with the level guide. Both endpoint proofs use it.
- **Notes:** This private, single-file extraction is below the promotion
  threshold of three occurrences across two files. It shares the two proofs
  without a global tactic or attribute; all existing endpoint hypotheses
  and directions are retained.
  Affine perturbation avoidance also reuses `eventually_add_ne`, which uses
  public Mathlib neighborhood lemmas; the similarly named chamber-sampling
  helper is private to its module.

### Treated birth and death preamble — candidate (2026-10-16)

- **Pattern:** the common setup of a treated birth or death: the scales `n`, `t`, the block
  corner, two `treatedFrame_spec` extractions, `homogenize_endpointBlocks`, the readings and
  true-vertex sets, and `BandOperation.treated_frame_facts`.
- **Seen:** `bandBirth_hasFrameChange` and `bandDeath_hasFrameChange`
  (`Approximation/DyadicBandStepChanges.lean`). In parent PR #9505 both proofs use
  `guideFrame_eq_changeOwner`, with separate owner case splits; this PR (#9507)
  consolidates those splits through `guideFrame_eq_changeOwner_of_ne`.
- **Abstraction:** a lemma returning the readings, vertex sets and facts for the surrounding
  guide, if a third occurrence appears.

### Supported terms in rectangle coordinates — candidate (2026-10-15)

- **Pattern:** Transport membership in a supported-operator algebra through the
  site bijection, replace the resulting embedding by matrix reindexing, and
  identify the image support.
- **Seen:** 2 occurrences: `ManyBody.SquareInteraction.exists_nearestNeighbor_terms` in
  `PEPS/Approximation/GroundState/SquareInteractionTerms.lean` and
  `ManyBody.SquareInteraction.exists_swapped_doubled_planeInteraction` in
  `PEPS/Approximation/DoubledHamiltonian/SwappedSquareHamiltonian.lean`; the range-one
  interaction itself is QICLean's `ManyBody.RectangleInteraction.toPlaneInteraction`.
- **Abstraction:** QICLean's `ManyBody.reindex_siteConfigurationEquiv_mem_supportedOperators`
  with `ManyBody.mem_rectangleSupport_iff` performs the transport, and
  `TNLean.PEPS.AreaLaw.siteConfigurationEquiv_rectangleSiteEquiv` rewrites the
  configuration bijection to `rectangleConfigurationEquiv`. At a third
  occurrence, consider a lemma giving the reindexed term's supported-operator
  membership directly.
- **Notes:** The second occurrence also relabels sites and edges. The support
  identity already handles the arbitrary order on the rectangle sites;
  no order-preserving assumption should enter a shared lemma.

### Logarithmic norm derivatives from squared norms — candidate (2026-10-15)

- **Pattern:** Differentiate the squared norm, compose with the real logarithm,
  and divide by two. Positivity of the original norm justifies the logarithm
  and the subsequent cancellation.
- **Seen:** `hasDerivAt_log_regularizedPatchObjective_exp_neg_of_outer_commute`
  and `exists_hasDerivAt_log_regularizedPatchObjective_exp_neg_uniform`, both in
  `PEPS/AreaLaw/RegionalStates/RegionalFilters/RegularizedPatchRadiusDerivative.lean`.
- **Abstraction:** Both occurrences reuse `HasDerivAt.norm_sq` and `HasDerivAt.log`.
  A third occurrence in another file would justify a helper for the logarithmic
  norm derivative of a nonzero complex vector-valued function.
- **Caveat:** The real inner-product instance must agree with the complex space;
  positivity concerns the same vector whose derivative is being computed.

### Applying an ordered matrix derivative to a vector — candidate (2026-10-15)

- **Pattern:** Compose `Matrix.toEuclideanLin.toLinearMap` with
  `LinearMap.applyₗ Ω` to apply a varying matrix to a fixed Euclidean vector.
  Restrict scalars to ℝ and use finite-dimensional continuity for real derivatives.
- **Seen:** `regularizedPatchInsertion` in `PEPS/AreaLaw/RegionalStates/RegionalFilters/RegularizedPatchCoordinate.lean`
  and `hasDerivAt_regularizedPatchOutput_exp_neg` in
  `PEPS/AreaLaw/RegionalStates/RegionalFilters/RegularizedPatchRadiusDerivative.lean`.
- **Abstraction:** The proofs use the existing linear maps. A third occurrence
  would justify a public continuous linear evaluation map for matrices.
- **Caveat:** The ordered product remains noncommutative; differentiate the
  continuous multilinear product and retain the original insertion indices.

### Continuity of an ordered regional filter product — candidate

- **Pattern:** Prove continuity of each identity-extended local matrix power,
  apply finite ordered-product continuity, and compose with evaluation on the
  fixed vector and the norm.
- **Seen:** `continuousOn_regularizedPatchObjective` in
  `PEPS/AreaLaw/RegionalStates/RegionalFilters/RegularizedPatchMinimum.lean` and the joint-continuity step in
  `continuous_regularizedPatchMinimum_exp_neg` in
  `PEPS/AreaLaw/RegionalStates/RegionalFilters/RegularizedPatchMinimumContinuity.lean`.
- **Abstraction:** Both proofs already use Mathlib's `continuousOn_list_prod`
  or `continuous_list_prod`. A third occurrence may justify a shared theorem
  for evaluation of a continuously varying ordered product.
- **Notes:** The second proof varies the positive scalar shift and all feasible
  regional densities together. Continuity in each variable separately would
  not suffice for the compact-minimum argument.

### Removing subsingleton physical coordinates — candidate (2026-10-14)

- **Pattern:** In an inverse configuration map, prove equality at noncarrying
  coordinates using the subsingleton property of their physical alphabet.
- **Seen:** The exterior coordinate in `SelectedPhysicalConfigurations.lean`
  and the complement of the designated owners in `PartyPhysicalCoordinates.lean`,
  both under `PEPS/Approximation/`.
- **Abstraction:** Both cases already use Mathlib's `Subsingleton.elim`.
  The one-owner-per-site theorem supplies the complete dependent configuration
  bijection; no additional closing tactic is proposed.
- **Notes:** Subsingleton physical coordinates retain their scalar tensor
  factors. No local tensor is assumed to equal one. The actual protocol must
  supply the hypotheses of the owner-coordinate theorem.

### Upper endpoint of a scanner band — candidate (2026-10-12)

- **Pattern:** Use the band index bound, the offset bound and $8Km\le L$
  to place $8gm+5m+r$ below the original collar depth.
- **Seen:** The endpoint estimate in
  `Scan/StatusContainment.mem_truncationSet_of_not_far` and the two front
  estimates in `Scan/FrontThresholds.front_comparison_thresholds_le`.
- **Abstraction:** `CollarScan.upper_le` in `Scan/SideSeparation.lean` states
  the shared endpoint bound, used by the front estimates. The containment proof
  precedes it in the import order and keeps its own copy.
- **Notes:** The fill-count estimate remains `fillCount_div_le_window`;
  nonnegativity suffices for the far threshold. Neither consumer needs a new
  scanner structure or additional dimension hypotheses.

### Pair swaps in regional coordinates — candidate (2026-10-09)

- **Pattern:** derive regional tensor factors from membership in the supported-operator
  space, rewrite multiplication by the pair-swap permutation matrix, and compare
  entries using the region/complement split.
- **Seen:** QICLean's `ManyBody.pairSwapOp_mul_mul_conjTranspose_of_disjoint` and
  `ManyBody.pairSwapOp_mul_kronecker`, which replaced the two lemmas of TNLean's former
  regional swap module.
- **Abstraction:** the support decompositions, permutation-matrix products, and split
  coordinates are already public lemmas. These are the two distinct cases, for
  operators supported outside and inside the swapped region.
- **Notes:** subsequent cancellation of doubled Hamiltonian terms uses these two
  identities directly; it does not require another entrywise proof. Record a shared
  coordinate lemma if a further independent use appears.

### Unselected source positions keep their vectors — candidate (2026-10-12)

- **Pattern:** A selected position that fails the affected-endpoint condition
  is excluded from the selected set, so the selected source vectors return the
  original vector there.
- **Seen:** `selectedSourceVectors_exterior` in `SourceCorrectedContraction.lean`
  and the inline exterior-source step of `eval_selectedSourceVectors_eq_sum` in
  `SourceCircuitSubstitution.lean`, under `PEPS/Approximation` (two occurrences).
- **Abstraction:** At a third occurrence, export the exterior statement from the
  lower module and use it in both proofs. No tactic is needed.

### Connected retained pieces along a fan run — candidate (2026-10-09)

- **Pattern:** use the connected-component paths to join connected retained
  triangles whose intersections survive along each retained edge.
- **Seen:** the open-radius and closed-half-radius run proofs in
  `TNLean/PEPS/AreaLaw/BirthRegions/Fans/FanRunConnectedness.lean`.
- **Abstraction:** both already use Mathlib's
  `IsConnected.iUnion_of_reflTransGen`; a further application would justify
  naming the common passage from component paths to intersection chains.
- **Notes:** two occurrences in one file do not meet the promotion threshold.
  Nonemptiness of each piece and of the component are derived from the fan.

### Unique radial through a noncentral fan point — candidate (2026-10-09)

- **Pattern:** turn membership in two center-to-endpoint segments into a common
  directed ray, then apply `cellFanEnd_sameRay_iff` to identify their slots.
- **Seen:** two uses across `CellFanRadialIncidence.lean` and
  `FanInactiveSeams.lean`, in `TNLean/PEPS/AreaLaw/Geometry/`.
- **Abstraction:** a common noncentral radial-incidence lemma if a third use
  appears; the shared endpoint-ray theorem already contains the geometry.
- **Notes:** noncentrality is essential when composing the directed-ray
  relations. The center remains in every triangle when no radial is removed.

### simplicity of a tensor with diagonal rank-one double-layer letters — candidate
- **Pattern:** `isMPUSimple_of_rankOne_diagonal` (`TNLean/MPS/MPU/Simple/SimpleRankOne.lean`,
  2026-10-06) proves simplicity from three scalar pairings; the shift's own simplicity proof
  (`rightShiftTensor_isMPUSimple`) has this form and could be replaced by it.

### Nonnegative barycentric coordinates — candidate (2026-10-08)

- **Pattern:** Obtain nonnegativity of every barycentric coordinate from
  membership in the convex hull of an affine basis.
- **Seen:** Four local coordinate arguments in
  `PEPS/AreaLaw/BirthRegions/Fans/FanRadialConvexity.lean`.
- **Current reuse:** All four use Mathlib's
  `AffineBasis.convexHull_eq_nonneg_coord` directly. They lie in one file,
  so the two-file promotion threshold has not been reached.
- **Promotion trigger:** If this extraction recurs in another module, prefer
  a lemma giving the coordinate inequalities over a new tactic.

### Endpoint witness for a closed dyadic neighborhood — candidate (2026-10-07)

- **Pattern:** Choose one cell in the finite closed neighborhood union, then
  an endpoint in its occupied neighboring cell, and apply the closed-cell
  distance bound.
- **Seen:** The private neighborhood witness in `DistanceLayers.lean` and
  the public `dyadicNeighborhood_exists_dist_le` in `DummyContacts.lean`.
- **Current reuse:** New consumers use the public theorem. The earlier verified
  module is preserved; this is the second occurrence, below the promotion
  threshold.
- **Promotion trigger:** If a third occurrence is needed, use the public
  theorem and replace the earlier private copy in one separately verified
  contribution.

### Entropy bounds from boundary counts — candidate (2026-10-07)

- **Pattern:** Cast a cardinal comparison to the reals, multiply by the
  nonnegative entropy constant, and compose with the assumed entropy bound.
- **Seen:** Two occurrences in `PEPS/AreaLaw/RegionalStates/Regions/VertexBoundaryCorollaries.lean`,
  for the inner boundary and the set of both endpoints.
- **Abstraction:** Both proofs already use Mathlib's cast and multiplication
  lemmas. A third occurrence in another module should extract the common
  inequality argument into a lemma, with the comparison factor explicit.

### Simultaneous weighted sector coordinates — candidate (2026-10-02)

- **Sites:** `ThetaBondCoordinates` and `ThetaBondOrthonormalCoordinates`.
- **Pattern:** restrict the family containing both ρ(g) and Θ²ρ(g) to the
  irreducible summands, then collect the sector coordinates simultaneously.
- **Current reuse:** the direct-sum matrix and collected-orthonormal-basis
  theorems are Mathlib results; only the scalar restriction calculation is
  repeated between the linear and orthonormal versions.
- **Promotion trigger:** a third occurrence should extract that scalar
  restriction identity, preserving the distinction between linear and
  orthonormal coordinates.

### Closure of unitary generators under adjoints — candidate (2026-10-02)

- **Sites:** invariant-subspace and restricted-intertwiner correspondences in
  `QICLean/Representation/Character/UnitaryAlgebra.lean`.
- **Pattern:** use `Algebra.adjoin_induction` on the generators together with
  their adjoints; replace an adjoint generator by the inverse group element.
- **Current reuse:** Mathlib supplies the algebra induction, while the common
  inverse-adjoint identity is proved once in the same module. The product step
  uses invariance in different ways for vectors and intertwiners.
- **Promotion trigger:** a third use in another file should first seek a
  common generated-algebra statement. Two distinct inductions in one file do
  not justify a new tactic.

### Orthonormal rows as subrepresentation bases — candidate (2026-10-02)

- **Sites:** `QICLean/Representation/Character/UnitaryAlgebra.lean` and
  `PEPS/Injectivity/SemiRegular/RegularFourier.lean`.
- **Pattern:** use `Basis.span` on an orthonormal subfamily, transport it to a
  named invariant subspace with `LinearEquiv.ofEq`, and identify the underlying
  row vectors.
- **Current reuse:** the basis construction and transport are existing Mathlib
  abstractions. The Fourier calculation additionally inherits orthonormality
  and uses `Basis.toOrthonormalBasis`; the multiplicity calculation only needs
  the linear basis.
- **Promotion trigger:** another use requiring the same transported
  orthonormal basis should extract a mathematical basis construction, rather
  than a tactic wrapping these existing operations. The four new Fourier
  modules have no repeated tactic blocks at window five, count two.

### Expanding a controlled cycle contraction — candidate (2026-10-02)

- **Pattern:** expand the actual region projector as a sum of vertex translations,
  distribute the two surrounding matrices over that sum, and compare each term.
- **Sites:** `RegularCycleControlledSupport.lean` and
  `RegularCycleFluxMeasurement.lean`, with two occurrences at window five in
  the combined 103-module PEPS scan.
- **Current reuse:** both use
  `regionPhysicalProductMatrix_regularLegProjector_eq_sum_vertexTranslation`
  and Mathlib's finite-sum congruence. Their termwise conclusions differ.
- **Promotion trigger:** a third use should extract the shared contraction
  identity if it eliminates the termwise calculation; a wrapper around the
  existing sum expansion alone is not needed.

### Six-site vertex-label evaluations — candidate (2026-10-03)

- **Pattern:** unfold the vertex-label assignment, distinguish its two
  rows, and evaluate a fixed local column.
- **Seen:** seven short occurrences in
  `TorusInitialStringRightPhysicalStep.lean`; the pattern scan identifies
  their common three-line opening.
- **Current treatment:** the coordinate calculations remain in one file.
  Their dependent edge enumeration has already been replaced by the
  shared seven-edge transport theorem.
- **Promotion trigger:** reuse of the same vertex-label family in another
  module. Prefer pointwise value lemmas for that family.
### boundary-weighted physical twists — candidate
- **Pattern:** expand the trace of an ordered product of linear combinations, then match
  each coefficient with the corresponding Kronecker-power matrix entry.
- **Seen:** the ket and bra twists, with and without a boundary, in
  `TNLean/MPS/CanonicalForm/SimpleMPO/Vectorized.lean` (four occurrences in one file, 2026-10-02).
- **Existing abstraction:** `Matrix.trace_prod_ofFn_sum_smul` and
  `Matrix.trace_mul_prod_ofFn_sum_smul` perform the trace expansion. The remaining entry
  arguments are short and distinguish left multiplication from right multiplication.
- **Decision:** retain these proofs; no further abstraction is warranted before this
  pattern occurs in another file.

### Physical insertion congruence and identity insertions — candidate
- **Pattern:** a finite physical insertion transforms by congruence under a
  bond similarity; insertion of the identity on `n` sites gives the same
  covariance for the `n`th transfer power.
- **Seen:** the insertion and connected-contraction proofs in
  `TNLean/MPS/Preparation/Correlations/PhysicalObservableGauge.lean` (2026-10-02).
- **Reuse:** `MPSTensor.physicalObservableTransfer_congruence_of_gauge`
  proves the word-sum calculation once. The transfer-power identity follows
  from the existing `MPSTensor.physicalObservableTransfer_one`, and the
  connected contraction uses these equations with trace cyclicity.
- **Notes:** the arbitrary-gauge decay proof transports the already proved
  trace-preserving contraction instead of repeating complementary powers and
  fixed-point projection calculations. No custom tactic is needed.

### centering physical insertions carried by transfer eigenvectors — candidate
- **Pattern:** trace preservation and a transfer eigenvalue different from one
  imply that the eigenvector is traceless; the fixed-state projection then
  vanishes on the inner physical insertion, including the zeroth transfer power.
- **Seen:** two occurrences across two files (2026-10-02):
  `DecayingCorrelations.lean` and `DecayingCorrelationBound.lean`, under
  `TNLean/MPS/Preparation/`.
- **Abstraction:** the existing
  `MPSTensor.trace_eq_zero_of_transferMap_eq_smul` supplies tracelessness;
  a Hermitian-vector realization now records this property in its conclusion.
- **Notes:** the physical two-point identity and positive-separation reduction
  are proved once in `DecayingCorrelations.lean`. The finite-size and clustering
  arguments use the reduction lemma instead of repeating the projection algebra.

### Exponential error converted to polynomial accuracy — candidate
- **Pattern:** bound the number of blocks by the chain length, compare the
  exponential rate using the logarithmic block-length threshold, and use
  `Real.exp_add`, `Real.exp_log`, and `Real.rpow_def_of_pos` to obtain
  the factor `N ^ (-η)`.
- **Seen:** private `mul_exp_le_polynomial` in
  `TNLean/MPS/Preparation/Normal/PolynomialAccuracy.lean` and private
  `polynomial_error_factor` in
  `TNLean/MPS/Preparation/Normal/AllLengthPolynomialAccuracy.lean` (2026-10-03).
- **Notes:** there are two implementations. The former derives `M ≤ N`
  from uniform blocks; the latter accepts that inequality for the
  remainder-absorbing construction. At a third occurrence, extract the
  common scalar inequality. The promoted logarithmic-threshold helpers
  address a prescribed error tolerance rather than this polynomial form.

### Ceiling block lengths and logarithmic circuit depth — candidate
- **Pattern:** apply `Nat.le_ceil` and `Nat.ceil_lt_add_one` to the
  prescribed block length, then absorb the additive one using
  `log N ≥ log 2` to bound circuit depth by a multiple of `log N`.
- **Seen:** the block-length choice in
  `TNLean/MPS/Preparation/Normal/LogDepthPreparation.lean` and private
  `polynomialBlockLength_bounds` in
  `TNLean/MPS/Preparation/Normal/AllLengthPolynomialAccuracy.lean` (2026-10-03).
- **Notes:** these are two related arguments with different logarithmic
  thresholds. The new polynomial argument also proves a lower bound
  uniform in the accuracy exponent. The existing promoted depth helper
  uses a logarithmic offset and does not cover that lower-bound argument.
  Retain the local proofs until a third occurrence identifies a common
  assertion.

### Finite group fibers in local tensor isometries — candidate
- **Pattern:** parameterize all preimages of a virtual label by one group
  coordinate, use that coordinate as the inverse in a finite-sum bijection,
  and evaluate the resulting weighted sum or fiber cardinality.
- **Seen:** the dual tensor's `siteMap_quantumDoubleDualTensor_apply_spins`
  argument in `TNLean/PEPS/Examples/QuantumDouble/QuantumDouble.lean` and the private
  `primalLabels_fiber_sum` argument in
  `TNLean/PEPS/Examples/ToricCode/ToricCodePrimal.lean` (2026-10-03).
- **Notes:** these two occurrences have different label maps. The primal
  parameterization is already shared by its weighted sum and fiber count;
  no further abstraction is needed before a third distinct occurrence.

### linearity of a recovered bond operation — candidate
- **Pattern:** apply injectivity of the boundary-insertion map, rewrite the
  virtual operations by their physical realizations, and use linearity of the
  physical operation and boundary insertion.
- **Seen:** two occurrences in
  `TNLean/PEPS/FundamentalTheorem/Torus/Window/CrossTensorAlgebra.lean`, in
  `staircaseCrossTensorVirtualOperation_add` and
  `staircaseCrossTensorVirtualOperation_smul` (2026-10-02).
- **Abstraction:** a linear recovery map from realized physical operations,
  if a third use in another module needs the same argument.
- **Notes:** the two current proofs use `bondInsertedRegionInsert_injective`
  and the existing realization identities; no tactic is needed at this count.

### One-site doubled-alphabet transport — candidate
- **Pattern:** identify the doubled alphabet of one-site MPO blocking with
  the original ket-bra alphabet, then transport the physical-trace contraction
  along the one-site equivalence.
- **Seen:** two occurrences of each identity across two files:
  `TNLean/MPS/CanonicalForm/SimpleMPO/Simple.lean:IsSimpleCanonicalForm.isSimple` and
  `TNLean/MPS/Examples/Dimer/TwistedDimerBondSimple.lean` (2026-10-02).
- **Abstraction:** the bond-factor proof uses private generic identities
  `blockTensor_one_toMPSTensor` and
  `doubledPhysTraceTransfer_reindex_singleBlock`. At a third occurrence,
  move the equivalence and identities to the physical-blocking API and
  refactor the existing simplicity proof.
- **Notes:** the generic form also avoids unfolding the concrete four-level
  matrix-unit tensor during alphabet comparison. The count remains below
  the rule-of-three threshold.

### native endpoint equations in spanning-tree coordinates — candidate
- **Pattern:** specialize a half-edge compatibility identity at both endpoints
  of one internal edge, then rewrite the two inverse coordinate formulas.
- **Seen:** two occurrences in
  `PEPS/RegularRegionProjectorCoordinates.lean:118` and
  `PEPS/RegularTwistedRegionProjectorCoordinates.lean:53`, found by the
  deduplicated changed-module scan with `--min-window 5 --min-count 2`
  (2026-10-02).
- **Abstraction:** the mathematical synchronization is already shared through
  `regularRegionCoordinates_rootLabels_of_tree_compatibility`; the endpoint
  identities themselves use the public tail and head reconstruction lemmas.
- **Notes:** below the three-occurrence threshold. No third endpoint
  specialization is currently identified. The untwisted and twisted
  compatibility hypotheses differ, and combining the existing endpoint
  lemmas into a conjunction would only shorten the specialization step.
  Keep this candidate until another independent application needs the same
  derived endpoint statement.

### dependent boundary half-edge identification — candidate
- **Pattern:** identify the boundary vertex, prove equality of the associated
  dependent half-edge pair using `Sigma.ext` and `Subtype.heq_iff_coe_eq`,
  then transport the reconstructed coefficient through that equality.
- **Seen:** the tail and head boundary reconstruction proofs in
  `PEPS/RegularRegionCoordinates.lean:422` and `:450`, detected by the
  same scan (2026-10-02).
- **Abstraction:** if another application appears, consider a native
  boundary-half-edge equality lemma, preserving the dependence of the
  incident-edge type on its vertex.
- **Notes:** two occurrences in one file, with no further use currently
  identified. The scanner's fifth line starts the subsequent coefficient
  transport, so its five-line window is not one uniform mathematical step.
  No additional helper is introduced at this stage.

### incident vertices from an unordered endpoint equation — candidate
- **Pattern:** combine the two possible endpoint orientations of an edge
  with its two possible incidences to conclude that the incident vertex
  is one of the original ordered endpoints.
- **Seen:** horizontal and vertical cases in
  `PEPS/RegularTorusEntropy.lean:49` and `:66`, detected by the same
  changed-module scan (2026-10-02).
- **Abstraction:** if further applications appear, first look for an
  existing incidence characterization for `Edge.ofAdj`; otherwise use a
  graph-theoretic endpoint lemma rather than a tactic.
- **Notes:** two occurrences in one file. No additional occurrence is
  currently expected, so the promotion criteria are not met.

### semi-regularity through an injective intertwiner — candidate
- **Pattern:** compose each nonzero irreducible intertwiner with an injective
  intertwining map, then use injectivity to preserve nonvanishing.
- **Seen:** `IsSemiRegular.of_equiv` in
  `QICLean/Representation/Character/SemiRegular.lean` and `IsSemiRegular.tprod_of_mem_invariants`
  in `QICLean/Representation/Character/TensorProduct.lean` (2026-10-02). The latter
  proves injectivity of the fixed-factor tensor inclusion by a dual pairing.
- **Abstraction:** if another occurrence arises, a semi-regularity transport
  theorem for injective intertwining maps would include equivalences and
  invariant tensor inclusions in one statement.
- **Notes:** the equivalence case is already centralized in
  `IsSemiRegular.of_equiv`; the native regular coordinate bridge uses it
  directly, so it adds no repeated occurrence proof.

### normalization from the physical boundary density trace — candidate
- **Pattern:** rewrite the squared norm of a physical bipartite boundary
  vector as the trace of its Schmidt coefficient matrix times its adjoint,
  identify the reduced density, and use its unit trace.
- **Seen:** the positive cut normalization in
  `PEPS/Injectivity/Boundary/RegularRegionEntropy.lean` and the superposition normalization in
  `PEPS/Injectivity/Boundary/RegularClosureSuperposition.lean` (2026-10-02).
- **Abstraction:** a physical-boundary norm lemma taking the two invariant
  Gram identities would remove the two identical reductions if another
  direct use appears.
- **Notes:** both proofs already use Mathlib's
  `Matrix.star_dotProduct_eq_trace_conjTranspose_mul`; the candidate is
  the subsequent identification with the physical boundary density.

### positive interaction subfamilies — candidate (2026-10-02)

- **Pattern:** Express an interval interaction sum as a filtered sum, then
  apply `Finset.sum_le_sum_of_subset_of_nonneg` and
  `LinearMap.nonneg_iff_isPositive` to bound it by the full interaction sum.
- **Seen:** two instances in
  `ParentHamiltonian/Martingale/OverlappingIntervalGap.lean`, for the prefix
  and terminal interval Hamiltonians.
- **Abstraction:** Mathlib already supplies the finite-sum comparison. If
  more interval shapes require this argument, isolate the common positive
  subfamily comparison rather than repeating the filter conversion.
- **Notes:** Both occurrences are in one module; no new tactic is needed.

### Gram products of vertically stacked matrices — candidate
- **Pattern:** reduce the Gram product of a matrix formed by `Matrix.fromRows`
  to the sum of the two block Gram products, using
  `Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose` and
  `Matrix.fromCols_mul_fromRows`.
- **Seen:** three proofs in `TNLean/MPS/MPU/Circuit/Gates/ProjectionPhaseIsometries.lean`:
  `projectionPrefixMap_isIsometry`, `projectionInteriorMap_isIsometry`, and
  `projectionSuffixMap_isIsometry` (2026-10-02).
- **Abstraction:** combine the two existing Mathlib identities into a helper
  lemma if a second file uses the same reduction.
- **Notes:** three occurrences in one file; below the two-file promotion
  threshold. The following projection algebra differs between the proofs.

### adjoints of left polar identities — candidate (2026-10-02)

- **Pattern:** Apply `congrArg Matrix.conjTranspose` to a matrix product
  identity, then simplify `conjTranspose_mul` and the Hermitian factors.
- **Seen:** four instances in `ParentHamiltonian/LeftPolar.lean`: the
  support factorization used for positivity, the support action on the
  partial isometry, and the two identities identifying the physical range.
- **Abstraction:** The existing `Matrix.conjTranspose_mul` supplies the
  algebraic operation. A more specific reusable lemma would need to remove
  repeated Hermitian-factor arguments in a second module.
- **Notes:** These instances occur in one module and prove distinct polar
  identities. No additional tactic or matrix predicate is introduced.

### quadratic bounds for commuting periodic projections — candidate
- **Pattern:** convert matrix translates to symmetric linear projections,
  use nonnegative cross terms, and specialize the common quadratic-form
  bound with unit gap and zero overlap.
- **Seen:** `MPS/Symmetry/FixedPoint/BondProductParentHamiltonian.lean` and
  `MPS/Symmetry/GappedPath/PhysicalInteractionGap.lean` (2026-10-02).
- **Abstraction:** both already use
  `ProjectionGeometry.quadraticForm_sum_projections_of_ordered_rowSum`;
  the remaining periodic-translate conversion may be shared if another
  caller needs it.
- **Notes:** two occurrences; no additional tactic is needed at present.

### coordinate restriction at the two bond endpoints — candidate

- **Pattern:** expand a weighted matrix unit, select the occupied summand,
  and reduce its endpoint weight to the corresponding inverse square root.
- **Seen:** the two physical embedding identities in
  `MPS/Symmetry/FixedPoint/EmbeddedFixedPointTensor.lean`.
- **Abstraction:** a general weighted matrix-unit compression lemma if a
  third use appears in a second module.
- **Notes:** currently two occurrences in one module. Isometric inclusions,
  boundary transport, and covariance restriction already use shared lemmas.

### relabeling normalized source factors into a standard form — candidate
- **Pattern:** pull source factors back along intermediate-rank equivalences,
  use the supplied gate entry formulas, and rewrite both finite sums along
  those equivalences to inherit the open source-factor contraction.
- **Seen:** `shiftExampleU₂BlockedStandardForm` and
  `shiftExampleU₃BlockedStandardForm` in `Examples/ShiftStandardForms.lean`.
- **Notes:** their weighted and ordinary isometry identities are transported
  along the same column equivalences. Consider a shared constructor when a
  third tensor requires this exact combination of data.

### rescaling a source cut to normalize its virtual weight — candidate
- **Pattern:** scale the first cut's `X₁` and `Z₁` by a nonzero real scalar,
  scale `Y₁` inversely, and divide the virtual weight by the scalar's square.
- **Seen:** `rightShiftPaperSourceFactors` in `Examples/ShiftSourceFactors.lean`
  and `normalizeProductShiftSourceFactors` in `Examples/ShiftNormalizedSourceFactors.lean`.
- **Reuse:** the latter helper already serves both counterpropagating families.
  A third distinct proof should extract the general scalar-weight operation.

### delta-contraction standard-form witnesses — candidate
- **Pattern:** reindex a finite bond sum by `finProdFinEquiv`, expand tensor
  entries, and contract Kronecker deltas with `simp`; finish reordered
  equality tests with `split_ifs` and `simp_all`.
- **Seen:** the unblocked third-family and swap-transformed second-family
  witnesses in `TNLean/MPS/Examples/Shift/ShiftStandardForms.lean`. The direct
  identity witness has the trivial bond `Fin 1`, so it contracts deltas without
  any bond reindexing and is not an occurrence.
- **Normalization:** the unblocked third family and transformed second family
  also evaluate Gram sums after the same bond reindexing, with reciprocal
  square-root scalings. Both occurrences remain in this one module.
- **Decision:** the two blocked families now use normalized source factors and
  the shared open-contraction theorem instead. Keep the remaining explicit
  gate-specific expansions while the pattern is confined to one module; if
  another example repeats it, first seek a finite-sum lemma rather than a tactic.

### finite three-cocycle entry elimination — candidate
- **Pattern:** specialize the cocycle equation at a concrete quadruple, reduce its group
  products, and simplify using entries already known to be one.
- **Seen:** 18 specializations in `eq_one_of_klein_entries`, in
  `QICLean/Algebra/Cohomology/KleinCocycleCompleteness.lean` (2026-09-30).
- **Abstraction:** no new tactic yet; these are the entries of one finite calculation.
  If a second group needs the pattern, prefer a general cocycle determination lemma
  before automating the table elimination.

### weighted W-state rows across a cut — candidate
- **Pattern:** rewrite a weighted sum of traces of two word products as a
  scalar multiple of the W amplitude on the concatenated configuration, then
  use `wIndicator_append_mem_span` to put the cut row in the two-dimensional
  span of the vacuum and single-excitation indicators.
- **Seen:** two occurrences in one file (2026-09-28):
  `lt_of_sum_mpv_eq_smul_wIndicator` and
  `lt_of_sum_mpv_eq_smul_wIndicator_asymmetric` in
  `TNLean/MPS/Examples/PVBS/WStateCanonicalBound.lean`.
- **Abstraction:** if another cut-rank application repeats this conversion,
  state a row-membership lemma taking the weighted W-state identity and the
  two cut lengths.
- **Notes:** below the promotion threshold. The shared long-side spanning
  argument is already extracted as
  `blockTracePairing_range_le_of_forall_mem` in
  `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix/PGVWC07CutRank.lean` and used in both cut-rank
  estimates.

### Positive local terms with prescribed kernels

For two finite families of positive operators with equal kernels term by
term, rewrite each kernel of a sum with
`WeightedPositiveKernel.ker_sum_eq_iInf`, then substitute the pointwise kernel
equalities. This proves equality of the two total kernels without comparing
the operators in order.

Occurrences: `BlockGroundSpaceAtInjectivityLength.lean` and
`CanonicalBlockGroundSpaceAtInjectivityLength.lean`. Both use the existing
QICLean kernel-of-sum theorem. A further occurrence would justify a direct
kernel-equality corollary there; no new tactic is needed.

### Scalar-valued norms and equal ambient lengths

When a linear map acts on a Hilbert space indexed by an arithmetic expression,
rewriting an equality of lengths inside the map can introduce dependent casts.
First express the entire operator norm as a scalar-valued function of the
ambient length and interval endpoints. A `change` then exposes ordinary natural
number arguments, and `rw` transports the scalar expression without transporting
the underlying Hilbert space explicitly.

Example: `GroupedProjectorEstimate.lean`, in
`grouped_martingaleDifference_norm_le_of_projector_defect`, uses
`F N a b : ℝ` for the norm of a suffix projection composed with a difference of
prefix projections. This permits the active-volume identity and spectator bound
to be combined using ordinary arithmetic equalities. Candidate helper pattern;
currently one occurrence, so no general declaration is warranted.

### telescoping trace bound near an idempotent mixed transfer matrix — candidate
- **Pattern:** bound `‖Tr(T^M) - 1‖` for a mixed transfer matrix `T = Ψ(P)` with
  `‖T - T_∞‖ ≤ K₃ K₁ x^q`, where `T_∞ = Ψ(P_∞)` is idempotent of trace one: apply
  `norm_prod_range_sub_pow_le_of_isIdempotentElem` with `c = ‖1‖ + ‖T_∞‖`, rewrite
  `Tr(T^M) - 1` through `Matrix.traceLinearMap`, then close the chain
  `K₄ c ((1 + cδ)^M - 1) ≤ … ≤ C u e^{C u}` with `one_add_pow_sub_one_le_mul_exp`.
- **Seen:** two occurrences across two files (2026-09-30):
  `exists_norm_trace_prod_range_transferMatrix_sub_one_le` in
  `TNLean/MPS/CanonicalForm/FixedPointApproximation/ApproximationError.lean` and
  `exists_norm_mpvOverlap_sub_pow_le_of_norm_sub_blockSumPosLimit_le` in
  `TNLean/MPS/Preparation/BlockSum/OverlappingBlockOverlap.lean` (2026-10-01: there `T_∞ = t R` with
  `R` idempotent, through `norm_prod_range_sub_pow_le_of_forall_norm_pow_le`).
- **Notes:** a third occurrence would justify a lemma taking the power-bounded `T_∞`,
  its trace, and the linear bound `‖T - T_∞‖ ≤ δ` as hypotheses.

### off-diagonal constants chosen with a dummy diagonal value — candidate
- **Pattern:** `have hoff : ∀ j k, ∃ K, 0 ≤ K ∧ (j ≠ k → ∀ n, ‖f j k n‖ ≤ K * x ^ n)`,
  proved by `by_cases j = k` with `⟨0, le_rfl, …⟩` on the diagonal, then `choose`, and
  a split `∑ⱼ ∑ₖ = ∑ⱼ (diagonal + ∑_{k ∈ univ.erase j})` by `Finset.add_sum_erase`.
- **Seen:** two occurrences across two files (2026-09-30):
  `exists_norm_gram_blockTensor_blockSum_sub_le` in
  `TNLean/MPS/Preparation/BlockSum/OverlappingBlockGram.lean` and
  `exists_abs_norm_mpvState_blockSum_weight_sq_sub_le` in
  `TNLean/MPS/Preparation/BlockSum/OverlappingBlockOverlap.lean`.

### second-order trace bound for an element compressed by an idempotent — candidate
- **Pattern:** for `T` with `e T e = α e`, `e` idempotent of trace one, `‖T - e‖ ≤ δ` and
  `1 - α` (or `1 - ‖α‖`) at most a multiple of `δ²`: put `Z = α⁻¹ T - e`, prove `e Z e = 0`,
  `T = α (e + Z)` and `‖Z‖ ≤ c₄ δ`, bound the blocks of `Z` by `z = c₅ (c₄ δ) c₅` with
  `c₅ = ‖e‖ + ‖1 - e‖`, apply `IsIdempotentElem.norm_trace_add_pow_sub_le_of_le`, and absorb
  `α^M` through `one_add_mul_le_pow`, with constants `zc = c₅⁴ c₄²` and
  `E₀ = K (‖e‖ + 3 ‖1 - e‖)`.
- **Seen:** two occurrences across two files (2026-10-02):
  `exists_one_sub_norm_mpvOverlap_polarPosTensor_le_sq` in
  `TNLean/MPS/CanonicalForm/FixedPointApproximation/SecondOrderOverlap.lean` (complex `α`, conclusion on
  `1 - ‖tr T^M‖`) and `IsIdempotentElem.exists_norm_trace_pow_sub_one_le_sq` in
  `QICLean/Analysis/Norm/IdempotentTracePerturbation.lean` (real `α ≤ 1`, conclusion on
  `‖tr T^M - 1‖`).
- **Notes:** the second is the abstracted form for real `α`. Generalizing it to complex `α`
  with `‖α‖ ≤ 1`, `1 - ‖α‖ ≤ δ²` and `‖1 - α‖ ≤ δ`, concluding on `1 - ‖tr T^M‖`, would let
  the normal case call it and remove the first copy.

### Adjoint reversal of an orthogonal-projector error — candidate
- **Pattern:** replace the norm of a projector product minus a self-adjoint
  projector by the norm of its adjoint, reverse the product, and reverse the
  sign of the difference.
- **Occurrences:** `norm_projector_defect_adjoint` in
  `TNLean/MPS/ParentHamiltonian/ProjectorDefect/BlockIntervalDefectDecay.lean` and
  `norm_projection_difference` in
  `TNLean/MPS/ParentHamiltonian/Gap/Filtration/WholeIncrementSpectatorTransport.lean`.
- **Count:** two occurrences across two files. The second also removes a
  nested projection using subspace containment. If another use appears,
  separate the common adjoint identity into a submodule helper theorem.

### Spectator ranges of block sums — factored
- **Pattern:** identify a spectator boundary map as a coordinate map composed
  with the pointwise extension of the local boundary map, then distribute its
  range over a sum of local ground spaces.
- **Seen:** the left and tail boundary ranges in
  `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/BlockSumIntervalSpaces.lean`.
- **Abstraction:** the private `pi_univ_iSup_const` lemma follows from Mathlib's
  `Submodule.iSup_map_single`, `Submodule.map_iSup`, and `iSup_comm`.
  Both range calculations use `LinearMap.range_compLeft`; the Hilbert-space
  statements follow by mapping the same submodule identities.
- **Notes:** two occurrences in one file. No new tactic or general simp set is
  needed; promote the submodule lemma only if another file needs it.

### Uniform decay of whole-increment block errors — factored
- **Pattern:** combine the geometric FNW estimate with the vanishing rational
  coefficient, then choose a common overlap length independently of the two
  exterior intervals.
- **Occurrences:** the single-block numerical threshold in `C3Threshold.lean`
  and the finite-block decay argument.
- **Status:** `Kraus.HasComplementaryFixedPointGap.eventually_wholeIncrement_groundProjection_defect_le`
  states the uniform estimate once. Finite-family assembly distributes the
  requested tolerance among the overlap correction and the individual blocks;
  no new tactic is needed.

### Preserving overlap bounds under finite orthogonal sums — promoted
- **Pattern:** expand the inner product over fixed spectator configurations,
  apply the pointwise overlap bound, and finish with finite Cauchy–Schwarz.
- **Occurrences:** the two nested restrictions to a middle interval in
  `TNLean/MPS/ParentHamiltonian/BoundaryMap/SpectatorOverlap.lean`, and the aggregate
  estimate `norm_inner_overlap_sub_inner_aggregates_le` in
  `TNLean/MPS/ParentHamiltonian/ProjectorDefect/FNWOverlapEstimate.lean`, which ran the same
  chain `norm_sum_le`, `Finset.sum_le_sum`, `Finset.mul_sum`,
  `Real.sum_mul_le_sqrt_mul_sqrt` over the spectator configurations.
- **Abstraction:** `Finset.norm_sum_le_mul_sqrt_mul_sqrt` in
  `QICLean/Algebra/Combinatorics/FiniteCauchySchwarz.lean` (QICLean dependency): termwise bounds
  `‖z i‖ ≤ c * a i * b i` with `0 ≤ c` give
  `‖∑ i ∈ s, z i‖ ≤ c * (√(∑ a i ^ 2) * √(∑ b i ^ 2))`.
- **Status:** promoted; the fiber bound in `SpectatorOverlap.lean` and the
  FNW aggregate estimate both close with it. The transport along a
  configuration equivalence stays private in `SpectatorOverlap.lean`, and the
  three-interval evaluation of the right boundary map is shared with
  `FNWProjectorDefect.lean` through `SpectatorBoundaryCoordinates.lean`.

### Lower Gram bounds and off-diagonal pairings — locally factored
- **Pattern:** turn a lower Gram bound into an upper bound on the Euclidean
  norm of the component norms, then apply a bilinear matrix estimate.
- **Occurrences:** three uses of `norm_norms_le_of_lower_bound` in
  `TNLean/MPS/ParentHamiltonian/BoundaryMap/BlockSubspaceOverlap.lean`.
- **Status:** factored into a private lemma. The two projector-pairing
  expansions in `BlockProjectorSum.lean` likewise share private lemmas
  for removing the diagonal and bounding the remaining finite sum.
  No new tactic is needed.

### diagonal bond similarity with nowhere-zero entries — candidate
- **Pattern:**
  ```lean
  have hGH : Matrix.diagonal g * Matrix.diagonal g⁻¹ = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext p
    exact mul_inv_cancel₀ (hg p)
  have hHG : Matrix.diagonal g⁻¹ * Matrix.diagonal g = 1 := by
    ...
  exact MPOTensor.mpo_eq_of_conj hGH hHG hconj L
  ```
- **Seen:** four occurrences in `TNLean/MPS/Examples/Fibonacci/FibonacciGSymbol.lean`
  (`mpo_fibStringNetEdgeTau`, `mpo_fibStringNetTensor`, `mpo_fibReviewTensor`, and the
  configuration-space variant in `isMPOFusionAlgebra_fibReviewWeightedTensor`), found in review
  before merge; the first three already call `mpo_eq_of_diagonal_conj`.
- **Status:** four occurrences in one file; the rule of three needs a second file before promotion. The helper lemmas below already live in a general module, per the reuse rule, and are the target once a second file needs them.
- **Abstraction (available):** `Matrix.diagonal_mul_diagonal_inv`, `Matrix.diagonal_inv_mul_diagonal` and
  `MPOTensor.mpo_eq_of_diagonal_conj` in `TNLean/MPS/Operator/Periodic/BondSimilarity.lean`.
- **Notes:** `mpo_eq_of_diagonal_conj g hg hconj L` takes a nowhere-zero `g` and the letterwise
  identity `diag g * M i j * diag g⁻¹ = N i j`; the two `Matrix` lemmas cover diagonal
  inverses on any index type, such as the configuration space of a fusion-rule transfer.

### Wielandt block-injectivity length below the uniform square bound — candidate
- **Pattern:**
  ```lean
  calc (dim k ^ 2 - Kraus.krausRank K + 1) * dim k ^ 2
      ≤ (D ^ 2 + 1) * D ^ 2 := Nat.mul_le_mul (by omega) hd
    _ ≤ (D ^ 2 + 1) ^ 2 := by nlinarith
  ```
- **Seen:** 2 occurrences (`TNLean/MPS/Examples/PVBS/WStateCanonicalBound.lean:376`,
  `TNLean/MPS/Examples/PVBS/WStatePrimeLengthBound.lean:149`).
- **Abstraction:** proposed lemma bounding the Wielandt length
  `(m ^ 2 - r + 1) * m ^ 2 ≤ (D ^ 2 + 1) ^ 2` for `m ≤ D`, stated over `ℕ`.
- **Notes:** promote at a third occurrence, for example a reduction at composite length.

### Decomposing membership in a finite sum of subspaces — promoted
- **Pattern:** obtain vectors in the individual subspaces from membership in
  their finite supremum using `Submodule.mem_iSup_finset_iff_exists_sum`, then
  apply a norm or inner-product estimate to their sum.
- **Occurrences:** three proofs across two files:
  `Submodule.norm_inner_le_iSup_of_overlapMatrix` and
  `Submodule.iSup_overlap_bound_of_uniform`
  (`TNLean/MPS/ParentHamiltonian/BoundaryMap/BlockSubspaceOverlap.lean`), and the
  private lemma `norm_inner_sum_starProjection_sub_le` in
  `TNLean/MPS/ParentHamiltonian/BoundaryMap/BlockProjectorSum.lean`.
- **Abstraction:** `Submodule.exists_sum_eq_of_mem_iSup` in
  `TNLean/MPS/ParentHamiltonian/BoundaryMap/BlockSubspaceOverlap.lean` turns
  `u ∈ ⨆ i, V i` over a finite index type into a family `v : ∀ i, V i` with
  `∑ i, (v i : M) = u`, absorbing the `(s := Finset.univ)` instantiation and
  the `simpa` coercion from the indexed supremum.
- **Status:** promoted; all three call sites now read
  `obtain ⟨v, rfl⟩ := exists_sum_eq_of_mem_iSup V hu`.

### reassociating a triple Kronecker sum by `mulTensorAssocEquiv` — candidate
- **Pattern:** four `finProdFinEquiv.surjective` peels on the row and column indices, the
  three-stage `simp only` with `mulTensorAssocEquiv`, `Equiv.prodAssoc_apply`,
  `Matrix.kroneckerMap_apply`, `Matrix.sum_apply`, `Matrix.kronecker_apply`, then
  `Finset.sum_mul`, `Finset.mul_sum`, `Finset.sum_comm`, and `mul_assoc` under
  `Finset.sum_congr`.
- **Seen:** two occurrences: `MPOTensor.mulTensor_assoc`
  (`TNLean/MPS/Operator/Product/OperatorProduct.lean`) and `MPOTensor.actTensor_mulTensor`
  (`TNLean/MPS/Operator/ActionTensorReduction.lean`).
- **Abstraction:** a lemma stating that
  `(∑ j, (∑ m, X m ⊗ Y m j).submatrix e e ⊗ Z j)` is the `mulTensorAssocEquiv`-reindex of
  `∑ m, X m ⊗ (∑ j, Y m j ⊗ Z j).submatrix e e`, for arbitrary families of matrices.
- **Notes:** below the rule of three; promote on the next occurrence.

Seeded from `scripts/tactic_pattern_scan.py` (2026-07-18 scan; re-run for
current counts and full location lists).

### ambient left-canonical normalization from a unique full-support MPU block — candidate
- **Pattern:** from the shifted transfer-trace identity, obtain the sole
  canonical-form-II block and its unit-modulus weight; use full support to make
  the block inclusion unitary, then transport the block's left-canonical sum
  through the intertwining relation to the ambient tensor.
- **Seen:** two occurrences across two files (2026-09-26): the local
  `hweightedLeft`/`hAleft` argument in
  `TNLean/MPS/CanonicalForm/SimpleMPU/TransferStabilization.lean` and
  `IsMPUCanonicalFormII.isLeftCanonical_normalizedFlattening` in
  `TNLean/MPS/MPU/CanonicalForm/VirtualUnitaryGauge.lean`.
- **Abstraction:** the new public theorem
  `IsMPUCanonicalFormII.isLeftCanonical_normalizedFlattening` is reusable for
  full-support canonical-form-II data. A later refactor can replace the local
  argument in `TransferStabilization.lean` once its supplied CFII data are
  presented in that theorem's type.
- **Notes:** the existing transfer-stabilization theorem requires `1 < D`, so
  it cannot establish ambient left canonicity for the general positive-bond
  case. The virtual-gauge proof uses no such extra dimension hypothesis. Two
  occurrences do not yet meet the three-occurrence promotion threshold for a
  further generic block-inclusion abstraction.

### integer-matrix verification of an explicit compression datum — promoted
- **Pattern:** define every matrix of a worked example as the entrywise
  coercion of an integer matrix, push the coercion through the bond-space
  product and through conjugation by the gauge, and discharge the resulting
  finite identity with `decide` on integer matrices.

  ```lean
  rw [gauge_def, conjMatrix_gaugeOfMatrix, tensor_eq, ← complexOfInt_mul,
    ← complexOfInt_mul, conj_int]
  ```
- **Seen:** three occurrences across three files (2026-09-17):
  `CZXCompression.czxSquare_eq` in
  `TNLean/MPS/Examples/CZX/CZXTensor.lean`,
  `CZXCompression.czxSquare_conjMatrix` in
  `TNLean/MPS/Examples/CZX/CZXSquare.lean`, and
  `CZXCompression.czxPlusIdentity_conjMatrix` in
  `TNLean/MPS/Examples/CZX/CZXPlusIdentity.lean`.
- **Abstraction:** the entrywise image `Matrix.complexOfRing` along a ring
  homomorphism into the complex numbers, with `Matrix.complexOfRing_mul`,
  `Matrix.complexOfRing_one` and `Matrix.complexOfRing_neg` in
  `QICLean/Algebra/Matrix/ComplexOfRing.lean`, whose instantiation at the integer cast
  is the coercion `MPSTensor.complexOfInt` of
  `TNLean/Algebra/ComplexOfInt.lean` with its one-line `complexOfInt_mul`,
  `complexOfInt_one` and `complexOfInt_neg`, together with
  `MPSTensor.gaugeOfMatrix` and `MPSTensor.conjMatrix_gaugeOfMatrix` in
  `TNLean/MPS/FundamentalTheorem/Compression/ExplicitGauge.lean`.
- **Notes:** the payoff is that block triangularity, the matched diagonal
  blocks and the vanishing zero blocks of a nine-dimensional example all become
  decidable statements about integer matrices, verified in seconds; without the
  coercion the same checks are complex-number `simp` calls over several
  thousand products. The image is stated for arbitrary index types so that
  rectangular gauge rows and columns are covered as well, and for an arbitrary
  ring so that the exact arithmetic of an example in `ℤ√2`, `ℤ[σ]` or `ℤ[ω]`
  uses the same lemmas as the integer examples.

### nested finite-sum binder permutation — promoted
- **Pattern:** permute the binders of three to five nested finite sums over
  `Finset.univ` by folding them into one sum over an iterated product type,
  transporting along an explicit component permutation with
  `Fintype.sum_equiv`, and unfolding again with `Fintype.sum_prod_type`.
- **Seen:** five used private helpers and one unused helper across
  `TNLean/MPS/MPU/Simple/SourceUCompleteNetwork.lean`,
  `TNLean/MPS/MPU/Simple/SourceVCompleteNetwork.lean`, and the range-transport module
  deleted on 2026-09-04 (recorded 2026-09-03).
- **Abstraction:** the `Fintype.sum_reverse_three`,
  `Fintype.sum_last_two_first_four`, `Fintype.sum_last_first_four`,
  `Fintype.sum_last_two_first_five`, and `Fintype.sum_permute_five` helper
  theorems in `QICLean/Algebra/Combinatorics/FinSumPermutation.lean` (QICLean dependency).
- **Notes:** the four surviving call sites use the shared results, and the
  unused sixth private helper was removed. Specific theorem statements are the
  lowest sufficient abstraction for the permutations needed; no elaborator
  tactic or arity-indexed framework is introduced. After the 2026-09-04
  mixed-kernel deletion `Fintype.sum_last_two_first_five` has no remaining call
  site.

### cycle-edge virtual-configuration sum reindexing — candidate
- **Pattern:** identify assignments on the edges of a cycle with assignments
  indexed by its sites using `cycleEdgeEquiv`, then, when a cyclic product is
  required, rotate the site-indexed assignment by one step so that the two
  incident virtual indices become `g v` and `g (v + 1)`.
- **Seen:** the site-to-edge reindexing occurs in
  `Tensor.stateCoeff_reindexMPSChain` in
  `TNLean/PEPS/FundamentalTheorem/Cycle/CycleMPSConstantDescription.lean`,
  `stateCoeff_cycleTensorOfMPS` in `TNLean/PEPS/Tensor/Cycle/CycleMPSTensor.lean`, and the
  blocked-region calculation in `TNLean/PEPS/Injectivity/Region/CycleMPSInjectivity.lean`
  (2026-08-31). The subsequent one-step rotation occurs in the first two of
  these proofs.
- **Abstraction (proposed):** if a third proof needs the full two-stage
  reindexing, extract a cycle-graph sum lemma parameterized by the local
  factor. Keep the factor-specific incident-edge and blocked-arc identities
  at their call sites.
- **Notes:** `Fintype.sum_equiv` already owns the common first stage; its three
  remaining congruence obligations have different mathematical content. The
  exact two-stage proof occurs twice, so it remains below the promotion
  threshold rather than introducing a wrapper around the existing finite-sum
  equivalence.

### one-site blocking by canonical physical reindexing — candidate
- **Pattern:** identify the doubled physical alphabet after one-site blocking
  with the original doubled alphabet, prove that blocking is the resulting
  physical relabeling, and reindex the diagonal physical-trace sum to preserve
  each representative's transfer matrix.
- **Seen:** 2 occurrences: the general implication
  `MPOTensor.IsSimpleCanonicalForm.isSimple` in
  `TNLean/MPS/CanonicalForm/SimpleMPO/Simple.lean` and the four-letter specialization
  `MPOTensor.RescalingStableLengthDependentRFP.R_isSimple` in
  `TNLean/MPS/Examples/Dimer/RescalingStableSimple.lean` (post-merge review of PR #7533,
  2026-08-31).
- **Abstraction (proposed):** if a third occurrence appears, extract the
  dimension-parametric one-site doubled equivalence together with lemmas for
  the blocked-tensor relabeling and invariance of the doubled physical-trace
  transfer. Specialize the existing proofs to those lemmas.
- **Notes:** below the rule-of-three promotion threshold. Do not add a one-use
  wrapper or duplicate predicate surface merely to merge these two proofs.

### supplied paper-gate indicator entries — completed refactor
- **Pattern:** multiply two source-entry indicator functions, combine their
  two pairs of physical-index equalities, and cancel the shift normalization.
- **Seen:** six paper-gate entry proofs in
  `TNLean/MPS/Examples/Shift/ShiftSourceGateFormulas.lean` and the two four-spin
  matrix entry proofs in
  `TNLean/MPS/Examples/Shift/ShiftSourceFactors.lean` (recounted 2026-09-04 after
  deleting the mixed-kernel examples).
- **Abstraction:** Mathlib's `ite_zero_mul_ite_zero` combines the two indicator
  factors into one conjunction.  The source-specific scalar identities
  `shiftSourceScale_square_cancel` and
  `shiftSourceScale_inv_square_cancel` record the two remaining normalization
  calculations.
- **Result:** all eight proofs use `ite_zero_mul_ite_zero`; the six gate proofs
  reuse the scalar lemmas, and no four-equality case-split chain remains.  The
  different paper-coordinate permutations stay visible at the call sites.

### factor pairing under a two-index finite sum — candidate
- **Pattern:** before collapsing a two-index finite sum, use `simp_rw` with a
  pointwise identity proved by `ring` to pair corresponding scalar factors from
  two products, then factor the independent index sums.
- **Seen:** three occurrences in the private proofs `VFour_collapse_one`,
  `VThree_collapse_one`, and `VTwo_collapse_one` in
  `TNLean/MPS/Examples/CorrelatedFlip/Spectrum.lean` (2026-08-23).
- **Abstraction:** a possible file-local lemma that combines the pointwise ring
  rearrangement with `sum_two_four_factors` for products of varying lengths.
- **Notes:** the three products have different numbers and kinds of factors, so
  the shared finite-sum factorization is generic while the ring identities stay
  explicit. No occurrence in a second file is known, so this remains below the
  promotion threshold.

### transport of diagonal spectral identities — candidate
- **Pattern:** diagonalize a Hermitian matrix as a unitary conjugate of its
  eigenvalue diagonal, prove a scalar or polynomial identity on that diagonal,
  and transport the identity back through the conjugation algebra
  automorphism.
- **Seen:** three occurrences in
  `TNLean/Algebra/HermitianTracePower.lean` and
  `TNLean/Algebra/TracePurity.lean` (two occurrences), recorded 2026-08-21.
- **Abstraction:** a proposed Hermitian spectral-transport lemma exposing the
  diagonalization equality and preserving polynomial identities through the
  conjugation algebra automorphism.
- **Notes:** the three conclusions differ: a trace-power formula, scalarity
  from constant eigenvalues, and idempotency from idempotent eigenvalues. A
  useful abstraction should remove the repeated diagonalization argument
  without hiding these distinct mathematical steps.

### projector-selected sector closure assembly — candidate
- **Pattern:** expand a closure as a finite sum of sector closures, distribute
  a projector-controlled sum of linear maps over it, use the orthogonal
  selector identity to retain the matching sector, and finish with the
  sectorwise closure equation.
- **Seen:** four call sites in
  `TNLean/MPS/MPDO/BNTSectors/BNTChannelComposition.lean`, one coarse-graining/refinement
  pair in each of `exists_chainCoordinateRFP_of_projectiveSectorDecomposition`
  and `exists_chainCoordinateRFP_of_orthogonalSectorDecomposition`
  (2026-08-20).
- **Abstraction (file-local):** the private theorem
  `sum_comp_singleKrausMap_firstSiteMatrix_properties` (lines 445--513)
  extracts all four copies. It is parametrized by `n` and `m`, corresponding
  to input and output chain lengths `n + 1` and `m + 1`, the sectorwise maps
  `F`, and their closure equation.
- **Notes:** all call sites remain in one file, and no further occurrences are
  identified, so the pattern remains below the promotion threshold. The
  parameters `n` and `m` retain the opposite matrix orientations of the
  coarse-graining and refinement maps explicitly.

### explicit finite-generator word-tuple spanning — candidate
- **Pattern:** unfold `MPSTensor.WordTupleSpanTop`, place one or more explicit
  word tuples in the span by `Submodule.subset_span`, express an arbitrary
  block tuple as their scalar linear combination, and conclude by closure
  under scalar multiplication and addition.
- **Seen:** two direct occurrences: `sectors_wordTupleSpanTop_one` in
  `TNLean/MPS/Examples/MPDOCounterexamples/CaseIIAbsorptionCounterexample.lean` and
  `scalarBNT_wordTupleSpanTop` in
  `TNLean/MPS/Examples/MPDOCounterexamples/Theorem49RepeatedCopyCounterexample.lean`, together with
  the related finite-generator reconstruction in
  `TNLean/MPS/Examples/SpanningSectors/ActiveSectorSpanningCounterexample.lean`
  (`sectorMatrix_span_eq_top`) (2026-08-20).
- **Abstraction (proposed):** first determine whether a small finite-generator
  span criterion can cover both dependent block tuples and ordinary matrix
  families without requiring application-specific coefficient functions.
- **Notes:** the two word-tuple proofs use different numbers of generators,
  while the related matrix proof has a different codomain. Record the common
  reconstruction pattern now; retain the explicit proofs until another
  direct word-tuple occurrence identifies a materially smaller theorem.

### rational negMulLog prime-logarithm expansion — candidate
- **Pattern:** rewrite `Real.negMulLog (a / b)` for an explicit rational into a
  linear combination of logarithms of small primes: unfold `negMulLog`, split
  the quotient with `Real.log_div`, express `b` (and composite `a`) as prime
  powers, apply `Real.log_pow`/`Real.log_mul`, then `push_cast` and `ring`.
- **Seen:** eight private lemmas in
  `TNLean/MPS/Examples/CorrelatedFlip/FlipWeights.lean`
  (`negMulLog_quarter` through `negMulLog_nine_128ths`) (2026-08-21).
- **Abstraction (proposed):** one lemma computing
  `negMulLog ((a : ℝ) / 2 ^ k)` from the prime factorization of `a`, or a
  small simp set bundling `negMulLog`, `Real.log_div`, `Real.log_pow`, and
  `Real.log_mul` with the needed positivity side conditions.
- **Notes:** all occurrences are presently in one file, below the two-file
  promotion threshold. The sibling exact-entropy statements in
  `TNLean/MPS/Examples/BinaryCycle/Entropy.lean` keep `negMulLog` values
  unexpanded, so no second file uses the pattern yet.

### Hermitian extraction from a finite-order channel eigenvector — candidate
- **Pattern:** from `E X = μ • X`, `X ≠ 0`, `μ ≠ 1`, and `μ ^ p = 1`,
  use trace preservation and the Hermitian parts `X + Xᴴ` and
  `Complex.I • (Xᴴ - X)` to obtain a nonzero Hermitian trace-zero fixed point
  of `E ^ p`.
- **Seen:** 2 occurrences before compatibility reduction (2026-08-20):
  `Kraus.exists_hermitian_ne_zero_trace_zero_pow_fixedPoint` and
  `MPSTensor.exists_hermitian_ne_zero_trace_zero_pow_fixedPoint`.
- **Abstraction (proposed):** retain the channel-native Kraus theorem as the
  proof owner; the transfer-map statement is definitionally the same and adds only the positive-semidefinite
  consequence required by its established conclusion.
- **Notes:** the generic theorem keeps the Hermitian-part construction private.
  The compatibility reduction should preserve the public MPS statement while
  removing its second implementation.

### quasi-local translation laws in automorphism-group form — candidate
- **Pattern:** convert translation composition, symmetry, and identity laws from
  `StarAlgEquiv.trans`, `StarAlgEquiv.symm`, and `StarAlgEquiv.refl` into group
  multiplication, inverse, and one before applying `Commute` closure lemmas.
- **Seen:** six short `StarAlgEquiv.aut_mul` / `aut_inv` / `aut_one` conversions
  at five call sites, all in `TNLean/QCA/Automorphism/TranslationCovariance.lean`, before the
  call-site simplification (2026-08-16).
- **Abstraction:** the reusable public laws `SpinChain.quasiLocalTranslation_mul`,
  `SpinChain.quasiLocalTranslation_inv`, and `SpinChain.quasiLocalTranslation_one`
  are available in `TNLean/QCA/QuasiLocal/QuasiLocalTranslation.lean`.
- **Notes:** automorphism multiplication reverses `StarAlgEquiv.trans`, so
  `quasiLocalTranslation d a * quasiLocalTranslation d b` translates by `b + a`.
  The five motivating call sites now use the public laws, but the pattern remains
  below the cross-file promotion threshold. Reconsider its ledger status only if
  the conversion recurs independently in another file.

### flattened-pair reconstruction from quotient and remainder — candidate
- **Pattern:** rewrite `ij : Fin (d * d)` as
  `finProdFinEquiv (ij.divNat, ij.modNat)` using
  `(finProdFinEquiv.apply_symm_apply ij).symm` before simplifying a flattened
  pair operation.
- **Seen:** 3 occurrences across `TNLean/MPS/Operator/Product/PhysicalAdjoint.lean` and
  `TNLean/MPS/MPU/CanonicalForm/PhysicalAdjointCanonicalForm.lean` after the physical-pair
  equivalence deduplication (2026-08-13); the latter contributes one occurrence.
- **Abstraction (proposed):** add a low-level simp lemma such as
  `finProdFinEquiv_divNat_modNat` near the shared flattened-index definitions,
  then replace all occurrences together.
- **Notes:** Promotion would require editing established MPDO code outside the
  narrow CFII review-fix scope. Record the repeated goal now and refactor the
  complete set in one low-level follow-up rather than adding a leaf-local helper.

### concrete numeric gauge with an explicit inverse — candidate
- **Pattern:** a concrete invertible numeric matrix is packaged as an element of
  `GL n ℂ` through `Matrix.GeneralLinearGroup.mkOfDetNeZero`, after which the
  inverse coordinate is recovered by building a second `mkOfDetNeZero` for the
  inverse, proving the product is one through `Units.ext`, and rewriting with
  `inv_eq_of_mul_eq_one_right`.
- **Seen:** 2 occurrences (2026-09-19), in
  `TNLean/MPS/Examples/BondTwoSingleton/BondTwoSingletonGramBoundary.lean` and
  `TNLean/MPS/Examples/MPDOCounterexamples/PositiveMinimalRealizationCounterexample.lean`; both now use
  the structure form below.  Seven further `mkOfDetNeZero` gauges in
  `TNLean/MPS/Examples/` keep their present form, where the saving is at most one
  or two lines.
- **Abstraction (proposed):** no new declaration is needed.  Supply the inverse
  directly, `where val := M; inv := N; val_inv := h; inv_val := mul_eq_one_comm.mp h`,
  after which both coordinate lemmas are `rfl` and no determinant lemma is
  required.
- **Notes:** scoped to concrete numeric gauges.  Where the matrix is abstract and
  only its determinant is known, as in the renormalization fixed-point modules,
  `mkOfDetNeZero` remains the only available construction.

### diagonal normalized-ancilla sum collapse — candidate
- **Pattern:** collapse the doubled sum for `normalizedDiagonalLift` by using
  `Finset.sum_eq_single` to retain the diagonal ancilla letter `(a, a)`, then
  cancel the resulting normalization with
  `(x : ℂ) * (Real.sqrt x : ℂ)⁻¹ * (Real.sqrt x : ℂ)⁻¹ = 1` for `0 < x`,
  closed by `Complex.ofReal_sqrt_inv_mul_self` since 2026-09-23.
- **Seen:** 2 occurrences in `TNLean/MPS/MPU/CanonicalForm/PhysicalAncilla.lean`:
  `MPOTensor.transferMap_normalizedDiagonalLift` (lines 160--182), for
  `A ij * X * (A ij)ᴴ`, and
  `MPOTensor.leftCanonical_normalizedDiagonalLift` (lines 224--245), for
  `(A ij)ᴴ * A ij`.
- **Abstraction (proposed):** if a third occurrence appears, extract the
  lowest-sufficient helper lemma shared by both matrix-product orientations;
  do not introduce a tactic solely for this pattern.
- **Notes:** Use when a sum over the normalized diagonal ancilla alphabet has
  off-diagonal terms that simplify to zero, every surviving diagonal term has
  the same matrix factor, and `0 < x` permits cancellation of the two
  inverse-square-root scalars against the ancilla cardinality. This is below
  the rule-of-three promotion threshold.

### positive-part support-projection trace estimate — candidate
- **Pattern:** for a positive linear map `T` and Hermitian `H`, decompose
  `T H = T H⁺ - T H⁻`, obtain the support projection `P` of `(T H)⁺`, and
  chain the trace estimate:
  ```lean
  have hTp : (T H⁺).PosSemidef := ...
  have hTm : (T H⁻).PosSemidef := ...
  have hX : (T H).IsHermitian := isHermitian_map_of_positive hpos hH
  have hdecomp : T H = T H⁺ - T H⁻ := ...
  obtain ⟨P, hPpsd, hPle, hPmul⟩ : ... := ...
  calc (((T H)⁺).trace).re
      = ((P * T H).trace).re := by rw [hPmul]
    _ = ((P * T H⁺).trace).re - ((P * T H⁻).trace).re := ...
    _ ≤ ((P * T H⁺).trace).re := ...
    _ ≤ ((T H⁺).trace).re := ...
  ```
- **Seen:** 2 occurrences in `TNLean/Analysis/TraceNormContractivity.lean`:
  `re_trace_posPart_map_le` (trace-preserving case) and
  `re_trace_posPart_map_le_of_scaledTrace` (scaled-trace case) before
  factoring (review on 2026-08-09).
- **Abstraction:** `Matrix.re_trace_posPart_map_le_aux` in
  `QICLean/Analysis/TraceNorm/TraceNormContractivity.lean` (QICLean dependency) isolates the shared
  projection-chaining estimate; both source-facing lemmas are now
  one-`calc`-block corollaries.
- **Notes:** the abstraction removes ~15 duplicated proof lines from each
  caller.  The two callers differ only in the final trace-identity step
  (trace preservation vs. scaled trace), which remains in the thin
  wrappers.  Mark as promoted if a third call site appears.

### shifted trace moments under matrix powers — candidate
- **Pattern:** turn a trace-moment hypothesis for exponents greater than one
  into an all-positive trace-moment hypothesis for a matrix power:
  ```lean
  intro k hk
  rw [← pow_mul]
  exact h (m * k) (hm.trans_le (Nat.le_mul_of_pos_right m hk))
  ```
- **Seen:** two occurrences: the target-one theorem
  `Matrix.forall_trace_pow_pow_eq_one_of_forall_trace_pow_eq_one_of_one_lt` in
  `TNLean/Algebra/ShiftedTracePowerSpectrum.lean` and the target-zero theorem
  `Matrix.forall_trace_pow_pow_eq_zero_of_forall_trace_pow_eq_zero_of_one_lt` in
  `TNLean/Algebra/ShiftedZeroTraceNilpotent.lean` (review on 2026-08-09).
- **Abstraction:** if a third occurrence appears, promote a lemma generalized
  over the common target value `c : ℂ`, then rewrite both current call sites.
- **Notes:** This is the second occurrence, below the rule-of-three promotion
  threshold; retain the explicit source-facing target-one and target-zero
  theorems until another consumer fixes the useful general statement.

### rectangular complement expansion — candidate
- **Pattern:** expand a rectangular remainder by associativity:
  `Q * (1 - L * Q) * L = Q * L - (Q * L) * (Q * L)`.
- **Seen:** two occurrences: `rectangular_remainder_eq_mul_sub_sq` in
  `TNLean/MPS/Examples/SpanningSectors/ActiveSectorSpanningCounterexample.lean` and
  `caseI_rectangular_remainder_eq_zero_of_literal_ZCL` in
  `TNLean/MPS/MPDO/CyclicActiveSector/LemmaC5CaseI.lean` (review on 2026-08-08).
- **Abstraction:** if a third occurrence appears, promote the expansion to a
  general rectangular-matrix lemma over a nonunital nonassociative ring with
  the finite-index assumptions needed for matrix multiplication.
- **Notes:** Below the rule-of-three promotion threshold; keep the explicit
  calculation so each application exposes the relevant opposite product.

### stationary-sector rank-one physical probes — candidate
- **Pattern:** choose the trace-one stationary state of an irreducible
  left-canonical sector, realize rank-one inserted maps by physical
  observables, identify them by linear-map extensionality, and remove a
  complementary transfer gap by the stationary-state fixed-point equation.
- **Seen:** two occurrences in `TNLean/MPS/RFP/ZCLReverse.lean`, in
  `not_isPositiveGapPhysicalCID_basisDirectSum_of_basis_spectral_pair` and
  `exists_basis_physicalObservables_expectation_eq_trace_mul_transferMap_pow`
  (pattern scan and review on 2026-07-30).
- **Abstraction:** proposed helper lemma returning the two physical
  observables together with the composed direct-sum rank-one-map identity.
- **Notes:** this remains below the rule-of-three promotion threshold. The
  two callers use different terminal data: a spectral eigenmatrix in the
  contradiction argument and arbitrary trace-pairing probes in the
  zero-Jordan repair.

### positive-map resolvent distribution — candidate
- **Pattern:** distribute a positive linear map and a nonnegative real scalar
  through the shifted-resolvent difference, commute the scalar identity shift,
  and normalize the resulting module expression.
- **Seen:** 2 occurrences in
  `QICLean/Channel/Schwarz/OperatorJensenAux.lean`:
  `positiveMap_rpowIntegrand₀₁_jensen` and
  `positiveMap_rpowIntegrand₁₂_jensen`.
- **Abstraction:** a shared algebraic lemma parameterized by the exponent
  identities for the concave and convex integrands, if a third occurrence
  appears.
- **Notes:** Below the rule-of-three promotion threshold; keep the explicit
  rewrites until another consumer fixes the common statement's useful shape.

### invariant-subspace two-block fork — candidate
- **Pattern:** the general and strict invariant-subspace decompositions repeated the
  spectral split, block construction, and MPV calculation.
```
spectral split → block extraction → MPV calculation
spectral split → block extraction → MPV calculation → strict bounds
```
- **Seen:** 2 full proof paths in
  `TNLean/MPS/Tensor/DirectSum/InvariantSubspaceDecomp.lean`; no further occurrence is
  currently identified, so this remains below the promotion threshold.
- **Abstraction:** the implemented private semantic construction
  `exists_twoBlock_decomp_of_lowerZero_aux`; the strict public theorem adds only
  positivity and arithmetic for the strict dimension bounds.
- **Notes:** The local helper is retained because it removes two long proof paths without
  adding a public interface. Counting proof lines inclusively from `:= by` through the
  final proof line, the two public implementations had 307 + 243 = 550 lines. The shared
  construction and two projections have 342 + 4 + 8 = 354 lines, a net reduction of 196
  lines (35.6%). Both public theorem statements are unchanged.

### product_span_transport — candidate
- **Pattern:** transport membership in the span of fixed-length products through
  a linear map that preserves the identity and the relevant products, using
  `Submodule.span_induction` with separate generator, zero, addition, and scalar
  cases.
- **Seen:** 2 occurrences: the reindexing step in
  `IsPositiveMap.tracePreserving_of_traceNonincreasing_of_fixed_product_span`
  and the block-diagonal step in
  `IsPositiveDirectSumMap.tracePreserving_of_traceNonincreasing_of_fixed_product_span`
  (2026-07-19). This is below the rule-of-three promotion threshold.
- **Abstraction (proposed):** a lemma transporting a product-span membership
  statement through a linear map, parameterized by the product-compatibility
  equation. Scout Mathlib's `Submodule.map_span` and `Submodule.map_mono` API
  before introducing a project lemma.
- **Notes:** The two current instances use matrix reindexing and block-diagonal
  embedding. Record before a third coordinate-transport proof appears; confirm
  that their product-family goal shapes agree before promotion.

### clm_norm_instances — candidate
- **Pattern:**
  ```
  letI : NormedAddCommGroup (V →L[ℂ] V) := ContinuousLinearMap.toNormedAddCommGroup
  letI : SeminormedRing (V →L[ℂ] V) := ContinuousLinearMap.toSeminormedRing
  letI : NormedRing (V →L[ℂ] V) := ContinuousLinearMap.toNormedRing
  letI : NormedSpace ℂ (V →L[ℂ] V) := ContinuousLinearMap.toNormedSpace
  letI : NormedAlgebra ℂ (V →L[ℂ] V) := ContinuousLinearMap.toNormedAlgebra
  ```
- **Seen:** 4 occurrences (`TNLean/MPS/Transfer/Spectrum/QuantitativeGap.lean:94`,
  `TNLean/MPS/Transfer/Spectrum/MPVOverlapTrace.lean:48`,
  `TNLean/MPS/CanonicalForm/RenormalizationFixedPoint/BNTOrthogonality.lean:453`,
  `TNLean/MPS/Transfer/Correlation/StringOrderDefs.lean:230`, the last with the carrier
  spelled out instead of abbreviated).
- **Abstraction (proposed):** not a tactic — investigate why these instances
  need `letI` at all (likely an instance-resolution gap); either fix the
  underlying instance visibility once in a shared file, or provide a
  `clm_norm_instances` macro expanding to the block.

### filter_sum_split — candidate
- **Pattern:**
  ```
  · refine Finset.sum_congr rfl (fun η hη => ?_)
    rw [Finset.mem_filter] at hη
    rw [if_pos hη.2]
  · refine Finset.sum_eq_zero (fun η hη => ?_)
    rw [Finset.mem_filter] at hη
    rw [if_neg hη.2, smul_zero]
  ```
- **Seen:** 2 verified occurrences in `TNLean/PEPS/`
  (`RegionBlock/UnionInjectivityGeneral.lean:492`,
  `TorusWindowChain4.lean:242`).
- **Abstraction (proposed):** a lemma of the shape
  `∑ η in s.filter p, (if p η then f η else 0) • g η = ...` — scout
  Mathlib's `Finset.sum_filter` / `Finset.sum_ite_of_true` family first.

### two_positive_bilinear_checks — candidate
- **Pattern:** alternating `· intro i / simp` and
  `· intro i u v / simp [mul_assoc, mul_add]` blocks discharging
  bilinearity side goals.
- **Seen:** 9 occurrences, all in `QICLean/Channel/Schwarz/TwoPositive.lean`
  (lines 359-396).
- **Abstraction (proposed):** single-file duplication — restructure the
  underlying definition to take a bundled bilinear map, or a local
  `macro`/`have` inside the file. Below cross-file threshold; promote only
  if the pattern escapes `TwoPositive.lean`. Note: `grind` is unlikely to
  close these directly (matrix multiplication is noncommutative and its
  ring solver is commutative); the bundled-bilinear-map restructuring is
  the better bet.

### region_cover_union_cases — candidate
- **Pattern:**
  ```
  rcases Finset.mem_union.mp hcover with hrb | hc
  · rcases Finset.mem_union.mp hrb with hr | hbl
  · exact absurd hr hwnotred
  ```
- **Seen:** surviving examples in `TNLean/PEPS/RegionBlock/`
  (`CoarseThreeSiteCoherentFrame.lean:381`,
  `UnionInjectivityGeneral.lean:95`, `UnionInjectivityGeneral.lean:121`).
- **Abstraction (proposed):** a case-elimination lemma on the three-region
  cover (membership in red/blue/crossing regions) stated once in the
  RegionBlock development.

### spectral_double_sum_continuity — candidate
- **Pattern:**
  ```
  apply continuousOn_finsetSum Finset.univ
  intro i _
  apply continuousOn_finsetSum Finset.univ
  intro j _ t ht
  have ht0 : 0 < t := ht
  have hα : 0 < α i := hA.eigenvalues_pos i
  have hβ : 0 < β j := hB.eigenvalues_pos j
  have hden : α i + t * β j ≠ 0 := by positivity
  ```
- **Seen:** 3 occurrences in
  `TNLean/Analysis/RelativeEntropyResolventIntegral.lean` (lines 608, 637,
  and 846 in the initial scan).
- **Abstraction (proposed):** a local lemma reducing continuity of a finite
  spectral double sum on `(0, ∞)` to continuity of one summand, while supplying
  positivity of the two eigenvalues and nonvanishing of
  `α i + t * β j`.  The repetition is presently confined to one file, so
  retain it as a candidate rather than adding a general tactic.

### blocked_vertical_triple_sum_reassociation — candidate
- **Pattern:** reassociate the three finite sector sums in a blocked vertical expansion,
  then use `map_sum` for scalar multiplication to factor the inner coefficient sums:
  ```
  ∑ α, ∑ β, ∑ γ, c α β γ • O γ
    = ∑ γ, (∑ α, ∑ β, c α β γ) • O γ
  ```
- **Seen:** 2 occurrences in
  `TNLean/MPS/MPDO/Fusion/BNTFusionTensorClauseFromRFP.lean` and
  `TNLean/MPS/MPDO/AmbientSectorMaps/BNTAlgebraTensorClauseSpectrum.lean` (2026-07-22).
- **Abstraction (proposed):** first scout the finite-sum linear-map API for a general lemma
  factoring a doubly indexed scalar sum out of a fixed vector. This remains below the ordinary
  rule-of-three threshold, and no further occurrence is currently identified.
- **Notes:** Both uses combine `Finset.sum_comm` with two `map_sum` calls for
  `(smulAddHom ℂ _).flip`. Keep the explicit calculations until a third call site confirms that
  their coefficient and codomain shapes support a materially smaller shared statement.

### cpsv_matched_phase_coefficient_identity — candidate
- **Pattern:** rewrite two sector-decomposition state expansions through a matched phase
  bijection, then use eventual linear independence to identify their coefficients.
- **Seen:** 2 occurrences in
  `TNLean/MPS/FundamentalTheorem/Sectors/CoeffIdentity.lean` and
  `TNLean/MPS/MPDO/AmbientSectorMaps/BNTAlgebraTensorClauseSpectrum.lean` (2026-07-22).
- **Abstraction (proposed):** generalize `coeff_identity_via_matched_mpv_phase` to accept
  eventual linear independence of the chosen basis directly, while retaining its current
  `IsBNTCanonicalForm` wrapper for existing consumers.
- **Notes:** The existing theorem cannot be reused by the MPDO spectrum proof: it requires
  `IsBNTCanonicalForm`, whose left-canonical and weight-normalization fields are absent from
  the source-faithful `IsCPSVBasisOfNormalTensors` contract. The MPDO proof already reuses the
  lower-level `coefficient_eventually_eq_of_eventually_linearIndependent` lemma. Keep this as
  a candidate until another consumer justifies widening the public coefficient-identity API;
  do not add stronger hypotheses merely to reuse the existing wrapper.

### square_interior_edge_translate — candidate
- **Pattern:** given `NormalSquareInteriorEdgeDatum e`, case-split horizontal/vertical,
  extract interior-margin hypotheses (`IsNormalSquareHorizontalEdgeInteriorMargins` /
  `IsNormalSquareVerticalEdgeInteriorMargins`), rewrite `e` to the translated-edge form
  (`normalSquareHorizontalTranslatedEdge` / `normalSquareVerticalTranslatedEdge`) via
  `normalSquareHorizontalTranslatedEdge_sub_eq_rightEdge` /
  `normalSquareVerticalTranslatedEdge_sub_eq_upEdge`, and dispatch to the
  translated-edge version of the target statement.
- **Seen:** 2 occurrences (2026-07-24):
  `TNLean/PEPS/FundamentalTheorem/Normal/NormalSquareInteriorAbsorbedFamily.lean:84-104` (absorbing gauge),
  `TNLean/PEPS/FundamentalTheorem/Normal/NormalSquareUnconditionalFundamentalTheorem.lean:118-190` (per-edge bond-dimension equality).
- **Abstraction (proposed):** a lemma of shape
  `NormalSquareInteriorEdgeDatum.translatedDispatch` taking the horizontal and vertical
  continuations, or a helper that rewrites the edge and exposes the translated-coordinate
  hypotheses.  Below the rule-of-three promotion bar.
- **Notes:** the two occurrences differ in the continuation: one calls the absorbing-gauge
  functions, the other constructs blocking data and applies `bondDim_apply_eq_of_blockingData`.
  Before promotion, verify that the resulting type families (gauge existence vs. bond-dimension
  equality) can be unified under a single dispatch lemma without bloating the argument list.

### disjoint-region crossing geometry case-split — candidate
- **Pattern:** for a crossing edge between two disjoint regions of a three-block
  partition, four-way `rcases` on the two boundary-edge disjunctions, dispatching the
  two same-endpoint impossible branches by `absurd` via partition disjointness and the
  two live branches by pinning each endpoint into the two crossing regions to exclude
  incidence to the third.
- **Seen:** ≥4 occurrences across ≥2 files (2026-07-25):
  `RegionBlock/CoarseThreeSite5.lean` (`isCrossing_rb_of_incident`,
  `isCrossing_rc_of_incident`, `isCrossing_bc_of_incident`,
  `not_isRegionIncidentEdge_blue_of_crossing_rc`),
  `RegionBlock/CoarseThreeSite9.lean:77` (`not_isRegionIncidentEdge_complement_of_crossing_rb`),
  plus the `UnionInjectivity.lean:337` / `UnionInjectivityGeneral2.lean:311` mirror pair
  (`not_isRegionIncidentEdge_complement_of_blueRedCrossing`).
- **Abstraction (proposed):** one lemma per shape over an abstract three-piece
  partition — `isCrossingEdge_of_incident` (incident to both of two disjoint regions ⇒
  crossing) and `not_isRegionIncidentEdge_of_isCrossingEdge` (crossing between two
  regions disjoint from a third ⇒ not incident to the third) — with the region-frame
  API (`ManyBody.IsRegionIncidentEdge`, `IsCrossingEdge`) already shared. Recorded rather than
  promoted in the triMerge migration PR: the `IsCrossingEdge`-hypothesis restate
  (sharing the `CoarseThreeSite9` derivation shape) was applied there, but unifying the
  six sites needs a partition-with-regions hypothesis bundle common to
  `CoarseThreeSite5/9` and the `UnionInjectivity*` geometry, which is a design
  decision for the #4522 interface arc.
- **Notes:** the incident⇒crossing and crossing⇒non-incident directions are mutually
  inverse facts about the same four-way case split; promote both directions together
  or not at all. The `UnionInjectivity*` sites may be subsumed by the planned
  `NormalEdgeBlockingData.toThreeBlockGeometry` mirror-kill (see #4522), which would
  change the occurrence count before any promotion.

### continuous nonnegative function with zero integral — candidate
- **Pattern:** on the open positive half-line, turn pointwise nonnegativity into an
  almost-everywhere inequality, use integrability and a zero integral to obtain
  almost-everywhere vanishing, then use continuity and
  `Measure.eqOn_open_of_ae_eq` to obtain pointwise vanishing.
- **Seen:** 2 occurrences across 2 files:
  `QICLean/Entropy/Recovery/WeylRelativeEntropyIntegral.lean` in
  `weyl_sourceB_defect_eq_zero_of_gap_eq_zero`, and
  `QICLean/Entropy/Relative/SupportRelativeEntropyGap.lean` in
  `supportSourceBDefect_eq_zero_of_relativeEntropy_sum_eq` (2026-07-27).
- **Abstraction (proposed):** a measure-theoretic lemma taking `IntegrableOn f (Ioi 0)`,
  `ContinuousOn f (Ioi 0)`, nonnegativity on `Ioi 0`, and zero restricted integral,
  and returning `EqOn f 0 (Ioi 0)`.
- **Notes:** Below the rule-of-three threshold. Keep the application-specific integrand
  definitions and the subsequent arithmetic that isolates the source-\(B\) defect
  outside the eventual helper.

### right-support range witness for a left--right operator — candidate
- **Pattern:** factor the left--right operator through the right-support
  projection and the shifted relative-modular resolvent, construct
  `P R⁻¹ D y` for a `P`-fixed vector `y`, and use the witness to show that
  the support projection of the left--right operator fixes `y`.
- **Seen:** 2 occurrences in
  `QICLean/Entropy/Relative/SupportLeftRightRelativeModular.lean`, in
  `supportRightProj_mul_supportLeftRightSupportProj_eq` and
  `supportLeftRightSupportInv_mulVec_sourceB_eq_projected_relativeModular`
  (2026-07-27).
- **Abstraction (proposed):** a range-inclusion lemma stating that the range
  of `1 ⊗ P_Bᵀ` is contained in the range of
  `A ⊗ 1 + t(1 ⊗ Bᵀ)` for `t > 0`, with the projection-absorption identity
  and the one-pair source solution as consumers.
- **Notes:** Below the rule-of-three threshold. Keep the explicit witness in
  both proofs until another independent consumer establishes the promotion
  threshold; the surrounding conclusions and final generalized-inverse
  calculation differ.

### general cyclic-forward step offset — candidate
- **Pattern:** for `i : Fin N` and a step `r`, identify the offset of `i` from
  its `r`-step cyclic forward successor:
  ```lean
  (i.val + N - (MPSTensor.cyclicForwardSite i r).val) % N = (N - (r % N)) % N
  ```
- **Seen:** zero current call sites require `r > 1`; this candidate records a
  source- and blueprint-motivated generalization, not repeated unabstracted code.
- **Abstraction (proposed):** a `cyclicForwardSite_step_offset` lemma generalizing
  `MPSTensor.cyclicForwardSite_one_offset`, explicitly below the promotion threshold.
- **Notes:** the completed one-step lemma is the precedent already reused by
  `cyclicRestrictₗ_restrictFirst`, `replaceWindow_three_replaceWindow_two_right`,
  and `offset_from_finRotate`; these sites do not count toward this candidate's
  promotion. Under the offset convention in blueprint remark
  `rem:cyclic_window_operators`, the proposed identity is the offset of the old
  starting site from the new start of an `r`-step-shifted cyclic window:
  $\delta_{\mathrm{cyclicForwardSite}\,i\,r}(i)
  = (N - (r \bmod N)) \bmod N$.

### eventual near-spectral-radius geometric bound — candidate
- **Pattern:** from `spectralRadius ℂ a < r`, derive
  `∀ᶠ n in Filter.atTop, ‖a ^ n‖₊ < r ^ n` by combining Gelfand's formula
  `spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius` with
  `filter_upwards` on `gelfand.eventually (eventually_lt_nhds hr)` and
  `Filter.eventually_gt_atTop 0`, then clearing the `n`-th root via
  `ENNReal.rpow_inv_lt_iff` and `ENNReal.rpow_natCast`.
- **Seen:** 2 occurrences: `have hev` in
  `geometric_bound_of_spectralRadius_lt_one` and `have hev` in
  `pow_tendsto_zero_of_spectralRadius_lt_one`, both in
  `TNLean/Analysis/SpectralRadiusPowerDecay.lean`, after their layer-0
  relocations (PR #6570 and issue #6585).
- **Abstraction (proposed):** an `eventually_nnnorm_pow_lt_pow_of_spectralRadius_lt`
  lemma in `TNLean/Analysis/SpectralRadiusPowerDecay.lean`, taking
  `{A : Type*} [NormedRing A] [CompleteSpace A] [NormedAlgebra ℂ A] (a : A) {r : ℝ≥0}
  (hr : spectralRadius ℂ a < r)` and returning the eventual bound; both current
  call sites would discharge their local `have` block with one application
  (the geometric-bound site at `A := V →L[ℂ] V`).
- **Notes:** below the rule-of-three threshold (two occurrences); promote on
  the next independent occurrence. Both current occurrences are already in
  `TNLean/Analysis/SpectralRadiusPowerDecay.lean`, so the deferral rests on the
  occurrence count alone, not on any import cost.

### physical-slice support equality at tensor entries — candidate
- **Pattern:** pass from a matrix identity involving `physicalSlice K β α` to
  the corresponding identity of tensor-valued sums by applying the matrix
  equality at physical indices and simplifying `Matrix.mul_apply`:
  ```lean
  ext β α
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simpa [physicalSlice, Matrix.mul_apply] using
    congrFun (congrFun (hP β α) i) j
  ```
- **Seen:** 3 occurrences in
  `TNLean/MPS/MPDO/BNTSectors/BNTChannelComposition.lean`, in the proofs of
  `firstSiteMatrix_mul_physCloseN_of_mul_physicalSlice`,
  `firstSiteMatrix_mul_physCloseN_eq_zero_of_mul_physicalSlice_eq_zero`, and
  `physCloseN_mul_firstSiteMatrix_of_physicalSlice_mul`.
- **Abstraction (proposed):** left- and right-multiplication lemmas expressing
  the entries of a physical-slice identity as sums of scalar multiples of the
  tensor matrices. The zero conclusion should be a specialization of the left
  lemma rather than a separate argument.
- **Notes:** the three occurrences lie in one file. Promote when a second file
  needs the same entry-extraction step, choosing the weakest pair of algebraic
  lemmas that covers both multiplication orientations.

### star preserves the complex norm — candidate
- **Pattern:** `simpa only [RCLike.star_def, RCLike.norm_conj]` to close a goal of the
  form `‖star μ‖ = 1` or `‖star μ‖ ≤ 1` from `‖μ‖ = 1` or `‖μ‖ ≤ 1`.
- **Seen:** 5 occurrences in `TNLean/Channel/Peripheral/AdjointSpectrum.lean` before
  the 2026-08 adjoint-spectrum cleanup, 3 of them newly written in that PR.
- **Abstraction (proposed):** Mathlib's `norm_star : ‖star a‖ = ‖a‖` (a `simp` lemma on
  any `NormedStarGroup`, and `ℂ` is one) closes each of these directly; no new TNLean
  declaration is needed, only the call-site substitution.
- **Notes:** all five occurrences in `AdjointSpectrum.lean` were replaced by `norm_star`
  in the same cleanup. Two further call sites of the two-lemma idiom remain outside this
  file's scope, `TNLean/MPS/RFP/CPSVCanonicalForm.lean:124` and
  `TNLean/Channel/Determinant/HeisenbergDual.lean:103`; a follow-up sweep can retire this
  candidate once those are also converted to `norm_star`.

### closed-chain Schur factorization of a matrix product operator — candidate
- **Pattern:** prove positivity of the operator generated on a ring by an
  explicit tensor by (i) defining the cyclic bond-matching condition together
  with its rank-one indicator matrix, proved positive semidefinite as an outer
  product of the indicator vector with itself; (ii) proving an entrywise
  closed-chain formula in which the indicator multiplies a product of one-site
  factors; (iii) proving that the corresponding Kronecker power is positive
  semidefinite by induction, peeling the last site off with the
  last-coordinate equivalence and using that a Kronecker product of positive
  semidefinite matrices is positive semidefinite; and (iv) assembling with the
  Schur product theorem and a nonnegative scalar.
- **Seen:** 2 occurrences: `R_isMPDO` in
  `TNLean/MPS/Examples/Dimer/RescalingStableLengthDependentRFP.lean` and `T_isMPDO` in
  `TNLean/MPS/Examples/Dimer/TwistedDimerDensityOperator.lean` (2026-09-02).
- **Abstraction (proposed):** if a third such tensor appears, extract a
  positivity criterion parameterized by the local bond-matching relation and
  the local factor, and specialize the existing proofs to it.
- **Notes:** the two current instances differ in the shape of the local factor
  (a single two-by-two matrix against a sum of two four-by-four Kronecker
  powers proved positive semidefinite together with their difference), so a
  common criterion would have to abstract over that as well.  Below the
  rule-of-three promotion threshold.

### matrix-unit tensor word and closed-chain expansions — candidate
- **Pattern:** multiply a matrix-unit tensor letter into a matrix unit, induct
  along two words using the open bond-matching condition, then take the trace
  and split on the wraparound match to obtain a cyclic closed-operator entry
  formula.
- **Seen:** 2 occurrences across `TNLean/MPS/Examples/Dimer/TwistedDimerDensityOperator.lean`
  (`T_mul_single_sum`, `evalWord_T_ofFn`, `mpo_T_entry_formula`) and
  `TNLean/MPS/Examples/Dimer/TwistedDimerFlagSectors.lean` (`unitTensor_mul_single`,
  `evalWord_unitTensor_ofFn`, `mpo_unitTensor_apply`) (2026-09-02).
- **Abstraction (proposed):** if a third occurrence appears, extract a generic
  closed-chain formula for block-disjoint matrix-unit tensors and derive both
  existing calculations from it.
- **Notes:** the twisted-dimer tensor sums over two block labels, whereas a flag
  sector has one matrix unit per letter. A shared statement must retain this
  distinction rather than identifying the two tensor shapes. Below the
  rule-of-three promotion threshold.

### trace-one ambient block fixed matrix — candidate
- **Pattern:** from canonical-form-II data with one retained block and full
  support, rescale the block's diagonal positive fixed matrix to trace one,
  use the unit weight forced by the shifted transfer traces, and transport the
  rescaled matrix along the ambient block inclusion to a positive trace-one
  right fixed matrix of the ambient transfer map.
- **Seen:** two occurrences,
  `TNLean/MPS/CanonicalForm/SimpleMPU/TransferStabilization.lean` (the stabilized-power theorem)
  and `TNLean/MPS/MPU/CanonicalForm/ReducedCanonicalRepresentative.lean` (the reduced
  representative in the ambient diagonal gauge), recorded 2026-09-04.
- **Abstraction:** proposed lemma on canonical-form-II data producing the
  normalized block matrix together with its weighted-block fixed-point
  equation, leaving each call site to choose the ambient coordinates.
- **Notes:** below the promotion threshold at two occurrences. The two call
  sites differ in their conclusion: one keeps the original ambient
  coordinates and therefore cannot assert diagonality, while the other
  changes gauge to the block coordinates and can. Only the shared normalized
  block matrix and its fixed-point equation should be factored out.

---

### scalar multiple preserves block injectivity — partial migration (2026-11-15)
- **Pattern:** nonzero scalar multiplication preserves fixed-length block
  injectivity and algebraic normality.
- **Abstraction:** the existing `MPSTensor.isNBlkInjective_smul_iff` and
  `MPSTensor.isNormal_smul_iff` in `MPS/Tensor/Words/ScaledNormality.lean`.
- **Refactored occurrences:** the private `isNBlkInjective_smul_of_ne` and
  `isNormal_smul_of_ne` in `MPS/CanonicalForm/Periodic/Overlap/SectorMatch.lean`
  are removed; the normality consumer applies the existing equivalence.
  `TranslationInvariantUniqueness.isNBlkInjective_smul` remains in
  `MPS/FundamentalTheorem/FixedLength/TranslationInvariantUniqueness.lean` with three local
  consumers; their migration is still a candidate.
- **Notes:** this reuses existing mathematical lemmas and adds no abstraction
  below the promotion threshold. Net Lean delta: -40 lines, including the
  explicit import. Source-head PR CI passed on `cf8e9cf3`; the combined branch
  requires fresh validation. See `docs/audits/2026-11-15_comprehensive_simplification_audit.md`.

### rectangular reduction from local compression data — candidate
- **Pattern:** prove `MPSTensor.IsReduction B A V W` by
  `refine ⟨hVW, fun w ↦ ?_⟩` followed by `induction w` with `nil`, singleton,
  and `cons i (cons j w)` cases, the last one rewriting `B i * W * V * B j`
  to `B i * B j` and then splitting the caps off the two factors.
- **Seen:** one occurrence, in `MPOTensor.CZX.fusion_isReduction`
  (`TNLean/MPS/MPDO/CZX/CZXFusionTensors.lean`), recorded 2026-09-07.
- **Abstraction:** `MPSTensor.IsReduction.of_local_compression` in
  `TNLean/MPS/Tensor/Reduction/Reduction.lean`, taking `V * W = 1`, per-letter
  compression, and the two-letter reinsertion identity.
- **Notes:** below the rule of three, but the abstraction now sits beside the
  definition it constructs, so a second local-compression reduction reuses it
  instead of repeating the word induction.
  `MPOTensor.CZX.dressedAction_isReduction`
  (`TNLean/MPS/MPDO/CZX/CZXActionTensors.lean`) is not an occurrence: it obtains
  the all-word equation by absorbing the dressing into a nonempty acted word,
  not from per-letter data.

### periodic vector of a doubled-index view at an arbitrary pair letter — candidate
- **Pattern:** rewrite a periodic vector of `MPOTensor.toMPSTensor` at an arbitrary
  configuration of the pair alphabet into a matrix entry of the periodic operator, by first
  proving `(fun n => finProdFinEquiv ((ρ n).divNat, (ρ n).modNat)) = ρ` and then rewriting with
  `MPSTensor.mpv_toMPSTensor_pairConfig`.
- **Seen:** `MPOTensor.GroupFamily.IsRepresentation.sameMPV₂Pos_mulTensor` in
  `TNLean/MPS/CanonicalForm/SimpleMPU/GroupRepresentation.lean`, `TNLean/MPS/MPU/Representation/DaggerInverse.lean`,
  `TNLean/MPS/MPU/CanonicalForm/ReducedCanonicalRepresentative.lean`,
  `TNLean/MPS/MPDO/Entropy/NormalizedMPOProportionality.lean`,
  `TNLean/MPS/CanonicalForm/SimpleMPO/BNTLayerOrthogonality.lean`,
  `TNLean/MPS/MPDO/CommutingForm/FixedBondProductTensor.lean` (recorded 2026-09-17).
- **Abstraction:** `MPOTensor.mpv_toMPSTensor` in
  `TNLean/MPS/FundamentalTheorem/OperatorProduct/MPOProduct.lean`, which states the identity for an
  arbitrary pair configuration and needs no auxiliary equality of configurations.
- **Notes:** above the rule of three, but the existing call sites all sit upstream of the
  module where the general statement is first needed. Promoting means moving the statement
  beside `MPOTensor.toMPSTensor` in `TNLean/MPS/Operator/Defs.lean` and refactoring the six sites;
  that rebuild is large enough to deserve its own change.

### canonical form of normalized one-dimensional blocks — candidate
- **Pattern:** certify `IsBNTCanonicalForm` for a `SectorDecomposition` whose blocks are
  normalized tensors of bond dimension one with unit weights: linear independence of the block
  states from `mpv_of_dim_one` evaluated on constant words, `basis_distinct` by
  `not_gaugePhaseEquiv_of_dim_one` after a `cast_eq`, then `totalDim_*`, bijectivity of the
  copy coordinates by `sigma_eq_of_copyCoord_eq`, the ordering `(Equiv.ofBijective _ _).symm`,
  and `reindex_toTensor_*` by `toTensor_copyCoord` / `toTensor_copyCoord_of_ne`.
- **Seen:** 2 occurrences, `TNLean/MPS/Preparation/BlockSum/RepeatedBlockCounterexample.lean` and
  `TNLean/MPS/Preparation/BlockSum/OverlappingBlockCounterexample.lean` (recorded 2026-09-27).
- **Abstraction:** proposed lemma giving `IsBNTCanonicalForm` for a sector decomposition of
  normalized one-dimensional blocks with unit weights whose letters are pairwise distinguished
  by their zero patterns.
- **Notes:** below the rule of three; the two copies differ only in the literals.

### parent interaction from an explicit symmetric idempotent — candidate
- **Pattern:** identify a spin-chain local term, shifted and rescaled, with
  `parentInteraction A n`: prove a coordinate formula by `fin_cases` over the window,
  deduce from it that the operator is symmetric for the \(\ell^2\) pairing and idempotent
  (both by `ring` on the coordinates), match its kernel with `groundSpace A n` through the
  explicit constraint characterization, and close with
  `Submodule.eq_starProjection_of_mem_orthogonal` and `inner_withLpLinearEquiv_symm`.
- **Seen:** `MPSTensor.majumdarGhoshTerm_shift_eq_parentInteraction`
  (`TNLean/MPS/Examples/MajumdarGhosh/MajumdarGhoshLowerBound.lean`) and
  `MPSTensor.akltBondTerm_shift_eq_parentInteraction`
  (`TNLean/MPS/Examples/AKLT/AKLTPolynomialHamiltonian.lean`) (recorded 2026-09-27).
- **Abstraction (proposed):** a lemma `parentInteraction_eq_of_symm_idem_ker` taking a
  linear endomorphism `Q` of `NSiteSpace d n` that is symmetric for the coefficient
  pairing, idempotent, and has kernel `groundSpace A n`, and concluding
  `Q = parentInteraction A n`.
- **Notes:** two occurrences in two files, below the rule of three. The chain-level
  consequences that both examples also need (positivity of \(H+c\), the eigenvalue bound
  \(\mu\ge-c\), and the ground eigenspace as the parent kernel, from
  \(H+c=s\,H_{\mathrm{parent}}\)) are already shared lemmas in
  `TNLean/MPS/ParentHamiltonian/ParentInteraction/ShiftedParentHamiltonian.lean`, and the exchange
  interaction is the operator-family-generic `MPSTensor.spinExchange` of
  `TNLean/MPS/Examples/Spin/SpinOperator.lean`.

### endpoint contraction through a physical pairing — candidate
- **Pattern:** after `ext` and `simp only [leftAct, leftEndpoint, …]` (or the right-endpoint
  analogue), move the physical sum inside the two virtual sums and regroup the product so
  that the pairing `∑ c, Â c α β * C c γ δ` appears as a factor:

  ```lean
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  ```

- **Seen:** 4 occurrences in one file, in `leftAct_leftEndpoint`,
  `leftAct_leftEndpoint_eq_zero`, `rightAct_rightEndpoint` and
  `rightAct_rightEndpoint_eq_zero`
  (`TNLean/MPS/FundamentalTheorem/OperatorGroup/DomainWallString.lean`, lines 163, 186, 207 and 227;
  reported by `scripts/tactic_pattern_scan.py`, recorded 2026-09-27).
- **Abstraction (proposed):** a lemma rewriting
  `∑ c, (∑ α, ∑ β, x α β * Â c α β) * y c` as `∑ α, ∑ β, x α β * ∑ c, Â c α β * y c`, or
  one endpoint lemma parametrized by the value of the pairing, from which the four
  endpoint theorems follow by `simp`.
- **Notes:** all occurrences are in one file, below the rule of three (which asks for at
  least two files). Promote when a second module contracts an endpoint tensor against a
  physical pairing in the same way.

### canonical local space as the representative block sum — factored
- **Pattern:** compose `CPSVCanonicalFormData.groundSpace_eq_iSup_representatives` with the
  symmetric form of `groundSpace_toTensorFromBlocks_eq_iSup (fun _ ↦ 1) B (by simp) L`.
- **Seen:** 2 occurrences, in
  `TNLean/MPS/ParentHamiltonian/BlockGroundSpace/CanonicalBlockGroundSpaceAtInjectivityLength.lean` and
  `TNLean/MPS/ParentHamiltonian/Gap/CanonicalGapAtSimultaneousInjectivity.lean`.
- **Abstraction:** `CPSVCanonicalFormData.groundSpace_eq_toTensorFromBlocks_representatives`
  in `CanonicalBlockGroundSpaceAtInjectivityLength.lean`, the first file that needs it. The
  parent-Hamiltonian identity then follows from `parentHamiltonianES_eq_of_groundSpace_eq`.

### GHZ zero-image non-injectivity witnesses — candidate

- **Pattern:** choose virtual labels forcing one physical label to equal both 0 and 1,
  then use the resulting zero basis image to disprove injectivity.
- **Occurrences:** `ghzSiteTensor_not_linearIndependent` and
  `ghzPEPS_not_isVertexInjective` in `TNLean/PEPS/Examples/GHZ.lean`.
- **Count:** two occurrences in one file; below the promotion threshold.
- **Possible abstraction:** a bridge from linear independence of the four-leg
  site tensor to vertex injectivity of its torus realization, if another example
  repeats the construction.

### Transposed Kronecker gauge inverses — candidate

- **Pattern:** reduce block-diagonal inverse products to Kronecker products,
  combine factors with `Matrix.mul_kronecker_mul` and `Matrix.transpose_mul`,
  and cancel unit-valued gauges.
- **Occurrences:** the two pair-gauge inverse identities and four left/right
  tree-gauge inverse identities in `TNLean/MPS/Operator/Fusion/CompleteZipperFusionGauge.lean`.
- **Count:** six occurrences in one file; the two-file promotion threshold
  has not been reached.
- **Possible abstraction:** a transposed Kronecker inverse-pair lemma if a
  second module needs the same cancellation pattern.

### root-of-unity powers across a cyclic successor — candidate
- **Pattern:** simplify `Fin.val_add` and `Fin.val_one'`, then use
  `pow_eq_pow_mod`, `pow_succ`, and commutativity to prove
  `z ^ (k + 1).val = z * z ^ k.val` from `z ^ q = 1`.
- **Seen:** two occurrences in two files: `Fin.exists_stepOrbit_phases` in
  `QICLean/Algebra/Combinatorics/FinStepOrbit.lean` and the private `map_cyclic_sum` in
  `TNLean/MPS/CanonicalForm/Periodic/Blocking/Eigenvalues.lean` (2026-09-30).
- **Abstraction (proposed):** a cyclic-successor power lemma over a commutative
  monoid; below the three-occurrence promotion threshold.

### Unitary transport of left-canonical sums — candidate
- **Pattern:** expand the conjugate transpose of `U * A i * Uᴴ`, cancel the
  middle unitary pair, move the outer matrices through the finite sum, and
  use the original left-canonical identity.
- **Seen:** two occurrences in two files: the normalization proof in
  `exists_isLeftCanonical_blockTensor_eq_of_unitary_conj` in
  `TNLean/MPS/CanonicalForm/Periodic/Blocking/SectorPhaseBlocking.lean`, and
  `leftCanonical_of_unitary_block_intertwining` in
  `TNLean/MPS/MPU/CanonicalForm/VirtualUnitaryGauge.lean`.
- **Abstraction (proposed):** a left-canonical transport lemma for a unitary
  matrix intertwining two tensor families, if a third occurrence arises.
- **Notes:** the periodic application uses the inverse unitary orientation.
  Below the three-occurrence promotion threshold; no custom tactic introduced.

### Selecting and flattening prescribed orbit blocks — candidate
- **Pattern:** choose the prescribed periodic decomposition separately for each
  original block, flatten `(original block, orbit)` with `finSigmaFinEquiv`,
  and transport the weighted MPV identity through that enumeration.
- **Seen:** two occurrences in `IsIrreducibleForm.block` in
  `TNLean/MPS/CanonicalForm/Periodic/Blocking/IrreducibleFormBlocking.lean` and
  `weight_norm_and_dim_eq_of_blocked_sameMPV₂Pos` in
  `TNLean/MPS/FundamentalTheorem/Refinement/Normalization.lean` (2026-09-30).
- **Abstraction (proposed):** a family-level decomposition lemma returning
  the chosen blocks and dimension identities if a third consumer appears.
  The shared weighted-sum refinement is already a separate theorem.

### measurement-assisted GHZ protocol on two site layouts — candidate
- **Pattern:** the Example 1 protocol of arXiv:2103.13367 written twice: the
  outcome-consistency lemma, the corrections by outcomes and partial sums, and
  the product-state bookkeeping.
- **Seen:** two occurrences (2026-10-01):
  QICLean's `Circuit/Protocol/GHZ.lean`, formerly TNLean's
  `Circuit/Measurement/GHZ.lean` (interleaved single qudits of
  an open chain, `forall_succ_eq_iff`, `forall_add_ghzCorrection_eq_iff`) and
  `TNLean/MPS/Preparation/Circuit/WindowGHZ.lean` (registers of `r₁` sites inside
  blocks of a ring, `forall_cyclic_eq_zero_iff`).
- **Abstraction:** proposed: one protocol over an injective embedding of the
  system and ancilla sites and a label type `Cfg d r₁`, in an open and a
  cyclic form, with the outcome-consistency lemma over an additive group
  indexed by `Fin M`. The partial sums already share `Fin.partialSum`.
- **Notes:** below the rule of three; the layouts differ in the controlled
  shift between a register and its ancilla, which spans a block in
  `WindowGHZ.lean`.

### Scalar word-trace identities for Ising compression — candidate

- **Pattern:** introduce a local identity
  `trace (evalWord (c • A) w) = c ^ w.length * trace (evalWord A w)`
  by `Kraus.evalWord_smul`, `Matrix.trace_smul`, and `smul_eq_mul`, then
  use it to simplify the traces of the weighted target family.
- **Seen:** the local `hs` in `IsingWeightedTwist.lean` and `hscale` in
  `IsingThreeObjectTwist.lean` (2026-10-02).
- **Abstraction (proposed):** a word-trace form of the existing scalar word
  evaluation lemma, in QICLean beside `Kraus.evalWord_smul` if another
  development needs the same statement.
- **Notes:** two occurrences in two files, below the promotion threshold.
  The three-object calculation also needs simplification of the finite
  dependent dimensions before rewriting the trace expressions.

### finite block coordinates with zero complements — candidate
- **Pattern:** split active and zero block labels, decide the active label,
  derive the coordinate bounds with `omega`, and simplify the block inclusions
  and projections before proving the scalar entry identity.
- **Seen:** three coordinate cases in
  `TNLean/MPS/Examples/Ising/IsingThreeObjectGauge.lean` (2026-10-02).
- **Abstraction:** a coordinate lemma for regrouping active direct sums with
  one-dimensional zero complements, if a second example requires the same
  construction.
- **Notes:** bounds should be supplied before simplifying dependent matrix
  indices; exhaustive enumeration of all bond-coordinate pairs is unnecessary.

### Uniform expansion bounds under chronological composition — candidate (2026-10-15)

- **Pattern:** Induct on the number of stages while retaining the bounds on
  every stage below the current index; composition forms the conjunction of
  the preceding bound and the last stage's bound.
- **Seen:** `OriginalCircuit.isExpansionBounded_sequence` and
  `OriginalCircuit.isMonomialBounded_sequence` in
  `TNLean/Lattice/PartyCircuit/OriginalCircuitSequence.lean`, and formerly
  `DyadicProtocol.isExpansionBounded_chain` and
  `DyadicProtocol.isMonomialBounded_chain` in
  `TNLean/PEPS/Approximation/Protocol/DyadicProtocolCompression.lean`: four
  occurrences across two files.
- **Abstraction:** Done (2026-10-16). `DyadicProtocol.chain` is now
  `OriginalCircuit.sequence` of the protocol changes, and every `chain` lemma
  (counts, participation, participating sets, expansion and monomial bounds)
  is a one-line instance of the generic `sequence` lemma. Two inductions
  remain, both in `OriginalCircuitSequence.lean`. Before adding a further
  gate-expansion property, derive it from a common occurrence-wise
  description, as in the existing retained-memory entry.
- **Notes:** The gate and lifetime sum identities in the same module use the
  existing `Finset.sum_range_succ`; their elementary induction follows the
  recorded decision against abstracting finite-sum proof structure. No new
  tactic or global simplification rule is introduced.

### Margin and cell-side bounds of angular information — promoted (2026-10-21)

- **Pattern:** From `0 < a`, derive `0 < angularMargin a`,
  `angularMargin a < a / 100`, `0 < angularCellSide a` and
  `angularCellSide a < angularMargin a / 4` (and sometimes
  `angularCellSide a ≤ 1`) by unfolding `min a 1 / 200` and `/ 8`.
- **Seen:** `angularInformationBound_of_sublinearCollarBoundAt_le` in
  `PEPS/Approximation/Information/AngularInformationFromCollar.lean`, and
  `isAngularScale_of_bounds` and `isAngularScale_range_closed_le` in
  `PEPS/Approximation/Information/RangeAngularInformation.lean` (2026-10-21).
- **Promoted:** `angularMargin_cellSide_bounds` in
  `PEPS/Approximation/Information/AngularInformationFromCollar.lean` returns the five
  bounds from `0 < a`; the three proofs destructure it with `obtain`.

### Localization error of the regional reset filter — candidate (2026-10-21)

- **Pattern:** After the supported Gaussian buffer step, bound
  `‖W‖ * C * n * (1 + c * J * n * T) * exp (v * T - ⌈K (1 + b + log L)⌉ / 2)` by
  `C * (1 + c * J) * (1 + T₀) * exp (-10 b) * L ^ (-r)`, with `T = T₀ (1 + b + log L)`
  and `n ≤ L ^ 2` sites. First prove the polynomial bound
  `n * (1 + c * J * n * T) ≤ (1 + c * J) * L ^ 4 * (1 + T)` from `n ≤ L ^ 4 (1 + T)` and
  `c J n² T ≤ c J L ^ 4 (1 + T)`, combined by `add_le_add`. Then rearrange with `gcongr`
  and close with `GaussianFilter.localization_error_bound_of_parameter_constant`.
- **Seen:** 2 occurrences, `ManyBody.SquareInteraction.reset_localized_filter` in
  `PEPS/Approximation/DoubledHamiltonian/ResetUnitary.lean` (lines 167–221) and
  `ManyBody.PlaneInteraction.reset_localized_filter` in `PEPS/Approximation/DoubledHamiltonian/RangeResetUnitary.lean`
  (lines 144–201). The two blocks differ only in the constants: `L ^ 2` versus `Λ.card`, the
  crossing coefficient `8` versus `swapBoundaryCoefficient R`, the prefactor
  `squareLocalizationPrefactor` versus `2 * graphBallLocalizationPrefactor R`, and the
  velocity `squareLocalizationVelocity J` versus `graphBallLocalizationVelocity R (2 * J)`.
- **Abstraction:** a lemma over the site bound `n ≤ L ^ 2`, the prefactor `C > 0`, the
  crossing coefficient `c ≥ 0`, the velocity `v` and the radius `K` with
  `v T₀ + 15 + r ≤ K / 2`, which concludes the displayed inequality for any `‖W‖ ≤ 1`.
- **Notes:** promote at a third occurrence, for example a reset filter on another domain.

## Rejected

### A second indexed family of condensation-pair certificates — rejected (2026-10-29)

- **Examined:** the twelve split and four non-split entries in
  `MPS/Examples/Z2Z2/AnomalousCondensationZ2Z2Split.lean` and
  `AnomalousCondensationZ2Z2NonSplit.lean`, as requested in #7845.
- **Existing abstraction:** ten split entries use `MultiBlockCompression.ofEq`,
  two use `ofConjInt` with the shared sign gauge, and four use
  `ofScalarFlagFour`. Word traces, reductions and remainder nilpotency already
  follow from the common compression API. The eight intertwiner conclusions
  instantiate the shared left/right integer-minor criteria.
- **Data that remains:** split bond dimensions range over one and two. The
  four non-split entries all have dimensions `4 → 1` and retain the third flag
  coordinate; their targets are `e`, `-y`, `y`, and `-e`. Their left witnesses
  are respectively `[0,0,0,1]`, `[0,0,1,0]`, `[-1,0,0,0]`, and `[0,1,0,0]`.
  The gauges, inverses, conjugated letters and minor certificates vary with
  these entries. The flag positions themselves are not irregular.
- **Decision:** retain those explicit numerical certificates rather than add a
  four-way table selecting the same data under another indexed interface.
  The generic `Fin 4 × Fin 4` targets and their complete compression assembly
  already live in `AnomalousCondensationZ2Z2Defect.lean`; no assembly proof is
  missing from the explicit modules. Reconsider an indexed certificate family
  if a mathematical consumer needs one, rather than merely its four instances.
  The choice is recorded in each module's docstring. No proof body changes.

### Lower bound for a logarithmic cut budget — rejected (2026-10-19)

- **Pattern:** unfold a local expression `B = 1 + t` and prove `1 ≤ B` from
  `0 ≤ t`.
- **Seen:** three occurrences in `MPS/AreaLaw/Entropy/AreaLaw.lean`,
  `MPS/AreaLaw/Entropy/LogarithmicAreaLaw.lean`, and
  `MPS/AreaLaw/Approximation/MPSApproximation.lean`.
- **Abstraction:** all three arguments already apply Mathlib's
  `le_add_of_nonneg_right`; positivity supplies the nonnegative summand.
- **Notes:** the repeated lines instantiate an existing order lemma after
  unfolding a local abbreviation. A second local lemma or tactic would merely
  repeat that lemma, so no additional abstraction is introduced.

### Axiom allow-list fixtures — rejected (2026-10-12)

- **Pattern:** a `run_cmd` block in a `TNLeanTest/` fixture that checks a
  named declaration exists, collects its axioms with `Lean.collectAxioms`,
  and rejects anything outside `propext`, `Classical.choice` and
  `Quot.sound`.
- **Seen:** `TNLeanTest/WeakRectanglePartialRowEntropyAxioms.lean`,
  `TNLeanTest/PartyOutputCoordinatesAxioms.lean`,
  `TNLeanTest/ContinuityFixedCoefficientAxioms.lean`, and most other
  exact-name axiom fixtures under `TNLeanTest/`.
- **Reason:** each fixture is a standalone audit whose declaration list and
  allow-list should be readable in the file that CI runs. The block is a few
  lines of metaprogramming with no mathematical content; a shared command would
  move the allow-list out of the audited file without removing a proof
  obligation. Fixtures keep the explicit block.
- **Superseded (2026-10-28):** the fixtures themselves were deleted with the
  rest of `TNLeanTest/`, and new ones are no longer written
  (`docs/project_conventions.md`, "No test fixtures").

### Elementary set and finite-sum proof structure — rejected (2026-10-02)

- **Pattern:** The three-line sequences `ext x; constructor; intro hx` and
  `rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro θ _`.
- **Seen:** Three occurrences of each in the completed PEPS geometry and
  physical-density batch, across `IntegerCellNoHoles`, `TorusRegionRealization`,
  `RegularPhysicalCutTransfer`, and `TorusControlledBoundaryDensity`.
- **Reason:** Set extensionality, sum exchange, and elementwise sum equality
  are already expressed by the standard tactics and Mathlib lemmas. The
  subsequent arguments have different mathematical hypotheses and conclusions.
  Bundling these elementary steps would hide proof structure without sharing
  a mathematical assertion. The longer geometry and spectral arguments have
  separate promoted lemmas recorded above.
- **Creation-inclusive review:** a fresh 126-file scan also finds nested
  `Prod.ext` with reflexive unchanged coordinates in
  `RegularCyclePhysicalFluxCreation` and `RegularTwoCyclePhysicalFluxMove`,
  and `unfold openRegionWeight; apply Finset.sum_congr rfl; intro η _`
  in the coherent global transport, twisted recovery, and global flux move.
  These use existing product extensionality and finite-sum congruence; their
  subsequent mathematical identities differ. No further wrapper is needed.
- **Joint-measurement check:** the fresh 131-file scan at window three,
  count three found only the already covered set-extensionality and finite-sum
  congruence patterns. The actual uniform-column-to-cut implication has its
  own promoted mathematical theorem; no further wrapper is needed.
- **Three-plaquette review:** the fresh 140-file mirror at window three,
  count three contains the same set and finite-sum patterns, the already
  resolved encoded boundary comparison, and extensionality followed by a
  single selected-coordinate case split. The subsequent identities differ;
  no further mathematical abstraction is justified. The repeated sorted
  non-tree certificate is separately promoted as `Edge.comap_adj_map_iff`.

### scalar-unit equality by coercion and field cancellation — rejected
- **Pattern:** reduce an equality in `Units ℂ` to an equality in `ℂ` with
  `apply Units.ext; push_cast`, then cancel the nonzero scalar denominators
  with `field_simp`.
- **Seen:** seven occurrences across
  `QICLean/Algebra/Cohomology/CocycleCohomology.lean`,
  `QICLean/Algebra/Cohomology/ScalarThreeCocycle.lean`,
  `QICLean/Algebra/Cohomology/ScalarThreeCocycleInversion.lean`, and
  `QICLean/Algebra/Cohomology/GeneralizedCocycle.lean` in the 2026-08-29 scan.
- **Reason:** `Units.ext` is already the semantic abstraction. The remaining
  two tactics expose the standard passage to the ambient field and a
  goal-specific cancellation; a macro would merely hide three idiomatic lines
  without sharing any mathematical conclusion or simplifying hypotheses.

### matrix_entry_cases — rejected
- **Pattern:** matrix extensionality followed by a diagonal/off-diagonal split:
  `ext i j; by_cases hij : i = j; · subst hij`.
- **Seen:** 10 candidate occurrences across 8 files in the #4528 audit.
- **Reason:** The prototype macro hid only two idiomatic structural lines at each call site,
  required eight new imports and a new cross-cutting tactic module, and increased total
  source by nine lines (49 additions, 40 deletions). Its `try subst` implementation also
  violated the fail-fast rule for promoted tactics. The occurrences share no mathematical
  conclusion from which to extract a lemma, so keeping the explicit case split is clearer
  and more Mathlib-style.

### RFP structural semantic helper split — rejected
- **Pattern:** split `rfp_nt_structural_full_sqSum` into private matrix-unit
  realization and residual-tensor construction theorems, each with a large
  existential interface.
- **Seen:** one proof in `TNLean/MPS/CanonicalForm/RenormalizationFixedPoint/StructuralFull.lean`; neither proposed
  helper has another caller.
- **Reason:** the split would move the existing linear proof into two one-use
  declarations without reducing its hypotheses or calculations. Instead,
  derive left canonicality directly from the already-proved pair-index
  orthogonality. This removes seven local constructions/proofs and reduces the
  theorem proof from 387 to 346 lines (41 lines net), with no new declaration.

### nonzero Kraus map via evaluation at the identity — resolved
- **Pattern:** show a finite Kraus map is nonzero by evaluating at `1`, reducing to
  `∑ᵢ Kᵢ Kᵢᴴ = 0`, and concluding each `Kᵢ = 0` from positive semidefiniteness of the
  summands via `Matrix.eq_zero_of_sum_mul_conjTranspose_eq_zero`.
- **Seen:** the generic proof in `Kraus.mapLM_ne_zero_of_exists_ne_zero`
  (`TNLean/Channel/KrausMap.lean`) and one former inline duplicate in
  `MPSTensor.exists_posDef_transferMap_eigenvector_of_irreducible`
  (`TNLean/MPS/CanonicalForm/NormalBlocks/ProjectorClosureSpectral.lean`).
- **Reuse:** the transfer-map theorem now applies
  `Kraus.mapLM_ne_zero_of_exists_ne_zero B hB` directly by definitional equality.
- **Result:** the inline evaluation-at-identity proof is removed; no duplicate
  implementation remains.

### indicator-weight case split — candidate
- **Pattern:** prove a pointwise identity or inequality between coordinate
  weights built from `if` on index arithmetic by `split_ifs <;> first |
  (exfalso; omega) | norm_num`: the arithmetically impossible branches close by
  `omega` on the accumulated index hypotheses and the remaining branches are
  numeric.
- **Seen:** five occurrences in
  `TNLean/MPS/ParentHamiltonian/Martingale/NachtergaeleLowerEndpoint.lean`, now
  `QICLean/ManyBody/Hamiltonian/Martingale/NachtergaeleLowerEndpoint.lean`
  (2026-09-04), all inside one refuting model.
- **Abstraction (proposed):** none yet. The rule of three asks for occurrences
  across at least two files; if a second coordinate model needs the same
  split, extract a `weight_split` macro next to the diagonal-operator helpers
  rather than a general tactic.

### CZX phase-table entry evaluation — rejected
- **Pattern:** evaluate one transported four-qubit monomial operator at one
  computational basis vector by naming the two decidable facts that hold there
  and closing the scalar arithmetic:

  ```lean
  have hperm : barFlip ![1, 1, 0, 0] = ![0, 0, 0, 0] := by decide
  have hphase : hExponent ![1, 1, 0, 0] = 0 := by decide
  rw [<operator basis action>, hperm, hphase]
  norm_num [show ((1 : ZMod 2)).val = 1 from rfl]
  ```

- **Seen:** eight occurrences across two files (2026-09-07): the six
  `matterMatrix_{w,tildeLambda,tildeLambdaStar}_mulVec_matterKet_{zero,one}`
  proofs in `TNLean/MPS/MPDO/CZX/CZXCompletion.lean`, and the two
  `matterMatrix_lambda_mulVec_defectVector_{zero,one}` proofs in
  `TNLean/MPS/MPDO/CZX/CZXCompletion.lean`.
- **Reason:** the shared step is already abstracted. Every occurrence reaches
  `MPOTensor.CZX.matterMatrix_monomial_mulVec_matterKet`, directly or through
  the per-operator wrappers `matterMatrix_w_mulVec_matterKet` and
  `matterMatrix_tildeLambda_mulVec_matterKet`, and that lemma carries the whole
  mathematical content of the step. What is left at each site is the site's own
  data: which bit string the permutation sends where, and what the sign
  exponent is there. The eight sites use four different operators, four
  different exponent functions, three different scalar prefactors, and eight
  different bit strings, so they share no conclusion from which a further lemma
  could be extracted; they are eight entries of a phase table.
- **Prototype:** a helper `(hperm : σ x = y) → (hphase : φ x = c) →
  matterMatrix (monomial σ φ) *ᵥ matterKet x = c • matterKet y` was written out
  on paper, in full for one site of each of the three shapes that occur and by
  shape for the remaining five. It does not shorten them. The permutation fact
  survives verbatim as an explicit argument; the exponent fact does not,
  because `φ x` is a complex number and `φ x = c` is undecidable, so each site
  must wrap its `decide` inside a `norm_num` proof of the sign, which is longer
  than the `have` it replaces. Each of the eight proof bodies grows by one line
  and the helper adds nine, for about seventeen lines net. The prototype was
  not compiled.
- **Notes:** the one fragment genuinely shared by the sites is the closing
  `show ((1 : ZMod 2)).val = 1 from rfl`, an inlined shadow of Mathlib's
  `ZMod.val_one`. Replacing it is a Mathlib-reuse cleanup across the three CZX
  files rather than a tactic abstraction, and is recorded here so it is not
  confused with this pattern.

### red/blue window membership case split — promoted
- **Pattern:**
  ```lean
  rcases hRed with ⟨hr, hrn⟩ | ⟨hrn, hr⟩ <;>
    rcases hBlue with ⟨hb, hbn⟩ | ⟨hbn, hb⟩ <;>
    (simp only [not_and, not_lt] at hrn hbn; omega)
  ```
  with a second form that adds `⊢` to the `simp only` location list, for a goal that is
  itself a conjunction of coordinate bounds.
- **Seen:** twenty-four occurrences before the 2026-09-19 torus edge-coordinate cleanup
  (twelve in `TNLean/PEPS/FundamentalTheorem/Torus/TorusEdgeBlockingCrossing.lean`, ten in
  `TNLean/PEPS/FundamentalTheorem/Torus/Window/WindowRegion.lean`, two in
  `TNLean/PEPS/FundamentalTheorem/Normal/NormalEdgeSingleCrossing.lean`); five afterwards, once the per-step copies
  inside the coordinate-pinning blocks collapsed into one call each and the unused vertical
  staircase pair was removed. Three of the five were the first form, verbatim, across two
  files, and two were the goal-normalizing form.
- **Abstraction:** the tactic `crossing_blocks hRed hBlue`, with the form
  `crossing_blocks hRed hBlue ⊢` for the goal-normalizing variant, in
  `TNLean/PEPS/FundamentalTheorem/Torus/TorusEdgeBlockingCrossing.lean`. All five sites are refactored. Net Lean
  delta of the promotion itself: +31 / -15, since the five sites lose two lines each while
  the two forms with their documentation and section note cost about twenty-five; the
  duplication rather than the line count is what it removes.
- **Notes:** the two membership hypotheses are passed as arguments, since the hypotheses
  introduced inside a macro are not the caller's; the four branches differ only in which
  endpoint lies in which block, and `omega` reads the coordinate ranges of the blocks from
  the context, so one closing call serves every branch. The tactic sits beside the crossing
  arguments whose hypothesis shapes it is written for rather than in a general tactic
  module. The two occurrences in `TNLean/PEPS/FundamentalTheorem/Normal/NormalEdgeSingleCrossing.lean` are a
  different shape — the open-lattice memberships need no negation normalization and the
  branches close by `omega` alone — and are left as they are.

### encoded boundary conditions inside region sums — resolved
- **Pattern:** apply `Finset.sum_congr`, introduce the incident configuration,
  and replace its encoded boundary condition by the corresponding group-label
  condition.
- **Seen:** three occurrences in `RegularProjectorOpenRegion.lean` and
  `RegularProjectorTwistedRegion.lean` (2026-10-02): forward physical access,
  reverse physical recovery, and twisted forward access.
- **Reuse:** all three use `regionIncidentBoundaryLabel_regularGroup_iff`,
  which already contains the common mathematical argument. The remaining
  `Finset.sum_congr` steps compare the different local products required by
  their respective identities. A further wrapper would merely combine this
  existing lemma with the generic finite-sum congruence theorem.

### unitary adjoint identities in matrix coordinates — candidate

- **Pattern:** Extract `Uᴴ * U = 1` or `U * Uᴴ = 1` from membership in the
  unitary group, then reassociate a matrix product to cancel adjacent factors.
- **Occurrences:** Four extractions in
  `TNLean/MPS/Symmetry/ContinuousFamily/UniformProjectiveRigidity.lean`, in the unitary
  conjugation norm, orbit-to-intertwiner, and Choi orbit arguments.
- **Existing results:** Mathlib `Matrix.mem_unitaryGroup_iff` and its primed
  form supply the identities. The promoted
  `Matrix.mul_unitary_adjoint_mul_cancel` in `QICLean/Analysis/FunctionalCalculus/CfcUnitaryConjugation.lean` (QICLean dependency)
  handles the rectangular contraction when its statement applies.
- **Decision:** The occurrences lie in one file, below the two-file promotion
  threshold. No new tactic or theorem is needed; further uses should first
  consult the existing identities and contraction lemma.

### the spectrum after quotienting by a simple fixed line — candidate

- **Pattern:** identify the maximal generalized eigenspace at one with its
  eigenspace from algebraic simplicity, then exclude one from the quotient
  spectrum while retaining every other eigenvalue.
- **Seen:** the private fixed-line quotient arguments in
  `TNLean/MPS/CanonicalForm/Periodic/Overlap/FixedLineLimitSimplicity.lean` and
  `TNLean/MPS/CanonicalForm/Periodic/Overlap/PeriodicMPSNormLowerBound.lean` (2026-10-03).
- **Abstraction:** a finite-dimensional linear-map lemma for the spectrum of
  the quotient by a simple fixed line would contain the common argument.
- **Notes:** two occurrences across two modules; below the promotion threshold.

### one-sided letter invariance from adjoint stationarity — candidate

- **Pattern:** apply stationary support invariance to the adjoint Kraus
  letters, then take adjoints to obtain
  `P * B i * (1 - P) = 0` for the stationary support projection.
- **Seen:** `prepare_stationary_support_compression` and
  `exists_dim_eq_gaugePhase_of_unital_stationary_support_overlap`, in
  `StationarySupportPreparation.lean` and
  `StationarySupportLimitIdentification.lean` (2026-10-03).
- **Abstraction:** a Kraus-family support identity for an adjoint fixed
  positive matrix would contain the common argument.
- **Notes:** two occurrences across two modules; below the promotion threshold.

## Retired

### block_words — retired
- **Pattern:** repeated `simp only [...]` lists normalizing direct/iterated
  blocking maps and `wordOfBlock` expressions.
- **Former abstraction:** `@[mps_block_words]` simp set + `block_words` macro
  (`TNLean/MPS/Tensor/Tactic.lean`).
- **Audit:** #4535 found 18 annotations but zero tactic invocations. The natural
  consumers use individual blocking lemmas together with local definitions or
  unrelated algebraic rewrites, so replacing them by the macro would add proof
  steps rather than remove duplication.
- **Counts:** declarations 2 → 0; annotations 18 → 0; invocations 0 → 0;
  proof-body lines changed 0.

### one-site MPO blocking as a physical reindexing — candidate
- **Pattern:** prove that blocking one physical site is reindexing by
  `Kraus.singleBlockEquiv`, by matrix extensionality and simplification of
  `wordOfBlock` at length one.
- **Seen:** two private helper proofs in
  `TNLean/MPS/MPU/Index/IdentityIndex.lean` and
  `TNLean/MPS/MPU/Index/InjectiveSourceIndex.lean` (2026-10-02).
- **Abstraction:** promote `blockTensor_one_eq_reindexPhysical` to
  `TNLean/MPS/Operator/Product/PhysicalBlocking.lean` if a third proof is needed.
- **Notes:** both uses identify source ranks after one-site blocking; no
  custom tactic is required.

### Normalization of finite character coefficient vectors — candidate

- **Pattern:** Write the finite squared norm as a dot product, move the
  scalar normalization outside using `star_smul`, `dotProduct_smul`, and
  `smul_dotProduct`, then apply translated character orthogonality.
- **Occurrences:** The initial and flux-inserted pair norms and their
  mixed overlap in `PEPS/Injectivity/Charge/RegularChargePair.lean`.
- **Status:** Three occurrences in one module. A common normalization
  lemma is appropriate if a second module repeats the calculation.

### Charge motion by exchange of internal reference labels — candidate

- **Pattern:** Reindex the actual weighted projector column by an internal
  reference exchange, prove equivariance under independent vertex
  translations, and lift through the local scaled-isometry Gram identity.
- **Occurrence:** `PEPS/Injectivity/Charge/RegularPhysicalChargeMotion.lean`; the exchange moves
  a literal bond diagonal, with its parameter transported by the derived
  rooted tree gauge.
- **Status:** The coordinate permutation and physical lift reuse the
  general helpers in `PEPS/Injectivity/Charge/RegularChargeFluxPhysicalTransport.lean`.
  The remaining column calculation depends on the actual exchanged weight.

### Literal diagonal weights under vertex gauges — candidate

- **Pattern:** Change the actual tail labels by the vertex gauge, retain
  each scalar diagonal weight in the finite sum, and restrict the bijection
  to the actual open boundary.
- **Occurrences:** The closed graph and open-region identities in
  `PEPS/Injectivity/Charge/RegularWeightedGaugeTransport.lean`; the translated torus consumer
  uses these identities directly.
- **Status:** Two calculations in one module, below the promotion threshold.
  Correlated charge-pair weights are handled by specialization of the
  arbitrary-weight identity.

### A unique surviving labeling in a finite tensor contraction — candidate

- **Pattern:** Rewrite each local coefficient as its indicator, identify
  the joint support with one explicit internal labeling and a condition
  on the retained indices, and collapse the finite sum.
- **Occurrences:** `PEPS/Examples/ToricCode/KitaevCheckerboardBlocking.lean`, for the four
  elementary checkerboard tensors and their eight exterior binary legs;
  `PEPS/Examples/ToricCode/KitaevGlobalCheckerboardBlocking.lean`, for the globally paired
  crossing labels on a periodic tiling.
- **Status:** Two contractions. Mathlib's `Fintype.sum_of_injective` and
  equivalence lemmas handle the global support restriction directly.
  Nested bond-sum congruences reuse the promoted `Finset.sum_congr₂`.
### Full logical unitary implementation in an initialized packet — promoted (2026-10-02)

- **Pattern:** Include a complete logical unitary in prescribed physical basis
  coordinates, extend its orthonormal columns to a physical unitary, synthesize
  that unitary, and retain the equality on every logical input.
- **Seen:** `MPU/LeafIntervalCircuit.lean`, `MPU/BondDilationCircuit.lean`, and
  `MPU/CompatibleBondDilationCircuit.lean`.
- **Abstraction:**
  `QuantumCircuit.exists_isGateProduct_isCleanImplementation` in QICLean's
  `QICLean/Circuit/Model/CleanWorkspace.lean` derives the actual circuit and
  its full logical-space clean identity. `IsCleanImplementation.placeAlong` in
  `QICLean/Circuit/Compile/ChainPlacement.lean` (QICLean dependency) places this identity into a
  larger shared scratch pool.
- **Notes:** All three local constructions use the common existence theorem.
  Cleanup on selected physical-input columns alone is insufficient for an
  inverse call; the full logical identity is retained. The synthesis bound is
  polynomial in the packet Hilbert dimension and is used only on packets of
  logarithmic width in the bond bound.

### Orthogonal projection in matrix coordinates — candidate (2026-10-02)

- **Pattern:** Transport a finite-dimensional invariant subspace to Euclidean
  coordinates, represent its orthogonal projection by `Matrix.toEuclideanLin.symm`,
  and prove matrix Hermiticity, idempotence and invariant-range identities.
- **Seen:** two constructions: QICLean `Kraus/IrreducibleAction.lean`
  (`isIrreducibleAction_of_isIrreducibleFamily`) and TNLean
  `MPS/FundamentalTheorem/Compression/StationarySplitting.lean`
  (`isSemisimpleModule_wordModule_of_hasInvariantProjectorClosure`).
- **Abstraction:** a matrix-coordinate orthogonal-projection helper with
  invariant-range equivalence, preferably in QICLean's projection algebra.
- **Notes:** below the three-occurrence promotion threshold. The new construction
  reuses Mathlib's star-projection facts; no custom tactic is needed.

### nonzero matrix eigenvectors lie orthogonal to the kernel — resolved (2026-11-21)
- **Pattern:** use self-adjointness to identify the orthogonal complement
  of the kernel with the range, then exhibit the inverse eigenvalue times
  the eigenvector as a preimage.
- **Seen:** `Matrix.spectrum_separated_of_orthogonal_quadratic_gap` in
  `QICLean/ManyBody/Hamiltonian/KernelGap.lean` and
  `spectrum_separated_of_orthogonal_norm_gap` in
  `MPS/Symmetry/GappedPath/CanonicalInjectiveGappedPath.lean` (2026-10-02).
- **Result:** both declarations are deleted. Their statements are QICLean's
  `ManyBody.forall_hasEigenvalue_iff_re_inner` and
  `ManyBody.forall_hasEigenvalue_iff_norm`, which carry the argument once;
  the gap statements are now stated through eigenvalues or
  `ManyBody.IsGapped`.

### Orthogonal projections are Hermitian — promoted (2026-10-02)

- **Pattern:** obtain the Hermitian matrix identity from an orthogonal projection.
- **Seen:** the two projected-Gram arguments in
  `Circuit/UniformPostselection.lean` and the flag projection in
  `Circuit/UniformSuccessAttenuation.lean`.
- **Abstraction:** the existing Mathlib results `IsSelfAdjoint.isHermitian`
  and `Matrix.IsHermitian.eq` give the identity directly.
- **Result:** all three arguments use `hP.isSelfAdjoint.isHermitian.eq`;
  the repeated conversion of the matrix star is removed. No new tactic or
  additional mathematical hypothesis is needed.

### adjoint Perron eigenvalue from trace duality — candidate
- **Pattern:** pair a positive definite adjoint eigenvector with a positive
  definite right eigenvector, apply `Kraus.trace_mul_mapLM_adjoint`, and
  cancel the nonzero trace pairing to identify the two eigenvalues. For a
  unital tensor the right eigenvector is the identity and its eigenvalue is one.
- **Seen:** two occurrences across
  `TNLean/MPS/CanonicalForm/NormalBlocks/NormalTensorGauge.lean` and
  `TNLean/MPS/Symmetry/OnSite/UnitaryVirtualGauge.lean` (2026-10-02).
- **Abstraction:** a lemma identifying eigenvalues from a nonzero trace
  pairing would contain the common algebraic step; the existing promoted
  trace-duality theorem already contains the matrix expansion.
- **Notes:** the new unital case takes only four lines after choosing the
  adjoint eigenvector. No new tactic is needed.

### matrix products after a common bond conjugation — candidate
- **Pattern:** expand the matrix coefficients of general-linear-group products,
  reassociate, and cancel the adjacent inverse-basis factors.
- **Seen:** two occurrences in
  `TNLean/MPS/Symmetry/OnSite/ProjectiveGaugeTransport.lean`, in the projective
  multiplication law and transported virtual covariance (2026-10-02).
- **Abstraction:** use the group conjugation identities before taking matrix
  coefficients when possible; a matrix conjugation linear equivalence may
  contain the common cancellation when a scalar action is also present.
- **Notes:** both occurrences are in one module, below the promotion threshold.

### positivity and unit bounds for the two-block square root — candidate
- **Pattern:** use `u² + v² = 1` and the nonnegativity of the two square-root
  coefficients to obtain `u ≤ 1` and `v ≤ 1`, then use `2uv = s`.
- **Seen:** three occurrences in
  `MPS/Preparation/BlockSum/OverlappingBlockCounterexample.lean`: the two normalized
  state-error bounds and the polar matrix lower bound (2026-10-03).
- **Abstraction:** a small conjunction lemma for these scalar inequalities
  could replace the repeated derivations if a second file uses the pattern.
- **Notes:** the occurrences currently lie in one file; the promotion
  criterion of at least two files is not met.

### algebraic simplicity from a positive unital fixed line — promoted
- **Pattern:** identify the generalized eigenspace at one with the fixed
  space by excluding peripheral Jordan blocks, then identify the algebraic
  multiplicity with the dimension of that space.
- **Seen:** `simple_fixedEigenvalue_of_unital_positive` in
  `MPS/CanonicalForm/Periodic/Overlap/PeriodicMPSNormLowerBound.lean`, reused by the periodic norm
  estimate and `MPS/Symmetry/ContinuousFamily/CompactMinimalClassStability.lean` (2026-10-03).
- **Abstraction:** expose the existing fixed-eigenvalue lemma; the compact
  sequence proof uses it without repeating the Jordan-block argument.
- **Notes:** a theorem suffices; no additional tactic is required.

### Positive half-chain spectral comparison — candidate (2026-10-04)

- **Pattern:** Rewrite a positive matrix characteristic polynomial as the product
  over its eigenvalues, sort the real roots in decreasing order, and compare
  finite eigenvalue lists after appending zeros.
- **Seen:** `HalfChainSpectralComparison.lean`, ordered monotone functional
  calculus and padded characteristic-polynomial comparison (two occurrences).
- **Abstraction:** Existing Mathlib characteristic-root and sorted-list APIs do
  most of the work. `paddedEigenvalues_eq_of_charpoly` is the physical consumer's
  common statement; no additional tactic is warranted below the rule of three.
- **Notes:** Weyl monotonicity and CFC square roots are reused from QICLean and
  Mathlib. The local perturbation/padding results compose those public APIs;
  no QICLean implementation is copied into TNLean.

### Coherent GHZ seed and cyclic correction — promoted (2026-10-05)

- **Pattern:** Repeat the prescribed seed-column unitary construction and the
  cyclic difference-measurement calculation when changing only the routing.
- **Seen:** `MPS/Preparation/Circuit/WindowGHZ.lean` and
  `MPS/Preparation/Circuit/SparseWindowGHZ.lean`.
- **Abstraction:** `exists_windowGHZSeedUnitary`,
  `windowGHZDifference_eq_mulVec`, and `exists_windowGHZCorrectionRound`
  keep the seed and coherent cyclic algebra in one place. The correction
  scalar is quantified before the arbitrary label amplitudes.
- **Notes:** The one-round SWAP protocol and the constant-depth multi-round
  protocol have different physical resource claims, so neither replaces the
  other. Both now consume the same algebra instead of copying its proof.

### Remainder-absorbing preparation blocks — promoted (2026-10-05)

- **Pattern:** Split a ring into `N / q` blocks, enlarge the final block by
  `N % q`, prove their sum is `N`, and bound every length between `q` and `2q`.
- **Seen:** `AllLengthPolynomialAccuracy.lean`, `OrderedMixingPairRate.lean`,
  and `AllLengthPrescribedSlope.lean` under `MPS/Preparation/`.
- **Abstraction:** `RemainderBlocks.lean` owns `remainderBlockLengths`,
  `sum_remainderBlockLengths`, `le_remainderBlockLengths`, and the stronger
  strict upper bound `remainderBlockLengths_lt_two_mul`. The definition and
  sum theorem were moved without renaming; the three consumers share them.
- **Notes:** The scalar rate conversion likewise reuses
  `mul_mul_exp_neg_le_of_log_le` through `mul_pow_mul_exp_neg_le_of_le`;
  the original uniform-rate proof no longer repeats that arithmetic.

### Isometric active/inactive gap splitting — candidate (2026-10-05)

- **Pattern:** split a vector as `U (U.adjoint v) + (v - U (U.adjoint v))`,
  remove mixed energy terms by intertwining and symmetry, and combine the
  two quadratic bounds with their minimum.
- **Seen:** `MPS/Symmetry/MPOSymmetry/MixedPath/Gap/MixedEndpointActiveHamiltonian.lean`
  and QICLean's `Analysis/IsometricGapTransfer.lean` (moved from TNLean).
- **Abstraction:** `LinearIsometry.re_inner_ge_of_intertwines` and its eigenvalue form
  `LinearIsometry.forall_hasEigenvalue_of_intertwines` now serve the noncommuting physical
  isometry transport. The independent kernel theorem only needs intertwining
  and a strictly positive inactive bound.
- **Notes:** The existing mixed-endpoint consumer is unchanged while its
  separate validation is in progress; its later migration is a direct
  application of the generic eigenvalue-form theorem.

### Transporting endpoint parent order through polar inclusion — candidate (2026-10-06)

- **Pattern:** Recover an embedded original tensor from its polar factor,
  rewrite its canonical parent as an isometric interaction extension, then
  transfer the square-support order through `isometricInteractionExtension_mono`
  and `Matrix.isPositive_toEuclideanLin_iff`.
- **Seen:** The two actual limiting-interaction comparisons in
  `MPS/Symmetry/MPOSymmetry/MixedPath/Gap/ArbitraryPhysicalEndpointAttachment.lean`.
- **Abstraction:** The common order transport already uses the existing
  isometric-extension monotonicity theorem; the endpoint-specific rewrites
  have two occurrences in one file and do not yet warrant another theorem.
- **Notes:** Kernel and norm-gap transport use the existing affine-kernel
  theorem and QICLean's positive-order gap theorem. No copy of the spectral
  argument or new proof tactic is introduced.

### Norm gaps under isometric conjugacy — promoted (2026-10-06)

- **Pattern:** Derive kernel membership from the conjugacy identity, transport
  orthogonality by inner-product preservation, and then transport the norm bound.
- **Abstraction:** `LinearIsometryEquiv.norm_gap_iff_of_conj` and its kernel and
  intertwining companions in `IsometricConjugationGap.lean`, without
  finite-dimensionality or sign assumptions.
- **Consumers:** The joint normalized core comparison now uses the public
  theorem. The endpoint-swap development uses the same API. The single-block
  `MixedEndpointCoreHamiltonianSpectators` compares eigenvalues instead,
  through `LinearIsometryEquiv.hasEigenvalue_iff_of_conj`.
- **Notes:** The dependent projection identification is separately shared as
  `conj_eq_dependentRightFiberwiseMap_of_ker_iff`; both joint edge consumers
  use that theorem instead of repeating the orthogonal-projection proof.

### Cyclic matrix traces in physical density contractions — rejected (2026-10-05)

- **Pattern:** Normalize matrix associativity around a cyclic trace permutation.
- **Seen:** The left marginal and unitary-gauge proofs in
  `Core/StationaryPhysicalDensity`, and the virtual-Gram purity and overlap
  proofs in `Core/StationaryPhysicalOverlap`.
- **Abstraction:** Reuse Mathlib's `Matrix.trace_mul_comm` with its rectangular
  intermediate dimensions, followed by `simp only [Matrix.mul_assoc]`.
- **Notes:** The common mathematical step is already abstracted upstream.
  A local four-factor trace wrapper would add a parallel API without removing
  an independent proof argument. No additional tactic or helper was added.

### Finite periodic quotient error — candidate (2026-10-06)

- **Pattern:** Bound a normalized periodic expectation by rewriting
  `a / b - s = ((a - s) + s * (1 - b)) / b` and using `‖b‖ ≥ 1/2`.
- **Seen:** The fixed-support quantitative expectation proof and its simpler
  full-ring contracting case in `MPS/Symmetry/StringOrder/PeriodicFullRingString`.
- **Abstraction:** None yet. The fixed-support proof bounds a centered
  numerator, while the full-ring proof has target zero. Existing norm and
  division inequalities keep both arguments short.
- **Notes:** The two occurrences do not justify another exported quotient
  wrapper; the underlying estimates stay with the actual periodic observables.

### Bilinear identities for two pair sources — candidate (2026-10-07)

- **Pattern:** Reduce an identity involving two arbitrary bipartite source
  vectors to pure tensors by two tensor-product inductions. Linearity handles
  the additive cases; tensor associators and exchanges then evaluate explicitly.
- **Seen:** `eval_combineSources` in
  `TNLean/Lattice/PartyCircuit/PartyLayout.lean` and
  `eval_expandCombinedPair` in
  `TNLean/Lattice/PartyCircuit/PairSourceExpansion.lean` (two occurrences).
- **Abstraction:** At the next occurrence, consider a bilinear extensionality
  lemma for maps on two tensor products. The existing `clm_ext_tmul` and
  `clm_ext_tmul₃` already handle identities between continuous linear maps
  with one tensor-product input; use those whenever the map has that form.
- **Reuse (2026-10-08):** The two new concatenation-partition coherence
  proofs in `PartyPartitionAppend.lean` use Mathlib's existing
  `TensorProduct.ext_fourfold'`. After writing the two operations as linear
  maps on `(M ⊗ N) ⊗ (P ⊗ Q)`, equality reduces directly to four elementary
  factors. This removes both proposed additional double inductions. No new
  theorem or tactic is needed; the older two source-combination calculations
  remain the two occurrences listed above.
- **Notes:** The endpoint-reversal identity uses `clm_ext_tmul`. Exchanging
  complete source blocks reuses the preparation tensor identity and the
  register-block exchange theorem. Neither requires another double induction.

### Tensor maps under equal filtered layouts — promoted (2026-10-13)

- **Pattern:** Identify equal owner-filtered memories, transport their tensor
  maps, and compare the resulting operators or their values on vectors.
- **Seen:** The tensor-map transport in `PartyTensorMaps`, its application
  to vectors in `PartyFactorization` repeat the same four-space
  identification argument across two files.
- **Abstraction:** Canonical conjugation already uses the shared
  `Layout.conj_memCongr_heq`, `Layout.norm_conj_memCongr`, and
  `Layout.eq_conj_memCongr_of_heq`. The existing `PartyCircuit.mapL_heq`
  is now public in `PartyTensorMaps`, with its original signature and
  equality-elimination proof. `PartyFactorization.mapL_apply_heq` uses
  that shared map equality and ordinary congruence for its application
  to heterogeneously equal vectors. Its exact named axiom check is
  `PartyTensorMapTransportAxioms`.
- **Notes:** Associator and exchange identities use the existing
  `clm_ext_tmul₃`; no additional tactic is needed.
- **Scan:** The focused approximation scan also found five instances of
  eliminating the two layout equalities by `cases` and closing by reflexivity,
  all in `WordRestriction.lean`. These express the defining equations of the
  equality transport; there is no repeated proof argument across files.

### Congruence after identifying layout memories — reuse (2026-10-07)

- **Pattern:** After identifying two equal register layouts, apply the same
  dependent construction to heterogeneously equal vectors.
- **Seen:** The focused scan found `cases h; cases hxy; rfl` in
  `SourcePreparation.eval_source_heq`, `Word.eval_castInput_of_heq`, and the
  new `SourcePreparationCoordinates.assocL_tmul_heq` under
  `TNLean/PEPS/Approximation` (three occurrences across two files).
- **Decision:** Reuse core `congrArg`, `eq_of_heq`, and `heq_of_eq` in the new
  associator helper after identifying the layouts. These are defining
  equations of three distinct dependent constructions, not repeated tensor
  calculations. A new generic congruence lemma would restate the existing
  equality lemmas, so no additional theorem or tactic is promoted. Previously
  audited source-preparation proofs are unchanged.
- **Further reuse (2026-10-18):** In
  `MPS/AreaLaw/SweepPreparation/ProtocolSweepPlacement.lean`, the participant assertion quantifies
  over occurrences indexed by the circuit. Before splitting the circuit's
  dependent conditional, package the whole assertion as a predicate of that
  circuit. The existing `castLayouts_induction` then transports it through
  layout equalities. This is one local predicate, without a new theorem or
  tactic; its gate witnesses and participant sets are unchanged.
- **Further reuse (2026-10-08):** `PartyPartitionAppend` repeats the two
  head transports from `PartyPartition`, and transports vector addition.
  These are again defining equations after identifying layout types, rather
  than tensor identities. The addition case already uses `congrArg₂`,
  `eq_of_heq`, and `heq_of_eq`. The same core equality tools suffice for the
  head constructions; a generic lemma would only restate their congruence.
- **Promotion (2026-10-12):** `WordPermutationRestriction`,
  `WordAppendTailRestriction` and `SourceFreeLocalPart` repeated the same
  composition and framing helpers. These three copies are replaced by
  `Word.eval_comp_heq` and `Word.eval_frame_heq` in
  `WordEvaluationTransport`. The helpers identify the register lists before
  applying ordinary congruence to the operators. They do not infer equality
  of restricted operators from equality before restriction. The new framed
  local-part proof uses the same shared lemmas.
- **Further promotion (2026-10-12):** Three identity-operator transports in
  `WordPermutationRestriction`, `LocalPartFrameListRestriction` and
  `LocalPartSpectatorOwnerExclusion` now use `Word.eval_id_heq`. Four input
  transports in `NoneResidualOperations`, `NoneResidualScalar`,
  `SourceFreeLocalPart` and `LocalPartSpectatorOwnerExclusion` now use
  `Word.restrict_castInput_eval_heq`. Both shared results are in
  `WordEvaluationTransport` and `WordRestriction`, respectively. Main already
  supplies the restricted input transport; its duplicate is removed from the
  evaluation provider. The existing named test also checks this shared result.
  The old public theorem statements are unchanged.
- **Spectator-list promotion (2026-10-12):** `FrameListRestriction`,
  `LocalPartFrameListRestriction` and `LocalPartRestrictionCongruence`
  need the same evaluation congruence for equal spectator lists. The shared
  `Word.eval_frameList_heq` in `WordEvaluationTransport` replaces private
  copies and transports the retained prefix explicitly. It compares already
  equal operators; no equality before restriction is used to infer equality
  after restriction. Its named axiom check is in the existing test.
- **Selected source prefixes (2026-10-12):** The retained-prefix proofs in
  `WordPermutationRestriction` also give
  `Word.restrict_moveHead_eval_heq_of_restrict_eq`, which depends only on
  the selected prefix and selected tail. The framed local-part congruence
  in `LocalPartRestrictionCongruence` uses this result together with
  `Word.eval_frame_heq` and `Word.eval_comp_heq`. It does not erase a
  retained source prefix or cancel a prepared source vector. The existing
  named tests cover both new declarations.
  The composition and framing congruences now require equality of selected
  input and output lists only. Their existing proofs do not use equality
  of the original unselected lists. The retained and erased head identities
  in `WordPermutationRestriction` are exposed directly from the same proofs;
  their names are included in the existing permutation axiom test.
  The erased-frame identity `Word.restrict_localPart_frame_false_eval_heq`
  composes the erased register move with the restricted local part, retaining
  arbitrary selected source prefixes. It reuses the same move, frame and
  composition identities rather than repeating their constructor proofs;
  its named check is included in `LocalPartRestrictionCongruenceAxioms`.
- **Word identities — promoted (2026-10-13):**
  `WordOwnerAppendTailTransport`, `AbsorbedRestriction` and
  `WordOwnerRestrictionCommutation` compare chronological compositions,
  frames, identities, swaps and list identifications as constructed words.
  Their shared congruences are `Word.comp_heq`, `Word.frame_heq`,
  `Word.id_heq`, `Word.swap_heq` and `Word.castLayouts_heq` in
  `WordStructuralCongruence`. Ten private primitive copies in the first
  two modules are removed. The canonical `Word.mapOwner_castLayouts`
  identity also supplies the relabelled cast comparison. These results
  require word equality, so their use before restriction does not infer
  equality of restrictions from equality of evaluated operators.
  `Word.eval_heq` adds the evaluation consequence of structural word
  equality under explicit input and output list identifications. It
  replaces the two private evaluation-congruence proofs in
  `AbsorbedRestriction` and `WordSelectedOwnerLocalPart`.
  `Word.mapOwner_frameList_heq` gives the constructed-word identity for
  owner relabelling of a framed register list. It replaces the two
  private list-induction proofs in `WordOwnerAppendTailTransport` and
  `WordSelectedOwnerLocalPart`; the incident-label source word uses this
  same shared identity. Both results have exact named axiom checks.
  Elaboration of the shared additions and refactored consumers is pending.
- **Owner evaluation (2026-10-13):** `Word.eval_mapOwner_heq` in
  `WordOwnerEvaluation` identifies the mapped and original operators under
  equality of their ordered memory spaces. It uses the existing owner-memory
  isometries and their pointwise heterogeneous identities. This comparison
  can be applied to words whose restrictions have already been formed; it
  does not assert that equal complete operators have equal restrictions.
  A named axiom test covers the new result; elaboration is pending.
- **Selected owner lists (2026-10-13):**
  `SourceCircuit.mapOwner_selected_originalLayout_eq` in
  `SelectedPartialSourceSlots` compares the selected original register lists
  in the singleton and all-party groupings. It retains their order and spaces
  and replaces the private copy in `IncidentSourceWord`. The proof compares
  the first selected register explicitly and reuses the unchanged tail
  identity. Circuit and prepared-input comparisons can use this shared result
  with `Layout.restrict_mapOwner`; those further public uses remain planned.
  Its named check in `SelectedPartialSourceSlotsAxioms` passed at `453dd822`.
- **Relation to tensor-map congruence:** The shared public `mapL_heq` and
  its private application lemma `mapL_apply_heq` concern tensor products of
  two maps with four changing spaces. The new helper instead compares an associator
  applied to a fixed pair vector and a changing spectator vector; obtaining
  a tensor-map identity first would require additional equalities without
  simplifying the proof. The common mathematical operation is ordinary
  congruence after the memory types have been identified.

### Selected operator propositions before substitution — reuse (2026-10-13)

- **Pattern:** Form an equality of selected operators on arbitrary typed words,
  then substitute the actual chronological words while retaining the proposition.
- **Seen:** The spectator identity in `NonincidentAllGateRestriction.lean` and
  the incident-choice comparison in `AllPartyBranchLocality.lean`.
- **Reuse:** The comparison delegates composition and framing to
  `Word.restrict_localPart_comp_eval_heq` and
  `Word.restrict_localPart_frame_eval_heq`; the identity transports its exact
  proposition along the structural word equality using `congrArg` and `Eq.mpr`.
  No operator calculation or induction is copied. A generic proposition helper
  would only restate these core congruence operations, so none is introduced.
- **Notes:** Each private transparent predicate unfolds to its original equality
  of already restricted operators. Public hypotheses and default proof limits
  are unchanged.

### Cons-source preparation under fixed slot layouts — candidate (2026-10-07)

- **Pattern:** Identify the vector-independent slot layout with an actual source
  inventory, then express preparation of a nonempty list as preparation of the
  tail followed by its head source.
- **Seen:** `prepareSlots_cons_heq` in `SourceSlotMaps.lean` and
  `SelectiveSourcePreparation.lean` under `PEPS/Approximation` (two occurrences).
- **Abstraction:** Before a third consumer, export the cons identity from a
  shared preparation module. Tensor calculations already reuse
  `eval_frameList_prepare`; the remaining argument identifies equal layouts.
- **Notes:** Short equality transports follow the existing congruence decision
  above. No additional tactic is needed.

### Grouped operators and spectator memories — candidate (2026-10-07)

- **Pattern:** Evaluate an operator on a block tensored with an untouched memory,
  and transport both layouts through the canonical owner-grouping isometries.
- **Seen:** `localMap_owner_naturality` in `WordOwnerMap.lean` and
  `eval_groupedBlockMap` in `GroupedBlockMap.lean` under `PEPS/Approximation`.
- **Abstraction:** Both calculations use `Layout.mapOwnerIso_append_tmul` and
  `clm_ext_tmul`. At a third occurrence, move the block-operator identity to a
  lower-level lemma, then derive the local and aggregate cases from it.
- **Notes:** The aggregate case permits several original owners on the block;
  it retains the full operator after those owners are grouped together.

### Weighted ket–bra matrix sums — promoted (2026-10-08)

- **Pattern:** Distribute a matrix product through two finite weighted sums,
  conjugating the bra coefficients and exchanging the two summations.
- **Helper:** `Matrix.sum_smul_mul_mul_conjTranspose` in
  `QICLean/Algebra/Matrix/MatrixDensitySum.lean` (QICLean dependency). Both coefficient families and both
  output and input coordinate types are independent; the middle matrix may
  be rectangular.
- **Refactored occurrences:** The private `sum_density_expansion` in
  `SourceGateDensity.lean` is removed. Its two callers and
  `PartialSourceDensity.density_eval_eq_sum_partialWord` use the shared lemma.
  Corrected source reaggregation uses the same lemma.
- **Decision:** Ordinary finite-sum and matrix identities suffice. No tactic
  or special simplification attribute is needed.

### Exterior ownership of a placed block — promoted (2026-10-08)

- **Pattern:** If no participant of a placed gate is affected, every register
  in its transported layout has the exterior owner.
- **Helper:** `Layout.affectedOwner_mapOwner_eq_none` in
  `TNLean/Lattice/PartyCircuit/SourceOwnerSupport.lean`, using
  `List.mem_map` and the existing pointwise `affectedOwner_eq_none`.
- **Refactored occurrences:** The private proof in
  `DistributedSourceComposition.lean` is removed; its gate constructor,
  `PartialSourceEvaluation.eval_partial_gate`, and the substituted gate
  constructor in `SourceCircuitSubstitution.lean` use the shared lemma.
- **Decision:** One layout-membership lemma removes the repeated argument;
  no further automation is required.

### Complementary-slice reconstruction — candidate (2026-10-07)

- **Pattern:** Choose one inside vector for each outside configuration and
  reconstruct the global vector by composing with the regional configuration
  equivalence. Applying a slice reduces to the equivalence's inverse law.
- **Seen:** `range_place` and the two summands in
  `dependentRegionCylinder_sup`, all in `PEPS/AreaLaw/RegionalStates/Regions/Cylinder`.
- **Abstraction:** None yet; these three occurrences are in one file. Reuse the
  existing configuration equivalence before introducing another reconstruction
  map if a second file needs the same argument.
- **Notes:** This argument permits an empty complementary configuration type;
  it never cancels an identity extension or assumes that the outside factor is
  nonzero. The scoped tactic-pattern scan found no exact repeated blocks at
  its default thresholds.

### Finite expansion in selected multilinear arguments — promoted

- **Occurrences:** The selected matrix-unit expansion in
  `PEPS/Approximation/SelectedSourceContraction` and the selected transported
  source expansion in `PEPS/Approximation/PreparedSourceTransport` both restrict
  a multilinear map to a finite set of arguments, expand a sum in each argument,
  and collect the product of the scalar coefficients.
- **Shared theorem:** `MultilinearMap.map_piecewise_sum_smul` in
  `QICLean/Algebra/Module/MultilinearSelectedSum.lean` (QICLean dependency). It is a direct application of
  Mathlib's `domDomRestrict`, `map_sum`, and `map_smul_univ`; the unselected
  arguments are fixed throughout.
- **Refactors:** Both source-contraction proofs now use this theorem. The
  matrix-unit consumer retains only the entrywise reconstruction of each matrix.
  The transported-source consumer uses the QICLean rank-one transport expansion.
  No additional tactic or simplifier rule is needed.

### Dyadic refinement cardinality bounds — candidate (2026-10-07)

- **Pattern:** Rewrite an exact refined-cell cardinality as the coarse count
  times the number of descendants, multiply a coarse-cell bound by that
  nonnegative factor, and rearrange the scalar factors.
- **Seen:** `card_fineLayerIndices_le` and
  `card_fineLayerIndices_boundary_le` in
  `PEPS/AreaLaw/Polygons/Squares/DyadicRefinement.lean` (two occurrences).
- **Abstraction:** `card_fineLayerIndices` already contains the exact
  subdivision formula. The two inequalities use the existing coarse bounds
  and `Nat.mul_le_mul_left`; no further helper is needed at present.
- **Notes:** Both occurrences lie in one file, below the promotion threshold.
  The proof-session scan reports no exact repeated block in the three new
  fine-belt modules at its default thresholds.

### Normalizing the three nonvertical allowed slopes — candidate (2026-10-07)

- **Pattern:** After specializing an integer line slope to zero, one or minus one,
  unfold the coordinate equality and close the scalar equation with
  `dsimp at hs; norm_num; linarith`.
- **Seen:** Three occurrences in `Geometry/MeshGeometry.lean`, in the horizontal
  and two diagonal cases of `affineMesh_line_dist_ge`.
- **Abstraction:** The shared line-distance argument already uses
  `nonvertical_mesh_line_dist_ge`. Consider consolidating the remaining slope
  normalization if it recurs in another file; the current occurrences are in
  one file and do not meet the two-file promotion condition.
- **Notes:** The October 7 Geometry scan detected these three short blocks.

### Rectangle corners and elementary midpoints — candidate (2026-10-07)

- **Pattern:** Express the four corners of a rectangle and the two coordinates
  of the midpoint of an elementary side to compare open and closed rectangles.
- **Seen:** The private `rectangleCorner` and `midpoint_coordinates` helpers in
  `ElementarySideOpponents.lean` and `ElementarySideOpponentUniqueness.lean`.
- **Abstraction:** Two occurrences across two files, below the promotion
  threshold. Reuse a shared geometric statement if a third proof needs these
  calculations; do not copy the coordinate table again.
- **Notes:** The existence proof extends midpoint containment to an entire
  side, while uniqueness compares three rectangles. Their common elementary
  boundary geometry has already been promoted separately.

### Cell-side parametrization — promoted (2026-10-08)

- **Pattern:** Parametrize the four sides of an axis-parallel square by the
  match `(1, w)`, `(-w, 1)`, `(-1, -w)`, `(w, -1)` scaled about its center.
- **Seen:** A private `sideVector` in `Geometry/CellFans.lean`, a second private
  copy in `Geometry/ActualSideMatching.lean`, and the same match written out
  three times in the statement of `side_interpolation` in
  `Geometry/SideSubdivisionMask.lean`.
- **Abstraction:** `cellFanSideVector` in `Geometry/CellFans.lean` is now public.
  The side-matching module uses it in place of its private copy, and
  `side_interpolation` states the whole-side interpolation in terms of it.
- **Notes:** The tangent and normal coordinates in `ActualSideMatching.lean`
  remain private to that module; no second consumer needs them.

### Marked-endpoint segment containment — candidate (2026-10-07)

- **Pattern:** Put two marked endpoints in a closed dyadic square and use
  `Convex.segment_subset` to contain their segment in that square.
- **Seen:** The private whole-side containment in `SideSubdivision.lean` and
  `segment_contact_of_marks` in `ElementarySideReciprocity.lean`.
- **Abstraction:** Two computations across two files, below the promotion
  threshold. The reciprocal module shares its one private helper across
  three uses, adding nontrivial contact when the endpoints are distinct.
- **Notes:** Mathlib supplies the interval and product convexity statements.
  Future fan-base containment can instead follow directly from the actual
  triangle's convex hull and the existing fan-cover theorem. Do not copy the
  marked-endpoint calculation into a third file.

### First and last elementary endpoints — promoted (2026-10-08)

- **Pattern:** Identify the first and last half-slot endpoints by specializing
  the indexed affine parameters of a whole side.
- **Seen:** `first_half_endpoints` and `last_half_endpoints` in
  `Geometry/FanRunContacts.lean`, and the two successor endpoint cases in
  `Geometry/CellFanCycle.lean`.
- **Abstraction:** `cellFan_elementary_endpoints_lineMap` in
  `Geometry/SideSubdivisionMask.lean` exposes the existing full parameter
  statement and proof unchanged. Both old private endpoint proofs and the
  new successor proof specialize this pair. Their signatures and existing
  callers are unchanged; no second scalar calculation is copied.
- **Notes:** The related midpoint reachability step in `FanRuns.lean` has
  a different conclusion and remains unchanged. The successor proof also
  uses the existing whole-side coordinates at consecutive corners.

### Infinitude of a nondegenerate real segment — candidate (2026-10-08)

- **Pattern:** Express a real segment as the affine image of $[0,1]$;
  distinct endpoints make the affine map injective and preserve infinitude.
- **Seen:** The private `segment_infinite` in `BeltRunInterfaces.lean` and
  the local infinitude argument in `DummyRunInterfaces.lean`.
- **Abstraction:** Two instances in two files are below the promotion
  threshold. A third consumer should first search Mathlib for a direct
  infinitude lemma, then share the minimal geometric consequence if needed.
- **Notes:** The interface proofs require an actual nondegenerate segment;
  two isolated points of a disconnected intersection are insufficient.

### Excluding integer-translated scalar equalities — candidate (2026-10-08)

- **Pattern:** Subtract the integer translation from a coordinate equality,
  convert the resulting integer expression to a real expression, and apply
  the established nonintegrality assertion.
- **Seen:** Four branches of
  `dyadicOrigin_supporting_lines_avoid_lattice` in `Geometry/DyadicOrigin.lean`.
- **Abstraction:** These branches occur in one file and do not meet the
  two-file promotion condition. They share the existing four-part
  nonintegrality theorem; no additional exported theorem is needed here.
- **Notes:** The four equations concern the two coordinates, their sum and
  their difference. They establish line avoidance; classifying actual edges
  remains a separate geometric argument.

### Single-cell specializations of the quarter mesh — promoted (2026-10-08)

- **Pattern:** Pass from marks in one cell to the quarter mesh, either pointwise
  or as a set inclusion, including the unit-spacing specialization.
- **Seen:** The private helpers `cellMark_mem_quarter_mesh` in
  `FineMarkSeparation.lean`, `mark_mem_unitMesh` in
  `InitialRegionBoundaries.lean`, and `cellMarks_subset_quarter_mesh` in
  `NearMarkGeometry.lean`.
- **Abstraction:** All three already use the public
  `beltMarks_subset_affineMesh` in `MeshGeometry.lean`. The new set-level
  application uses Mathlib's `Finset.singleton_biUnion` to specialize the
  finite-family theorem. The coordinate argument remains in its existing
  shared owner.
- **Notes:** These are short pointwise or set-level applications of the same
  theorem. No coordinate table is copied, and no further export or tactic is
  needed. The existing pointwise applications remain unchanged.

### Square-frontier whole-side extraction — promoted (2026-10-08)

- **Pattern:** Pass from a boundary point of a half-open dyadic square to
  one of its four closed whole sides.
- **Seen:** The dummy-contact proof in `DummyRunInterfaces.lean` and the
  actual nearby-frontier proof in `InitialStarFrontiers.lean`.
- **Abstraction:** `exists_dyadicCellSide_of_mem_frontier` in `CellSides.lean`
  shares the original product-frontier proof unchanged. The consumers use
  the actual side endpoints and the slopes already carried by the triangles.
- **Notes:** The proposed third marked-endpoint containment calculation was
  removed from the nearby-frontier proof. Its radial point belongs to the
  closed defining cell by the actual fan cover and closure monotonicity;
  the existing segment-containment candidates remain at two old instances.

- **Promoted: actual fan interiors and base distance.**
  `cellFanPolygon_interior_nonempty_and_closure_eq` in
  `PEPS/AreaLaw/BirthRegions/Fans/FanRegularity.lean` shares the existing determinant
  proof of nonempty triangle interior and its closure equality. Both old
  initial-regularity callers use it. The existing base-distance proof in
  CellFans is public as `norm_sub_cellFanCenter_of_mem_base`, so concentric
  restriction uses the same actual base without another coordinate argument.
  The three existing callers are renamed; both complete proofs are unchanged.

### Radial membership from triangle contact — promoted (2026-10-08)

- **Pattern:** Transport membership in two intersecting fan triangles through
  their contact equality, with an explicit radial-segment type.
- **Seen:** The two contact orientations in
  `initialRegion_frontier_near_mark_iff_active_radial` in
  `PEPS/AreaLaw/BirthRegions/InitialRegions/InitialActiveRays.lean`, and the unequal-slot branch in
  `Geometry/CellFanRadialIncidence.lean`, followed by both orientations in
  `Geometry/FanRunDisjointness.lean`.
- **Abstraction:** The public `cellFanPolygons_nontrivial_inter_cases` in
  `FanRunContacts.lean` supplies the full geometric intersection classification.
  Each consumer obtains typed radial membership by ordinary equality transport.
- **Notes:** All five occurrences share the classification theorem.
  No additional helper or tactic is needed for equality substitution, and no
  coordinate calculation is copied.

### Vertex segments in a fan triangle — promoted (2026-10-08)

- **Pattern:** Contain a segment from the fan center to a perimeter vertex in
  the triangle's convex hull.
- **Seen:** Three applications in `Geometry/CellFanRadialIncidence.lean` and
  two in `Geometry/InitialSectorColors.lean`.
- **Abstraction:** All five applications directly use Mathlib's
  `segment_subset_convexHull`. The scalar field and the three-vertex set are
  specified when inference requires them; start and end membership witnesses
  select the required segment.
- **Notes:** The mathematical containment is already shared. A further wrapper
  would add fan parameters without removing a geometric calculation, so the
  direct applications remain unchanged.

### Ordered regularized regional filters — candidate (2026-10-07)

- **Pattern:** Use a coordinate isometry to transport a regional matrix action to
  a Kronecker product with the identity, then apply the existing Euclidean bound.
  Obtain the lower bound by cancelling the filter with its positive power.
- **Seen:** The lifted regional bound and local inverse-cancellation argument in
  `PEPS/AreaLaw/RegionalStates/RegionalFilters/RegularizedPatchMinimum`; scalar shifted-density power bounds are
  supplied by `QICLean.Analysis.FunctionalCalculus.ShiftedDensityPowers`.
- **Abstraction:** The native lift estimate is factored once. Product bounds use
  a private list induction; there is no new optimizer or contraction-chain type.
- **Notes:** These are distinct uses of existing isometry and CFC results, below
  the threshold for any additional tactic or general framework.

### Hermiticity of a doubled Hamiltonian — candidate (2026-10-13)

- **Pattern:** unfold `Matrix.doubledHamiltonian`, distribute the adjoint
  through its sum and Kronecker products, and use the original matrix's
  Hermitian identity and the adjoint identity for `1`.
- **Seen:** two local proofs, `hDH` in
  `TNLean/PEPS/Approximation/DoubledHamiltonian/SwappedSquareHamiltonian.lean`
  and `hDK` in
  `TNLean/PEPS/Approximation/DoubledHamiltonian/SupportedPhysicalBufferGaussian.lean`.
- **Abstraction:** if another occurrence is needed, consider a theorem
  that `A.IsHermitian` implies `(Matrix.doubledHamiltonian A).IsHermitian`
  beside the doubled-operator definition in QICLean.
- **Notes:** the present proofs use the same existing adjoint identities.
  The statement needs neither nonempty matrix indices nor Hermiticity of
  each original local interaction term. No new helper is introduced at
  these two occurrences.

### Coordinate exponential and canonical partial trace — candidate (2026-10-07)

- **Pattern:** replace one indexed factor in a reverse product by a linear
  insertion, use exact unitary covariance before differentiation, and apply
  Fermat's theorem to the squared norm of the actual output. Separately,
  transport the actual regional lift through the existing configuration
  equivalence and pair its pure state by the existing partial trace.
- **Seen:** `PEPS/AreaLaw/RegionalStates/RegionalFilters/RegularizedPatchCoordinate`,
  `RegularizedPatchStationarity`, `RegularizedPatchMarginal`,
  `RegularizedPatchDiagonalVariation`, and `RegularizedPatchListCoordinates`.
- **Abstraction:** the coordinate module factors the insertion linear map once;
  the marginal module exposes one full-region/global configuration isometry and
  one arbitrary-complex expectation theorem. Existing real-power covariance,
  exponential derivative, and finite-product reduced-state results are reused.
  The diagonal variation reuses positivity under unitary conjugation and cyclic
  trace to keep one changed density feasible, then restricts the norm minimum
  by monotonicity of squaring nonnegative numbers.
- **Notes:** these are distinct proofs, not three copies of one tactic block.
  No custom tactic or new optimizer/state structure is justified. Keep the
  actual product order and complex inner-product orientation explicit; neither
  trace-duality nor descending commutation is inferred by this pattern.
  The ordered-output identity uses `map_list_prod` and
  `Matrix.submatrix_mulVec_equiv` directly. Its local equality-instance argument
  generalizes the matrix power over the decision procedure before identifying
  the procedures by subsingleton elimination; this avoids rewriting through
  a dependent functional-calculus term. This argument occurs once.
  The scoped AreaLaw scan on 2026-10-14 found no repeated tactic block in the
  new ordered-output module at the default thresholds.
  The positional minimizer comparison reconstructs the reversed competitor
  with `List.equivSigmaTuple.symm.surjective`, then uses
  `List.ofFn_injective` for its region and exponent lists. These two projection
  comparisons occur in the same argument. The existing list lemmas and the
  objective-norm identity suffice; no additional tactic is introduced.
  The clipped-spectrum application uses `List.mem_reverse` and
  `List.forall_mem_ofFn_iff` twice to transfer positivity of exponents and
  feasibility of densities to that same factor list. Both occurrences are
  in `RegularizedPatchMinimizerClipping.lean`; the existing list lemmas suffice.

### Monotonicity of a regional-entropy supremum — candidate (2026-10-09)

- **Pattern:** apply `Real.sSup_le` with the nonnegativity of the target supremum,
  unpack a regional-entropy witness, and include its region in the target collection.
- **Seen:** two occurrences in `TNLean/PEPS/AreaLaw/Polygons/SafeRectangles/InitialBoxEstimate.lean`,
  `boxEntropy_mono` and `boxEntropy_antitone`.
- **Abstraction:** both proofs already use `Real.sSup_le`. A further helper is deferred
  until the same inclusion argument occurs in another module.
- **Notes:** the nonnegativity argument also covers an empty collection; an additional
  nonemptiness hypothesis would unnecessarily restrict these statements.

### Empty occurrence sets in circuit replacement — candidate (2026-10-08)

- **Pattern:** In a circuit induction, an identity, a private map, or a register
  permutation has an empty expanded-gate occurrence type. The occurrence
  equivalence is reflexive and participant preservation follows by eliminating
  the impossible occurrence.
- **Seen:** Three cases of
  `EffectCircuit.exists_replacementLocationsEquiv` in
  `PEPS/Approximation/EffectCircuitLocations.lean`.
- **Abstraction:** No new helper is needed within one induction. Before this
  argument is repeated in a second file, use an equivalence between empty types
  and a shared statement that participant preservation is vacuous on an empty
  domain.
- **Scan:** The focused approximation scan also found short equality-transport
  proofs in `EffectCircuitReplacement` and `EffectCircuitError`. These are
  defining equations of distinct dependent maps; they follow the existing
  congruence-after-identifying-layout-memories decision above. Tensor calculations
  reuse `clm_ext_tmul`, `rTensor_tmul`, and the existing preparation identities.

### Circuit expansion bounds under retained memories — candidate (2026-10-08)

- **Pattern:** Transport a property of the actual gate expansions through equal
  layout identifications, retained spectator registers, and source-free local
  words.
- **Seen:** `SourceCircuit.isExpansionBounded_castLayouts`,
  `isExpansionBounded_frameList`, and `isExpansionBounded_ofLocalWord` in
  `PEPS/Approximation/EffectReplacementExpansion.lean`.
- **Abstraction:** One predicate records both scalar coefficient and monomial
  counts, so the original-circuit induction proves both bounds together rather
  than repeating the chronology for each estimate. Actual source-position counts
  instead reuse the participant-preserving occurrence equivalence.
- **Notes:** Short equality elimination continues the earlier congruence decision.
  A fourth independent property of all gate expansions should be derived from a
  common occurrence-wise description before adding another structural induction.

### Evaluation under equal register lists — promoted (2026-10-08)

- **Pattern:** Apply a word whose input and output register lists have been
  identified to a vector identified with the original input.
- **Reuse:** `Word.eval_castLayouts_apply_heq` in
  `TNLean/Lattice/PartyCircuit/WordEvaluationTransport.lean` is the existing checked
  public proof from `SourceRegisterPermutation`. Its lower import position makes
  it available to `SourceSlotMaps`, `SelectiveSourcePreparation`,
  `SourceRegisterPermutation`, and `EffectCircuitPreparation`.
- **Refactor:** Remove the three identical private copies and move the public
  proof unchanged. Every call now uses the same declaration. Source inventories,
  prepared vectors, public hypotheses, and conclusions are unchanged.
- **Scouting:** `Circuit.eval_castLayouts_heq` already identifies the two maps;
  the value statement additionally identifies their dependent input vectors.
  Its proof uses core `congrArg`, `eq_of_heq`, and `heq_of_eq`; no custom tactic
  or new generic congruence theorem is introduced.

### Physical projection coordinates — promoted (2026-10-08)

- **Pattern:** Taking a physical basis component and then a discarded coordinate
  is the same as taking the tensor-product coordinate.
- **Reuse:** The existing proof `Word.repr_effectMap` in
  `PhysicalOutputContraction.lean` is public. Its original physical-output matrix
  consumer and the new `SeparatedOutputCoordinates` consumer use that one proof.
  The proposed duplicate in the latter module is removed.

### Physical error through an intermediate operator — candidate (2026-10-08)

- **Pattern:** Write `A - C = (A - B) + (B - C)`, apply the rectangular
  trace-norm triangle inequality, and add the two already proved error bounds.
- **Seen:** The private `rectangularTraceNorm_sub_le_sum` in
  `PEPS/Approximation/SampledOriginalCircuit.lean` and the final calculation in
  `PEPS/Approximation/ApproximateSourceSampling.lean`.
- **Abstraction:** These are two uses of the existing QICLean triangle inequality
  and `sub_add_sub_cancel`. Before a third independent use, look for a public
  rectangular trace-norm difference estimate in QICLean; if none exists, promote
  the short estimate there and replace both calculations. No new tactic is needed.

### Ambient depth variation on a scan ball — refactored (2026-10-11)

- **Pattern:** convert filtered-ball membership to an induced-graph distance bound,
  then apply `abs_ambientDepth_sub_le_planeDomainGraph` and reverse the absolute difference.
- **Seen:** `Scan/TerminalSplits.lean` has two occurrences; the private helper in
  `Scan/SideSeparation.lean` uses the same conversion.
- **Abstraction:** the new side-separation proofs share one private helper, so their
  three applications do not repeat this conversion. The mathematical estimate is
  already supplied by `abs_ambientDepth_sub_le_planeDomainGraph`.
- **Disposition:** `CollarScan.abs_depth_sub_anchor_le_planeDomainGraph_of_mem_ball`
  is now available in `Scan/GoodSampling.lean`, and the sampling, ancestry,
  probability, `SplitIntervals`, `PrefixApproximation`, `SideSeparation`, and
  `TerminalSplits` callers use it; the private copies are removed. No new tactic
  or geometric estimate is needed.

### Physical cardinality of a partial ambient layer — candidate (2026-10-09)

- **Pattern:** Project a physical region injectively to its ambient lattice subset,
  then use the ambient layer cardinality bound in the entropy dimension estimate.
- **Seen:** Two occurrences, in Geometry/TemplateEntropy.lean and
  WeakRectanglePartialRowEntropy.lean under TNLean/PEPS/AreaLaw/.
- **Abstraction:** A general cardinality lemma for filtering a physical region by
  an ambient finite set could replace the image-subset and cardinality chain.
- **Notes:** Both arguments retain the original vector and physical region.
  The existing disjoint-region entropy increment theorem is reused directly.
  The two cardinality chains differ only in their ambient geometric bounds.

### Source occurrence indices under composition and framing — candidate (2026-10-13)

- **Pattern:** Construct an occurrence-indexed equivalence by recursion on a
  source circuit, preserving the sum tags under composition and retaining
  the same occurrence under framing.
- **Seen:** `SourceCircuit.sourcePairEquiv` and its endpoint identity in
  `TNLean/Network/DistributedContraction/SourceSampleIndices.lean`.
- **Abstraction:** The slot enumeration reuses `SourceInventory.pairIndexEquiv`;
  Mathlib's injective map on unordered pairs supplies the participant image.
  The global source/sample identification reuses this occurrencewise equivalence.
- **Notes:** Two recursive constructions in one file; below the promotion
  threshold. The equivalence of unordered pair indices does not replace
  the original ordered endpoint spaces.

### Owners of fixed pair-source registers — candidate (2026-10-09)

- **Pattern:** From membership in a fixed source-register layout, use
  `List.mem_flatMap` to identify the pair, `List.mem_ofFn` to identify its
  slot index, and `PairSource.layout` to choose its left or right owner.
- **Seen:** `SourceInventory.restrict_endpointWord_eq_nil_and_eval_eq_id` in
  `PEPS/Approximation/EndpointWordRestriction.lean` and
  `SourceCircuit.restrict_allResidualSourceLayout_isNone` in
  `PEPS/Approximation/ActualSourceEmptyOwner.lean` (the latter is proposed
  separately in #8999). These are two mathematical uses across two files,
  rather than copies of one source proposal.
- **Abstraction:** At a third occurrence, prefer an ordinary lemma stating
  that every owner in `SourceInventory.slotLayout R U V` is the left or
  right owner of some slot `R.get i`. The assigned register spaces are
  irrelevant to that conclusion. A selector-exclusion corollary can then
  reuse that owner description.
- **Notes:** The rule of three is not yet met, so no new helper or tactic is
  added. The endpoint word's separate participating-party support proof
  remains necessary: a general local operation on empty registers may still
  name a participating party. The corpus scanner was run; unrelated reported
  patterns are outside this change.

### Prescribed slopes of actual fan edges — promoted (2026-10-09)

- **Pattern:** Extract the base and final radial slopes from the actual
  fan-triangle constructor.
- **Seen:** Three actual-fan specializations across
  `PEPS/AreaLaw/BirthRegions/InitialRegions/InitialRegionBoundaries.lean` and
  `PEPS/AreaLaw/BirthRegions/InitialRegions/InitialStarFrontiers.lean`. The radial exclusion in
  the nonemptiness argument needs the same constructor field.
- **Abstraction:** `cellFanPolygon_base_and_radial_isAllowedSlope` in
  `Geometry/CellFanSlopes.lean` gives both directions for arbitrary optional
  midpoint subdivisions. The constructor extraction is proved once; its
  existing complete proof is transferred unchanged.
- **Notes:** The two old extraction proofs and the private single-radial
  wrapper are removed. Existing callers select the required component of
  the shared theorem. No new tactic or geometric hypothesis is introduced.

### Initial-sector cut-set transport — candidate (2026-10-09)

- **Pattern:** Identify the center of a translated fan and equate its
  color-change radial union with the radial union at changes of the canonical
  initial identifier.
- **Seen:** The open-square and closed-half-square component correspondences
  in `PEPS/AreaLaw/BirthRegions/InitialRegions/InitialSectorComponents.lean`.
- **Abstraction:** Both use the canonical sector assignment and the existing
  adjacent-color equivalence. The common connected-partition proof is already
  shared by a private arbitrary-subset lemma in `FanRunComponents.lean`.
- **Notes:** The cut-set calculation occurs twice in one file, below the
  promotion threshold. If another consumer repeats it, prefer a lemma for
  the equality of the two radial unions.

### Unordered lattice-edge endpoint equality — candidate (2026-10-07)

- **Pattern:** Prove equality of unordered coordinate pairs by choosing the
  direct branch of `Sym2.eq_iff`, reducing both pairs with `Prod.ext`, and
  discharging their integer-coordinate equalities with `omega`.
- **Seen:** Four three-line occurrences in the four nearest-neighbour cases of
  `mem_rectangleBoundaryEdges` in `PEPS/AreaLaw/Polygons/Squares/ClosedSquare.lean`
  (scanner run 2026-10-07).
- **Abstraction:** Keep the local case proofs until the pattern has a consumer
  in a second file; prefer an endpoint-equality lemma if that reuse appears.
- **Notes:** The current occurrences are all in one proof, below the
  multiple-file promotion threshold. Crossing membership itself is already
  expressed by `ManyBody.mk_mem_edgeBoundary_iff`; no new tactic macro is needed.

### Physical regional density as a tensor-factor partial trace — candidate (2026-10-11)

- **Pattern:** Apply `ManyBody.regionState_eq_partialTrace` after splitting a physical
  state into the selected region and its complement (before step 4.0 this was
  composed with a bridge between two regional states, now deleted).
- **Seen:** Two occurrences in `PEPS/AreaLaw/RegionalStates/Regions/SelectedSchmidtEntropyBounds.lean`
  and `PEPS/AreaLaw/CollarEntropy/BoxExponent/BootstrapReplicaAbsorption.lean`.
- **Abstraction:** A regional-density identity could package the composition
  if a third use appears. The two existing public identities are reused here.
- **Notes:** The split state and the selected spectral set remain those of the
  supplied physical state. No normalization or gap premise is needed for the
  density identity itself. This is below the promotion threshold.

### Exact eigenvalue equations under configuration isometries — candidate (2026-10-09)

- **Pattern:** transport a matrix-vector equation through the configuration
  isometry, then pass between Euclidean vectors and their coordinate functions.
- **Seen:** the energy equation, simultaneous symmetry and two auxiliary
  projection equations in `PEPS/AreaLaw/RegionalStates/Regions/GlobalSchmidtBellPrevector.lean`.
- **Abstraction:** all four equations use one local arbitrary-matrix transport
  lemma, itself an application of
  `Matrix.toEuclideanLin_reindex_piLpCongrLeft` in
  `QICLean/Spectral/Eigenvalue/MatrixReindexEuclidean.lean` (QICLean dependency).
- **Notes:** the four applications occur in one module. A shared scalar-eigenvalue
  corollary is appropriate if the same conversion occurs in another module;
  the underlying matrix-action identity is already shared.

### Excluding a party outside the image of an owner map — candidate (2026-10-11)

- **Pattern:** Rewrite the parties of a restriction as a filtered image,
  extract the original owner from image membership, and contradict the
  selector using exclusion from the owner map. The no-party theorem then
  gives the identity on the empty memory.
- **Seen:** `Word.restrict_mapOwner_eval_eq_id_of_disjoint` in
  `TNLean/Lattice/Compression/WordOwnerRestriction.lean` and
  `Word.restrict_localPart_mapOwner_eval_heq_id_of_disjoint` in
  `TNLean/Lattice/Compression/SourceWordParties.lean` (two occurrences).
- **Abstraction:** At a third occurrence, share the restriction lemma for
  a party absent from the original participating-party set, before applying
  the relabelling identities.
- **Notes:** Named scalar local maps belong to the participating-party set.
  Excluding register owners alone would not exclude those scalar operations.

### Projection commutation from an invariant subspace — promoted (2026-10-11)

- **Pattern:** show that a symmetric operator preserving a subspace commutes
  with its orthogonal projection, via `eq_starProjection_of_mem_of_inner_eq_zero`.
- **Seen:** private copies in `MixedEndpointOpenSectors` and
  `MixedEndpointReducingSectors`, and the joint reducing-sector proofs.
- **Abstraction:** `Submodule.commute_starProjection_of_invariant` in
  QICLean's `Analysis/ReducingProjectionGap.lean` (moved from TNLean); the private
  copies were removed and their call sites use the public theorem.

### Block-supported mixed tree contractions — promoted (2026-10-06)

- **Pattern:** Expand a product of analysis/synthesis matrices supported on
  one common endpoint summand, split the three finite sums by that summand,
  and take the normalized trace without assuming the endpoint dimensions
  are nonzero.
- **Seen:** The sequential-action, fusion-action, and left/right fusion-tree
  calculations in `MixedEndpointMPOActionSymbols.lean` and
  `MixedEndpointMPOFusionSymbols.lean`.
- **Abstraction:** `mixedEndpointTripleAnalysis_mul_synthesis`,
  `mixedEndpointTripleAnalysis_trace_mul_synthesis`, and
  `mixedEndpointTripleAnalysis_normalizedTrace_mul_synthesis` in
  `MixedEndpointTripleMaps.lean`; `finDimension_mul_normalizedTrace`
  handles the zero-dimensional case separately from field cancellation.
- **Notes:** The coefficient weights use the final state bond for L and
  the final operator bond for F. Equal coefficients are inherited; unequal
  coefficients are dimension-weighted, not averaged without weights.
### Integer quotient-interval cardinality — promoted (2026-10-09)
- **Pattern:** bound the cardinality of an integer quotient interval by
  monotonicity of division and the two endpoint remainder inequalities.
- **Seen:** two coordinate estimates in each of
  `Geometry/TemplateDyadicRows.lean` and `Geometry/RectangleMixedSquares.lean`.
- **Abstraction:** `TNLean.PEPS.AreaLaw.Geometry.quotient_interval_card` in
  `TNLean/PEPS/AreaLaw/Polygons/Squares/QuotientIntervals.lean`.
- **Notes:** the divisor is positive and the endpoints are ordered; negative
  endpoints are allowed. The existing statement and proof are unchanged,
  and both counting modules use the shared theorem.
### Capped dyadic summation by scale — candidate (2026-10-09)
- **Pattern:** group a finite sum over the actual capped dyadic partition
  by its scale coordinate; replace each fibre's constant sum by its
  cardinality times the scale weight.
- **Seen:** the rectangle-shell weighted covering and the two template
  covering proofs in [PR #9000](https://github.com/LionSR/TNLean/pull/9000).
- **Abstraction:** Geometry.sum_cappedDyadicPartition_by_scale in
  TNLean/PEPS/AreaLaw/Polygons/Squares/CappedDyadicPartitionByScale.lean.
- **Notes:** the rectangle argument uses the shared identity. The existing
  template arguments still need the corresponding refactoring in their
  owning PR. The identity is valid for signed real weights, empty
  partitions and cap zero; no positivity premise is necessary.
### Entropy summation over selected dyadic rectangles — candidate (2026-10-09)
- **Pattern:** intersect a disjoint lattice partition with the same physical
  region, apply entropy subadditivity for the same unit vector, and sum a
  pointwise rectangle estimate using the exact side length of each cell.
- **Seen:** the template core and shell estimates in
  `Geometry/TemplateBoxEntropy.lean` (the separately developed template
  argument), `WeakRectangleShellEntropy.lean`, and the real-clearance
  template estimate in `Geometry/TemplateBoxEntropyReal.lean`.
- **Abstraction:** the shared public theorem
  `Geometry.regionEntropy_filter_le_weighted_cover_of_forall` in
  `Geometry/CappedDyadicEntropyCover.lean`, which takes a bound on each
  selected square. `Geometry.regionEntropy_filter_le_weighted_cover`
  specializes it to a safe-box estimate with natural clearance; the
  real-clearance estimate derives each square's bound from its own
  clearance argument and calls the general form directly.
- **Notes:** the rectangle shell uses the shared theorem. The template
  consumers retain the same proof terms when their four physical-cover
  declarations move to this module; that extraction is coordinated with
  the template development. No sign condition on C or e is needed for
  the entropy summation itself.
### Fixed rounded-collar threshold — promoted (2026-10-09)
- **Pattern:** obtain the fixed collar exponent bounds, choose one threshold
  for the rounded half-side estimate, enlarge it to at least one, and derive
  positivity and clearance for all safety parameters.
- **Abstraction:** `Scan.exists_bootstrap_collar_clearance` now records
  threshold positivity, collar positivity, the half-side bound and clearance
  in one statement.
- **Consumers:** `InitialRoundedCollarEntropy.lean` and
  `RoundedShellEntropy.lean` reuse this statement. Its defining proof handles
  the numerical argument once; no separate predicate or compatibility alias
  is introduced.

### Tensoring an intertwining identity — candidate (2026-10-11)

- **Pattern:** Extend an intertwining identity for a map on one memory by
  tensoring it with a fixed map on another memory. Compare elementary tensors
  with `clm_ext_tmul` and apply congruence to the original identity.
- **Seen:** The private `tensor_factorization` helper in
  `TNLean/Lattice/PartyCircuit/PartyLocalMaps.lean` and
  `TNLean/Lattice/Compression/CanonicalPartyFactorization.lean` (two occurrences).
- **Abstraction:** At a third occurrence, share the operator identity in a
  lower-level tensor-map module, or use Mathlib's `TensorProduct.mapL_comp`.
- **Notes:** The new theorem identifies the actual singleton restrictions
  without a norm bound; the existing theorem provides existential contractions.
  Neither theorem replaces the other by cancellation when a factor vanishes.
  The small helper is retained unchanged for the first compiler diagnostic.

### Selecting the exterior owner — promoted (2026-10-11)

- **Helper:** `partySelector_none` in
  `TNLean/Lattice/Compression/PartySelector.lean` identifies selection of the
  exterior owner with `Option.isNone`.
- **Use:** Rewrite the selector in an already inferred restriction identity,
  then compose the resulting heterogeneous equalities.
- **Occurrences replaced:** `SourcePrivatePreparationRestriction.lean`,
  `AllPartialGate.lean`, and `NoneResidualScalar.lean` previously repeated
  function extensionality and the two optional-owner cases.
- **Scope:** A lemma suffices; no new tactic or simplification attribute is
  needed.

### Composing scalar maps on empty register memories — candidate (2026-10-11)

- **Pattern:** Identify the input, intermediate and output register lists with
  the empty list, then compose two heterogeneous scalar-map identities.
- **Seen:** The private `scalar_comp_heq` helpers in `NoneResidualOperations.lean`
  and `NoneSourceWordScalar.lean` (two occurrences).
- **Abstraction:** At a third occurrence, share the scalar composition lemma
  in a lower-level module and retain the explicit empty-layout assumptions.
- **Notes:** The two scalars may vanish. No cancellation or normalization is used.

### Matrices of actual maps in orthonormal coordinates — promoted (2026-10-11)

- **Helper:** `matrix_repr_eval_eq_toMatrix` in
  `TNLean/Lattice/Compression/BasisMatrixOperator.lean` identifies the matrix
  formed from the coordinate entries with the linear map's matrix.
- **Use:** Apply the identity before multiplying, summing or changing bases,
  rather than repeatedly comparing entries and simplifying the two basis
  coercions.
- **Occurrences replaced:** `ActualPartySourceMatrix.lean`,
  `ActualMixedSourceMatrix.lean`, and `ActualSampledEndpointInputWord.lean`.
- **Scope:** Arbitrary actual continuous linear maps and finite orthonormal
  bases; empty coordinate sets and zero maps are included. A lemma suffices.

### Restriction under identification of equal layouts — promoted (2026-10-12)

- **Pattern:** Eliminate equal input and output register lists before comparing
  restriction with their canonical identification.
- **Seen:** `AbsorbedRestriction.restrict_castLayouts_word_heq`, the former
  `SampledEndpointExteriorIdentity.restrict_castLayouts_eval_heq`, and
  `EndpointWordRestrictionCongruence.restrict_castLayouts_congr`.
- **Abstraction:** `Word.restrict_castLayouts` in `WordRestriction.lean`
  states that restriction commutes with canonical identification of the
  input and output lists. Its single proof eliminates both equalities.
- **Refactor:** The endpoint congruence rewrites by this identity. The sampled
  exterior proof applies evaluation and the existing evaluation-transport
  lemma. The actively used private word comparison in `AbsorbedRestriction`
  derives its heterogeneous conclusion from the same identity and the
  existing single-word transport lemma.
- **Notes:** Every original public signature and source-free hypothesis is
  retained. No arbitrary heterogeneous-equality premise or new isometry is
  introduced. Compilation of this promotion is pending with the endpoint
  congruence development.
- **Input-only form (2026-10-13):** `Word.restrict_castInput_eval_heq` in
  `WordRestriction.lean` derives the evaluation identity for a word cast along
  an equality of its input layout only from `Word.restrict_castLayouts` with
  equal output layouts and the evaluation-transport lemma. It replaced the
  byte-identical private helpers of `NoneResidualOperations.lean` and
  `NoneResidualScalar.lean`, where the word identity cannot be applied by
  rewriting because the restriction's source argument depends on the cast
  word.

### Actual-round cross-band commutation — candidate (2026-10-11)

- **Pattern:** Apply `actualRoundData_induction` to a choice-independent property,
  then use the actual charge and fill commutation theorems at history length
  `j.val / 2`.
- **Seen:** The local common-error proof in `Scan/ActualRoundTransport.lean`
  and `actualRoundData_crossBandCommute` in `Scan/ActualRoundEntropy.lean`.
- **Abstraction:** The latter now supplies the named assertion to the entropy
  integrability proof and its regression fixture. The independent parent module
  remains unchanged; moving this declaration into a common earlier module would
  be appropriate if a third production consumer appears.
- **Notes:** Two production occurrences, with no new tactic or additional
  geometric hypothesis. Exact root telescoping reuses Mathlib's
  `Fin.sum_univ_eq_sum_range` and `Finset.sum_range_sub'` rather than proving a
  second finite-sum cancellation theorem.

### Selected affected owners have singleton fibres — promoted (2026-10-13)

- **Pattern:** prove that an original party maps to the retained owner of an
  affected party if and only if the two original parties are equal, by splitting
  on whether the first party is affected.
- **Seen:** three occurrences, in `AllPartySingletonComparison.lean`,
  `AllPartySingletonCircuitComparison.lean`, and
  `IncidentSourceWordComparison.lean`, under `PEPS/Approximation/`.
- **Abstraction:** the existing `affectedOwner_eq_iff` in `AffectedOwners.lean`.
  Its second alternative requires both parties to be exterior and is excluded
  by the retained party's hypothesis `A p = true`.
- **Refactor:** each proof applies the characterization directly and simplifies
  the fixed retained owner. The three blocks lose five lines each; theorem
  statements, labels, and source-register identifications are unchanged. No
  additional lemma or tactic is introduced.

### Restricted mixed physical coordinate trace — promoted (2026-10-13)

- **Pattern:** Form the same mixed coordinate matrix from two restricted
  source-to-output words and one restricted source-input word, then trace
  the prescribed private output coordinates.
- **Seen:** The local sampled factors in `ActualSampledPhysicalFactors`, the
  empty-party scalar in `ActualSampledExteriorScalar`, and their comparison
  in `ActualSampledPhysicalScalar` use this same trace.
- **Abstraction:** `PartyCircuit.restrictedMixedPhysicalTrace` in
  `RestrictedMixedPhysicalTrace.lean` owns the exact matrix expression.
  The sampled factors and exterior scalar use the same definition; their
  comparison retains that expression instead of expanding the circuit words.
- **Notes:** The exterior computation identifies the coordinate-entry
  matrix with `LinearMap.toMatrix` while its words are still arbitrary,
  using the existing `matrix_repr_eval_eq_toMatrix`. The actual circuit
  is substituted afterward. No hypotheses or proof limits are added.
  The extracted definition has a named axiom check.

### Restricting framed words before owner relabelling — candidate (2026-10-14)

- **Pattern:** Restrict a source-free word with an ordered spectator prefix,
  then relabel its owners. Compare this evaluation with the selected word
  relabelled first and framed by the relabelled selected spectator list.
- **Seen:** The private `eval_mapOwner_restrict_frameList` in
  `WordSelectedOwnerLocalPart.lean` and `restrict_frameList_mapOwner_eval_heq`
  in `IncidentSourceWordComparison.lean`, under `PEPS/Approximation/`.
- **Abstraction:** Both reuse `Word.restrict_frameList_eval_heq`,
  `Word.eval_mapOwner_heq`, `Word.mapOwner_frameList_heq`, and the existing
  owner-map append identities before substituting concrete words. At a third
  occurrence, share this calculation as a word lemma; no new tactic is needed.
- **Notes:** Two known occurrences. The preparation application retains the
  original spectator and source order; no hypothesis or proof limit is added.
  Hosted verification of the new application remains pending.

### Equality from two word-evaluation comparisons — candidate (2026-10-14)

- **Pattern:** Compose two heterogeneous evaluation comparisons through an
  intermediate word, then obtain an equality when the first and last words
  have identical input and output layouts.
- **Seen:** The private `selectedPreparedWordComparison_of_word_heq` in
  `IncidentSourceWordComparison.lean` and `eval_eq_of_two_word_comparisons` in
  `IncidentSampledEndpointComparison.lean`, under `PEPS/Approximation/`.
- **Abstraction:** Both use the existing `Word.eval_heq`, `HEq.trans` and
  `eq_of_heq` as applicable. The calculations are checked for arbitrary words
  before the actual circuit and sampled maps are supplied. The latter private
  helper isolates a concrete composition that exceeded the checking limit.
- **Notes:** Two known occurrences, with different intermediate premises. At a
  third occurrence, share the weakest word-level statement that covers the
  applications. Public hypotheses and proof limits remain unchanged; hosted
  acceptance and timing of the new application remain pending.

### Coordinate matrices of selected words — candidate (2026-10-14)

- **Pattern:** Form a word's coordinate matrix in prescribed orthonormal
  input and output bases using `LinearMap.toMatrix`.
- **Seen:** Three matrix initializers and three coordinate terms in the generic
  comparison in `PEPS/Approximation/IncidentSampledPhysicalFactor.lean`.
- **Abstraction:** The private `wordCoordinateMatrix` applies the existing
  matrix constructor to arbitrary words and bases before the actual incident
  data are supplied. The existing `matrix_repr_eval_eq_toMatrix` identifies
  the result with the coordinate-entry formula. The partial trace is unchanged.
- **Notes:** Six calls in one file. A matching use in another file would meet
  the promotion threshold. This isolates the repeated basis conversion at the
  closed build's checking-limit diagnostic; no hypothesis or limit is added.
  Hosted acceptance and timing remain pending.

### Fixed vectors under replica-coordinate equivalences — candidate (2026-10-13)

- **Pattern:** identify a transported projector as a matrix submatrix along an
  equivalence, apply `Matrix.submatrix_mulVec_equiv`, and cancel the equivalence
  with its inverse in a precomposed vector.
- **Seen:** three occurrences in
  `TNLean/PEPS/AreaLaw/Scanner/Rounds/AugmentedReplicaPrevectorProperties.lean`: full copy
  symmetry and the two branches for the original auxiliary labels.
- **Abstraction:** the matrix transport is already Mathlib's
  `Matrix.submatrix_mulVec_equiv`. A separate fixed-vector corollary may be useful
  if the final composition cancellation recurs in another file.
- **Notes:** all three uses are in one file, below the two-file promotion
  threshold. No nonzero vector or nonempty index type is required.

### Colors descended to connected fan runs — candidate (2026-10-14)

- **Pattern:** Apply `SimpleGraph.ConnectedComponent.lift` to the triangle
  colors, using `cellFanRun_color_eq` on the reachability of a walk.
- **Seen:** The private `runColor` in
  `PEPS/AreaLaw/BirthRegions/InitialRegions/InitialRegions.lean` and
  `repairFanRunExteriorColor` in
  `PEPS/AreaLaw/BirthRegions/RepairStages/RepairReplacementRegions.lean`.
- **Abstraction:** Mathlib already supplies the component descent. A common
  color function for `CellFanRun` would remove the two applications if the
  same expression is needed in another module; no additional tactic is needed.
- **Notes:** Two occurrences in two files. The repair construction retains
  its explicit exterior-color argument, while the initial family uses the
  colors of its actual belt fan. Neither requires a representative of a run.

### Actual completed and pre-charge terminal family — promoted (2026-10-14)

- **Pattern:** form the finite family of completed and pre-charge histories
  through one horizon, and map the actual fill and charge leaves to their
  literal physical partitions.
- **Seen:** `Scan/ActualRoughUpper.lean` and `Scan/ActualSharpUpper.lean`.
- **Abstraction:** `CollarScan.ActualTerminals` in
  `Scan/ActualTerminalPartitions.lean` owns the six extracted definitions
  and leaf-partition identities. Definitions and proofs are unchanged;
  the former private declarations are now shared.
- **Notes:** The rough theorem and proof remain byte-identical. The sharp
  comparison reuses its geometric and symmetric-coordinate identities but
  changes the mathematical input to the common signed moment interval and
  retains the actual weighted postselected entropy contribution. No custom
  tactic, reduced hypothesis, or enlarged elaboration budget is introduced.

### Receiving and middle regions — candidate (2026-10-15)

- **Pattern:** Apply `Finset.disjoint_filter.mpr` and derive the impossible equality
  `some false = none` from the two prescribed values of the partition function.
- **Seen:** `CollarScan.actualTerminal_sharpLower_geometry` in
  `TNLean/PEPS/AreaLaw/CollarEntropy/NormComparisons/ActualSharpLower.lean` and the receiving/middle
  disjointness step in `ActualRoughLower.lean`.
- **Abstraction:** Mathlib's `Set.pairwiseDisjoint_filter` states that distinct
  fibres of a function are disjoint. It is a candidate replacement for both
  local equality contradictions; `Finset.disjoint_filter` supplies the current
  finite-set step.
- **Notes:** Two occurrences in two files; below the promotion threshold.
  The typed contradiction avoids simplifying the surrounding entropy and
  representation-theoretic hypotheses.

### Safe-box child entropy partitions — candidate (2026-10-15)

- **Pattern:** Identify a rectangle region with the disjoint union of its
  child regions, then apply finite-product entropy subadditivity to the
  original normalized vector.
- **Seen:** `TNLean/PEPS/AreaLaw/Polygons/SafeRectangles/InitialBoxEstimate.lean` and
  `TNLean/PEPS/AreaLaw/CollarEntropy/BoxExponent/BoxClearanceComparison.lean`.
- **Abstraction:** The geometric partition and the entropy inequality already
  have separate lemmas. If a third use appears, a lemma for the entropy of
  the rectangle partition would remove the repeated union and disjointness
  arguments.
- **Notes:** Two occurrences in two files, below the promotion threshold.
  The physical domain and vector remain the same on every child.

### Explicit identities for rounded scales — candidate (2026-10-15)

- **Pattern:** State the defining natural-number equalities for rounded scales
  before rewriting scalar estimates that use those scales. Rewrite the
  quotient defining the number of bands before its window-length numerator.
- **Seen:** The energy and error-budget estimates in
  `Scan/SourceBootstrapEntropy.lean` (two occurrences in one module).
- **Abstraction:** Retain the local equalities until reuse in another module
  warrants a shared lemma. No additional tactic is needed.
- **Notes:** Explicit types keep the physical hypotheses out of the arithmetic
  simplification. This is below the promotion threshold.

### Nonzero dimensions from positive spectral cardinality — promoted (2026-10-15)

- **Pattern:** Obtain the nonzero dimension instance from a proved positive
  cardinality of the selected spectral set.
- **Abstraction:** Use Mathlib's `NeZero.of_pos`, rather than repeating the
  nonzero-cardinality constructor argument.
- **Consumers:** `Scan/SourceRoughSelection.lean`,
  `Scan/SourceBootstrapEntropy.lean`, `Scan/SourceSelectedSharpComparison.lean`,
  `Scan/SourceSelectedSharpEnergy.lean`, `Scan/SourceSelectedSharpDensity.lean`,
  `Scan/SourceSelectedDensity.lean`, `Scan/SourceSelectedEnergy.lean:224`,
  `Scan/SourceActualInformation.lean`, and `Scan/SourceFinalInformation.lean`.
- **Notes:** Positivity comes from the existing spectral-window witness; no
  nonzero-dimension hypothesis is added to any theorem.

### Physical safe-box bounds at the minimal integer clearance — candidate (2026-10-15)

- **Pattern:** Apply the physical entropy bound at clearance `d + 1`, with
  `d = 2 * R + 10`, and transfer it to `d` using the rectangle-subdivision
  comparison before treating an arbitrary real clearance.
- **Seen:** `PEPS/AreaLaw/CollarEntropy/BoxExponent/PhysicalSafeBox.lean` and
  `PEPS/AreaLaw/CollarEntropy/CollarInformation/PhysicalCollarInformation.lean`.
- **Abstraction:** The comparison itself is already a theorem. A common
  physical estimate at clearance `2 * R + 10` would remove the repeated
  choice of coefficient and its positivity proof if a third use appears.
- **Notes:** Two occurrences in two modules, below the promotion threshold.
  The coefficient is chosen before every real clearance and finite instance.

### Passing from real clearance to integer clearance — candidate (2026-10-17)

- **Pattern:** Multiply a comparison between clearance parameters by a
  nonnegative rectangle size, combine it with the strict distance bound, and
  use `exact_mod_cast` to obtain integer safety.
- **Seen:** `exists_condEntropy_le_initialBuffer_real` in
  `PEPS/AreaLaw/Polygons/SafeRectangles/InitialBufferReal.lean` and
  `exists_regionEntropy_safe_rect_le_boxError` in
  `PEPS/AreaLaw/CollarEntropy/BoxExponent/PhysicalSafeBox.lean`. The separation comparison in
  `sublinearCollarBound_real` in `PEPS/AreaLaw/CollarEntropy/CollarInformation/PhysicalCollarInformation.lean`
  uses the same multiplication and strict-inequality argument over the reals.
- **Abstraction:** The two integer-safety proofs already use
  `mul_le_mul_of_nonneg_right`. A common clearance comparison lemma could
  combine that argument with the cast when another integer-safety use arises.
- **Notes:** Two integer-safety occurrences in two modules, with a related
  real-separation argument in a third module. The separation argument has no
  integer cast, so a shared statement should distinguish these conclusions.

### Relabeling finite-product information through regional entropies — candidate (2026-10-15)

- **Pattern:** Expand mutual or conditional mutual information, move finite-region
  unions through the site bijection, and apply the existing regional entropy
  relabeling theorem to each term.
- **Seen:** `finiteProductMutualInformation_relabel` in
  `PEPS/Approximation/Information/CoarseInformation.lean` and
  `exists_cell_conditionalMutualInformation_le_square_of_sublinearCollarBound` in
  `PEPS/Approximation/Information/SquareCellConditionalInformation.lean`.
- **Abstraction:** Both occurrences use `finiteProductEntropy_relabel` and
  `Finset.map_union`. A third occurrence would justify a separate conditional
  mutual-information relabeling theorem; no new abstraction is needed here.
- **Caveat:** The state and all regions must use the same site equivalence.
  No normalization assumption is required for the entropy identity itself.

### Integer lattice distances in the real plane — candidate (2026-10-15)

- **Pattern:** Express the real coercion of the integer sup distance as the
  product metric between the corresponding real coordinate pairs, using
  `Prod.dist_eq`, `Real.dist_eq` and integer cast lemmas. A common real
  translation cancels by `dist_add_right`.
- **Seen:** The local distance identities in
  `PEPS/Approximation/Information/CellConditionalInformation.lean` and
  `coarse_mutualInformation_le_translated_square` in
  `PEPS/Approximation/Information/CoarseInformationFromGap.lean`.
- **Abstraction:** Two occurrences in two modules. A third use should promote
  the cast identity to a geometric lemma; the translation cancellation already
  uses Mathlib's standard identity.

### Eighth-root separation of a vanishing density remainder — candidate (2026-10-15)

- **Pattern:** Apply `Real.rpow_le_rpow` to a nonnegative density bounded by
  `δ + ρ`, then use `Real.rpow_add_le_add_rpow` at exponent `1 / 8` to separate
  the principal term from the replica remainder.
- **Seen:** Two occurrences, in `PEPS/AreaLaw/CollarEntropy/ChargePoints/EnergyBalance.lean` and
  `PEPS/AreaLaw/Collar/Scales/SelectedEnergyDelta.lean`.
- **Abstraction:** The existing Mathlib inequalities provide the two-step
  argument. The latter module also supplies the complete scalar energy
  implication, `selectedEnergy_le_of_density_le_add`, for use by physical
  selected-point estimates. No additional tactic is proposed.
- **Notes:** No multiplication by `1 - p` is allowed before its sign is known.
  The scalar implication instead uses `1 - p ≤ 1` on nonnegative terms.

### Unpacking the supplied target and its spectral data — rejected (2026-10-16)

- **Pattern:** Introduce the named local definitions, unpack the truncated
  ground-state and spectral-window witnesses, and pass these same witnesses
  to the conclusion while continuing with their remaining properties.
- **Seen:** The common witness block in `Scan/SourceActualInformation.lean:203`,
  `Scan/SourceSelectedSharpDensity.lean:236`, and
  `Scan/SourceSelectedSharpEnergy.lean:242`; the rough-density version in
  `Scan/SourceSelectedDensity.lean:230` has a different tuple of conclusions.
  `Scan/SourceSelectedEnergy.lean:218` retains the density witnesses directly.
- **Abstraction:** The mathematical data already come from the shared source
  comparison theorems. The nonzero-dimension consequence uses the promoted
  `NeZero.of_pos`. No additional mathematical lemma is proposed for the
  introductions and conjunction projections themselves.
- **Notes:** The sharp versions carry the marginal budget and two regional
  entropy families; the rough version omits these and has a different size
  bound tuple. An identical short destructuring block is present, but a
  tactic hiding these dependent witness choices would obscure which state
  and labels are retained. A shared data interface should be considered only
  if a subsequent mathematical theorem needs that interface independently;
  it is not part of the present proof completion.

### Facts about the jointly chosen initial marks — promoted (2026-10-16)

- **Pattern:** Recover the same two residue choices and finite mark set used by
  the initial repair stage, then project a geometric property from their
  existence theorem.
- **Seen:** Two proof occurrences:
  `TNLean/PEPS/AreaLaw/BirthRegions/Stars/RepairInductionMetric.lean`,
  `initialRepairStage_scale_separated`, and
  `TNLean/PEPS/AreaLaw/BirthRegions/FinalRegions/RepairMarkMesh.lean`,
  `RepairMetricHypotheses.repairStage_location_mem_affineMesh`.
  The definitions in `RepairStage` and `RepairBirthRank` also refer to these
  same choices; they are not additional proofs of a geometric property.
- **Abstraction:** The lemma
  `TNLean.PEPS.AreaLaw.Geometry.initialRepairStage_mark_spec` in
  `TNLean/PEPS/AreaLaw/BirthRegions/RepairStages/RepairStage.lean` records sparse cell
  counts, finite layer support, incidence, scale minimality, separation, and
  injectivity for the actual chosen initial family. It retains the residue
  choices used by the actual regions and introduces no new mark family.
- **Refactor:** The metric proof uses incidence and separation directly. The
  mesh proof reconstructs membership in a selected belt from the incident
  cell supplied by the lemma, then retains the existing mesh argument and
  induction step. Both theorem statements remain unchanged.
- **Line comparison:** The metric proof decreases from 9 to 4 nonblank proof
  lines, and the mesh proof from 24 to 23. The shared lemma has 5 proof lines:
  the two consumers and the common proof therefore use 32 lines rather than
  33. These counts exclude statements, documentation, imports, and the other
  declarations in the modules.
- **Verification:** The shared lemma and both rewritten consumers have
  passed ordinary builds and imported named axiom checks with only the
  three standard axioms. Both rewritten consumers also passed strict
  source checks and named source checks.
- **Further use:** The uniform weighted initial-mark estimate
  `exists_uniform_initialRepairStage_weighted_sum_bound` also uses the same
  chosen-family facts. Its finite layer partition uses incidence, and its
  summation estimate uses the sparse cell counts. The roots and residue
  choices remain those of the actual initial family. The estimate has passed
  strict checking, ordinary compilation, and its exact named imported axiom
  check. This third use is separate from the two refactored consumers in the
  line comparison above. No new tactic, simp attribute, or proof limit is
  introduced.

- **Initial belt count:** `exists_uniform_initial_belt_card_bound` in
  `TNLean/PEPS/AreaLaw/BirthRegions/RepairStages/InitialBeltCount.lean` also uses the sparse
  cell counts and finite layer support from the shared specification. The
  original selected cells and their actual run identifiers are retained.
  This is a fourth direct use, with strict, ordinary, and exact-name imported
  standard-three verification complete. The finite-prefix mark-count proof
  calls the weighted estimate; it is not another direct extraction of the
  chosen-family facts.

### Summing sparse selected layers with a uniform dyadic budget — candidate

- **Pattern:** Choose the polynomial dyadic budget before the geometric data,
  bound each summand by a nonnegative geometric coefficient times the fixed
  polynomial-decay term, sum over the actual finite supported layers, factor
  the coefficient, and apply the numerical budget.
- **Occurrences:**
  `exists_uniform_initialRepairStage_weighted_sum_bound` in
  `TNLean/PEPS/AreaLaw/BirthRegions/RepairStages/RepairInitialWeightedCount.lean` and
  `exists_uniform_initial_belt_card_bound` in
  `TNLean/PEPS/AreaLaw/BirthRegions/RepairStages/InitialBeltCount.lean`.
- **Existing abstraction:** `exists_uniform_polynomial_dyadic_sum_bound`
  already supplies the numerical estimate. Both applications retain the
  same jointly chosen initial cells; their finite layer sets come from actual
  carriers or selected-cell support.
- **Possible next abstraction:** If a third proof repeats the summation step,
  first consider a lemma in `PolynomialBudget` for a finite sum with a
  pointwise polynomial-dyadic upper bound and a nonnegative common
  coefficient. Its budget must still precede the coefficient and all
  geometric data. No new tactic is needed.
- **Notes:** The initial-mark application permits signed weights and handles
  their layer partition before this summation step. Finiteness must be proved
  before using either finite-support sums or `Nat.card`. The belt count
  concerns the literal belt summand, and supplies no count of all initial
  primary identifiers. These are two occurrences across two files; no third
  occurrence has yet been recorded.

### Counting fresh replacement identifiers — candidate (2026-10-16)

- **Pattern:** Bound the cardinality of the actual replacement identifier family
  by eight times the parent mark count. Remove the unique generation tag,
  sum the connected-run counts over nonterminal parents, apply the bound of
  eight runs per parent, and bound the parent subtype by the whole mark family.
- **Seen:** The same sixteen-line block occurs in
  `PEPS/AreaLaw/Geometry/RepairRetainedPrefixCount.lean:80–95` and
  `PEPS/AreaLaw/Geometry/RepairNonprimaryRetainedCount.lean:100–115`.
  Both occurrences count the existing generation–parent–run identifiers;
  they do not identify coincident parent locations or require disjoint regions.
- **Abstraction:** A later third use would justify a lemma for the cardinality
  of `RepairReplacementIndex` under finiteness of the parent marks.
  No new helper, tactic or promotion is introduced here. Only two occurrences
  are presently identified, and no further use is being assumed.
- **Detection:** The existing pattern scanner, run with `--min-count 2` on
  private copies of these two modules and `InitialBeltCount`, reports one
  repeated five-line tactic sequence within this block. Direct source
  comparison confirms equality of all sixteen lines. The initial-belt proof
  uses the same fan-run bound in a different layer-and-cell sum and does not
  supply a third occurrence of this generation–parent–run block.

### Preservation under iterated retention — candidate (2026-10-16)

- **Pattern:** A quantity preserved by one retention step is preserved by every finite iteration. The proofs of color and characteristic-length preservation are each `exact Nat.rec rfl (fun _ ih ↦ ih) n`; remembered-birth preservation (`repairStage_birth_oldInclusion`, `RepairBirthLatticePoint.lean`) is the same induction written with `induction n`.
- **Seen:** `TNLean/PEPS/AreaLaw/BirthRegions/RepairStages/RepairRankZeroAncestry.lean`, in `repairStage_color_oldInclusion` and `repairStageCharacteristicLength_oldInclusion`, and `TNLean/PEPS/AreaLaw/BirthRegions/RepairStages/RepairBirthLatticePoint.lean`, in `repairStage_birth_oldInclusion`.
- **Abstraction:** The existing natural-number recursor already expresses the shared induction in one line. No further helper or tactic is proposed.
- **Notes:** Each occurrence is a one-line induction, so a shared lemma would not shorten the proofs.

### Agreement outside a finite support — candidate (2026-10-17)

- **Pattern:** Identify agreement outside a finite support with agreement off its subtype inclusion when comparing two local lifts.
- **Seen:** Two proofs, in `Circuit/EntropySupport.lean`, `mem_supportedOperators_of_isSupportedOn`, and `PEPS/AreaLaw/RegionalEntropyBridge.lean`, `localLift_eq_entropyLocalLift` (all since deleted).
- **Possible abstraction:** A lemma identifying these two agreement conditions if a third use appears. The current two occurrences do not require a new public lemma.
- **Notes:** Both comparisons reuse the existing local-lift entry formula. The Circuit result imports no PEPS or MPS module.

### Choosing sites in nonempty interaction supports — candidate (2026-10-17)

- **Pattern:** Choose a site in each nonempty interaction support and retain its membership proof.
- **Seen:** The two proofs of the former chain Lieb–Robinson module; the localization
  proof is now in QICLean's `ManyBody/Dynamics/GraphLocalization.lean`, and the
  commutator estimate is the graph theorem applied to the path graph.
- **Possible abstraction:** A support-choice lemma if a third substantive use appears. The diameter comparison is already a shared private lemma; two choices in one file do not warrant another abstraction.
- **Notes:** The choices remain internal to the proofs and add no premise to either theorem.

### Core information after a regional replica swap — promoted (2026-10-21)

- **Pattern:** Transport a supported unitary and its vector error from paired
  coordinates to two replicas, derive the vanishing mutual information of the
  actual swapped cores, and apply supported-unitary entropy continuity.
- **Seen:** The local comparison in `MPS/AreaLaw/Entropy/InformationReset.lean`,
  `mutualInformation_cores_le_of_reset_unitary` in
  `PEPS/Approximation/Information/InformationReset.lean`, and
  `mutualInformation_cores_le_of_sites_reset_unitary`, first written in
  `PEPS/Approximation/Information/RangeInformationReset.lean` (2026-10-21).
- **Existing reuse:** The coordinate isometry, support transport, replica-swap
  marginal identity and entropy continuity theorem are shared already.
- **Promoted:** `mutualInformation_cores_le_of_sites_reset_unitary` in
  `PEPS/Approximation/Information/InformationReset.lean` is the comparison on any finite
  site set; the square version is derived from it by relabelling the sites
  through `rectangleSiteEquiv`, and the range-R reset applies it directly.
  The chain comparison in `MPS/AreaLaw/Entropy/InformationReset.lean` remains inlined.

### Absorbing a localization coefficient with spare decay — candidate (2026-10-18)

- **Pattern:** Reserve one quarter of the spatial exponential to absorb
  P = C(1+T₀), while the other quarter controls the polynomial factors.
- **Seen:** `MPS/AreaLaw/Entropy/InformationReset.lean`, once.
- **Existing reuse:** The proof applies the Gaussian localization parameter
  estimate and Mathlib's `Real.mul_exp_neg_le_exp_neg_one`; no new scalar
  theorem or tactic is needed for this occurrence.

### Real value of the lattice sup-norm distance — promoted lemma

- **Pattern:** Express the natural-valued lattice sup-norm distance, viewed
  as a real number, as the maximum of the absolute coordinate differences.
- **Occurrences:** The former private helper in
  `TNLean/PEPS/AreaLaw/Polygons/Templates/TemplateSafeRectangles.lean`, the local
  calculation in `Geometry/TemplateInstances.lean`, the dyadic-cell
  clearance proof in `Geometry/TemplateClearance.lean`, and the real
  clearance argument in `Geometry/TemplateBoxEntropyReal.lean`.
- **Promotion:** `ManyBody.cast_supDist` (QICLean), beside
  `supDist` in `QICLean/ManyBody/Sites/Lattice/IntegerRectangle.lean`, replaces the three occurrences
  whose modules already import its defining module.
  Its proof is the existing cast calculation. The private helper and the
  repeated local calculation are removed. `TemplateClearance` instead
  converts a primitive maximum of natural absolute differences. Its single
  Mathlib cast calculation is retained: the module does not import the
  lattice-distance definition, and importing it would introduce the
  analytic dependencies of `BufferedRectangles` into this geometric module.
- **Verification:** The defining module, its three consumers and the older
  entropy module passed ordinary package builds. The literal imported
  check of the refactored template entropy theorem found exactly
  `propext`, `Classical.choice` and `Quot.sound`. No tactic, global simp
  attribute, additional hypothesis or import is introduced.

### Uniform padding constants for buffered rectangles — candidate

- **Pattern:** Choose a real threshold as the maximum of the normalization,
  energy, and tail thresholds. Choose the padding constant by taking the
  natural ceiling of an exponential expression, then obtain the entropy
  constant from the same choices before introducing the clearance parameter
  and the physical data.
- **Occurrences:** `exists_condEntropy_le_initialBuffer` in
  the buffered-rectangle entropy module (now in QICLean) and
  `exists_condEntropy_le_initialBuffer_real` in
  `TNLean/PEPS/AreaLaw/Polygons/SafeRectangles/InitialBufferReal.lean`.
- **Possible next abstraction:** If a third proof needs the same choices,
  first consider an existence lemma for the numerical padding and entropy
  constants and their inequalities. The constants must remain uniform in
  the clearance and physical data. These are two occurrences across two
  files; no promotion or proof refactor is proposed.

### Commutator decay from the least support distance — resolved (2026-11-17)

- **Pattern:** Choose anchors from nonempty interaction supports, take the
  infimum of distances from the initial support to the observed site, separate
  infinite distance from finite distance, and weaken exponential decay from
  exponent one to one half.
- **Seen:** the chain and domain commutator estimates, formerly proved separately
  in two TNLean modules on the chain and on finite integer domains.
- **Abstraction:** `ManyBody.norm_heisenberg_commutator_le_graphDistance_inf` in
  QICLean's `ManyBody/Dynamics/GraphPropagation.lean`, for an arbitrary finite graph; infinite
  distance uses exact commutation across components, which also covers the
  connected path. Both estimates are now its applications to the path graph and to
  `ManyBody.lineDomainGraph Λ`, written at the call site.

### Opposite-side witnesses for reset supports — candidate (2026-10-21)

- **Pattern:** For a support crossing a region, choose one vertex inside and
  one outside. Use the outside witness for the first interior core and the
  inside witness for the disjoint second region. The diameter bound transfers
  the core margin to every vertex of the support.
- **Seen:** a former chain lemma on the reset support (deleted; information reset
  on the chain now applies the graph theorem to the path graph) and
  `reset_graphNeighborhood_disjoint_cores` in
  `QICLean/ManyBody/Sites/GraphBall.lean`.
- **Abstraction:** The graph theorem expresses the common geometric argument
  with natural ball containments; with
  `ManyBody.graphBall_subset_of_finite_distance_margin` it now covers the chain.
- **Notes:** Resolved (2026-11-23): the chain lemma was deleted in favour of the
  graph theorem.

### Entropy of finite unions from submodularity — candidate (2026-10-21)

- **Pattern:** Submodularity and nonnegative reduced-state entropy give binary union subadditivity; the empty region has entropy zero.
- **Seen:** `MPS/AreaLaw/Entropy/IntervalNeighborhoodEntropy.lean` and `MPS/AreaLaw/Entropy/IntervalNeighborhoodEntropy.lean`.
- **Existing abstraction:** Mathlib's `Finset.apply_sup_le_sum` already extends a binary inequality to a finite union and is used in the domain proof.
- **Notes:** The intervals may overlap. Entropy monotonicity is not used. If a further occurrence appears, extract the site-generic entropy statement and replace the remaining direct finite-family argument.

### Transport of a tensor factor through a layout equality — candidate (2026-10-18)

- **Pattern:** An equality of the second tensor-factor spaces and a heterogeneous
  equality of their vectors preserve heterogeneous equality after tensoring with
  a fixed first factor. Both proofs substitute the layout equality and the
  vector equality.
- **Occurrences:** `cons_tensor_heq` in
  `TNLean/MPS/AreaLaw/SweepPreparation/ProtocolTerminalReference.lean` and
  `TNLean/PEPS/Approximation/EffectCircuitReplacement.lean`.
- **Possible next abstraction:** At a third occurrence, introduce a shared lemma
  beside the elementary tensor-coordinate transport results and replace all
  occurrences. Two uses in two files are currently identified; no tactic or
  additional hypothesis is required.

### Finite-coordinate presentations in a uniform family — candidate (2026-10-18)

- **Pattern:** A generic family theorem uses a classical equality decision on its
  finite party type, while the concrete party type has a sum-of-finite-indices
  decision. Dependent product norms and tagged-link witnesses expose this
  difference during specialization.
- **Seen:** `MPS/AreaLaw/SweepPreparation/CompressedBlockColumn.lean`, in the uniform sampled
  column proof.
- **Reuse:** Identify the two decisions by `Subsingleton.elim`, transport the
  norm and density hypotheses, and rewrite the fixed family member before
  extracting its actual network witnesses. This retains the same tensors and
  all cut bounds. One occurrence does not justify a new abstraction.

### Core information after a regional replica swap — candidate (2026-10-18)

- **Pattern:** Transport a supported unitary and its vector error from paired
  coordinates to two replicas, derive the vanishing mutual information of the
  actual swapped cores, and apply supported-unitary entropy continuity.
- **Seen:** The local comparison in `MPS/AreaLaw/Entropy/InformationReset.lean` and
  `mutualInformation_cores_le_of_reset_unitary` in
  `PEPS/Approximation/Information/InformationReset.lean`.
- **Existing reuse:** The coordinate isometry, support transport, replica-swap
  marginal identity and entropy continuity theorem are shared already.
  A third consumer would justify a single finite-site comparison theorem.

### Real-radius chain neighborhood comparisons — candidate (2026-10-18)

- **Pattern:** Convert membership in a closed chain neighborhood to a real
  coordinate inequality, then use its complement to obtain a strict margin.
- **Seen:** The two neighborhood comparisons in
  `MPS/AreaLaw/Entropy/LogarithmicSeparation.lean`.
- **Reuse:** Existing neighborhood membership and elementary distance lemmas
  suffice. A further occurrence in a second file would justify a common
  geometric statement; no new framework is introduced here.

### Keeping large powers symbolic — candidate (2026-10-18)

- **Pattern:** Cast polynomial rank bounds and identify their coordinate
  expressions without expanding a large natural power.
- **Seen:** The cast calculation and nonzero-power argument in
  `MPS/AreaLaw/SweepPreparation/ProtocolCutCoordinates.lean`, and specialization of the actual
  column's prefix ranks in `MPS/AreaLaw/SweepPreparation/ProtocolMPSApproximation.lean`.
- **Existing reuse:** `Nat.cast_mul`, `Nat.cast_pow`, `pow_ne_zero` and
  `Nat.one_le_iff_ne_zero` give the numerical steps. Explicit simplification
  of the length, width and normalized-vector definitions gives the rank
  specialization while keeping the natural crossing exponent symbolic; the
  physical specialization uses 1600.
- **Notes:** These are different applications of existing lemmas, not three
  copies of one proof block. No additional scalar theorem or tactic is needed.

### Consecutive radii of chain intervals — candidate (2026-10-18)

- **Pattern:** Convert `i < j` to `i * R + R ≤ j * R` by
  `Nat.succ_le_of_lt`, `Nat.mul_le_mul_right`, and `Nat.succ_mul`.
- **Seen:** Twice in QICLean's `ManyBody/Sites/Lattice/ChainCut.lean`, in the
  later-containment and earlier-disjointness parts of `ManyBody.single_splitting_shells`.
- **Abstraction:** Below the promotion threshold. The common geometric
  argument is already factored into the local two-radius containment lemma.

### Birth of a sheet among spectator sheets — shared lemma (2026-10-20)

- **Pattern:** Apply the sheet birth estimate at exponent twelve and place the
  resulting circuit beside unchanged spectator sheets.
- **Seen:** The births of `OneBand.circuits_of_primitive_information` in
  `MPS/AreaLaw/SweepPreparation/BandDissolution.lean` and the two stage births of
  `ChainSweep.local_stage_circuits_of_primitive_information` in
  `MPS/AreaLaw/SweepPreparation/ProtocolSweepLocalCircuits.lean`.
- **Abstraction:** `OneBand.birth_liftOne` in `MPS/AreaLaw/SweepPreparation/BandDissolution.lean`,
  built on `Lattice.Sheet.birth_bounded`, `Real.rpow_neg_ofNat` and
  `Lattice.hasSourceBoundedChange_liftOne`. The stage births call it with an
  empty prefix and the scalar idle vector; the former private copy is removed.

### Gaussian approximation and polar correction for a regional reset — promoted (2026-11-17)

- **Pattern:** Choose the Gaussian variance, time cutoff and spatial radius;
  compare the actual truncated Gaussian operator with its supported approximation;
  obtain a supported unitary from the two-sided vector estimates; apply the
  common finite-site entropy comparison to that same unitary.
- **Seen:** `ManyBody.ChainInteraction.information_reset` and
  `ManyBody.DomainInteraction.information_reset`, formerly in two modules.
- **Existing reuse:** The Gaussian estimates,
  `exists_supported_unitary_of_two_sided`, and
  `mutualInformation_cores_le_of_reset_unitary` are shared already. The narrower
  scalar estimate is recorded under “Absorbing a localization coefficient with
  spare decay”.
- **Abstraction:** `information_reset_of_supported_localization` in
  `MPS/AreaLaw/Entropy/InformationReset.lean`, a finite-site theorem whose inputs are the
  Hamiltonian, a supported Gaussian approximation at every natural radius and the
  separation of its support from the cores. The chain and domain resets are its
  corollaries. The square-lattice and plane-domain resets in `PEPS/Approximation`
  and `Lattice` are further candidate applications.

### Mutual information at logarithmic separation — candidate (2026-10-22)

- **Pattern:** Bound the entropy of an interval neighborhood, choose a radius
  proportional to the logarithm of the number of sites, prove the two core
  complements are disjoint, and apply the regional information-reset estimate.
- **Seen:** `ManyBody.ChainInteraction.mutualInformation_le_of_logarithmic_separation`
  in `MPS/AreaLaw/Entropy/LogarithmicSeparation.lean` and
  `ManyBody.DomainInteraction.mutualInformation_le_of_logarithmic_separation` in
  `MPS/AreaLaw/Entropy/DomainLogarithmicSeparation.lean`.
- **Existing reuse:** Both proofs use the same interval entropy constant,
  numerical separation estimate and ceiling bounds. The narrower neighborhood
  membership arguments are recorded under “Real-radius chain neighborhood
  comparisons”.
- **Possible abstraction:** Share the numerical choice and the final reset
  application while leaving the chain and intrinsic-domain distance comparisons
  in their respective modules. There are two applications, below the promotion
  threshold; the public geometric hypotheses remain unchanged.

### Cancellation outside crossing supports — candidate (2026-10-22)

- **Pattern:** Apply conjugation minus the identity to the doubled Hamiltonian,
  cancel terms whose supports do not cross the exchanged region, and split the
  remaining pair sum over the two replicas.
- **Seen:** `ManyBody.ChainInteraction.partialSwap_difference_eq_sum_crossing` in
  QICLean's `ManyBody/Hamiltonian/Chain/Doubled.lean`, beside its finite-domain
  counterpart.
- **Decision:** Two occurrences. A third use should share the common finite-sum
  cancellation argument, retaining the distinct support geometries.

### Comparing vectors through one cut matrix — candidate (2026-10-23)

- **Pattern:** Prove equality of chain vectors by applying injectivity of the
  coefficient matrix at a fixed cut, then use a matrix multiplication identity.
- **Seen:** The left-supported and right-supported product replacements in
  `MPS/Tensor/OpenMPS/ProductReplacement.lean` (two occurrences in one file).
- **Abstraction:** Both use the local `cutMatrix_injective` helper. The common
  step is a coordinate equivalence; no new tactic is needed. A further use in
  another file would justify making the injectivity lemma public.

### Membership of consecutive block coordinates — candidate (2026-10-23)

- **Pattern:** Convert membership of the site `L * i + j` in a prefix or
  interval into inequalities on the block index, using `j < L`.
- **Seen:** `copySite_mem_leftBlock_iff` in `MPS/AreaLaw/EntropyScaling/CopyProduct.lean`
  and `copyConfigurationEquiv_insertInterval` in `MPS/AreaLaw/EntropyScaling/CopyMPSFactor.lean`.
- **Existing reuse:** The first proof is shared within the copy-boundary
  factorization. The interval proof compares two block indices and uses
  `Nat.mul_le_mul_right` with `nlinarith` for the two strict-order cases.
- **Decision:** Two related uses do not yet justify a public coordinate
  theorem or a tactic. Reconsider a common arithmetic lemma when another
  block-coordinate argument repeats the same inequalities.

### Distinguished symbol versus an embedded finite alphabet — candidate (2026-10-23)

- **Pattern:** Evaluate an equality of finite words at one site, take the
  natural values of the letters, and use the smaller alphabet's upper bound
  to contradict equality with the distinguished symbol.
- **Seen:** The two symmetric flag/binary cases of `qutritWord_injective`
  in `MPS/AreaLaw/EntropyScaling/QutritFamily.lean`.
- **Abstraction:** No additional helper is introduced: these are two uses in
  one theorem. The positive chain length provides the chosen site, and the
  existing `Fin` bound and `omega` close the contradiction.
- **Notes:** The basis embeddings reuse Mathlib's `Orthonormal.comp`; the
  complex square-root identities reuse `Complex.ofReal_sqrt_sq`.

### Regional entropy from coefficient-matrix ranks — reused Mathlib (2026-10-23)

- **Pattern:** Write a pure-state marginal as `C * Cᴴ`, bound its rank by
  that of `C`, and apply the entropy bound by the logarithm of the rank.
- **Seen:** The binary, flag, and full-region arguments in
  `MPS/AreaLaw/EntropyScaling/QutritEntropy.lean`.
- **Abstraction:** Existing `Matrix.rank_mul_le_left`,
  `Matrix.rank_le_card_width`, `Matrix.rank_vecMulVec_le`, and QICLean's
  `vonNeumannEntropy_le_log_rank` and
  `vonNeumannEntropy_eq_zero_of_rank_le_one` cover these arguments.
- **Notes:** The binary coefficient matrix factors through the `2^N` binary
  words. The flag and full-region coefficient matrices have rank at most one.
  No new tactic is needed; the three applications occur in one module.

### Product forms of ordered exponential products — candidate (2026-10-23)

- **Pattern:** Apply closure under powers and list products, unpack membership in a mapped
  list, and prove the factor supported using closure under scalar multiplication and exponentials.
- **Seen:** Two occurrences in `TNLean/Lattice/ProductForm.lean` (since moved to QICLean), in
  `hasProductForm_lie_of_radius` and
  `ManyBody.Interaction.hasProductForm_lie`.
- **Abstraction:** None yet; the two proofs have different support hypotheses and are below
  the promotion threshold. The supported expansion is shared through
  `hasProductForm_of_mem_supportedOperators_radius`; the diameter theorem is its corollary.

### Intersecting a nearest-neighbour support with a cut interval — candidate (2026-10-23)

- **Pattern:** Apply finite-set extensionality, simplify interval membership and
  equality of finite indices with `Fin.ext_iff`, then close the endpoint arithmetic
  with `omega`.
- **Seen:** Two three-line arguments in
  `MPS/AreaLaw/Chain/TwoCutEdgeSupports.lean`, proving the two singleton intersections.
- **Existing simplification:** `mem_interval` and `Fin.ext_iff` already express the
  required normal form. The occurrences are in one file; no additional helper or
  tactic is proposed at this stage.

### Logarithmic bounds on a natural rank — candidate (2026-10-23)

- **Pattern:** Split a natural rank into zero and positive cases, then apply
  `Real.log_le_log_iff` and `exact_mod_cast` to obtain a rank bound from a
  logarithmic bound with positive cutoff.
- **Seen:** Twice in `MPS/AreaLaw/EntropyScaling/RenyiApproximation.lean`, in
  the ordinary family theorem and the finite smoothed-entropy criterion.
- **Abstraction:** Below the promotion threshold. A further occurrence in
  another file would justify a scalar lemma in the appropriate shared library;
  the present proofs use the existing logarithm monotonicity lemma directly.

### Squared fidelity of unit vectors — candidate (2026-10-23)

- **Pattern:** Apply Cauchy--Schwarz, rewrite both unit norms, and square the
  resulting nonnegative inequality to place squared fidelity in `[0,1]`.
- **Seen:** The private `sq_norm_inner_mem_Icc` in
  `TNLean/MPS/AreaLaw/EntropyScaling/CopyErrorAmplification.lean` and
  `qutritFamily_scalar_error_lower_bound` in
  `TNLean/MPS/AreaLaw/EntropyScaling/QutritApproximation.lean`.
- **Abstraction:** A shared inner-product lemma in QICLean would replace both
  calculations if another independent use appears. The first module already
  reuses its private lemma throughout the product argument.
- **Status:** Two independent calculations in two modules; below the promotion
  threshold. The qutrit proof reuses the existing Ky Fan overlap theorem and
  the actual MPS cut-rank bound rather than repeating their proofs.

### Candidate: logarithms of zero-padded integer rank budgets (2026-10-23)

`EntropyScaling.RenyiApproximationLowerBound` and
`EntropyScaling.VonNeumannApproximationLowerBound` both use
`log (max 1 D) = log D` for a natural rank budget, including zero.
The latter shares one private lemma between its prefix and block bounds,
using Mathlib's `Real.posLog_eq_log_max_one` and
`Real.log_natCast_nonneg`; it does not repeat the earlier case split.
A further independent use should place this elementary identity in a shared
mathematical module and replace the existing local proofs.

### Candidate: polynomial bond bounds and logarithmic entropy remainders (2026-10-23)

`EntropyScaling.RenyiObstruction` and `EntropyScaling.VonNeumannObstruction`
both convert `D ≤ C * (N + 1)^m` to a logarithmic bound, including `D = 0`,
and use a little-o estimate to compare the logarithmic remainder with positive
entropy growth. There are two independent occurrences. A third consumer should
share the logarithmic integer-budget lemma and the elementary eventual comparison;
there is no need for a new tactic.

### Disjoint adjacent chain intervals — promoted (2026-10-27)

- **Pattern:** Prove disjointness of consecutive chain intervals by their common
  boundary.
- **Seen:** Seven repeated proofs in `CommonMiddleMPOFamily.lean`,
  `SelectedCoefficientDecomposition.lean`, `SelectedMiddleData.lean`,
  `SelectedMiddleMPOFamily.lean` (twice), `ThreeRegionSupport.lean` and
  `TwoWindowOperatorForms.lean`; two further uses in `Hastings/Window.lean`.
- **Abstraction:** `ManyBody.disjoint_interval_interval` in
  `QICLean/ManyBody/Sites/Lattice/Chain.lean` (QICLean dependency). The proof applies
  `Finset.Ico_disjoint_Ico_consecutive` to the natural-number positions.
- **Notes:** The statement needs no ordering of the endpoints and no positivity
  of the chain length. The Mathlib theorem is already imported. The former
  `Hastings.disjoint_interval_interval` is removed rather than retained as an
  alias, so users of the basic interval result need no entropy module. All seven
  repeated family proofs and both window uses refer to the common declaration.

### Unit phases in energy and absolute overlap — candidate (2026-10-26)

- **Seen:** `MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/Gluing.lean` and the companion
  QICLean module `Channel/LeadingEigenvectorBounds.lean`.
- **Pattern:** If two unit eigenvectors differ by a scalar of norm one,
  their images under a linear extension have the same quadratic energy
  and the same absolute overlap with every fixed vector.
- **Reuse:** `map_smul`, `inner_smul_left`, `inner_smul_right`, `norm_mul`
  and `Complex.mul_conj'` give the two equalities directly.
- **Decision:** There are two occurrences across the companion libraries.
  Retain the existing lemmas; a third occurrence would justify a shared
  mathematical statement, rather than a custom tactic.

### Supercell translation beyond a prescribed distance — promoted (2026-10-27)

- **Pattern:** Choose a supercell translate with
  `n / 2 < G.edist x (g • y) + N`, then use `l + N ≤ n / 2` to obtain
  `l < G.edist x (g • y)`. For supports of diameter at most `R`, apply
  `disjoint_biUnion_graphBall_of_lt_edist` at `l = 2 * R + s`.
- **Seen:** Three applications across
  `Lattice/TranslationSupercellCommutator.lean` (the two filtered bounds) and
  `Lattice/TranslationSupercellTruncated.lean` (the truncated bound).
- **Abstraction:** `ManyBody.exists_mem_supercell_lt_edist` in
  `Lattice/TranslationSupercellSpacing.lean`.
- **Notes:** This specializes the existing range-dependent coordinate estimate
  to displacement at most one along every edge. The original range-dependent
  theorem and all three commutator statements are unchanged.

### Joining cut coordinates in tensor projections — reused Mathlib (2026-10-26)

- **Seen:** `MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/GluingCoordinates.lean`.
- **Pattern:** Transport a tensor projection through a product of coordinate equivalences,
  then compare its fixed vectors by composition with the equivalence.
- **Reuse:** `Matrix.kroneckerMap_reindex_left`, `Matrix.submatrix_mulVec_equiv` and
  `Equiv.comp_symm_eq` give the proof directly. The extension identity uses the public
  coefficient-matrix formula for `Matrix.rightApply`.
- **Decision:** No new general matrix lemma or tactic is needed. The chain-specific map is
  the existing isometric change of finite coordinates from Mathlib.

### Eigenvectors in the support of a density matrix — existing Mathlib lemmas (2026-10-26)

- **Seen:** The local `hQu` arguments in
  `MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/ViableLeadingVector.lean` and
  `MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/ViableLeadingBounds.lean`.
- **Pattern:** From `Q * σ = σ` and `σ *ᵥ u = μ • u`, with `μ ≠ 0`,
  deduce `Q *ᵥ u = u` by associativity and scalar cancellation.
- **Reuse:** Apply `congrArg` to the action on `u`, then use
  `Matrix.mulVec_mulVec`, `Matrix.mulVec_smul` and `smul_right_injective`.
- **Decision:** These existing lemmas give the new argument in three lines;
  no separate scalar-inverse calculation or custom tactic is needed.

### Gap-controlled error budget of the viable leading step — candidate (2026-10-27)

- **Seen:** `MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/ViableLeadingVector.lean` and
  `MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/ViableLeadingBounds.lean`.
- **Pattern:** From `Δ ≤ 4`, `c = (Δ / 169) ^ 2`, `‖B‖ ≤ 2 L` and
  `η = c / (2 L)`, derive `2 c ≤ √c`, `‖B‖ (2 η) ≤ 2 c`,
  `2 (6 √c + ‖B‖ (2 η)) ≤ 14 √c < Δ / 12` and
  `4 (6 √c + ‖B‖ (2 η)) < Δ`.
- **Decision:** Two occurrences of the same twenty-line derivation. A third
  occurrence should factor it into one lemma beside
  `lvv_trimming_constant_bounds` that takes `Δ`, `c`, `‖B‖` and `L` and
  returns the two error bounds.

### Enlarging a covering bound by its dimension — reused Mathlib (2026-10-26)

- **Seen:** `MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/BoundaryNet.lean`.
- **Pattern:** A net on matrices of size `c` has a bound whose grid size and exponent both
  increase with `c`; replace `c` by a geometric upper bound without changing the net.
- **Reuse:** `Nat.pow_le_pow_left`, `Nat.ceil_mono` and `pow_le_pow` give the comparison,
  with the larger base at least one. They also cover zero dimension and exponent.
- **Decision:** The proof needs no separate scalar declaration or tactic.

### A ceiling bound with a natural factor — reused Mathlib (2026-10-26)

- **Seen:** `MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/BoundaryNetPolynomial.lean`.
- **Pattern:** Bound `ceil(L t)` by `L ceil(t)` for a natural factor, then raise a grid-size
  comparison to a fixed natural degree.
- **Reuse:** `Nat.le_ceil`, multiplication by a nonnegative factor and `Nat.ceil_le` give
  the ceiling bound. Applying `mul_pow` directly keeps the symbolic degree intact.
- **Decision:** One occurrence; no separate general ceiling lemma or tactic is introduced.

### Cardinality of a finite union with a uniform bound — reused Mathlib (2026-10-26)

- **Seen:** `MPS/AreaLaw/ViableSet/SizeTrimming.lean`, `card_sizeTrimmingSelection_le`.
- **Pattern:** A finite family of sets has at most the number of indices times a uniform
  cardinality bound; here the indices are all actual bond dimensions `m : Fin (D + 1)`.
- **Reuse:** `Finset.card_biUnion_le_card_mul` gives the union bound directly after
  `m ≤ D` and the net cardinality estimate bound each selected column set by `D * K`.
- **Decision:** Reuse the existing Mathlib theorem, with no separate counting lemma or tactic.

### Trace of a normalized pure density — existing mathematical lemmas (2026-10-26)

- **Seen:** The pure-state trace arguments in `MPS/AreaLaw/GroundStateAlgorithm/BoundaryState/ViableLeadingBounds.lean`
  and `MPS/AreaLaw/ViableSet/SizeTrimming.lean`, and the companion QICLean module
  `Channel/BoundaryDensityMinimizer.lean`.
- **Pattern:** For a unit vector `x`, rewrite the trace of `vecMulVec x (star x)` as its
  Euclidean inner product, then as the squared norm.
- **Reuse:** `Matrix.trace_vecMulVec`, `EuclideanSpace.inner_eq_star_dotProduct` and
  `inner_self_eq_norm_sq_to_K` give this calculation directly; the last step uses normalization.
- **Existing general statement:** QICLean's `Matrix.trace_euclideanOuterProduct_self` in
  `Analysis/ChronologicalGarbage.lean` already states the generic trace identity. That module
  also imports contraction-chain and register-evolution results, so importing it here would
  add unrelated dependencies. If a shared one-step statement is needed, move that existing
  mathematical lemma to a lower matrix-analysis module and reuse it; do not duplicate its
  statement or introduce a new tactic.

### Local interaction separation by a joint boundary map — promoted
- **Pattern:** compose an arbitrary local interaction with the joint boundary
  map, extend vanishing from a spanning word family using
  `LinearMap.ext_on_range`, and evaluate on `Pi.single` to isolate a block.
- **Seen:** `MPS/ParentHamiltonian/Interaction/ArbitraryInteractionBlockDegeneracy.lean`
  and the finite-to-all-volumes consequence in
  `MPS/ParentHamiltonian/Interaction/FiniteVolumeConstraintPropagation.lean`.
- **Abstraction:** `weighted_boundary_eq_zero_of_periodicLocalInteractionES_eq_zero`
  now supplies both local component annihilation and the whole local-kernel
  inclusion. The implementation reuses Mathlib `LinearMap.lsum`
  and `lsum_piSingle`; it avoids entrywise expansion of the local interaction.
  Positivity is used separately via QICLean's
  `WeightedPositiveKernel.apply_sum_eq_zero_iff`.

### Dense local image inside a closed commutant — candidate (2026-10-29)

- **Seen:** `QCA/SupportAlgebra/SupportAlgebraGeneration.lean`, the support-family generation
  theorem and the even-pair-image commutant theorem.
- **Pattern:** Pull back a closed ambient subset under an automorphism;
  include the dense algebraic local image; use closure minimality and
  surjectivity to obtain the global containment.
- **Reuse:** The new commutant theorem exposes the source's intermediate
  even-pair argument, avoiding the stronger premise of commutation with
  each separate support factor.
- **Decision:** Two proof occurrences in one file; keep the concrete source
  statements and consolidate the closed-containment argument before a third
  copy, rather than adding another notion of local generation.

### Cancellation from a spanning matrix family — promoted
- **Pattern:** express the identity as a finite linear combination of a
  spanning family, distribute multiplication, and cancel two factors.
- **Seen:** the two orientations in `PEPS/Injectivity/Region/CycleMPSChainArc.lean`; its
  trace-pairing cancellation already uses the same extension mechanism.
- **Abstraction:** use Mathlib's `LinearMap.ext_on_range` on `mulLeft` or
  `mulRight`, then evaluate at the identity. Both multiplication proofs now
  work for an arbitrary `Sort` of generators without a finite-index instance.

### Functional calculus on a Hermitian eigenbasis — candidate (2026-10-28)

- **Pattern:** Expand the Hermitian functional calculus using its eigenvector
  unitary, multiply by a basis vector and cancel the unitary factors. The
  result is scalar multiplication by the function at the corresponding energy.
- **Seen:** Two private helper proofs, in
  `QICLean/Spectral/Filter/Gaussian/ApproximateEnergy.lean` and the companion module
  `QICLean/Spectral/Filter/Gaussian/SpectralGap.lean` (both QICLean).
- **Abstraction:** A public Mathlib or QICLean theorem for the action of a real
  functional calculus on `IsHermitian.eigenvectorBasis` would replace both helpers.
- **Notes:** The current spectral proof calls the helper once and then uses
  `norm_cfc_le`; it does not repeat the full Gaussian Parseval argument.
  The generic filtering module is intended for QICLean, where the helper can be
  consolidated with the existing ground-projection development.

### Increasing a matrix product bond bound — reuse (2026-10-29)

- **Lemma:** `IsOpenMPS.mono` in `MPS/Tensor/OpenMPS/OpenMPSCutRank.lean`
  follows from the characterization by internal-cut matrix ranks.
- **Use:** The uniform successive approximation and its arbitrary-accuracy
  consequence enlarge a computed bond bound to one natural polynomial.
  Both reuse this lemma, including the empty-chain case.
- **Mechanism:** An ordinary monotonicity theorem suffices.

### Nested finite-chain local inclusions — promoted lemma (2026-10-29)

- **Seen:** The fixed-window, full-central-interval, singleton comparison,
  and canonical forward-family proofs in `MPS/MPU/QuasiLocal/TwoSiteBufferedAction.lean`
  and `MPS/MPU/QuasiLocal/TwoSiteLocalAction.lean`.
- **Pattern:** Compose two canonical local inclusions inside an actual finite
  MPU conjugation and its algebraic-local inclusion.
- **Promoted:** `SpinChain.finiteChainLocalObservable_localInclusion` in
  `MPS/MPU/QuasiLocal/FiniteChainConjugation.lean` applies the existing inclusion
  composition theorem under the actual conjugation. The downstream proofs
  reuse this lemma rather than repeat the matrix map composition.

### Complete finite operators from fixed-exterior matrix slices — candidate (2026-10-29)

- **Seen:** `MPS/MPU/QuasiLocal/TwoSiteFiniteHeisenberg.lean`, the blocked-tensor and
  original-site full-matrix intertwiners.
- **Pattern:** A rectangular matrix is indexed by exterior/local products.
  Multiply by the identity/right-Kronecker local operator; sum the exterior
  delta coefficients to recover the established slice intertwiner.
- **Reuse:** Both proofs reuse the existing actual three-block trace theorem;
  they do not assume a full-operator identity as a hypothesis.
- **Decision:** Two occurrences in one file. Before a third copy, promote the
  rectangular block multiplication identity at its generic matrix owner in
  QICLean, and retain the actual MPU source-specific wrappers here.

### Pure output Gram projection — library zero criterion (2026-10-29)

- **Seen:** `Circuit/Channel/PhysicalPortPureOutput.lean`; moved to QICLean, where
  the exact case is `QuantumCircuit.Circuit.exists_unit_product_approx` at `ε = 0`
  in `QICLean/Circuit/Compile/DilationOutput.lean`.
- **Pattern:** A pure marginal gives C*C†=P with P²=P; derive that every
  actual output column is fixed by P before extracting its environment factor.
- **Reuse:** Mathlib's `Matrix.mul_self_mul_conjTranspose_eq_zero` turns
  (1-P)*(C*C†)=0 directly into (1-P)*C=0. Existing vector outer-product and
  partial-trace identities give the factorization and its normalization.
- **Decision:** Use the positive Gram zero criterion rather than add a parallel
  purification structure or assume system/environment decoupling.

### Prescribed coordinates of a commuting-factor product — promoted (2026-10-29)

- **Seen:** the two actual adjacent support-factor presentations and the
  corresponding unshifted/shifted matrix rules.
- **Promotion:** `StarSubalgebra.commutingMulEquivSup` exposes the actual
  multiplication equivalence, and
  `StarSubalgebra.commutingSupEquivMatrix_apply_mul` evaluates its prescribed
  matrix coordinates on a factor product.
- **Reuse:** Both adjacent-generation presentations use this one evaluation
  theorem. The two QCA matrix rules then reuse their owner evaluations,
  rather than reconstructing the tensor-product map or a Kronecker expansion.
- **Notes:** This is a helper theorem, not a new algebra structure or tactic.

### Pairwise matrix-unit expansion of an actual local rule — candidate (2026-10-29)

- **Seen:** `QCA/Margolus/MargolusAlternatingLocalRule.lean`.
- **Pattern:** Rewrite a full intermediate matrix using the pinned
  `Matrix.matrix_eq_sum_single`, express each product-index matrix unit as
  a scalar multiple of a Kronecker product, and map the two finite sums
  through the already constructed linear rules.
- **Reuse:** One product rule supplies every summand. Existing even-pair
  generation then controls the equalizer of any two continuous global
  extensions; no second local-generation induction is written.
- **Decision:** Keep the finite source formula and one private product
  matrix-unit helper until another independent consumer appears.

### Faithful image coordinates of a star-subalgebra — promoted (2026-10-29)

- **Seen:** the finite support embedding, range-equality coordinates, and
  actual two-site translation of support factors.
- **Promotion:** `StarSubalgebra.equivMapOfInjective` and
  `StarSubalgebra.equivOfEq` retain the corresponding existing Mathlib
  algebra equivalences and add only preservation of star. Their coercion
  lemmas evaluate as the original map and unchanged ambient element.
- **Reuse:** The previous manual finite embedding bijection and the
  equality-transported range presentation now consume these adapters;
  the translated even-factor coordinates use them directly.
- **Notes:** The matrix-specific support-map presentation in the index
  comparison uses this shared owner; its duplicate private helper is removed.

### Delta half factors for a supplied two-site circuit (2026-10-29)

- **Seen:** `MPS/MPU/StandardForm/StandardFormFromGates.lean`.
- **Pattern:** A virtual index records a physical/intermediate pair; a matrix-unit
  half factor contracts the other half factor to the supplied shifted gate.
- **Reuse:** The finite delta sum is handled by Mathlib's ordinary `simp` lemmas.
  The periodic seam, circuit unitarity and basis-change cancellation reuse the
  existing supplied standard-form and fundamental-theorem APIs. No fourth copy
  of the circuit contraction or custom tactic is introduced.

### Common buffered chain for completed local inverse identities — candidate (2026-10-29)

- **Pattern:** use derived finite output support, choose one finite chain containing
  both input and output with their buffers, reflect equality through the faithful
  local observable embedding, cancel the actual finite conjugations, and extend
  by completion density.
- **Occurrences:** the two inverse directions in
  `SpinChain.exists_isQCA_of_isMPUCanonicalFormII` use the single private helper
  `leftInverse_of_finiteChainConjugation` in `MPS/MPU/QuasiLocal/CanonicalQuasiLocalAction.lean`.
- **Abstraction:** the helper already removes the repeated common-buffer and
  completion proof. No tactic is needed; a public generalization should wait for
  an independent caller.

### Finite gate conjugation in matrix units — candidate (2026-10-29)

### Pure output Gram projection — library zero criterion (2026-10-29)

- **Seen:** `MPS/MPU/StandardForm/TwoSiteStandardFormOpenWord.lean` and
  `MPS/MPU/QuasiLocal/MargolusTensorLocalRule.lean`.
- **Pattern:** Expand the middle observable once as a finite matrix-unit
  sum, distribute the two shifted gate factors, and embed each Kronecker
  product using the existing bipartite observable homomorphism.
- **Reuse:** `twoLinkOutputObservable_eq_sum_kronecker` owns the finite
  identity; `bipartiteMatrixToQuasiLocalObservable_kronecker` owns its
  product evaluation. Neither the periodic contraction nor the support
  factor presentation is repeated.
- **Decision:** Use mathematical helper lemmas; no custom tactic is needed.

### Even-pair values determine the completed homomorphism — promoted (2026-10-29)

- **Seen:** the actual alternating-rule extension and the common finite-window
  comparison needed by the matrix product unitary construction.
- **Promotion:** `SpinChain.quasiLocalStarAlgHom_ext_evenPair` belongs to the
  existing support-generation owner. It pulls back an equalizer, consumes the
  established algebraic even-pair generation, then uses completion density.
- **Reuse:** The Margolus extension proof now supplies only the pair values;
  it no longer carries a private copy of the global equalizer/density proof.
- **Notes:** The public statement uses canonical physical even pairs and
  continuous homomorphisms. No new local-generation predicate is introduced.

### Finite local generation by single-site algebras — promoted helper (2026-10-29)

- **Seen:** `MPS/MPU/QuasiLocal/TwoSiteBufferedAction.lean` and
  `QCA/QuasiLocal/SingletonGeneration.lean`, used by `QCA/Automorphism/FiniteInverseLocality.lean`.
- **Pattern:** Empty-region scalars form the base case; adjoining a disjoint singleton
  and using `range_localObservable_union` propagates a subalgebra containment.
- **Abstraction:** `range_localObservable_empty_le` and
  `range_localObservable_le_of_singletons` retain this finite generation once.
  The single-site commutant and finite inverse reflection reuse it.
- **Refactored consumer:** The forward buffered-action equalizer argument consumes this
  public helper in place of its private repeated finite-region induction.
- **Validation:** Source-only; hosted Lean checking pending.

### Supplied unitary gate dimension product — promoted (2026-10-29)

- **Pattern:** Apply both cardinal inequalities of a supplied rectangular
  unitary and simplify the product/finite-index cardinalities to ℓ*r=d*d.
- **Defined in:** `MPS/MPU/StandardForm/TwoSiteStandardForm.lean`,
  `TwoSiteStandardFormData.left_mul_right`.
- **Refactored occurrences:** four-spin unitarity in
  `SuppliedHalfFactorMinimality.lean`, and both the simplicity and
  zero-index consequences in `SuppliedFourSpinSourceComparison.lean`.
- **Notes:** The theorem is at the existing supplied-standard-form owner;
  no normalization or ambient canonicality premise is introduced.

### Commutation after a finite-local star homomorphism — promoted helper (2026-10-29)

- **Seen:** `QCA/QuasiLocal/SingletonGeneration.lean` and `QCA/QuasiLocal/SupportIntersection.lean`.
- **Pattern:** Pull back the target's star centralizer through a star
  homomorphism, include every finite single-site image, and use the existing
  finite local generation theorem to obtain whole-region commutation.
- **Promoted:** `commute_map_localObservable_of_singletons` retains this
  argument once. The original algebraic-local commutation helper and finite
  quasi-local support intersection both use it.
- **Validation:** Independent source/API review; local Lean was not run.

### Reading original half-block output coordinates — candidate (2026-10-29)

- **Pattern:** Decode the actual paired physical identification into its two
  original block words, read the six half-block coordinates through the
  existing three-pair decoder, and compare the actual middle/outside words
  with the existing consecutive-window inclusion.
- **Seen:** `MPS/MPU/QuasiLocal/TwoSiteFiniteHeisenberg.lean` and
  `MPS/MPU/QuasiLocal/FiniteWindowSupport.lean`.
- **Abstraction:** One private half-block reading lemma serves every middle
  and exterior case. The two-site decoded-word identity is at the existing
  physical standard-form owner. The final matrix proof reuses the existing
  window evaluation and support theorems.
- **Notes:** The actual middle output is [k,5k) inside its existing 6k-site
  window; no support conclusion or new factor predicate is a premise.

### Reuse established interval-coordinate owners across consumers (2026-10-29)

- **Seen:** actual MPU/QCA window and translation consumers, and parent-Hamiltonian
  observable translation/commutator consumers.
- **Finding:** Two newly written helpers collided with existing full declaration names;
  one was a specialization, and the other reversed the two integer parameters.
- **Repair:** Move the established general window statements unchanged to
  `ParentHamiltonian/QuasiLocalWindowCoordinates`; move the established translation
  statement unchanged to `QCA/QuasiLocal/IntervalTranslation`. Reuse those owners and retain
  their existing signatures, rather than renaming the duplicates or adding aliases.

### Equality of actual induced actions through a common buffer (2026-10-29)

- **Seen:** `MPS/MPU/QuasiLocal/QuasiLocalAction.lean`.
- **Pattern:** Put a local region and both actual source-radius neighbourhoods in one
  finite chain; compare its physical matrices, then use completion density.
- **Reuse:** Existing actual finite-evaluation and buffer-existence theorems supply
  the entire argument; no new compatible-family predicate or source-rank transport.
  The earlier common-buffer inverse helper has different cancellation hypotheses,
  so the equality theorem remains a separate mathematical statement.

### Complete finite windows by prefixing an existing tail equivalence — candidate (2026-10-29)

- **Seen:** `MPS/MPU/QuasiLocal/TwoSiteSuppliedWindow.lean`.
- **Pattern:** Combine the existing complete three-cell-plus-tail coordinate
  equivalence with a prefix using `Equiv.prodAssoc` and `Fin.appendEquiv`.
- **Reuse:** No input/output head-coordinate proof is copied. The existing
  arbitrary buffered word intertwiner is evaluated in these complete
  coordinates, and actual unitary-between data gives conjugation.
- **Notes:** Returning to the original coordinates reuses
  `Matrix.reindexLinearEquiv_mul` with all three equivalences explicit,
  together with `Matrix.conjTranspose_reindex`; no new reindex algebra is built.

### Cyclic local interaction in its defining coordinates — promoted
- **Pattern:** expose a translated arbitrary interaction by applying the
  active-block isometry, then cancel the inverse isometry.
- **Seen:** both local separation uses in
  `MPS/ParentHamiltonian/Interaction/ArbitraryInteractionBlockDegeneracy.lean`, and the
  all-volumes consumer under development in
  `MPS/ParentHamiltonian/Interaction/FiniteVolumeConstraintPropagation.lean`.
- **Abstraction:** `cyclicActiveBlock_periodicLocalInteractionES_apply` in
  the defining periodic-interaction module. Consumers use this actual action
  formula rather than repeating conjugation and isometry coercion rewrites.

### Prime-length periodic reduction shared by ground-state applications — promoted
- **Pattern:** canonicalize an arbitrary tensor, discard periodic blocks whose
  periods do not divide the length, derive a common Wielandt injectivity
  length, group phase-equivalent blocks, and remove zero coefficients.
- **Seen:** the W-state bound in `MPS/Examples/PVBS/WStatePrimeLengthBound.lean` and
  the general ground-state dichotomy in
  `MPS/ParentHamiltonian/Interaction/PrimeLengthBondDimensionDichotomy.lean`.
- **Abstraction:** `exists_normal_blocks_of_no_small_divisor` in
  `MPS/CanonicalForm/BNTPresentation/PrimeLengthNormalBlocks.lean` extracts the existing
  W-state-independent proof and generalizes its physical alphabet. Both
  applications consume the same decomposition and derived bounds. Promoted
  under the two-occurrence criterion: the extracted argument is well over
  five lines, and the bond-one finite-prefix ground-state theorem in
  `MPS/ParentHamiltonian/Interaction/BondOneFinitePrefixGroundStates.lean` already
  consumes the same reduction through the prime-length dichotomy.

### Nonzero finite physical state forces a nonempty alphabet — candidate (2026-10-29)

- **Pattern:** at positive chain length, setting the physical dimension to zero
  makes every physical configuration impossible; extensionality therefore
  makes the state zero, contradicting nonvanishing.
- **Occurrences:** the finite cyclic-vector representation in
  `MPS/Operator/DensityOperator/PeriodicFiniteRepresentation.lean` and the short-prefix
  dimension bound in `MPS/ParentHamiltonian/Interaction/PrimeLengthBondDimensionDichotomy.lean`.
- **Abstraction:** a scalar-function and Hilbert-space nonempty-alphabet helper
  could centralize this argument when a third occurrence is integrated. The
  independent OBC canonical-form draft has a related occurrence; consolidate
  the shared fact when those branches meet.
- **Decision:** no tactic is needed; an elementary helper theorem is sufficient.

### Positive-length periodic bond padding — promoted mathematical helper (2026-10-29)

- **Pattern:** enlarge every periodic site matrix by unused zero coordinates,
  preserve the nonempty word by `Matrix.zeroPad_mul`, and reindex the trace.
- **Abstraction:** `MPSTensor.mpv_padBond` and `mpvState_padBond` in
  `MPS/Tensor/VaryingBond/PeriodicBondPadding.lean` centralize the actual-vector
  comparison used at both short and long lengths in the uniform-bound proof.
- **Decision:** the existing matrix-padding multiplication identity suffices;
  the empty word remains excluded because its trace is the matrix dimension.
- **Parallel:** `MPOTensor.padBond` in `MPS/MPU/Index/BondPadding.lean` proves the
  same positive-length trace invariance for operator tensors by conjugating
  with `bondInclusion`; a later pass may route it through `Matrix.zeroPad`.


### A unique virtual path for a bond-one periodic vector — reused helper (2026-10-29)

- **Seen:** `Core/BondOneVector.lean`; the periodic-operator counterpart is
  `MPDO/BondOneOperator.lean`.
- **Reuse:** the existing `mpv_eq_prod_of_forced_bond` specializes to the
  unique virtual configuration; `Finset.prod_ne_zero_iff` proves actual
  nonvanishing from one nonzero physical letter.
- **Decision:** reuse the common cyclic contraction helper instead of a new
  entrywise word induction or a separately supplied finite-volume hypothesis.

### Retain derived source data for a downstream finite-prefix argument — reused extraction (2026-10-29)

- **Pattern:** a prime-length reduction already derives normality and a
  local-kernel inclusion before projecting to an eventual ground-family theorem.
- **Abstraction:** `exists_normal_eventual_ground_data_of_prime_length_bound`
  retains those actual witnesses from the existing single proof;
  the eventual-only API projects them for the quantitative dichotomy.
- **Caller:** `exists_uniform_bondOne_ground_family_of_prime_length_bound`
  derives the retained dimension as one and fills all short volumes.
- **Decision:** reuse one extraction proof; do not duplicate its canonical
  reduction or add the derived standing data as hypotheses to the public caller.

### A nonzero coefficient minor excludes overlapping pure windows — candidate (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/ParentInteraction/RankOneWindowOverlap.lean` and its
  PVBS application in `MPS/Examples/PVBS/PVBSOneParticleWindow.lean`.
- **Pattern:** Multiply a nonzero two-by-two minor by the square of an
  outside coefficient. Substitute the two actual section factorizations;
  commutativity cancels the products and forces the outside coefficient
  to vanish.
- **Reuse:** One tensor-facing helper owns the cancellation. The actual
  PVBS application computes its minor using the existing endpoint
  coefficient lemmas, without a new weighted state or density-matrix layer.
- **Decision:** A mathematical lemma suffices; no custom tactic is needed.

### Translated interaction sections — candidate (2026-10-29)

- **Seen:** the private canonical-parent restriction proof in
  `MPS/ParentHamiltonian/ParentInteraction/Transport.lean` and the arbitrary-interaction
  proof in `MPS/ParentHamiltonian/Interaction/PeriodicInteractionSections.lean`.
- **Pattern:** Restrict an identity-extended interaction to its own window,
  identify the unchanged outside coordinates, and recover the inserted word.
- **Abstraction:** The latter module exposes
  `cyclicRestrictES_toEuclideanLin_translationInvariant_term` for arbitrary local operators.
  The earlier canonical proof occurs before this module in the import order;
  sharing it would require moving the general definition before that proof.
- **Decision:** Record the two occurrences; do not introduce a tactic or an
  import cycle for this small coordinate identity.


### Invariant finite cyclic lines — candidate (2026-10-29)

- **Seen:** `MPS/Examples/PVBS/PVBSPureWindowMatchingVolume.lean`.
- **Pattern:** Turn an actual one-step eigenvector equation into line invariance,
  then use `Fin.cyclic_induction` and `cyclicTranslateState_add` for all offsets.
- **Reuse:** The existing cyclic induction helper handles the finite index;
  `Submodule.smul_mem` handles arbitrary eigenvector phases.
- **Decision:** No manual predecessor induction or new translation predicate is
  introduced. The actual vector phase remains available in the one-step equation.

### Least residue padding at a fixed word degree — candidate (2026-10-29)

- **Pattern:** Solve the two charge equations and total degree in residues,
  bound the least-residue sum, and add a multiple of the modulus to one count.
- **Seen:** The degree-seven and degree-eight reachability proofs in
  `MPS/Examples/Weyl/Charges.lean`.
- **Abstraction:** A common least-residue construction could expose the
  dependence on the chosen degree. The exceptional central residue at degree
  seven still needs its separate arithmetic argument.
- **Notes:** Two concrete occurrences in one file; the abstraction threshold
  is not met. Reuse the current charge and count lemmas in downstream proofs.

### Extending finite charge witnesses by a neutral word — promoted (2026-10-29)

- **Seen:** The degree-seven, degree-eight, and degree-nine phase-detecting
  word tables in `MPS/Examples/Weyl/SevenCyclicObstruction.lean` and
  `CyclicChargeDetection.lean`.
- **Pattern:** Preserve both the total charge and the detecting first letters
  while appending a fixed neutral physical word.
- **Abstraction:** `MPSTensor.ShortMomentum.exists_distinct_cyclic_phases`
  packages the three explicit base tables into one all-degree statement by
  strong induction with a three-letter neutral suffix. The global boundary
  closure calls this one helper.
- **Notes:** The finite witness tables contain distinct mathematical data;
  their closed reductions remain explicit. No specialized tactic is needed.

### Endpoint charge functions on a short overlap — reused normalized coefficients (2026-10-29)

- **Seen:** `MPS/Examples/Weyl/ShortIntersections.lean`, for the
  eight- and nine-site intersections.
- **Pattern:** Derive normalized endpoint charge functions from actual local
  boundary restrictions, choose an actual middle word, and cancel its common
  nonzero scalar character to equate the endpoint values.
- **Reuse:** `exists_overlap_charge_coefficients` owns normalization;
  `overlap_charge_edge` owns cancellation for both lengths. The finite bridge
  lemmas give the three equality steps, with inactive vertices excluded only
  where the seven-site complement cannot exist.
- **Decision:** Mathematical lemmas suffice; no graph record or new tactic.

### Actual periodic state under physical alphabet extension — reuse (2026-10-29)

- **Seen:** `MPS/Tensor/Physical/PhysicalEmbedding.lean` and the existing
  `MPS/Tensor/Physical/PhysicalRotation.lean` physical-coordinate calculations.
- **Pattern:** Transport periodic coefficients after changing the physical alphabet.
- **Reuse:** The new embedding identity uses `MPSTensor.mpv_reindexPhysical` on
  image configurations and `Kraus.evalWord_append` at a zero letter elsewhere;
  it does not copy the general physical-rotation word expansion.
- **Decision:** Existing mathematical helpers suffice; no new tactic or tensor
  construction is introduced.

### Euclidean physical extension by zero — promoted (2026-10-29)

- **Pattern:** Extend finite physical coefficients by zero along an injection,
  transport the linear map through `WithLp`, and prove the norm identity by
  `Fintype.sum_of_injective`.
- **Defined in:** `QICLean/Analysis/TensorProduct/EuclideanExtendByZero.lean` (QICLean dependency),
  `Function.Embedding.euclideanExtendByZero` and its coordinate identities.
- **Seen:** dependent full configurations and pair-boundary range transport in
  `ParentHamiltonian/PhysicalAlphabetEmbedding.lean`, and actual local-term
  transport in `ParentHamiltonian/PhysicalAlphabetLocalTerms.lean`.
- **Notes:** Reuses Mathlib's extension-by-zero linear map and dependent product
  embedding. No separate physical configuration record or isometry predicate.

### Physical sector labels around a periodic chain — reused cyclic induction (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Interaction/PhysicalSectorKernelSupport.lean`.
- **Pattern:** An actual positive Hamiltonian equation forces every local
  section into the prescribed subspace. A nonzero global coefficient then
  gives equality of each site's sector label with its successor's label.
- **Reuse:** The promoted `Fin.cyclic_induction` propagates that equality;
  no new finite-cycle induction or configuration predicate is introduced.
- **Decision:** Keep the local-support derivation in mathematical lemmas,
  using shared Euclidean extension by zero and ordinary submodule sums.


### Physical embeddings commute with coordinate reindexing — candidate (2026-10-29)

- **Seen:** the private reindexing lemma in
  `MPS/ParentHamiltonian/Interaction/PhysicalSectorProjectorTransport.lean`; independent
  dependent-pair coordinates in the varying-physical-alphabet continuation.
- **Pattern:** A commuting square of actual coordinate embeddings and bijections
  gives a commuting square of Euclidean extension by zero and reindexing.
  On an embedded coordinate, use inverse-coordinate naturality and
  `euclideanExtendByZero_apply_image`; off the image, both coefficients vanish.
- **Decision:** Two occurrences across two files, below the promotion threshold.
  The periodic operator proof reuses the shared
  `ContinuousLinearMap.rightFiberwiseMap_extendByZero` for spectator extension.



### Unbounded-subsequence exclusion in overlap rigidity — candidate (2026-10-29)

- **Pattern:** Compose the overlap limit with an unbounded subsequence;
  equality on that subsequence identifies the cross-overlap with a self-overlap.
- **Seen:** `MPS/MPU/CanonicalForm/VirtualUnitaryGauge.lean` (even-family virtual descent).
- **Abstraction:** Reuse the existing normal overlap dichotomy and
  `Filter.tendsto_atTop_mono`; no separate blocked-family predicate is needed.


### Retaining and cancelling the even-family sign — candidate (2026-10-29)

- **Pattern:** Keep the virtual sign from an even-family comparison, construct
  the actual scalar-transformed source factors, and cancel its square only
  at the two-right-factor gate contraction.
- **Seen:** `MPS/MPU/StandardForm/EvenFamilySourceGauges.lean`; the derived rank and gate
  comparisons replace the stronger all-standard-form-length hypothesis in
  `TwoSiteStandardFormSourceCuts.lean` and `TimeReversalLocalNecessity.lean`.
- **Abstraction:** `eq_sign_virtualSandwich_of_mpo_eq_even` packages the shared
  actual virtual comparison. The existing normalized factor and gate
  contractions are reused; no parallel source or admissibility predicate is
  introduced. Reindex cancellation uses the existing linear equivalence.

The even-family assembly reuses the existing
`TwoSiteStandardFormData.reindexRanks` in
`FundamentalTheoremGatesBlocked.lean`; the duplicate source-cut definition is
removed after the dependency audit exposed it.


### Standard forms with arbitrary normalized source gates — candidate (2026-10-29)

- **Pattern:** Compare a normalized source record with the selected record
  of the same tensor, then apply the resulting rank unitaries to the existing
  open standard form.
- **Seen:** `MPS/MPU/StandardForm/SourceFactorsStandardForm.lean`, reused for both the
  source and actual physical-adjoint records in `TimeReversalLocalSufficiency.lean`.
- **Abstraction:** The public `exists_twoSiteStandardFormData_sourceFactors`
  supplies the actual data; no SVD or standard-form witness is added downstream.
  The converse uses the existing periodic gauge cancellation theorem.


### Transposition via actual adjunction and conjugation — candidate (2026-10-29)

- **Pattern:** Compose the existing physical-adjoint construction with entrywise
  conjugation and retain a real diagonal weight by its proved conjugation identity.
- **Seen:** `MPS/MPU/Symmetry/Transposition/PhysicalTransposeSourceFactors.lean`, canonical presentation,
  actual factors and both gate identities.
- **Abstraction:** Reuse `IsMPUCanonicalFormII.physicalAdjointTensor.mapStar`,
  `SourceFactors.physicalAdjoint`, and `SourceFactors.mapStar`. No parallel
  admissibility or transpose-source predicate is introduced. The square-rank
  supplier derives its ranks from actual even-family symmetry.

### Cancelling the coisometric factor — upstream reuse (2026-10-29)

- **Pattern:** From `A = K*A` and `A*Aᴴ=1`, derive `K=1` before applying
  the scalar Kronecker theorem.
- **Existing owner:** Mathlib `Matrix.mul_left_injective_of_inv` in
  `LinearAlgebra/Matrix/NonsingularInverse.lean`.
- **Reuse:** `MPS/MPU/Symmetry/Transposition/TranspositionLocalNecessity.lean` applies the existing
  injectivity theorem directly instead of copying the multiplication proof.
- **Related occurrences:** the earlier conjugation and adjoint gate arguments
  multiply by the adjoint explicitly; they can use the same upstream theorem
  when their owned dependency stacks are next integrated. No local matrix
  cancellation wrapper or new tactic is introduced.

### Actual periodic closure of an involutive local phase — candidate (2026-10-29)

- **Pattern:** Derive both unitary gauge equations from a local phase, obtain
  actual standard-form data for the source and transformed factor records,
  and close them using `TwoSiteStandardFormData.mpo_eq_of_gate_gauges`.
- **Seen:** `TimeReversalLocalSufficiency.lean` and
  `TranspositionLocalSufficiency.lean`; both reuse the existing actual-record
  supplier instead of adding a transform or standard-form witness.
- **Abstraction:** The mathematical periodic cancellation is already shared.
  The sign/phase algebra differs under adjunction and transposition; no
  duplicate symmetry-predicate family or new closure axiom is introduced.

### Unit phase scalar multiplication of rectangular gates — promoted (2026-10-31)

- **Pattern:** Derive `c*star c=1` from unit norm, then pull the two scalars
  out of both gate Gram products.
- **Promoted:** `Complex.mul_star_self_of_norm_eq_one`,
  `Complex.star_mul_self_of_norm_eq_one` and
  `Matrix.IsUnitaryBetween.smul_of_norm_eq_one` in
  `QICLean/Analysis/Isometry/UnitPhaseScalar.lean` (QICLean dependency).
- **Refactored call sites:** phase-gauge construction in
  `TranspositionLocalSufficiency.lean`, standard-form scalar deformation in
  `TranspositionPhaseDeformation.lean`, and the phase alignment in
  `QICLean/Channel/Positive/PureStateTraceNorm.lean` (QICLean dependency). The sign-gauge construction in
  `TimeReversalLocalSufficiency.lean` uses no complex phase.
- **Related reuse:** The local scalar path uses the existing `mpo_smul`
  law and `TwoSiteStandardFormData` structure; no new path predicate is added.

### Kernel vectors in an open unitary contraction — candidate (2026-10-29)

- **Pattern:** Tensor a kernel vector of one half factor with a fixed
  coordinate of the other intermediate space; the isometric contraction
  forces the vector to vanish. Apply the same argument to the adjoint
  four-spin contraction for full row rank of the cut factors.
- **Seen:** `MPS/MPU/StandardForm/SuppliedHalfFactorMinimality.lean`, original half factors
  and both adjointed actual cut factors.
- **Abstraction:** One private finite-coordinate kernel lemma and its
  exchanged-leg form serve all four applications. Mathlib's existing
  linear left-inverse and range-dimension APIs supply inverse matrices and
  ranks; no parallel factorization structure or normalization predicate.

### Reciprocal raw source factors at the four-spin gates — candidate (2026-10-29)

- **Pattern:** Transport minimal raw cut factors to their actual source-rank
  coordinates, apply existing reciprocal-unitary uniqueness, and cancel
  the reciprocal scalars only in the two literal gate contractions.
- **Seen:** `MPS/MPU/StandardForm/SuppliedFourSpinSourceComparison.lean`.
- **Abstraction:** Reuse `sourceU_contraction_transport`; its mirror right
  multiplication of the two left factors is one private finite-sum lemma.
  The existing four-spin unitarity argument is extracted at its original
  owner and reused by the adjoint-cut and comparison proofs.
- **Scope:** Factor minimality does not imply ambient canonicality. The
  canonical comparison takes that presentation explicitly and derives its
  simplicity, selected normalized factors and gate unitarity internally.

### Normalized source necessity at its existing owner — promoted (2026-10-29)

- **Pattern:** Construct actual physical-adjoint normalized factors, apply
  the even-family source-gauge theorem and derive the common adjoint sign.
- **Defined in:** `MPS/MPU/Symmetry/TimeReversal/TimeReversalLocalNecessity.lean`,
  `IsMPUCanonicalFormII.exists_supplied_source_adjoint_certificate`.
- **Refactored occurrences:** the original coarse-source certificate and
  the arbitrary supplied-gate forward certificate both use this single
  source proof. The latter transports the certificate through the actual
  raw-factor comparison with `x=X†zY`.
- **Notes:** This promotes an existing theorem at its owner; the canonical
  ambient presentation and exact even-length premise remain explicit.

### Physical-pair relabeling of adjoint certificates — promoted (2026-10-29)

- **Pattern:** Apply a matrix relabeling equivalence to a local sign equation,
  commute it with multiplication, scalar action and adjunction, and transport
  the two Kronecker factors along the physical-pair equivalence.
- **Defined in:** `MPS/MPU/StandardForm/SourceFactorChoiceGates.lean`,
  `Matrix.reindex_adjoint_certificate`.
- **Refactored occurrences:** the chosen-source converse in
  `TimeReversalLocalSufficiency.lean` and the actual arbitrary supplied-gate
  converse in `SuppliedTimeReversalCriterion.lean` use the single proof.
  The new module also shares its actual source-coordinate comparison between
  both directions and reuses the same unitary transport in reverse.
- **Notes:** The helper is a coordinate identity on actual matrices, with no
  extra gate or factor predicate. Unitarity is required only by the actual
  local-certificate transport, not by this identity.

### Actual square-coordinate source comparison — promoted (2026-10-29)

- **Pattern:** Reindex the actual supplied four-spin/source comparison by
  the proved source ranks, giving both square gate equations in the same
  physical-pair coordinates.
- **Defined in:** `MPS/MPU/StandardForm/SuppliedFourSpinSourceComparison.lean`,
  `TwoSiteStandardFormData.exists_fourSpin_selected_source_gate_gauges_of_square_ranks`.
- **Refactored occurrences:** both directions in `SuppliedTimeReversalCriterion.lean`
  and both directions in `SuppliedTranspositionCriterion.lean` reuse the single
  existing proof; no duplicate source comparison or witness predicate.

### Physical-pair transpose-certificate coordinates — promoted (2026-10-29)

- **Pattern:** Commute the actual pair-space reindexing with scalar action,
  products, Kronecker factors and transpose in a local phase equation.
- **Defined in:** `MPS/MPU/StandardForm/SourceFactorChoiceGates.lean`,
  `Matrix.reindex_transposition_certificate`.
- **Refactored occurrences:** chosen-source and arbitrary-supplied-source
  transpose converses both use this coordinate theorem. It does not assume
  unitarity, a factor presentation or another local equation.

### Unit phase from the circle argument — upstream reuse (2026-10-29)

- **Pattern:** Recover exp(i*arg(c))=c from |c|=1.
- **Existing owner:** Mathlib `Circle.exp_arg` in
  `Analysis/SpecialFunctions/Complex/Circle.lean`.
- **Refactored occurrences:** both exponential certificate callers in
  `TranspositionLocalNecessity.lean` and the supplied exponential certificate
  use this existing identity directly through the complex coercion.
- **Notes:** No repeated norm-times-polar normalization proof, new local phase
  wrapper or continuous phase-argument assumption is introduced.

### Kronecker gauge cancellation — upstream reuse (2026-10-29)

- **Pattern:** Cancel a Kronecker pair of unitary comparison gauges and
  their adjoints in an actual local-equation transport.
- **Existing owner:** `Matrix.IsUnitaryBetween.kronecker`, already exposed
  through the gate-coordinate imports.
- **Refactored occurrences:** both supplied adjoint and supplied transpose
  directions instantiate the existing Kronecker unitarity theorem and use
  its Gram identity directly, rather than expanding both one-factor Gram
  proofs and Kronecker multiplication repeatedly. No local wrapper added.

### Prime-length periodic reduction shared by ground-state applications — promoted
- **Pattern:** canonicalize an arbitrary tensor, discard periodic blocks whose
  periods do not divide the length, derive a common Wielandt injectivity
  length, group phase-equivalent blocks, and remove zero coefficients.
- **Seen:** the W-state bound in `MPS/Examples/PVBS/WStatePrimeLengthBound.lean` and
  the general ground-state dichotomy in
  `MPS/ParentHamiltonian/Interaction/PrimeLengthBondDimensionDichotomy.lean`.
- **Abstraction:** `exists_normal_blocks_of_no_small_divisor` in
  `MPS/CanonicalForm/BNTPresentation/PrimeLengthNormalBlocks.lean` extracts the existing
  W-state-independent proof and generalizes its physical alphabet. Both
  applications consume the same actual decomposition and derived bounds.

### Positive-length periodic bond padding — promoted mathematical helper (2026-10-29)

- **Pattern:** enlarge every periodic site matrix by unused zero coordinates,
  preserve the nonempty word by `Matrix.zeroPad_mul`, and reindex the trace.
- **Abstraction:** `MPSTensor.mpv_padBond` and `mpvState_padBond` in
  `MPS/Tensor/VaryingBond/PeriodicBondPadding.lean` centralize the actual-vector
  comparison used at both short and long lengths in the uniform-bound proof.
- **Decision:** the existing matrix-padding multiplication identity suffices;
  the empty word remains excluded because its trace is the matrix dimension.


### Complete finite windows by prefixing an existing tail equivalence — candidate (2026-10-29)

- **Seen:** `MPS/MPU/QuasiLocal/TwoSiteSuppliedWindow.lean`.
- **Pattern:** Combine the existing complete three-cell-plus-tail coordinate
  equivalence with a prefix using `Equiv.prodAssoc` and `Fin.appendEquiv`.
- **Reuse:** No input/output head-coordinate proof is copied. The existing
  arbitrary buffered word intertwiner is evaluated in these complete
  coordinates, and actual unitary-between data gives conjugation.
- **Notes:** Returning to the original coordinates reuses
  `Matrix.reindexLinearEquiv_mul` with all three equivalences explicit,
  together with `Matrix.conjTranspose_reindex`; no new reindex algebra is built.

### Endpoint charge functions on a short overlap — reused normalized coefficients (2026-10-29)

- **Seen:** `MPS/Examples/Weyl/ShortIntersections.lean`, for the
  eight- and nine-site intersections.
- **Pattern:** Derive normalized endpoint charge functions from actual local
  boundary restrictions, choose an actual middle word, and cancel its common
  nonzero scalar character to equate the endpoint values.
- **Reuse:** `exists_overlap_charge_coefficients` owns normalization;
  `overlap_charge_edge` owns cancellation for both lengths. The finite bridge
  lemmas give the three equality steps, with inactive vertices excluded only
  where the seven-site complement cannot exist.
- **Decision:** Mathematical lemmas suffice; no graph record or new tactic.

### Weighted geometric sums grouped by their anchors — promoted (2026-10-28)

- **Seen:** `Lattice/LowEnergyCommutatorSum.lean`,
  `Lattice/LowEnergyBasisUniform.lean`, and `Lattice/GraphDegreeTail.lean`.
- **Pattern:** Group a weighted sum by its anchor and apply a uniform bound on
  the weight of each fibre before summing the nonnegative function on sites.
- **Promotion:** `sum_weight_mul_comp_le_budget_mul_sum` in
  `Lattice/GraphDegreeGrowth.lean` (now `QICLean/ManyBody/Dynamics/GraphGrowth.lean`)
  expresses the common inequality for any
  nonnegative function. All three grouping proofs now use it.
- **Reuse:** The lower module also owns the support-to-anchor budget lemma.
  Polynomial sphere sums and bounded-degree exponential tails retain their
  distinct summation estimates after the common grouping step.

### Natural values of conditional finite edge assignments — candidate (2026-10-28)

- **Seen:** `MPS/AreaLaw/LocalSolution/CoordinateSliceHierarchy.lean`, the two branches of
  `coordinateSliceEdge_support` and the internal branch of
  `coordinateSliceEdge_closing_support`.
- **Pattern:** Apply `congrArg Fin.val` to an equality of finite edge labels, reduce the
  constructor values, and conclude the natural-coordinate relation with `omega`.
- **Decision:** Three branch occurrences in one file, below the two-file promotion
  threshold. Before extending this pattern to another module, move the value equality
  before the case distinction or reuse `Fin.val_inj`; no new tactic is needed.

### Exact-length membership in the cyclic example — candidate (2026-10-29)

- **Seen:** Return-block insertion and padded sandwich membership in
  `MPS/Examples/Wielandt/CyclicSpanning.lean` repeatedly combine two exact
  lengths using `Kraus.wordSpan_add` and `Submodule.mul_mem_mul`.
- **Reuse:** A private specialization to the concrete binary family names this
  step. The arithmetic remains explicit, including the exceptional diagonal
  recovered from the identity. There is one mathematical consumer file, so no
  channel-generic tactic or new theory is introduced.
- **Finite coordinates:** Reuse `Fin.cast_val_eq_self`, `Fin.val_natCast`,
  `Nat.mod_eq_of_lt`, and `Fin.val_add_eq_ite` in the matrix identities and the
  entry obstruction. No custom finite-arithmetic tactic is needed.

### Uniform periodic norm from transfer eigenvalues — reused trace bound (2026-10-29)

- **Seen:** `MPS/CanonicalForm/Periodic/Overlap/PeriodicMPSNormLowerBound.lean` and
  `MPS/ParentHamiltonian/WeightedCanonicalSectors.lean`.
- **Pattern:** Express the actual periodic squared norm as the trace of a transfer power,
  then bound it by matrix-space dimension times a uniform eigenvalue bound.
- **Reuse:** The existing `norm_trace_pow_le_of_spectrum_norm_le` supplies the trace estimate.
  The public `norm_mpvState_le_bondDimension_of_unital` specializes it once to positive
  unital maps and is reused for every canonical block; no new spectral proof or tactic.
- **Validation:** Source-only; hosted Lean checking is pending.

### Rectangular reduction of doubled words — promoted (2026-10-29)

- **Pattern:** Apply a full-word reduction to a physical block, double its
  rectangular bond maps, and decode the blocked physical indices.
- **Defined in:** `MPS/MPU/Simple/SimpleReduction.lean`,
  `doubleLayer_evalWord_of_isReduction`.
- **Reuse:** Promotes the existing `doubledBondMap` and
  `doubleLayer_rectangularSandwich` from `SimpleSupportCompression.lean`;
  the support-compression and full-word-reduction arguments share their owner.
- **Related extraction:** `simple2_of_normalizedDiagonal_insertion` in
  `SuppliedFixedWitnesses.lean` factors the existing positive-power insertion
  argument. Both the old supplied-witness theorem and the new canonical
  reduction theorem use that proof; no second induction was copied.
- **Scope:** A one-letter sandwich alone is insufficient. The reduction must
  contract every open word, including the empty word.

### Actual W-vector blocking through the vacuum recurrence — candidate (2026-10-29)

- **Seen:** `MPS/Examples/PVBS/WStateBlocking.lean`, norm counting and the tensor-power encoding.
- **Pattern:** Reindex a sum by `Fin.consEquiv`, use `Fintype.sum_prod_type`, and split the
  physical qubit with `Fin.sum_univ_two`; the existing PVBS recurrence separates the
  remaining W vector and vacuum. Block flattening uses the existing word concatenation.
- **Decision:** One file, below the two-file promotion threshold. The private recurrence
  lemmas retain the shared algebra once; no new tactic or general blocking framework.

### Regional and cyclic slice membership — candidate (2026-10-29)

- **Seen:** The two inclusions in `PEPS/ParentHamiltonian/Cycle/CycleParentGroundSpace.lean`
  transport local membership through the existing arc physical equivalence, then
  rewrite the proved regional-slice/cyclic-restriction identity.
- **Reuse:** One named slice identity handles both directions. A complementary
  assignment extends using its own exterior value, avoiding positive-dimension
  assumptions or separate empty-alphabet proof branches. No new tactic is needed.

### Diagonal boundary matrices select uncle sectors — candidate (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleGroundSpaceInclusion.lean`, the first and second
  blocked-sector boundary maps and range inclusions.
- **Pattern:** A boundary matrix supported on a diagonal virtual block removes every other
  sector in the trace pairing. Range inclusion follows by supplying that boundary witness.
- **Reuse:** `Matrix.reindexAlgEquiv`, `Matrix.fromBlocks_multiply`, and QICLean's
  `Matrix.trace_reindex` perform the matrix algebra. One helper transports either resulting
  inclusion through physical blocking and the actual orthogonal-complement projector.
- **Decision:** Two sector cases in one file; no new tactic or parallel ground-space predicate.

### Rectangular trace agreement on a spanning family — candidate (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/OpenBoundary/VaryingOBCIntersection.lean`.
- **Pattern:** Compose `Matrix.mulLeftLinearMap` with the trace functional,
  extend equality from the actual middle-site spanning family using
  `LinearMap.ext_on_range`, then apply Mathlib's rectangular
  `Matrix.ext_iff_trace_mul_right`.
- **Reuse:** The overlap identity is proved once; both explicit-boundary
  reconstruction and the actual coefficient-section corollary reuse it.
- **Notes:** No new trace-duality predicate or inverse construction is needed.
  The row-isometry blocking lemma uses ordinary finite sums and existing
  rectangular multiplication/adjoint identities.

### Uniform prefix truncation and normalization — candidate (2026-10-29)

- **Pattern:** choose slack from a uniform surprisal-tail scale, sum the square
  roots of all physical prefix tails to obtain error at most half the requested
  accuracy, and normalize the nonzero truncated vector while preserving its MPS bond.
- **Seen:** the private prefix-bound helper in `MPS/AreaLaw/Approximation/MPSApproximation.lean`
  and `strip_approximation_of_prefix_bounds` in `MPS/AreaLaw/Approximation/StripApproximation.lean`.
- **Existing reuse:** the actual sequential truncation, norm comparison,
  tail prefactor, and cut-rank-to-MPS theorem are shared. The former helper is
  private, so the strip argument proves its normalization step locally.
- **Decision:** Two consumers, below the promotion threshold. A third consumer
  should extract the common finite-chain argument to a shared narrow module.

### Uncle boundary contraction and trace extension — candidate (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleBoundaryWords.lean` and
  `MPS/ParentHamiltonian/Uncle/UncleBoundaryIntersection.lean`.
- **Pattern:** Extract coefficients of the identity from a full one-letter span,
  contract a physical endpoint, and extend a trace identity from spanning words
  to arbitrary matrices.
- **Reuse:** The source-specific contraction is stated once as
  `sum_smul_uncleBoundaryWord_cons`; Mathlib's `LinearMap.ext_on_range` supplies
  the general extension. The existing matrix trace-representation theorem
  handles both endpoint restriction directions.
- **Decision:** Reuse the lemmas; no new tactic or parallel dual structure.

### Equality of two-element tensor families — candidate (2026-10-29)

- **Seen:** `MPS/Examples/Z2Z2/Z2Z2AnomalyClass.lean` and
  `Z2Z2BlockedAnomaly.lean`, the three subgroup restrictions.
- **Pattern:** Prove family equality by the bond dimensions and heterogeneous
  tensor equalities at the identity and generator.
- **Abstraction:** The blocked example uses a private `twoFamily_ext` lemma at
  all three restrictions. The older dressed example uses its own helper for
  the bond-two restrictions; a shared API can be considered if another example
  needs this shape.
- **Decision:** Mathematical extensionality suffices; no tactic is needed.

### Cyclic coefficient identities from two spanning families — candidate (2026-10-29)

- **Seen:** `uncleBoundary_cyclic_pairing_of_word_pairing` in
  `MPS/ParentHamiltonian/Uncle/UnclePeriodicClosure.lean` extends a cyclic identity
  first from positive-length coefficient words and then from one-site letters.
- **Reuse:** Compose the existing trace functional with the concrete left/right
  coefficient linear maps, then apply `LinearMap.ext_on_range` twice. This
  avoids duplicating scalar-sum or span-induction proofs and introduces no
  new algebra instance or tactic.

### Normalization after prefix truncation — candidate (2026-10-29)

- **Pattern:** A nonzero truncation of a unit vector has normalized error at
  most twice its vector error, by the reverse triangle inequality and
  `‖‖v‖⁻¹ • v - v‖ = |1 - ‖v‖|`.
- **Seen:** `MPS/AreaLaw/Approximation/MPSApproximation.lean`,
  `PEPS/AreaLaw/SnakeGridApproximation.lean`.
- **Abstraction:** The lemma `norm_inv_norm_smul_sub_le_two_mul` now lives in
  `QICLean/Analysis/Norm/UnitNormalizationDistance.lean`. Square-grid proofs can
  therefore import it without importing the chain area-law theorem.
- **Notes:** Two occurrences; the square proof currently keeps this short
  calculation inside its normalization step and imports only the truncation core.

### Exponential comparisons with a common nonnegative factor — reused Mathlib (2026-10-29)

- **Pattern:** Apply monotonicity of the exponential, normalize a negative
  quotient, and reverse the inequality under negation.
- **Detected:** The new comparison in `LocalSolution/GappedPeriodicHierarchy.lean`
  would repeat the initial three-line sequence already used in
  `HierarchyRadius.lean` and `PeriodicChainApproximation.lean`.
- **Reuse:** Normalize the exponent by `ring`, then use Mathlib's `gcongr`
  and `min_le_right`. This removes the third copy without introducing a
  new scalar lemma or tactic. The resulting proof passes strict elaboration.

### Complementary-product prefix and suffix — candidate (2026-10-29)

- **Pattern:** Induct on the complementary-product length, rewrite the successor
  equation, and identify a masked or concatenated prefix before appending factors.
- **Seen:** Three local inductions across
  `MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/FrustrationFree.lean` and
  `MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/FrustrationFreeGap.lean`.
- **Abstraction:** Candidate for a general complementary-product congruence or
  concatenation lemma if further consumers appear. The current inductions use
  different ranges and factorizations, so no identical tactic block was promoted.
- **Notes:** The repository tactic-pattern scan was run; it reported no new
  repeated block in these modules among its twenty highest-ranked patterns.

### Supported exterior sums at a cut — candidate (2026-10-29)

- **Pattern:** Split retained nearest-neighbor terms into left, right and at most
  one crossing bond; absorb identity and regional corrections into their supported
  side, then use actual one-sided tensor decompositions.
- **Seen:** Three rank bounds in `MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/FrustrationFreeRank.lean`.
- **Abstraction:** The private exterior decomposition and support lemmas are
  shared by the interior, exterior and boundary-region cases.
- **Notes:** No tactic macro is needed; the common mathematical statements are
  already factored out. The repository tactic-pattern scan was rerun.

### Active parity positions and adjacent bonds — candidate (2026-10-29)

- **Pattern:** Recover the original bond index of a nonzero parity-ordered
  factor, then bound its noncommuting positions by the images of its two
  adjacent indices.
- **Seen:** The ordered-family activity and degree-two proofs in
  `MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree/FrustrationFreeChain.lean`.
- **Abstraction:** The private activity lemma and public degree-two theorem
  separate the index bookkeeping from the detectability estimate.
- **Notes:** No tactic repetition reaches the promotion threshold. The
  repository pattern scan was rerun after the concrete chain assembly.

### Iterating derived boundary intersections — reused library theorem (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleGroundSpace.lean`, the actual periodic uncle kernel.
- **Reuse:** `contiguous_mem_of_restriction_intersection_submodules` iterates the already
  derived single-wall boundary intersection with local length two. The actual kernel
  theorem supplies its window conditions; no new induction or assumed intersection
  predicate is introduced.
- **Translation reuse:** `cyclicRestrictₗ_cyclicTranslateState` is promoted from private
  visibility for this second consumer; the existing proof remains unchanged.

### Fixed exterior contractions of uncle words — reused lemmas (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleTwoWallTrial.lean`.
- **Pattern:** Fix exterior words, compose their bilinear product maps with
  a virtual functional, and represent the result by a trace boundary.
- **Reuse:** `uncleBoundaryWord_slice_mem` states the common argument once;
  the upper/lower moving-wall cancellations both use it. Existing matrix
  trace representation and the actual two-site local-kernel identity supply
  the remaining steps.
- **Decision:** One source-specific lemma suffices; no new tactic or predicate.

### Moving-wall finite Gram expansion — candidate (2026-10-29)

- **Pattern:** Split a sum over fixed-length configurations with
  `Fin.consEquiv`, expand a rectangular wall recurrence, and regroup
  matrix products before using a unital word sum.
- **Seen:** The two recurrences in
  `MPS/ParentHamiltonian/Uncle/UncleWallGram.lean`.
- **Abstraction:** The private `sum_ofFn_cons` shares the configuration
  reindexing. Correlation and Gram recurrences have different cross terms;
  no additional public tactic is justified by these two occurrences.
- **Notes:** Keep the finite coefficient identity separate from asymptotic
  positivity and from estimates for the actual two-wall state.

### Exact increments followed by Cesaro convergence — candidate (2026-10-29)

- **Pattern:** Express an actual finite coefficient as the sum of its
  derived increments, prove convergence of those increments by continuity,
  and use `Filter.Tendsto.cesaro_smul` for the coefficient divided by length.
- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleWallGramAsymptotics.lean`.
- **Abstraction:** Existing Mathlib Cesaro convergence already supplies the
  general analytic step; no new tactic or generic averaging API is needed.
- **Notes:** Spectral-radius damping supplies summability of the genuine
  mixed series. A positive limiting slope is a separate mathematical claim.

### Numbered trial segments under a local restriction — reused helpers (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleTrialLocalization.lean`, five physical segments.
- **Pattern:** A local pair is either inside a numbered segment, splitting it
  into fixed prefix, variable pair and fixed suffix, or outside the segment,
  leaving its entire word fixed.
- **Reuse:** Two shared segment lemmas carry all finite-index arithmetic; the
  five segment cases reuse the existing wall and pure-parent kernel results.
  Existing wrapping-site lemmas supply the periodic endpoint evaluations.
- **Decision:** Keep the coordinate lemmas and direct source partition; no new
  support predicate or assumed vanishing condition.

### Conjugated projector contraction and quadratic form — reused Mathlib (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleTrialEnergy.lean`.
- **Pattern:** The actual interaction is an isometric conjugate of a submodule
  projection; transport norm and inner-product statements through that isometry.
- **Reuse:** `Submodule.norm_starProjection_apply_le`,
  `Submodule.re_inner_starProjection_eq_normSq` and the isometry's norm/inner
  preservation give both claims directly. The endpoint quadratic sum reuses
  the already-derived global cancellation identity and adjoint-inner identity.
- **Decision:** No new projection structure or automation; use the library lemmas.

### Nonnegative quadratic coefficient exceptional set — candidate (2026-10-29)

- **Pattern:** Derive the zero set of an actual nonnegative quadratic form
  as its radical by testing a scalar perturbation. An explicit positive
  witness makes the radical proper; reuse `addHaar_submodule` for measure
  zero and the closed-subspace interior theorem for open dense complement.
- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleWallGramGeneric.lean`.
- **Abstraction:** Existing Mathlib quadratic and Haar APIs provide the
  structures and final measure statement. The scalar test is public in
  `QICLean/Algebra/Module/QuadraticFormRadical.lean` (QICLean dependency):
  `QuadraticForm.polar_eq_zero_of_nonneg`,
  `QuadraticForm.mem_radical_iff_of_nonneg` and
  `QuadraticForm.radical_ne_top_of_ne_zero`; no genericity premise is added.
- **Notes:** This establishes the one-wall coefficient's exceptional set,
  independently of the unresolved actual two-wall norm factorization.

### Removing the unpinned contribution at a wall endpoint — candidate (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleTrialPinnedWalls.lean`, four endpoint orientations.
- **Pattern:** Split the actual wall word at its end, decompose the physical
  vector into pinned and uniform contributions, and use linearity plus the
  actual pure-sector local-kernel theorem to delete the uniform contribution.
- **Reuse:** `uncleDomainWallWord_append` supplies the shared word split;
  `uncleTwoWallCoefficient_rotate` supplies the rectangular rotation, also
  replacing the repeated rotations in the interior and middle-region proofs.
- **Decision:** Keep four explicit matrix orientations rather than introducing
  a parallel wall-state structure. Their coordinate proofs reuse the same
  inside/outside and endpoint segment lemmas.

### Actual five-segment coordinates — reused list lemmas (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleTwoWallTrial.lean`.
- **Pattern:** Evaluate a coefficient at nested Fin.append, or compare an
  explicitly numbered source configuration with its five segment lengths.
- **Reuse:** `List.ofFn_fin_append`, exact list take/drop rules and one
  elementwise segment/slice identity give the coefficient comparison. The
  length cast preserves the actual Euclidean norm by equality elimination.
- **Decision:** Use these public coordinate identities rather than a parallel
  configuration structure or a supplied norm-equivalence hypothesis.

### Actual transfer-norm trace bound — reused matrix units (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UnclePinnedTrialNorm.lean`.
- **Pattern:** Turn a derived pointwise matrix operator-norm bound on a
  transfer contraction into an algebraic operator-trace bound.
- **Reuse:** QICLean's matrix-unit trace expansion, entry/operator-norm bound
  and unit-norm matrix units give the finite dimension factor directly. Its
  unital CP contraction also bounds every normalized transfer power.
- **Decision:** Keep the thin local trace calculation and reuse the generic
  library APIs; no supplied trace-rate or state-rate hypothesis.

### Actual endpoint norm averages — coordinate and partition reuse (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleEndpointEnergyBound.lean`, four endpoints.
- **Pattern:** Identify a pinned local residual as the actual cyclic restriction
  of a globally pinned trial, then remove the redundant exterior-window sum.
- **Reuse:** Public segment addition, boundary-segment and length-cast identities
  handle all four coordinates. The exact cyclic restriction norm partition
  gives the global squared norm with its actual physical normalization.
- **Decision:** Derive the four-state energy bound from those identities; do not
  introduce an assumed energy-support or norm-rate condition.

### Actual mixed word overlaps — finite configuration reuse (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleTrialOverlap.lean` and the finite
  norm calculation in `UncleTrialTransferNorm.lean`.
- **Pattern:** Expand actual ordered word maps, take their algebraic operator
  trace and identify the resulting physical configuration sum.
- **Reuse:** Promote the existing canonical five-segment configuration
  equivalence and its evaluation theorem for their actual second consumer.
  Use `spectralRadius_eq_of_unital` and `AlgEquiv.spectrum_eq` when the
  same finite linear map is estimated under another matrix norm.
- **Decision:** Keep one configuration equivalence and derive all rates from
  actual mixed maps; do not assume the overlap estimate being established.

### Canonical transfer replacement in the actual wall contraction — candidate (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleNormFactorization.lean`, two long transfer factors.
- **Pattern:** Subtract the actual canonical projection one factor at a time;
  apply geometric pure-transfer decay, actual wall-map linear bounds, and
  positivity-preserving norm contractivity to the remaining factors.
- **Reuse:** The primitive decay is stated once in `UnclePrimitiveTransfer`;
  existing finite-dimensional trace continuity bounds the scalar contraction.
- **Notes:** The unital-power contraction had three private proof copies, in
  this file, `UnclePinnedTrialNorm.lean` and `UncleTrialOverlap.lean`. It is
  promoted to `MPSTensor.norm_mapLM_pow_apply_le_of_mapLM_one` in
  `UncleTrialTransferNorm.lean`, which iterates QICLean's
  `IsKrausCP.norm_apply_le_of_map_one_eq_one`; all three consumers use it.
  The stationary-density rank-one projection `X ↦ Tr(ρX) • 1` is likewise
  promoted: `uncleDensityFunctional` and `uncleDensityProjection` are public in
  `UnclePrimitiveTransfer.lean` and reused by `UncleNormFactorization.lean` and
  `UncleGroundGram.lean` instead of inline rebuilds (#10487).

### Unit matrices as exact gauges — promoted Mathlib construction (2026-10-29)

- **Pattern:** convert an actual matrix unitary into the matrix-ring unit
  used by a tensor gauge equivalence, with its adjoint as inverse.
- **Abstraction:** Mathlib's `Unitary.toUnits`; no determinant witness or
  nonsingular-matrix inverse proof is necessary.
- **Occurrences:** the phase-gauge and exact rephased-gauge conclusions in
  `MPS/FundamentalTheorem/FixedLength/QuadraticReconstructionConverse.lean`.
- **Decision:** reuse the existing unitary-to-unit construction directly;
  no project-specific conversion structure or tactic is introduced.

### Physical cut-basis changes — reused Mathlib (2026-10-29)

- **Seen:** `MPS/FundamentalTheorem/FixedLength/PeriodicCutBasisCoordinates.lean` and
  `QuadraticPhysicalCutWindow.lean`.
- **Pattern:** transport an actual cut basis along a configuration equivalence,
  then multiply matrices of physical slicing and identity maps in successive bases.
- **Reuse:** `LinearEquiv.ofSubmodules`, `Module.Basis.map`,
  `LinearMap.toMatrix_comp` and `LinearMap.toMatrix_id` give the physical
  coordinate change and both quadratic-system gauge equations directly.
- **Decision:** use these existing mathematical identities rather than expanding
  virtual matrix entries or introducing a parallel window-gauge predicate.

### Left inverses of independent physical cut factors — candidate (2026-10-29)

- **Seen:** `CanonicalForm/InjectivePeriodicCuts.lean` and the independent
  `Preparation/OBCRectangularCutMaps.lean` draft.
- **Pattern:** injective `mulVecLin` gives a linear left inverse;
  `LinearMap.toMatrix'_comp` transports its composition identity to matrices.
- **Decision:** two matrix-specific occurrences. If another independent caller
  needs this conversion, promote the rectangular matrix fact in QICLean and
  consume its published dependency revision rather than duplicating a new
  channel-independent matrix API in TNLean.

### Adjacent physical cut Gram identities — promoted helpers (2026-10-29)

- **Pattern:** reindex a physical configuration sum by restriction and the
  letter at one cut site, then apply the actual adjacent-factor recursion.
- **Occurrences:** both density and suffix-Gram recurrences in
  `MPS/CanonicalForm/OpenBoundary/OBCCanonicalRecurrences.lean`, and the two endpoint Gram
  identifications in `OBCCanonicalEndpoints.lean`.
- **Abstraction:** the explicit `extendCutPrefixEquiv`, `extendCutSuffixEquiv`,
  `initialCutSuffixEquiv`, and `finalCutPrefixEquiv` in
  `OBCCanonicalConfigurations.lean` centralize the configuration geometry.
- **Decision:** the existing `Equiv.sum_comp` suffices after these mathematical
  bijections; no tactic or parallel sum API is needed.

### Rectangular cut comparison by actual physical prefix factors — promoted helper (2026-10-29)

- **Pattern:** lift each physical cut-basis vector through the original prefix,
  choose a left inverse of the minimal prefix, and use actual adjacent-prefix
  recurrences to derive local rectangular maps with a one-sided inverse.
- **Abstraction:** `OBCChainTensor.exists_rectangular_maps_to_cutBasis` in
  `MPS/CanonicalForm/OpenBoundary/OBCPrefixFactors.lean`; the simultaneous canonical
  freedom theorem uses this helper without repeating the cut comparison.
- **Decision:** a matrix-factor comparison lemma suffices; the common-bound
  padding remains only in the actual boundary contractions, not in the
  rectangular local formula.

### Prescribed minimal OBC prefix factors — promoted physical-basis helper (2026-10-29)

- **Pattern:** derive independence and physical column-space equality of an
  actual original prefix factor from the prefix-suffix factorization and
  equality of physical rank and bond dimension.
- **Abstraction:** `OBCChainTensor.physicalPrefixBasis` and
  `toMatrix_cutSlice_physicalPrefixBasis` in `Preparation/OBCMinimalPrefixBasis.lean`.
- **Caller:** `CanonicalForm/QuadraticPrescribedOBCWindow.lean` derives minimality
  from C1 and the source bond bound, then identifies the original supplied
  window by the shared basis/slicing helper.
- **Decision:** no new gauge predicate or repeated matrix-entry comparison;
  use the actual physical prefix recursion and existing finite-rank lemmas.

### Normalization after actual cut-basis comparison — promoted helper (2026-10-29)

- **Pattern:** construct both comparison matrices as identity-map matrices
  between the physical cut bases and virtual cut bases, then normalize the
  tensor by scalar powers and an amplified virtual gauge.
- **Abstraction:** `exists_physicalCutWindow_gauges` in
  `CanonicalForm/QuadraticPhysicalCutWindow.lean` is shared by the canonical
  weight construction and `QuadraticPerronNormalization.lean`.
- **Decision:** compare the actual physical bases once, before normalization;
  no duplicate window-comparison proof or parallel solution predicate.

### Reciprocal powers at adjacent window cuts — reused Mathlib (2026-10-29)

- **Seen:** `CanonicalForm/QuadraticSolutionRephasing.lean`,
  `QuadraticPhysicalCutWindow.lean` and the Perron-normalization child.
- **Pattern:** cancel the common powers in a product with exponents n and n+1.
- **Reuse:** `pow_succ`, `inv_pow`, `inv_mul_cancel_left₀` and
  `mul_inv_cancel_left₀` give the identity directly from `pow_ne_zero`.
- **Decision:** use the existing group-with-zero cancellation lemmas at all
  three sites rather than copying a power-distribution proof or adding a tactic.

### Adjacent-cut Gram recurrences — promoted shared physical identities (2026-10-29)

- **Pattern:** use the physical prefix/suffix extension bijections to pass
  between a Gram sum and the sum over one additional physical letter.
- **Abstraction:** `prefixGram_eq_sum_of_extendCutPrefix` and
  `suffixGram_eq_sum_of_extendCutSuffix` in
  `MPS/CanonicalForm/OpenBoundary/OBCCanonicalConfigurations.lean`.
- **Occurrences:** both recurrences for constructed canonical cut factors in
  `OBCCanonicalRecurrences.lean`, and both recurrences for the original
  supplied OBC factors in `OBCCanonicalPhysicalRanks.lean`.
- **Decision:** the physical cut identities are shared; callers supply their
  actual adjacent-factor recurrence instead of copying the double-sum proof.

### Prefix reconstruction by canonical adjoints — candidate (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/OpenBoundary/VaryingOBCIntersection.lean` and
  `MPS/ParentHamiltonian/OpenBoundary/VaryingOBCReconstruction.lean`.
- **Pattern:** Match overlapping trace sections using the middle-site spanning
  condition, then sum against the adjoint first family to construct the enlarged
  boundary. The first family may be an actual multi-site prefix.
- **Reuse:** The full-chain induction calls
  `Matrix.obc_three_site_reconstruction_of_pair_sections`; the actual-prefix
  normalization calls `Matrix.obc_block_row_isometry`.
- **Decision:** Existing mathematical lemmas handle the induction; no inverse
  supplier, square padding, or additional tactic is introduced.

### Positive coordinate compressions and local kernels — candidate (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/OpenBoundary/VaryingOBCProjectorKernel.lean`.
- **Pattern:** Apply the existing positive-sum kernel theorem to actual operators
  R† P R, move R† through the inner product, and use positive quadratic-zero
  to identify the kernel with P R ψ = 0.
- **Reuse:** `WeightedPositiveKernel.apply_sum_eq_zero_iff`,
  `LinearMap.adjoint_inner_left`, and
  `LinearMap.IsPositive.apply_eq_zero_of_re_inner_eq_zero` already provide the
  general analytic steps; the local proof only supplies the actual restrictions.
- **Notes:** No new positivity or chain predicate is introduced. Further direct
  occurrences may justify one generic compression-kernel equivalence in QICLean.

### Extending finite-word coefficients to lists — candidate (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/OpenBoundary/VaryingOBCParentUniqueness.lean`.
- **Pattern:** Use `Function.extend List.ofFn` and
  `List.ofFn_injective.extend_apply` to apply a list-section reconstruction
  theorem to an actual finite-chain vector, without assuming an auxiliary
  coefficient extension.
- **Decision:** The existing function-extension API supplies the extension;
  no new coefficient predicate or compatibility witness is introduced.

### Pairwise physical transport with outside coordinates — promoted (2026-10-29)

- **Seen:** `ParentHamiltonian/PhysicalAlphabetLocalTerms.lean`.
- **Pattern:** At an embedded outside coordinate, identify the active vector
  with the embedding of the original active vector; outside the image it is
  zero. Apply the already-derived active operator intertwining pointwise.
- **Reuse:** The operator is the canonical `rightFiberwiseMap` from
  `ParentHamiltonian/Martingale/SpectatorMaps.lean`; physical extension is the
  shared Euclidean isometry. No new tensor-product operator model is defined.
- **Abstraction:** `ContinuousLinearMap.rightFiberwiseMap_extendByZero` in
  `ParentHamiltonian/Martingale/SpectatorPhysicalEmbedding.lean` is the shared
  generic transport theorem. The parent caller derives its active intertwining
  from actual rectangular boundary ranges; the physical-sector caller derives
  it from its actual orthogonal sector subspaces. No copied fiber proof remains.

### Dependent pair coordinates under physical embeddings — candidate (2026-10-29)

- **Seen:** `ParentHamiltonian/DependentPairCoordinates.lean` and
  `ParentHamiltonian/VaryingPhysicalParentHamiltonian.lean`.
- **Pattern:** Split a dependent physical product twice using `Equiv.piSplitAt`,
  prove the coordinate diagram by reflexivity, and lift it to Euclidean
  extension by zero by separating image and outside-image coordinates.
- **Abstraction:** `pairConfigurationReindex_extendByZero` removes the complete
  coordinate proof from the actual local-term and full-Hamiltonian transport.
- **Notes:** The outside coordinates are the original dependent site spaces.
  No equal-size physical assumption or new chain structure is introduced.

### Actual local projection kernels give physical boundary sections — candidate (2026-10-29)

- **Seen:** `ParentHamiltonian/VaryingOBCProjectorKernel.lean` and
  `ParentHamiltonian/VaryingPhysicalKernelSupport.lean`.
- **Pattern:** Apply the existing fiberwise kernel theorem, identify the
  complementary projection kernel with the actual trace range, and extract
  the rectangular boundary matrix by range membership.
- **Abstraction:** `physicalPairParentTerm_apply_eq_zero_iff_boundary` is the
  actual dependent-site section theorem. Added-letter support and uniform
  parent comparison both consume it, without copied projection arguments.
- **Notes:** Mathlib's projection-zero and double-orthogonal identities supply
  the generic projection step; no new subspace or positivity predicate.

### Recovering an actual varying-physical state line — reuse (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/OpenBoundary/VaryingPhysicalParentUniqueness.lean`.
- **Pattern:** Transfer the actual canonical state and kernel through physical
  extension, while deriving state-image membership from the actual parent.
- **Reuse:** The private `extend_varyingPhysicalScalarState` identity is shared
  by normalization and kernel uniqueness. The proof uses the existing support
  extraction, actual Hamiltonian intertwining, uniform kernel comparison and
  full-chain reconstruction rather than copying their coordinate proofs.
- **Decision:** Existing mathematical transport lemmas suffice; no new chain
  record, product recursion, predicate family or tactic is introduced.

### Virtual class of an injective periodic ray — promoted helper (2026-10-29)

- **Seen:** `MPS/Symmetry/PeriodicRay/PositiveRayVirtualCohomology.lean`,
  `ExactGroundPathEndpointClass.lean`, and `ExactMPSPhaseCohomologyObstruction.lean`.
- **Pattern:** Comparing endpoint actions first identifies the injective bond dimension,
  then reconstructs a scalar bond gauge from the existing two- and three-ring trace data.
- **Abstraction:** `bondDimension_eq_of_samePositiveMpvRay` and
  `cohomologousTo_of_samePositiveMpvRay_character_covariance` retain this comparison once.
  Physical character compatibility is derived by the existing `gauge_phase_unique` theorem.
- **Reuse:** The endpoint and independent phase theorems call these mathematical helpers;
  they do not repeat finite-trace reconstruction or a virtual-gauge uniqueness proof.
- **Validation:** Source-written only; hosted Lean checking remains pending.

### Euclidean matrix action bounds — promoted upstream reuse (2026-10-29)

- **Pattern:** Bound a matrix acting on a Euclidean vector by the product
  of its operator norm and the vector norm.
- **Canonical API:** Mathlib `Matrix.l2_opNorm_mulVec`, already imported by
  the matrix operator-norm interface; its action is definitionally the
  same as `Matrix.toEuclideanCLM`.
- **Refactored occurrences:** `Lattice/ObservableCentering.lean`,
  `Lattice/GaussianGroundFrequencySeparation.lean`, and
  `Lattice/GaussianConnectedCorrelation.lean` now invoke the existing theorem
  directly instead of repeating the norm-identification and `le_opNorm` proof.
- **Related API:** QICLean's `Entropy.norm_toEuclideanLin_le` gives the same
  bound, but its entropy import is unnecessary for these matrix-only modules.

### Specializing a nonnegative Gaussian variance — candidate (2026-10-29)

- **Seen:** `Lattice/GaussianFilteredCommutatorSeries.lean`, the exponential
  identity and its norm-convergent series specialization.
- **Pattern:** Identify the actual filter variance `(q/ΔE²).toNNReal` with
  the source's nonnegative real variance, then transport that equality
  through the real-to-complex coercion once before applying the existing
  QICLean theorem.
- **Reuse:** `Real.coe_toNNReal`, `div_nonneg` and `congrArg` supply the
  whole argument; no Gaussian integration or exponential proof is copied.
- **Decision:** Two short occurrences in one file; no custom tactic or
  new variance definition is needed.

### Intrinsic blocked traces from a product-tensor diagonal — candidate (2026-10-29)

- **Pattern:** Expand `normalizedDiagonal (mulTensor U U)` powers with the
  existing normalized-diagonal word formula and `evalWord_mulTensor`, then
  contract each Kronecker summand with the existing QIC swap-trace identity.
- **Seen:** `MPS/MPU/Symmetry/TimeReversal/TimeReversalTwistedTransfer.lean`.
- **Reuse:** `normalizedDiagonal_pow_eq_sum_evalWord`, `evalWord_mulTensor`,
  `Matrix.trace_swapMatrix_mul_kronecker`, the existing
  `Matrix.swapMatrix_mul_kronecker`, and the existing physical-word
  decoding equivalence. No new tensor-product expansion induction is copied.
- **Decision:** The resulting actual twisted-transfer power identity is a
  mathematical lemma, shared by the exchange-commutation and blocked-trace
  proofs. No custom tactic or new source predicate is needed.

### Commuting weights on stabilized trace powers — candidate (2026-10-29)

- **Pattern:** Factor a positive power minus its stabilized projector as
  `E^k * (1 - P)`. Idempotence of the complement and eventual stabilization
  make it nilpotent. A commuting weight preserves nilpotence, hence gives
  zero trace for that difference.
- **Defined in:** `Algebra/StabilizedWeightedTrace.lean`, using the existing
  QIC `Matrix.StabilizedRankOneData`, Mathlib complementary idempotents,
  `Commute.isNilpotent_mul_left`, and nilpotent matrix traces.
- **Decision:** Reuse the existing stabilized-data structure; no new spectral
  predicate or source witness is introduced. The new result eliminates
  transient terms in commuting weighted traces rather than reproving
  stabilization or the existing unweighted nilpotent trace theorem.

### Coordinate transport of a rectangular conjugation (2026-10-29)

- **Seen:** `QICLean/Algebra/MatrixAlgebra/MatrixStarEquivSpatial.lean`.
- **Pattern:** A square unitary becomes a rectangular unitary by reindexing its columns;
  conjugation then transports the input matrix along the same coordinate equivalence.
- **Reuse:** `Matrix.reindexLinearEquiv_mul` receives all three equivalences explicitly,
  and `Matrix.conjTranspose_reindex` transports the adjoint. The existing QICLean
  Skolem–Noether theorem supplies the square implementer. No entrywise double sum
  or duplicate Skolem–Noether argument is introduced.

### Adjacent-cut Gram recurrences — promoted shared physical identities (2026-10-29)

- **Pattern:** use the physical prefix/suffix extension bijections to pass
  between a Gram sum and the sum over one additional physical letter.
- **Abstraction:** `prefixGram_eq_sum_of_extendCutPrefix` and
  `suffixGram_eq_sum_of_extendCutSuffix` in
  `MPS/CanonicalForm/OpenBoundary/OBCCanonicalConfigurations.lean`.
- **Occurrences:** both recurrences for constructed canonical cut factors in
  `OBCCanonicalRecurrences.lean`.
- **Decision:** the physical cut identities are shared; callers supply their
  actual adjacent-factor recurrence instead of copying the double-sum proof.

### Positive-length index equality — candidate (2026-10-29)

- **Seen:** The classical and quantum index equalities in
  `MPS/Transfer/Primitivity/Stochastic.lean` identify the positive-length
  admissible sets, discard length zero, and apply `congrArg sInf`.
- **Reuse:** Fixed-length equivalences remain in QICLean; use set extensionality
  for the tensor indices. Two occurrences in one file do not warrant a tactic.
### Signed unitary transfer comparisons and weighted traces — candidate (2026-10-29)

- **Pattern:** Express an actual transfer as `η • A E`, where `A` is an
  existing unitary conjugation automorphism and `η² = 1`. Pull back the
  commuting weight by `A.symm`, use `map_pow` and conjugation-invariance of
  matrix trace, then apply the stabilized weighted-trace lemma.
- **Seen:** `MPS/MPU/Symmetry/TimeReversal/CanonicalTwistedTransfer.lean`.
- **Reuse:** Mathlib `Unitary.conjStarAlgAut`, QIC actual normalized-transfer
  stabilization (including its bond-one case), and
  `Matrix.StabilizedRankOneData.trace_mul_pow_eq_of_commute`.
- **Decision:** The generic signed comparison is private to this proof; no
  new spectral predicate or supplied similarity premise is added to the
  source-facing canonical statements. The derived scalar constant remains
  explicit, avoiding an unjustified normalization to one.

### Intrinsic trace transport through actual periodic families — promoted (2026-10-29)

- **Pattern:** The intrinsic trace is a fixed swap-contracted expression in
  the length-two physical matrix. Equality of actual blocked periodic
  operators therefore transports it without a bond-space gauge.
- **Defined in:** `MPS/MPU/Symmetry/TimeReversal/TimeReversalSignIntrinsic.lean`,
  `intrinsicTimeReversalSign_eq_of_mpo_two_eq`; extracted from the existing
  supplied-standard-form independence proof, which now calls it.
- **Second consumer:** `MPS/MPU/Symmetry/TimeReversal/IntrinsicBlockingParity.lean` first uses the
  existing exact blocked-MPO reindexing to transport every positive blocked
  trace, then removes the canonical input assumption from intrinsic parity
  using the existing reduced representative.
- **Decision:** Promote the existing physical-matrix argument, preserving
  positive-length scope and avoiding source-factor transport across bonds.

### Raw cut reconstruction of a two-letter standard form — promoted (2026-10-29)

- **Pattern:** Expand one tensor letter through its second cut, the next
  through its first cut, and contract their common virtual index to the
  ordered product of the two right factors.
- **Defined in:** `MPS/Operator/Unitary/StandardForm.lean`,
  `mul_apply_eq_sum_of_sourceCut_factorizations`.
- **Refactored consumer:** The old normalized `SourceFactors` contraction
  calls the raw theorem, so the finite-sum proof stays at its original owner.
- **Second consumer:** `MPS/MPU/StandardForm/SuppliedTwoBlockStandardForm.lean` uses the
  existing actual cuts of any supplied square standard form to construct
  its literal paper two-block gates and open standard-form data.
- **Decision:** No normalized source record is introduced merely to access
  an algebraic contraction which does not use its normalization fields.

### A common ground vector from disjoint supported spectra (2026-10-29)

- **Seen:** the supported ground-space module (now in QICLean) and AKLV regional normalization.
- **Pattern:** Produce regional ground cutoffs by real functional calculus, factor
  their product trace on disjoint supports, and extract a nonzero common ground column.
- **Reuse:** Promoted the existing Hastings functional-calculus support theorem to
  `QuantumCircuit.cfc_mem_supportedOperators`, now QICLean's
  `ManyBody.cfc_mem_supportedOperators`; the Hastings consumer uses that owner.
  `exists_normalized_common_ground_of_disjoint` performs normalization once for the
  actual ground-energy bound consumer. The annihilator equations use three distinct
  reassociations within one file; no custom tactic is warranted.

### Exact ground preservation from positive order — existing lemma (2026-10-29)

- **Consumer:** `MPS/AreaLaw/ChebyshevAGSP/FrustrationFree/FrustrationFreeClipping.lean` derives exact
  preservation of the original zero-energy ground vector from `0 ≤ K ≤ H`.
- **Reuse:** `Matrix.mulVec_eq_smul_of_order_sandwich` at energy zero avoids
  redoing termwise kernel arguments or functional calculus. Existing
  `orthogonal_clipped_energy_ge` at energy zero already gives the inverse-gap
  cutoff; no separate clipping-gap framework is introduced.
- **Candidate:** The final orthogonal decomposition reuses
  `re_inner_smul_add_eigenvector`, as does `CodimensionOneGap.lean`. A future
  consolidation may expose that final gap-lifting step; this bounded wrapper
  introduces no new tactic or general projector structure.

### Rank-one density under scalar multiplication — promoted (2026-10-29)

- **Pattern:** Move a scalar through both factors of a rank-one matrix and
  identify its product with its conjugate as its squared modulus.
- **Abstraction:** The existing `Matrix.vecMulVec_ofLp_smul_self` in QICLean
  `Analysis/OptimizedPureStateTraceError.lean`, now public with its original
  statement and proof. No new module or parallel helper is introduced.
- **Occurrences:** The original pure-state normalization in QICLean and
  the canonical-to-aligned ground projection in `AKLV/ClippedFilter.lean`.
  Scalars of norm one cancel by the same general identity.
- **Scouting:** The relevant Mathlib matrix and inner-product sources and the
  companion library had no equivalent public lemma. The existing private
  identity is exposed for reuse.

### Euclidean action on a Hermitian eigenbasis — promoted (2026-10-29)

- **Pattern:** Transport Mathlib's `mulVec_eigenvectorBasis` equation through
  `WithLp.ofLp` and convert real scalar multiplication to the complex field.
- **Abstraction:** `Matrix.IsHermitian.toEuclideanCLM_eigenvectorBasis` in
  `QICLean/Spectral/Eigenvalue/EuclideanEigenvectorBasis.lean`, valid over any `RCLike`
  field and any finite index type.
- **Occurrences:** The three calculations in
  `MPS/AreaLaw/Spectral/TwoBlockTruncation.lean`,
  `MPS/AreaLaw/ChebyshevAGSP/SpectralCluster.lean`, and
  `MPS/AreaLaw/ChebyshevAGSP/PhysicalRobustness.lean`.
- **Notes:** This is the existing spectral theorem in Euclidean coordinates;
  no new spectral or nonempty-index hypothesis is introduced. The underlying
  linear-map application is definitionally the same, so no parallel helper is
  needed. Each replacement was checked before the next proof was changed.

### Support of an internal-bond sum — promoted (2026-10-29)

- **Pattern:** Apply support under finite sums, then enlarge the two-site support
  of each internal bond to its enclosing interval.
- **Defined in:** The existing
  `ManyBody.BondInteraction.isSupportedOn_sum_internal_bonds` in
  QICLean's `ManyBody/Hamiltonian/Chain/ConsecutiveRegions.lean`, now public without a
  statement change.
- **Refactored occurrences:** The two new uses in
  `MPS/AreaLaw/ChebyshevAGSP/Normalization.lean` call that same lemma; the original three
  uses in that module are retained. No parallel support API or
  new tactic is introduced.

### Real spectral membership from a nonzero eigenvector — promoted (2026-10-29)

- **Pattern:** Derive that the ground energy belongs to the real spectrum before
  comparing it with an attained excited energy.
- **Seen:** Basis-expansion arguments in `AKLV/PhysicalRobustness.lean` and
  `AKLV/ClippedFilter.lean`; the logarithmic-threshold extension would have
  introduced a third copy.
- **Defined in:** QICLean `Analysis/PositiveGapUniqueness.lean`,
  `Matrix.mem_spectrum_real_of_mulVec_eq_smul`. It transports Mathlib's
  eigenvector-to-spectrum implication and needs only a nonzero eigenvector.
- **Refactored occurrences:** The common physical robustness construction uses
  this identity once. Both threshold variants and both filter variants reuse
  that construction. No Hermiticity, normalization, or gap assumption is
  added to the generic matrix identity.

### The ceiling filter scale dominates the inverse-gap logarithm — candidate (2026-10-29)

- **Pattern:** From `u = 1 + log q + log (1/g)`, `q≥2`, `0<g≤1`, `A≥1`,
  and `A*u^2/g≤s`, derive `log(1/g)≤s` by comparison with `u^2`.
- **Seen:** `MPS/AreaLaw/ChebyshevAGSP/FavorableParameters.lean`.
- **Abstraction:** If another scalar application requires it, add this
  conclusion to the shared scalar scale lemma rather than repeating the proof.
- **Notes:** This comparison absorbs the logarithmic truncation threshold
  into a norm ceiling linear in the integer window scale.

### Dimension and gap bounds from two physical spectral values — candidate (2026-10-29)

- **Pattern:** A unit ground eigenvector and an attained excited energy give
  real spectral membership, then local dimension at least two; the endpoint
  trial-vector theorem then gives a gap at most one for positive-contraction
  nearest-neighbour chains.
- **Seen:** `MPS/AreaLaw/ChebyshevAGSP/PhysicalRobustness.lean` and
  `MPS/AreaLaw/ChebyshevAGSP/ClippedFilter.lean`.
- **Abstraction:** Both applications already use the shared real-spectrum
  identity and endpoint gap theorem. If a third physical application needs
  this pair of conclusions before choosing its window, expose their combined
  consequence in QICLean's `ManyBody/Hamiltonian/Chain/GapUpperBound.lean` rather than
  repeat the argument.
- **Notes:** The favorable scale requires the conclusions before its width is
  selected. This argument is specific to a rank-one ground-space gap; the
  degenerate case does not have the same endpoint bound.

### Squared triangle bounds through a third vector — promoted (2026-10-29)

- **Pattern:** Bound a squared vector distance by twice the sum of the two
  squared distances through an intermediate vector.
- **Seen:** The original-ground comparison in `AKLV/Initialization.lean` and
  both target comparisons in `AKLV/VariableWindowRefinement.lean`.
- **Abstraction:** Use Mathlib's `norm_sub_le_norm_sub_add_norm_sub`, square
  by `pow_le_pow_left₀`, then compose with `add_sq_le`.
- **Refactored occurrences:** All three comparisons now reuse `add_sq_le`;
  the additional hand-written squared-difference nonnegativity argument is
  removed from the initialization proof. No new generic theorem is needed.

### Coherent dependent sequences of normalized images — promoted (2026-11-04)

- **Pattern:** A successor theorem returns a normalized image of its actual
  input together with invariants whose bounds depend on the sequence index.
- **Seen:** `AKLV/ChangingTargets.lean`,
  `ViableSet/SampledSuccessiveConstruction.lean`, and
  `ViableSet/RationalSampledSuccessiveConstruction.lean`.
- **Abstraction:** `Nat.exists_dependent_sequence` in
  `QICLean/Algebra/Combinatorics/DependentSequence.lean` (QICLean dependency) chooses a sequence in indexed types,
  starting at a prescribed initial value and satisfying every supplied
  successor relation.
- **Refactored occurrences:** All three final recurrence constructions use
  this theorem. Their indexed subtype invariants and actual transition
  relations remain in their respective mathematical proofs.
- **Decision:** A theorem expresses the common dependent-choice argument;
  no new tactic is needed.

### Reciprocal square-root factors in selected polynomial degrees — candidate (2026-10-29)

- **Pattern:** For positive gap and spectral ceiling, the product
  `sqrt (W/g) * sqrt ((9*g/10)/W)` is `sqrt (9/10)`. This converts a
  ceiling degree bound into the exponent of a shrinking estimate.
- **Occurrences:** `AKLV/SequenceParameters.lean` uses a constant coefficient;
  `AKLV/OptimizedTailParameters.lean` uses the actual accuracy logarithm.
- **Reuse:** Both use Mathlib's `Real.sqrt_mul`, exact field cancellation,
  and nonnegative square-root bounds. These are two occurrences across two
  files; a third consumer should factor the shared scalar identity before
  another copy is written.

### Centered-window failure and exact cut rank — helper theorems (2026-10-29)

- **Pattern:** An accuracy-dependent window centered at a fixed cut may
  fail to fit on a finite chain.
- **Abstraction:** `aklv_centered_window_iff` retains the exact left and
  right margins, including odd widths. The failure alternative uses
  `aklv_rank_cutMatrix_le_pow_min`, which directly reuses the existing
  endpoint-rank transport theorem rather than repeating configuration counts.
- **Consumer:** `AKLV/AccuracyWindow.lean` obtains the actual same-cut
  initialized filter image when the window fits and the exact ground vector
  otherwise. No smaller replacement window or independent area law is used.

### Accuracy scales and quadratic degree costs — promoted (2026-10-29)

- **Pattern:** Bound a ceiling of a fourth root by an accuracy logarithm,
  then convert a quadratic degree bound into the linear exponent in the
  sharp AKLV rank formula.
- **Abstraction:** `aklvAccuracyIncrement_lt_log_add_one` in
  `MPS/AreaLaw/ChebyshevAGSP/OptimizedRankScale.lean` is used by both the actual-degree
  and logarithmic-rank comparisons. `aklv_rank_exponent_le_of_degree_le_square`
  in `OptimizedRankLog.lean` supplies both logarithmic base comparisons.
- **Notes:** The existing QIC homogeneous Ky Fan overlap inequality and the
  existing `norm_inv_norm_smul_sub_le_two_mul` are reused for the marginal
  tail and normalized sequential output. No new matrix overlap or
  normalization proof is introduced. The scoped tactic-pattern scan
  reported no repeated blocks at the default thresholds.

### Finite entropy cost from the actual AKLV rank product — promoted (2026-10-29)

- **Pattern:** Sum dyadic weights times a quadratic bound on the logarithm
  of the actual next rank multiplier.
- **Abstraction:** QICLean's existing `Real.sum_quadratic_div_dyadic_le` is
  exposed without changing its statement or proof. The actual product
  recurrence supplies the logarithmic ratio, so no artificial rank family
  or infinite summability proof is introduced.
- **Scout and cleanup:** The scoped scanner found a third four-line
  derivation of `1/2 ≤ log 2`. Mathlib already supplies
  `Real.log_two_gt_d9`; the new call site now applies that result directly,
  and the repeated block is not copied. The existing actual-gap helper is
  exposed and reused for the physical entropy theorem, without a second
  endpoint-unitary or dimension argument.

### Canonical transfer replacement in the actual wall contraction — candidate (2026-10-29)

- **Seen:** `MPS/ParentHamiltonian/Uncle/UncleNormFactorization.lean`, two long transfer factors.
- **Pattern:** Subtract the actual canonical projection one factor at a time;
  apply geometric pure-transfer decay, actual wall-map linear bounds, and
  positivity-preserving norm contractivity to the remaining factors.
- **Reuse:** The primitive decay is stated once in `UnclePrimitiveTransfer`;
  existing finite-dimensional trace continuity bounds the scalar contraction.
- **Notes:** The private unital-power contraction also appears in
  `UnclePinnedTrialNorm.lean`. These are two proof occurrences across two
  separately stacked branches; consolidate into a shared lemma before a third
  proof copy, without duplicating a generic channel contractivity theory.


### Pure output under an explicit product code — retired (2026-10-29)

- **Seen:** the local `hPure` facts in `Circuit/Channel/BoundedPortPureOutput.lean`
  and `Circuit/Channel/BoundedPortApproximateOutput.lean`. Both modules were
  deleted when the port chain moved to QICLean, so no occurrence remains.
- **Pattern:** identify the actual initialized pure projector with the projector
  of its encoded vector using `Matrix.mul_vecMulVec`, `Matrix.vecMulVec_mul`
  and `Matrix.star_mulVec`; normalize the target through the code isometry.
- **Decision:** two occurrences across two files are below the rule of three.
  Reuse the existing matrix identities and `Matrix.basisInclusion_isIsometry`.
  Before adding a third copy, expose the pure-initialization identity at the
  existing product-code owner. No verified parent module is refactored here.

### Rescaling an existing favorable parameter theorem — existing lemma (2026-10-29)

- **Consumer:** `MPS/AreaLaw/ChebyshevAGSP/FrustrationFree/FrustrationFreeParameters.lean` invokes the
  existing scalar parameter theorem at `g/8192`, retaining its actual ceiling,
  degree and rank budget. It does not repeat logarithmic absorption.
- **Reuse:** A positive denominator comparison and `Real.sqrt_le_sqrt` give
  monotonicity of the squared shrinking coefficient. The original ceiling
  estimates supply the inverse-gap window scale and the cost coefficients.
- **Decision:** One bounded scalar specialization is sufficient; no new
  parameter predicate, numerical solver, or proof automation is introduced.

### Converting the shortened AKLV window quotient — candidate (2026-10-29)

- **Seen:** private `shorter_window_div_le` in `AKLV/ClippedFilter.lean` and
  the same arithmetic in `AKLV/FrustrationFreeFilter.lean`.
- **Pattern:** The remainder bound for division by `s` and `s<=2(s-2)` give
  `ell/(s-2)<=2(ell/s)+1`, preserving the original central cut and a uniform
  polynomial rank exponent.
- **Decision:** Two uses across two files, below the three-occurrence
  threshold. The existing implementation is private to its separately owned
  draft; its proof bytes are preserved. Prefer a shared natural-number lemma
  when another consumer requires the same conversion.

### Identifying actual cut blocks by their bond filters — candidate (2026-10-29)

- **Seen:** three regional identities in `AKLV/FrustrationFreeFilter.lean`.
- **Pattern:** Remove the zero scalar shift, compare the actual finite bond
  filters by extensionality, and discharge the index arithmetic.
- **Decision:** Three short occurrences in one file, below the two-file
  promotion threshold. The three inequalities describe distinct adjacent
  regions; no new generic support or decomposition certificate is needed.


### Candidate: squared Chebyshev exponential coefficient (2026-10-29)

- **Seen:** `AKLV/FavorableFilter.lean` and
  `AKLV/FrustrationFreeEntropy.lean` identify the square of twice an
  exponential with the scalar squared shrinking factor.
- **Reuse:** Both use the existing `Real.exp_nat_mul`, `mul_pow`, and ring
  normalization. No new overlap, tail or entropy argument is needed.
- **Decision:** These two sites remain below the rule of three. The entropy
  development also reuses `aklv_regionEntropy_le_short_side` by exposing its
  existing proof unchanged, rather than copying that dimension argument.

### Injectivity of explicit rational complex coordinates — candidate (2026-11-04)

- **Pattern:** Apply real and imaginary coordinate projections to an equality
  of complex values, then use injectivity of the rational-to-real cast.
- **Seen:** `RationalMatrixCode.decode_injective` in
  `ViableSet/BoundarySDP/RationalMatrixCodes.lean` and
  `RationalComplexCode.decode_injective` in
  `ViableSet/BoundarySDP/RationalCodeHeights.lean`.
- **Reuse:** The scalar lemma is already used by the height theorem for
  computed rational coordinates. No further copy is needed in this argument.
- **Decision:** Two instances are recorded. If another matrix-decoding proof
  needs this argument, move the scalar injectivity lemma to the lower-level
  coordinate module and use it in the matrix proof as well.

### Six-matrix rounded-certificate transport — candidate (2026-11-04)

- **Pattern:** after replacing each of the six rounded certificate matrices by
  its defining equality, discharge the corresponding entrywise closeness
  hypothesis.  The three primary and three Gram coordinates produce the same
  eight-line proof fragment.
- **Occurrences:** three simultaneous rounding theorems in
  `MPS/AreaLaw/ViableSet/BoundaryTraceNormSDP.lean`.
- **Candidate abstraction:** a small product-membership transport lemma should
  package the six rewrites together.  Promote when the surrounding certificate
  statements have stabilized; the present repetition is confined to one file.

### Centered clipping and elementary transports — promoted (2026-11-02)

### Fixed-bandwidth residual scale — existing scalar theorem (2026-11-02)

- **Consumer:** `MPS/AreaLaw/LowEnergyAlgorithm/LowDensity/LowDensityFilterParameters.lean` chooses a
  fixed-bandwidth prefactor and error budget, then applies the existing
  generic tail field of `Real.exists_dg_scalar_parameters`.
- **Reuse:** The actual natural ceiling is shared by the physical residual
  comparison and the polynomial suppression estimate. The bandwidth
  exponential is absorbed in the scalar prefactor before the degree is
  selected. No logarithmic absorption or ceiling proof is repeated.
- **Scope:** The coefficient retains its fixed-bandwidth dependence and
  precedes every count base and width. No new tactic is needed.


### Original spectral coordinates after regional clipping — existing shared theorem (2026-11-02)

- **Seen:** the former two coupled physical cluster proofs and the
  independent-cutoff cluster proof in `MPS/AreaLaw/`.
- **Promotion:** `exists_five_region_independent_scaled_low_cluster` is the
  shared physical construction. The existing coupled scaled-cluster theorem
  specializes it at `t = ell`, preserving its complete public statement.
- **Effect:** The duplicate full cluster proof is removed. The remaining
  unscaled construction and independent scaled construction contain only
  two copies of the short original spectral-coordinate identification;
  they do not meet the three-occurrence threshold. No tactic is introduced.

### Actual low-energy filters — reuse the two target contraction (2026-11-02)

- **Seen:** Low-energy filtering needs distinct lower and upper targets,
  with no spectral gap in the intervening band.
- **Reuse:** The physical construction uses the shared independent-cutoff
  residual, the existing eigenvector-to-continuous-operator identity and
  the companion nested Chebyshev composition. A single local estimate
  bounds the ceiling budget at both shifted cutoffs. Its constants use
  the five-region ground-energy bound between zero and four.
- **Decision:** The physical family supplies its actual polynomial
  decomposition. No new approximate-projector predicate or copied
  canonical-eigenvector calculation is introduced. The same degree and
  numerical count base are retained in the suppression estimate.

### Canonical original targets — reuse the companion shift identity (2026-11-02)

- **Seen:** The physical centered matrix is presented as a regional sum,
  whereas the canonical scalar-shift statement uses the raw matrix minus
  a scalar identity.
- **Reuse:** Apply the companion centered-presentation identity, retaining
  the actual normalized ground vector and positive-semidefinite lower
  bound from the physical construction. This gives one minimum identity
  and all real cutoff identifications together.
- **Decision:** No second eigenbasis calculation or original-target
  definition is added. The actual polynomial and middle family from the
  physical construction remain unchanged.

### One regional low-energy construction — share the exact collar count (2026-11-02)

- **Seen:** The native and prescribed-interval low-energy families use the
  same physical clipping, polynomial degree and scalar suppression estimate.
- **Reuse:** A single regional theorem derives the exact decomposition on
  any target differing from the native region by at most two window lengths.
  The native statement specializes it at zero collar cost. Inward cuts
  derive the collar bound for long prescribed intervals.
- **Promotion:** Inclusion/self-closeness and error monotonicity belong to
  the companion order module. The two existing gapped short-interval proofs
  and the low-energy short branch use these shared projection facts.
- **Decision:** No duplicated matrix-eigenbasis argument, viable-subspace
  predicate or supplied partition is introduced. Configuration matrix units
  handle short regions; zero extension preserves each actual image span.

### Halving a dyadic width — candidate (2026-11-02)

- **Seen:** The companion dyadic minimum argument and the physical
  low-density minimum theorem both use `pow_succ` and the field identity
  to rewrite `v / (6 * 2^(j+1))` as `(v / (6 * 2^j)) / 2`.
- **Reuse:** Keep the ordinary power and division lemmas; a new tactic
  is unnecessary. If a third independent consumer needs a named width
  identity, promote the weakest shared scalar lemma in the companion
  library and replace these two local calculations.
- **Related promotion:** The spectral cutoff-order proof is already
  shared as `Submodule.spectralSpanLE_mono_cutoff`; the physical proof
  imports the thin companion order module instead of copying that proof.

### Accurate interval families — separate numerical estimates from physical data (2026-11-02)

- **Seen:** The dyadic original/clipped comparison budget depends only on the
  count base, width and index. Introducing the Hamiltonian and its dependent
  configuration types first made elaboration unnecessarily expensive.
- **Reuse:** Prove the two numerical residual inequalities before introducing
  physical data, then apply the single arbitrary-error buffered-target theorem.
  The companion dyadic ceiling/residual estimate supplies the accuracy decay.
- **Decision:** The three index-zero statements specialize the three accurate
  family results. Rewrite the two exact scalar identities at the hypothesis;
  do not simplify the full dependent matrix statement by expanding its local
  definitions. No new tactic or parallel family predicate is introduced.

### Original-band entropy — reuse actual images and the finite entropy estimate (2026-11-02)

- **Seen:** The gapped and buffered-band entropy arguments both require tails
  of one physical marginal, followed by the same finite-probability estimate.
- **Reuse:** The buffered-band proof fixes its constant-viable outer-band space,
  uses the actual dyadic image families and restricts the lower target by
  spectral cutoff inclusion. It applies the existing logarithmic-rank entropy
  estimate at the actual initial rank, including its harmless initial-count
  factor. The separate logarithmic dimension bound then contributes exactly
  one copy of the full-band logarithmic dimension.
- **Decision:** No entropy summation, marginal-coordinate proof or minimum
  construction is duplicated. The existing private inverse-scale improving
  error is exposed unchanged in the companion library and reused. Explicitly
  rewriting the scalar identity lambda+eta-3w=lambda+(eta-3w) before transferring
  spectral closeness avoids expanding dependent matrix coordinates during
  unification; no heartbeat limit is increased.

### Sharp low-density scales — reuse the squared-buffer threshold (2026-11-03)

- **Seen:** Low-energy window comparison needs residual proportional to the
  square of its buffer, while the existing independent-threshold lemma gives
  a residual linear in its numerical buffer.
- **Reuse:** Apply the existing lemma at g squared and accuracy delta/(6+eta).
  Adding the fixed bandwidth and rescaling the logarithmic coefficient gives
  the needed physical threshold. Reuse the existing fourth-root scale and
  squared Chebyshev accuracy calculation unchanged.
- **Decision:** No second exponential-threshold or quarter-power proof is
  introduced. The actual buffered comparison is generalized once to independent
  t and ell; both existing t=ell statements specialize it with unchanged
  signatures and share the one ceiling-budget proof.

### Dependent polynomial witnesses — retain the exact canonical identity (2026-11-03)

- **Seen:** Rebuilding a long polynomial/tensor witness proposition after
  changing centered band notation to canonical raw notation repeatedly unfolds
  concrete functional-calculus matrices and physical tensor coordinates.
- **Reuse:** Assemble the nested polynomial tuple while its matrix and isometry
  are abstract, recording the scalar cutoff difference first. Keep the actual
  centered family unchanged and return the proved canonical minimum and
  all-cutoff spectral identity before the cutoff and source-space choices.
- **Decision:** Consumers transport only the two short viability or closeness
  propositions with an explicitly typed congrArg. The polynomial witnesses are
  not unpacked and rebuilt merely to change band notation. The default heartbeat
  budget suffices; experimental diagnostics and transparency options are removed.


### Nonzero projection into a close candidate — promoted (2026-11-03)

- **Helper:** `Submodule.IsCloseTo.starProjection_ne_zero` in the companion module `QICLean/Analysis/Subspace/ViableSubspace.lean`.
- **Uses:** The common projected trial-space injectivity proof and the actual unit ground-vector projection in `MPS/AreaLaw/LowEnergyAlgorithm/Truncation/HardTruncationResidual.lean` now call the helper. The untrimmed energy-candidate argument uses the same nonzero-projection implication.
- **Decision:** State the geometric implication once, with loss below one and a nonzero target vector. No separate norm calculation or nonnegative-loss hypothesis is repeated at a call site.


### Ground data from the empty clipping subset — candidate (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/Truncation/HardTruncationResidual.lean` and QICLean's `ManyBody/Hamiltonian/DisjointRegionalGround.lean`.
- **Pattern:** The common regional minimum and centered minimum for an original positive Hamiltonian are the clipping construction at the empty subset; the residual conclusions are discarded.
- **Decision:** Reuse the existing construction. If a third independent consumer needs only the original ground data, expose that prefix as a common theorem rather than duplicating disjoint-support or minimum-energy arguments.


### Internal bond sums under subdivision — candidate (2026-11-03)

- **Seen:** QICLean's `ManyBody/Hamiltonian/Chain/ConsecutiveRegions.lean` and `MPS/AreaLaw/LowEnergyAlgorithm/Truncation/RegionalEnergyMergePhysical.lean`.
- **Pattern:** Partition an internal bond set into consecutive internal subregions and the intervening crossing bonds; inject the crossing set into the prescribed cuts to bound its cardinality.
- **Decision:** Reuse Mathlib's finite-sum and cardinality lemmas. The two-child identity currently remains local to the energy estimate; expose it if another consumer needs that exact subdivision.

### Sharp original-band MPS — share normalization and sequential projections (2026-11-03)

- **Promotion:** The normalization-distance inequality previously lived in
  MPSApproximation and was used by four different approximation arguments.
  Its unchanged proof now belongs to the companion UnitNormalizationDistance
  module. The actual regional overlap-to-mass and normalized sequential
  projection proofs are shared in NormalizedSequentialApproximation; the
  gapped and buffered-band global theorems both use them.
- **Reuse:** The interval identity for a prefix is moved unchanged to that thin
  sequential module. The two logarithmic rounding proofs also move unchanged
  to the companion LogRankRounding module. No compatibility alias or second
  normalization/projection proof is retained.
- **Candidate:** SharpRankCount and the new low-energy logarithmic estimate
  both bound the polynomial-count contribution by the sum of a cubic initial
  term and a fourth-root accuracy term. These two count calculations currently
  use ordinary monotonicity and ring identities. A third use should promote
  their scalar combination, rather than copying another calculation.
- **Decision:** Apply the existing canonical-band identities only to the two
  closeness assertions. The actual refined space is the image of the same
  initially chosen viable space. The final MPS is the one normalized sequential
  projection product, rather than independent choices at different cuts.

### Positive local dimension — separate the scalar state once (2026-11-03)

- **Reuse:** The physical low-energy entropy and approximation constructions
  remain unchanged in local dimension at least two. Their positive-dimension
  consequences split off the scalar local space using ordinary cardinality,
  cut-rank and regional entropy bounds. No second spectral, polynomial-family
  or sampling argument is introduced.
- **Decision:** Strict overlap is obtained by requesting half the accuracy
  from the existing construction and retaining the resulting exact accuracy
  logarithm. This avoids a separate constant-absorption calculation.
- **Boundary:** A zero local dimension gives no nonzero vector only on a
  positive-length chain; the empty-chain configuration space is a singleton.
  The positive-dimension statements avoid conflating these two cases.

### Distinct cut budgets — generalize the actual sequential product (2026-11-03)

- **Promotion:** The normalized sequential argument now accepts a rank for
  every cut and the sum of their actual missing marginal masses. The existing
  public uniform theorem specializes this same construction at constant rank;
  its signature is unchanged and its separate normalization proof is removed.
- **Reuse:** The lower arbitrary-projection rank and squared-error estimates
  are reused. The physical designated-cut theorem converts actual fixed-cut
  approximants to marginal masses, then applies the one normalized product.
  It does not identify independently selected approximation vectors.
- **Decision:** The designated cut receives constant-fraction accuracy and
  the other cuts share a length-dependent accuracy. The two natural rank
  factors are ordered by the same proved monotone profile before the cut and
  vector are specified. Boundary ranks use the existing exact rank-one bounds.

### Real scalar shifts of quadratic energy — promoted (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/EnergyEstimate/RegionalEnergyEstimate.lean`,
  `MPS/AreaLaw/LowEnergyAlgorithm/EnergyEstimate/SoftParentEnergy.lean`, and
  `MPS/AreaLaw/LowEnergyAlgorithm/EnergyEstimate/SoftWordEnergyEstimate.lean`.
- **Pattern:** Remove a real multiple of the identity from a regional matrix
  energy by expanding the Euclidean operator and inner product, then identify
  the diagonal inner product with the squared norm.
- **Abstraction:** `QICLean/Analysis/Order/QuadraticScalarShift.lean` owns the general
  real-or-complex operator/matrix identities and the concrete complex form
  `Matrix.re_inner_toEuclideanCLM_sub_ofReal_smul_one`. The three consumers
  use that complex form; real-to-complex normalization is proved once there.
- **Decision:** No new tactic is needed. Positivity transport and the separate
  order-difference argument continue to use the existing promoted
  `Matrix.PosSemidef.isPositive_toEuclideanCLM` and Mathlib's positive-form
  lemma. No functional-calculus or spectral calculation is duplicated.


### Actual approximate-band bases — share the finite image and squared-error estimates (2026-11-03)

- **Promotion:** An indexed-family corollary of the finite MPS-span theorem
  handles its finite image and cardinality once. The existing full-interval
  span consumer and the physical low-energy basis proof both use it. Existing
  public signatures stay unchanged and no compatibility alias is introduced.
- **Reuse:** Construct the actual map on the target orthonormal basis. The
  companion summed-squared-error estimate proves injectivity and two-sided
  subspace closeness; no Gram conditioning premise is supplied. The native
  Euclidean-to-function linear equivalence transports the same coefficient
  span, avoiding a second hand-built linear map for reading coefficients.
- **Decision:** Choose common approximation accuracy before the basis and
  vectors, with the harmless factor n+1 to include the zero inner band.
  Every vector in the actual image has the finite-span MPS bound, so taking
  its standard orthonormal basis does not need another approximation oracle.


### Candidate: midpoint induction on an interval length (2026-11-03)

- **Seen:** `BalancedIntervalTree.lean` and `BalancedIntervalMergeList.lean`.
- **Pattern:** Strong induction on the length supplies both shorter midpoint children; natural-number arithmetic proves their strict decrease.
- **Decision:** Two mathematical uses retain their different invariants. Reuse the existing recursive definition when counting its internal intervals; no new tactic or second tree structure is introduced.

## Candidate: geometry of an actual recursive interval list (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/BalancedIntervalTree.lean`.
- **Pattern:** Prove bounds by the same length induction that defines the
  existing midpoint merge list; split membership between both child lists
  and the root singleton.
- **Reuse:** `List.mem_append`, `List.mem_singleton`, and `omega` finish the
  interval arithmetic without an independent tree representation.
- **Decision:** Preserve the existing list and its midpoint subdivision.

## Candidate: sum failures only over actual recursive descendants (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/BalancedIntervalFailureProbability.lean`.
- **Pattern:** Derive endpoint coordinates from actual list membership,
  apply the shared finite-list section estimate, and use deterministic
  ancestry only after the guarded-union estimate is established.
- **Reuse:** `bounds_of_mem_balancedIntervalMergeList`,
  `Measure.pi_biUnion_list_le_of_update_sections`, the existing merge count,
  and the existing failure-ancestry inclusion.
- **Decision:** Prove the guarded-union bound once. The root estimate is an
  active corollary, and failure at other nodes may use the same union bound.

## Candidate: guarded sections with fixed actual children (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/IndependentIntervalProbability.lean`.
- **Pattern:** Use actual coordinate freshness to identify the children
  after an update, then split on their baseline property. A bad child
  makes the guarded section empty; good children reduce it to the same
  fixed-child parent failure event.
- **Reuse:** Existing `canonicalIntervalSamplingTree_update_of_length_lt`
  and `canonicalIntervalSamplingTree_update_parent`; only the guarded
  event is unfolded at the boundary.
- **Decision:** Retain the true event and fixed whole seed. No chosen
  comparison hull or basis-law equality enters the reduction.

## Candidate: joint success from actual fixed-child estimates (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree/CanonicalIntervalJointProbability.lean`.
- **Pattern:** Derive listed guarded measurability and true sections for
  the canonical tree, then combine the shared guarded-union measure bound
  with deterministic joint ancestry.
- **Reuse:** The true guarded-section lemma, the actual guarded Borel
  lemma, `Submodule.isViable_top`, and the existing union and joint-ancestry
  theorems supply the complete argument.
- **Decision:** No copied probability summation or assumed freshness/Borel
  invariant is added. The analytic fixed-child callback remains explicit.

## Candidate: literal successful roots and candidate-independent refinement (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/DegenerateGround/PhysicalDGCanonicalApproximation.lean`.
- **Pattern:** Choose one physical family, select the accuracy-dependent
  common threshold before seeds, and pass each actual successful root to
  the existing arbitrary-candidate refinement theorem.
- **Reuse:** `exists_physical_dg_automatic_same_candidate_refinement`,
  the QIC uniform polynomial-cost theorem, and native trimming-rank bounds.
- **Decision:** No second root or operation is selected. Existing Mathlib
  `norm_sum_le_of_le` and the positive-contraction norm criterion supply the
  spectral-width estimate; no repeated specialized norm-sum proof is added.
  The tree-radius comparison reuses the ceiling inequality directly.


### Same-family terminal energy attachment (2026-11-03)

A pointwise certificate on a selected family should be attached to its
retained witnesses before taking vector-wise terminal conclusions. The
canonical energy/Ritz composition reuses the existing root energy theorem
and the frozen terminal theorem directly. It transports only the ground
target and true-event membership along the equality of the prescribed
ground energy with the minimum; it does not rewrite through the nested
family tuple. This is the existing targeted dependent-transport pattern,
with no new tactic or parallel construction.

The final composition also exhibits the distinction between a local numerical
alias and the fully substituted type of an imported theorem. Only the
numerical aliases in the terminal goal are unfolded before applying the
unchanged terminal proof; the chosen targets and operator families remain
fixed. The calibrated spectral-minimum and word argument is proved separately in
`ALVV/CalibratedRootEnergy.lean`, without an arbitrary terminal proposition.
The corollary retains the resulting energy function together with the
unchanged refinement and Ritz conclusions. This separates two independent
mathematical arguments and avoids compiling both in the long corollary.

## Candidate: restricted norms under spectral-space identities (2026-11-03)

- **Seen:** The original and reverse directions in
  `MPS/AreaLaw/LowEnergyAlgorithm/SoftTruncation/SoftFamilyResiduals.lean`.
- **Pattern:** Transport a restricted operator norm across an eigenbasis
  identity or an exact energy-cutoff equality before using operator linearity.
- **Reuse:** Existing `Submodule.spectralSpanLE_eq_of_eigenbases` and scalar
  shift lemmas supply the space identities. Explicitly rewrite the target
  restriction domain before simplifying with `map_sub`.
- **Decision:** These are two occurrences in one file. No tactic or new
  general transport theorem is introduced; ordinary equality rewriting suffices.


## Candidate: a supported approximation in native interval coordinates (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/MPO/SoftGeneratedMiddleApproximation.lean`.
- **Pattern:** Restrict one actual global operator-tensor family at a fixed
  exterior configuration, retaining its closing product. Reconstruct the
  supported target by placement and bound the error first by principal
  compression, then by placement contractivity.
- **Reuse:** The actual retained-interval trace identity, the shared
  supported-operator characterization, `Matrix.l2_opNorm_principal_submatrix_le`
  and `ManyBody.norm_placeAlong_le` give the argument without a second
  coordinate calculation. Nested placements use `ManyBody.placeAlong_placeAlong`.
- **Decision:** The shared coordinate identity and principal-compression
  inequality were placed in their natural owners in separate contributions.
  The interval argument remains a private helper because it currently has
  one mathematical consumer.


### A soft Hamiltonian between two scalar bounds — existing C-star order theorem (2026-11-03)

- **Pattern:** Center three softened regional terms by their original minima,
  retain two bounded windows and crossing bonds, then convert the derived
  lower and upper order bounds into one operator-norm ceiling.
- **Reuse:** `IsSelfAdjoint.norm_le_max_of_le_of_le` gives the norm bound directly.
  The finite selected-family theorem supplies the common positive correction;
  `PosSemidef.nonneg_of_normalized_eigenvector` derives the signs of the SAME
  supplied regional energies. No new spectral norm proof is needed.
- **Decision:** Keep the matrices named in intermediate types, and rewrite only
  the numerical correction and scalar endpoint. The existing upper-cap proof
  uses direct five-case simplification. Import only the original region data,
  commuting soft-family bounds and actual soft operator cap; residual estimates
  and their spectral comparisons are not dependencies of this norm bound.

### Scalar ceilings before physical spectral-window comparisons (2026-11-03)

- **Seen:** `ALVV/SoftClusterPrecision.lean` and
  `ALVV/FiveRegionSoftUniformClusters.lean`.
- **Pattern:** Bound the actual residual threshold by one prescribed ceiling,
  then apply a numerical finite-window precision estimate at both actual
  cutoffs. Retain the selected physical data rather than reconstructing it.
- **Reuse:** QICLean's `Real.finite_window_loss_le_envelope` and
  `Real.soft_cluster_window_precision_parameters`; the existing physical
  cluster and three-bulk norm theorems; `Submodule.IsCloseTo.of_le`.
- **Decision:** The common scalar calculations are lemmas. The two closeness
  estimates use ordinary arithmetic with their respective window bounds;
  no tactic or parallel family of spectral definitions is introduced.


## Promoted: closing coefficients before weighted operator chains (2026-11-03)

- **Pattern:** Combine the same actual site tensors with changing scalar weights.
- **Reuse:** `MPOTensor.exists_traceChainOperator_common_linearCombination_varying`
  keeps fixed arbitrary input caps and coefficient matrices before all weights.
  The existing weighted-sum theorems specialize at identity caps and absorb the
  resulting cap only on a nonempty chain. `traceChainOperator_sum_smul_closing`
  records the existing trace linearity for subsequent polynomial composition.
- **Consumers:** The existing soft-truncation sum, its Hermitian construction,
  and the new uniform native soft middle use the same shared block algebra.
- **Decision:** A mathematical strengthening of the existing proof suffices;
  no new tactic or parallel tensor representation is introduced.

## Candidate: fixed-center heat atoms for every lower estimate (2026-11-03)

- **Pattern:** Choose actual heat approximants at one regional lower energy,
  then vary an estimated energy only through geometric scalar weights.
- **Use:** `ALVV/UniformSoftMiddleMPO.lean` reuses the exact finite heat
  expansion and its existing absolute coefficient bound. Hermitianization
  and native restriction are performed once per atom, before the estimate.
- **Decision:** The native-slice proof is shared unchanged in
  `NativeIntervalMPOApproximation.lean`; no coordinate proof is copied.


### Retaining a native approximation in a spectral comparison — candidate (2026-11-03)

- **Seen:** `ALVV/SoftGeneratedMiddleApproximation.lean` and
  `ALVV/PhysicalSoftMiddleCluster.lean`.
- **Pattern:** Retain the actual native tensors and their placement, use
  `Ghat = G-F2+Zphys`, and transfer the middle error to that same matrix.
- **Reuse:** The existing native constructor, elementary additive identities,
  and Mathlib's `norm_le_norm_add_norm_sub`.
- **Decision:** The exact represented-matrix identity is retained. Distinct
  approximants are not identified merely from a common norm-error bound;
  no additional tactic is needed for the two present occurrences.


## Candidate: a finite union of common operator families (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/MPO/CommonClosingPolynomialFamily.lean`.
- **Pattern:** Choose an actual physical family at each fixed interpolation
  node, flatten their dependent disjoint union, and absorb scalar node
  weights into the exterior Kronecker factors only.
- **Reuse:** Mathlib's `Fintype.sum_equiv`, `Fintype.sum_sigma`,
  `Matrix.smul_kronecker`, and finite-sum monotonicity give the enumeration,
  exact representation and count. Existing common physical families supply
  each member's unchanged open bond; no representation is reconstructed.
- **Decision:** The matrix-only degree and parameter interpolation arguments
  live in QICLean. The finite enumeration remains a private helper for this
  one actual physical construction. Placement reuses its existing linear
  maps and the shared closing-linearity theorem, rather than another
  matrix-entry calculation.

### Fixed physical matrix family and fixed-center spectral argument — candidate (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/UniformPhysicalSoftImprovingFamily.lean`,
  with the generic actual-cluster construction in QICLean.
- **Pattern:** Separate the once-chosen physical polynomial matrix family
  from the closed-cluster Chebyshev and ordered-word argument. Keep the
  matrix Kronecker equality, and use the existing canonical conjugation
  theorem rather than rewriting a long expression of isometries.
- **Decision:** Two private mathematical lemmas keep the same witnesses and
  default proof limits; no new predicate, structure or resource setting.

### Independent coordinate laws for the same interval failure bound (2026-11-03)

- **Pattern:** Sum actual guarded failure sections over the listed internal
  intervals, then use deterministic root or joint failure ancestry.
- **Reuse:** The generic pi_guardedIntervalFailure_union_le uses the existing
  finite-list product-measure estimate. List.mem_attach and Set.iUnion_subtype
  identify the listed union directly, so no separate containment argument is
  copied. Root and joint ancestry give two consequences.
- **Consumers:** The existing Haar union/root bounds and canonical joint
  bound become active special cases, retaining their signatures and actual
  operations. Finite products of repeated samples use the same generic result.
- **Decision:** No second tree, probability law or success predicate is defined.



### One collar family before exterior coefficients (2026-11-03)

- **Pattern:** Number a common physical operator family after moving the retained interval, preserving every member's bond bound and the same whole-operator decomposition.
- **Reuse:** `exists_common_collar_mpo_tensor_family` reuses `changingRegionalMiddleFamily_mpo_and_global_decomposition` and one `Fintype.equivFin` enumeration. The existing middle-first Kronecker coordinate theorem supplies the final continuous tensor identity.
- **Decision:** The original family determines the enlarged family before the whole matrix and exterior coefficients. No pointwise selection in an energy center, duplicate matrix-unit construction or new decomposition predicate is introduced. The count estimate is a separate natural-number lemma for the same calibrated parameter.

### Generalize a complete physical certificate before numerical specialization — candidate (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily/UniformPhysicalSoftCalibration.lean`.
- **Pattern:** A long unchanged spectral and word certificate is expensive
  to reconstruct after specializing scale parameters. Name its complete
  conclusion once as a local proposition-valued function, prove the
  existing physical result at abstract scales, then instantiate the
  numerical choices. Retain the original member cap and its polynomial
  inequality together.
- **Decision:** The local function introduces no global predicate or
  additional hypothesis, and keeps all original witnesses unchanged.


### Independent parent maps in the same interval recursion (2026-11-03)

- **Pattern:** Prove Borel retained projections and dependence only on no longer
  coordinates, then identify actual own-coordinate failure sections.
- **Reuse:** The existing strong induction is generalized once to arbitrary
  coordinate spaces and parent maps. The canonical Haar statements actively
  specialize it, preserving their public statements. The same generic joint
  estimate admits a finite sequence of samples at each interval coordinate.
- **Decision:** No second balanced tree or success predicate is introduced.
  Supplying the coordinate type family explicitly, and unfolding only the
  concrete operation, avoids a default-limit definitional-equality timeout.
  The parent measurability and fixed-child failure estimates remain explicit
  analytic hypotheses until the concrete physical caller discharges them.

### Exact full-space matrix product bounds — candidate (2026-11-03)

- **Seen:** the finite-length argument in `ProtocolMPSApproximation.lean` and
  the flat-spectrum branch in `PhysicalGroundReference.lean`.
- **Pattern:** Bound the cut-matrix rank by its row dimension, compare the
  number of left configurations with `q^L`, then apply the exact cut-rank
  characterization.
- **Decision:** Two occurrences. The flat-spectrum proof additionally identifies
  the whole ground-space dimension with `q^L`; no new automation is introduced.
  The reference loss and rank profiles reuse the existing scalar logarithmic
  profile and uniform-radius lemmas.

### An interval for a compressed minimum — promoted (2026-11-03)

- **Pattern:** Use a nonzero tensor trial for the compressed minimum upper bound,
  and the positive scalar shift for its lower bound.
- **Helper:** `Matrix.IsHermitian.exists_compression_min_between_of_tensor_energy`
  in QICLean `Analysis/CompressionEnergyInterval.lean`.
- **Occurrences:** `MPS/AreaLaw/LowEnergyAlgorithm/EnergyEstimate/RegionalEnergyEstimate.lean`,
  `MPS/AreaLaw/LowEnergyAlgorithm/EnergyEstimate/SoftWordEnergyEstimate.lean`, and the terminal
  soft-energy argument under construction.
- **Decision:** The common variational statement replaces the repeated pair
  of lower and upper eigenvalue arguments. The existing public physical
  statements remain unchanged.

### Child estimates and actual collar centers — candidate (2026-11-03)

- **Pattern:** Identify specified attained parent and middle minima with the
  three-piece regional minima; use adjacent-child spectral bounds to obtain
  a parent-sum estimate, then subtract the actual collar minima and two.
- **Seen:** `ALVV/SoftWordNodeEnergy.lean` and
  `ALVV/RegionalChildEnergyCenter.lean`.
- **Notes:** The new independent theorem retains the exact sum width `57/8`
  and does not select a filter or image. Both proofs reuse the existing
  minimum-uniqueness, adjacent-merge and central-energy theorems. If a third
  physical energy construction needs this argument, use the new theorem
  and refactor the old word-energy construction to share it.


### The same terminal image before a uniform interval profile (2026-11-03)

- **Pattern:** Bound the stopped terminal range, identify its actual native
  family image, then trim the standard basis of that exact image.
- **Reuse:** The QICLean stopping theorem, shared family-range identity and
  basis-independent native trim theorem supply the count. The existing
  interval trim profile and balanced induction transfer it to every seed.
- **Decision:** No product of one-round bond bounds is accumulated. An explicit
  change of the current range, followed by rewriting the subspace equality
  before its finite dimension, avoids dependent-instance rewriting. The
  actual native trim is named before substituting its basis-independent
  identity. Candidate reindexing reuses Mathlib's Continuous.matrix_reindex.

### Changing retained intervals without reducing their coordinate formulas

`CommonCollarFilterFamily` transports the equality of the Euclidean matrix
action by a typed `congrArg` on one composition of continuous linear maps.
This avoids reducing the entire canonical coordinate isometry to prove the
same operator equality. The four operator bounds use the shared QIC theorem
`invariant_subspace_bounds_conj`; the word estimate uses
`word_power_of_tensor_decomposition`. No new proof automation is introduced.

### Listed history failures on the existing interval tree — reuse (2026-11-03)

- **Pattern:** Simultaneous retained properties and local histories are reduced
  to one guarded failure union, then bounded by the existing merge-list count.
- **Reuse:** `joint_failure_subset_iUnion_guardedIntervalFailure` is applied to
  a proof-local conjunction with a history implication at long intervals.
  `Measure.pi_biUnion_list_le_of_update_sections` controls the same union.
- **Decision:** No second recursion, global predicate family or success event is
  introduced. The attached-list specialization of the product-section estimate
  also occurs in `BalancedIntervalFailureProbability.lean`; these are its two
  current interval consumers, so no additional abstraction is introduced.

### Joint stopped-history events at an interval coordinate — existing composition (2026-11-03)

- **Seen:** `CanonicalIntervalRawHistory.lean`.
- **Pattern:** Reindex the actual projection, name its product input map, and
  pull back the existing joint event. The actual tree uses measurable child
  merge projections and the evaluation of its own coordinate.
- **Reuse:** QICLean's joint original-target history theorem and
  `independentIntervalTree_update_of_length_lt` supply the analytic and
  dependence arguments. No recursive proof or basis-selection argument is
  repeated.
- **Decision:** Compose the existing mathematical results; no new tactic is needed.

### Flat spectra and full-space matrix product bounds — candidate (2026-11-03)

- **Seen:** `MPS/AreaLaw/LowEnergyAlgorithm/DegenerateGround/PhysicalGroundReference.lean` and
  `MPS/AreaLaw/LowEnergyAlgorithm/DegenerateGround/PhysicalFlatGroundRitz.lean`.
- **Pattern:** The gap alternative and absence of an excited value imply
  that every eigenvalue equals the ground energy; the full low spectral
  space is then top. Bound arbitrary cut ranks by the number of rows,
  then by the full configuration dimension.
- **Notes:** Both proofs use the existing spectral-coordinate membership
  criterion, Mathlib rank/cardinality bounds and the native cut-rank MPS
  characterization. A third use should extract a general flat spectral
  lemma in QICLean and a universal configuration-dimension MPS bound in
  TNLean, then refactor these known occurrences.

### Fixed-candidate histories on the actual resampling tree — reuse (2026-11-03)

- **Seen:** `CanonicalIntervalRawTreeProbability.lean`.
- **Pattern:** Viable children imply a viable fixed candidate; its actual
  original-target history gives the same retained parent's viability.
  Guarded history sections are empty for nonviable baseline children and
  otherwise lie in the same fixed-input history complement.
- **Reuse:** The existing adjacent-merge error addition, coordinate-dependence
  theorem, exact history section, and one-union joint-history theorem carry
  the argument. Named set equalities avoid unfolding stopped iterations
  when proving measurability of intersections.
- **Decision:** This is the actual-construction application of the existing
  product-measure result; no second induction or probability estimate is copied.

### Local coordinate definitions inside matrix-action instances

A finite regional matrix action may contain local region definitions inside
its `Fintype` and `DecidableEq` arguments. In the new natural soft-filter
corollary, a bounded comparison confirms definitional equality after
substituting those local definitions. Core `unfold` on the named local
coordinate definitions performs that substitution before converting the
matrix-action equality or an orthogonal-complement bound. This avoids
unfolding the full Euclidean matrix-action equivalence. Ordinary numerical
bounds should likewise use their specific monotonicity lemmas after a large
operator certificate is in context, rather than a general arithmetic scan.
No custom tactic or resource option is introduced.

### Exact initial range and full-exterior sampling coordinates — reuse (2026-11-03)

- **Pattern:** Express an actual candidate projection in finite coordinates,
  identify its transported range, and convert global target/reference data to
  the same regional tensor split.
- **Reuse:** `Matrix.map_range_toEuclideanLin_submatrix` followed by
  `Submodule.range_starProjection` gives the initial range exactly.
  `Entropy.isCloseTo_prodExt_region_iff_isViable` and
  `Submodule.isCloseTo_map_iff` perform all subsequent conversions.
- **Decision:** These existing mathematical identities already remove the
  coordinate calculation; no new projection-coordinate theorem, alternative
  candidate, sampled process or measurable-basis assumption is introduced.

### Energy relations restricted to one root subdivision — promoted (2026-11-03)

- **Pattern:** Extend a specified local energy relation by attained original
  minima outside the actual root subdivision, then use the existing scalar
  recursion and restrict its result to the listed parents.
- **Helper:** `TNLean.MPS.AreaLaw.ALVV.exists_root_energy_with_node_relation`
  in `MPS/AreaLaw/LowEnergyAlgorithm/EnergyEstimate/BalancedRegionalEnergy.lean`.
- **Application:** The existing word-family root assignment now invokes this
  lemma with its actual node relation and unchanged public statement.
- **Decision:** The same lemma accepts the corrected terminal-image energy
  relation and variable collars. No second recursion or realization predicate
  is needed, and no relation is required on unlisted overlapping intervals.

### Polynomial refinement of an arbitrary actual root — reuse (2026-11-03)

- **Seen:** `PhysicalSameRootPolynomialRefinement.lean`.
- **Pattern:** Retain the actual candidate in the existing automatic
  refinement theorem, and bound the coefficient of its squared count
  before choosing that candidate.
- **Reuse:** The existing scalar refinement-cost theorem is evaluated at
  numerical comparison values `Btree=1`, `s=1`, and zero first-profile
  coefficient. Its bound contains the extra factor `Dfilter^12>=1`,
  which may be discarded. No old tree or independent approximation
  subspace is used. The flat branch calls the exact same-root Ritz lemma.
- **Decision:** Existing scalar/reference/refinement results supply all
  analytic estimates. `norm_sum_le_of_le` and the positive-contraction
  norm criterion supply the spectral-width ceiling, as in the existing
  candidate-independent refinement entry. No new tactic is needed.

### Uniform soft data and an independent original reference — reuse (2026-11-03)

- **Seen:** `ALVV/PhysicalSoftSamplingData.lean`.
- **Pattern:** Choose uniform numerical constants before the volume, then keep
  one original-ground reference and a scalar sampling schedule together.
- **Reuse:** The existing soft calibration, original-ground reference profile
  and interval sampling schedule provide the three independent existence
  results. Their full conclusions are retained rather than reproved; only the
  elementary upper bound on the common radius and interval configuration count
  are added.
- **Decision:** Compose the existing theorems. No new tactic, reference
  construction, sampled tree or candidate-dimension factor is introduced.

### Identical coordinate maps and a retained filter packet

`NativeLongIntervalSoftFamily` uses the existing regional coordinate equality
on a single local proposition containing the tensor decomposition and four
operator bounds. Typed `congrArg` followed by `Eq.mp` preserves the actual
whole-chain filter and coefficients. The literal one-step image estimate
then calls `IsViable.map_of_tensor_decomposition` directly; no conversion of
length-one word indices is needed.

### One original-target history for many represented targets — candidate (2026-11-03)

- **Seen:** `CanonicalIntervalRawProbability.lean` and
  `ALVV/PhysicalSoftIntervalHistory.lean`.
- **Pattern:** Apply the fixed-input history theorem to a single improving
  target. Its literal original-ground event does not depend on that target,
  so the same event supports the pointwise conclusions for all centers.
- **Decision:** Reuse the existing probability theorem and its exact event;
  no measurable intersection over the center family is introduced. Typed local
  target comparisons avoid unfolding the represented matrix during application.

### Physical interval selection and one joint history event — reuse (2026-11-03)

- **Seen:** `CanonicalIntervalResamplingSelection.lean` and
  `ALVV/PhysicalSoftResampling.lean`.
- **Pattern:** Select one proven family per long interval, preserve its
  associated minimum and spectral data, and apply the existing joint-history
  and unconditional profile theorems to those same choices.
- **Reuse:** The physical interval-history construction and the canonical
  complete-parent event provide all analytic estimates. The new generic
  selection lemma preserves an arbitrary additional assertion; the primitive
  chain theorem discharges it by the actual physical construction. The same
  terminal image uses its shared existing definition.
- **Decision:** Separate the numerical/physical argument from the common
  interval selection argument. No second recursion, target approximation or
  repeated matrix-coordinate proof is introduced.

### Faithful stationary matrices for normal canonical blocks — candidate (2026-11-17)

- **Seen:** `MPSTensor.exists_blockTensor_normal_sectors_fixedPoints` (`hfixed`)
  in `TNLean/MPS/CanonicalForm/BNTPresentation/BlockedNormalSectors.lean`, and
  `MPSTensor.IsBNTCanonicalForm.exists_basisFixedPoint` in
  `TNLean/MPS/Preparation/BlockSum/CanonicalFixedPoint.lean` (two occurrences).
- **Pattern:** Apply `IsChannel.exists_unique_density_fixedPoint_of_irreducible`
  to the Kraus transfer map, obtaining the channel from left canonicity and
  irreducibility from the normal tensor; retain positive definiteness, trace one
  and the stationary equation.
- **Candidate status:** Below the three-occurrence promotion threshold. Record
  a possible shared mathematical lemma; no abstraction or new tactic yet.

### Eigenvalue-form gaps read from norm bounds on the kernel complement — candidate (2026-11-21)

- **Seen:** `PeriodicShortGapContinuity.lean`, `CompactNormalParentGap.lean`,
  `BlockPeriodicGroundSpaceContinuity.lean` and
  `Martingale/CompactOpenIntervalGap.lean` (compact families);
  `Martingale/CanonicalGapToInteractionGap.lean` and
  `Martingale/ResidueCoverGapCriterion.lean` (some positive gap of one
  positive semidefinite matrix); `Martingale/OpenHamiltonian.lean` and
  `PEPS/ParentHamiltonian/Region/RegionFullGroundSpace.lean` (unit gap of an
  orthogonal projection).
- **Pattern:** Prove a bound `δ ‖v‖ ≤ ‖H v‖` on the orthogonal complement of
  the kernel by the abstract operator lemma, then pass to the statement that
  every eigenvalue is `0` or at least `δ` through
  `ManyBody.forall_hasEigenvalue_iff_norm` (or to `ManyBody.IsGapped` through
  `ManyBody.isGapped_zero_iff_norm`), and compare two constants by
  `Or.imp_right` with `Complex.real_le_real`.
- **Candidate status:** The repeated steps are statements about one matrix and
  belong with `ManyBody.forall_hasEigenvalue_iff_norm` in QICLean: existence
  of a positive gap of a positive semidefinite matrix, antitonicity of the
  eigenvalue form in the gap, the compact-family gap in the eigenvalue form,
  the unit gap of an orthogonal projection, and the characterization of
  `IsGapped H 0 Δ` by a nonzero kernel and the eigenvalue form. No TNLean
  lemma is added; the call sites are replaced when those lemmas exist.
