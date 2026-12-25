# Finite-domain area law and polynomial PEPS approximation

This document records the physical models and theorem statements for the
September 24, 2026 manuscripts *A two-dimensional area law from a global
spectral gap* and *Polynomial PEPS approximation of gapped square-grid ground
states*. The source revision is
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

The mathematical statements have different scopes. The area law allows every
finite induced square-lattice domain and every finite interaction range. The
PEPS approximation concerns the original open square with site and
nearest-neighbor edge interactions. It asserts a global vector approximation,
which requires more than an entropy bound on each cut.

The definitions and proofs are independently formalized from the manuscripts. No upstream Lean
proof text is copied or adapted.

## Area-law hypotheses and quantifiers

Source: [Theorem 1.1 and Corollary 1.2](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-two-dimensional-area-law-from-a-global-spectral-gap-September-24-2026/build/sections/00-introduction.tex#L11-L85).

| Printed datum | Formal expression | Scope and interpretation |
|---|---|---|
| Fixed integer `q ≥ 1` | The first quantified parameter of `UniformAreaLaw` | Includes `q = 1`. |
| Fixed integer `R ≥ 0` | `R : ℕ`, quantified before `C` | Includes range zero. |
| Fixed `J, Δ > 0` | Explicit positivity hypotheses before `∃ C` | No dependence on the physical instance. |
| A finite `Λ ⊆ ℤ²` | `Λ : Finset (ℤ × ℤ)` | No connectedness, shape, or nonemptiness hypothesis. |
| The induced nearest-neighbor graph | `ManyBody.planeDomainGraph Λ` | Paths remain within the domain. Holes and disconnected components are allowed. |
| Site space `ℂ^q` | `StateSpace Λ q = EuclideanSpace ℂ (Site Λ → Fin q)` | Exactly `q ^ Λ.card` configuration coordinates. |
| One term per nonempty support of graph diameter at most `R` | `AdmissibleSupport Λ R` and `ManyBody.PlaneInteraction.term` | The index is a subtype of finite supports, not a family with unrestricted multiplicity. Zero terms are allowed. |
| Support on `X` | `ManyBody.supportedOperators (fun _ ↦ Fin q) X` | The QICLean site-operator algebra; local terms are placed with `ManyBody.place`. |
| `h_X = h_X*` and `‖h_X‖ ≤ J` | The hypotheses `∀ X, (h.term X).IsHermitian` and `∀ X, ‖h.term X‖ ≤ J` | The norm is the Euclidean induced operator norm. |
| `H = ∑_X h_X` | `ManyBody.LocalInteraction.hamiltonian` | The sum is Hermitian by `ManyBody.Interaction.isHermitian_hamiltonian`. |
| A unit ground vector at real energy `E₀` | `‖Ω‖ = 1` and `groundSpace h.hamiltonian E₀ = span {Ω}` | For `Δ > 0`, `ManyBody.isGapped_and_groundSpace_eq_span_iff` identifies these hypotheses with the printed eigen-equation and projector-gap inequality. |
| Unique ground vector up to phase and `H − E₀I ≥ Δ(I − |Ω⟩⟨Ω|)` | `ManyBody.IsGapped h.hamiltonian E₀ Δ` with `groundSpace h.hamiltonian E₀ = span {Ω}` | For `Δ > 0` the QICLean theorem `ManyBody.isGapped_and_groundSpace_eq_span_iff` is the equivalence with the printed inequality. No gap for a restriction is assumed. |
| Any `A ⊆ Λ` | `A : Finset (Site Λ)` after all physical data | Includes empty, full, and disconnected cuts. |
| `∂Λ A` consists of unordered crossing edges | `edgeBoundary (planeDomainGraph Λ) A : Finset (Sym2 (Site Λ))` | Each edge occurs once; empty and full cuts have empty boundary. |
| `ρ_A = Tr_(Λ∖A) |Ω⟩⟨Ω|` | `ManyBody.regionState Ω A` | Uses `Matrix.partialTraceRight` after Mathlib's configuration splitting. |
| Natural logarithms and `0 log 0 = 0` | QICLean's `vonNeumannEntropy` | No independent entropy definition is introduced. Singular marginals are permitted. |
| `∃ C`, uniformly over `Λ,H,E₀,Ω,A` | `UniformAreaLaw` | The constant precedes all physical data. Requiring `C ≥ 0` merely chooses a nonnegative bound. |

`exists_walk_length_le_iff_edist_le` identifies the support convention with
Mathlib's extended graph metric. Disconnected pairs have distance infinity;
no natural-valued distance that identifies infinity with zero is used.
`isAdmissibleSupport_zero_iff` proves that the range-zero supports have exactly
one site. Adjacent pairs have range-one support by
`isAdmissibleSupport_pair_of_adj`; its rectangular specialization transports
native nearest-neighbor supports into the induced integer domain. The zero
interaction family is defined even on an empty domain.

Ambient dilation is a separate operation on finite subsets of `ℤ²`. It is not
used to decide admissibility of a Hamiltonian support. The rectangle graph
isomorphism and `rectangleConfigurationEquiv` identify the native rectangular
coordinates with the induced integer domain; their coordinate origin is zero,
a translation of the manuscript's origin at one.

## PEPS hypotheses and quantifiers

Source: [Theorem 1.1](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/build/sections/00-introduction.tex#L20-L57).

| Printed datum | Formal expression | Scope and interpretation |
|---|---|---|
| Fixed `q ≥ 2`, `J, Δ > 0` | Parameters before `∃ C c` in `PolynomialPEPSApproximation` | Constants depend only on these parameters. |
| Every open `L × L` grid, `L ≥ 2` | `squareLatticeGraph L L` | No periodic edges or extra routing vertices. |
| One supported term per site and edge, norm at most `J` | `h : ManyBody.SquareInteraction L q` (its `term` and `mem`) with the hypothesis `∀ i, ‖h.term i‖ ≤ J` | Individual summands are not required to be Hermitian. |
| Hermitian total `H` | the hypothesis `h.hamiltonian.IsHermitian` | Refers to the sum of the site terms plus the sum of the edge terms. |
| Unique unit ground vector and full-system projector gap | `‖Ω‖ = 1`, `ManyBody.IsGapped h.hamiltonian E₀ Δ` and `ManyBody.groundSpace h.hamiltonian E₀ = span {Ω}` in `IsSquareGroundState` | Same coordinates; for `Δ > 0`, `ManyBody.isGapped_and_groundSpace_eq_span_iff` identifies these conditions with the printed operator inequality. |
| PEPS on the same grid | `A : Tensor (squareLatticeGraph L L) q` | Uses TNLean's existing edge-dependent tensor family. |
| Positive bond dimensions and `Dmax ≤ C L^c` | Both universal edge clauses of `HasPEPSApproximation` | Each original edge is bounded; dimensions need not be equal. |
| Nonzero contraction `Φ` | `pepsVector A ≠ 0` | Nonvanishing is required before normalization. |
| Normalized global vector error at most `L⁻¹`, up to phase | The existential real-phase clause of `HasPEPSApproximation` | Uses the Euclidean norm on the entire configuration space. The printed minimum over phases agrees with it (`hasPEPSApproximation_iff_iInf`). |
| `C,c > 0` chosen before `L,H,E₀,Ω` | `PolynomialPEPSApproximation` | No constant may depend on these physical data. |

The reduction to the area-law interaction model replaces each site or edge term by its Hermitian
part, which preserves the total Hamiltonian, the supports and the norm bound
(`ManyBody.RectangleInteraction.toPlaneInteraction`, `IsSquareGroundState.isRangeSquareGroundState`).
No Hermiticity of the individual PEPS summands is assumed.

## Architecture of the area-law proof

All paths are relative to `TNLean/PEPS/AreaLaw/`. The theorem is `uniformAreaLaw`
(`AreaLawTheorem.lean`), a one-line consequence of `uniformAreaLaw_closed`
(`AreaLawExplicitConstant.lean`), which names the constant. It rests on three propositions, each
a named predicate, and on one entropy inequality.

| Input | Predicate | Proof | Idea |
|---|---|---|---|
| Proposition 9.6 | `SublinearCollarBound` | `sublinearCollarBound_real` | The information between a template and the outside of a collar of width `n^(1-ε)` is at most `C n^(1-ε)`, although the boundary has length `n`. |
| Proposition 10.2 | `AmplificationBound` | `amplificationBound` | A slightly wider collar brings that information below every fixed power of `n`. |
| Proposition 11.2 | `TwoFamilyDecomposition` | `twoFamilyDecomposition` | Every region is a small residual set and two ordered families of template pieces, each piece far from the earlier pieces of its own family. |
| Lemma 11.1 | — | `OrderedTwoFamilyPartition.entropy_le_residual_add_half_sum` | For a pure state the entropies of the two families cancel, so `S(A)` is at most the residual entropy plus half the sum of the informations. |

`regionEntropy_le_of_collar_amplification_twoFamilies_at` (`BoundaryTheorem.lean`) combines them:
amplification makes the information of a piece of scale `n_i` at most `C n_i^(-100)`, and the
decomposition bounds the sum of these numbers by the boundary. The hypotheses on the state are the
one predicate `IsPlaneGroundState`; the outputs of the first two propositions for one cut are
`CollarEstimate` and `AmplifiedEstimate`.

### The sublinear collar bound

1. **A first bound on boxes** (`Polygons/SafeRectangles/InitialBoxEstimate.lean`): `boxEntropy r`
   is at most `C r^(1+e₀)` with `e₀ < 1`, by averaging the chain rule over the orders of the
   children of a box.
2. **The scan** (`Scanner/`): a random history moves the boundary through the collar one graph
   ball at a time. `Histories/` bounds the weight of the bad histories (Lemma 9.1,
   `badHistory_power_le`) and shows that on good histories every ball is sampled with a fixed
   probability (`GoodSampling`). `Statuses/` bounds the regional entropies and sizes at each
   stage. `Rounds/` transports the replicated state through one round, at the cost
   `TensorPower.ReplicaTransport.transport_finite_family_explicit`.
3. **Comparison of norms** (`CollarEntropy/NormComparisons/`, `ChargePoints/`): an upper and a
   lower estimate of the same replicated vector differ by the entropy at a selected charge minus
   its energy. The gap bounds the energy, and the scan's sampling bounds the entropy. This is the
   scanner proposition (Proposition 9.2, `scannerStatement`).
4. **The bootstrap** (`CollarEntropy/BoxExponent/`): the scanner improves the box exponent
   (`uniform_boxEntropy_improvement_explicit`), and finitely many steps from `e₀` reach
   `e_* = 2·10⁻⁶` (Proposition 9.5, `boxEntropy_le_boxError_explicit`).
5. **The final scan** (`CollarEntropy/CollarInformation/`): the scanner with this exponent gives
   `template_final_mutualInformation_of_boxEntropy_explicit`, and the template counts give the
   remaining clauses of `CollarEstimate`.

The modules of `Collar/Scales/` are scalar inequalities between the scales of these steps.

### Amplification

`Operators/RestoringOperator/` builds an operator on the collar and an ancilla that restores the
product of the two marginals, with norm the exponential of half the information
(`LatticeRestoring`). Independent Poisson clocks on the positive local constraints project it back
to the ground space; on a good realization of the clocks the truncated product is local
(`GoodRealization`), and a polar decomposition makes it a unitary supported near the collar
(`exists_supported_unitary_sub_le`). `AmplificationFromLocalApproximation.lean` proves the
amplified estimate from any local operator that approximates the ground projection on the vectors
in question. `AmplificationProof.lean` obtains this operator from the clocks and chooses the
scales; `FrustrationFreeAreaLaw.lean` obtains it from a sweep of local projections, which
suffices when the terms are positive and annihilate the ground vector.

### The two families

All of `BirthRegions/` is plane geometry; no state occurs in it.

1. **Layers** (`Layers/`): dyadic layers around the boundary, cut into tiles whose label is the
   parity of the layer. Tiles of equal label are far apart except along sparse belts between
   layers, placed by averaging over a translation.
2. **Fans and initial regions** (`Fans/`, `InitialRegions/`): each belt cell is cut into triangles
   and recoloured, so that equal labels meet only at isolated marks.
3. **Isolated stars** (`Stars/`): around every mark the regions are cones, and this is preserved
   when a square around the mark is removed and refilled (Lemmas 11.3 and 11.4,
   `isUniformRepairInduction_of_le`).
4. **Repair stages** (`RepairStages/`, `FinalRegions/`): the repair is done at all marks
   simultaneously; the side falls as `S ↦ S^ρ₀`, so it terminates, and the number of descendants
   is absorbed by the sparsity of the belts.
5. **Birth templates** (`BirthTemplates/`): a retained piece lies in the template of its birth
   region, and templates of equal label are separated by a power of their scale (Lemma 11.5,
   `repairStage_birth_templates_of_le`).

`FinalRegions/TwoFamilyAssembly.lean` counts the residual sites and assembles the partition.

## Architecture of the PEPS approximation

All paths are relative to `TNLean/PEPS/Approximation/`. The theorem is
`polynomialPEPSApproximation` (`PolynomialPEPSTheorem.lean`). The Hamiltonian enters through the
first two steps only, so the rest is stated for any family of unit vectors with these two inputs
(`hasPEPSApproximation_of_patchSupply`).

1. **Separated regions share little information** (`Information/`, `Cells/`,
   `DoubledHamiltonian/`; Proposition 3.4, `angularInformationBound`). The collar and
   amplification bounds give a constant bound for unions of boxes (`coarse_mutualInformation_le`),
   and the two-family cancellation inside a grid cell gives a power of `log s` for the cell
   (`exists_cell_conditionalMutualInformation_le_square`). The information reset
   (Lemma 3.3, `SquareResetBound`) returns the error to `L^(-p)` after each annulus.
2. **Small discs have polynomial rank** (`NestedPatches/`; Proposition 4.1,
   `adaptivePatchConstraint`). Among nested squares of radius `O(log L)`, the area law and an
   energy comparison give a sum of cylinders of polynomial dimension close to the state.
3. **Rewriting a frame costs polynomially many terms** (`PatchRewrite/`, `Frames/`, `FrameChanges/`;
   Lemmas 6.2–6.6). A frame records which party holds each site and which discs are encoded.
   Changing the frame inside a few discs is a sum of polynomially many products; changing it on a
   region that shares little information with the outside is a private isometry.
4. **The dyadic protocol** (`Guides/`, `Protocol/`; Proposition 7.1,
   `largeSizeDyadicProtocolConsequences`). Starting with one party holding all sites, the squares
   of each level hand their sites to their four children. The guides prescribe the moving
   interfaces, whose clearance from everything else grows linearly away from finitely many
   vertices; this is the separation required by step 1.
5. **Compression and routing** (`DyadicHierarchy/`, `Routing/`; Theorem 5.2 and Lemmas 8.1, 8.2).
   Each party takes part in boundedly many changes, so sampling compresses its registers to
   polynomial dimension (`dyadicOperatorNetworkAt_of_dyadicProtocolBoundsAt`). Paths in the grid of
   bounded congestion turn the party network into a PEPS
   (`hasPEPSApproximation_of_dyadicOperatorNetworkAt`).

`Exact/` represents the finitely many sizes below the threshold exactly. `Local/` is a separate
result on local marginals: its PEPS approximates all small regions, not the global vector. The
modules with prefix `Range` extend steps 1 and 2, and the theorem, to interactions of range `R`.

## Mathematical coverage

| Source label | Present status | Remaining mathematical work |
|---|---|---|
| Area-law `eq:hamiltonian` | Model defined | None. |
| Area-law `sec:prelim` | Proved: regional positivity, trace, purity and relabelling of the entropy (`ManyBody.regionEntropy`, QICLean) | None. |
| Area-law `thm:area` | Proved (`uniformAreaLaw`), with the source hypotheses `q ≥ 1`, `R ≥ 0`, `J > 0`, `Δ > 0` and no assumption on the domain | None. |
| Area-law `prop:positive` | Proved on induced lattice domains (`latticePositiveConstraints`), with anchor multiplicity bounded by `card_anchor_fiber_le` | None. |
| Area-law `prop:collar` | Proved (`sublinearCollarBound_real`) for every real `D₀ > 2R + 10` and `C_tpl ≥ 24`, the source's standing choices | None. |
| Area-law `prop:amplification` | Proved (`amplificationBound`) for every gap `Δ > 0`, with `α = p/(p+1)`, `p = 10⁶` | None. |
| Area-law `cor:rectangles` | Proved (`uniformAreaLaw_vertex_boundary_bounds`, `rectangularEntropyAreaLaw`) | None. |
| Area-law `scanner:template` | Definition `ManyBody.Template`; its area, depth-layer and dyadic-square counts are proved | None. |
| Area-law `geometry:cancellation` | Proved for a pure state on any finite tensor product, with its finite-domain lattice specialization | None. |
| Area-law `geometry:exponent-gaps` | Proved as exact arithmetic of `Exponents` | None. |
| Area-law `geometry:belt-count` | Proved, and used in `twoFamilyDecomposition` | None. |
| Area-law `geometry:total-repairs` | Proved (`RepairTotalMarkPrefixCount`, `RepairRetainedNonprimaryErrorSum`), and used in `twoFamilyDecomposition` | None. |
| Area-law `geometry:layer-distance` | Proved, and used in `twoFamilyDecomposition` | None. |
| Area-law `geometry:nonadjacent` | Proved, and used in `twoFamilyDecomposition` | None. |
| Area-law `prop:two-families` | Proved (`twoFamilyDecomposition`) for all real `D₀` and `C_tpl`, with no further hypothesis | None. |
| PEPS `prop:area-law` | Proved (`AreaLaw.squareEntropyAreaLaw`), through the Hermitian-part reduction | None. |
| PEPS `app:companion` | Each listed companion statement compared with its formal statement; see below | As in the rows for the area-law labels. |
| PEPS `thm:main` | Proved (`polynomialPEPSApproximation`), with Proposition 4.1 proved as `adaptivePatchConstraint` and Proposition 7.1 proved as `largeSizeDyadicProtocolConsequences` under the endpoint-coordinate convention ([paper-gap note](../paper-gaps/polypeps_prop71_consequences_interface.tex)); the existential phase agrees with the printed minimum (`hasPEPSApproximation_iff_iInf`) | None. |

### Appendix A companion statements

Source: [Appendix A](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Polynomial-PEPS-approximation-of-gapped-square-grid-ground-states-September-24-2026/build/sections/08-companion-interface.tex#L10-L111)
of the PEPS manuscript. The blueprint section `sec:peps_companion_inputs`
records the same comparison in mathematical prose. No formal statement adds a
hypothesis to the printed one.

| Appendix A statement | Formal statement | Status on `main` |
|---|---|---|
| Model: domain, range-`R` Hermitian terms, unit ground vector with projector gap, natural logarithms | `ManyBody.PlaneInteraction`, `ManyBody.IsGapped` with `groundSpace = span {Ω}`, `ManyBody.regionEntropy`; equivalence with the projector gap by `ManyBody.isGapped_and_groundSpace_eq_span_iff` | Definitions; equivalence proved. |
| Area-law Theorem 1.1 and Corollary 1.2 | `UniformAreaLaw`, `RectangularEntropyAreaLaw` | Proved (`uniformAreaLaw`, `rectangularEntropyAreaLaw`, `uniformAreaLaw_vertex_boundary_bounds`). |
| Proposition 2.1 at `Γ = Λ_L`, `R = 1` | `SquareEntropyAreaLaw`, `RectangularEntropyAreaLaw.squareEntropyAreaLaw`, `ManyBody.Interaction.hamiltonian_hermitianPart` | Proved (`AreaLaw.squareEntropyAreaLaw`). |
| Positive replacement (area-law Proposition 4.3) | `latticePositiveConstraints`, `card_anchor_fiber_le` | Proved; constants depend on `p, R, J, Δ` only. |
| Template (Definition 9.3) | `ManyBody.Template`, `Template.IsSeparated` (QICLean) | Definition. Polygons are read as nondegenerate ([paper-gap note](https://sirui-lu.com/QICLean/paper-gaps/oai26_nondegenerate_templates.pdf)). |
| Sublinear collar bound (Proposition 9.6) | `SublinearCollarBound`, `sublinearCollarBound_real` | Proved for every real `D₀ > 2R + 10` and `C_tpl ≥ 24`. |
| Amplification (Proposition 10.2) | `AmplificationBound`, `amplificationBound` | Proved. `L + 2r = o(n^β)` follows from the radius bound. The PEPS use with `A = Λ`, `M = 1` is `coarse_mutualInformation_le`. |
| Two-family entropy cancellation (Lemma 11.1) | `OrderedTwoFamilyPartition.entropy_le_residual_add_half_sum` | Proved. |
| Two families with separated birth templates (Proposition 11.2) | `TwoFamilyDecomposition`, `twoFamilyDecomposition` | Proved for all real `D₀` and `C_tpl`. |
| PEPS Lemma 3.2, the local adaptation to a cell | `exists_cell_conditionalMutualInformation_le_square` | Proved under the model and full-system gap alone. The integer-domain form at closed-form constants, for every range, is `cell_conditionalMutualInformation_le_closed`. |

The source-labelled area-law Theorem 1.1, Corollary 1.2, PEPS Proposition 2.1
and PEPS Theorem 1.1 carry `\leanok` marks in the blueprint.
Neither statement assumes an area law, a PEPS approximation, a subregion gap,
frustration freedom, commutativity, or translation invariance.

## Ownership

The physical lattice definitions belong to TNLean. Generic entropy, gap, fidelity and phase
results, the replica transport and the lattice Hamiltonians belong to QICLean.
