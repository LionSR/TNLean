# Quantifiers of existence statements

A theorem of the form "for every Hamiltonian there is a program that outputs its ground state at
polynomial cost" is satisfied by the program that writes down the answer. A theorem of the form
"for every length `N` there is a constant `C`" is usually trivial in finite dimension. This note
records a search of the library for statements that are weaker than they read, at commit
`9baff6f2`; line numbers refer to that commit.

## Method

A script extracted the 34747 theorems and lemmas, and marked the 21870 that a blueprint entry or a
module's "Main results" list cites; 3469 of these contain an existential quantifier. Further
scripts selected candidates by pattern, and the candidates were read by hand.

| Question | Selected | How read |
|----------|----------|----------|
| Is a program, circuit, channel or protocol chosen after the instance, with no bound on it? | 236 | all statements; the definitions of the circuit and protocol predicates |
| Is a constant chosen after the size, or after a quantity on which it should not depend? | 743 existentials over `ℝ` or `ℕ` with a size or constant in the statement, 112 nested ones, 208 over `ℕ` without an upper bound | the quantifier prefix of the great majority; the full statement where the order was in doubt |
| Can a hypothesis be satisfied? | 65 predicates used as hypotheses and not seen in a conclusion | their definitions; 7 theorems in which part of the conclusion occurs among the hypotheses |
| Does a multiple of the identity satisfy the conclusion? | existential matrices with a condition on an eigenvalue, trace or entropy | the conclusion |
| Does a default value make the conclusion true? | statements with `sInf`, `sSup`, `⨅`, `⨆` or `choose`; 77 divisions and 109 natural-number subtractions without a visible guard | the statements and the definitions involved |

The search is by pattern and by reading. It does not prove that a hypothesis has an instance, and
a defect in a statement that no pattern selects would be missed. The statements that only the
module itself uses were not read.

## Defects

The first two groups are repaired together with this note; the others are open.

### A witness not tied to the Hamiltonian (repaired)

`exists_centered_regional_energy_mpo`, `exists_efficient_low_density_agsp` and
`exists_efficient_gapped_agsp` (`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/`,
`EnergyEstimate/SoftRegionalEnergy.lean:361` and
`ImprovingFamily/RegionalImprovingMPOFamily.lean:483, 556`; arXiv:1602.08828v2, lines 1360–1457)
gave, for an estimate `ε'` of the regional energy `ε_M`, a Hermitian matrix product operator `Z`
with `‖Z‖ ≤ 144` and `|ε_M - (ε' - 10 + λ₁(Z))| < 1 / 2`. The multiple `(ε_M - ε' + 10) · 1` of the
identity has bond dimension one and satisfies all of this. The operator that the proof constructs
approximates a soft truncation of `H_M - (ε' - 10)`, and the statements now say so, through
`IsRegionalEnergyOperator`. The proofs did not need new steps.

### Witnesses chosen later than the text says (repaired)

These came from a separate comparison of blueprint entries with Lean signatures; the search above
did not select them. In each case the proof already chose the witness early enough.

- `exists_projectorFactorization_div` (`MPS/AreaLaw/ProjectorFactorization/
  ProjectorFactorization.lean:424`) says that `C₁` depends only on `R`, `J / ΔE` and `ξ'`, but gave
  `C₁` after `J` and `ΔE`. It now gives `C₁` after the ratio `s` and before `J` and `ΔE`.
- `exists_isometric_graphSemiRegularBondMap` and `exists_isometric_minimalSemiRegular_graphState`
  (`PEPS/Injectivity/SemiRegular/GraphSemiRegularEquivalence.lean:81, 122`) gave the
  representations and the physical isometry after the graph, while the blueprint says that they are
  chosen from the group. They are now chosen before the graph.
- `exists_cornerProd_contraction_of_sectorRightInverse`
  (`MPS/CanonicalForm/Periodic/Overlap/SectorContraction.lean:269`) gave the lifted right inverse
  after the letters and the inserted matrices. It is now chosen before both.

### Programs chosen after the Hamiltonian

`TNLean/MPS/AreaLaw/LowEnergyAlgorithm/QueryProgram/`:

- `exists_dgAlgorithmProgram_success_poly_cost` (`DGTreeCost.lean:88`)
- `exists_ffAlgorithmProgram_success_poly_cost` (`FFTreeCost.lean:113`)
- `exists_ldAlgorithmProgram_success_quasipoly_cost` (`LDTreeCost.lean:156`)
- `exists_ldAlgorithmProgram_source_buffer_success_quasipoly_cost` (`LDTreeCost.lean:288`)

Each has the form "for all `L`, `Φ` and `δ` there is a program", so a program that returns fixed
vectors without a query satisfies it. The conclusion should be about the program that the proof
constructs, as in `exists_theorem_one_of_valid` for arXiv:1307.5143, where `groundStateProgram` is
named. In `exists_dgAlgorithmProgram_success_poly_cost` the number `R` of sampling rounds is also
chosen after the instance and has no upper bound. With the program named, `R` should be either an
explicit function of the parameters or bounded by a polynomial in `L`.

### A refinement whose number of rounds is not bounded

`exists_physical_same_root_polynomial_refinement`
(`LowEnergyAlgorithm/DegenerateGround/PhysicalDGFilterTrimming.lean:697`; blueprint
`lem:same_root_polynomial_refinement`; arXiv:1602.08828v2, lines 1809–1817) is called a polynomial
refinement. It gives `rounds`, `xi` and `Bscale` after `L` and `Φ`, and bounds only `Bscale`. The
bound on the bond dimension is a real statement, but the number of filtering rounds and the
trimming threshold are not controlled. The conclusion should also contain

    (rounds : ℝ) ≤ C * Z ^ k ∧ 1 / xi ^ 2 ≤ C * Z ^ k

with `Z = (L + 1) (r + 1) (1 + 1 / η)` and `C`, `k` chosen before `L`. The parameters of the
existing proof satisfy this. There `1 / xi ^ 2` equals `Bscale`. With `c = γ / A`, `A ≤ L + 1` and
`ρ = η γ / (2 A + η γ)`, the number of rounds is at most `(4 / c) log (1 / ρ) + 2`, and
`log (1 / ρ) ≤ 1 / ρ = 1 + 2 A / (η γ)`.

### Several existence statements about one object

A list of theorems that each assert the existence of an object does not say that one object has all
the properties.

- `exists_minimal_faithful_generators_of_isGVBSBoundaryLimit`,
  `exists_local_support_and_density_of_isGVBSBoundaryLimit`,
  `exists_primitive_minimal_generators_of_isPure_isGVBSBoundaryLimit` and
  `exists_parent_interaction_and_gaps_of_isGVBSBoundaryLimit`
  (`MPS/ParentHamiltonian/Stationary/GVBSMinimalGenerators.lean:572, 613, 645, 680`; blueprint
  `cor:gvbs_end_to_end_discharge`) each give their own generating data. One theorem should give data
  with the first, second and fourth list of properties, and with the third when the state is pure.
- `exists_torusPlaquette_physicalMeasurement` and `exists_torusPlaquette_holonomy_cutMeasurement`
  (`PEPS/Injectivity/Flux/TorusPlaquetteFluxMeasurement.lean:181, 246`; blueprint
  `thm:peps_torus_plaquette_holonomy_measurement`) give the action on open columns and on closed cut
  matrices for separate measurements, while the blueprint speaks of one. The proof of the second
  uses the measurement of the first, so a single theorem can state both. The statements for flux
  strings are special cases of the second.

## Restrictions that the statement or its documentation already records

- **Rational coordinates of unbounded height.** `exists_rational_boundarySupportCoordinates` and
  `exists_boundarySupportCoordinateRadius` (`GroundStateAlgorithm/BoundarySDP/
  SupportCoordinates.lean:99, 142`) and the theorems built on them in `RationalOutput`,
  `SpanEncodings`, `ApproximateCertificates`, `CompressedSolutions`, `LeadingVectorPrecision` and
  `RationalSearch` give a coordinate radius `R` after the data, without a bound. The first two and
  two of the later docstrings say that a running-time statement needs a polynomial bound on `R`.
  The rational families with a polynomial height are a separate result,
  `exists_rational_sampled_successive_viable_sets_polynomial`; see
  `docs/paper-gaps/lvv13_runtime_ground_energy.tex`.
- **Constants of a finite system.** Item 5 of
  `exists_regularTwoByTwoDisorderedToFixedPoint_excitedSpectrum`
  (`PEPS/ParentHamiltonian/Reblocking/RegularTwoByTwoExcitedSpectrum.lean:696`, and `:541`) gives
  the comparison constants `κ`, `C` after the torus size. It is stated as a finite-size comparison.
  Item 4, the gap `min γ 1`, is uniform. Constants independent of the torus size would be a
  stronger theorem.
- **Comparison of parent Hamiltonians of two region families**
  (`PEPS/ParentHamiltonian/Region/RegionParentComparison.lean:56, 115, 146`). The module docstring
  says that no bound uniform in the number of sites is asserted.
- **Bounded Kraus rank of every channel root.** `PRefinementInverseRootKrausRankBound`
  (`MPS/FundamentalTheorem/Refinement/RefinableOfDivisible.lean`) isolates a step that is not proved,
  and it fails for some dimensions; `docs/paper-gaps/dccsp17_root_kraus_rank_thm41.tex` gives the
  examples.
- **A unitary that carries one unit vector to another.** `exists_unitary_regularChargePairPreparation`
  (`PEPS/Injectivity/Charge/RegularChargePairPreparation.lean:70`) holds for any two unit vectors of
  the same space. Both the docstring and the blueprint entry say that it is an auxiliary register
  statement and not the creation operation of the source.
- **Depth of a preparation circuit.** The theorems under `MPS/Preparation/` choose the circuit after
  the length and the accuracy, as their sources do. The gates act on cells of the geometry, and the
  constant in the depth bound precedes both the length and the accuracy.

## False alarms

- The approximation theorems for matrix product states and PEPS, among them
  `IsEfficientlyApproximableByMPS`, `PolynomialPEPSApproximation` and
  `RangePolynomialPEPSApproximation`, choose their constants before the length and the Hamiltonian.
- `iIndex` and `qIndex` are `0` when no length works. Upper bounds on them assume normality or
  primitivity. `qIndex_le_iIndex_of_tracePreserving` does not, and it holds as stated.
- `fixedMarginalMaxInformation` and `fixedMarginalMaxInfo` are infima of sets that could be empty or
  unbounded for a general matrix. The theorems about them assume a state, and
  `fixedMarginalMaxInformation_bounds` gives both inequalities.
- `windowEntropy` is `0` when no interval fits in the window, as its docstring says; its lower bound
  and its attainment theorem cover the other case.
- The unguarded divisions are identities, explicit parameter formulas, or upper bounds whose
  right-hand side would become smaller. None becomes a trivial inequality at zero.
- Seven theorems repeat part of the conclusion among the hypotheses. They transport a property along
  an equivalence, or the repeated text is a local definition.
