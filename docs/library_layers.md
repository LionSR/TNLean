# Library layers of TNLean

What each directory of TNLean is about, and which layer it belongs to. The rules for a new
module (imports, root files, sizes) are in [`import_structure.md`](import_structure.md); the
boundary to QICLean is in
[`many_body_circuit_architecture.md`](many_body_circuit_architecture.md). The order of the layers
and the absence of import cycles between the subdirectories of a directory are checked by
`scripts/check_import_layers.py`.

## Principles

- A layer is defined by the objects its statements mention, not by the proof that uses them.
- Imports point downward, and two directories at the same height do not import each other.
- A directory name states objects. A directory named for a theorem holds only that theorem's own
  argument: statements about the constructions of the proof, with no second use.
- A directory holds at most about forty modules at one level.
- A module of one lemma is merged into the module that defines its object, unless the lemma is one
  large decided computation, kept apart so that it compiles in parallel (the four Ising letter
  identities).
- What mentions no tensor network belongs to QICLean, with the exception of the area laws.

## The layers

```mermaid
flowchart BT
  Q["QICLean<br/>matrices, channels, sites, dynamics, Hamiltonians, circuits"]
  B["base: Algebra, QCA<br/>no tensor network"]
  N["Network<br/>contractions with link-dependent virtual alphabets, party networks, distributed contraction"]
  T["MPS/Tensor<br/>tensors, words, mpv, gauge, blocking, chains, local ground spaces"]
  R["MPS/Transfer<br/>transfer maps, primitivity, spectra, overlaps, correlations"]
  O["MPS/Operator<br/>MPO tensors, periodic operators, products, boundaries, fusion"]
  C["MPS/CanonicalForm<br/>canonical forms, BNT, periodic sectors, trace quotients"]
  F["MPS/FundamentalTheorem<br/>single and multi-block, periodic, compression, refinement"]
  H["MPS/ParentHamiltonian<br/>parent interactions, ground spaces, gaps, continuity"]
  S["MPS/Symmetry"]
  D["MPS/MPDO"]
  U["MPS/MPU"]
  P["MPS/Preparation"]
  A["MPS/AreaLaw"]
  X["MPS/RFP"]
  E["MPS/Examples"]
  G["PEPS/Graph<br/>graphs, tori, regions, walks, holonomy"]
  PT["PEPS/Tensor<br/>PEPS tensors, contraction, open regions"]
  PI["PEPS/Injectivity<br/>injective, G-injective, normal tensors and regions"]
  PF["PEPS/FundamentalTheorem<br/>gauge and uniqueness"]
  PH["PEPS/ParentHamiltonian"]
  PA["PEPS/AreaLaw"]
  PP["PEPS/Approximation"]
  PE["PEPS/Examples"]
  Q --> B --> N --> T --> R --> O --> C --> F --> H
  H --> S
  H --> D
  H --> U
  H --> P
  H --> A
  H --> X
  S --> E
  D --> E
  U --> E
  P --> E
  A --> E
  X --> E
  N --> G --> PT --> PI --> PF --> PH --> PA --> PP --> PE
  H --> PT
  E --> PE
```

| Layer | Objects of its statements | May import |
|---|---|---|
| `base` | no tensor network: matrices on finite index types, quasi-local algebras and cellular automata | QICLean, Mathlib |
| `Network` | contractions of tensors whose links carry their own finite virtual alphabets: edge-dependent networks on directed multigraphs and their cuts (`DependentBond`), party networks (`Party`), the distributed operator contraction with its labels and sample indices (`DistributedContraction`), the factor at one party from its incident labels (`IncidentFactor`), the sampled approximation and its uniform bounds (`SampledApproximation`) | base |
| `MPS/Tensor` | `MPSTensor`, words and their traces, `mpv`, gauges, physical reshapes and blocking, chains of site-dependent tensors, direct sums, reductions, the local ground spaces `G_L(A)` and parent interaction | `Network`, base |
| `MPS/Transfer` | the transfer map as a linear map: fixed points, primitivity and normality, quantum Wielandt bounds, spectra and gaps, overlaps, correlations, irreducibility | `MPS/Tensor` |
| `MPS/Operator` | `MPOTensor` and its periodic operators, products and action on MPS, boundaries, fusion and zippers, simple density-operator tensors, MPUs as operators | `MPS/Transfer` and below |
| `MPS/CanonicalForm` | canonical forms and their existence, bases of normal tensors, block separation, periodic tensors and their cyclic sectors, trace-quotient algebras, open-boundary canonical forms, canonical forms of simple MPOs and MPUs | `MPS/Operator` and below |
| `MPS/FundamentalTheorem` | equality of MPV families implies gauge equivalence: single block, sectors, arbitrary tensors, compression, operator products and groups, periodic tensors, refinement, fixed length | `MPS/CanonicalForm` and below |
| `MPS/ParentHamiltonian` | parent interactions and Hamiltonians, block ground spaces, boundary maps, gaps, continuity, deformations, uncle Hamiltonians | `MPS/FundamentalTheorem` and below |
| `MPS/Symmetry`, `MPS/MPDO`, `MPS/MPU`, `MPS/Preparation`, `MPS/AreaLaw`, `MPS/RFP` | each its own objects; none imports another | `MPS/ParentHamiltonian` and below |
| `MPS/Examples` | named models | everything in `MPS` |
| `PEPS/Graph` | finite graphs, tori, cycles, cells and plaquettes, regions and their boundaries, walks and holonomy of group labels; no tensor | `Network`, base |
| `PEPS/Tensor` | PEPS tensors on a graph, contraction, open regions, blocked regions | `PEPS/Graph`, the MPS chain up to `MPS/ParentHamiltonian` |
| `PEPS/Injectivity` | injective, G-injective, semi-regular and normal tensors, injectivity of regions, flux and charge sectors | `PEPS/Tensor` and below |
| `PEPS/FundamentalTheorem` | gauge equivalence and uniqueness on connected graphs, cycles, tori; normal tensors | `PEPS/Injectivity` and below |
| `PEPS/ParentHamiltonian` | parent Hamiltonians of injective, G-injective, semi-regular tensors, regions and reblocking | `PEPS/FundamentalTheorem` and below |
| `PEPS/AreaLaw` | the area law for gapped ground states of the square grid (no tensor network) | `PEPS/ParentHamiltonian` and below |
| `PEPS/Approximation` | the polynomial PEPS approximation of gapped square-grid ground states | `PEPS/AreaLaw` and below |
| `PEPS/Examples` | named two-dimensional models | everything in `PEPS` and `MPS/Examples` |

MPS never imports PEPS. `MPS/Operator` sits below `MPS/CanonicalForm` because the canonical-form,
fundamental-theorem, parent-Hamiltonian, symmetry and MPU layers all state results about MPO
tensors.

**The area laws.** `MPS/AreaLaw` and `PEPS/AreaLaw` mention no tensor network in their statements,
apart from the MPS approximation statements of `MPS/AreaLaw`. They stay in TNLean together with the
modules of their own arguments; the lemmas about arbitrary matrices, operators, lattices and
entropies used there belong to QICLean.

**The archive.** `TNLean/Archive` belongs to no layer: no production module imports it, and it is
excluded from the root import and from the checks. It holds three counterexamples cited in
`docs/counterexamples.md`: two on Perron--Frobenius theory and the separation counterexample
`BlockSepCounterexample`. Moving them into `Examples` is the maintainer's decision.

## Directories

### Tensors, transfer maps, operators

| Directory | Objects |
|---|---|
| `MPS/Tensor` | `MPSTensor` basics: MPV coefficients, `SameMPV`, `GaugeEquiv`, left-canonical normalization, open-boundary states, the MPV state and overlap, bond-dimension casts, the GHZ tensor |
| `MPS/Tensor/Chain` | periodic chains of site-dependent tensors (`MPSChainTensor`): evaluation, blocking, transfer products, intervals, weighted overlaps, cyclic block averages, chain fundamental theorem and translation invariance |
| `MPS/Tensor/CutGram` | gram matrices of an operator factorized through one bond at a cut: prefix and suffix Grams, affine hulls, determinant balancing, interval isometries |
| `MPS/Tensor/DirectSum` | block-diagonal tensors and their decompositions: coordinate embeddings, `toTensorFromBlocks`, block inclusions and resolutions, boundary decomposition of block sums, sector decompositions and their compression and weight comparison, gauge equivalence of direct sums (`GaugeEquiv`), invariant-subspace and irreducible block decompositions, the predicate `IsLeftCanonicalBNTPresentation` (`SectorBNT`) |
| `MPS/Tensor/Gauge` | gauge transformations: single-block fundamental theorem (`FundamentalTheorem`), agreement from a finite length (`FiniteLength`), uniqueness of gauges, TP and unital gauges, coisometric gauges, word-tuple spans and gauge transport, on-site symmetry as a gauge (`OnSiteSymmetry`) |
| `MPS/Tensor/GroundSpace` | the ground-space map `Γ_L`, local ground spaces `G_L(A)`, parent interaction and parent Hamiltonian, cyclic and contiguous windows and restrictions, intersection property, chain ground spaces, unique ground state of injective tensors and its boundary-closing argument |
| `MPS/Tensor/HalfChain` | the half-chain Schmidt spectrum of a translation-invariant ring: reduction, spectral representatives, stability independent of the physical dimension |
| `MPS/Tensor/OpenMPS` | open-boundary matrix product states: cut ranks, ranks of reduced states, fixing exterior coordinates, sequential states from marginal tails, products and product replacement |
| `MPS/Tensor/Physical` | maps on the physical index: rotation `A^i ↦ Σ Λ_ij A^j`, physical matrices (reshapes), physical embedding, independent tensor products, physical blocking and the blocked transfer map, polar decomposition of a tensor read as `ℂ^{D²} → ℂ^n` |
| `MPS/Tensor/ProductRank` | ordinary tensor rank, partial contractions of product sums and the action of translation on shortest expansions |
| `MPS/Tensor/Reduction` | rectangular reductions `(V,W)` between tensors of different bond dimension: residual letters and their nilpotency, blocking, the cross matrix, boundary-dressed uniqueness |
| `MPS/Tensor/UniformBoundary` | representations by uniform matrices and one boundary from a bounded set of short interval ranks |
| `MPS/Tensor/VaryingBond` | chains whose bond dimension varies: open-boundary chains (`OBCChainTensor`, `Matrix.zeroPad`), periodic rings with varying bonds, site-independent matrices of translation-invariant states, isometric chains and their staircase circuits, cut ranks and minimal cut representations, open MPS of bounded bond dimension and sequential truncation, bond padding of periodic tensors |
| `MPS/Tensor/Words` | word products and traces (cyclic path sums, forced bonds, split indices), trace pairing, one-sided inverses of injective tensors, virtual insertions, scaled normality, word spans and cumulative spans (`WordSpan`), linear extension `A^i ↦ B^i` |
| `MPS/Transfer` | transfer matrix, transfer insertions of physical observables, transfer map of a rescaled tensor, existence of reductions |
| `MPS/Transfer/Correlation` | connected correlations and their traceless reduction, stationary physical block densities and their overlaps, twisted transfer maps and string order, degeneracy of the entanglement spectrum |
| `MPS/Transfer/Irreducible` | irreducible tensors through their transfer maps: diagonal positive fixed points of TP irreducible tensors and of their adjoints (`DiagonalFixedPoint`), Perron gauges and scalar fixed points, fixed-point support projections, orbit-sum projections, unitary gauges between left-canonical irreducible tensors, periodic tensors (`Periodic`), periodicity removal by blocking, invariance under physical reindexing |
| `MPS/Transfer/Primitivity` | primitivity of the transfer map and normality: Kraus rank and the two Wielandt indices, the equivalences of normality, strong irreducibility and full-rank fixed points, complementary fixed-point gaps, stochastic matrices, and the quantum Wielandt bounds |
| `MPS/Transfer/RenormalizationFixedPoint` | tensors with idempotent transfer map and a physical blocking isometry, fixed-point tensors and cyclic pair states, block-isometry states on blocks of prescribed lengths |
| `MPS/Transfer/Spectrum` | mixed transfer maps and their spectral radius, transfer gaps for normal and injective tensors, MPV overlaps as traces of transfer powers and their limits, gauge-phase recovery from overlaps, proportional fundamental theorem |
| `MPS/Operator` | `MPOTensor`, periodic operators, positivity, the identity tensor |
| `MPS/Operator/Boundary` | MPOs and MPVs with an arbitrary virtual boundary: boundary transport, closedness, biorthogonal decompositions and their comparison, restrictions, block actions and fusion, finite cuts, adjoint closure for normal and block-sum families, coalgebra and weak Hopf representations by boundary operators |
| `MPS/Operator/DensityOperator` | density operators: saturation of the area law, mutual information along contiguous blocks, pure-state area law and the doubled tensor, zero correlation length, physical closures, the renormalization fixed point by trace-preserving maps, periodic representations of cyclic-invariant vectors |
| `MPS/Operator/Fusion` | complete zipper fusion families, triple reconstruction, the F-move and its inverse, zippers from boundary decompositions, MPO fusion algebras and symmetries (`MPOSymmetry`), uniqueness of zipper and action tensors, strong and weak symmetries of density operators (`DensityOperatorSymmetry`) |
| `MPS/Operator/Interaction` | one- and two-site Gibbs embeddings, symmetric gapped interaction paths, the Lieb–Robinson bound and Gaussian filtering on a finite ring |
| `MPS/Operator/Periodic` | entries of periodic operators as bond-configuration sums, bond-one operators, bond similarities, operators from word-trace identities, first-site actions, locally purifiable operators, site-dependent operator chains and their linear combinations and Hermitian parts |
| `MPS/Operator/PhysicalSector` | physical-sector factorizations of simple tensors and the argument built on them: two- and three-site closures, coarse-graining and refinement channels, coordinate transport, positive bond, product realization, rephasing, pruning; the translation-invariant commuting bond data and its eta decomposition; sitewise physical matrices |
| `MPS/Operator/PreBialgebraDual` | the dual of a fusion pre-bialgebra: its weak Hopf representation and axioms, antipode, Haar element and integrals, pair-groupoid models and counterexamples |
| `MPS/Operator/Product` | operator product (stacking), the action tensor of an MPO on an MPS, physical adjoint, physical blocking with residual sites |
| `MPS/Operator/Simple` | simple density-operator tensors: local inverse maps, local Markov structure, the Hayashi sector decomposition and its projectors, sector tensors and neighbouring operators, their positivity and recurrence, the commuting form, window placements of local operators |
| `MPS/Operator/Unitary` | matrix product unitaries: `IsMPU`, the identity MPU, simple MPUs and the double layer, source cuts, factors and gates, standard form, staircase gates, operator cut ranks |

### Canonical forms and fundamental theorems

| Directory | Objects |
|---|---|
| `MPS/CanonicalForm` | normal tensors and canonical-form data, the translation-invariant canonical form, automorphisms of products of matrix algebras, retained blocks, relabeling of the physical index |
| `MPS/CanonicalForm/BNT` | bases of normal tensors: the predicates, block separation by gauge phase, phase covers and phase classes, the trivial and collapsed sector decompositions, overlap lemmas for BNT canonical forms, equal-modulus weight layers |
| `MPS/CanonicalForm/BNTPresentation` | presentations of a tensor by a basis of normal tensors: characterization and existence of a BNT, refinement of a canonical form into BNT presentations, construction from prepared blocks, physical blocking of sector decompositions, single-sector forms and examples, representatives after blocking, prime-length normal blocks, the two F4 dual-predicate modules |
| `MPS/CanonicalForm/BlockSeparation` | separation of the blocks of a BNT by words: trace separation, block selectors, word-tuple spans, direct-sum ground spaces, per-copy horizontal data, representative spans after blocking, simultaneous and sharp blocking of a BNT |
| `MPS/CanonicalForm/Correlation` | correlations of normal tensors: zero correlation length, decaying correlations, window correlators, finite-size and finite-ring limits |
| `MPS/CanonicalForm/FixedPointApproximation` | fixed-point limit of blocked normal tensors: fixed-point pairs, approximating state, positive-part rate, second-order overlap, approximation error |
| `MPS/CanonicalForm/NormalBlocks` | irreducible, primitive and normal blocks of a tensor: invariant-projector closure, irreducible decompositions, TP gauges, normal canonical form, normality of TP-primitive blocks, Perron gauges of normal tensors, overlap dichotomy of normal tensors; canonical forms under blocking, form II, conjugation, tensor products |
| `MPS/CanonicalForm/OpenBoundary` | canonical forms of an open-boundary MPS: cut bases, endpoints, prefix factors, physical ranks, the two canonical equations |
| `MPS/CanonicalForm/Periodic` | normalization and periods of periodic blocks, periodic block decomposition, period-one normal forms |
| `MPS/CanonicalForm/Periodic/Blocking` | periodic tensors under prescribed blocking: step orbits, peripheral spectrum and fixed space after blocking, prescribed blocking, sector phases |
| `MPS/CanonicalForm/Periodic/CyclicSectors` | cyclic-sector decompositions: sector projections, compressions, corner transitions and lifts, sector irreducibility, the cyclic-sector decomposition after blocking and common blocked sector families, state-vector decomposition |
| `MPS/CanonicalForm/Periodic/Overlap` | overlaps of periodic tensors: the overlap dichotomy, its three cases, sector matches, corner contractions, global gauge, normalized self-overlap |
| `MPS/CanonicalForm/RenormalizationFixedPoint` | structure of renormalization fixed-point tensors: structural form, cross-block orthogonality, residual isometry, unit-weight direct sum |
| `MPS/CanonicalForm/SimpleMPO` | simple MPO tensors: horizontal canonical form, invariant projections, periodic-vector exclusion, stacked layers, physical supports and isometric embeddings, BNT sector projectors and closing matrices, positive rescaling, vectorized twists |
| `MPS/CanonicalForm/SimpleMPU` | matrix product unitaries: normalized transfer matrix, full-support canonical forms, transfer multiplicity and stabilization, residual algebra, three-form span, blocking to a simple MPU, group representations |
| `MPS/CanonicalForm/TraceQuotient` | trace-quotient algebras of finite-ring trace data: algebra recovery, letter coordinates, continuity, framed left ideals |
| `MPS/CanonicalForm/VerticalForm` | vertical canonical form of an MPO tensor: inserted tensors, first-site actions and their blocking, doubled-index overlap, sector traces |
| `MPS/FundamentalTheorem` | the theorem for injective tensors up to a phase, the algebra equivalence of block tensors, time-reversal and reflection indices |
| `MPS/FundamentalTheorem/Arbitrary` | the fundamental theorem for arbitrary tensors and its corollaries: distribution of blocks over several tensors, reduction pairs, completely reducible tensors, block-diagonal commutant, weighted sums, class form and class weights, gauge scalars, proportional and classical dependent-state theorems |
| `MPS/FundamentalTheorem/Compression` | multi-block compressions (reductions): data, word traces, long words, weighted form, labelled flags, irreducible and admissible blocks, splitting, projector-weighted sums, explicit gauges and exact-ring certificates for examples; uniqueness of the blocks, of flags, of split compressions and the set of all compressions |
| `MPS/FundamentalTheorem/FixedLength` | uniqueness of the translation-invariant canonical form at one ring length: cut vectors, physical cut bases, the quadratic reconstruction system |
| `MPS/FundamentalTheorem/OperatorGroup` | groups of matrix product operators: the anomaly three-cocycle and its class, absence of invariant normal states, domain walls, their strings and exchange |
| `MPS/FundamentalTheorem/OperatorProduct` | compressions of products of MPO tensors: products and actions with several blocks on every side, blocks of invertible operators, integral structure constants, the bialgebra of the letters, fusion and action tensors of group families, NIM-representations, complete zipper fusion |
| `MPS/FundamentalTheorem/Periodic` | the fundamental theorem for periodic tensors: repeated blocks, Z-gauge, proportional and equal cases, irreducible-form statements, phase classes |
| `MPS/FundamentalTheorem/PhysicalSupport` | bonds and finite-chain products on an isometric physical support, orthogonal sectors of a commuting nearest-neighbour form |
| `MPS/FundamentalTheorem/Reduction` | nilpotent remainders of composite reductions |
| `MPS/FundamentalTheorem/Refinement` | refinement and divisibility of periodic tensors (Theorem 4.1 of arXiv:1708.00029): definitions, both directions, one-site case, physical symmetry of block forms, channel roots and the cyclic-reset counterexamples |
| `MPS/FundamentalTheorem/SectorBNT` | power sums of sector weights: matching of bases of normal tensors, representatives, periodic blocks, length-dependent coefficients |
| `MPS/FundamentalTheorem/Sectors` | matching of the sectors of two BNT canonical forms: exact, strong and proportional matches, coefficient identity, matched weights, copy-weight matching, global and unitary gauges, equal-ambient form |
| `MPS/FundamentalTheorem/WordModule` | word-algebra module of a tensor, gauges as module isomorphisms, star-closed (semisimple) case, separation of simple modules, labelled flags and composition-series flags, reachable subspace, finite trace test |
| `MPS/FundamentalTheorem/Zipper` | fusion and action multiplicities from boundary decompositions, zipper uniqueness, fixed-final L matrices, complete zipper families after blocking |

### Parent Hamiltonians and fixed points

| Directory | Objects |
|---|---|
| `MPS/ParentHamiltonian` | periodic and open parent Hamiltonians: statements that use several subdirectories |
| `MPS/ParentHamiltonian/BlockGroundSpace` | local and chain ground spaces of block-diagonal (weighted direct-sum) tensors: block sums, normalization of blocks, simultaneous word spans and injectivity lengths, open and periodic ground spaces of block families, the joint boundary map and its continuity |
| `MPS/ParentHamiltonian/BlockGroundSpace/BoundaryMatrix` | boundary-matrix identities and trace decompositions of the block-diagonal intersection property (the C, D, E identities, crossing and last-cut comparisons, cut rank) |
| `MPS/ParentHamiltonian/BlockGroundSpace/Sector` | ground spaces of periodic tensors through primitive sectors: blocked and residual boundary maps, cyclic and powered primitive resolutions, sector representatives, residual boundary Gram operators |
| `MPS/ParentHamiltonian/Blocking` | interactions and states transported along physical blocking: blocked interaction matrices and windows, blocked faces and supports, gaps over residues of the chain length |
| `MPS/ParentHamiltonian/BoundaryMap` | the boundary map Gamma_L in Euclidean coordinates, interval ground spaces, Gram and mixed Gram operators and their limits, the boundary map of a tensor with primitive sectors, spectator-indexed tail and left boundary maps, blocked configuration transport, continuity of Gamma_L in the tensor |
| `MPS/ParentHamiltonian/BulkObservable` | observables far from the boundary: commutators with open Hamiltonians, compressions to ground spaces, sector decompositions, local commutator gaps |
| `MPS/ParentHamiltonian/Commuting` | nearest-neighbour commuting parent Hamiltonians: commutation conditions, three-site supports, pair lifts, the structural data of the isometry form, frame operator |
| `MPS/ParentHamiltonian/Commuting/SectorGraph` | the sector graph of a nearest-neighbour commuting parent interaction, its loops, loop tensors and their identification with normal tensors |
| `MPS/ParentHamiltonian/Continuity` | continuous tensor families: continuity of local ground projections, gaps on neighbourhoods, uniform gaps on compact families (one-site injective, normal, block, open chain) |
| `MPS/ParentHamiltonian/Deformation` | isometric and positive deformations of the joint physical map, left polar factor, covariance and on-site symmetry of deformed interactions, deformation gaps |
| `MPS/ParentHamiltonian/Gap` | gap theorems of the canonical interaction for primitive, block and canonical families (thresholds, all chain lengths, prescribed gaps), open kernels at simultaneous injectivity |
| `MPS/ParentHamiltonian/Gap/Comparison` | comparison of Hamiltonians across ranges, volumes and cyclic windows: finite-size window criteria, padding, range and interval transport, normalized primitive gauge with its gap |
| `MPS/ParentHamiltonian/Gap/Filtration` | the nested open-chain ground projections and martingale differences, conditions C1 to C3, grouped and sparse windows, spectator transport |
| `MPS/ParentHamiltonian/Interaction` | arbitrary positive interactions with a prescribed kernel: periodic and open interaction sums, comparison with the canonical projector, interaction gaps, degeneracy for block tensors, prime-length dichotomy, physical-sector kernels, original-lattice intersections |
| `MPS/ParentHamiltonian/LocalExpectation` | finite-interval expectations of a tensor: observable insertion transfer maps, local states, region and translation invariance, supports and densities, mixed insertions, supplied isometries |
| `MPS/ParentHamiltonian/OpenBoundary` | open chains with site-dependent bond and physical dimensions: the open parent Hamiltonian and its kernel, uniqueness of its ground state |
| `MPS/ParentHamiltonian/ParentInteraction` | the canonical parent projector on the Euclidean space, its cyclic translates, the periodic and open parent Hamiltonians, matrix representations, the frustration-free kernel inclusion, rescaled and shifted Hamiltonians, physical embeddings and the deformed parent interaction, comparison of an open Hamiltonian with its kernel projection, the quadratic-form gap reduction; cyclic window coordinates |
| `MPS/ParentHamiltonian/Periodic` | gaps and ground states of normalized periodic tensors and periodic families |
| `MPS/ParentHamiltonian/ProjectorDefect` | the projector defect of two overlapping interval ground spaces and its decay: one estimate for overlapping intervals, its form for tensors with primitive sectors (block sums, periodic tensors), the Fannes-Nachtergaele-Werner constants (transfer convention, limit map, weighted virtual Hilbert space, lower boundary constant), the overlap length threshold |
| `MPS/ParentHamiltonian/ProjectorDefect/DimensionConstant` | the four-dimensional weighted matrix-unit tensor and its Markov matrix, used to show that the printed coefficient of the defect bound fails |
| `MPS/ParentHamiltonian/QuasiLocalState` | quasi-local states: commutator locality, the zero-energy face of an interaction, purity and uniqueness for primitive tensors, classification for multiblock tensors, commutator gaps |
| `MPS/ParentHamiltonian/Stationary` | normalized tensors with a positive (faithful or degenerate) stationary virtual matrix: support compression, periodic presentation, finite and quasi-local gaps, ground-state faces |
| `MPS/ParentHamiltonian/Uncle` | the uncle tensor and uncle Hamiltonian: boundary words, walls, trials, Gram asymptotics, variational eigenvalues |
| `MPS/RFP` | renormalization fixed points: the limit of the flow, the isometry form, commuting nearest-neighbour parent Hamiltonians, families of several sectors, zero correlation length, phase and weight counterexamples |

### Density operators

| Directory | Objects |
|---|---|
| `MPS/MPDO/BNTSectors` | BNT sectors of a simple tensor: sector probabilities, SAL and ZCL of sectors, separating projectors, coefficient positivity, blocked channels across sectors, boundary decomposition, commuting products and GSNNCH form on the sectors |
| `MPS/MPDO/Coefficients` | BNT-label structure coefficients and trace scalars (Thm. 4.14(ii)), associativity, rescaling, length independence, diagonal matrices whose trace powers are the coefficients, multiplicities of the two-site vertical decomposition, the algebra clause attached to a tensor |
| `MPS/MPDO/CommutingForm` | commuting forms of simple density operators: cyclic edge weights, positive physical-sector factorizations of a tensor in commuting form, the four-cycle Markov structure, fixed-length rescaling of commuting sectors |
| `MPS/MPDO/CyclicActiveSector` | cyclic-active sectors: restriction, primitivity and rank-one square of the trace matrix, Markov (Hayashi) decomposition of the marginals, area law, Case I of Lemma C.5 |
| `MPS/MPDO/Entropy` | block entropies, mutual information of a periodic MPDO, saturation of the area law (SAL), source zero correlation length on marginals, two-point correlations, normalized MPOs under proportionality, local orthogonal sums, positive diagonal MPOs as classical distributions |
| `MPS/MPDO/Fusion` | fusion isometries and coisometries (Thm. 4.14(iii)), blocked fusion and complete zipper data from it, fusion tensor clause, positive fusion decomposition of vertical product tensors, the characterization of renormalization fixed points |
| `MPS/MPDO/PhysicalSector` | physical-sector factorizations of MPDOs: active factor supports and restrictions, neighbouring operators, trace matrices and their ZCL relations, virtual and gauge transport, directed cuts, sector pairing with the trace transfer, bond-one case, neighbouring-operator preparations |
| `MPS/MPDO/Purification` | purification renormalization fixed points (Def. 4.3), local purifications, pure MPS inside the MPO formalism, strong and weak symmetries through purifications |
| `MPS/MPDO/RFP` | the two maps of the renormalization fixed-point condition (Def. 4.1) acting globally, SAL of fixed points, strong fixed points and rank growth, transfer retracts and fusion coisometries |
| `MPS/MPDO/TopologicalForm` | local projectors of the length-independent fusion form, recursive fusion histories, density decomposition, terminal spectral projections, multiplicity energy, commuting Gibbs Hamiltonian (also in physical coordinates) |
| `MPS/MPDO/Vertical` | vertical canonical form of an MPDO (Prop. 4.13): compressions of the vertically viewed tensor, the canonical form, channels between matched vertical decompositions |

### Matrix product unitaries and cellular automata

| Directory | Objects |
|---|---|
| `MPS/MPU/CanonicalForm` | canonical form of an MPU tensor: reduced canonical representatives, transfer stabilization, virtual sandwiches and virtual unitary rigidity, ancillas and blocking, unused bond directions, independent tensor products, the parity obstruction |
| `MPS/MPU/Circuit` | exact and approximate clean circuits for a unitary of bounded cut rank, the periodic-MPO corollaries, and the complete one-site circuit |
| `MPS/MPU/Circuit/Bounds` | gate counts and cost recurrences of the balanced interval tree |
| `MPS/MPU/Circuit/CutMetrics` | balanced Gram metrics at the cuts of a finite unitary: minimal cut intervals, endpoint normalization, the normalized bond contraction and its dilation |
| `MPS/MPU/Circuit/Gates` | unitary gates and operator Schmidt decompositions: the controlled-Pauli and spin-one obstructions, unit-circle rank two, finite-alphabet cut rows, the projection phase gate, the parity rotation, polar factors of two Kraus operators |
| `MPS/MPU/Circuit/Interval` | minimal interval implementations: leaf, root and parent columns, joining packets, recursion, the merging circuit |
| `MPS/MPU/Circuit/Merging` | amplification, attenuation, bond-dilation circuits, two-sector merging, encoded uniform merging |
| `MPS/MPU/Circuit/Registers` | register layouts: bond registers, flags, interval supports, column encodings, child composition |
| `MPS/MPU/DomainWall` | detectors of group domain walls: the length-dependent phase, the detector circuit and its words, and detection of the cyclic invariant |
| `MPS/MPU/Equivalence` | strict equivalence and equivalence of MPUs (ancillas and blocking), symmetries that retain a physical matrix, symmetric paths under physical left actions, and clause (iv) of the index theorem in both directions |
| `MPS/MPU/Gauging` | gauging a finite group of MPUs: the placed local Gauss projectors, their commutation and the anomaly, the gauge-invariant subspace of a completion, state-level gauging; the worked example is `MPS/Examples/CZX/Gauging` |
| `MPS/MPU/Index` | the MPU index: cut ranks under blocking, composition and tensor products, the index of the identity and of representatives, continuity along paths |
| `MPS/MPU/QuasiLocal` | the quasi-local automorphism of an MPU: finite-chain conjugation, buffered local actions, propagation, the inverse, surjectivity, translation covariance, the canonical pair image, comparison with the GNVW index, and the Margolus local rule |
| `MPS/MPU/Representation` | group representations by MPUs: the physical adjoint as inverse, dagger gauges and fusion scalars, inverse-compatible cut decompositions and their properties, common blocking of action and pair reductions, the index of a representation |
| `MPS/MPU/Representation/GroupCocycleMPO` | group MPUs from a three-cocycle (arbitrary boundary, fusion algebra, fusion tensors, cyclic and Klein instances) and the periodic support projector |
| `MPS/MPU/Simple` | simple MPU tensors: compact source decompositions, the complete networks for the gates `u` and `v`, the source factors `X_i, Y_i` with their normalizations and closures, the staircase gates, the three-legged decomposition |
| `MPS/MPU/StandardForm` | two-site standard forms with gates `u, v`: existence, gauge transport, doubling, interpolation, tensors built from gates, and the fundamental theorem of matrix product unitaries |
| `MPS/MPU/Symmetry` | statements common to time reversal and transposition, and equivalence under a symmetry with balanced ancillas |
| `MPS/MPU/Symmetry/Conjugation` | conjugation-invariant standard forms: orthogonal and symplectic standard forms, the MPS sign |
| `MPS/MPU/Symmetry/Phases` | equivalence classes under a symmetry: the symmetric standard-form path criterion, continuity of gates along paths, invariance of the time-reversal sign, the conjugation cases and the determinant invariant, and strict equivalence under each symmetry |
| `MPS/MPU/Symmetry/TimeReversal` | time reversal: local gate certificates, necessity and sufficiency, the sign, the intrinsic periodic trace, twisted transfers, blocking parity, the printed blocking circuits, the MPS class |
| `MPS/MPU/Symmetry/Transposition` | transposition: local certificates, necessity and sufficiency, the phase deformation, the physical transpose of cut factors |
| `QCA/Automorphism` | quasi-local automorphisms: finite propagation, translation covariance, inverse propagation, `IsQCA`, finite local restrictions, compatible local automorphisms, blocking and nearest-neighbour blocking |
| `QCA/LocalAlgebra` | the observable algebra of a finite region: configurations, local inclusions, region sumsets, translation, blocking, bipartite, interval and consecutive-pair coordinates |
| `QCA/Margolus` | margolus gates: unitary gates, the alternating local rule, coherent coordinates, constant gates |
| `QCA/QuasiLocal` | the algebraic local algebra and its norm completion, the quasi-local algebra: support in a finite region, the canonical matrix embedding, translation and blocking, intervals, disjoint supports, relative commutants and generation by single sites |
| `QCA/State` | states of the quasi-local algebra: the state space, compatible local states, finite pure-state decompositions, transport under blocking |
| `QCA/SupportAlgebra` | site-indexed support algebras of a nearest-neighbour automorphism: generation, commutation, covariance, matrix factors, adjacent generation, the GNVW index and the shift |

### Symmetry and preparation

| Directory | Objects |
|---|---|
| `MPS/Symmetry/ContinuousFamily` | continuous families of tensors and of projective representations: Perron normalization, stationary densities, projection frames, spectral corners and supports, local and global virtual gauges, invariant compressions (pointwise, local, varying support), adjoint actions near an injective tensor, uniform projective rigidity, local class stability, compactness of unital tensors, class stability along sequences of periodic rays; stationary supports of unital tensors (preparation, transient corners, periodic decomposition, identification of the limit, gauge identification); dimension of the adjoint fixed space |
| `MPS/Symmetry/FixedPoint` | SPT fixed-point tensors of a projective representation, their embeddings and their time-reversal/reflection versions; parent Hamiltonians of independent bonds (regrouping of registers into bonds, bond products, two-site bond interactions and contractions, gap, continuity, symmetry, endpoint ground spaces); the interpolating bond, weighted matrix-unit interpolation tensors and their parents; embedded fixed-point tensors; the normalized bond interaction |
| `MPS/Symmetry/GappedPath` | exact MPS gapped phases: positive periodic rays, exact ground paths, symmetric gapped interaction paths, their composition and ordered paths, gauge invariance of the phase condition; symmetry of periodic interaction Hamiltonians; gaps and ground spaces of sector-decomposed and isometrically embedded interactions; character changes along paths; parent paths of injective tensors; the polar deformation, its gap and its virtual cohomology; polar frame and polar fixed-point embeddings |
| `MPS/Symmetry/GroundPath` | exact MPS ground paths of a gapped physical path: Gaussian filter, correlation and clustering bounds, window clustering, common transfer bound, trace-preserving gauges, constant virtual class and endpoint classes; characters along physical ground lines at fixed and varying bond dimension; Schmidt supports |
| `MPS/Symmetry/MPOSymmetry/Action` | action of an MPO algebra on MPS: L- and F-matrices, their gauge law and differentiable paths, group specialization, single-block obstruction, triangular padding of operator and state tensors, mixed pentagon, blocked zipper families, exact-ring fusion and action trees, power sums of operator closure |
| `MPS/Symmetry/MPOSymmetry/Anomaly` | anomalies of group MPO symmetries: domain-wall detection, gauge law of the L-symbols of permuted blocks, invariance under physical twists, reality under time reversal |
| `MPS/Symmetry/MPOSymmetry/Fusion` | fusion of MPO symmetries: fusion characters and single blocks, closed fusion and on-site group representations, fusion rings and Frobenius–Perron dimensions, positive symmetric boundary states, group actions from nonnegative integer representations, group fusion algebras, physical similarity, fusion and action tensors of MPO algebras; NIM-representations of `Rep(S₃)` and `su(2)₄` and their classification |
| `MPS/Symmetry/MPOSymmetry/Integrality` | symmetries on tensor product sites that fuse up to quantum cellular automata: localization of operator strings at their ends, the zigzag identity, homogeneity of the index, the dimension as a rank density, weak integrality and the primes of the on-site dimension |
| `MPS/Symmetry/MPOSymmetry/MixedPath/Endpoint` | endpoints of the mixed path: extended supports, their physical sectors, intersections and restrictions, local and periodic interaction comparisons |
| `MPS/Symmetry/MPOSymmetry/MixedPath/Gap` | gap along the mixed path: active-edge interactions, normalized open chain, open and periodic gaps, continuity in the parameter |
| `MPS/Symmetry/MPOSymmetry/MixedPath/Joint` | the path of a whole block family on one physical alphabet: joint supports and kernels, boundary normalization, uniform gaps, weak Hopf realization |
| `MPS/Symmetry/MPOSymmetry/MixedPath/MPO` | the common MPO of the mixed path: its action maps, fusion, adjoint closure and unitary action gauges |
| `MPS/Symmetry/MPOSymmetry/ParentHamiltonian` | commutation of canonical parent Hamiltonians with MPO symmetries with arbitrary boundary: star-closed boundary algebras, block selectors, normal periodic-adjoint duality, dual representations, boundary unit support, projection averages, weak-Hopf average |
| `MPS/Symmetry/MPOSymmetry/PhaseClassification` | phases of block-injective states with an MPO symmetry: gauge equivalence of action L-matrices, Haar cointegrals, local Ocneanu rigidity, the weak Hopf antipode and module coproducts, invariance along gapped paths |
| `MPS/Symmetry/OnSite` | on-site symmetries of a tensor: twisted tensors and characters, the virtual projective representation of an injective tensor and the independence of its cocycle class, symmetric MPS, transport of virtual representations through a gauge, unitary virtual gauges from unital normalization, common physical blocking, characters from chain lengths two and three, character twists of the physical action, symmetry of the stationary density, on-site/time-reversal/reflection actions, the spin-1/2 obstruction, G-injective MPS tensors, compact-support transport |
| `MPS/Symmetry/PeriodicRay` | equality of positive-length periodic rays: expectations and correlators, two- and three-site trace data, reconstruction from two finite rings, virtual cohomology of a ray, limits of rays, the product tensor with bond copies, continuous minimal realizations of trace quotients |
| `MPS/Symmetry/Projective` | unitary projective representations and their factor systems: direct sums with a common factor system and the coordinate inclusions, rephasing by circle phases, unit-modulus factors, conjugation on projective intertwiners, constancy of the class along unitary and invertible paths |
| `MPS/Symmetry/QuasiLocalFlow` | the class in `H²(G, ℂˣ)` from operators at the ends of an arc: edge operators of normal tensors and of gapped ground states, their factor systems with errors and in the limit of long rings, symmetric quasi-local unitaries and circuits, invariance along continuous gapped symmetric paths |
| `MPS/Symmetry/SPTClassification` | phases of injective tensors with a symmetry: common physical embeddings and their endpoints, spectator bond sectors, fixed-point and injective paths in the common space, canonical and polar ground paths, the cohomologous fixed-point path, the cohomology obstruction |
| `MPS/Symmetry/StringOrder` | twisted transfer maps and their spectrum for pure canonical states, string order parameters and local symmetry equivalence, physical string correlators (asymptotics and bounds, endpoints, endpoint spans, dimension-bounded block endpoints, phases, selection rule), periodic full-ring strings, infinitesimal and continuous physical covariance |
| `MPS/Preparation/BlockSum` | direct sums of normal blocks: the fixed-point state of a basis of normal tensors, canonical fixed points, one-copy states, diagonal tensors, one-dimensional blocks, orthogonal, repeated and overlapping block sums (Gram matrices, injectivity, overlaps, first- and second-order errors), relative positive parts and polar compression, sector copy coordinates, sector spectral gap, the counterexamples for overlapping blocks, repeated blocks and phase weights, the GHZ sector parent, two short-range Heisenberg tensors |
| `MPS/Preparation/Circuit` | circuits on a ring of qudits: pair windows and layers, block-isometry states in linear depth and on short chains, configuration layers, register trees for equal and unequal blocks and their states, trees of gates with measurements, GHZ windows and seeds, sparse registers and padding, the GHZ sector obstruction, the normalized overlap error, remainder blocks, double-logarithmic block scales |
| `MPS/Preparation/Correlations` | correlations of a normal MPS: decay bound, clustering of block observables, transfer bounds of block observables, variance over separated windows, physical correlations under a gauge and their Jordan expansion |
| `MPS/Preparation/Inhomogeneous` | chains of site-dependent tensors: chain states and positive parts, overlaps and approximation errors, Choi and Doeblin domination, mixing and uniform rates, varying bond blocks and padding, varying and corner references, rectangular blocks and interval channels, window mixing, ordered mixing, partial-isometry preparation, explicit preparation scale |
| `MPS/Preparation/Measurement` | preparation with measurements of MPS that are not normal: one-round conversions, measurement preparation of block sums (orthogonal, overlapping), `QCcc` classification, coherent block trees, supported double-logarithmic preparation, arbitrary tensors after blocking |
| `MPS/Preparation/Normal` | preparation of a normal MPS: block approximation errors, depth `O(log(N/ε))` at every length and every slope, the uniform approximating state, polynomial accuracy, vanishing subleading spectrum, circuit equivalence and compatible seeds, depth `O(log log(N/ε))` with measurements, MERA at every length, the depth lower bound |
| `MPS/Preparation/Polar` | polar factors of blocked tensors: polar frames and their perturbation, the polar compression coefficient, polar factors at the transfer fixed point, orthogonal sums, coordinate embeddings of bonds, sequential factorization of the isometry (with a central input, on its support), the full-input counterexample, isometric extension, block unitaries |
| `MPS/Preparation/SectorEncoder` | sector encoders: coherent block encoders, range equal to the parent ground space, compilation, exact encoders through a fixed virtual space, rates and preparation, conversion of complete encodings |
| `MPS/Preparation/Sequential` | sequential generation with and without an ancilla, minimal resources, the transition scheme, staircase preparation of an open-boundary MPS |
| `MPS/Preparation/Tree` | trees of isometries: tree factorization of the blocked isometry, merges of unequal halves, supported polar trees, isometry trees with unequal leaves, binary and unequal finite-range MERA, tree amplitudes |

### The one-dimensional area law and the ground-state algorithms

| Directory | Objects |
|---|---|
| `MPS/AreaLaw/Approximation` | polynomial MPS approximation of gapped ground states on the chain and on strips; matrix product operators for Gibbs states of chains |
| `MPS/AreaLaw/Chain` | sites, intervals, neighbourhoods and finite integer domains of the chain; finite-range interactions, their counts and budgets, splittings at a cut and their commutators, doubled and swapped Hamiltonians, range-one Hamiltonians, imaginary-time conjugation, Lieb–Robinson bounds, gap upper bounds, five consecutive regions, three-region supports, two-window families, strip geometry |
| `MPS/AreaLaw/ChebyshevAGSP` | the area law and sharp MPS approximation from the Chebyshev approximate ground-state projector of the truncated chain (normalization, clipping, robustness, filters, changing-target sequence, accuracy windows) |
| `MPS/AreaLaw/ChebyshevAGSP/FrustrationFree` | the frustration-free case (exterior clipping, filter, entropy, MPS approximation) |
| `MPS/AreaLaw/ChebyshevAGSP/SchmidtRank` | operator Schmidt rank of the Chebyshev filter at a cut (window families, frequency decompositions, polynomial rank) |
| `MPS/AreaLaw/Entropy` | the area law for gapped chains (interval entropy bound, buffered discount, component reduction to finite domains, logarithmic and Rényi forms, strip form), information reset and logarithmic separation, entropy of neighbourhoods of interval unions |
| `MPS/AreaLaw/EntropyScaling` | entropy scaling and efficient MPS approximability (Rényi and von Neumann criteria, the qutrit family, block products) |
| `MPS/AreaLaw/GroundStateAlgorithm` | the polynomial-time ground-state algorithm: successive viable sets, size and bond trimming, budgets, accuracy |
| `MPS/AreaLaw/GroundStateAlgorithm/ApproximateProjector` | power and sampled approximate ground-state projectors, their left factors and cut decompositions, error reduction |
| `MPS/AreaLaw/GroundStateAlgorithm/BoundarySDP` | the boundary semidefinite program: certificates, rational matrix codes, meshes and heights, Gram meshes, semidefinite repair, certificate search, its soundness, completeness and cost |
| `MPS/AreaLaw/GroundStateAlgorithm/BoundaryState` | boundary states at a cut: gluing, padding, leading vectors and residuals, trimmed witnesses, boundary nets, finite boundary selection |
| `MPS/AreaLaw/GroundStateAlgorithm/GaussianFilter` | gaussian filters of a positive chain: quadrature, grid propagation, filter families, error reduction by filters |
| `MPS/AreaLaw/GroundStateAlgorithm/QueryProgram` | the algorithm as a program over linear-algebra queries in the CSLib query model: queries, sweep and sampled programs, valid oracles, costs, Theorem 1 |
| `MPS/AreaLaw/GroundStateAlgorithm/RationalTensor` | rational open-chain tensor parameters: storage, approximation, contraction, weighted transfer, local energies, common denominators, heights, arithmetic records and costs, span encodings, viability stability |
| `MPS/AreaLaw/GroundStateAlgorithm/ViableVector` | viable vectors from approximate, uniform and rational boundary certificates; power iteration; size-trimming selection |
| `MPS/AreaLaw/LocalSolution` | local solvability of gapped Hamiltonians: hierarchical projections on periodic and coarse-grained chains |
| `MPS/AreaLaw/LowEnergyAlgorithm` | the merge-tree algorithm for the low-energy space of a chain with a degenerate gapped ground space or a low-density spectrum (top level: the final energy-and-Ritz statement) |
| `MPS/AreaLaw/LowEnergyAlgorithm/DegenerateGround` | degenerate gapped ground spaces: viability, references, interleaved and recursive trees, sampled nodes, approximations and entropy |
| `MPS/AreaLaw/LowEnergyAlgorithm/EnergyEstimate` | energy estimates on the merge tree: word and terminal energies, calibrated root energies, soft resampling histories, least energies of compressions, integer estimates |
| `MPS/AreaLaw/LowEnergyAlgorithm/FrustrationFree` | frustration-free chains: regional replacement, parity products, detectability, trees with a unique ground state |
| `MPS/AreaLaw/LowEnergyAlgorithm/ImprovingFamily` | polynomial improving families and Chebyshev viability between low-energy spaces, buffered targets, soft improving families |
| `MPS/AreaLaw/LowEnergyAlgorithm/IntervalTree` | balanced interval trees: merge lists, sampling and resampling measures, guarded failures, joint probabilities, word-trim trees, trees that carry an energy estimate |
| `MPS/AreaLaw/LowEnergyAlgorithm/IntervalTrimming` | interval spaces with recorded generators, adjacent merges, collective and family trimming on intervals, full-interval filtering, half-sampled parents, reference spaces |
| `MPS/AreaLaw/LowEnergyAlgorithm/LowDensity` | low-density spectra: dyadic and regional families, entropy and dimension bounds, sampled trees, MPS bases and approximations |
| `MPS/AreaLaw/LowEnergyAlgorithm/MPO` | matrix product operators for local sums, cluster truncations, heat operators, soft truncations; retained cores, trace slices, interval transport, middle and closing polynomial families |
| `MPS/AreaLaw/LowEnergyAlgorithm/QueryProgram` | the low-energy algorithms as query programs: oracles, specifications, query counts and declared-cost bounds |
| `MPS/AreaLaw/LowEnergyAlgorithm/RegionalFactors` | factorizations in three regions, selected middle data, regional slices, family cardinalities |
| `MPS/AreaLaw/LowEnergyAlgorithm/SoftTruncation` | soft truncation of regional Hamiltonians: residuals, closeness, clusters, five-region soft Hamiltonians and their MPO representation |
| `MPS/AreaLaw/LowEnergyAlgorithm/Truncation` | hard truncation of regional Hamiltonians, five-region residuals and low clusters, regional ground energies and exponential moments, good projectors, the gap bound for degenerate ground spaces |
| `MPS/AreaLaw/ProjectorFactorization` | the area law and MPS approximation obtained from the approximate factorization of the ground-state projector across a cut (Lieb–Robinson localization, three-way splitting, interaction picture, Gaussian time average, doubling, relative-entropy gain, Schmidt-diagonal correlations) |
| `MPS/AreaLaw/ProjectorFactorization/SchmidtTail` | entropy and MPS bounds from overlaps with mixtures of bounded Schmidt rank and from geometric Schmidt tails |
| `MPS/AreaLaw/QueryProgram` | the quantifier over all answers of a query program |
| `MPS/AreaLaw/Spectral` | approximate ground vectors and residual phases, the codimension-one gap, spectral tails, two-sided energy truncation and the two-block truncation, regional truncation residuals, spectral cut-offs, hierarchical projections on supersites, polynomial filter parameters, operator Schmidt rank of two-window polynomials |
| `MPS/AreaLaw/SweepPreparation` | preparation of a gapped ground state by a logarithmic-width chain sweep and its MPS approximation (stages, sheets, frames, terminal coordinates, band dissolution, compression) |
| `MPS/AreaLaw/ViableSet` | viable sets: left blocks and cut columns, spans and bond dimensions, endpoints, final MPS, trimming, collective and successive trimming, bond trimming, prefix columns, operator action |

### PEPS: graphs, tensors, injectivity, fundamental theorems

| Directory | Objects |
|---|---|
| `PEPS/Graph/Cell` | integer cells, contours, exterior collars, absence of holes, planar realizations and periodic lifts of torus regions, simply connected complements, realizations of plaquettes and rectangles |
| `PEPS/Graph/DualHomotopy` | paths in the dual square and torus lattices, their homotopies in the complement of a region, windings, the presentation of the torus, and the obstruction and decision of avoiding a region |
| `PEPS/Graph/Holonomy` | group labels on the edges of a region: compatibility, counting, cycle rank, spanning-tree coordinates and gauges, directed transport and holonomy along walks, parallel sections, gauges of integer lifts |
| `PEPS/Graph/Plaquette` | two- and three-plaquette blocks, their translates, the geometry of joint fluxes and swept patches |
| `PEPS/Graph/Region` | region families and their union closure, arcs of the cycle graph, edge maps of subgraphs, edge scalars on a connected graph, on-site operators, edge count of the open square lattice |
| `PEPS/Graph/Torus` | the torus lattice graph, translations, contiguous rectangles, edge-blocking regions, labelled bonds and seam cuts, singleton cuts, periodic two-by-two tilings |
| `PEPS/Graph/Walk` | windings of torus walks, windings of integer steps, cycle words of complements |
| `PEPS/Tensor/Cycle` | the cycle-graph tensor of an MPS tensor, word transport, the two-site counterexample to bond uniformity |
| `PEPS/Tensor/GraphState` | contractions with bond-labelled sites: the group bond tensor, twisted regions, Gram operators of regions, open regions of graph states and their gluing, physical maps on graph states, dependent cut coordinates, the virtual regular boundary state |
| `PEPS/Tensor/Network` | the PEPS tensor and its state coefficients, transport along graph isomorphisms, local virtual configurations and insertions, edge-centered blocking, identity insertions, labelled open coefficients, finite kernel descent |
| `PEPS/Tensor/Region` | the blocked region tensor, open-region contraction, the regional ground space (span of open-region tensors), physical maps on regions, transport of regions, the vertex complement, calculus of configurations, splitting at an inserted site |
| `PEPS/Tensor/SquareLattice` | presentations of square-grid PEPS and their conversion, the local boundary MPO and its positivity |
| `PEPS/Tensor/Torus` | translation-invariant torus tensors, the four-leg site tensor, incident coordinates, operator and virtual strings, labelled open coefficients, two-by-two blocking, graph bond contraction |
| `PEPS/Injectivity/Boundary` | virtual boundary states of the regular PEPS: Schmidt data, isometries, normalizations, Gibbs support, the supported Gram operator, superpositions, entropies of regions |
| `PEPS/Injectivity/Charge` | charge excitations: charge coordinates and detectors, charge pairs, their preparation, readout and interference, motion of charges, character-weighted contractions |
| `PEPS/Injectivity/Closure` | torus closures by commuting pairs of group elements, seams, pair-conjugacy classes, physical maps on torus contractions, cut boundaries, the local Gram expansion |
| `PEPS/Injectivity/CutSpace` | the four cut spaces of a torus and their intersection, for bonds of equal or independent sizes: bond support, canonical closures, lifted cuts, independence and dimension of closures |
| `PEPS/Injectivity/Entropy` | entropy and reduced densities of torus closures, simply connected regions, local equivalence of superpositions, controlled boundary densities |
| `PEPS/Injectivity/Flux` | flux excitations: creation and measurement of conjugacy classes, cycle permutations, two-cycle moves, plaquette moves, measurement of joint fluxes, the double exchange |
| `PEPS/Injectivity/FluxString` | swept flux strings and endpoint routes on the torus |
| `PEPS/Injectivity/GInjective` | G-injective and G-isometric tensors in general: concatenation, matrix product states, ranges, virtual comparison, cuts, strips, link contraction, support coordinates, physical measurements induced by virtual projections, the native torus site |
| `PEPS/Injectivity/Multiplicity` | restoration of representation multiplicities on bonds: semi-regular bond isometries, coherent and product transports, theta coordinates, averaging and inserted graph states, weighted torus states |
| `PEPS/Injectivity/Normal` | normal PEPS on the square lattice: blocking hypotheses, rectangular covers and tilings, translated edge blockings and their margins, region injectivity of rectangles |
| `PEPS/Injectivity/Region` | injective vertices and regions: singleton regions, kernel descent, union closure, the lemmas for disjoint and overlapping unions, reindexing, arc injectivity of cycle tensors and closed MPS chains, one-edge blocking data |
| `PEPS/Injectivity/Regular` | the regular G-isometric site: its Gram identity, the torus site, projector coordinates of open and twisted regions, gauges, injectivity and isometry of regions, physical maps and their unitary transport, controlled boundary permutations and factors |
| `PEPS/Injectivity/SemiRegular` | semi-regular representations: Fourier rows and matrices, minimal representations, comparisons of blocks, dimensions, the semi-regular equivalences on the torus and on graphs |
| `PEPS/Injectivity/TorusCharge` | charges on the native torus: two-spin detection, creation and readout of pairs, motion of charges, crossings of charges and fluxes |
| `PEPS/Injectivity/TorusSector` | closure spaces on the torus: projectors, Gram matrices, sectors, matched representations, physical maps on cuts and their local inverses, coefficient extraction, flat connections, dual flux strings |
| `PEPS/FundamentalTheorem/ConnectedGraph` | the theorem on a connected graph, physical symmetries, projective bond representations |
| `PEPS/FundamentalTheorem/Cycle` | the theorem for MPS on the cycle graph: blocking data, overlapping windows, constant descriptions, uniformity under shifts |
| `PEPS/FundamentalTheorem/Injective` | the theorem for injective PEPS as a case of the normal theorem, and the steps the two share: the gauge action, edge insertion, the gauge of a bond-algebra isomorphism, two-block comparison, absorption of vertex scalars; uniqueness, two counterexamples |
| `PEPS/FundamentalTheorem/Normal` | the theorem for normal PEPS on the open square lattice: the comparison scalar, bond dimensions, absorbed gauge families, edge gauges, the coordinate swap, the comparison region |
| `PEPS/FundamentalTheorem/Normal/RegionInsertion` | its argument at the level of regions: deformed states and extensions of inserts, two regions joined by a single bond, region insertion, the algebra, physical realization and recovery, transfer of coefficients, gauge injectivity, scalar extraction, absorbed equality |
| `PEPS/FundamentalTheorem/Torus` | the theorem on the torus: corner regions, edge gauges and their covariance, absorbed families, witnesses, common four-leg tensors, arc windows, uniqueness of the gauge |
| `PEPS/FundamentalTheorem/Torus/Window` | its staircase-window argument: windows, complements, chains, cross tensors, end pairs, peeling |

### PEPS parent Hamiltonians

| Directory | Objects |
|---|---|
| `PEPS/ParentHamiltonian/Cycle` | regional PEPS ground spaces of matrix product tensors on a cycle, and the periodic-chain deformation |
| `PEPS/ParentHamiltonian/GInjective` | parent Hamiltonians of G-injective matrix product states, commuting parents of G-isometric states, ground spaces of open strips |
| `PEPS/ParentHamiltonian/Injective` | parent spaces under site maps: injective vertex coordinates, virtual Bell bonds, vertex images, inverse slices, covering and nearest-neighbour parents of injective PEPS, physical maps injective on site images, transport for a fixed G-injective representation, the reconstruction counterexample |
| `PEPS/ParentHamiltonian/Normal` | the unique ground state of a normal PEPS: averages over bond labels, region weights, gluing of regional conditions, closing a cyclic arrangement, growth of rectangles, regions cut open along bonds, the open square lattice and the torus |
| `PEPS/ParentHamiltonian/Placement` | regional operators placed in the global configuration space, relabelled site alphabets, product site masks, range projectors of finite coordinate spaces and their transport by a scaled partial isometry |
| `PEPS/ParentHamiltonian/Reblocking` | regular torus PEPS with inserted bonds: physical blocking, surplus Bell registers, inserted original tensor, two-by-two reblocking, bundled graph coordinates, four-leg closures |
| `PEPS/ParentHamiltonian/Region` | regional ground spaces and parent interactions on an arbitrary finite graph: operator blocks, reduced densities, nesting, full region, comparison of interactions, gap criterion, physical transport of regional Hamiltonians, dependent cuts, zero padding, coherent bond coefficients, support of bond insertions |
| `PEPS/ParentHamiltonian/Regular` | regular G-injective regions: constraint projectors and fixed spaces, commuting and overlapping constraints, orbit coordinates, invariant spans, flatness and holonomy filters, intersections (including the three-block four-leg case), region supports and entropy bounds, G-isometric projectors, rigidity of parent spaces, global parent coordinates |
| `PEPS/ParentHamiltonian/SemiRegular` | canonical (averaging) tensors of semi-regular representations on graphs: bond coordinates and regional blocks, Fourier and copy transport, positive multiplicities, oriented edges, G-injectivity of the averaging tensor (including the native torus orientation), canonical parent equivalences |
| `PEPS/ParentHamiltonian/ThreeBlock` | three-block regions with dependent bond dimensions: open-boundary contractions, localization, cut intersections, G-injective intersection, physical extension |
| `PEPS/ParentHamiltonian/Torus` | parent Hamiltonians on the native torus: plaquette parents, flatness, closure spans and kernels, seam cuts, flux strings and dual flux detection, sector supports, semi-regular parent dimension and ground space, nonuniform native classification, entanglement bound |
| `PEPS/ParentHamiltonian/Torus/Labelled` | torus parents with labelled bonds, for all periods at least two: ground space, dimension, flux detection, nonuniform classification |

### The two-dimensional area law

| Directory | Objects |
|---|---|
| `PEPS/AreaLaw` | the area-law theorem on the square grid, its explicit constants, the frustration-free and rectangular versions, approximation along a snake path |
| `PEPS/AreaLaw/BirthRegions/BirthTemplates` | birth templates of primary, belt and replacement regions and their separation; cut clearance of descendant templates |
| `PEPS/AreaLaw/BirthRegions/Fans` | triangular fans of the actual fine cells: sides and their subdivision, elementary sides and opposing regions, radial rays, sectors, runs of equal colour, contacts |
| `PEPS/AreaLaw/BirthRegions/FinalRegions` | final regions at an empty generation, their lattice partition and coverage, termination, counts of marks and sites, the ordered partition and the two-family decomposition (Proposition 11.2) |
| `PEPS/AreaLaw/BirthRegions/InitialRegions` | initial birth regions (dummy, primary, belt runs): boundaries, interiors, interfaces, regularity, sector assignment and components near a mark |
| `PEPS/AreaLaw/BirthRegions/Layers` | the translated dyadic layers of a cut's endpoint set, fine cells, sparse belts and their marks, the quarter mesh, distance layers, primary regions between belts and their counts |
| `PEPS/AreaLaw/BirthRegions/RepairStages` | removal squares, repair stages and their identifiers, replacement regions, birth rank, characteristic lengths, descendants, depth, current regions and sites |
| `PEPS/AreaLaw/BirthRegions/Stars` | isolated stars, fan cones, radial models and child stars; the metric invariants of the repair stages |
| `PEPS/AreaLaw/Collar` | data of the collar scan, physical partitions (near, middle, far) and the deterministic schedule, ambient depth, padded charge slots, nested band metrics, entropy of a partition move |
| `PEPS/AreaLaw/Collar/Scales` | the fixed exponents, scale arithmetic and comparator budgets, rounded radii and moment scales, scalar error budgets of the final comparison |
| `PEPS/AreaLaw/CollarEntropy/BoxExponent` | the safe-box exponent and its improvement: parameters, rounds, iterate bounds, rectangle geometry and source entropy, rounded collar entropies |
| `PEPS/AreaLaw/CollarEntropy/ChargePoints` | the selected charge point: entropy and energy balance, selection, charge energy and density at the selected point, rough and sharp selections |
| `PEPS/AreaLaw/CollarEntropy/CollarInformation` | mutual information in the collar: the sharp entropy expression, scanner estimates on a physical system and on a template, final information at the rounded scales |
| `PEPS/AreaLaw/CollarEntropy/NormComparisons` | the four norm comparisons (rough and sharp, upper and lower) with their prevectors and remainders, comparator data, terminal partitions' entropy |
| `PEPS/AreaLaw/Operators/RestoringOperator` | typical projectors, the restoring operator with two ancillary copies, good clock realizations and the supported unitary, the amplification radius |
| `PEPS/AreaLaw/Polygons/SafeRectangles` | safe and weakly safe integer rectangles, their chunks, dilations and shells, the box entropy `F_box` and its initial estimate, the tail parameter of a cut |
| `PEPS/AreaLaw/RegionalStates/Regions` | regional density matrices of pure vectors, relabelling of sites, regional entropy continuity, chain rule over rotated orders, cylinders of subspaces and their orthogonalization, conditional estimates, marginals at small excess energy, Schmidt–Bell label sequences, the uniform area-law statement and the zero-boundary lemma |
| `PEPS/AreaLaw/Scanner/Histories` | random histories of the scanner: weights, mean trees, leads, charge ancestry and charge paths, bad histories and their tails, sampling, dilution, designated supports and move costs, band margins, nesting and uniqueness, split intervals and counts |
| `PEPS/AreaLaw/Scanner/Rounds` | fill and charge rounds: transport roots and their endpoints, support compatibility, transport dimensions, old-state integrals, measures, split entropy, round transport, augmented and replica coordinates, Lemma 9.1 for the rounds |
| `PEPS/AreaLaw/Scanner/Statuses` | regions attached to a scan status: whole-row depth prefixes, receiving regions and fronts, containment and cut bounds, sides and split supports, subsystem sizes and dimensions, the truncated Hamiltonian of the scan and its marginal tails and moments, the target window |

### The polynomial PEPS approximation

| Directory | Objects |
|---|---|
| `PEPS/Approximation` | the polynomial PEPS approximation theorem (Theorem 5.2), its explicit and closed constants, the range-`R` version, the minimizing phase |
| `PEPS/Approximation/Cells` | plane geometry: chambers of axis-parallel lines, coloured partitions of a cell, ambient grid cells, annular layers and angular separation, reset widths, rectangle templates |
| `PEPS/Approximation/DoubledHamiltonian` | the partially swapped doubled square Hamiltonian, its boundary terms, the supported Gaussian buffer operator, the reset unitary |
| `PEPS/Approximation/DyadicHierarchy` | the padded dyadic hierarchy: anchors, reflection fold, counts, lifetime incidence, horizontal-then-vertical routing on anchors |
| `PEPS/Approximation/Exact` | exact PEPS from a spanning tree, exact square-grid PEPS, finitely many exceptional sizes, connectivity of rectangular square lattices |
| `PEPS/Approximation/FrameChanges` | single changes of the frames along the guides: guide frames and owners, rewrites and gates of direct repaintings, resizes and point treatments, supplied patch steps, bulk steps and their floors, owner switches, the changes and trajectory of the protocol |
| `PEPS/Approximation/Frames` | encoded frames with holes: registers and tags, reordering, ownership changes, two-sheet exchange, bounded changes, rank-one blocks, monomials fixing other registers, stacks of frames |
| `PEPS/Approximation/GroundState` | regional states and filters of the original square ground state: nearest-neighbour terms, pinned regional state, nested filters, zero-floor optimizer, transfer of the source approximation |
| `PEPS/Approximation/Guides` | guides (labellings of the plane) of the dyadic repainting: edge bands, repainting and level schedules, point treatment, true vertices, small-patch covers, footprints, readings after displacement, event schedule, parties and constants of the protocol |
| `PEPS/Approximation/Information` | mutual and conditional information of gapped square-grid ground states: the information reset (Lemma 3.3), cell and coarse information, information under angular separation (Proposition 3.4) |
| `PEPS/Approximation/Local` | one PEPS on the open square with prescribed sparse marginals: shifted tiles, purified window marginals, physical records, clustering |
| `PEPS/Approximation/NestedPatches` | the adaptive patch constraint and nested square patches: cylinder patches, energy and marginal closeness of minimizing filters, uniform approximation, relabelling |
| `PEPS/Approximation/PatchRewrite` | small-patch rewrites of encoded frames as allowed monomials and as one gate (Lemma 6.3), chains of rank-one site operators as networks and their truncation |
| `PEPS/Approximation/Protocol` | the dyadic distribution protocol (Proposition 7.1) and its assembly: initial step, events, level frames, boundary states, state transitions, large-scale repainting chains and segments, treated and frozen frames, final readout, compression, consequences used in §8 |
| `PEPS/Approximation/Routing` | routed contractions of party networks through a graph, ket columns of operator networks on the square, the PEPS obtained from a compressed dyadic operator network |

## Declarations stated away from their layer

These declarations are about the objects of another layer than the one they are in. No import points
upward because of them; each can move when its module is next changed.

| Declarations | Module | Belong to |
|---|---|---|
| `contiguousCfg`, `replaceWindow`, `cyclicForwardSite`, `cyclicWindowSupport`, `cyclicWindowsOverlap`, `cyclicRestrictₗ` and the other statements about sites | `CyclicWindow`, `CyclicTranslation`, `RestrictTransport` (`MPS/Tensor/GroundSpace`) | QICLean, sites |
| `unitaryGL`, `coisometryExtendGL`; `zeroPad`; `spans_eq_top_of_rank_mul_eq_card`; `rank_regroup_left`, `rank_regroup_right`; `physicalIdMatrix` | `CoisometryGauge`, `VaryingBondOBC`, `AffineFactorizationRank`, `CutMatrixGrowth`, `PhysicalAncillaLeftMul` | QICLean, matrices |
| `Matrix.exists_eq_monomial_of_diagonal_mul_eq` | `NondegenerateFixedPoint` (`MPS/FundamentalTheorem/FixedLength`) | QICLean, matrices |
| `hasDerivAt_idKron_entries`, `hasDerivAt_const_entries` | `BoundaryActionLMatrixPath` | QICLean, analysis |
| `tripartiteSplitEquiv`, `ssa_cast_ineq` | `MutualInfoMonotone` | QICLean, entropy |
| `ChainOperator`, a second name for the operator type of QICLean | `MPS/Operator/Simple/CommutingForm` | to be replaced |
| `copyConfigurationEquiv`, `copyProduct` and their norms | `CopyProduct` | QICLean, sites |
| `Entropy.classicalMutualInformation_nonneg`, `classicalMutualInformation_eq_zero_iff`, `classicalMutualInformation_pos_iff` | `ClassicalMutualInformation` (`Algebra`) | QICLean, entropy |
| `regionExpectation_mem_supportedOperators_inter`, `exists_ne_zero_regionExpectation_conj_eq_zero`, `quarter_le_norm_sub_mul_mul` | `ShiftFactorizationBound` (`MPS/Examples/Shift`) | QICLean, sites |
| `localTensorMap_injective`, `localLeftInverse`; `IsVertexInjective`, `IsInjective`; `RegionBlockedTensorInjective` and its transports | `VirtualInsertion`, `Defs`, `RegionBlock`, `RegionTransport`, `TorusTranslationInvariant` (`PEPS/Tensor`) | `PEPS/Injectivity/Region` |

The namespaces `TNLean.PEPS.AreaLaw.Geometry`, `TNLean.PEPS.AreaLaw.Scan`, `TNLean.MPS.AreaLaw.ALVV`,
`TNLean.MPS.AreaLaw.Hastings`, `TNLean.MPS.AreaLaw.AKLV` and `MPSTensor.FNWDimensionConstant` are named
for directories or files that no longer exist. Renaming them changes the names cited in the blueprint,
so each is a change of its own.

## Examples

One directory per model or small family of models. No library module imports an example.

| Directory | Model, and the theorems it instantiates |
|---|---|
| `MPS/Examples` | single models: product states, identity plus `Z`-string MPDO, one-label fixed point, odd-ring unitary, hard-truncation cutoff, scalar-phase string order, periodic full-ring phase |
| `MPS/Examples/AKLT` | AKLT chain: injectivity and normality, parent Hamiltonian (two-site, polynomial form, spin-2 projector), open-boundary fourfold degeneracy and singlet/triplet sectors, correlation length, on-site `SO(3)` and `ℤ₂ × ℤ₂` symmetry with nontrivial cohomology class, string order (virtual and physical), time reversal and reflection; with the cluster state: degenerate entanglement spectrum and periodic symmetry overlaps |
| `MPS/Examples/AbelianPhases` | second cohomology of small abelian groups and the counts of MPO-symmetric phases for `ℤ₂` and `ℤ₂ × ℤ₂` |
| `MPS/Examples/BinaryCycle` | binary cycle MPDO (Example 4.11 of arXiv:1606.00608): ambient sectors, binary support, entropy, spectrum, zero correlation length of the source |
| `MPS/Examples/BondTwoSingleton` | bond-two singleton model: Gram boundary, physical gauge, length-dependent renormalization fixed point |
| `MPS/Examples/CZX` | CZX matrix product unitary (decorated and undecorated): fusion tensors, anomaly class from L-symbols, domain walls with semionic exchange, no invariant normal state, CZX plus identity; the `ℤ₂` group-cocycle operator as a symmetry of spin-chain Hamiltonians; in `Gauging` (15), the once-blocked decorated CZX unitary of arXiv:2502.20257 and its gauging: dagger gauge, source factors, GHZ action, fusion and action tensors, permuted blocks and anomaly, defect maps, Gauss circuit tuples, gauge-invariant subspace, completions, gauged MPS |
| `MPS/Examples/CZY` | CZY operator of the Levin–Gu edge: reduced tensor, fusion maps, stacked square as non-split compression |
| `MPS/Examples/Cluster` | Cluster state: tensor from controlled-`Z`, stabilizer parent Hamiltonian, `ℤ₂ × ℤ₂` SPT fixed point, physical string order, ground state of the source tensor; zero correlation length of GHZ and cluster states (renormalization fixed points) |
| `MPS/Examples/ControlledZ` | Next-nearest-neighbour controlled-`Z` MPU and the gauging of its non-on-site `ℤ₂` symmetry |
| `MPS/Examples/CorrelatedFlip` | correlated flip MPDO (Example 4.10): flip weights, operator, spectrum, entropy |
| `MPS/Examples/Dicke` | exact periodic cost of W and Dicke states, single insertions, tangents, cyclic word functionals and conversion of open chains |
| `MPS/Examples/Dimer` | Quantum dimer: the rescaling-stable Bell-bond tensor (strong `ZZ`, weak `XX` symmetry), the twisted and graded dimer (MPDO symmetries and renormalization fixed points, fusion rule) |
| `MPS/Examples/Fibonacci` | Fibonacci fusion `τ ⊗ τ = 1 ⊕ τ`: MPO algebra, action on normal states, anomaly (no single normal invariant state), NIM-representations, L-symbol equals F-symbol, golden chain, string-net F- and G-symbols |
| `MPS/Examples/GHZ` | GHZ state (qubit and `d`-level): non-injective normal form with `d` blocks, `G`-injective fixed-point tensor, parent-Hamiltonian ground space |
| `MPS/Examples/GHZCluster` | `ℤ₄ × ℤ₂` GHZ–cluster tensor: physical action, L-symbols, failure of the blocked comparison |
| `MPS/Examples/IdentityPlusZString` | the MPDO `I^{⊗N} + σ_z^{⊗N}` (Example 4.12): strong and weak Pauli symmetries, four-cycle entropy and obstruction, normalized renormalization fixed point |
| `MPS/Examples/Ising` | Ising anyon chain: three topological-symmetry MPOs, fusion algebra `σ × σ = 1 + ψ`, string-net G-symbols, weighted twist, Frobenius–Perron dimensions, exact letter identities over `ℤ[√2]` |
| `MPS/Examples/KitaevChain` | Kitaev chain: fermionic graded matrix product states, the bosonic contraction of the fixed point, edge modes, ground space and exact gap of the open Majorana Hamiltonian |
| `MPS/Examples/KramersWannier` | Kramers–Wannier duality: fusion `D² = 2^L(1+η)T`, action on product and GHZ states, MPO bimodule, circuit, sectors |
| `MPS/Examples/MPDOCounterexamples` | counterexamples to statements about density operators: coefficient absorption, Kato deformation, minimal realization, repeated copies, thermodynamic limit |
| `MPS/Examples/MPUPhases` | Example gates of the classification of symmetric MPUs: conjugation phases and time-reversal classes |
| `MPS/Examples/MajumdarGhosh` | Majumdar–Ghosh chain: dimer coverings, Hamiltonian, ground space of the parent Hamiltonian, total spin |
| `MPS/Examples/MultiBlock` | Worked examples and sharpness counterexamples of the fundamental theorem for multi-block and arbitrary tensors: reductions, flags, one-block thresholds, multiplicity, Jordan extensions, periodic irreducible non-normal tensor; Kramers–Wannier, Fibonacci and Ising operators have no matrix product inverse |
| `MPS/Examples/NonCartesianSectors` | active sectors that are not Cartesian products: candidates, obstructions, rigidity, blocking-channel and neighbouring-trace counterexamples |
| `MPS/Examples/PVBS` | Product vacua with boundary states and the W state (its one-particle case): open and periodic ground spaces, parent interaction, exact and uniform gaps, critical gaplessness, localization; W state with open and periodic boundary, isometric blocking, canonical-form length bounds |
| `MPS/Examples/RepS3` | `Rep(S₃)` symmetry: L-symbols and classification of its four phases |
| `MPS/Examples/Rings` | Exact rings `ℤ[√2]`, golden integers, Eisenstein integers used to decide letter identities (no tensor network) |
| `MPS/Examples/Shift` | Shift matrix product unitaries and the physical swap: index at every blocking, source factors and ranks, standard forms, strict and stabilized equivalence, symmetry transport by the swap, conjugation and time-reversal phases |
| `MPS/Examples/Spin` | Spin operators and the exchange interaction (no tensor network) |
| `MPS/Examples/WeakHopf` | Weak Hopf algebras of a Bell pair and of a finite set (MPO algebras of fixed points) |
| `MPS/Examples/Weyl` | Fifth-root Weyl tensor: parent interaction with an exceptional short-volume ground line, charges, boundary windows and their intersections |
| `MPS/Examples/Wielandt` | Cyclic quantum Wielandt example (index `D(D-1)`, obstruction, spanning length) and the three-Pauli channel (primitivity index versus matrix-span index) |
| `MPS/Examples/Z2Z2` | `ℤ₂ × ℤ₂` symmetries: anomalous condensation with the mixed three-cocycle (split and non-split blocks, blocked anomaly) and the Klein-four spin-chain symmetry and its anomaly |
| `MPS/Examples/Z3` | `ℤ₃` MPO symmetries: anomalous representation `{1, U, U†}` (fusion and inverse-fusion blocks, condensation defect, anomaly class, domain-wall phase) and the non-anomalous clock symmetry (trivial class) |
| `PEPS/Examples` | AKLT, GHZ, RVB, classical Gibbs weights as PEPS |
| `PEPS/Examples/CZX` | CZX PEPS: on-site and boundary symmetry, boundary anomaly, open regions and rectangles |
| `PEPS/Examples/Cluster` | Two-dimensional and honeycomb cluster states, stabilizers of graph-state circuits |
| `PEPS/Examples/GaussianFermionic` | a chiral Gaussian fermionic PEPS: Berry curvature, Chern number, gaplessness |
| `PEPS/Examples/Multigraph` | small tori and the honeycomb lattice as labelled multigraphs: AKLT, RVB, GHZ, cluster, CZX, quantum-double and classical models |
| `PEPS/Examples/QuantumDouble` | Quantum double models: primal and dual tensors, bond averaging, local and plaquette parent terms, renormalization |
| `PEPS/Examples/ToricCode` | Toric code: virtual parity, four torus sectors |
