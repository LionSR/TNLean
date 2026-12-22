# TNLean import structure

`TNLean.lean` imports every module of the library outside `TNLean/Archive`, in alphabetical
order; `scripts/check_policies.sh --fix` updates it. Inside the library, import the modules that
define what you use. `scripts/check_import_layers.py` checks the order of the layers below: its
table `BELOW` lists, for each layer, the layers directly beneath it. It also rejects two
directories that import each other and an import of a worked example from outside `Examples`.

For the maintained boundaries inside circuits and preparation, see
[`circuit_channel_architecture.md`](circuit_channel_architecture.md).

## Conceptual layers

TNLean depends on QICLean, which owns the former
foundational layers: general matrix analysis and topology; quantum channels,
entropy, and Schwarz inequalities; quantum Perron--Frobenius and spectral
theory; and the channel-generic finite-Kraus and quantum Wielandt APIs. It also
depends on CSLib for the query-complexity framework (free monads over a query
type, with oracle evaluation and query counting) in which the running time of
the one-dimensional ground-state algorithm is stated. Within TNLean, the
remaining source follows these conceptual layers:

| Layer | Main areas | Responsibility |
| --- | --- | --- |
| 0 | `Algebra` | Tensor-network-facing algebra and compatibility results not owned by QICLean. |
| 2 | — | `TNLean/Lattice` is deleted: the finite lattice domains, local Hamiltonians, regional entropy, the doubled-system steps of the information reset and the circuit model are QICLean's (`QICLean/ManyBody`, `QICLean/Circuit`), and the party calculus (original, effect and source circuits on finite sets of parties, words and monomials, sheets, and the compression of distributed constructions) is `QICLean/Circuit/Party`. |
| 2b | `Network` | The lowest tensor-network layer, imported by both `MPS` and `PEPS`: contractions of tensors whose links carry their own finite virtual alphabets. `DependentBond` holds the contraction on a directed multigraph whose edges carry their own alphabets, its cuts, diagonal endpoint contractions, the extraction of one ket column, and whole-group contractions read as such networks. `Party` holds party networks, whose nodes are parties joined by links, and their product-basis input columns. `DistributedContraction` holds the exact operator contraction on the star and sample links of a distributed construction, with its gate labels, sample indices, alphabet dimensions and the cut ranks of identity-bond networks. `IncidentFactor` holds the physical matrix at one party determined by the labels of its incident gates and its source samples, compared with the all-party expansion. `SampledApproximation` holds the sampled approximation of the contraction, its uniform resource bounds, and the compression of the density of a distributed construction. Its namespaces are `TNLean.Network` (with `TNLean.Network.DependentBondNetwork`, `TNLean.Network.WholeGroup`, `TNLean.Network.PartyNetwork`, `TNLean.Network.DistributedOperatorContraction`) and, for statements about the circuits of the QICLean party calculus, `QuantumCircuit.Party`. It imports `Algebra` and QICLean, and nothing from `MPS` or `PEPS`. |
| 3 | `MPS.Chain`, `MPS.Core`, `MPS.Overlap` | Matrix-product tensor definitions, finite-Kraus compatibility wrappers, words, blocking, transfer matrices, and overlaps. |
| 3b | `MPS.MPDO` | MPO, MPDO, and LPDO foundations. |
| 4 | `MPS.FundamentalTheorem`, `MPS.Symmetry` | The single-block fundamental theorem and symmetry consequences. |
| 5 | `MPS.BNT`, `MPS.CanonicalForm`, `MPS.Irreducible`, `MPS.Periodic`, `MPS.Structure` | Multi-block canonical forms, periodicity, and structural assembly. |
| 5b | `MPS.RFP` | Renormalization fixed-point theory. |
| 5c | `MPS.AreaLaw` | The one-dimensional area law and polynomial matrix product state approximation for gapped finite-range chains, stated natively on the chain of `L` sites and on finite sets of integers, and proved from the QICLean tail bound and buffered discount; the site-generic entropy lemmas and the regional-swap, paired-site, entropy-comparison and Gaussian-filter lemmas of the information reset are QICLean's, and no module of `MPS.AreaLaw` imports `PEPS`. The square-grid snake specialization, described below, lives in `PEPS.AreaLaw`. The bounded-width strip extension `MPS.AreaLaw.Chain.StripGeometry` imports only QICLean modules, and `StripBufferDiscount` and `StripApproximation` then use it. `PEPS.AreaLaw` imports nothing from `MPS.AreaLaw`. |
| 6 | `Wielandt` | Tensor-typed span-growth, primitivity, and quantum Wielandt consequences built on QICLean's channel-generic theory. |

The chain and finite-domain commutator and localization estimates in
`MPS.AreaLaw.Chain.LiebRobinson` are specializations, to the path graph and to
the induced path graph, of one graph statement proved from the shared
propagation theory in QICLean's `ManyBody.Dynamics`. Their initial support may meet several connected
components; infinite distance gives exact commutation. `LineDomainGraphGeometry`
uses the component paths of QICLean's `Algebra.Combinatorics.IntegerHasseGraph` and the extended-distance
comparisons in QICLean's `Algebra.Combinatorics.GraphDistanceTransport` to bound each finite-radius
sphere by two sites. This supplies the growth bound for domain localization.

The snake order of a rectangle and the edge boundary of its prefixes are QICLean's
`ManyBody.Sites.Lattice.SnakeOrder`, over the open rectangle geometry of
`ManyBody.Sites.Lattice.Rectangle`.
`PEPS.AreaLaw.SnakeGridApproximation` combines its cut-width bound with the
lattice marginal tail and the sequential truncation of `MPS.Tensor.VaryingBond`,
and instantiates the uniform area-law premise with `PEPS.AreaLaw.AreaLawTheorem`.
The chain modules do not import these square-grid modules, and the lattice layer
remains independent of both tensor-network layers.

`PiAlgebra` provides related algebraic formulations. `PEPS` contains the
two-dimensional injective and normal-tensor developments. `QCA` contains the
quasi-local and cellular-automaton layer. `Spectral` contains MPS-specific
transfer-operator gap and overlap-decay results built on QICLean's spectral
theory.

In `PEPS.Approximation`, `TNLean.PEPS.PairEffect.SourceCircuit.partySelector`
is replaced by `QuantumCircuit.Party.partySelector` (QICLean), since selecting a party
depends only on equality of owner labels. The predicate remains $q=p$ on an
arbitrary type of labels. `WordOwnerRestriction` imports `PartySelector` and
uses this generic definition. Older chronological sources must adopt it and
remove the duplicate selector in `ChronologicalLocality` when integrated;
that adoption is separate from the present owner-restriction identities.

## Preparation algebra and convergence

`MPS.Core.PhysicalMatrix` owns the tensor-to-physical-matrix reshape, its inverse,
physical-rotation compatibility, and Gram/transfer entry identities. These are
MPS-typed finite-dimensional algebra; they do not depend on polar decomposition,
canonical gauges, or preparation circuits. `Preparation.BlockedPolar` adds polar
factors, and `Preparation.ApproximatingState` adds spectral convergence. See the
[physical-matrix ownership audit](audits/2026-10-04_physical_matrix_core.md).

`MPS.Preparation.FixedPointPairState` contains the concrete fixed-point tensor,
cyclic pair states and their algebraic identities. `BlockIsometryState` owns the
existing finite-configuration contraction identities used by its block-state
maps. `BlockStatePreparation` assembles the pair and block-unitary layers.
These interfaces do not import the normal-gauge construction.

The original `FixedPointPairs`, `ApproximatingState`, and `DepthUpperBound`
modules retain their public declarations and import the lower interfaces.
They add the spectral convergence, normal-state approximation, or uniform-state
identification that needs the higher theory. See the
[dependency audit](audits/2026-10-04_preparation_algebra_dependency_extraction.md)
for the initial extraction. `InhomogeneousPreparation` and `ShortChainPreparation`
import `BlockStatePreparation` directly; their partial-isometry, sequence and
exact-preparation consumers therefore avoid normal-gauge construction as well.
`MPS.Overlap.Basic` owns `normalizedMPVState` and its unit-norm theorem alongside
`mpvState`; `ApproximationError` uses and re-exports them. No normalization
assumption is needed merely to define the vector. See the
[consumer audit](audits/2026-10-05_inhomogeneous_preparation_imports.md).

## Physical coordinates and changes of register labels

The PEPS physical-coordinate development uses one register $\mathbb C^{d_p}$
for each party in the prescribed order. `FamilyPhysicalReadout` retains these
actual dimensions, the standard tensor basis, and the original physical and
private register lists. A common dimension is the specialization $d_p=d$;
it does not require a second physical-coordinate construction.

The former `PhysicalReadout` module and the following constant-specific
statements are removed after their mathematical consumer in
`SourceOnlyReduction` uses that constant family. The original party ordering,
its coverage, the normalized product input, the error budget and the actual
regional partial trace are preserved. Empty party sets, zero dimensions and
the terminal scalar factor are still included. The removed declarations were
in `TNLean.PEPS.PairEffect`; the retained ones are in QICLean's
`QuantumCircuit.Party`.

| Removed declaration | Retained family construction or dimension argument |
| --- | --- |
| `physicalLayout` | `familyPhysicalLayout (fun _ ↦ d)` |
| `physicalListBasis` | `familyPhysicalListBasis (fun _ ↦ d)` |
| `labelledPhysicalBasis` | `familyLabelledPhysicalBasis (fun _ ↦ d)` |
| `physicalOutputLayout` | `familyPhysicalOutputLayout (fun _ ↦ d)` |
| `labelledPhysicalReadout` | `familyLabelledPhysicalReadout (fun _ ↦ d)` |
| `physicalLayout_owners` | `familyPhysicalLayout_owners (fun _ ↦ d)` |
| `card_regionalPhysicalIndex` | `card_familyRegionalPhysicalIndex (fun _ ↦ d)` |
| `regionalPhysicalIndexEquiv` | `familyRegionalPhysicalIndexEquiv (fun _ ↦ d)` |
| `regionalPhysicalReadout` | `familyRegionalPhysicalReadout (fun _ ↦ d)` |
| `norm_regionalPhysicalReadout_le_one` | `norm_familyRegionalPhysicalReadout_le_one (fun _ ↦ d)` |
| `regionalPhysicalReadout_apply` | `familyRegionalPhysicalReadout_apply (fun _ ↦ d)` |
| `finrank_regionalPhysicalSpace` | The dimension of the finite-coordinate Euclidean space, computed from its standard basis and `card_familyRegionalPhysicalIndex (fun _ ↦ d)` |
| `restrict_physicalLayout` | `restrict_familyPhysicalLayout (fun _ ↦ d)` |
| `finrank_physicalLayout` | `Module.finrank_eq_card_basis` applied to `familyPhysicalListBasis (fun _ ↦ d)`; its position index set has cardinality $d^{|\mathbf p|}$ |
| `finrank_restrict_physicalLayout` | `finrank_restrict_familyPhysicalLayout (fun _ ↦ d)`, whose product is $d^{|A|}$ |
| `restrictedPhysicalBasis` | `familyRestrictedPhysicalBasis (fun _ ↦ d)` |
| `familyPhysicalLayout_const` | No comparison is needed when the constant case uses the same family construction |

`filteredPartyEquiv` and `length_filter_region` move unchanged into
`FamilyPhysicalReadout`. They continue to describe the same complete ordering
without repetitions and its selected parties. No alias of a removed
constant-specific declaration is retained.

Equal-register memory identities belong to `LayoutEqualityCoordinates`;
restriction after an owner map belongs to `OwnerMemoryTransport`. The source
input and affected-output developments import these elementary statements
instead of declaring them again. `WordEvaluationTransport` retains its
separate theorem about evaluating a word after identifying both register
lists and its input vector. An equality of memory vectors alone does not
express that assertion.

These changes retain the physical dimensions and coordinate order used in
*Polynomial PEPS approximation of gapped square-grid ground states*, proof of
Theorem 5.2. They do not establish the identification of the sampled operator
with a contraction of local tensors.

## Corrected source coordinates and vectors

`PEPS.Approximation.SourceCircuitSourceOrder` owns the paired Schmidt
coordinates at the selected original source occurrences, alongside their
coordinate dimensions. These finite index sets are independent of the Gaussian
source law. `SourceInputPartition` owns the joint vector of the selected sources
and the equality showing that changing unselected positions leaves this vector
unchanged. The corrected endpoint frames and corrected Schmidt input identities
use these elementary constructions; they do not require the Gaussian physical
error estimate merely to identify their coordinates or source vectors.

`CorrectedSourcePartition` owns `Word.IsTensorPartitioned`, formerly
`Word.HasTensorPartition`: after grouping a Boolean owner map, the operator
factors into two allowed source-free local words of norm at most one, with
equality on the entire input memory. In `CorrectedInputReordering`,
`SourceCircuit.hasTensorPartition_reordered_partial` and
`SourceCircuit.hasTensorPartition_prepared_reordered_partial` become
`SourceCircuit.isTensorPartitioned_reordered_partial` and
`SourceCircuit.isTensorPartitioned_prepared_reordered_partial`, respectively.
In `LocalSchmidtOutput`, `Word.hasSchmidtOutput_of_hasTensorPartition` becomes
`Word.hasSchmidtOutput_of_isTensorPartitioned`. All consumers, including
`CorrectedSchmidtOutput`, and the corresponding blueprint tags use these names.
The hypotheses and proofs are unchanged except for identifier substitutions;
reversing those substitutions recovers the original mathematical declarations.
No otherwise-dead compatibility alias is retained after migrating all
consumers, in accordance with the repository policy.

## PEPS tensor-memory identifications

`PEPS.Approximation.UnitMemoryCoordinates` identifies an empty final tensor
memory with the scalar field. Its theorem
`Layout.memCongr_append_nil_appendIso_symm_tmul` states that adjoining a scalar
and identifying the empty final register list gives scalar multiplication on
the preceding memory. The spectator-register construction in `WordAppendTail`
uses this theorem directly. Its former private copy `appendIso_nil_tmul` is
removed; no public declaration is removed or renamed.

## Archive exclusion

`TNLean/Archive/` is intentionally outside the production manifest and is not
imported by `TNLean.lean`. It contains retired, documentary, or alternate
routes retained for reference rather than active downstream use. In particular,
the old root documentation singled out the alternate CFII periodicity proof
`TNLean.Archive.BlockingPeriodicityCFII2` and the documentary separation
counterexample `TNLean.Archive.BlockSepCounterexample`; the archive now also
contains the documented Perron--Frobenius counterexamples. See
`TNLean/Archive/README.md` for the current archive policy and replacement paths.

## Size policy

A Lean file has at most 1000 lines, `TNLean.lean` excepted. Split by mathematical content and
name the parts by concept.
