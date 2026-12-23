# Sites, Hamiltonians and circuits: the layers between channels and tensor networks

This document fixes the architecture of everything between single-system channel theory and tensor
networks: finite tensor products indexed by sites, local Hamiltonians, and circuits. These layers
are QICLean's, in `QICLean/ManyBody` and `QICLean/Circuit`; TNLean instantiates them. The interfaces
that TNLean uses are listed in [`circuit_channel_architecture.md`](circuit_channel_architecture.md),
and the layers of TNLean itself in [`library_layers.md`](library_layers.md).

The definitions were once in the directories `TNLean/Circuit` and `TNLean/Lattice`, which no longer
exist. The plan by which they were redesigned and moved, with the record of each step, is in the
history of this file.

## Principles

1. **A layer is defined by the objects its statements mention**, not by the
   paper or proof a module was written for. A declaration lives in the lowest
   layer whose objects suffice to state it.
2. **Imports point downward.** Two layers at the same height do not import each
   other; what both need moves down.
3. **Each object has one definition** (see No dual systems). A second type for
   the same object, with lemmas translating between the two, is a defect, in
   one repository or across the two.
4. **A directory is a layer or a part of one, and its namespace says so.** A
   directory name states the objects, never a proof technique or a source.
5. **Statements are as general as their layer** (see Generality); special
   cases are instances.
6. **The import order is checked by a script** (see Enforcement).

## No dual systems

This is the rule the others serve. Two systems for one object cost more than
twice one: every lemma is proved twice, every consumer chooses, and lemmas
translating between the two spread through the code.

- **Test.** Two things are a dual system if some lemma has to be proved for
  each of them. A named special case passes the test only if its facts follow
  by unfolding it to the general definition.
- **Pass-throughs are deleted.** A declaration whose whole body applies another
  declaration to its own arguments is the same statement under a second name;
  its callers use the target.
- **Bridges are not repaired.** A lemma or module translating between two
  formulations of one object disappears when the formulations become one. A
  module named for a bridge that relates two different objects is a theorem
  and is renamed for what it proves.
- **No layer exists only to forward to the layer below.**
- **One definition per notion.** A source's formulation is honoured by a
  theorem whose statement is the source's, with exactly the source's
  hypotheses, not by a predicate per source. A second predicate that is an
  abbreviation of another, or equivalent to it with no hypothesis, is deleted
  and the equivalence becomes a characterization theorem. One that is
  equivalent only under a hypothesis becomes a clause of the source's
  proposition, stated as an equivalence under that hypothesis. One that is not
  equivalent is a different notion and keeps a name that says how it differs.

Two named special cases remain on purpose: `mpvSubmodule A N` for the line of `mpv A`, and
`reducedBlockState` for the reduced state of consecutive sites of a periodic matrix product
operator.

## Layers

```mermaid
flowchart BT
  A["Matrices, channels, entropy of one or two systems<br/>QICLean: Algebra, Analysis, Spectral, Channel, Kraus, Entropy"]
  S["Sites<br/>finite tensor products, supported operators, placement, partial trace"]
  D["Dynamics<br/>interactions, evolution under supported terms, Lieb–Robinson"]
  H["Hamiltonians<br/>ground spaces, gaps, filters, truncation, low energy"]
  G["Gates<br/>two-level, controlled, permutation gates on any index type"]
  C["Circuits<br/>layers, circuits, resources; unitary, channel, measurement, port models"]
  P["Party calculus<br/>registers with owners, distributed gates"]
  T["Tensor networks<br/>TNLean: MPS, PEPS, QCA"]
  A --> S
  A --> G
  S --> D
  D --> H
  S --> C
  G --> C
  C --> P
  H --> T
  C --> T
  P --> T
```

| Layer | Objects | Defining types | Directory | May import |
|---|---|---|---|---|
| Sites | a finite tensor product `⊗_v ℂ^{X_v}` and its regions | a system `X : V → Type*` of finite basis types, its configurations and those of a region; `supportedOperators X D`; the placement `K ↦ K ⊗ 1`; the partial trace onto a region; product vectors | `QICLean/ManyBody/Sites` | matrices, channels |
| Dynamics | a family of terms with supports, and the evolution it generates | `Interaction X T` (terms `term i ∈ supportedOperators X (T i)`, supports a parameter) and its `hamiltonian`; the evolution is `Matrix.hermitianUnitaryPath`, with the Heisenberg picture, commutator bounds on a graph and `graphBall` | `QICLean/ManyBody/Dynamics` | Sites |
| Hamiltonians | spectral properties of an interaction on a finite set of sites | `groundSpace` and the one gap predicate `IsGapped`, stated for any matrix; spectral and Gaussian filters, truncation, low-energy bases; the models as choices of sites and supports | `QICLean/ManyBody/Hamiltonian` | Sites, Dynamics |
| Gates | unitaries on a finite basis, with no sites | two-level and Givens words, controlled elements, dilations, amplification | `QICLean/Circuit/Gate` | matrices |
| Circuits | a geometry of cells on a set of sites, and operations layered on it | `Geometry`, `Layer`, `Circuit`, its Kraus family, depth and gate count | `QICLean/Circuit` | Sites, Gates |
| Party calculus | registers with owners | one syntax of local maps, sources and gates | `QICLean/Circuit/Party`; the uses specific to tensor networks are in `TNLean/Network`, `MPS/AreaLaw`, `PEPS/Approximation` | Sites, Circuits |

Circuits and Hamiltonians are siblings. A circuit statement never needs an
interaction, and a Hamiltonian statement never needs a layer; the permutation
of sites and the site-supported projections that both use belong to Sites.

The structure `Interaction` lives in Dynamics, not in Hamiltonians, so that
every statement about the evolution and every statement about the spectrum
spells the Hamiltonian the same way, as `Φ.hamiltonian`. A lemma stated at
the bare sum `∑ i, h i` would be a second spelling that `rw` cannot match
against the first. Hermiticity, norm bounds, range and degree are hypotheses,
not fields. A gap is `IsGapped H E₀ Δ`, whose ground space is nonzero. The
eigenvalue dichotomy and the unique gapped ground state (the hypotheses
`‖Ω‖ = 1`, `IsGapped H E₀ Δ` and `groundSpace H E₀ = span {Ω}`) are theorems
about it, not further predicates. An eigenvalue bound that does not assert a
ground state is a hypothesis, not a gap.

Quantum simulation and many-body theory are stated over these layers.

- Ground states, gaps, frustration-freeness, thermal states and the models
  (Heisenberg, transverse-field Ising, AKLT) go in Hamiltonians, as
  instances of `Interaction`.
- Time evolution, quasi-adiabatic continuation and the consequences of the
  Lieb–Robinson bound go in Dynamics.
- Product formulas, simulation error bounds and simulation by circuits go on
  the circuit side, which imports Hamiltonians and Dynamics, so that imports
  keep pointing one way.

### Sites

- One support notion: the `*`-subalgebra `supportedOperators X D` of the matrix
  algebra, with membership unfolding to the matrix-entry condition. Closure
  under sums, products, adjoints, powers and functional calculus comes from the
  subalgebra, with no reference configuration. The span of product operators
  is a theorem about this subalgebra, not a second definition.
- One placement of a regional matrix as `K ⊗ 1`, along a region (`place`) or
  along an injection of sites (`placeAlong`).
- One partial trace onto a region, `ManyBody.regionExpectation`.
- Regions are `Finset V` everywhere: supports, placements, cells and light
  cones use one type, and no statement converts between two.

### Circuits

A *geometry* `Geometry S` is a family of cells, finite sets of sites on which one gate may act,
each with a cost: the bonds of a ring, the edges of a graph, the windows of a chain, or the wires
owned by one site at cost `0`. A `Layer Γ G X Y` from the system `X` to the system `Y` has a gate on
each of finitely many pairwise disjoint cells and a finite Kraus family at every other site. A
`Circuit Γ G X Z` is `done X`, or `step L next` with a layer `L` and a circuit `next` that may depend
on the outcome of `L`.

A circuit is data. Its Kraus family, its map on matrices, its depth, its gate count and the number
of gates meeting a given site are functions on it, defined once. Every statement "of depth `T`"
means `depth ≤ T`, so monotonicity is free; layers are listed in the order applied. Identity,
composition, trace preservation and the backward light cone are proved once.

Every circuit model is a restriction of this one definition:

| Model | In the core |
|---|---|
| unitary depth circuits | every Kraus family has one unitary member; `X = Y` |
| channel circuits | no branching (`next` constant) |
| local channel protocols | no branching; onsite families change the dimension, free of cost |
| bounded-dimension protocols | the same with a bound on the size of every intermediate basis |
| fixed-register words | the same with the system constant in time |
| physical ports | sites are wires; cells are the wires of one site (cost 0) and pairs of neighbouring ports (cost 1) |
| measurement rounds, adaptive protocols | onsite families `|j⟩⟨j|`, with `next` depending on the outcome |
| pair and window products | unitary circuits on the open-chain geometry, measured by gate count |

The theorems relating models stay theorems: compiling a bounded protocol to
physical ports, removing measurements, and trading gate count for depth are
statements about two restrictions of `Circuit`, not about unrelated inductive
predicates.

Inside `QICLean/Circuit`, imports point down the list:

| Directory | Content |
|---|---|
| `Gate` | unitary words on a finite basis: two-level and Givens words, controlled elements, dilations, amplification |
| `Geometry` | cells on a set of sites: ring, graph edges, wires of a site |
| `Core` | `Layer`, `Circuit`, Kraus family and map, depth and gate count, identity, composition, trace preservation, light cone |
| `Model` | the restrictions: unitary, channel, bounded dimension, measurement and adaptive, gate count with clean workspace |
| `Compile` | theorems between two models: universality, routing, register encoding, compilation to ports, dilation |
| `Protocol`, `Algorithm` | named constructions: teleportation, GHZ preparation, the quantum Fourier transform |
| `Party` | the party calculus |

## Generality

Each layer fixes how general its statements are. A definition or lemma is
stated at the generality of its layer; a chain, a ring, a square lattice, one
local dimension, a unitary gate are *instances*, obtained by definitional
unfolding, never separate definitions. A lemma whose proof does not use the
special structure is not stated with it.

| Axis | Required generality |
|---|---|
| Sites | any finite type `V`, not `Fin N` or a finite subset of `ℤ × ℤ` |
| Local spaces | any finite basis type at each site, `X : V → Type*`, not one `Fin d` for all sites |
| Regions | any finite set of sites, as one type `Finset V` |
| Geometry | any family of cells, any graph |
| Operations | finite Kraus families between two systems, so rectangular and non-unitary |
| Interactions | terms indexed by any type, with any supports |
| Resource bounds | upper bounds, not exact depths |
| Vectors | one representation per layer |

Three things are deliberately not generalized: the scalars are `ℂ`, every
space is finite-dimensional, and operators are matrices on basis types.

Basis *types* at the sites have the widest effect. A site
with a qudit and an ancilla has basis `Fin d × Fin a`, a block of `k` sites has
basis `Fin k → Fin d`, a site holding several wires has the configurations of
its wires, and none of them is re-encoded as `Fin` of a product.

The specific theorems stay specific. An area law on the chain is a statement
about `Fin L`; the lemmas it uses about supports, filters and truncations are
stated for any sites, and are then the same lemmas the two-dimensional proof
uses.

## Where a declaration goes

Read the statement, not the proof, and take the first line that applies:

1. It mentions a tensor network (a tensor with bond indices, a transfer map of
   a tensor, a bond dimension) → TNLean, in the directory of that network.
2. It mentions a layer, a depth, a gate count, a measurement outcome or a
   register owner → Circuits, or the Party calculus if it has owners and no
   geometry.
3. It mentions an energy, a ground space or a gap → Hamiltonians; it
   mentions an interaction or a time evolution and needs only the terms and
   their supports → Dynamics. A statement comparing a circuit with an
   evolution → Circuits.
4. It mentions sites, regions or supports → Sites.
5. Otherwise it is about matrices on arbitrary finite index types → the
   existing QICLean directories (or Gates for unitary words).

A module written for one proof is split along these lines; its general lemmas
go down, and only the statements that carry the proof's own objects stay with
the proof. A proof-specific module that fits rule 2–4 but has no second use
stays in TNLean next to its consumer until it has one. One exception to these
rules: the area laws of `MPS/AreaLaw` and `PEPS/AreaLaw` stay in TNLean with
the modules of their own arguments although their statements mention no tensor
network (see "The area laws" in `library_layers.md`).

## Repository boundary

QICLean owns every layer below tensor networks. TNLean owns tensor networks
and the proofs about them. A QICLean module never mentions a tensor network.
A TNLean module never defines a support predicate, a placement of a local
operator, a Hamiltonian structure or a circuit model; it instantiates the ones
in QICLean. Each QICLean change is followed by a TNLean pull request that moves
the pin and deletes what was replaced, with no copy and no alias left behind.

## Directories and namespaces

- Namespaces follow the layers: `ManyBody` for Sites, Dynamics and
  Hamiltonians, `QuantumCircuit` for Gates, Circuits and the Party calculus.
  The namespace `Entropy` keeps entropy.
- A directory holds at most about forty modules at its top level; beyond that
  it is divided by object, not by proof stage.
- A module holds one coherent interface. A module of one lemma is merged into
  the module that defines the object the lemma is about.

## Enforcement

`scripts/check_import_layers.py`, run in CI through `scripts/check_policies.sh`, checks the order of
the layers of TNLean, rejects a cycle between the subdirectories of a directory, and rejects an
import of a module under `Examples` from outside such a directory. There is no list of exceptions.
QICLean runs its own copy of the check for the layers above. Pass-through declarations, whose whole
body applies the declaration of the same name in another namespace to their own arguments, are
removed by review.
