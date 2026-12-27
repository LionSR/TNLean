# TNLean import structure

`TNLean.lean` imports every module of the library outside `TNLean/Archive`, in alphabetical
order; `scripts/check_policies.sh --fix` updates it. Inside the library, import the modules that
define what you use. `scripts/check_import_layers.py` checks the order of the layers below: its
table `BELOW` lists, for each layer, the layers directly beneath it. It also rejects two
directories that import each other and an import of a worked example from outside `Examples`.

How the layers were chosen, and the division of each into subdirectories, is recorded in
[`library_layers.md`](library_layers.md); the boundary to the circuit theory of QICLean is
described in [`circuit_channel_architecture.md`](circuit_channel_architecture.md).

## The module system

Every file of the library begins, after the copyright comment, with `module`, then the import
lines, the module docstring, and `@[expose] public section`. Three rules follow from this:

* Statements, and the bodies of definitions, may not mention a `private` declaration. Proofs may.
  When only a proof inside the body of a definition uses a private lemma, write it `by exact …`.
* `@[no_expose]` on a definition hides its body from the importing modules. An edit of such a body
  does not rebuild them.
* An edit of a proof or of a docstring rebuilds only the module itself. An edit of a statement or
  of the body of an exposed definition rebuilds every module that imports it.

Hence an import is `public` only when a statement, or the body of an exposed definition, needs it:
that is, when the importing modules need it too. An import that only proofs need is a plain
`import`, after the public ones. The importing modules then neither load it nor are rebuilt when it
changes, and a module that uses a lemma imports the module that states it. When a statement needs
a declaration that is imported privately, Lean names the import to make public. `lake shake
--keep-prefix TNLean` lists the imports that a module does not need; its proposals to import a
module only for the notation or the tactic extensions declared in it can be ignored.

## Layers

TNLean depends on QICLean, which owns general matrix analysis and topology; quantum channels,
entropy, and Schwarz inequalities; quantum Perron--Frobenius and spectral theory; the
channel-generic finite-Kraus and quantum Wielandt APIs; and the sites, dynamics, Hamiltonians and
circuits of many-body systems. It also depends on CSLib for the query-complexity framework (free
monads over a query type, with oracle evaluation and query counting) in which the running time of
the one-dimensional ground-state algorithm is stated.

A layer is defined by the objects its statements mention. Within TNLean, from the bottom up:

| Layer | Objects of its statements | Directly above |
| --- | --- | --- |
| `Tactic`, `Algebra` | No tensor network: tensor-network-facing algebra not owned by QICLean | QICLean, Mathlib |
| `Spectrum` | No tensor network: the restriction preorder on many-party vectors, spectral points, and the packing semiring of sector profiles | `Algebra` |
| `QCA` | Quasi-local algebras and quantum cellular automata on spin chains | `Algebra` |
| `Network` | Contractions of tensors whose links carry their own finite virtual alphabets: on directed multigraphs and their cuts (`DependentBond`), on parties joined by links (`Party`), the distributed operator contraction with its gate labels and sample indices (`DistributedContraction`), the factor at one party from its incident labels (`IncidentFactor`), and its sampled approximation with uniform bounds (`SampledApproximation`) | `QCA` |
| `MPS/Tensor` | `MPSTensor`, words and their traces, gauges, physical reshapes and blocking, chains of site-dependent tensors, direct sums, reductions, local ground spaces | `Network` |
| `MPS/Stacking` | Physical maps on MPS tensors, uniform translation-invariant restriction, superpositions of wire rings, and bin packing as a sufficient condition for conversion | `MPS/Tensor`, `Spectrum` |
| `MPS/Transfer` | The transfer map: fixed points, primitivity and normality, quantum Wielandt bounds, spectra and gaps, overlaps, correlations, irreducibility | `MPS/Tensor` |
| `MPS/Operator` | `MPOTensor` and its periodic operators, products, boundaries, fusion, simple density-operator tensors, matrix product unitaries as operators | `MPS/Transfer` |
| `MPS/CanonicalForm` | Canonical forms, bases of normal tensors, block separation, periodic tensors and their cyclic sectors | `MPS/Operator` |
| `MPS/FundamentalTheorem` | Equality of families of matrix product vectors implies gauge equivalence: single block, sectors, periodic tensors, compression, operator products, refinement | `MPS/CanonicalForm` |
| `MPS/ParentHamiltonian` | Parent interactions and Hamiltonians, ground spaces, gaps, continuity | `MPS/FundamentalTheorem` |
| `MPS/MPDO`, `MPS/MPU`, `MPS/Preparation`, `MPS/AreaLaw`, `MPS/RFP` | Each its own objects; none imports another | `MPS/ParentHamiltonian` |
| `MPS/Symmetry` | Symmetric tensors and gapped interactions, their phases and classes. The class of a gapped ground state that is not a matrix product state rests on the area law for arcs of a ring | `MPS/AreaLaw` |
| `MPS/Examples` | Named models | the six layers of the previous two rows |
| `PEPS/Graph` | Finite graphs, tori, cycles, regions and their boundaries, walks and holonomy; no tensor | `Network` |
| `PEPS/Tensor` | PEPS tensors on a graph, contraction, open and blocked regions | `PEPS/Graph`, `MPS/ParentHamiltonian` |
| `PEPS/Injectivity` | Injective, G-injective, semi-regular and normal tensors, injectivity of regions, flux and charge sectors | `PEPS/Tensor` |
| `PEPS/FundamentalTheorem` | Gauge equivalence and uniqueness on connected graphs, cycles and tori; normal tensors | `PEPS/Injectivity` |
| `PEPS/ParentHamiltonian` | Parent Hamiltonians of injective, G-injective and semi-regular tensors | `PEPS/FundamentalTheorem` |
| `PEPS/AreaLaw` | The area law for gapped ground states of the square grid | `PEPS/ParentHamiltonian` |
| `PEPS/Approximation` | The polynomial PEPS approximation of gapped square-grid ground states | `PEPS/AreaLaw` |
| `PEPS/Examples` | Named two-dimensional models | `PEPS/Approximation`, `MPS/Examples` |

No module of `MPS` imports `PEPS`, and the two area laws are independent: `PEPS/AreaLaw` and
`PEPS/Approximation` import nothing from `MPS/AreaLaw`. What the two share — entropies of regions,
Lieb--Robinson bounds, regional swaps, Gaussian filters, and the snake order of a rectangle — is
QICLean's.

## Preparation algebra and convergence

The finite-dimensional algebra behind the preparation circuits does not depend on the spectral
convergence that the circuits approximate:

- `MPS/Tensor/Physical/PhysicalMatrix` holds the tensor-to-physical-matrix reshape, its inverse, and
  the Gram and transfer entry identities; `BlockedPolar` beside it adds polar factors.
- `MPS/Transfer/RenormalizationFixedPoint` holds the fixed-point pair states
  (`FixedPointPairState`) and the block-state maps (`BlockIsometryState`).
- `MPS/CanonicalForm/FixedPointApproximation` adds the convergence of the approximating state.
- `MPS/Preparation/Circuit/BlockStatePreparation` assembles the pair and block-unitary layers. The
  inhomogeneous and short-chain preparations import it directly and avoid the normal-gauge
  construction.

## Archive exclusion

`TNLean/Archive/` is outside the production manifest and is not imported by `TNLean.lean`. It
contains checked counterexamples that no production module uses; see
`TNLean/Archive/README.md`.

## Size policy

A Lean file has at most 1000 lines, `TNLean.lean` excepted. Split by mathematical content and
name the parts by concept.
