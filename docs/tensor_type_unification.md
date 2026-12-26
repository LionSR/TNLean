# One tensor type

A matrix product tensor is one type, over a physical basis type and a bond basis type:

```lean
abbrev MPTensor (α : Type u) (β : Type v) : Type (max u v) := α → Matrix β β ℂ
abbrev MPSTensor (d D : ℕ) := MPTensor (Fin d) (Fin D)
abbrev MPOTensor (d D : ℕ) := MPTensor (Fin d × Fin d) (Fin D)
```

`MPSTensor` and `MPOTensor` are named special cases; their facts follow by unfolding, which is what
the rule against dual systems in [`many_body_circuit_architecture.md`](many_body_circuit_architecture.md)
allows. The definitions are in `TNLean/MPS/Tensor.lean` and `TNLean/MPS/Operator/Defs.lean`. How the
earlier types were merged into this one is in the history of this file.

## The type

`MPTensor` is an abbreviation, not a structure: a tensor is a finite Kraus family, and every
statement of QICLean about a family `ι → Matrix n n ℂ` applies to it without a coercion.

The letters are square. This is what a translation-invariant network needs: words multiply, and the
periodic coefficient is a trace. Chains with varying bond dimension have rectangular letters and are
a second object (see Chains).

- Operations that see only a family of operators on one space are QICLean's and are not defined
  again: `Kraus.evalWord`, `Kraus.reindexPhysical`, `Kraus.wordSpan`, `Kraus.cumulativeSpan`,
  `Kraus.IsInjective`, `Kraus.IsNBlkInjective`, `Kraus.IsNormal`, `Kraus.mapLM`, `Kraus.block`.
- Operations that combine bond spaces, or read the family as a state or an operator on a chain, are
  tensor-network notions and are TNLean's: `mpv`, `mpo`, `actTensor`, `mulTensor`, direct sums, bond
  reindexing, gauges, `MPTensor.blockOp`.

## Operator tensors

The physical basis of an operator tensor is a product, ket × bra, and its letters are `M (i, j)`.
Every statement about tensors applies to it, so no conversion to a tensor over `Fin (d * d)` exists.
`MPOTensor.evalWord` takes a ket word and a bra word; the module `MPS/Operator/PairAlphabet` relates
it to `Kraus.evalWord` on the paired word, and `mpo` to `mpv`.

The vertical tensor of `M : MPOTensor d D` is `verticalTensor M : MPOTensor D d`, on the bond pairs
`Fin D × Fin D`.

## Blocking

Blocking `L` sites changes the physical basis to the words `Fin L → α`; it never passes through
`Fin (d ^ L)`. A state is blocked by `Kraus.block`, an operator tensor by `MPTensor.blockOp`, whose
physical basis is `(Fin L → α) × (Fin L → α')` and hence again a product. With words as letters, a
tensor is injective on blocks of `L` sites exactly when its blocked tensor is injective, by
definition, and the transfer map of the blocked tensor is a power of the transfer map.

The remaining index arithmetic is on the sites of a chain, `Fin (N * L)`, where it belongs.

## Chains

One evaluation serves every chain with site-dependent tensors: `Kraus.Chain.eval`, with rectangular
letters, a physical basis per site and a bond basis per bond. The bases are indexed by `ℕ` and not
by `Fin (n + 1)`, because the recursion shifts the index, and over `ℕ` the shift needs no transport.
`MPSChainTensor α β n` is the case of constant bases; `OBCChainTensor` and `VaryingBondChain` carry
the bond dimensions of open and periodic chains and evaluate through `Kraus.Chain.eval`.

## Instances and namespaces

- Definitions take exactly the instances their bodies need: `[Fintype β] [DecidableEq β]` for word
  evaluation, `[Fintype α]` for the transfer map and stacking. Decidable equality on the physical basis
  is obtained in proofs by `classical`.
- Dot notation unfolds abbreviations in one direction only: a term of type
  `MPTensor (Fin d) (Fin D)` does not see the namespace `MPSTensor`.
- `KrausFamily` lives in `Type`, so a tensor is bundled into one only over bases in `Type`; tensor
  statements do not need the bundle.

## Deliberately not generalized

- The scalars are `ℂ`, the bases are finite, and operators are matrices on basis types.
- The sites of a chain are `Fin N`.
- Statements whose proofs use the dimension as a number (quantum Wielandt bounds in `D` and `d`,
  Perron–Frobenius arguments indexed by `Fin D`) stay at `Fin d` and `Fin D`. They apply to any
  `MPTensor α β` through `Fintype.equivFin`, as theorems, not as a second type.
- Isometry trees and staircase preparations are circuits of isometries, not matrix product tensors.
- `TNLean.PEPS.Tensor G d` is a different object: vector-valued tensors on an arbitrary graph,
  contracted by a sum over all bond configurations, with no word structure and no transfer map. Its
  relation to an MPS on a cycle is a construction with a theorem comparing the states.
