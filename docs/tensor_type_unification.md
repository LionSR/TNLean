# One tensor type: design and migration

Status, 2026-11-30: T.1, T.2, T.3, and T.4 are done. This document carries out
steps T.1–T.4 of `many_body_circuit_architecture.md` ("One tensor type over a physical and a
bond basis type"; "the `toMPSTensor` conversion and the definitions of `blockTensor` are swept;
blocking becomes a change of basis type"). It applies the rules of that document: one
definition per object (No dual systems), statements as general as their layer (Generality),
and the build, switch, sweep, delete method.

What T.1–T.4 established:

- `MPTensor α β := α → Matrix β β ℂ`; `MPSTensor d D` is `MPTensor (Fin d) (Fin D)` and
  `MPOTensor d D` is `MPTensor (Fin d × Fin d) (Fin D)`, with letters `M (i, j)`. The Kraus layer
  of QICLean (including Wielandt theory, `ChoiRankSpan`, `TraceFactorGauge`, and
  `BlockTriangularWord`) is stated over arbitrary index types.
- The definitions of `MPS/Tensor/Defs`, `IsReduction`, `IsDressedProportional`, `mpvOverlap`,
  `IsNormalTensor`, the canonical-form data, `MPVSpace`, `mpvState`, the basis of normal tensors
  and its phase classes, `GroupFamily`, `TwoSiteStandardFormData`, and the QCA layer are stated
  over an alphabet type.
- `MPOTensor.toMPSTensor` and its bridge lemmas are deleted: an operator tensor is a tensor on
  the pair alphabet, and the word-trace lemmas live in `MPS/Operator/PairAlphabet`.
- Every MPS blocking is `Kraus.block` on words (`Kraus.blockTensor` is deleted); every MPO and
  MPU blocking is `MPTensor.blockOp` on paired words `(Fin L → α) × (Fin L → α')` (`MPOTensor.blockTensor`,
  `MPOTensor.blockTwo`, `MPOTensor.numberedBlockKron`, `MPSTensor.directIteratedBlockEquiv`,
  `Kraus.blockPhysDim`, `Kraus.decodeBlockEquiv`, `Kraus.blockedConfigEquiv`, and
  `MPS/Operator/Product/PhysicalBlocking.lean` are deleted).
- The vertical tensor of `M : MPOTensor d D` is `verticalTensor M : MPOTensor D d`, on the bond
  pairs `Fin D × Fin D`; `verticalBNTMPO` is deleted.
- Chain evaluation is unified on QICLean's `ℕ`-indexed `Kraus.Chain.eval` (`MPSChainTensor` is
  generalized to arbitrary `(α, β)` and `OBCChainTensor` / `VaryingBondChain` delegate to
  `Kraus.Chain.eval`; `Kraus.rectangularEval` and `Kraus.rectangularTransfer` are deleted).
- `MPSTensor` and `MPOTensor` remain as named special cases; `OBCChainTensor` lives in
  `TNLean/MPS/Tensor/VaryingBond/VaryingBondOBC.lean`.

All counts were measured by the scripts listed in §6 on TNLean `e8f8dd3202` (5,417 modules
outside `Archive/`) and QICLean `80e0a1782` (1,874 modules). Comments and docstrings are
stripped before counting, so a name mentioned only in prose is not a use.

## 1. The problem

### 1.1 Tensor types

| Type | Definition | Modules | Uses |
|---|---|--:|--:|
| `MPSTensor d D := Fin d → Matrix (Fin D) (Fin D) ℂ` | QICLean `Kraus/Word.lean` | 1,628 (+10 in QICLean) | 10,437 |
| `MPOTensor d D := Fin d → Fin d → Matrix (Fin D) (Fin D) ℂ` | `MPS/Operator/Defs.lean` | 788 | 3,828 |
| `MPSChainTensor d D n := Fin n → MPSTensor d D` (site-dependent, constant bond) | `MPS/Tensor/Chain/Defs.lean` | 63 | 518 |
| `OBCChainTensor d D N` (open chain, bond dimensions `Fin (N+1) → ℕ`, rectangular letters) | `MPS/Tensor/VaryingBond/VaryingBondOBC.lean` | 44 | 442 |
| `VaryingBondChain d D N` (periodic chain, bond dimensions `Fin N → ℕ`) | `MPS/Tensor/VaryingBond/VaryingBondChain.lean` | 20 | 86 |
| `OpenMPSRepresentation`, `IsOpenMPS` (area law; wrap `OBCChainTensor`) | `MPS/Tensor/VaryingBond/OpenMPS.lean` | 134 | 346 |
| `IsometryTree d χ R h n` (tree of isometries `Matrix (Fin n → Fin d) (Fin χ) ℂ`) | `MPS/Preparation/Tree/IsometryTree.lean` | 5 | 46 |
| `TNLean.PEPS.Tensor G d` (graph, bond dimensions `Edge G → ℕ`, vector-valued) | `PEPS/Tensor/Network/Defs.lean` | 113 | 889 |
| `PEPS.Approximation.Tensor q L`, `TwoBlockTensor` | `PEPS/Approximation`, `PEPS/FundamentalTheorem/Injective/TwoInjectiveComparison` | 11 | 59 |
| unnamed `Fin _ → Matrix (Fin _) (Fin _) ℂ` | everywhere | 137 (+100 in QICLean) | 699 (+489) |
| unnamed `Fin _ → Fin _ → Matrix` | everywhere | 51 | 168 |

The QICLean Kraus layer is stated for `Fin d → Matrix (Fin D) (Fin D) ℂ` only: its word
evaluation, spans, injectivity, normality and blocking take `{d D : ℕ}`. It already has a
second word evaluation over an arbitrary bond type, the root-namespace `evalWord` of
`Kraus/MultiBlockWord.lean`, written because the first could not take the bond type
`Σ k, Fin (dim k)`. Only the Kraus map `Kraus.mapLM (K : ι → Matrix n n ℂ)` is general.

### 1.2 Operations defined per type

| Operation | Name(s) | Modules | Uses |
|---|---|--:|--:|
| word evaluation | `Kraus.evalWord` (MPS), `MPOTensor.evalWord` (two words, `0` on unequal lengths), `MPSChainTensor.eval`, `OBCChainTensor.coeff`, `VaryingBondChain.coeff`, `Kraus.rectangularEval`, QICLean root `evalWord` | 495 | 4,594 |
| coefficients | `mpv`, `mpo`, `mpoMatrixEntry` | 327 / 358 / 97 | 1,928 / 2,546 / 145 |
| transfer map | `Kraus.transferMap`, `MPOTensor.transferMap` | 358 | 2,518 |
| conversion | `MPOTensor.toMPSTensor : MPOTensor d D → MPSTensor (d * d) D` | 264 | 1,892 |
| scaled conversion | `MPOTensor.normalizedFlattening` (MPU) | 42 | 288 |
| blocking | see §1.4 | 370 | 3,417 |
| stacking | `mulTensor` (bond `Fin (D₁ * D₂)`), `actTensor` (bond `Fin (D₁ * D₂)`), `tensorProduct` (MPS and MPU), `doubledTensor` | 134 / 64 / 118 / 6 | 712 / 337 / 399 / 66 |
| direct sums | `MPOTensor.directSum` (bond `Fin (D₁ + D₂)`), `blockSum` (MPS and MPO) | 29 / 21 | 108 / 155 |
| reindexing | `reindexPhysical` (5 definitions), `reindexBond` | 77 / 4 | 381 / 13 |
| gauge | `GaugeEquiv`, inline `X * A i * X⁻¹` | 133 | 371 |
| adjoints | `physicalAdjointTensor`, `adjointTensor` | 57 / 6 | 215 / 20 |

### 1.3 The dual-system test

"Two things are a dual system if some lemma has to be proved for each of them."

- The namespace `MPOTensor` holds 3,506 declarations (8,969 with its sub-namespaces). Of
  these, 29 repeat the short name of an `MPSTensor` or `Kraus` declaration because the
  statement had to be proved again for the curried pair alphabet: `evalWord`,
  `evalWord_nil`, `evalWord_cons`, `evalWord_append`, `evalWord_smul`,
  `evalWord_replicate`, `evalWord_reindexPhysical`, `evalWord_tensorProduct`,
  `evalWord_blockSum`, `transferMap`, `transferMap_apply`, `transferMap_pos`,
  `reindexPhysical`, `blockTensor`, `blockTensor_smul`, `blockSum`, `tensorProduct`,
  `tensorProduct_apply`, `IsInjective`, `IsSAL`, `IsZCL`, `mapStar`, `padBond`,
  `physRealize` (with `_mul`, `_spec`, `Left`, `Left_spec`), `siteOperator`.
- 100 declarations carry `toMPSTensor` in their name and 32 carry `normalizedFlattening`:
  they translate between the pair alphabet and `Fin (d * d)`
  (`evalWord_toMPSTensor_ofFn`, `transferMap_eq_toMPSTensor`, `mpo_apply_toMPSTensor`, ...).
- Three chain types (`MPSChainTensor`, 120 declarations; `OBCChainTensor`, 69;
  `VaryingBondChain`, 46) each define their own product along the chain, beside
  `Kraus.rectangularEval` in QICLean.
- Two word evaluations in QICLean (`Kraus.evalWord`, root `evalWord`).

### 1.4 Blockings

Nine declarations are named `blockTensor` (or start with it). Three of them block a tensor;
six transport a structure along a blocking, and are not dual definitions:

| Declaration | What it blocks | Physical basis of the result |
|---|---|---|
| QICLean `Kraus.blockTensor` | MPS tensor | `Fin (blockPhysDim d L)`, decoded by `finFunctionFinEquiv` |
| `MPOTensor.blockTensor` (`MPDO/PhysicalBlocking`) | MPO tensor, ket and bra words separately | `Fin (blockPhysDim d L)` twice |
| `MPSChainTensor.blockTensor` (`Chain/BlockTensor`) | site-dependent chain | `Fin (blockPhysDim d n)` |
| `CPSVCanonicalFormData.blockTensor`, `CPSVCanonicalFormIIData.blockTensor` | canonical-form data | (structure) |
| `SectorDecomposition.blockTensor` | sector decomposition | (structure) |
| `PairCompression.blockTensor` | fusion compression | (structure) |
| `blockTensorCFIIData`, `IsMPUCanonicalFormII.blockTensor` | MPU canonical form II | (structure) |

Four more tensor blockings carry other names: `MPOTensor.blockTwo : MPOTensor d D →
MPOTensor (d * d) D` (98 modules), `chainBlockTensor` and `rectangularBlockTensor`
(`MPS/Preparation`), `flattenedIteratedBlockTensor` (`MPS/Core`). The re-encodings they need
are `blockPhysDim` (228 modules, 2,119 uses), `wordOfBlock`/`decodeBlock`/`decodeBlockEquiv`
(93 modules, 739 uses) and `blockedDoubledIndexEquiv`.

### 1.5 Index arithmetic

In the 2,326 modules that mention a tensor type there are 9,412 occurrences of the
re-encoding vocabulary: `finProdFinEquiv` 3,266, `Fin (a * b)` 2,595, `Fin (blockPhysDim _ _)`
877, `Fin (a + b)` (second summand not a numeral) 655, `modNat` 523, `divNat` 513,
`finSumFinEquiv` 376, `Fin.cast` 308, `Fin (a ^ b)` 155, `finFunctionFinEquiv` 144. By
directory (all modules; directories with at least 40):

| Directory | `finProdFinEquiv` | `divNat`+`modNat` | `Fin (a * b)` | `Fin (a ^ b)` | `Fin (a + b)` | `Fin (blockPhysDim …)` | total |
|---|--:|--:|--:|--:|--:|--:|--:|
| `MPS/MPDO` | 845 | 492 | 767 | 58 | 41 | 51 | 2,497 |
| `MPS/MPU` | 1,032 | 142 | 685 | 0 | 6 | 466 | 2,364 |
| `MPS/Symmetry` | 750 | 73 | 639 | 12 | 289 | 9 | 2,056 |
| `MPS/AreaLaw` | 260 | 14 | 610 | 47 | 44 | 0 | 984 |
| `MPS/Examples` | 136 | 276 | 120 | 0 | 57 | 17 | 694 |
| `MPS/Preparation` | 102 | 1 | 163 | 68 | 60 | 112 | 534 |
| `MPS/ParentHamiltonian` | 25 | 0 | 7 | 0 | 130 | 16 | 249 |
| `MPS/Core` | 112 | 28 | 22 | 0 | 0 | 42 | 221 |
| `MPS/CanonicalForm` | 93 | 4 | 13 | 6 | 9 | 44 | 202 |
| `Algebra` | 28 | 8 | 104 | 0 | 15 | 0 | 192 |
| `MPS/FundamentalTheorem` | 21 | 6 | 20 | 0 | 68 | 4 | 157 |
| `MPS/Periodic` | 0 | 0 | 18 | 0 | 0 | 108 | 127 |
| `PEPS` (top level) | 9 | 10 | 2 | 0 | 1 | 0 | 112 |
| all of TNLean | 3,517 | 1,060 | 3,349 | 200 | 727 | 877 | 10,771 |

Part of this is arithmetic on the sites of a chain (`Fin (N * L)` sites in `N` blocks of
`L`), which is legitimate; the tensor-induced part is the physical `Fin (d * d)`,
`Fin (d ^ L)` and the bond `Fin (D₁ * D₂)`, `Fin (D₁ + D₂)`.

## 2. Design

### 2.1 The type

```lean
universe u v

/-- A matrix product tensor with physical basis `α` and bond basis `β`: one matrix on the
bond space for each physical basis element. As a family of matrices indexed by `α` it is a
finite Kraus family, and every Kraus statement applies to it unchanged. -/
abbrev MPTensor (α : Type u) (β : Type v) : Type (max u v) := α → Matrix β β ℂ

/-- The tensor of local dimension `d` and bond dimension `D`. -/
abbrev MPSTensor (d D : ℕ) := MPTensor (Fin d) (Fin D)

/-- The operator tensor of local dimension `d`: physical basis ket × bra. -/
abbrev MPOTensor (d D : ℕ) := MPTensor (Fin d × Fin d) (Fin D)   -- final form, §2.3
```

The physical and the bond index are arbitrary types, and the letters are square. Square
letters are what a translation-invariant network needs: words multiply, and the periodic
coefficient is a trace. Site-dependent bonds (open chains with varying bond dimension) are a
second object, the chain of §2.7, whose letters are rectangular; a family over sites of
square tensors (`MPSChainTensor`) is its case with constant bases. Isometry trees are a
different network geometry and stay apart (§2.10).

`MPTensor` is an abbreviation, not a structure, for two reasons. The Kraus API applies
without a coercion, and the existing `MPSTensor d D` is then *by definition* the case
`α = Fin d`, `β = Fin D`, so that no statement changes its type at the switch.
`MPSTensor` and `MPOTensor` stay as named special cases after the migration: their facts
follow by unfolding, which is what the dual-system test allows.

### 2.2 What lives where

The tensor *is* an unbundled Kraus family. So the operations that see only a family of
operators on one space stay in QICLean and are generalized there to index types; TNLean does
not define them again. The operations that combine bond spaces, or read the family as a
state or an operator on a chain, are tensor-network notions and live in TNLean.

| QICLean `Kraus` (generalized from `{d D : ℕ}` to `{ι n : Type*}`) | TNLean `MPTensor` |
|---|---|
| `evalWord (K : ι → Matrix n n ℂ) : List ι → Matrix n n ℂ` and its 8 basic lemmas | `mpv`, `mpo` (the periodic vector and operator) |
| `reindexPhysical`, `wordSpan`, `cumulativeSpan`, `IsInjective`, `IsNBlkInjective`, `IsNormal` | `act`, `mul` (stacking, bond `β × β'`) |
| `transferMap := mapLM` (already general) | `directSum` (bond `β ⊕ β'`) |
| `block (K : ι → Matrix n n ℂ) (L : ℕ) : (Fin L → ι) → Matrix n n ℂ` | `blockOp` (blocking an operator tensor) |
| `rectangularEval` with bond *types* (§2.7) | `reindexBond`, `gauge` |

The abbreviation `MPSTensor` leaves QICLean (it names a tensor network; its 10 QICLean
modules state their lemmas for the Kraus family type) and is defined in TNLean beside
`MPTensor`, in a new module `TNLean/MPS/Tensor.lean` imported by `MPS/Tensor/Defs`. QICLean's root
`evalWord` of `MultiBlockWord` is deleted: it is `Kraus.evalWord` at the bond type
`Σ k, Fin (dim k)`.

Core signatures (all type-checked in the prototype, §3):

```lean
namespace Kraus   -- QICLean
variable {ι : Type u} {ι' : Type w} {n : Type v} [Fintype n] [DecidableEq n]
def evalWord (K : ι → Matrix n n ℂ) : List ι → Matrix n n ℂ
def reindexPhysical (f : ι' → ι) (K : ι → Matrix n n ℂ) : ι' → Matrix n n ℂ
def wordSpan (K : ι → Matrix n n ℂ) (N : ℕ) : Submodule ℂ (Matrix n n ℂ)
def IsInjective (A : ι → Matrix n n ℂ) : Prop
def IsNBlkInjective (A : ι → Matrix n n ℂ) (N : ℕ) : Prop
def IsNormal (A : ι → Matrix n n ℂ) : Prop
noncomputable abbrev transferMap [Fintype ι] (A : ι → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ := mapLM A
def block (A : ι → Matrix n n ℂ) (L : ℕ) : (Fin L → ι) → Matrix n n ℂ :=
  fun w => evalWord A (List.ofFn w)
end Kraus

namespace MPTensor   -- TNLean
variable {α : Type u} {α' : Type u'} {α'' : Type u''} {β : Type v} {β' : Type v'}
  {γ : Type w} [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
def mpv (A : MPTensor α β) {N : ℕ} (σ : Fin N → α) : ℂ :=
  trace (Kraus.evalWord A (List.ofFn σ))
def mpo (M : MPTensor (α × α') β) (N : ℕ) : Matrix (Fin N → α) (Fin N → α') ℂ :=
  Matrix.of fun σ τ => mpv M fun k => (σ k, τ k)
def act [Fintype α'] (T : MPTensor (α × α') β) (A : MPTensor α' β') :
    MPTensor α (β × β') := fun i => ∑ j, T (i, j) ⊗ₖ A j
def mul [Fintype α'] (M : MPTensor (α × α') β) (N : MPTensor (α' × α'') β') :
    MPTensor (α × α'') (β × β') := fun p => ∑ j, M (p.1, j) ⊗ₖ N (j, p.2)
def directSum (A : MPTensor α β) (B : MPTensor α β') : MPTensor α (β ⊕ β') :=
  fun i => Matrix.fromBlocks (A i) 0 0 (B i)
def blockOp (M : MPTensor (α × α') β) (L : ℕ) :
    MPTensor ((Fin L → α) × (Fin L → α')) β :=
  Kraus.reindexPhysical (Equiv.arrowProdEquivProdArrow (Fin L) _ _).symm (Kraus.block M L)
def reindexBond [Fintype γ] [DecidableEq γ] (e : β ≃ γ) (A : MPTensor α β) : MPTensor α γ :=
  fun i => Matrix.reindex e e (A i)
def gauge (X : GL β ℂ) (A : MPTensor α β) : MPTensor α β :=
  fun i => (X : Matrix β β ℂ) * A i * ((X⁻¹ : GL β ℂ) : Matrix β β ℂ)
end MPTensor
```

(The prototype states `block` in the namespace `MPTensor`; in the migration it is QICLean's
`Kraus.block`, replacing `Kraus.blockTensor`.)

### 2.3 Operator tensors

An operator tensor is a tensor whose physical basis is a product `α × α'` (ket × bra). Then:

- `toMPSTensor` disappears (deleted in T.2c): the operator tensor *is* a tensor, every MPS statement applies to
  it, and the 100 bridge declarations of §1.3 are deleted or become `rfl`.
- `MPOTensor.evalWord` (two words, `0` on unequal lengths) is replaced by `Kraus.evalWord M`
  on the paired word `List.ofFn fun k => (σ k, τ k)`; `MPOTensor.transferMap` by
  `Kraus.transferMap M`; `mpo` reads the coefficient on the paired configuration.
- Blocking an operator tensor gives the basis `(Fin L → α) × (Fin L → α')`, again an
  operator tensor, so `blockOp` and `blockTwo` (`L = 2`) are one definition.

The final form of `MPOTensor d D` is therefore uncurried, `MPTensor (Fin d × Fin d) (Fin D)`.
The curried form cannot be switched to it by an abbreviation: every application `M i j`
becomes `M (i, j)` (prototype error F2). The script estimates at most 4,565 such
applications in 434 modules (`MPS/MPU` 2,097, `MPS/MPDO` 1,714, `MPS/Symmetry` 642), an upper
bound since it counts every variable bound at the operator type followed by two arguments.
That sweep (T.2a′) is done: `MPOTensor` is uncurried, and `toMPSTensor` is deleted.

### 2.4 Blocking

Blocking `L` sites changes the physical basis to the words `Fin L → α`; it never passes
through `Fin (d ^ L)`. The facts the prototype proves:

```lean
theorem evalWord_block (A : MPTensor α β) (L : ℕ) (ws : List (Fin L → α)) :
    Kraus.evalWord (block A L) ws = Kraus.evalWord A (ws.flatMap List.ofFn)
theorem evalWord_block_ofFn (A : MPTensor α β) (L N : ℕ) (σ : Fin N → Fin L → α) :
    Kraus.evalWord (block A L) (List.ofFn σ) =
      Kraus.evalWord A (List.ofFn fun k : Fin (N * L) => σ k.divNat k.modNat)
theorem block_block (A : MPTensor α β) (L M : ℕ) (σ : Fin M → Fin L → α) :
    block (block A L) M σ = block A (M * L) (fun k => σ k.divNat k.modNat)
theorem isNBlkInjective_iff_isInjective_block (A : MPTensor α β) (N : ℕ) :
    Kraus.IsNBlkInjective A N ↔ Kraus.IsInjective (block A N) := Iff.rfl
theorem transferMap_block [Fintype α] (A : MPTensor α β) (L : ℕ) :
    Kraus.transferMap (block A L) = Kraus.transferMap A ^ L
theorem blockTensor_eq_reindex_block (A : MPSTensor d D) (L : ℕ) :
    Kraus.blockTensor A L =
      Kraus.reindexPhysical (Kraus.decodeBlockEquiv d L) (block A L) := rfl
```

The remaining arithmetic is on the sites of the chain (`Fin (N * L)`), where it belongs.
The 25-line proof of `isNBlkInjective_iff_blockTensor_isInjective` becomes `Iff.rfl`, and the
existing `transferMap_blockTensor` becomes one reindexing of a sum.

The three tensor blockings and the four others of §1.4 become `Kraus.block` (states,
site-dependent chains through §2.7) and `MPTensor.blockOp` (operators). The six structure
transports keep their role, are renamed `.block`, and change type with their tensor.

### 2.5 Stacking, direct sums, bond reindexing and gauge

`act T A` and `mul M N` have bond basis `β × β'`; `directSum A B` has `β ⊕ β'`. The
existing forms are their reindexings along `finProdFinEquiv` and `finSumFinEquiv`, by
definition:

```lean
theorem actTensor_eq_reindexBond_act (T : MPOTensor d D₁) (A : MPSTensor d D₂) :
    MPOTensor.actTensor T A = reindexBond finProdFinEquiv (act (↿T) A) := rfl
```

and the word formula `evalWord_actTensor` (an induction in the library) becomes a corollary
of `evalWord_act` with three rewrites. Bond reindexing, gauge transformations and every
other unital homomorphism of the bond algebra are one lemma:

```lean
theorem evalWord_map (f : Matrix β β ℂ →+* Matrix γ γ ℂ) (A : MPTensor α β) (w : List α) :
    Kraus.evalWord (fun i => f (A i)) w = f (Kraus.evalWord A w)
```

### 2.6 Transfer maps and Kraus families

The transfer map of a tensor is `Kraus.mapLM` of its letters, for every physical basis, so
`MPOTensor.transferMap M = Kraus.transferMap (↿M)` (a sum over the product basis) and the
transfer map of a blocked tensor is a power. A tensor bundles to QICLean's `KrausFamily β β`
as `⟨α, A⟩`, with `(toKrausFamily A).map = Kraus.transferMap A`; tensor statements do not
need the bundle, and `KrausFamily` lives in `Type` (prototype F4), so the bundle exists only
for bases in `Type`.

### 2.7 Chains with site-dependent bases

One open chain type replaces the products of `MPSChainTensor`, `OBCChainTensor`,
`VaryingBondChain` and `Kraus.rectangularEval`: rectangular letters with a physical basis
per site and a bond basis per bond, as in the Sites layer (`X : V → Type`):

```lean
def Chain.eval : {n : ℕ} → (α : ℕ → Type u) → (β : ℕ → Type v) → [∀ i, Fintype (β i)] →
    [∀ i, DecidableEq (β i)] →
    (∀ i : Fin n, α i.val → Matrix (β i.val) (β (i.val + 1)) ℂ) →
    (∀ i : Fin n, α i.val) → Matrix (β 0) (β n) ℂ
```

`Kraus.rectangularEval b A s = Chain.eval (fun _ => Fin d) (fun i => Fin (b i)) A s` and, for
constant bases, `Chain.eval (fun _ => α) (fun _ => β) (fun _ => A) s =
Kraus.evalWord A (List.ofFn s)`; both are proved in the prototype. The bases are indexed by
`ℕ` rather than `Fin (n + 1)`, as in `rectangularEval`: the recursion shifts the index, and
over `ℕ` the shift needs no transport. Bond dimensions bounded by `D` (the `bondDim_le` fields)
become hypotheses on `Fintype.card (β i)`. A periodic chain with varying bonds closes with an
equivalence `β n ≃ β 0`; this is not prototyped.

### 2.8 PEPS

`TNLean.PEPS.Tensor G d` is kept separate. It is a different object: vector-valued tensors on
an arbitrary graph, contracted by a sum over all bond configurations, with no word structure
and no transfer map; the relation to an MPS is a construction, `cycleTensorOfMPS`, with a
theorem comparing the states. The same generality rule applies to it in follow-on F1: physical
bases `V → Type` and bond bases `Edge G → Type` in place of `Fin d` and
`Fin (bondDim e)` (1,012 uses of `Fin (… bondDim …)` in 118 modules).

### 2.9 Universes and instances

- `MPTensor (α : Type u) (β : Type v) : Type (max u v)`. Blocked bases `Fin L → α`, products
  and sums stay in the same universes. `KrausFamily` and the circuit core are in `Type`; this
  restricts only the bundle of §2.6.
- Definitions take exactly the instances their bodies need: `[Fintype β] [DecidableEq β]`
  for word evaluation (the identity matrix and the product), `[Fintype β]` for `mpv` (the
  trace), `[Fintype α]` (resp. `α'`) for the transfer map and stacking (sums over the
  physical basis). No definition takes `[DecidableEq α]`; proofs obtain it by `classical`
  (the prototype's `evalWord_act`, `transferMap_block`). `reindexPhysical` needs no instance
  and is computable (QICLean marks it `noncomputable` without need).
- General lemmas live in the namespace `MPTensor`. Dot notation unfolds abbreviations, so
  `A.block 2` works for `A : MPSTensor d D`; the converse does not hold: a term whose type is
  `MPTensor (Fin d) (Fin D)` does not see the namespace `MPSTensor` (prototype F3). Lemmas
  are therefore moved to `MPTensor` when they are generalized, never left in `MPSTensor`.

### 2.10 Deliberately not generalized

- Scalars `ℂ`, finite bases, matrices on basis types (as in the architecture document).
- Square letters for translation-invariant tensors; rectangular letters only in chains.
- Sites of a chain stay `Fin N`; the arithmetic `Fin (N * L)` of blocked chains stays.
- Statements whose proofs use the dimension as a number (quantum Wielandt bounds in
  `D`, `d`; Perron–Frobenius arguments indexed by `Fin D`) stay at `Fin d`, `Fin D`; they
  apply to any `MPTensor α β` through `Fintype.equivFin`, as theorems, not as a second type.
- Isometry trees (`IsometryTree`) and staircase preparations: they are circuits of
  isometries `Matrix (Fin n → Fin d) (Fin χ) ℂ`, not matrix product tensors.
- PEPS (§2.8).

## 3. What the prototype established

Four modules, `Proto/A_Abbrev`, `B_Blocking`, `C_Stacking`, `D_Transfer`, elaborate with no
error against the oleans of `worktrees/hot-main` (TNLean `414a18fb88`), and a fifth,
`Proto/E_Errors`, records the failures. The prototype works inside the namespace `Proto`, so
that `MPSTensor`, `Kraus.evalWord`, ... resolve to the generalized declarations while the
library is loaded; library code is pasted character for character to test that it compiles
unchanged.

(a) Abbreviations. `Proto.MPSTensor d D = _root_.MPSTensor d D` and the same for
`MPOTensor` are `rfl`. Over the generalized Kraus API (`{ι n : Type*}`), the following
compile verbatim: from QICLean `evalWord_append`, `evalWord_smul`,
`evalWord_reindexPhysical`, `evalWord_conjTranspose`, `wordSpan`, `IsInjective`,
`IsNBlkInjective`, `blockTensor`, `isNBlkInjective_iff_blockTensor_isInjective`; from TNLean
`MPS/Tensor/Defs` `coeff`, `mpv`, `mpv_zero_length` (`simp` still produces `D`),
`mpv_reindexPhysical`, `GaugeEquiv`, `SameMPV`; from `MPS/Operator/Defs` `toMPSTensor`,
`MPOTensor.evalWord`, `evalWord_toMPSTensor_ofFn`, `transferMap`,
`transferMap_eq_toMPSTensor`; from `MPS/Operator/Product/ActionTensor` `actTensor` and the induction
proof of `evalWord_actTensor`. The one forced textual change is a named argument: the body
of `IsNormal` uses `IsNBlkInjective (d := d) (D := D)`, which must become
`(ι := Fin d) (n := Fin D)` (error F1: "Invalid argument name `d`"). The generic and the old
`Kraus.evalWord` are equal (by induction) but not `rfl`, being different constants; hence the
switch *replaces* QICLean's definition instead of adding one.

(b) Blocking. `evalWord_block`, `evalWord_block_ofFn`, `block_block`, `block_one` proved;
`isNBlkInjective_iff_isInjective_block` is `Iff.rfl`; the existing blocking is
`blockTensor_eq_reindex_block` by `rfl`; `MPOTensor.blockTensor M L i j` equals
`block (↿M) L` on the paired ket and bra words, through
`evalWord_ofFn_eq_uncurry : evalWord M (ofFn σ) (ofFn τ) = Kraus.evalWord (↿M) (ofFn fun k => (σ k, τ k))`.

(c) Stacking. `act`, `mul`, `evalWord_act` (induction, closed by `Fin.consEquiv` and
`Fintype.sum_prod_type`), `mpv_act : mpv (act T A) σ = ∑ τ, mpo T L σ τ * mpv A τ`,
`actTensor_eq_reindexBond_act` by `rfl`, the library's `evalWord_actTensor` as a three-rewrite
corollary, `evalWord_map`, `evalWord_reindexBond`, `evalWord_gauge`, `directSum`,
`evalWord_directSum`, `mpv_directSum`.

(d) Transfer maps. `transferMap_block` (power of the transfer map, general basis),
`mpoTransferMap_eq` (MPO transfer map is the transfer map of `↿M`), the library's
`transferMap_blockTensor` derived by one sum reindexing, `toKrausFamily_map`.

(e) Chains. `Chain.eval` with bases indexed by `ℕ`; `rectangularEval_eq` and `eval_const`.

Errors that shaped the design (`Proto/E_Errors.log`):

| | Attempt | Error | Consequence |
|---|---|---|---|
| F1 | `Kraus.IsNBlkInjective (d := d) (D := D) A N` after generalizing | Invalid argument name `d` | the named-argument sweep of T.1b |
| F2 | `M i j` with `M : MPTensor (Fin d × Fin d) (Fin D)` | argument `i : Fin d` expected `Fin d × Fin d` | the operator type cannot switch by abbreviation; `↿M` in the meantime |
| F3 | `A.SameMPV A` with `A : MPTensor (Fin d) (Fin D)` | invalid field: no `Function.SameMPV` | general lemmas go to the namespace `MPTensor` |
| F4 | `⟨α, A⟩ : KrausFamily β β` with `β : Type u` | expected `Type` | the bundle is restricted to `Type`; tensors are not bundled |
| F5 | `↿M : MPSTensor (d * d) D` | type mismatch | `toMPSTensor` cannot become the identity while its type mentions `Fin (d * d)`; it is removed, not redefined |

Also found during the prototype: `Matrix.kroneckerMap_one_one` leaves the bond type of `1`
undetermined at a general type (`DecidableEq ?m` stuck); `Matrix.one_kronecker_one` is the
form to use. Mathlib has no `trace_fromBlocks`; the direct-sum trace is
`Fintype.sum_sum_type` on the diagonal.

## 4. Migration

Each step builds with no `sorry`. "Rebuild" names what the step recompiles; the steps that
rebuild all of TNLean should share one full build with other pending work.

| Step | Repository | Content | Files | Scriptable | Rebuild |
|---|---|---|--:|---|---|
| T.3 | both | Chains: `MPSChainTensor`, `OBCChainTensor`, `VaryingBondChain` onto `Chain.eval` | 63 + 44 + 20 modules | partly | `Chain/Defs` downstream (1,637) |
| T.4 | TNLean | Operator blocking on words (`MPTensor.blockOp`) and QCA over an alphabet type; delete the numbered names `MPOTensor.blockTensor`, `blockTwo`, `MPOTensor.numberedBlockKron`, `MPSTensor.directIteratedBlockEquiv`, `Kraus.blockPhysDim`, `decodeBlockEquiv`, the `Fin` `blockedConfigEquiv`; `MPSTensor`, `MPOTensor` stay as named special cases | MPU, QCA | partly | `Operator/Product/PhysicalBlocking` downstream |

Steps T.1–T.4 are all complete (status above).

## 5. Decisions settled

Decided by T.1–T.4: the general type is `MPTensor α β`; `MPOTensor` is uncurried; MPS blocking
is QICLean's `Kraus.block`; operator blocking is `MPTensor.blockOp`; `KrausFamily` stays in `Type`;
T.1c restated only what consumers needed; chain bases in `Kraus.Chain.eval` are indexed by `ℕ`
(avoiding transports at every recursion step).

## 6. Scripts and prototype

Kept with this proposal (outside the repository until adopted; the sweep script would move to
`scripts/` with T.1b):

- `inventory.py <TNLean root> [<QICLean root>] [--json out]`: the counts of §1.
- `tensor_sweep.py {named-args, to-mps-tensor, mpo-apply, block-tensor} <root>
  [--qiclean …] [--decl-files …] [--apply] [--list]`: dry run by default; `--apply` rewrites
  only the files classified as scriptable.
- `heads_of_to_mps.py <root>`: the consumers of `toMPSTensor` (T.1c scope).
- `rdeps.py <root> <module>…`: number of modules downstream of a module.
- `Proto/A_Abbrev.lean`, `B_Blocking.lean`, `C_Stacking.lean`, `D_Transfer.lean`,
  `E_Errors.lean` (+ `E_Errors.log`) and `check.sh`, which elaborates them against the
  oleans of a built worktree without writing into any `.lake`.
