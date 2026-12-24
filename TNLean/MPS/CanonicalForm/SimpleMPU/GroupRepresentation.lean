/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Unitary.Simple
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking
import TNLean.MPS.Operator.PairAlphabet
import QICLean.Algebra.Unitary.MatrixUnitaryBetween

/-!
# Matrix product unitary group representations

This file formalizes the tensor family used in the discussion of matrix product
unitary group representations in arXiv:2502.20257.  Bond dimensions may depend
on the group element.  All operator identities and unitarity statements use
positive chain lengths, matching the paper's convention that the represented
operators act on nonempty chains.

## Main definitions

* `MPOTensor.IsMPUPos`: unitarity on every positive chain length.
* `MPOTensor.GroupFamily`: a group-indexed family of positive-bond-dimension MPO tensors.
* `MPOTensor.GroupFamily.IsRepresentation`: an exact positive-length operator
  representation whose tensors are simple and injective.
* `MPOTensor.GroupFamily.IsRawRepresentation.rep`: the same operators as a Mathlib
  general-linear-group representation of the chain state space.
* `MPOTensor.GroupFamily.block`: simultaneous positive physical blocking.
* `MPOTensor.GroupFamily.operatorRepresentation`: the operators on one chain of positive
  length as a unitary matrix representation, from the operator laws.

## Main results

* `MPOTensor.IsMPUPos.isMPU`: the positive-length convention implies the
  established `IsMPU` predicate.
* `MPOTensor.GroupFamily.IsRepresentation.sameMPV₂Pos_mulTensor`: the tensor
  product representing multiplication generates exactly the same positive-length
  MPV family as the tensor indexed by the product.
* `MPOTensor.GroupFamily.IsRawRepresentation.block`: positive blocking preserves
  the raw representation laws and injectivity.
* `MPOTensor.GroupFamily.IsRawRepresentation.of_isNBlkInjective`: the operator laws together
  with injectivity after blocking `L` sites give a raw representation after that blocking.
* `MPOTensor.GroupFamily.IsRepresentation.block`: positive blocking preserves
  the representation, simplicity, and injectivity.
* `MPOTensor.GroupFamily.IsRawRepresentation.block_common`: for a finite group,
  one explicit positive block makes every tensor in an injective raw
  representation simple.

Source: arXiv:2502.20257, Section "MPU group representations", beginning at
lines 1403--1407.
-/

@[expose] public section

open scoped Matrix

namespace MPOTensor

universe u v

variable {α : Type v} {D : ℕ}

/-- The paper-facing MPU convention: the periodic MPO is unitary on every
nonempty chain.

Source: arXiv:2502.20257, lines 198--209. -/
def IsMPUPos [Fintype α] [DecidableEq α] (U : MPTensor (α × α) (Fin D)) : Prop :=
  ∀ N : ℕ, 0 < N → mpo U N ∈ Matrix.unitaryGroup (Fin N → α) ℂ

namespace IsMPUPos

/-- Positive-length MPU unitarity implies the established all-`N > 1`
predicate. -/
theorem isMPU [Fintype α] [DecidableEq α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPUPos U) :
    IsMPU U :=
  fun N hN ↦ hU N (by omega)

/-- Positive physical blocking preserves unitarity on every nonempty chain. -/
theorem blockOp [Fintype α] [DecidableEq α] {U : MPTensor (α × α) (Fin D)} (hU : IsMPUPos U)
    (L : ℕ) (hL : 0 < L) : IsMPUPos (U.blockOp L) := by
  intro N hN
  rw [mpo_blockOp U L N]
  apply Matrix.reindex_mem_unitaryGroup
    (Kraus.blockConfigEquiv α N L).symm (mpo U (N * L))
  exact hU (N * L) (Nat.mul_pos hN hL)

end IsMPUPos

/-- A group-indexed MPO tensor family with a positive, element-dependent bond
dimension. -/
structure GroupFamily (G : Type u) (α : Type v) where
  bondDim : G → ℕ
  bondDim_pos : ∀ g, 0 < bondDim g
  tensor : (g : G) → MPTensor (α × α) (Fin (bondDim g))

namespace GroupFamily

variable {G : Type u} {α : Type v}

/-- Every bond dimension in a group family is nonzero. -/
instance (F : GroupFamily G α) (g : G) : NeZero (F.bondDim g) :=
  ⟨Nat.ne_of_gt (F.bondDim_pos g)⟩

/-- An exact positive-length MPU representation before simplicity is imposed. -/
structure IsRawRepresentation [Group G] [Fintype α] [DecidableEq α]
    (F : GroupFamily G α) : Prop where
  isMPUPos : ∀ g, IsMPUPos (F.tensor g)
  isInjective : ∀ g, Kraus.IsInjective (F.tensor g)
  operator_one : ∀ N, 0 < N → mpo (F.tensor 1) N = 1
  operator_mul : ∀ g h N, 0 < N →
    mpo (F.tensor g) N * mpo (F.tensor h) N = mpo (F.tensor (g * h)) N

/-- An exact positive-length MPU representation by simple injective tensors.
The operator identities are literal matrix equalities, with no scalar freedom.

The multiplication law comes from arXiv:2502.20257, lines 1403--1407. The
identity law is a standard consequence retained explicitly in this bounded
positive-length interface; it is compatible with the stronger bond-one identity
tensor convention at lines 1933--1937. -/
structure IsRepresentation [Group G] [Fintype α] [DecidableEq α]
    (F : GroupFamily G α) : Prop extends
    IsRawRepresentation F where
  isSimple : ∀ g, IsMPUSimple (F.tensor g)

/-- The operators of a group family on a chain of positive length `N`, as a unitary matrix
representation, given unitarity, the identity law and the multiplication law at positive
lengths. These are the operator laws of arXiv:2502.20257, lines 1403--1407, without the
injectivity clause of `IsRawRepresentation`. -/
noncomputable def operatorRepresentation [Group G] [Fintype α] [DecidableEq α]
    (F : GroupFamily G α)
    (hU : ∀ g, IsMPUPos (F.tensor g)) (hone : ∀ N, 0 < N → mpo (F.tensor 1) N = 1)
    (hmul : ∀ g h N, 0 < N →
      mpo (F.tensor g) N * mpo (F.tensor h) N = mpo (F.tensor (g * h)) N)
    (N : ℕ) (hN : 0 < N) : G →* Matrix.unitaryGroup (Fin N → α) ℂ where
  toFun g := ⟨mpo (F.tensor g) N, hU g N hN⟩
  map_one' := Subtype.ext (hone N hN)
  map_mul' g h := Subtype.ext (hmul g h N hN).symm

@[simp]
theorem operatorRepresentation_coe [Group G] [Fintype α] [DecidableEq α]
    (F : GroupFamily G α)
    (hU : ∀ g, IsMPUPos (F.tensor g)) (hone : ∀ N, 0 < N → mpo (F.tensor 1) N = 1)
    (hmul : ∀ g h N, 0 < N →
      mpo (F.tensor g) N * mpo (F.tensor h) N = mpo (F.tensor (g * h)) N)
    (N : ℕ) (hN : 0 < N) (g : G) :
    (F.operatorRepresentation hU hone hmul N hN g : Matrix (Fin N → α) (Fin N → α) ℂ) =
      mpo (F.tensor g) N :=
  rfl

/-- The periodic operators as a representation in the general linear group of
chain states. This is the same unitary representation, composed with Mathlib's
canonical embedding into the general linear group; injectivity and simplicity
are not needed to construct the operator representation.

Source: arXiv:2502.20257, lines 1403–1407. -/
noncomputable def IsRawRepresentation.rep [Group G] [Fintype α] [DecidableEq α]
    (F : GroupFamily G α)
    (hF : F.IsRawRepresentation) (N : ℕ) (hN : 0 < N) :
    G →* LinearMap.GeneralLinearGroup ℂ ((Fin N → α) → ℂ) :=
  Matrix.UnitaryGroup.embeddingGL.comp
    (F.operatorRepresentation hF.isMPUPos hF.operator_one hF.operator_mul N hN)

/-- The represented linear automorphism acts by the actual periodic operator.
Source: arXiv:2502.20257, lines 1403–1407. -/
@[simp] theorem IsRawRepresentation.rep_apply [Group G] [Fintype α] [DecidableEq α]
    (F : GroupFamily G α)
    (hF : F.IsRawRepresentation) (N : ℕ) (hN : 0 < N) (g : G)
    (v : (Fin N → α) → ℂ) :
    (hF.rep F N hN g).val v = mpo (F.tensor g) N *ᵥ v := rfl

/-- The represented operator preserves natural powers on every nonempty chain.

Source: arXiv:2502.20257, line 1547. -/
theorem IsRepresentation.operator_pow [Group G] [Fintype α] [DecidableEq α]
    (F : GroupFamily G α) (hF : F.IsRepresentation) (g : G)
    (n N : ℕ) (hN : 0 < N) :
    mpo (F.tensor g) N ^ n = mpo (F.tensor (g ^ n)) N := by
  simpa only [SubmonoidClass.coe_pow, operatorRepresentation_coe] using
    congrArg (fun U : Matrix.unitaryGroup (Fin N → α) ℂ ↦
      (U : Matrix (Fin N → α) (Fin N → α) ℂ))
      ((F.operatorRepresentation hF.isMPUPos hF.operator_one hF.operator_mul N hN).map_pow
        g n).symm

/-- The operator representing an element of a finite group has finite order on
any nonempty chain.

Source: arXiv:2502.20257, line 1547. -/
theorem IsRepresentation.operator_pow_orderOf_eq_one [Group G] [Finite G]
    [Fintype α] [DecidableEq α]
    (F : GroupFamily G α) (hF : F.IsRepresentation) (g : G)
    (N : ℕ) (hN : 0 < N) :
    mpo (F.tensor g) N ^ orderOf g = 1 := by
  rw [hF.operator_pow F g (orderOf g) N hN, pow_orderOf_eq_one,
    hF.operator_one N hN]

/-- The multiplication law as exact positive-length equality of matrix product vectors on the
pair alphabet. The chosen injective tensor for `g * h` is placed first,
matching the orientation used by the later rectangular reduction interface.

Source: arXiv:2502.20257, lines 1403--1407. -/
theorem IsRepresentation.sameMPV₂Pos_mulTensor [Group G] [Fintype α] [DecidableEq α]
    (F : GroupFamily G α) (hF : F.IsRepresentation) (g h : G) :
    MPTensor.SameMPV₂Pos (F.tensor (g * h))
      (MPOTensor.mulTensor (F.tensor g) (F.tensor h)) :=
  sameMPV₂Pos_iff_mpo_eq.2 fun N hN ↦ by
    rw [mpo_mulTensor, hF.operator_mul g h N hN]

/-- Simultaneously block every tensor in a group family by `L` physical sites. -/
def block (F : GroupFamily G α) (L : ℕ) :
    GroupFamily G (Fin L → α) where
  bondDim := F.bondDim
  bondDim_pos := F.bondDim_pos
  tensor g := (F.tensor g).blockOp L

private theorem injective_blockOp (F : GroupFamily G α) (g : G)
    {L : ℕ} (hL : 0 < L) (h : Kraus.IsInjective (F.tensor g)) :
    Kraus.IsInjective ((F.block L).tensor g) := by
  rw [block, MPTensor.isInjective_blockOp_iff, ← Kraus.isNBlkInjective_iff_isInjective_block]
  have hOne : Kraus.IsNBlkInjective (F.tensor g) 1 :=
    Kraus.isNBlkInjective_one_of_isInjective h
  simpa using MPTensor.isNBlkInjective_mul_of_isNBlkInjective (F.tensor g) hL hOne

private theorem operator_one_block [Group G] [DecidableEq α] (F : GroupFamily G α)
    (hOne : ∀ N, 0 < N → mpo (F.tensor 1) N = 1)
    {L : ℕ} (hL : 0 < L) (N : ℕ) (hN : 0 < N) :
    mpo ((F.block L).tensor 1) N = 1 := by
  simp only [block]
  rw [mpo_blockOp, hOne (N * L) (Nat.mul_pos hN hL)]
  change (Matrix.reindexLinearEquiv ℂ ℂ
    (Kraus.blockConfigEquiv α N L).symm
    (Kraus.blockConfigEquiv α N L).symm) 1 = 1
  exact Matrix.reindexLinearEquiv_one ℂ ℂ _

private theorem operator_mul_block [Group G] [Fintype α] (F : GroupFamily G α)
    (hMul : ∀ g h N, 0 < N →
      mpo (F.tensor g) N * mpo (F.tensor h) N = mpo (F.tensor (g * h)) N)
    {L : ℕ} (hL : 0 < L) (g h : G) (N : ℕ) (hN : 0 < N) :
    mpo ((F.block L).tensor g) N * mpo ((F.block L).tensor h) N =
      mpo ((F.block L).tensor (g * h)) N := by
  classical
  simp only [block]
  rw [mpo_blockOp, mpo_blockOp, mpo_blockOp]
  change
    (Matrix.reindexAlgEquiv ℂ ℂ (Kraus.blockConfigEquiv α N L).symm)
          (mpo (F.tensor g) (N * L)) *
        (Matrix.reindexAlgEquiv ℂ ℂ (Kraus.blockConfigEquiv α N L).symm)
          (mpo (F.tensor h) (N * L)) =
      (Matrix.reindexAlgEquiv ℂ ℂ (Kraus.blockConfigEquiv α N L).symm)
        (mpo (F.tensor (g * h)) (N * L))
  rw [← map_mul, hMul g h (N * L) (Nat.mul_pos hN hL)]

/-- Positive physical blocking preserves the exact raw representation laws,
unitarity, and injectivity. -/
theorem IsRawRepresentation.block [Group G] [Fintype α] [DecidableEq α]
    (F : GroupFamily G α)
    (hF : F.IsRawRepresentation) (L : ℕ) (hL : 0 < L) :
    (F.block L).IsRawRepresentation where
  isMPUPos g := (hF.isMPUPos g).blockOp L hL
  isInjective g := injective_blockOp F g hL (hF.isInjective g)
  operator_one N hN := operator_one_block F hF.operator_one hL N hN
  operator_mul g h N hN := operator_mul_block F hF.operator_mul hL g h N hN

/-- A family satisfying the positive-length operator laws whose tensors are all injective after
blocking `L` physical sites becomes an exact raw representation after that blocking. This is
the route for families whose tensors are normal but not injective on one site. -/
theorem IsRawRepresentation.of_isNBlkInjective [Group G] [Fintype α] [DecidableEq α]
    (F : GroupFamily G α)
    (hMPU : ∀ g, IsMPUPos (F.tensor g))
    (hOne : ∀ N, 0 < N → mpo (F.tensor 1) N = 1)
    (hMul : ∀ g h N, 0 < N →
      mpo (F.tensor g) N * mpo (F.tensor h) N = mpo (F.tensor (g * h)) N)
    {L : ℕ} (hL : 0 < L) (hInj : ∀ g, Kraus.IsNBlkInjective (F.tensor g) L) :
    (F.block L).IsRawRepresentation where
  isMPUPos g := (hMPU g).blockOp L hL
  isInjective g := (MPTensor.isInjective_blockOp_iff _ L).2
    ((Kraus.isNBlkInjective_iff_isInjective_block _ L).1 (hInj g))
  operator_one N hN := operator_one_block F hOne hL N hN
  operator_mul g h N hN := operator_mul_block F hMul hL g h N hN

/-- Positive physical blocking preserves exact representation laws, unitarity,
simplicity, and injectivity. -/
theorem IsRepresentation.block [Group G] [Fintype α] [DecidableEq α]
    (F : GroupFamily G α)
    (hF : F.IsRepresentation) (L : ℕ) (hL : 0 < L) :
    (F.block L).IsRepresentation :=
  { hF.toIsRawRepresentation.block F L hL with
    isSimple := fun g ↦ (hF.isSimple g).blockOp L hL }

/-- An explicit common blocking length for a finite group-indexed family. -/
noncomputable def commonSimpleLength [Fintype G] (F : GroupFamily G α) : ℕ :=
  ∑ g : G, F.bondDim g ^ 4

private theorem bond_pow_le_commonSimpleLength [Fintype G]
    (F : GroupFamily G α) (g : G) :
    F.bondDim g ^ 4 ≤ F.commonSimpleLength := by
  classical
  simpa only [commonSimpleLength] using
    (Finset.single_le_sum (s := Finset.univ)
      (f := fun x : G ↦ F.bondDim x ^ 4)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ g))

/-- The explicit common simplicity length is positive for a finite group. -/
theorem commonSimpleLength_pos [Group G] [Fintype G] (F : GroupFamily G α) :
    0 < F.commonSimpleLength := by
  classical
  apply Finset.sum_pos'
  · exact fun _ _ ↦ Nat.zero_le _
  · exact ⟨1, Finset.mem_univ _, pow_pos (F.bondDim_pos 1) 4⟩

/-- For a finite group, blocking an injective raw representation at the explicit
positive length `∑ g, (bondDim g)^4` makes every representing tensor simple. -/
theorem IsRawRepresentation.block_common [Group G] [Fintype G]
    [Fintype α] [DecidableEq α] [Nonempty α]
    (F : GroupFamily G α) (hF : F.IsRawRepresentation) :
    (F.block F.commonSimpleLength).IsRepresentation :=
  { hF.block F F.commonSimpleLength F.commonSimpleLength_pos with
    isSimple := fun g ↦
      (hF.isMPUPos g).isMPU.blockOp_isMPUSimple_of_le
        (pow_pos (F.bondDim_pos g) 4) (F.bond_pow_le_commonSimpleLength g)
        ((hF.isMPUPos g).isMPU.blockOp_pow_four_isMPUSimple) }

/-- After the explicit common simplicity block, every further positive physical
blocking remains an exact simple injective MPU representation. -/
theorem IsRawRepresentation.block_common_then_block
    [Group G] [Fintype G] [Fintype α] [DecidableEq α] [Nonempty α]
    (F : GroupFamily G α) (hF : F.IsRawRepresentation)
    (L : ℕ) (hL : 0 < L) :
    ((F.block F.commonSimpleLength).block L).IsRepresentation :=
  (hF.block_common F).block (F.block F.commonSimpleLength) L hL

end GroupFamily

end MPOTensor
