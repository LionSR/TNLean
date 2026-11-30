/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import TNLean.MPS.Operator.Defs
import TNLean.MPS.Operator.Product.PhysicalBlocking

/-!
# Matrix Product Unitaries — core definition and blocking preservation

This file defines the exact all-`N>1` Matrix Product Unitary (MPU) predicate for
the MPO tensor type `MPOTensor d D`, together with thin unitarity equation lemmas
and the proof that physical blocking preserves the MPU property.

We follow the notation and definitions of
Cirac--Perez-Garcia--Schuch--Verstraete:

* Physical blocking (`blocking`, `MPUblock`): Section II
  "Basics in Matrix Product Vectors", lines 297--305.
* MPU predicate and unitarity equation (`UisUnitary`): Section III
  "Structure of MPU", lines 327--335.

## Main definitions

* `IsMPU` — the all-`N>1` MPU predicate (Section III, eq. `UisUnitary`).
* `IsMPU.blockTensor` — physical blocking preserves the MPU property
  (Section II, Definition `blocking`).

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, "Matrix Product Unitaries:
  Structure, Symmetries, and Topological Invariants"
-/

open scoped Matrix

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### All-`N>1` MPU predicate -/

/-- A tensor `U : MPTensor (α × α) (Fin D)` generates a **Matrix Product Unitary** (MPU) if
its periodic MPO operator family `mpo U N` is unitary for every system size
`N > 1`.

Source: Cirac--Perez-Garcia--Schuch--Verstraete, Section III "Structure of MPU",
equation `UisUnitary`, lines 327--335. -/
def IsMPU (U : MPTensor (α × α) (Fin D)) : Prop :=
  ∀ N : ℕ, 1 < N → mpo U N ∈ Matrix.unitaryGroup (Fin N → α) ℂ

/-! ### Thin unitarity equation lemmas -/

namespace IsMPU

/-- Membership in `Matrix.unitaryGroup` for a specific system size `N > 1`.

Source: Cirac--Perez-Garcia--Schuch--Verstraete, Section III, equation `UisUnitary`,
lines 327--335. -/
lemma mpo_mem_unitaryGroup {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) {N : ℕ} (hN : 1 < N) :
    mpo U N ∈ Matrix.unitaryGroup (Fin N → α) ℂ :=
  hU N hN

/-- The first unitarity equation: `(mpo U N) * (mpo U N)ᴴ = 1` for `N > 1`.

Source: Cirac--Perez-Garcia--Schuch--Verstraete, Section III, equation `UisUnitary`,
lines 327--335. -/
lemma mpo_mul_conjTranspose_mpo {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {N : ℕ} (hN : 1 < N) :
    mpo U N * (mpo U N)ᴴ = (1 : Matrix (Fin N → α) (Fin N → α) ℂ) := by
  have hmem := mpo_mem_unitaryGroup hU hN
  rw [Matrix.mem_unitaryGroup_iff] at hmem
  simpa [Matrix.star_eq_conjTranspose] using hmem

/-- The second unitarity equation: `(mpo U N)ᴴ * (mpo U N) = 1` for `N > 1`.

This follows from `Matrix.mem_unitaryGroup_iff'`, which gives the left-multiplied
variant of the unitarity condition.

Source: Cirac--Perez-Garcia--Schuch--Verstraete, Section III, equation `UisUnitary`,
lines 327--335. -/
lemma conjTranspose_mpo_mul_mpo {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U)
    {N : ℕ} (hN : 1 < N) :
    (mpo U N)ᴴ * mpo U N = (1 : Matrix (Fin N → α) (Fin N → α) ℂ) := by
  have hmem := mpo_mem_unitaryGroup hU hN
  rw [Matrix.mem_unitaryGroup_iff'] at hmem
  simpa [Matrix.star_eq_conjTranspose] using hmem

/-- A bijective relabelling of physical coordinates preserves every
actual periodic unitary. Source: CPSV17, proof of IndexTh(ii),
lines 824–847; the same physical change of basis is made at every site. -/
theorem reindexPhysical {α' : Type*} [Fintype α'] [DecidableEq α']
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) (e : α' ≃ α) :
    IsMPU (MPOTensor.reindexPhysical e U) := by
  intro N hN
  rw [mpo_reindexPhysical]
  exact Matrix.reindex_mem_unitaryGroup (reindexPhysicalConfigEquiv N e).symm _
    (hU.mpo_mem_unitaryGroup hN)

/-- Concatenating two matrix product unitary tensors in the order `U * V`
again gives a matrix product unitary tensor.

The local tensor is `MPOTensor.mulTensor U V`, whose periodic operator is
`mpo U N * mpo V N`; thus the order agrees with the concatenation tensor
constructed in the source.

Source: arXiv:1703.09188, proof of Theorem `IndexTh` (ii), lines 837--841. -/
theorem mulTensor {D₁ D₂ : ℕ} {U : MPTensor (α × α) (Fin D₁)} {V : MPTensor (α × α) (Fin D₂)}
    (hU : IsMPU U) (hV : IsMPU V) : IsMPU (MPOTensor.mulTensor U V) := by
  intro N hN
  rw [mpo_mulTensor]
  exact (Matrix.unitaryGroup (Fin N → α) ℂ).mul_mem
    (hU.mpo_mem_unitaryGroup hN) (hV.mpo_mem_unitaryGroup hN)

end IsMPU

/-! ### Blocking preservation -/

/-- Physical blocking preserves the MPU property: if `U` generates MPU then
`U.blockOp L` also generates MPU for every `L > 0`.

Source: Cirac--Perez-Garcia--Schuch--Verstraete, Section II "Basics in Matrix
Product Vectors", Definition `blocking`, lines 297--305. -/
lemma IsMPU.blockOp {U : MPTensor (α × α) (Fin D)} (hU : IsMPU U) (L : ℕ) (hL : 0 < L) :
    IsMPU (U.blockOp L) := by
  intro N hN
  rw [mpo_blockOp U L N]
  have hL' : 1 ≤ L := Nat.succ_le_of_lt hL
  have hNL : 1 < N * L :=
    calc
      1 < N := hN
      _ = N * 1 := by simp
      _ ≤ N * L := Nat.mul_le_mul_left N hL'
  exact Matrix.reindex_mem_unitaryGroup (Kraus.blockConfigEquiv α N L).symm (mpo U (N * L))
    (hU.mpo_mem_unitaryGroup hNL)

/-- Physical blocking preserves the MPU property: if `U` generates MPU then
`blockTensor U L` also generates MPU for every `L > 0`.

Source: Cirac--Perez-Garcia--Schuch--Verstraete, Section II "Basics in Matrix
Product Vectors", Definition `blocking`, lines 297--305. -/
lemma IsMPU.blockTensor {d : ℕ} {U : MPOTensor d D} (hU : IsMPU U) (L : ℕ) (hL : 0 < L) :
    IsMPU (blockTensor U L) :=
  (hU.blockOp L hL).reindexPhysical (Kraus.decodeBlockEquiv d L)

end MPOTensor
