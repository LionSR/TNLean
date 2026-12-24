/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Defs
public import TNLean.MPS.Operator.Product.PhysicalAdjoint
public import TNLean.MPS.Operator.Product.OperatorProduct
public import QICLean.Algebra.Matrix.RankOneSandwich
public import TNLean.MPS.Operator.Unitary.Basic

/-!
# Simple matrix product unitary tensors

This file formalizes the double layer and the two exact local contraction identities
`simple1` and `simple2` from arXiv:1703.09188, Section III.A.  It then follows the
paper's sequential contraction proof that every simple tensor generates a matrix
product unitary.

The upper tensor in the paper's diagrams is the physical adjoint: its physical
indices are exchanged and its entries are conjugated, while the virtual chain is
not reflected.  Accordingly the double layer uses `physicalAdjointTensor`, not
`adjointTensor`.

## Main definitions

* `doubleLayerTensor` — the local tensor for \(U^\dagger U\).
* `IsMPUSimple` — the paper's `simple1` and `simple2` identities.

## Main results

* `IsMPUSimple.isMPU` — a simple tensor generates MPU.
* `isMPUSimple_of_rankOne_diagonal` — scalar criterion for tensors with diagonal
  rank-one double-layer letters.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, "Matrix Product Unitaries:
  Structure, Symmetries, and Topological Invariants", arXiv:1703.09188,
  Section III.A, lines 359--388 and Figures `II_Simple1.png`, `II_Simple2.png`.
-/

@[expose] public section

open scoped Matrix BigOperators Kronecker
open Matrix

namespace MPOTensor

section

variable {α : Type*} {D : ℕ}

/-- The local **double layer** obtained by placing the physical adjoint of `U`
above `U` and contracting their adjacent physical legs.  Its bond index is the
canonical enumeration of a pair of original bond indices.

Closing a chain of these letters gives `mpo U N` conjugate-transposed times
`mpo U N`; see `mpo_doubleLayerTensor`.

Source: arXiv:1703.09188, Section III.A, lines 363--388 and Figures
`II_Simple1.png`, `II_Simple2.png`. -/
noncomputable def doubleLayerTensor [Fintype α] (U : MPTensor (α × α) (Fin D)) :
    MPTensor (α × α) (Fin (D * D)) :=
  mulTensor (physicalAdjointTensor U) U

/-- A scalar whose conjugate product is one leaves the double layer unchanged. -/
theorem doubleLayerTensor_smul_of_star_mul_self [Fintype α]
    (c : ℂ) (U : MPTensor (α × α) (Fin D))
    (hc : star c * c = 1) : doubleLayerTensor (c • U) = doubleLayerTensor U := by
  simp only [doubleLayerTensor, physicalAdjointTensor_smul, mulTensor_smul_smul, hc, one_smul]

/-- The exact local, canonically reindexed form of the double-layer letter:
\((W^{ik})_{(β₁,β₂),(α₁,α₂)}\) is obtained from
\(\sum_j (U^\sharp)^{ij} \otimes U^{jk}\) using `finProdFinEquiv` on both
bond indices.

Source: arXiv:1703.09188, Definition III.2, lines 363--374 and Figures
`II_Simple1.png`, `II_Simple2.png`. -/
@[simp] theorem doubleLayerTensor_apply [Fintype α] (U : MPTensor (α × α) (Fin D)) (i k : α) :
    doubleLayerTensor U (i, k) =
      (∑ j : α, (physicalAdjointTensor U (i, j)) ⊗ₖ (U (j, k))).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm := by
  rw [doubleLayerTensor, mulTensor_apply]

/-- Physical blocking commutes with formation of the physical-adjoint double layer.

Source: arXiv:1703.09188, lines 390--405. -/
theorem doubleLayerTensor_blockOp [Fintype α] (U : MPTensor (α × α) (Fin D)) (L : ℕ) :
    doubleLayerTensor (U.blockOp L) = (doubleLayerTensor U).blockOp L := by
  rw [doubleLayerTensor, doubleLayerTensor, blockOp_mulTensor, physicalAdjointTensor_blockOp]

/-- Closing the double layer gives the global product \((U^{(N)})^\dagger U^{(N)}\).

This fixes the diagram orientation: the upper layer is the physical adjoint,
which generates the conjugate transpose without reflecting the virtual chain.

Source: arXiv:1703.09188, lines 363--388, especially the product contracted in
the proof of Proposition III.3(i). -/
theorem mpo_doubleLayerTensor [Fintype α] (U : MPTensor (α × α) (Fin D)) (N : ℕ) :
    mpo (doubleLayerTensor U) N = (mpo U N)ᴴ * mpo U N := by
  rw [doubleLayerTensor, mpo_mulTensor]
  congr 1
  ext σ τ
  rw [mpo_physicalAdjointTensor]
  rfl

/-- An MPU tensor is **simple** when its double-layer letters have boundary
vectors `a` and `b` satisfying the two diagrammatic identities `simple1` and
`simple2`.

Writing \(W^{ij}\) for a double-layer letter and
\(R=|b)(a|\), the fields are exactly
\[
  (a|W^{ij}|b)=\delta_{ij}, \qquad
  W^{ij}W^{k\ell}=W^{ij}R W^{k\ell}.
\]
Thus `simple1` closes one letter with the witnesses to the physical identity,
while `simple2` inserts the rank-one operator \(|b)(a|\) between two adjacent
letters.  This notion is unrelated to the CPSV16 predicate `MPOTensor.IsSimple`.

Source: arXiv:1703.09188, Definition III.2, equations `simple1` and `simple2`,
lines 363--374 and Figures `II_Simple1.png`, `II_Simple2.png`. -/
def IsMPUSimple [Fintype α] [DecidableEq α] (U : MPTensor (α × α) (Fin D)) : Prop :=
  ∃ a b : Fin (D * D) → ℂ,
    (∀ i j : α,
      a ⬝ᵥ (doubleLayerTensor U (i, j) *ᵥ b) = if i = j then 1 else 0) ∧
    (∀ i j k l : α,
      doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l) =
        doubleLayerTensor U (i, j) * vecMulVec b a * doubleLayerTensor U (k, l))

/-- The bond-one identity tensor is simple, with both boundary vectors equal to one.

Source: arXiv:1703.09188, Definition III.2, equations `simple1` and `simple2`,
lines 363--374, specialized to the identity tensor. -/
theorem isMPUSimple_idTensor (d : ℕ) : IsMPUSimple (idTensor d) := by
  have hR : Matrix.vecMulVec (fun _ : Fin (1 * 1) ↦ (1 : ℂ)) (fun _ : Fin (1 * 1) ↦ (1 : ℂ)) =
      1 := by
    ext x y
    rw [Subsingleton.elim (α := Fin 1) x y]
    simp [Matrix.vecMulVec_apply]
  refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun i j ↦ ?_, fun i j k l ↦ ?_⟩
  · simp only [dotProduct, Matrix.mulVec, doubleLayerTensor_apply,
      Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      physicalAdjointTensor_apply, idTensor]
    by_cases h : i = j
    · subst h
      simp [Matrix.ite_apply, eq_comm]
    · simp [Matrix.ite_apply, h, eq_comm]
  · rw [hR, Matrix.mul_one]

namespace IsMPUSimple

variable [Fintype α] [DecidableEq α]

/-- The `simple1` contraction supplied by witnesses for an MPU-simple tensor.

Source: arXiv:1703.09188, equation `simple1`, lines 363--370 and Figure
`II_Simple1.png`. -/
theorem simple1 {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U) :
    ∃ a b : Fin (D * D) → ℂ, ∀ i j : α,
      a ⬝ᵥ (doubleLayerTensor U (i, j) *ᵥ b) = if i = j then 1 else 0 := by
  obtain ⟨a, b, h₁, _⟩ := hU
  exact ⟨a, b, h₁⟩

/-- The exact `simple2` contraction supplied by the same witnesses as
`simple1`: the rank-one operator \(|b)(a|\) may be inserted between adjacent
double-layer letters.

Source: arXiv:1703.09188, equation `simple2`, lines 363--374 and Figure
`II_Simple2.png`. -/
theorem simple2 {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U) :
    ∃ a b : Fin (D * D) → ℂ, ∀ i j k l : α,
      doubleLayerTensor U (i, j) * doubleLayerTensor U (k, l) =
        doubleLayerTensor U (i, j) * vecMulVec b a * doubleLayerTensor U (k, l) := by
  obtain ⟨a, b, _, h₂⟩ := hU
  exact ⟨a, b, h₂⟩

/-- Sequentially applying `simple2` around a closed double-layer chain and
then `simple1` at every site gives the physical identity.

Source: arXiv:1703.09188, Proposition III.3(i), lines 378--388. -/
theorem mpo_doubleLayerTensor_eq_one {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U)
    (N : ℕ) (hN : 1 < N) :
    mpo (doubleLayerTensor U) N =
      (1 : Matrix (Fin N → α) (Fin N → α) ℂ) := by
  obtain ⟨a, b, h₁, h₂⟩ := hU
  ext σ τ
  rw [mpo_apply, mpoMatrixEntry, Matrix.one_apply]
  rw [evalWord_ofFn]
  let P : Matrix (Fin (D * D)) (Fin (D * D)) ℂ → Prop :=
    fun A ↦ ∃ i j, A = doubleLayerTensor U (i, j)
  have hP : ∀ A ∈ List.ofFn (fun x : Fin N ↦ doubleLayerTensor U (σ x, τ x)), P A := by
    intro A hA
    simp only [List.mem_ofFn] at hA
    obtain ⟨x, rfl⟩ := hA
    exact ⟨σ x, τ x, rfl⟩
  have hpair : ∀ A B, P A → P B → A * B = A * vecMulVec b a * B := by
    rintro A B ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
    exact h₂ i j k l
  rw [trace_listProd a b P hpair _ (by simpa) hP]
  rw [List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, h₁]
  by_cases hστ : σ = τ
  · subst τ
    simp
  · rw [ite_eq_right hστ]
    have hpoint : ∃ x, σ x ≠ τ x := by
      by_contra h
      apply hστ
      funext x
      exact not_ne_iff.mp (not_exists.mp h x)
    obtain ⟨x, hx⟩ := hpoint
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    simp [hx]

/-- Every simple tensor generates a matrix product unitary, by the paper's
sequential contraction route through `simple2` and `simple1`.

Source: arXiv:1703.09188, Proposition III.3(i), lines 378--388. -/
theorem isMPU {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U) : IsMPU U := by
  intro N hN
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [Matrix.star_eq_conjTranspose]
  rw [← mpo_doubleLayerTensor]
  exact hU.mpo_doubleLayerTensor_eq_one N hN

/-- MPU simplicity is preserved by blocking an already simple tensor by any positive length.

Source: arXiv:1703.09188, Proposition III.3, lines 405--426. -/
theorem blockOp {U : MPTensor (α × α) (Fin D)} (hU : IsMPUSimple U)
    (L : ℕ) (hL : 0 < L) : IsMPUSimple (U.blockOp L) := by
  obtain ⟨a, b, h₁, h₂⟩ := hU
  let P : Matrix (Fin (D * D)) (Fin (D * D)) ℂ → Prop :=
    fun A ↦ ∃ i j, A = doubleLayerTensor U (i, j)
  have hpair : ∀ A B, P A → P B → A * B = A * vecMulVec b a * B := by
    rintro A B ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
    exact h₂ i j k l
  refine ⟨a, b, ?_, ?_⟩
  · intro σ τ
    rw [doubleLayerTensor_blockOp, blockOp_apply_eq_evalWord, evalWord_ofFn]
    let l := List.ofFn fun k : Fin L ↦ doubleLayerTensor U (σ k, τ k)
    have hl : l ≠ [] := by simp [l, Nat.ne_of_gt hL]
    have hlP : ∀ A ∈ l, P A := by
      intro A hA
      simp only [l, List.mem_ofFn] at hA
      obtain ⟨k, rfl⟩ := hA
      exact ⟨σ k, τ k, rfl⟩
    rw [sandwich_listProd a b P hpair l hl hlP]
    simp only [l, List.map_ofFn, List.prod_ofFn, Function.comp_apply, h₁]
    by_cases hστ : σ = τ
    · subst τ
      simp
    · rw [ite_eq_right hστ]
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hστ
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  · intro σ₁ τ₁ σ₂ τ₂
    rw [doubleLayerTensor_blockOp, blockOp_apply_eq_evalWord, blockOp_apply_eq_evalWord,
      evalWord_ofFn, evalWord_ofFn]
    let l₁ := List.ofFn fun k : Fin L ↦ doubleLayerTensor U (σ₁ k, τ₁ k)
    let l₂ := List.ofFn fun k : Fin L ↦ doubleLayerTensor U (σ₂ k, τ₂ k)
    have hl₁ : l₁ ≠ [] := by simp [l₁, Nat.ne_of_gt hL]
    have hl₂ : l₂ ≠ [] := by simp [l₂, Nat.ne_of_gt hL]
    have hA : P (l₁.getLast hl₁) := by
      have hmem : l₁.getLast hl₁ ∈ l₁ := List.getLast_mem hl₁
      simp only [l₁, List.mem_ofFn] at hmem
      obtain ⟨k, hk⟩ := hmem
      exact ⟨σ₁ k, τ₁ k, hk.symm⟩
    have hB : P (l₂.head hl₂) := by
      have hmem : l₂.head hl₂ ∈ l₂ := List.head_mem hl₂
      simp only [l₂, List.mem_ofFn] at hmem
      obtain ⟨k, hk⟩ := hmem
      exact ⟨σ₂ k, τ₂ k, hk.symm⟩
    have hsplit₁ : l₁.prod = l₁.dropLast.prod * l₁.getLast hl₁ := by
      conv_lhs => rw [← List.dropLast_append_getLast hl₁]
      simp
    have hsplit₂ : l₂.prod = l₂.head hl₂ * l₂.tail.prod := by
      simpa only [List.prod_cons] using congrArg List.prod (List.cons_head_tail hl₂).symm
    change l₁.prod * l₂.prod = l₁.prod * vecMulVec b a * l₂.prod
    rw [hsplit₁, hsplit₂]
    calc
      l₁.dropLast.prod * l₁.getLast hl₁ * (l₂.head hl₂ * l₂.tail.prod)
        = l₁.dropLast.prod * (l₁.getLast hl₁ * l₂.head hl₂) * l₂.tail.prod := by
            simp only [Matrix.mul_assoc]
      _ = l₁.dropLast.prod * (l₁.getLast hl₁ * vecMulVec b a * l₂.head hl₂) * l₂.tail.prod := by
            rw [hpair _ _ hA hB]
      _ = l₁.dropLast.prod * l₁.getLast hl₁ * vecMulVec b a * (l₂.head hl₂ * l₂.tail.prod) := by
            simp only [Matrix.mul_assoc]

end IsMPUSimple

end

section

variable {d D : ℕ}

/-- **Simplicity from diagonal rank-one double-layer letters.** If the double-layer letters are
\(W^{ij}=\delta_{ij}|X_i)(Y_i|\) and the boundary vectors `a`, `b` satisfy
\((Y_i|X_k)=(Y_i|b)(a|X_k)\) and \((a|X_i)(Y_i|b)=1\) for all `i`, `k`, then `U` is simple with
witnesses `a`, `b`.

Source: arXiv:1703.09188, Definition III.2, equations `simple1` and `simple2`, lines 363--374;
the reduction is the one used for chapter Example 4.9 (next-nearest-neighbour controlled-\(Z\)). -/
theorem isMPUSimple_of_rankOne_diagonal {U : MPOTensor d D} (X Y : Fin d → Fin (D * D) → ℂ)
    (a b : Fin (D * D) → ℂ)
    (hW : ∀ i j, doubleLayerTensor U (i, j) = if i = j then vecMulVec (X i) (Y i) else 0)
    (hYX : ∀ i k, Y i ⬝ᵥ X k = (Y i ⬝ᵥ b) * (a ⬝ᵥ X k))
    (hab : ∀ i, (a ⬝ᵥ X i) * (Y i ⬝ᵥ b) = 1) :
    IsMPUSimple U := by
  refine ⟨a, b, fun i j ↦ ?_, fun i j k l ↦ ?_⟩
  · rw [hW]
    split_ifs with hij
    · subst hij
      rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, mul_comm, hab]
    · simp
  · rw [hW i j, hW k l]
    split_ifs with hij hkl hkl
    · subst hij hkl
      rw [vecMulVec_mul_vecMulVec, Matrix.mul_assoc, vecMulVec_mul_vecMulVec,
        vecMulVec_mul_vecMulVec, hYX, mul_smul]
    all_goals simp

end

end MPOTensor
