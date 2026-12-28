/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs

/-!
# Translation-invariant restriction of matrix product tensors

A linear map \(P\) on the physical space acts on a tensor by mixing its matrices,
\(A^i \mapsto \sum_i P_{ji} A^i\), and on the matrix product vector of every length by the
tensor power of \(P\).  A tensor `A` *restricts* to a tensor `B`, translation-invariantly and
without blocking, when one such map takes the matrix product vectors of `A` to those of `B` at
every positive length.

## Main definitions

* `MPTensor.physMap` : the tensor \((P A)^j = \sum_i P_{ji} A^i\), for an arbitrary bond basis.
* `MPTensor.TIRestricts` : translation-invariant restriction, a preorder on tensors.

## Main results

* `MPTensor.mpv_physMap` : the matrix product vector of `physMap P A` is the sitewise action of
  `P` on that of `A`.
* `MPTensor.physMap_physMap`, `MPTensor.physMap_one` : physical maps compose multiplicatively.
* `MPTensor.physMap_ofFun` : the map of a function between the physical bases is a reindexing.
* `MPTensor.TIRestricts.refl`, `MPTensor.TIRestricts.trans` : restriction is a preorder.

## Implementation notes

`MPSTensor.rotatePhysical` is the same operation for the bond basis `Fin D`; the sector tensors
of this directory have a dependent sum as bond basis, so the operation is restated here for an
arbitrary bond basis.

The restriction compares matrix product vectors at positive lengths only.  The coefficient at
length zero is the bond dimension, which a restriction does not preserve.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPTensor

variable {α β γ δ ε ζ : Type*}

/-- The action of a matrix `P` on the physical leg of a tensor:
`(physMap P A) j = ∑ i, P j i • A i`. -/
def physMap [Fintype α] (P : Matrix β α ℂ) (A : MPTensor α γ) : MPTensor β γ :=
  fun j ↦ ∑ i, P j i • A i

@[simp] lemma physMap_apply [Fintype α] (P : Matrix β α ℂ) (A : MPTensor α γ) (j : β) :
    physMap P A j = ∑ i, P j i • A i := rfl

/-- The identity matrix acts trivially on the physical leg. -/
@[simp] lemma physMap_one [Fintype α] [DecidableEq α] (A : MPTensor α γ) :
    physMap (1 : Matrix α α ℂ) A = A := by
  funext j
  simp [physMap, Matrix.one_apply]

/-- Two successive physical maps compose to the map of the product. -/
lemma physMap_physMap [Fintype α] [Fintype β] (Q : Matrix δ β ℂ) (P : Matrix β α ℂ)
    (A : MPTensor α γ) : physMap Q (physMap P A) = physMap (Q * P) A := by
  funext k
  calc
    physMap Q (physMap P A) k = ∑ j, ∑ i, (Q k j * P j i) • A i := by
      simp [physMap, Finset.smul_sum, smul_smul]
    _ = ∑ i, ∑ j, (Q k j * P j i) • A i := Finset.sum_comm
    _ = physMap (Q * P) A k := by simp [physMap, Matrix.mul_apply, Finset.sum_smul]

/-- The physical map of a function `g` between the physical bases, the matrix with a one at
`(j, g j)` for every `j`, is the reindexing of the tensor along `g`. -/
lemma physMap_ofFun [Fintype α] [DecidableEq α] (g : β → α) (A : MPTensor α γ) :
    physMap (Matrix.of fun j i ↦ if i = g j then (1 : ℂ) else 0) A =
      Kraus.reindexPhysical g A := by
  funext j
  simp [physMap, Kraus.reindexPhysical]

section Word

variable [Fintype α] [Fintype γ] [DecidableEq γ]

/-- A word of `physMap P A` expands over the words of `A` with sitewise coefficients. -/
theorem evalWord_physMap_ofFn (P : Matrix β α ℂ) (A : MPTensor α γ) :
    ∀ (N : ℕ) (σ : Fin N → β),
      Kraus.evalWord (physMap P A) (List.ofFn σ) =
        ∑ τ : Fin N → α, (∏ n, P (σ n) (τ n)) • Kraus.evalWord A (List.ofFn τ) := by
  intro N
  induction N with
  | zero => intro σ; simp
  | succ N ih =>
    intro σ
    rw [List.ofFn_succ, Kraus.evalWord_cons, physMap_apply, ih fun n ↦ σ n.succ,
      Finset.sum_mul_sum, ← (Fin.consEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ, smul_smul, mul_comm]

/-- The matrix product vector of `physMap P A` is the sitewise action of `P` on the matrix
product vector of `A`. -/
theorem mpv_physMap (P : Matrix β α ℂ) (A : MPTensor α γ) {N : ℕ} (σ : Fin N → β) :
    mpv (physMap P A) σ = ∑ τ : Fin N → α, (∏ n, P (σ n) (τ n)) * mpv A τ := by
  rw [mpv, coeff, evalWord_physMap_ofFn, Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, mpv, coeff]

/-- A physical map preserves equality of matrix product vectors at positive lengths. -/
theorem SameMPV₂Pos.physMap [Fintype δ] [DecidableEq δ] {A : MPTensor α γ} {A' : MPTensor α δ}
    (h : SameMPV₂Pos A A') (P : Matrix β α ℂ) :
    SameMPV₂Pos (MPTensor.physMap P A) (MPTensor.physMap P A') := by
  intro N hN σ
  rw [mpv_physMap, mpv_physMap]
  exact Finset.sum_congr rfl fun τ _ ↦ by rw [h N hN τ]

end Word

/-- Translation-invariant restriction without blocking: `TIRestricts A B` says that one linear
map on the physical space, applied at every site, takes the matrix product vector of `A` to the
matrix product vector of `B` at every positive length. -/
def TIRestricts [Fintype α] [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (A : MPTensor α γ) (B : MPTensor β δ) : Prop :=
  ∃ P : Matrix β α ℂ, SameMPV₂Pos (physMap P A) B

/-- A reindexing of the physical basis along a function is a restriction. -/
theorem TIRestricts.of_reindexPhysical [Fintype α] [Fintype γ] [DecidableEq γ] [Fintype δ]
    [DecidableEq δ] {A : MPTensor α γ} {B : MPTensor β δ} (g : β → α)
    (h : SameMPV₂Pos (Kraus.reindexPhysical g A) B) : TIRestricts A B := by
  classical
  exact ⟨_, by rwa [physMap_ofFun]⟩

/-- Every tensor restricts to itself. -/
@[refl]
theorem TIRestricts.refl [Fintype α] [Fintype γ] [DecidableEq γ] (A : MPTensor α γ) :
    TIRestricts A A := by
  classical
  exact ⟨1, by rw [physMap_one]; exact SameMPV₂Pos.refl A⟩

/-- Restriction is transitive. -/
theorem TIRestricts.trans [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] [Fintype δ]
    [DecidableEq δ] [Fintype ζ] [DecidableEq ζ] {A : MPTensor α γ} {B : MPTensor β δ}
    {C : MPTensor ε ζ} (hAB : TIRestricts A B) (hBC : TIRestricts B C) : TIRestricts A C := by
  obtain ⟨P, hP⟩ := hAB
  obtain ⟨Q, hQ⟩ := hBC
  exact ⟨Q * P, by rw [← physMap_physMap]; exact (hP.physMap Q).trans hQ⟩

end MPTensor
