/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.OperatorProduct.MultiBlockFusion
public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import TNLean.MPS.Operator.Product.PhysicalAdjoint
public import TNLean.MPS.Tensor.Words.CyclicTrace
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Lattice translations as matrix product operators

The translation by `k` sites on a periodic chain of length `L` is a unitary `T^k` that commutes with
every periodic matrix product operator. It is itself a matrix product operator, with one tensor for
all lengths. The product of a translation and the operator of an admissible tensor is the operator
of one admissible tensor.

## Main definitions

* `MPOTensor.translation`.

## Main results

* `MPOTensor.translation_mul_mpo_comm`.
* `MPOTensor.exists_mpo_eq_translation`.
* `MPOTensor.exists_isAdmissible_mpo_eq_translation_mul`.
-/

@[expose] public section

open MPTensor MPSTensor

open scoped Matrix

namespace MPOTensor

/-- The translation by `k` sites on a periodic chain of `L` sites. -/
def translation (d L : ℕ) (k : ℤ) : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ :=
  Equiv.Perm.permMatrix ℂ ((rotateConfig L d : Equiv.Perm (Fin L → Fin d)) ^ k)

variable {d D L : ℕ}

@[simp] theorem translation_zero : translation d L 0 = 1 := by
  rw [translation, zpow_zero, Matrix.permMatrix_one]

theorem translation_add (j k : ℤ) :
    translation d L (j + k) = translation d L j * translation d L k := by
  rw [add_comm, translation, zpow_add, Matrix.permMatrix_mul]; rfl

@[simp] theorem conjTranspose_translation (k : ℤ) :
    (translation d L k)ᴴ = translation d L (-k) := by
  rw [translation, Matrix.conjTranspose_permMatrix, ← zpow_neg]; rfl

theorem translation_neg_mul_self (k : ℤ) : translation d L (-k) * translation d L k = 1 := by
  rw [← translation_add, neg_add_cancel, translation_zero]

theorem translation_mul_comm (j k : ℤ) :
    translation d L j * translation d L k = translation d L k * translation d L j := by
  rw [← translation_add, ← translation_add, add_comm]

theorem rotateConfig_pow_apply (k : ℕ) (σ : Fin L → Fin d) :
    ((rotateConfig L d : Equiv.Perm (Fin L → Fin d)) ^ k) σ = σ ∘ (finRotate L)^[k] := by
  induction k generalizing σ with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, rotateConfig_apply, Function.iterate_succ']
    rfl

/-- The translation by the length of the chain is the identity. -/
theorem translation_length : translation d L L = 1 := by
  have h : (rotateConfig L d : Equiv.Perm (Fin L → Fin d)) ^ L = 1 := by
    ext σ i
    rw [rotateConfig_pow_apply]
    cases L with
    | zero => exact i.elim0
    | succ n =>
      have : ∀ m, ((finRotate (n + 1))^[m] i : ℕ) = (i + m) % (n + 1) := fun m => by
        induction m with
        | zero => simp [Nat.mod_eq_of_lt i.isLt]
        | succ m ih =>
          rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih]
          simp [add_assoc]
      have h1 : (finRotate (n + 1))^[n + 1] i = i := Fin.ext (by
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      rw [Function.comp_apply, h1]; rfl
  rw [translation, zpow_natCast, h, Matrix.permMatrix_one]

/-- The rows of a translate of an operator. -/
theorem translation_natCast_mul_apply (k : ℕ) (M : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ)
    (σ τ : Fin L → Fin d) :
    (translation d L k * M) σ τ = M (σ ∘ (finRotate L)^[k]) τ := by
  rw [translation, zpow_natCast, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    Matrix.submatrix_apply, rotateConfig_pow_apply]
  rfl

/-- **Translations commute with periodic matrix product operators.** -/
theorem translation_mul_mpo_comm (A : MPOTensor d D) (L : ℕ) (k : ℤ) :
    translation d L k * mpo A L = mpo A L * translation d L k := by
  have h1 : translation d L 1 * mpo A L = mpo A L * translation d L 1 := by
    ext σ τ
    obtain ⟨τ, rfl⟩ := (rotateConfig L d).surjective τ
    rw [translation, zpow_one, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, Matrix.submatrix_apply]
    simpa [-rotateConfig_apply] using congrFun (congrFun (mpo_submatrix_rotateConfig A L) σ) τ
  have h2 : translation d L (-1) * mpo A L = mpo A L * translation d L (-1) := by
    have h := congrArg (fun M => translation d L (-1) * M * translation d L (-1)) h1
    simp only [← Matrix.mul_assoc, translation_neg_mul_self, Matrix.one_mul] at h
    rw [Matrix.mul_assoc _ (translation d L 1), ← translation_add] at h
    simpa using h.symm
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [translation_add, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  | pred k ih =>
    rw [sub_eq_add_neg, translation_add, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, ih,
      Matrix.mul_assoc]

/-- The tensor of the translation by one site, `T^{ij} = |i⟩⟨j|`. -/
def translationTensor (d : ℕ) : MPOTensor d d := fun p => Matrix.single p.1 p.2 1

theorem mpo_translationTensor (hL : 0 < L) : mpo (translationTensor d) L = translation d L 1 := by
  have : NeZero L := ⟨hL.ne'⟩
  ext σ τ
  rw [mpo_apply_eq_trace_kraus_evalWord, trace_evalWord_eq_sum_cyclic,
    Fintype.sum_eq_single σ fun g hg => ?_]
  · have h := translation_natCast_mul_apply 1 (1 : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ) σ τ
    rw [Matrix.mul_one, Nat.cast_one] at h
    rw [h, Matrix.one_apply]
    have hrot : ∀ v : Fin L, (finRotate L)^[1] v = v + 1 := fun v => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
      simp
    split_ifs with hστ
    · exact Finset.prod_eq_one fun v _ => by
        simp [translationTensor, ← hστ]
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 hστ
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      rw [Function.comp_apply, hrot] at hv
      simp [translationTensor, Ne.symm hv]
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 hg
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [translationTensor, Ne.symm hv])

/-- Every translation is a matrix product operator, with one tensor for all lengths. -/
theorem exists_mpo_eq_translation (d : ℕ) (k : ℤ) :
    ∃ (D : ℕ) (S : MPOTensor d D), ∀ L, 0 < L → mpo S L = translation d L k := by
  induction k using Int.induction_on with
  | zero => exact ⟨1, idTensor d, fun L _ => by rw [mpo_idTensor, translation_zero]⟩
  | succ k ih =>
    obtain ⟨D, S, hS⟩ := ih
    exact ⟨_, mulTensor S (translationTensor d), fun L hL => by
      rw [mpo_mulTensor, hS L hL, mpo_translationTensor hL, translation_add]⟩
  | pred k ih =>
    obtain ⟨D, S, hS⟩ := ih
    refine ⟨_, mulTensor S (physicalAdjointTensor (translationTensor d)), fun L hL => ?_⟩
    rw [mpo_mulTensor, hS L hL, sub_eq_add_neg, translation_add, ← conjTranspose_translation 1,
      ← mpo_translationTensor hL]
    congr 1
    ext σ τ
    exact mpo_physicalAdjointTensor _ _ _ _

/-- **A translate of an admissible operator is admissible.** For an admissible tensor `A` and an
integer `k` there is one admissible tensor `C` with `O_L(C) = T^k O_L(A)` at every positive
length. -/
theorem exists_isAdmissible_mpo_eq_translation_mul {A : MPOTensor d D} (hA : A.IsAdmissible)
    (k : ℤ) : ∃ (D' : ℕ) (C : MPOTensor d D'), C.IsAdmissible ∧
      ∀ L, 0 < L → mpo C L = translation d L k * mpo A L := by
  obtain ⟨D₁, S, hS⟩ := exists_mpo_eq_translation d k
  obtain ⟨D₂, S', hS'⟩ := exists_mpo_eq_translation d (-k)
  obtain ⟨r, D', C, hC, hT⟩ := exists_isAdmissible_multiBlockCompression (mulTensor S A)
  have hcancel : ∀ j L, 0 < L → translation d L (-j) * (translation d L j * mpo A L) = mpo A L :=
    fun j L _ => by rw [← Matrix.mul_assoc, translation_neg_mul_self, Matrix.one_mul]
  have hcard := card_eq_one_of_mpo_mul_mpo_eq (M := S') (N := S) hA hC hT
    (fun L hL => by rw [mpo_mulTensor, hS L hL, hS' L hL, hcancel k L hL])
    fun s L hL => by
      rw [hS L hL, hS' L hL, ← Matrix.mul_assoc]
      rw [← translation_add, add_neg_cancel, translation_zero, Matrix.one_mul]
  rw [Fintype.card_fin] at hcard
  subst hcard
  exact ⟨_, C 0, hC 0, fun L hL => by
    rw [← hS L hL, ← mpo_mulTensor, mpo_eq_sum_of_multiBlockCompression hT hL,
      Fin.sum_univ_one]⟩

end MPOTensor
