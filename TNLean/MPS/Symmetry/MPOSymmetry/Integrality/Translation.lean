/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import TNLean.MPS.Operator.Product.PhysicalAdjoint
public import TNLean.MPS.Tensor.Words.CyclicTrace
public import Mathlib.LinearAlgebra.Matrix.Permutation
import TNLean.MPS.Operator.PairAlphabet

/-!
# Lattice translations as matrix product operators

The translation by `k` sites on a periodic chain of length `L` is a unitary `T^k`. It is a
matrix product operator, with one tensor for all lengths.

## Main definitions

* `MPOTensor.translation`.

## Main results

* `MPOTensor.exists_mpo_eq_translation`.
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

theorem rotateConfig_pow_apply (k : ℕ) (σ : Fin L → Fin d) :
    ((rotateConfig L d : Equiv.Perm (Fin L → Fin d)) ^ k) σ = σ ∘ (finRotate L)^[k] := by
  induction k generalizing σ with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, rotateConfig_apply, Function.iterate_succ']
    rfl

/-- The rows of a translate of an operator. -/
theorem translation_natCast_mul_apply (k : ℕ) (M : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ)
    (σ τ : Fin L → Fin d) :
    (translation d L k * M) σ τ = M (σ ∘ (finRotate L)^[k]) τ := by
  rw [translation, zpow_natCast, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    Matrix.submatrix_apply, rotateConfig_pow_apply]
  rfl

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

end MPOTensor
