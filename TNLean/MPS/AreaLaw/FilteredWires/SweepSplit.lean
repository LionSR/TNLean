/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Transfer
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Splitting the physical sweep on a wire

Use a sequential sweep in increasing order of the bonds. In the product the
rightmost bonds then appear on the left. At the next sweep move the splitting
point by one bond. Commuting the two disjoint pieces gives an exact ordered
split of a power, without introducing Trotter or truncation errors.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {k : ℕ → E →L[ℂ] E} {m : ℕ} {S T : ℕ → Prop} {A B : E →L[ℂ] E}

/-- A word of square-root checks with bond labels in `S`. -/
inductive Piece (k : ℕ → E →L[ℂ] E) (m : ℕ) (S : ℕ → Prop) : (E →L[ℂ] E) → Prop
  | one : Piece k m S 1
  | bond {i : ℕ} (hi : i < m) (hs : S i) : Piece k m S (CFC.sqrt (1 - k i))
  | mul {A B : E →L[ℂ] E} (hA : Piece k m S A) (hB : Piece k m S B) :
      Piece k m S (A * B)

namespace Piece

theorem mono (h : Piece k m S A) {n : ℕ} (hm : m ≤ n) (hs : ∀ i, S i → T i) :
    Piece k n T A := by
  induction h with
  | one => exact .one
  | bond hi hu => exact .bond (hi.trans_le hm) (hs _ hu)
  | mul _ _ ih ih' => exact .mul ih ih'

theorem adj (h : Piece k m S A) : Piece k m S (adjoint A) := by
  change Piece k m S (star A)
  induction h with
  | one => rw [star_one]; exact .one
  | bond hi hu =>
    rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq]
    exact .bond hi hu
  | mul _ _ ih ih' => rw [star_mul]; exact .mul ih' ih

theorem commute (h : Piece k m S A) (hB : ∀ i < m, S i → Commute (k i) B) :
    Commute A B := by
  induction h with
  | one => exact Commute.one_left _
  | bond hi hu =>
    exact ((Commute.one_left B).sub_left (hB _ hi hu)).cfcₙ_nnreal NNReal.sqrt
  | mul _ _ ih ih' => exact ih.mul_left ih'

theorem norm_le (h : Piece k m S A) (h0 : ∀ i < m, 0 ≤ k i) (h1 : ∀ i < m, k i ≤ 1) :
    ‖A‖ ≤ 1 := by
  induction h with
  | one => exact norm_id_le
  | bond hi _ =>
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact norm_cfcSqrt_apply_le (sub_nonneg.mpr (h1 _ hi)) (sub_le_self 1 (h0 _ hi)) x
  | mul _ _ ih ih' =>
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ih).trans ih')

theorem fix (h : Piece k m S A) (h0 : ∀ i < m, 0 ≤ k i) (h1 : ∀ i < m, k i ≤ 1)
    {x : E} (hx : ∀ i < m, S i → k i x = 0) : A x = x := by
  induction h with
  | one => rfl
  | bond hi hu =>
    exact cfcSqrt_one_sub_apply_eq_self_of_apply_eq_zero (h0 _ hi) (h1 _ hi) (hx _ hi hu)
  | mul _ _ ih ih' => rw [mul_apply_eq_comp, ih', ih]

theorem sweep (hs : ∀ i < m, S i) : Piece k m S (sqrtComplementProd k m) := by
  induction m with
  | zero => exact .one
  | succ m ih =>
    exact .mul (.bond m.lt_succ_self (hs _ m.lt_succ_self))
      ((ih fun i hi ↦ hs _ (by omega)).mono (Nat.le_succ m) (fun _ h ↦ h))

end Piece

private theorem single_split (k : ℕ → E →L[ℂ] E) (m b : ℕ) :
    ∃ L R, sqrtComplementProd k m = L * R ∧
      Piece k m (fun i ↦ b ≤ i) L ∧ Piece k m (fun i ↦ i < b) R := by
  induction m with
  | zero => exact ⟨1, 1, (one_mul _).symm, .one, .one⟩
  | succ m ih =>
    obtain ⟨L, R, he, hl, hr⟩ := ih
    rw [sqrtComplementProd_succ, he]
    have hL := hl.mono (Nat.le_succ m) (fun _ h ↦ h)
    have hR := hr.mono (Nat.le_succ m) (fun _ h ↦ h)
    rcases le_or_gt b m with hb | hb
    · exact ⟨_, R, (mul_assoc _ _ _).symm, .mul (.bond m.lt_succ_self hb) hL, hR⟩
    · rw [← he, ← sqrtComplementProd_succ]
      exact ⟨1, _, (one_mul _).symm, .one, .sweep (by intro i hi; omega)⟩

/-- Only checks with bond indices in the clean interval can occur on either
side of the split. Every other check has a forced side. -/
theorem sweep_split (hc : ∀ i < m, ∀ j < m, i + 1 < j → Commute (k i) (k j))
    (b t : ℕ) :
    ∃ L R, sqrtComplementProd k m ^ t = L * R ∧
      Piece k m (fun i ↦ b ≤ i) L ∧ Piece k m (fun i ↦ i < b + t) R := by
  induction t generalizing b with
  | zero => exact ⟨1, 1, by simp, .one, .one⟩
  | succ t ih =>
    obtain ⟨L, R, he, hl, hr⟩ := single_split k m b
    obtain ⟨X, Y, hf, hx, hy⟩ := ih (b + 1)
    have hswap : Commute R X := hr.commute fun i hi h ↦
      (hx.commute fun j hj h' ↦ (hc i hi j hj (by omega)).symm).symm
    refine ⟨L * X, R * Y, ?_, .mul hl (hx.mono le_rfl (by intro i h; omega)),
      .mul (hr.mono le_rfl (by intro i h; omega)) (hy.mono le_rfl (by intro i h; omega))⟩
    rw [pow_succ', hf, he, mul_assoc, ← mul_assoc R, hswap.eq, mul_assoc, mul_assoc]

end TNLean.MPS.AreaLaw.FilteredWires

end
