/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CoordinateBlocks
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Comparing contractions which agree on a compression

When two effects agree on a subspace, their difference costs at
most `t` times the identity plus `1/t` times the projection onto the
exceptional subspace. Summing this estimate allows different exceptional
subspaces for different terms. No commutativity between terms is required.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B D P : Matrix ι ι ℂ} {t : ℝ}

private theorem square_le_one (hd : -1 ≤ D) (hu : D ≤ 1) : D * D ≤ 1 := by
  have hc : Commute (1 + D) (1 - D) :=
    (Commute.one_left _).add_left ((Commute.one_right _).sub_right (Commute.refl D))
  have hp : 0 ≤ 1 + D := by rw [add_comm]; exact neg_le_iff_add_nonneg.mp hd
  have h := hc.mul_nonneg hp (sub_nonneg.mpr hu)
  rwa [add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ← add_sub_assoc,
    sub_add_cancel, sub_nonneg] at h

private theorem half_projection_product (hP : IsStarProjection P)
    (hD : D.IsHermitian) (hd : -1 ≤ D) (hu : D ≤ 1) :
    let T := 1 - (1/2 : ℝ) • P
    (D * T)ᴴ * (D * T) ≤ 1 := by
  intro T
  have ht : T.IsHermitian :=
    isHermitian_one.sub (hP.isSelfAdjoint.isHermitian.smul (star_trivial _))
  have h := star_left_conjugate_le_conjugate (square_le_one hd hu) T
  rw [star_eq_conjTranspose, ht.eq, Matrix.mul_one] at h
  rw [conjTranspose_mul, hD.eq, ht.eq, ← Matrix.mul_assoc, Matrix.mul_assoc T D D]
  refine h.trans (square_le_one ?_ (sub_le_self _ (smul_nonneg (by norm_num) hP.nonneg)))
  refine (neg_nonpos.mpr zero_le_one).trans (sub_nonneg.mpr ?_)
  exact (smul_le_smul_of_nonneg_right (show (1/2 : ℝ) ≤ 1 by norm_num)
    hP.nonneg).trans (by rw [one_smul]; exact hP.le_one)

private theorem cross_le (hP : IsStarProjection P) (X : Matrix ι ι ℂ)
    (hX : Xᴴ * X ≤ 1) (ht : 0 < t) : P * X + Xᴴ * P ≤ t • 1 + t⁻¹ • P := by
  have h := nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self (P - t • X))
  rw [conjTranspose_sub, conjTranspose_smul, star_trivial, hP.isSelfAdjoint.isHermitian.eq,
    sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP.isIdempotentElem.eq, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul] at h
  apply (smul_le_smul_iff_of_pos_left ht).mp
  rw [smul_add, smul_add, smul_inv_smul₀ ht.ne']
  calc
    _ ≤ t • (t • (Xᴴ * X)) + P := by
      rw [← sub_nonneg]
      convert h using 1
      module
    _ ≤ _ := by gcongr

/-- A difference of two positive contractions is controlled by the
projection onto the coordinates where their compressions may differ. -/
theorem sub_le_of_compression_eq (hA : 0 ≤ A) (ha : A ≤ 1) (hB : 0 ≤ B) (hb : B ≤ 1)
    (hP : IsStarProjection P) (he : (1 - P) * A * (1 - P) = (1 - P) * B * (1 - P))
    (ht : 0 < t) : A - B ≤ t • 1 + t⁻¹ • P := by
  let D := A - B
  have hD : D.IsHermitian := (nonneg_iff_posSemidef.mp hA).isHermitian.sub
    (nonneg_iff_posSemidef.mp hB).isHermitian
  have hd : -1 ≤ D := (neg_le_neg hb).trans (by rw [← zero_sub]; exact sub_le_sub_right hA _)
  have hu : D ≤ 1 := (sub_le_self A hB).trans ha
  have hz : (1 - P) * D * (1 - P) = 0 := by
    unfold D
    rw [Matrix.mul_sub _ A B, sub_mul, he, sub_self]
  rw [sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, sub_mul] at hz
  refine le_of_eq_of_le ?_ (cross_le hP _ (half_projection_product hP hD hd hu) ht)
  rw [conjTranspose_mul, hD.eq, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
    star_trivial, hP.isSelfAdjoint.isHermitian.eq, ← Matrix.mul_assoc, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_smul, sub_mul, Matrix.one_mul, Matrix.smul_mul]
  simp only [Matrix.smul_mul, sub_mul]
  change D = _
  conv_lhs => rw [← sub_zero D, ← hz]
  module

private theorem compression_eq (p : ι → Prop) [DecidablePred p]
    (he : ∀ i j, ¬p i → ¬p j → A i j = B i j) :
    let Q : Matrix ι ι ℂ := 1 - diagonal (fun i ↦ if p i then 1 else 0)
    Q * A * Q = Q * B * Q := by
  intro Q
  have hQ : Q = diagonal (fun i ↦ if p i then 0 else 1) := by
    unfold Q
    rw [← diagonal_one, diagonal_sub]
    exact congrArg diagonal (funext fun i ↦ by split <;> simp)
  rw [hQ]
  ext i j
  rw [mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul]
  by_cases hi : p i
  · simp [hi]
  by_cases hj : p j
  · simp [hj]
  rw [he _ _ hi hj]

omit [Fintype ι] in
/-- **Sum of perturbations with sparse exceptional sets.** Two families
of effects agree off specified rows and columns. If any coordinate is
exceptional for at most a fraction `r` of terms, the difference per term
costs at most `t + r/t` in Loewner order, for every `t > 0`. -/
theorem sum_sub_le_of_sparse [Finite ι] {α : Type*} [Fintype α] {U V : α → Matrix ι ι ℂ}
    (hU : ∀ a, 0 ≤ U a ∧ U a ≤ 1) (hV : ∀ a, 0 ≤ V a ∧ V a ≤ 1)
    (p : α → ι → Prop) [∀ a, DecidablePred (p a)]
    (he : ∀ a i j, ¬p a i → ¬p a j → U a i j = V a i j)
    {r : ℝ} (hr : ∀ i, (#{a | p a i} : ℝ) ≤ Fintype.card α * r)
    (ht : 0 < t) :
    (∑ a, U a) - ∑ a, V a ≤ (Fintype.card α * (t + r/t)) • (1 : Matrix ι ι ℂ) := by
  let := Fintype.ofFinite ι
  let d (a : α) (i : ι) : ℂ := if p a i then 1 else 0
  have hp (a : α) : IsStarProjection (diagonal (d a)) := by
    constructor
    · rw [IsIdempotentElem, diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun i ↦ by unfold d; split <;> simp)
    · rw [IsSelfAdjoint, star_eq_conjTranspose, diagonal_conjTranspose]
      exact congrArg diagonal (funext fun i ↦ by rw [Pi.star_apply]; unfold d; split <;> simp)
  have hd : ∑ a, diagonal (d a) ≤ ((Fintype.card α : ℝ) * r) • (1 : Matrix ι ι ℂ) := by
    rw [show ∑ a, diagonal (d a) = diagonal (∑ a, d a) from
      (map_sum (diagonalAddMonoidHom ι ℂ) d univ).symm, ← diagonal_one,
      ← diagonal_smul, Matrix.le_iff, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    simp only [Pi.smul_apply, Finset.sum_apply, d, sum_boole, Complex.real_smul, mul_one]
    rw [sub_nonneg, ← Complex.ofReal_natCast, Complex.real_le_real]
    exact hr i
  rw [← sum_sub_distrib]
  refine (sum_le_sum (s := univ) (fun a _ ↦ sub_le_of_compression_eq
    (hU a).1 (hU a).2 (hV a).1 (hV a).2 (hp a) (compression_eq _ (he a)) ht)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, ← smul_sum]
  refine (add_le_add le_rfl (smul_le_smul_of_nonneg_left hd (inv_nonneg.mpr ht.le))).trans_eq ?_
  rw [smul_smul, smul_smul, ← add_smul, div_eq_mul_inv, mul_add, mul_comm t⁻¹, mul_assoc]

/-- If a perturbed Hermitian operator has the same eigenspace as a
reducing subspace, the separation of its top eigenvalue decreases by
at most the sum of the two one-sided errors. -/
theorem topGap_of_perturbation {E F δ c d : ℝ}
    (hP : IsStarProjection P) (hp : 0 < P) (hB : B.IsHermitian)
    (hu : A * P = E • P) (hv : B * P = F • P)
    (hg : A ≤ (E - δ) • (1 : Matrix ι ι ℂ) + δ • P)
    (hc : A - B ≤ c • (1 : Matrix ι ι ℂ)) (hd : B - A ≤ d • (1 : Matrix ι ι ℂ)) :
    B ≤ (F - (δ - (c + d))) • (1 : Matrix ι ι ℂ) + (δ - (c + d)) • P := by
  have he : E - F ≤ c := by
    have h := star_left_conjugate_le_conjugate hc P
    rw [hP.isSelfAdjoint.star_eq, Matrix.mul_assoc, sub_mul, hu, hv,
      ← sub_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hP.isIdempotentElem.eq] at h
    exact (smul_le_smul_iff_of_pos_right hp).mp h
  have hr := (sub_le_iff_le_add'.mp hd).trans (add_le_add hg le_rfl)
  have hh : (B * P).IsHermitian := by
    rw [hv]
    exact hP.isSelfAdjoint.isHermitian.smul (star_trivial _)
  have hq := hP.one_sub
  have hz : (1 - P) * P = 0 := by rw [sub_mul, Matrix.one_mul, hP.isIdempotentElem.eq, sub_self]
  calc
    B = B - B * P + F • P := by rw [hv, sub_add_cancel]
    _ ≤ (E - δ + d) • (1 - P) + F • P := by
      refine add_le_add ?_ le_rfl
      rw [sub_mul_projection_eq hB hP hh]
      refine (star_left_conjugate_le_conjugate hr (1 - P)).trans_eq ?_
      rw [hq.isSelfAdjoint.star_eq]
      simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hz, smul_zero, add_zero,
        add_mul, Matrix.smul_mul, hq.isIdempotentElem.eq, add_smul]
    _ ≤ (F - (δ - (c + d))) • (1 - P) + F • P :=
      add_le_add (smul_le_smul_of_nonneg_right (by linarith) hq.nonneg) le_rfl
    _ = _ := by rw [smul_sub]; module

end Matrix
