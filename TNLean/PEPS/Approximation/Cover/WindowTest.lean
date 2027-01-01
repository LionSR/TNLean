/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.GaussianWindow

/-!
# From a local test on the ket to a compressed observable

If P is the physical ground projection times the identity on the
spectators, then P A P is a scalar times P for every physical A. A
test on the ket only suffices to determine that scalar. There is no
loss depending on the dimension of the spectators.
-/

@[expose] public section

open Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusCover

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ}
    {Q R : EuclideanSpace ℂ n} {T δ : ℝ}

open scoped NNReal

private noncomputable def act (B : Matrix n n ℂ) (R : EuclideanSpace ℂ n) :
    Matrix n n ℂ →L[ℂ] EuclideanSpace ℂ n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ toEuclideanLin (B * M) R
      map_add' := fun M N ↦ by rw [Matrix.mul_add, map_add, LinearMap.add_apply]
      map_smul' := fun a M ↦ by
        rw [Matrix.mul_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }

/-- Control a centered observable B on a spectrally filtered ket. -/
theorem window_test (hG : G.IsHermitian) (hR : ‖R‖ ≤ 1) (s : ℝ≥0)
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) {B : Matrix n n ℂ}
    (h : ∀ t : ℝ, |t| ≤ T → ‖toEuclideanLin (B * hermitianUnitaryPath G t) R‖ ≤ δ) :
    ‖toEuclideanLin (B * window G s) R‖ ≤ δ + Real.exp (-T ^ 2 / (2 * (s : ℝ))) * ‖B‖ := by
  have hall (t : ℝ) : ‖act B R (hermitianUnitaryPath G t) - 0‖ ≤ ‖B‖ := by
    rw [sub_zero]
    change ‖toEuclideanLin (B * hermitianUnitaryPath G t) R‖ ≤ _
    rw [toEuclideanLin_mul_apply]
    exact (norm_toEuclideanLin_apply_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (evolved_norm_le hG hR _))
  have hnear (t : ℝ) (ht : |t| ≤ T) : ‖act B R (hermitianUnitaryPath G t) - 0‖ ≤ δ := by
    rw [sub_zero]
    exact h _ ht
  have ht := window_estimate hG s _ (norm_nonneg _) hT hδ hall hnear
  rw [sub_zero] at ht
  exact ht

/-- If W is within b of a scalar multiple of P, a test A on W R
controls the scalar by which A acts between the projections. -/
theorem compressed_test {A P W : Matrix n n ℂ} {x : ℂ} {a b : ℝ}
    (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hP : ‖P‖ ≤ 1) (hc : P * A * P = x • P)
    (hw : ‖W - a • P‖ ≤ b) (ht : ‖toEuclideanLin (A * W) R‖ ≤ δ) :
    ‖x‖ * ‖amplitude Q R (a • P)‖ ≤ δ + ‖A‖ * b := by
  have h₁ : ‖amplitude Q R (P * A * W)‖ ≤ δ := by
    rw [Matrix.mul_assoc, amplitude_apply, toEuclideanLin_mul_apply]
    exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans
      ((norm_toEuclideanLin_apply_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hP).trans ht)))
  have h₂ : ‖amplitude Q R (P * A * W) - amplitude Q R (P * A * (a • P))‖ ≤ ‖A‖ * b := by
    rw [← map_sub, ← Matrix.mul_sub]
    exact (norm_amplitude_le hQ hR _).trans ((norm_mul_le _ _).trans
      (mul_le_mul ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP))
        hw (norm_nonneg _) (norm_nonneg _)))
  have he : amplitude Q R (P * A * (a • P)) = x * amplitude Q R (a • P) := by
    rw [Matrix.mul_smul, hc, smul_comm a x, map_smul, smul_eq_mul]
  rw [he, norm_sub_rev] at h₂
  rw [← norm_mul]
  exact (norm_le_norm_add_norm_sub _ _).trans
    (add_le_add h₁ (by rwa [norm_sub_rev]))

end TNLean.PEPS.TorusCover
