/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.TwoSidedEvolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Partial evolution from a positive energy estimate

Filtering a collection of disjoint strips bounds the expectation of
their total positive energy. This controls the evolution of *every*
subsum, with no dependence on the number of terms or the operator norm
of the generator. Integrate one scalar amplitude after factoring the
generator through its positive square root.
-/

@[expose] public section

open Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    {p v : EuclideanSpace ℂ n} {s : ℝ≥0} {T δ : ℝ}

/-- The real expectation, without dividing by the squared norm. -/
noncomputable def energy (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) : ℝ :=
  (amplitude v v A).re

theorem energy_nonneg (h : 0 ≤ A) (v : EuclideanSpace ℂ n) : 0 ≤ energy A v := by
  rw [energy, amplitude_apply, re_inner_toEuclideanLin_eq_dotProduct]
  exact (nonneg_iff_posSemidef.mp h).re_dotProduct_nonneg _

theorem energy_mono (h : A ≤ B) (v : EuclideanSpace ℂ n) : energy A v ≤ energy B v := by
  simpa only [energy, map_sub, sub_re, sub_nonneg] using energy_nonneg (sub_nonneg.mpr h) v

theorem energy_gram (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    energy (Aᴴ * A) v = ‖toEuclideanLin A v‖ ^ 2 := by
  rw [energy, amplitude_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]

/-- A positive contraction moves a vector by at most the square root
of the loss of its squared norm. -/
theorem defect_sq_le_loss (h : 0 ≤ A) (ha : ‖A‖ ≤ 1) (v : EuclideanSpace ℂ n) :
    ‖toEuclideanLin A v - v‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖toEuclideanLin A v‖ ^ 2 := by
  have h1 := (CStarAlgebra.norm_le_one_iff_of_nonneg A h).mp ha
  have h2 : Aᴴ * A ≤ A := by
    rw [(nonneg_iff_posSemidef.mp h).isHermitian.eq]
    simpa only [mul_sub, mul_one, sub_nonneg] using
      (Commute.mul_nonneg h (sub_nonneg.mpr h1) ((Commute.one_right A).sub_right (.refl _)))
  have h3 := energy_mono h2 v
  rw [energy_gram, energy, amplitude_apply] at h3
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
  linarith

theorem norm_evolve (hA : A.IsHermitian) (t : ℝ) (v : EuclideanSpace ℂ n) :
    ‖toEuclideanLin (hermitianUnitaryPath A t) v‖ = ‖v‖ :=
  norm_toEuclideanLin_of_conjTranspose_mul_self (hermitianUnitaryPath_mem_unitary hA t).1 v

private theorem amplitude_rate (h : 0 ≤ A) (v : EuclideanSpace ℂ n) (t : ℝ) :
    ‖I * amplitude v v (A * hermitianUnitaryPath A t)‖ ≤ energy A v := by
  let B := CFC.sqrt A
  have hB : Bᴴ = B := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hb : Bᴴ * B = A := by rw [hB]; exact CFC.sqrt_mul_sqrt_self A h
  have hc : Commute B A := by
    nth_rw 1 [← hb, hB]
    exact (Commute.refl B).mul_right (.refl _)
  have he : Commute B (hermitianUnitaryPath A t) :=
    ((hc.smul_right I).smul_right t).exp_right
  rw [norm_mul, norm_I, one_mul, amplitude_apply]
  have hf : energy A v = ‖toEuclideanLin B v‖ ^ 2 := hb ▸ energy_gram B v
  rw [hf]
  nth_rw 1 [← hb]
  rw [Matrix.mul_assoc, he.eq, toEuclideanLin_mul_apply,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    toEuclideanLin_mul_apply, sq]
  exact (norm_inner_le_norm _ _).trans_eq
    (congrArg (_ * ·) (norm_evolve (nonneg_iff_posSemidef.mp h).isHermitian t _))

/-- Invariance for every positive generator dominated by B. -/
theorem partial_evolution (h : 0 ≤ A) (hab : A ≤ B) (t : ℝ) (v : EuclideanSpace ℂ n) :
    ‖toEuclideanLin (hermitianUnitaryPath A t) v - v‖ ^ 2 ≤ 2 * |t| * energy B v := by
  have ht := abs_nonneg t
  have hx := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (amplitude_derivative A v v s).hasDerivWithinAt)
    (fun s _ ↦ amplitude_rate h v s)
    (show (0 : ℝ) ∈ Set.Icc (-|t|) |t| from ⟨neg_nonpos.mpr ht, ht⟩) (abs_le.mp le_rfl)
  rw [hermitianUnitaryPath_zero, amplitude_one, sub_zero, Real.norm_eq_abs] at hx
  rw [norm_sub_rev] at hx
  have hh := (Complex.re_le_norm _).trans hx
  rw [sub_re, amplitude_apply, ← RCLike.re_to_complex, inner_self_eq_norm_sq] at hh
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), norm_evolve (nonneg_iff_posSemidef.mp h).isHermitian,
    RCLike.re_to_complex]
  linarith [mul_le_mul_of_nonneg_right (energy_mono hab v) ht]

end TNLean.PEPS.TorusCover
