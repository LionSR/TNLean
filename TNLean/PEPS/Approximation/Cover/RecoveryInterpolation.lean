/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.StripDerivative
public import QICLean.ManyBody.Entropy.GibbsMarkov.ComplexPower
import QICLean.ManyBody.Entropy.Filter.Power
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Interpolating the overlap of a preparation

A factor is a matrix and a real exponent. At a point on the right-hand
boundary we allow an extra imaginary part, common to the whole list. The
overlap there is bounded below by the exponential of the expected sum of
logarithms. The order of the factors is arbitrary.
-/

@[expose] public section

open Matrix Complex ManyBody.GlobalMarkov HadamardThreeLines
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusCover

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The factors are ordered from left to right. -/
noncomputable def powerProduct (l : List (Matrix X X ℂ × ℝ)) (z : ℂ) : Matrix X X ℂ :=
  (l.map fun p ↦ posDefPow p.1 (z * p.2)).prod

/-- The derivative of the product at zero. -/
noncomputable def logSum (l : List (Matrix X X ℂ × ℝ)) : Matrix X X ℂ :=
  (l.map fun p ↦ (p.2 : ℂ) • CFC.log p.1).sum

theorem powerProduct_zero (l : List (Matrix X X ℂ × ℝ)) : powerProduct l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons p l ih => simp [powerProduct] at ih ⊢

theorem powerProduct_cons (M : Matrix X X ℂ) (a : ℝ) (l : List (Matrix X X ℂ × ℝ)) (z : ℂ) :
    powerProduct ((M, a) :: l) z = posDefPow M (z * a) * powerProduct l z := by
  rw [powerProduct, List.map_cons, List.prod_cons]
  rfl

theorem differentiable_powerProduct (l : List (Matrix X X ℂ × ℝ)) :
    Differentiable ℂ (powerProduct l) := by
  induction l with
  | nil => exact differentiable_const _
  | cons p l ih =>
    obtain ⟨M, a⟩ := p
    simp only [funext (powerProduct_cons M a l)]
    exact ((differentiable_posDefPow M).comp
      ((differentiable_id (𝕜 := ℂ)).mul_const (a : ℂ))).mul ih

theorem hasDerivAt_powerProduct_zero (l : List (Matrix X X ℂ × ℝ)) :
    HasDerivAt (powerProduct l) (logSum l) 0 := by
  induction l with
  | nil => simpa [logSum] using! hasDerivAt_const (0 : ℂ) (1 : Matrix X X ℂ)
  | cons p l ih =>
    obtain ⟨M, a⟩ := p
    have hx := ((hasDerivAt_posDefPow M (0 * (a : ℂ))).scomp (0 : ℂ)
      ((hasDerivAt_id' (0 : ℂ)).mul_const (a : ℂ))).mul ih
    rw [funext (powerProduct_cons M a l)]
    simpa [Function.comp_def, logSum, powerProduct_zero] using! hx

theorem norm_powerProduct_im_le (l : List (Matrix X X ℂ × ℝ)) {z : ℂ} (hz : z.re = 0) :
    ‖powerProduct l z‖ ≤ 1 := by
  induction l with
  | nil =>
    exact CStarRing.norm_le_one_of_mem_unitary (show (1 : Matrix X X ℂ) ∈ unitary _ from
      one_mem _)
  | cons p l ih =>
    obtain ⟨M, a⟩ := p
    have he : z * (a : ℂ) = ((z.im * a : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hz]
    rw [powerProduct_cons, he]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (CStarRing.norm_le_one_of_mem_unitary
        (posDefPow_im_mem_unitaryGroup M _))).trans ih)

theorem bound_powerProduct (l : List (Matrix X X ℂ × ℝ)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖powerProduct l z‖ ≤ b := by
  induction l with
  | nil =>
    exact ⟨‖(1 : Matrix X X ℂ)‖, norm_nonneg _, fun _ _ _ ↦ le_rfl⟩
  | cons p l ih =>
    obtain ⟨M, a⟩ := p
    obtain ⟨b, hb, h⟩ := ih
    obtain ⟨c, hc⟩ := norm_posDefPow_le_on_strip M (-|a|) |a|
    refine ⟨max 0 c * b, mul_nonneg (le_max_left _ _) hb, fun z hz hz' ↦ ?_⟩
    have hza : |(z * (a : ℂ)).re| ≤ |a| := by
      rw [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, abs_mul, abs_of_nonneg hz]
      exact mul_le_of_le_one_left (abs_nonneg _) hz'
    rw [powerProduct_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul ((hc _ (abs_le.mp hza).1
      (abs_le.mp hza).2).trans (le_max_right _ _)) (h z hz hz') (norm_nonneg _) (le_max_left _ _))

private theorem bound_matrix_element (Ω : EuclideanSpace ℂ X) (hΩ : ‖Ω‖ = 1)
    (A : Matrix X X ℂ) : ‖⟪Ω, toEuclideanLin A Ω⟫_ℂ‖ ≤ ‖A‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hΩ, one_mul]
  simpa [hΩ] using norm_toEuclideanLin_apply_le A Ω

/-- A common imaginary parameter suffices for the entire product. -/
theorem exists_large_powerProduct (l : List (Matrix X X ℂ × ℝ))
    {Ω : EuclideanSpace ℂ X} (hΩ : ‖Ω‖ = 1) {a : ℝ}
    (ha : a < (⟪Ω, toEuclideanLin (logSum l) Ω⟫_ℂ).re) :
    ∃ z : ℂ, z.re = 1 ∧ Real.exp a < ‖⟪Ω, toEuclideanLin (powerProduct l z) Ω⟫_ℂ‖ := by
  let g := (innerSL ℂ Ω).comp (Entropy.applyCLM Ω)
  let f := g ∘ powerProduct l
  have hd := g.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_powerProduct_zero l)
  apply exists_large_boundary (f := f) (g.differentiable.comp (differentiable_powerProduct l))
    _ _ _ hd ha
  · obtain ⟨b, _, hb⟩ := bound_powerProduct l
    refine ⟨b, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (bound_matrix_element Ω hΩ _).trans (hb z hz.1 hz.2)
  · exact fun z hz ↦ (bound_matrix_element Ω hΩ _).trans (norm_powerProduct_im_le l hz)
  · change ⟪Ω, toEuclideanLin (powerProduct l 0) Ω⟫_ℂ = 1
    rw [powerProduct_zero, Matrix.toEuclideanLin_one_apply, inner_self_eq_norm_sq_to_K, hΩ]
    simp

end TNLean.PEPS.TorusCover
