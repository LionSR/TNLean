/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Real.ChebyshevFilter
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# A Chebyshev polynomial nearly constant on a narrow low band

Normalize at a lower enclosure for the entire band. The upper and lower
bounds there are both needed for approximating the orthogonal projector.
On the high spectrum we use the standard ALVV suppression estimate
(arXiv:1602.08828v2, Theorem 4.2) in the form available in QICLean.
-/

@[expose] public section

open Polynomial Polynomial.Chebyshev

namespace TNLean.MPS.AreaLaw.MixedProjector

private theorem chebyshev_increasing (n : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (T ℝ (n : ℤ)).eval x ≤ (T ℝ (n : ℤ)).eval y := by
  have eval (z : ℝ) (hz : 1 ≤ z) :
      (T ℝ (n : ℤ)).eval z = Real.cosh (n * Real.arcosh z) := by
    simpa only [T_real_cosh, Int.cast_natCast] using
      (congrArg (fun t : ℝ ↦ (T ℝ (n : ℤ)).eval t) (Real.cosh_arcosh hz)).symm
  rw [eval x hx, eval y (hx.trans hxy), Real.cosh_le_cosh,
    abs_of_nonneg (mul_nonneg n.cast_nonneg (Real.arcosh_nonneg hx)),
    abs_of_nonneg (mul_nonneg n.cast_nonneg (Real.arcosh_nonneg (hx.trans hxy)))]
  exact mul_le_mul_of_nonneg_left
    ((Real.arcosh_le_arcosh (by linarith) (by linarith)).mpr hxy) n.cast_nonneg

private theorem low_error (n : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 < y) (hxy : x ≤ y) :
    |1 - (T ℝ (n : ℤ)).eval x / (T ℝ (n : ℤ)).eval y| ≤
      n * (y - x) / (y - 1) := by
  have hT : 0 < (T ℝ (n : ℤ)).eval y :=
    zero_lt_one.trans_le (one_le_eval_T_real _ hy.le)
  have hm := chebyshev_increasing n hx hxy
  have hs : y - 1 ≤ √(y ^ 2 - 1) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have h := (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hm)).trans
    (sqrt_mul_eval_T_sub_le n hx hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hT).mpr hm)), one_sub_div hT.ne',
    div_le_div_iff₀ hT (sub_pos.mpr hy), mul_comm _ (y - 1)]
  exact h

/-- A degree-`n` filter normalized at `a` falls by at most `n * (x - a) / d`
before the start `a + d` of the excited range. The suppression is exponential
in the degree divided by the square root of the bandwidth-to-gap ratio. -/
theorem exists_flat_filter (n : ℕ) {a d U : ℝ}
    (hd : 0 < d) (hU : d ≤ U) (ha : 0 ≤ a + d) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧
      (∀ x : ℝ, a ≤ x → x ≤ a + d → |1 - p.eval x| ≤ n * (x - a) / d) ∧
      ∀ x : ℝ, a + d ≤ x → x ≤ U →
        |p.eval x| ≤ 2 * Real.exp (-2 * n * √(d / (4 * U))) := by
  have hu : 0 < U := hd.trans_le hU
  let y := fun x : ℝ ↦ 1 + (a + d - x) / U
  let f : Polynomial ℝ := C (1 + (a + d) / U) + C (-1 / U) * X
  have hf (x : ℝ) : f.eval x = y x := by simp [f, y]; ring
  have hdeg : f.natDegree = 1 := by
    simpa only [f, natDegree_C_add] using
      natDegree_C_mul_X (-1 / U) (div_ne_zero (by norm_num) hu.ne')
  have hy : y a = 1 + d / U := by simp [y]
  have hy1 : 1 < y a := by rw [hy]; exact lt_add_of_pos_right _ (by positivity)
  let D := (T ℝ (n : ℤ)).eval (y a)
  have hD : 0 < D := zero_lt_one.trans_le (one_le_eval_T_real _ hy1.le)
  let p : Polynomial ℝ := D⁻¹ • (T ℝ (n : ℤ)).comp f
  have hp (x : ℝ) : p.eval x = (T ℝ (n : ℤ)).eval (y x) / D := by
    simp only [p, eval_smul, smul_eq_mul, eval_comp, hf, div_eq_inv_mul]
  refine ⟨p, ?_, ?_, ?_⟩
  · simp only [p, natDegree_smul _ (inv_ne_zero hD.ne'), natDegree_comp, natDegree_T,
      Int.natAbs_natCast, hdeg, mul_one, le_refl]
  · intro x hx hxd
    have h1 : 1 ≤ y x := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hxd) hu.le)
    have hm : y x ≤ y a := add_le_add_right
      (div_le_div_of_nonneg_right (by linarith : a + d - x ≤ a + d - a) hu.le) _
    rw [hp]
    refine (low_error n h1 hy1 hm).trans_eq ?_
    rw [hy, show y x = 1 + (a + d - x) / U from rfl]
    ring_nf
    field_simp
  · intro x hx hxu
    have h1 : |y x| ≤ 1 := by
      unfold y
      rw [abs_le]
      constructor
      · have hl : -1 ≤ (a + d - x) / U := (le_div_iff₀ hu).mpr (by linarith)
        linarith
      · exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)
    have hratio : d / (4 * U) ≤ (y a - 1) / (y a + 1) := by
      have hsmall : d / U ≤ 1 := (div_le_one hu).mpr hU
      rw [hy, add_sub_cancel_left, show d / (4 * U) = (d / U) / 4 by ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hd' : 1 / 2 * Real.exp (2 * n * √(d / (4 * U))) ≤ D :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hratio) (by positivity)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (half_exp_sqrt_le_eval_T n hy1.le)
    rw [hp, abs_div, abs_of_pos hD, div_le_iff₀ hD]
    refine (abs_eval_T_real_le_one _ h1).trans ?_
    calc
      (1 : ℝ) = 2 * Real.exp (-2 * n * √(d / (4 * U))) *
          (1 / 2 * Real.exp (2 * n * √(d / (4 * U)))) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        ring_nf
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hd' (by positivity)

end TNLean.MPS.AreaLaw.MixedProjector
