/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Projection.ShiftedDensityTruncation
public import Mathlib.Basic.NNReal.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A spectral alternative from two Gaussian tests

A nonvanishing filtered amplitude locates spectrum near the center.
When the only possible eigenvalue below a positive threshold is e,
compare two variances to locate e much more accurately. The scalar
argument never divides by a possibly small amplitude.
-/

@[expose] public section

open Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusCover

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ} {d e : ℝ}

/-- Response of the filter at energy x relative to its center. -/
noncomputable def response (s : ℝ≥0) (x : ℝ) := Real.exp (-(s : ℝ) * x ^ 2 / 2)

theorem response_pos (s : ℝ≥0) (x : ℝ) : 0 < response s x := Real.exp_pos _

theorem response_le (s : ℝ≥0) {x : ℝ} (h : d ≤ |x|) (hd : 0 ≤ d) :
    response s x ≤ response s d := by
  have hs : d ^ 2 ≤ x ^ 2 := by simpa using pow_le_pow_left₀ hd h 2
  unfold response
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr s.coe_nonneg)

theorem response_mono (s : ℝ≥0) (d : ℝ) : response (s + s) d ≤ response s d := by
  unfold response
  apply Real.exp_le_exp.mpr
  rw [NNReal.coe_add]
  gcongr
  exact le_add_of_nonneg_right s.coe_nonneg

theorem exists_spectrum_near (G : Matrix n n ℂ) (s : ℝ≥0) (hd : 0 ≤ d)
    (h : response s d < ‖cfc (response s) G‖) :
    ∃ x ∈ spectrum ℝ G, |x| < d := by
  by_contra! hfar
  exact h.not_ge (norm_cfc_le (response_pos _ _).le fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (response_pos _ _)]
    exact response_le s (hfar x hx) hd)

private theorem below_eq_cfc (hG : G.IsHermitian) (d : ℝ) :
    1 - spectralProjectionGE G d = cfc (fun x : ℝ ↦ if d ≤ x then 0 else 1) G := by
  have he : (fun x : ℝ ↦ if d ≤ x then (0 : ℝ) else 1) =
      (fun x : ℝ ↦ 1 - (if d ≤ x then 1 else 0)) := by
    funext x
    split <;> simp
  rw [he, cfc_sub (fun _ ↦ 1) (fun x ↦ if d ≤ x then 1 else 0) G
    continuousOn_const (G.finite_real_spectrum.continuousOn _), cfc_const _ G
    hG.isSelfAdjoint, map_one, spectralProjectionGE]

theorem norm_below_le (hG : G.IsHermitian) (d : ℝ) :
    ‖1 - spectralProjectionGE G d‖ ≤ 1 := by
  rw [below_eq_cfc hG]
  apply norm_cfc_le zero_le_one
  intro x _
  split <;> simp

/-- Allows arbitrary multiplicity, including an untouched purification register. -/
theorem response_isolated (hG : G.IsHermitian) (s : ℝ≥0) (hd : 0 ≤ d)
    (hgap : ∀ x ∈ spectrum ℝ G, x = e ∨ d ≤ x) :
    ‖cfc (response s) G - response s e • (1 - spectralProjectionGE G d)‖ ≤ response s d := by
  have hf (f : ℝ → ℝ) := G.finite_real_spectrum.continuousOn f
  rw [below_eq_cfc hG, ← cfc_const_mul _ _ _ (hf _), ← cfc_sub _ _ _ (hf _) (hf _)]
  apply norm_cfc_le (response_pos _ _).le
  intro x hx
  by_cases h : d ≤ x
  · simp only [ite_eq_left h, mul_zero, sub_zero, Real.norm_eq_abs, abs_of_pos (response_pos _ _)]
    exact response_le s (h.trans (le_abs_self _)) hd
  · rw [ite_eq_right h, mul_one, (hgap x hx).resolve_right h, sub_self, norm_zero]
    exact (response_pos _ _).le

/-- Suppression at variance s and survival at variance 2s trap the energy.
The left side is informative as soon as the overlap z exceeds the error b. -/
theorem two_variances (s : ℝ≥0) {z b u : ℝ}
    (h₁ : response s e * u ≤ z + b) (h₂ : z - b ≤ response (s + s) e * u)
    (hz : b ≤ z) : (z - b) * (s : ℝ) * e ^ 2 ≤ 4 * b := by
  let x := (s : ℝ) * e ^ 2 / 2
  have he : Real.exp x * (response (s + s) e * u) = response s e * u := by
    unfold response x
    rw [← mul_assoc, ← Real.exp_add, NNReal.coe_add]
    ring_nf
  have hb := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (sub_nonneg.mpr hz)).trans
    (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos x).le)
  rw [he] at hb
  unfold x at hb
  linarith

end TNLean.PEPS.TorusCover
