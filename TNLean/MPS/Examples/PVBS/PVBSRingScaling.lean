/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingGap
import TNLean.Algebra.CycleDirichlet

/-!
# Finite-size corrections for the one-species PVBS ring

The exact gap approaches the bulk value with a uniform inverse-square
error, including at criticality. Off the resonance, the radial mass and
the phase mismatch contribute additively to the scaling limit.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor

variable {N : ℕ}

/-- At a zero-mode resonance the periodic gap is twice the open one.
Elsewhere it is at most the open one. -/
theorem pvbsRingGap_compare_open (q : ℂ) (hN : 2 ≤ N) :
    (q ^ N = 1 → pvbsRingGap q N = 2 * pvbsOpenGap q N) ∧
    (q ^ N ≠ 1 → pvbsRingGap q N ≤ pvbsOpenGap q N) := by
  have hn : 0 < N := by omega
  constructor
  · intro h
    rw [pvbsRingGap, ite_eq_left h, pvbsOpenGap, Complex.norm_eq_one_of_pow_eq_one h hn.ne']
    norm_num
  · intro h
    rw [pvbsRingGap, ite_eq_right h, ← pvbsPeriodicMinDispersion_eq_arg_pow q hN]
    exact (pvbsPeriodicMinDispersion_bounds ‖q‖ (norm_nonneg q) q.arg hn).2

/-- The true finite-ring gap is strictly positive for every parameter. -/
theorem pvbsRingGap_pos (q : ℂ) (hN : 2 ≤ N) : 0 < pvbsRingGap q N := by
  by_cases h : q ^ N = 1
  · rw [(pvbsRingGap_compare_open q hN).1 h]
    exact mul_pos zero_lt_two (pvbsOpenGap_pos q hN)
  rw [pvbsRingGap, ite_eq_right h, ← pvbsPeriodicMinDispersion_eq_arg_pow q hN]
  have hle := (pvbsPeriodicMinDispersion_bounds ‖q‖ (norm_nonneg q) q.arg
    (by omega : 0 < N)).1
  exact lt_of_le_of_ne (le_trans (by positivity) hle)
    (Ne.symm <| mt (pvbsPeriodicMinDispersion_eq_zero_iff q hN).mp h)

/-- The correction is bounded by `π²/N²` uniformly in `q`, including
the jump when the lowest mode becomes a ground state. -/
theorem pvbsRingGap_bounds (q : ℂ) (hN : 2 ≤ N) :
    0 ≤ pvbsRingGap q N - (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) ∧
    (N : ℝ) ^ 2 * (pvbsRingGap q N - (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2)) ≤ π ^ 2 := by
  have hn : 0 < N := by omega
  have he := (pvbsOpenGap_error q hn).1
  have hs := pvbsRingGap_compare_open q hN
  by_cases h : q ^ N = 1
  · rw [hs.1 h, Complex.norm_eq_one_of_pow_eq_one h hn.ne']
    rw [Complex.norm_eq_one_of_pow_eq_one h hn.ne'] at he
    norm_num at he ⊢
    exact ⟨(pvbsOpenGap_pos q hN).le, by linarith only [he]⟩
  · constructor
    · rw [sub_nonneg, pvbsRingGap, ite_eq_right h, ← pvbsPeriodicMinDispersion_eq_arg_pow q hN]
      exact (pvbsPeriodicMinDispersion_bounds ‖q‖ (norm_nonneg q) q.arg hn).1
    have hw : 2 * ‖q‖ / (1 + ‖q‖ ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith only [sq_nonneg (‖q‖ - 1)]
    have hu := mul_le_mul_of_nonneg_left (hs.2 h) (sq_nonneg (N : ℝ))
    linarith only [hu, he, mul_le_mul_of_nonneg_right hw (sq_nonneg π), sq_nonneg π]

/-- The thermodynamic limit of the actual periodic gaps, for every
complex parameter and with no condition on the sequence of lengths. -/
theorem tendsto_pvbsRingGap (q : ℂ) :
    Tendsto (pvbsRingGap q) atTop (𝓝 ((‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun n : ℕ ↦ (π / n) ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop π).pow 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop 2] with n hn
  obtain ⟨hl, hu⟩ := pvbsRingGap_bounds q hn
  have hn' : 0 < n := by omega
  rw [Real.norm_eq_abs, abs_of_nonneg hl, div_pow, le_div_iff₀ (by positivity), mul_comm]
  exact hu

/-- **Critical window away from exact resonances.** Both radial
displacement and phase winding enter the limiting coefficient. -/
theorem tendsto_sq_mul_pvbsRingGap {q : ℕ → ℂ} {c a : ℝ}
    (hm : Tendsto (fun n : ℕ ↦ (n : ℝ) * (‖q n‖ - 1)) atTop (𝓝 c))
    (ha : Tendsto (fun n : ℕ ↦ |(q n ^ n).arg|) atTop (𝓝 a))
    (hne : ∀ᶠ n in atTop, q n ^ n ≠ 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * pvbsRingGap (q n) n)
      atTop (𝓝 ((c ^ 2 + a ^ 2) / 2)) := by
  refine (Real.tendsto_sq_mul_cosine_dispersion (r := fun n ↦ ‖q n‖) hm ha).congr' ?_
  filter_upwards [hne] with n h
  rw [pvbsRingGap, ite_eq_right h, show |(q n ^ n).arg| / (n : ℝ) = |(q n ^ n).arg / n| by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)], cos_abs]

/-- On any diverging sequence of resonant lengths the coefficient is
`π²`, including when the hopping phases vary with the length. -/
theorem tendsto_sq_mul_pvbsRingGap_resonant {q : ℕ → ℂ} {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (h : ∀ᶠ k in atTop, q k ^ n k = 1) :
    Tendsto (fun k ↦ (n k : ℝ) ^ 2 * pvbsRingGap (q k) (n k)) atTop (𝓝 (π ^ 2)) := by
  have ht := ((Real.tendsto_sq_mul_one_sub_cos_div (x := fun _ ↦ π)
    tendsto_const_nhds).comp hn).const_mul 2
  rw [show 2 * (π ^ 2 / 2) = π ^ 2 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [h] with k hk
  rw [Function.comp_apply, pvbsRingGap, ite_eq_left hk, mul_left_comm]

end MPSTensor
