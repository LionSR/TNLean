/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential precision at scale `s`

Use `L = ⌈exp (c s)⌉` in the reset. The loss from rounding still
leaves room for the error inherited from scale `2 s`. The threshold
absorbs a quadratic volume and an arbitrary fixed prefactor.
-/

@[expose] public section

open Filter

namespace TNLean.PEPS.Approximation.Tips

noncomputable def decay (c s : ℝ) : ℝ := 2 * Real.exp (-(c * s))

theorem decay_nonneg (c s : ℝ) : 0 ≤ decay c s := by unfold decay; positivity

private theorem quadratic {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ s : ℝ in atTop, C * s ^ 2 ≤ Real.exp (a * s) := by
  have ht := (Real.tendsto_exp_div_pow_atTop 2).comp (tendsto_id.const_mul_atTop ha)
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (eventually_ge_atTop (C / a ^ 2))]
    with s hs h
  change C / a ^ 2 ≤ Real.exp (a * s) / (a * s) ^ 2 at h
  have h' := (le_div_iff₀ (by positivity : 0 < (a * s) ^ 2)).mp h
  rwa [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at h'

/-- The inequalities used to pass from a large scale to the finer one. -/
def Precise (D M C E c s : ℝ) (L : ℕ) : Prop :=
  M ≤ (L : ℝ) ∧ D * Real.log L ≤ s ∧ C * s ^ 2 ≤ (L : ℝ) ^ 2 ∧
  E * s ^ 2 * Real.exp (-(s / 16)) ≤ Real.exp (-(s / 32)) ∧
  decay c (2 * s) ≤ (L : ℝ) ^ (-(1 : ℝ)) ∧
  (L : ℝ) ^ (-(1 : ℝ)) + (L : ℝ) ^ (-(1 : ℝ)) ≤ decay c s

theorem exists_precision {D : ℝ} (hD : 1 ≤ D) (M C E : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ s₀ : ℝ, 2 ≤ s₀ ∧ ∀ s ≥ s₀, ∃ L : ℕ, Precise D M C E c s L := by
  have hDp : 0 < D := by linarith
  let c := (2 * D)⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  suffices ∀ᶠ s : ℝ in atTop, 2 ≤ s ∧ ∃ L : ℕ, Precise D M C E c s L by
    obtain ⟨s₀, hs⟩ := eventually_atTop.mp this
    exact ⟨s₀, (hs s₀ le_rfl).1, fun s h ↦ (hs s h).2⟩
  have ht := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop (2 : ℝ), quadratic hc C, quadratic (a := 1 / 32)
    (by norm_num) E, ht.eventually (eventually_ge_atTop (max 4 M))] with s hs hC hE hx
  let x := Real.exp (c * s)
  let L := ⌈x⌉₊
  obtain ⟨h4, hM⟩ := max_le_iff.mp (show max 4 M ≤ x from hx)
  have hx0 : 0 < x := by linarith
  have hlo : x ≤ L := Nat.le_ceil x
  have hhi : (L : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have hL : 0 < (L : ℝ) := hx0.trans_le hlo
  have h2 : 2 * L ≤ x * x := by nlinarith [mul_le_mul_of_nonneg_right h4 hx0.le]
  refine ⟨hs, L, hM.trans hlo, ?_, hC.trans (hlo.trans ?_), ?_, ?_, ?_⟩
  · have hh : (L : ℝ) ≤ Real.exp (c * s + c * s) := by
      rw [Real.exp_add]
      change (L : ℝ) ≤ x * x
      linarith
    have hh' := Real.log_le_log hL hh
    rw [Real.log_exp] at hh'
    refine (mul_le_mul_of_nonneg_left hh' hDp.le).trans_eq ?_
    unfold c
    field_simp
    ring
  · nlinarith
  · refine (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  · rw [Real.rpow_neg_one, decay, Real.exp_neg,
      show c * (2 * s) = c * s + c * s by ring, Real.exp_add]
    change 2 * (x * x)⁻¹ ≤ (L : ℝ)⁻¹
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) hL, one_mul]
    exact h2
  · rw [Real.rpow_neg_one, decay, Real.exp_neg, two_mul]
    have hh : (L : ℝ)⁻¹ ≤ x⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hx0 hlo
    exact add_le_add hh hh

end TNLean.PEPS.Approximation.Tips
