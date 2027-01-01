/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Halves

/-!
# Exponential estimates for the two errors

A bound of the form `exp (-(a * s))` at sufficiently large scales
survives finite sums, fixed polynomial factors, and square roots.
These rules avoid a separate choice of thresholds for each loss.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams
open Filter

/-- Eventual exponential upper bound. Only an upper bound is used,
even when the expression happens to be nonnegative. -/
def ExpBound (f : ℝ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ s : ℝ in atTop, f s ≤ Real.exp (-(a * s))

variable {f g : ℝ → ℝ} {a C : ℝ}

theorem ExpBound.mono (h : ExpBound f) (hle : ∀ᶠ s : ℝ in atTop, g s ≤ f s) :
    ExpBound g := by
  obtain ⟨a, ha, hb⟩ := h
  exact ⟨a, ha, (hle.and hb).mono fun _ h' ↦ h'.1.trans h'.2⟩

theorem ExpBound.exp (ha : 0 < a) : ExpBound (fun s ↦ Real.exp (-(a * s))) :=
  ⟨a, ha, Eventually.of_forall fun _ ↦ le_rfl⟩

theorem ExpBound.sqrt (h : ExpBound f) : ExpBound (fun s ↦ √(f s)) := by
  obtain ⟨a, ha, hb⟩ := h
  refine ⟨a / 2, by positivity, ?_⟩
  filter_upwards [hb] with s hs
  rw [show -(a / 2 * s) = -(a * s) / 2 by ring, Real.exp_half]
  exact Real.sqrt_le_sqrt hs

theorem ExpBound.polynomial (h : ExpBound f) (hC : 0 ≤ C) (r : ℕ) :
    ExpBound (fun s ↦ C * s ^ r * f s) := by
  obtain ⟨a, ha, hb⟩ := h
  have ha' : 0 < a / 2 := by positivity
  have ht := (Real.tendsto_exp_div_pow_atTop r).comp (tendsto_id.const_mul_atTop ha')
  refine ⟨a / 2, ha', ?_⟩
  filter_upwards [hb, eventually_gt_atTop (0 : ℝ),
    ht.eventually (eventually_ge_atTop (C / (a / 2) ^ r))] with s hs hs' ht'
  change C / (a / 2) ^ r ≤ Real.exp (a / 2 * s) / (a / 2 * s) ^ r at ht'
  have hv := (le_div_iff₀ (by positivity : 0 < (a / 2 * s) ^ r)).mp ht'
  rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at hv
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C * s ^ r)).trans
    ((mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans_eq (by
      rw [← Real.exp_add]; congr 1; ring))

theorem ExpBound.scale (h : ExpBound f) (hC : 0 ≤ C) : ExpBound (fun s ↦ C * f s) := by
  simpa using h.polynomial hC 0

theorem ExpBound.add (h : ExpBound f) (h' : ExpBound g) : ExpBound (fun s ↦ f s + g s) := by
  obtain ⟨a, ha, hb⟩ := h
  obtain ⟨a', ha', hb'⟩ := h'
  refine ((ExpBound.exp (lt_min ha ha')).scale zero_le_two).mono ?_
  filter_upwards [hb, hb', eventually_ge_atTop (0 : ℝ)] with s hs hs' hs₀
  rw [two_mul]
  exact add_le_add (hs.trans (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hs₀))))
    (hs'.trans (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hs₀))))

theorem ExpBound.small (h : ExpBound f) (hC : 0 < C) :
    ∀ᶠ s : ℝ in atTop, f s < C := by
  obtain ⟨a, ha, hb⟩ := h
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  filter_upwards [hb, ht.eventually (gt_mem_nhds hC)] with s hs h' using hs.trans_lt h'

end TNLean.PEPS.TorusSeams
