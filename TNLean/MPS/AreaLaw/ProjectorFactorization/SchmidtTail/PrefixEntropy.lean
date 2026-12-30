/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Entropy and prefix mass

Let `p` be a decreasing finite probability vector, `H` its entropy and `F`
its prefix sums. At some positive rank `k` we have
`log k - a log F(k) ≤ H + a - 1 - log a`. For `a ≥ 1` the additive cost
is optimal over all such vectors. The proof uses the inequality
`z - log z ≥ 1` on each interval of cumulative probability, followed by
summation by parts.

Project estimate for the choice of initial Schmidt rank in Hastings,
arXiv:0705.2024v4, lines 526–557.
-/

@[expose] public section

open Finset Real

namespace Entropy

private theorem prefix_increment {x y p a : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) (he : y - x = p)
    (ha : 0 < a) (M : ℝ) :
    (M + log a + 2 - a) * p - negMulLog p - (a - 1) * (negMulLog y - negMulLog x) ≤
      p * (exp M * y ^ a - exp M * x ^ a) := by
  rcases hp.eq_or_lt with hp | hp
  · have hy : y = x := sub_eq_zero.mp (he.trans hp.symm)
    simp [hy, ← hp]
  let B := a - 2 - M - log a - log p
  let f (t : ℝ) := p * exp M * t ^ a + (a - 1) * negMulLog t + B * t
  let z (t : ℝ) := p * exp M * a * t ^ (a - 1)
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦
      z t + (a - 1) * (-log t - 1) + B) (convex_Ici _)
    · exact (((continuous_const.mul (continuous_rpow_const ha.le)).add
        (continuous_const.mul continuous_negMulLog)).add
        (continuous_const.mul continuous_id)).continuousOn
    · rw [interior_Ici]
      intro t ht
      have ht' : 0 < t := ht
      have h₁ := (hasDerivAt_rpow_const (p := a) (Or.inl ht'.ne')).const_mul (p * exp M)
      have h₂ := (hasDerivAt_negMulLog ht'.ne').const_mul (a - 1)
      rw [show z t = p * exp M * (a * t ^ (a - 1)) by unfold z; rw [mul_assoc _ a]]
      simpa only [mul_one, Pi.add_def, f] using
        (((h₁.add h₂).add ((hasDerivAt_id' t).const_mul B)).hasDerivWithinAt (s := Set.Ioi 0))
    · rw [interior_Ici]
      intro t ht
      have ht' : 0 < t := ht
      have hl := log_le_sub_one_of_pos (show 0 < z t by unfold z; positivity)
      unfold z at hl ⊢
      rw [log_mul (by positivity) (by positivity), log_rpow ht', log_mul (by positivity) ha.ne',
        log_mul hp.ne' (exp_pos _).ne', log_exp] at hl
      unfold B
      linarith only [hl]
  have hxy := sub_nonneg.mp (he.symm ▸ hp.le : 0 ≤ y - x)
  have h := hm hx (hx.trans hxy) hxy
  unfold f B at h
  rw [show negMulLog p = -p * log p from rfl]
  linear_combination h - (M + log a + log p + 2 - a) * he

/-- A decreasing probability vector tests the cumulative powers against
the largest ratio of a cumulative power to its rank. -/
theorem sum_mul_prefix_increment_le {n : ℕ} (p F : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : Antitone p) (hs : ∑ i ∈ range n, p i = 1)
    (hz : F 0 = 0) {K : ℝ} (he : ∀ i, 1 ≤ i → i ≤ n → F i ≤ i * K) :
    ∑ i ∈ range n, p i * (F (i + 1) - F i) ≤ K := by
  have h (i : ℕ) (hi : i ≤ n) : F i ≤ i * K := by
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simp [hz]
    exact he i hi' hi
  have hb := sum_range_by_parts p (fun i ↦ F (i + 1) - F i) n
  have hc := sum_range_by_parts p (fun _ ↦ K) n
  simp only [smul_eq_mul, sum_range_sub, hz, sub_zero] at hb
  simp only [smul_eq_mul, ← sum_mul, hs, one_mul, sum_const, card_range, nsmul_eq_mul] at hc
  rw [hb]
  refine le_trans ?_ hc.ge
  refine sub_le_sub (mul_le_mul_of_nonneg_left (h n le_rfl) (hp _)) (sum_le_sum fun i hi ↦ ?_)
  exact mul_le_mul_of_nonpos_left (h (i + 1) (by have := mem_range.mp hi; omega))
    (sub_nonpos.mpr (hm i.le_succ))

/-- **Entropy cost of a prefix.** Some positive prefix mass `F` at rank
`k` obeys `k / F^a ≤ exp(H + a - 1)/a`. -/
theorem exists_prefix_log_le_of_pos {n : ℕ} (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hm : Antitone p) (hs : ∑ i ∈ range n, p i = 1) {a : ℝ} (ha : 0 < a) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ 0 < ∑ j ∈ range k, p j ∧
      log k - a * log (∑ j ∈ range k, p j) ≤
        (∑ i ∈ range n, negMulLog (p i)) + a - 1 - log a := by
  let F (k : ℕ) := ∑ i ∈ range k, p i
  let M := (∑ i ∈ range n, negMulLog (p i)) + a - 1 - log a
  let G (k : ℕ) := exp M * (F k) ^ a
  have hz : F 0 = 0 := by simp [F]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hs)
  have h₁ : 1 ≤ ∑ i ∈ range n, p i * (G (i + 1) - G i) := by
    refine le_trans ?_ (sum_le_sum fun i _ ↦ prefix_increment (hp i)
      (show 0 ≤ F i from sum_nonneg fun j _ ↦ hp j)
      (show F (i + 1) - F i = p i by simp [F, sum_range_succ]) ha M)
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hs,
      sum_range_sub (fun i ↦ negMulLog (F i)), hz, show F n = 1 from hs,
      negMulLog_one, negMulLog_zero]
    unfold M
    exact le_of_eq (by ring)
  obtain ⟨k, hk, hmax⟩ := exists_max_image (Icc 1 n) (fun i ↦ G i / i)
    (nonempty_Icc.mpr hn)
  obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
  have hl := h₁.trans (sum_mul_prefix_increment_le p G hp hm hs
    (by simp [G, hz, zero_rpow ha.ne']) (fun i hi hn' ↦ by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity)).mp (hmax i (mem_Icc.mpr ⟨hi, hn'⟩))))
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk₁
  have hg : (k : ℝ) ≤ exp M * F k ^ a := (one_le_div hk').mp hl
  have hf : 0 < F k := by
    have hf₀ : 0 ≤ F k := sum_nonneg fun i _ ↦ hp i
    refine hf₀.lt_of_ne fun he ↦ hk'.not_ge ?_
    simpa [← he, zero_rpow ha.ne'] using hg
  refine ⟨k, hk₁, hk₂, hf, ?_⟩
  have h := log_le_log hk' hg
  rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos hf _).ne', log_exp, log_rpow hf] at h
  exact sub_le_iff_le_add.mpr h

end Entropy
