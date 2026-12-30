/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.PrefixEntropy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sharpness of the entropy cost for a leading Schmidt block

For `a ≥ 1` the extremizing sequence has cumulative weights `(k/n)^(1/a)`.
The log cost of every positive prefix is exactly `log n`. The entropy
deficit tends to `a - 1 - log a`, so the constant in the prefix inequality
cannot be lowered even if the rank can depend on the whole spectrum.

Project result on the first stage of the approximation in Hastings,
arXiv:0705.2024v4, lines 526–557. This sharpness statement concerns
probability vectors, with no claim of optimality for gapped Hamiltonians.
-/

@[expose] public section

noncomputable section

open Real Finset Filter
open scoped Topology

namespace Entropy

variable {n : ℕ} {a : ℝ}

/-- The cumulative weights of an extremizing sequence. -/
def powerPrefix (n : ℕ) (a : ℝ) (i : ℕ) := ((i : ℝ) / n) ^ a⁻¹

/-- Successive differences of the power profile. The probability vector
uses just the first `n` differences, indexed from zero. -/
def powerMass (n : ℕ) (a : ℝ) (i : ℕ) := powerPrefix n a (i + 1) - powerPrefix n a i

private theorem prefix_zero (n : ℕ) (ha : 1 ≤ a) : powerPrefix n a 0 = 0 := by
  have : 0 < a := zero_lt_one.trans_le ha
  simp [powerPrefix, zero_rpow (inv_pos.mpr this).ne']

private theorem prefix_pos (hn : 0 < n) (a : ℝ) {i : ℕ} (hi : 0 < i) :
    0 < powerPrefix n a i := by unfold powerPrefix; positivity

private theorem power_row (hn : 0 < n) (ha : 1 ≤ a) {i : ℕ} (hi : 0 < i) (j : ℕ) :
    a * i * (powerPrefix n a j - powerPrefix n a i) ≤
      ((j : ℝ) - i) * powerPrefix n a i := by
  have ha' := zero_lt_one.trans_le ha
  have hp := prefix_pos hn a hi
  have hp' : 0 ≤ powerPrefix n a j := by unfold powerPrefix; positivity
  have h := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ powerPrefix n a j / powerPrefix n a i - 1 by linarith [div_nonneg hp' hp.le]) ha
  rw [add_sub_cancel, div_rpow hp' hp.le] at h
  have hpow (k : ℕ) : powerPrefix n a k ^ a = (k : ℝ) / n :=
    rpow_inv_rpow (by positivity) ha'.ne'
  rw [hpow, hpow, div_div_div_cancel_right₀ (by positivity : (n : ℝ) ≠ 0)] at h
  field_simp at h
  linarith only [h]

private theorem lower_mass (hn : 0 < n) (ha : 1 ≤ a) (i : ℕ) :
    powerPrefix n a (i + 1) ≤ a * ((i + 1 : ℕ) : ℝ) * powerMass n a i := by
  have h := power_row hn ha (Nat.succ_pos i) i
  rw [Nat.cast_succ] at h ⊢
  unfold powerMass
  linarith only [h]

theorem powerMass_pos (hn : 0 < n) (ha : 1 ≤ a) (i : ℕ) : 0 < powerMass n a i := by
  have h := (prefix_pos hn a (Nat.succ_pos i)).trans_le (lower_mass hn ha i)
  exact pos_of_mul_pos_right h (by positivity)

theorem powerMass_antitone (hn : 0 < n) (ha : 1 ≤ a) : Antitone (powerMass n a) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  refine le_of_mul_le_mul_left (le_trans ?_ (lower_mass hn ha i)) (by positivity)
  have h := power_row hn ha (Nat.succ_pos i) (i + 2)
  push_cast at h ⊢
  unfold powerMass
  linarith only [h]

theorem sum_powerMass (n : ℕ) (ha : 1 ≤ a) (k : ℕ) :
    ∑ i ∈ range k, powerMass n a i = powerPrefix n a k := by
  unfold powerMass
  rw [sum_range_sub, prefix_zero n ha, sub_zero]

private theorem prefix_last (hn : 0 < n) (a : ℝ) : powerPrefix n a n = 1 := by
  rw [powerPrefix, div_self (by positivity), one_rpow]

/-- Every starting rank has the same logarithmic cost. -/
theorem powerPrefix_cost (hn : 0 < n) (ha : 1 ≤ a) {k : ℕ} (hk : 0 < k) :
    log k - a * log (powerPrefix n a k) = log n := by
  have ha' := zero_lt_one.trans_le ha
  rw [powerPrefix, log_rpow (by positivity), log_div (by positivity) (by positivity),
    ← mul_assoc, mul_inv_cancel₀ ha'.ne']
  ring

private theorem cumulative_step {x y e : ℝ} (hx : 0 < x) (hxy : x ≤ y) (he : y - x ≤ e) :
    (y + negMulLog y - e * log y) - (x + negMulLog x - e * log x) ≤
      (y - x) * (-log y) := by
  have hy := hx.trans_le hxy
  have h := one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', inv_div] at h
  have hh := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub, mul_one, mul_div_cancel₀ _ hy.ne'] at hh
  unfold negMulLog
  linarith only [hh, mul_le_mul_of_nonneg_right he (sub_nonneg.mpr (log_le_log hx hxy))]

/-- The expected negative log of the cumulative probability is within
`p₀(1−log p₀)` of one for a decreasing probability vector with positive
leading term. -/
theorem le_sum_mul_neg_log_cumulative (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hm : Antitone p) (h₀ : 0 < p 0) (hs : ∑ i ∈ range n, p i = 1) :
    1 - (p 0 + negMulLog (p 0)) ≤
      ∑ i ∈ range n, p i * (-log (∑ j ∈ range (i + 1), p j)) := by
  let F (k : ℕ) := ∑ i ∈ range k, p i
  let g (i : ℕ) := F i + negMulLog (F i) - p 0 * log (F i)
  have hm' : Monotone F := fun _ _ h ↦ sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun i _ _ ↦ hp i)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hs)
  have h₁ : F 1 = p 0 := by simp [F]
  have hh : g n - g 1 ≤ ∑ i ∈ Ico 1 n, p i * (-log (F (i + 1))) := by
    rw [← sum_Ico_sub g hn]
    refine sum_le_sum fun i hi ↦ ?_
    have hF : F (i + 1) - F i = p i := by simp [F, sum_range_succ]
    have hl : 0 < F i := (h₀.trans_eq h₁.symm).trans_le (hm' (mem_Ico.mp hi).1)
    rw [← hF]
    exact cumulative_step hl (hm' (Nat.le_succ _)) (hF.le.trans (hm (Nat.zero_le _)))
  dsimp only [g] at hh
  rw [show F n = 1 from hs, h₁, log_one, negMulLog_one] at hh
  change _ ≤ ∑ i ∈ range n, p i * (-log (F (i + 1)))
  rw [← sum_range_add_sum_Ico _ hn, sum_range_one, zero_add, h₁]
  unfold negMulLog at hh ⊢
  linarith only [hh]

private theorem power_entropy_step (hn : 0 < n) (ha : 1 ≤ a) (i : ℕ) :
    negMulLog (powerMass n a i) ≤ (log n + log a) * powerMass n a i -
      (a - 1) * (powerMass n a i * (-log (powerPrefix n a (i + 1)))) := by
  have hi := Nat.succ_pos i
  have hp := powerMass_pos hn ha i
  have hl := log_le_log (prefix_pos hn a hi) (lower_mass hn ha i)
  rw [log_mul (by positivity) hp.ne', log_mul (by positivity) (by positivity)] at hl
  have h := powerPrefix_cost hn ha hi
  unfold negMulLog
  linarith only [mul_le_mul_of_nonneg_left hl hp.le, congrArg (fun x ↦ x * powerMass n a i) h]

/-- Explicit rate of convergence of the entropy deficit. -/
theorem powerMass_entropy_le (hn : 0 < n) (ha : 1 ≤ a) :
    ∑ i ∈ range n, negMulLog (powerMass n a i) ≤
      log n - (a - 1 - log a) +
        (a - 1) * (powerPrefix n a 1 + negMulLog (powerPrefix n a 1)) := by
  have hs := (sum_powerMass n ha n).trans (prefix_last hn a)
  have hc := le_sum_mul_neg_log_cumulative _ (fun i ↦ (powerMass_pos hn ha i).le)
    (powerMass_antitone hn ha) (powerMass_pos hn ha 0) hs
  simp only [sum_powerMass n ha] at hc
  rw [show powerMass n a 0 = powerPrefix n a 1 by simp [powerMass, prefix_zero n ha]] at hc
  refine le_trans (sum_le_sum fun i _ ↦ power_entropy_step hn ha i) ?_
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hs]
  linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ha)]

/-- The deficit for the power profile tends to the proposed additive
constant, with no choice of subsequence. -/
theorem tendsto_powerMass_deficit (ha : 1 ≤ a) :
    Tendsto (fun n : ℕ ↦ log n - ∑ i ∈ range n, negMulLog (powerMass n a i))
      atTop (𝓝 (a - 1 - log a)) := by
  have ha' := zero_lt_one.trans_le ha
  have hl : Tendsto (fun n : ℕ ↦ powerPrefix n a 1) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (inv_pos.mpr ha')).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine h.congr' ?_
    filter_upwards with n
    simp [powerPrefix, rpow_neg (Nat.cast_nonneg n), inv_rpow (Nat.cast_nonneg n)]
  have hh := continuous_negMulLog.continuousAt.tendsto.comp hl
  have he : Tendsto (fun n : ℕ ↦ (a - 1) * (powerPrefix n a 1 + negMulLog (powerPrefix n a 1)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hl.add hh).const_mul (a - 1)
  have hlow := (tendsto_const_nhds (x := a - 1 - log a) (f := atTop (α := ℕ))).sub he
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    linarith only [powerMass_entropy_le hn ha]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨k, hk, -, -, h⟩ := exists_prefix_log_le_of_pos (powerMass n a)
      (fun i ↦ (powerMass_pos hn ha i).le) (powerMass_antitone hn ha)
      ((sum_powerMass n ha n).trans (prefix_last hn a)) ha'
    rw [sum_powerMass n ha, powerPrefix_cost hn ha hk] at h
    linarith only [h]

/-- **Optimal entropy-to-rank cost for every `a ≥ 1`.** There is no
smaller universal additive constant, even for strictly positive
probabilities. -/
theorem isLeast_prefix_cost (ha : 1 ≤ a) :
    IsLeast {c : ℝ | ∀ (n : ℕ) (p : ℕ → ℝ), (∀ i, 0 ≤ p i) → Antitone p →
      ∑ i ∈ range n, p i = 1 →
      ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ 0 < ∑ i ∈ range k, p i ∧
        log k - a * log (∑ i ∈ range k, p i) ≤ (∑ i ∈ range n, negMulLog (p i)) + c}
      (a - 1 - log a) := by
  constructor
  · intro n p hp hm hs
    obtain ⟨k, hk, hkn, hF, hc⟩ := exists_prefix_log_le_of_pos p hp hm hs
      (zero_lt_one.trans_le ha)
    exact ⟨k, hk, hkn, hF, by linarith only [hc]⟩
  · intro c hc
    refine le_of_tendsto (tendsto_powerMass_deficit ha) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨k, hk, -, -, h⟩ := hc n (powerMass n a) (fun i ↦ (powerMass_pos hn ha i).le)
      (powerMass_antitone hn ha) ((sum_powerMass n ha n).trans (prefix_last hn a))
    rw [sum_powerMass n ha, powerPrefix_cost hn ha hk] at h
    exact sub_le_iff_le_add'.mpr h

end Entropy
