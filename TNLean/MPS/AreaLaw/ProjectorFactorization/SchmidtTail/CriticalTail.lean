/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The sharp Rényi threshold forced by a tail envelope

For a decreasing finite probability vector, a bound `k^(-β)` on the
discarded weight entails uniform boundedness of the power sums exactly
when `α (1+β) > 1`. At equality they can still grow logarithmically in
the dimension. This is a sharpness statement about the spectral inference
in Hastings, arXiv:0705.2024v4, lines 392–410. A Hamiltonian may impose
additional constraints.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace Entropy

variable {n i k : ℕ} {α β : ℝ} {p : ℕ → ℝ}

private theorem power_step (hβ : 0 < β) (hi : 0 < i) :
    β * ((i : ℝ) + 1) ^ (-(β + 1)) ≤ (i : ℝ) ^ (-β) - ((i : ℝ) + 1) ^ (-β) := by
  have hx : 0 < (i : ℝ) := by exact_mod_cast hi
  have hy : 0 < (i : ℝ) + 1 := by positivity
  have hlog := one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [inv_div, show 1 - (i : ℝ) / (i + 1) = 1 / (i + 1) by field_simp; ring] at hlog
  have hb := add_one_le_exp (log (((i : ℝ) + 1) / i) * β)
  rw [← rpow_def_of_pos (div_pos hy hx), div_rpow hy.le hx.le] at hb
  have h₁ : β / ((i : ℝ) + 1) + 1 ≤ ((i : ℝ) + 1) ^ β / (i : ℝ) ^ β := by
    rw [← mul_one_div]
    linarith only [hb, mul_le_mul_of_nonneg_left hlog hβ.le]
  rw [rpow_neg hy.le, rpow_neg hy.le, rpow_neg hx.le, rpow_add_one hy.ne']
  field_simp at h₁ ⊢
  linarith only [h₁]

private theorem sum_power_le (hβ : 0 < β) (hk : 0 < k) (hkn : k ≤ n) :
    ∑ i ∈ Ico k n, ((i : ℝ) + 1) ^ (-(β + 1)) ≤ (k : ℝ) ^ (-β) / β := by
  rw [le_div_iff₀' hβ, mul_sum]
  calc
    _ ≤ ∑ i ∈ Ico k n, ((i : ℝ) ^ (-β) - ((i + 1 : ℕ) : ℝ) ^ (-β)) := by
      refine sum_le_sum fun i hi ↦ ?_
      rw [Nat.cast_succ]
      exact power_step hβ (hk.trans_le (mem_Ico.mp hi).1)
    _ ≤ _ := by
      simp_rw [← neg_sub (((_ + 1 : ℕ) : ℝ) ^ (-β)) (((_ : ℕ) : ℝ) ^ (-β))]
      rw [sum_neg_distrib, sum_Ico_sub (fun i : ℕ ↦ (i : ℝ) ^ (-β)) hkn, neg_sub]
      exact sub_le_self _ (by positivity)

/-- The discarded-weight condition for nonincreasing probabilities in
zero-based order. It stops at the full rank. -/
def HasPowerTail (p : ℕ → ℝ) (n : ℕ) (β : ℝ) : Prop :=
  ∀ k, 0 < k → k ≤ n → ∑ i ∈ Ico k n, p i ≤ (k : ℝ) ^ (-β)

/-- A tail bound improves pointwise decay by a full power. -/
theorem HasPowerTail.entry_le (ht : HasPowerTail p n β) (hβ : 0 < β)
    (hp : ∀ i, 0 ≤ p i) (hm : Antitone p) (hs : ∑ i ∈ range n, p i = 1) (hi : i < n) :
    p i ≤ (3 : ℝ) ^ (β + 1) * ((i : ℝ) + 1) ^ (-(β + 1)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · have h := single_le_sum (f := p) (fun i _ ↦ hp i) (mem_range.mpr hi)
    simp only [Nat.cast_zero, zero_add, one_rpow, mul_one]
    exact (h.trans_eq hs).trans (one_le_rpow (by norm_num) (by positivity))
  let k := (i + 1) / 2
  have hk : 0 < k := by unfold k; omega
  have hk' : k ≤ i + 1 := by unfold k; omega
  have hl : p i * ((i : ℝ) + 1) / 3 ≤ (k : ℝ) ^ (-β) := by
    refine le_trans ?_ (ht k hk (hk'.trans hi))
    have hs' := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hi (a := k))
      (fun j _ _ ↦ hp j) (f := p)
    refine le_trans ?_ hs'
    refine le_trans ?_ (sum_le_sum (s := Ico k (i + 1)) (f := fun _ ↦ p i)
      (g := p) (fun j hj ↦ hm (Nat.le_of_lt_succ (mem_Ico.mp hj).2)))
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, div_le_iff₀ (by norm_num)]
    have hh : (i : ℝ) + 1 ≤ 3 * ((i + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast (show i + 1 ≤ 3 * (i + 1 - k) by unfold k; omega)
    linarith only [mul_le_mul_of_nonneg_left hh (hp i)]
  have hh : ((i : ℝ) + 1) / 3 ≤ k := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show i + 1 ≤ k * 3 by unfold k; omega)
  have hu := hl.trans (rpow_le_rpow_of_nonpos (by positivity) hh (neg_nonpos.mpr hβ.le))
  rw [rpow_neg (by positivity), div_rpow (by positivity) (by norm_num), inv_div] at hu
  rw [rpow_neg (by positivity), rpow_add_one (by norm_num), rpow_add_one (by positivity)]
  field_simp at hu ⊢
  linarith only [hu]

/-- A single finite sum displays the dependence on the dimension at
all orders including the threshold. -/
theorem HasPowerTail.sum_rpow_le_series (ht : HasPowerTail p n β) (hβ : 0 < β)
    (hp : ∀ i, 0 ≤ p i) (hm : Antitone p) (hs : ∑ i ∈ range n, p i = 1) (hα : 0 < α) :
    ∑ i ∈ range n, p i ^ α ≤
      (3 : ℝ) ^ ((β + 1) * α) * ∑ i ∈ range n, ((i : ℝ) + 1) ^ (-((β + 1) * α)) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  refine (rpow_le_rpow (hp _) (ht.entry_le hβ hp hm hs (mem_range.mp hi)) hα.le).trans_eq ?_
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by norm_num),
    ← rpow_mul (by positivity), neg_mul]

/-- Uniform power sum throughout the open summability range. -/
theorem HasPowerTail.sum_rpow_le (ht : HasPowerTail p n β) (hβ : 0 < β)
    (hp : ∀ i, 0 ≤ p i) (hm : Antitone p) (hs : ∑ i ∈ range n, p i = 1)
    (hα : 0 < α) (h : 1 < (β + 1) * α) :
    ∑ i ∈ range n, p i ^ α ≤
      (3 : ℝ) ^ ((β + 1) * α) * (1 + 1 / ((β + 1) * α - 1)) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hs)
  let δ := (β + 1) * α - 1
  have hd : 0 < δ := sub_pos.mpr h
  have hh : ∑ i ∈ range n, ((i : ℝ) + 1) ^ (-(δ + 1)) ≤ 1 + 1 / δ := by
    rw [← sum_range_add_sum_Ico _ hn, sum_range_one, Nat.cast_zero, zero_add, one_rpow]
    simpa only [Nat.cast_one, one_rpow] using add_le_add_right (sum_power_le hd (by decide) hn) 1
  rw [show δ + 1 = (β + 1) * α by unfold δ; ring] at hh
  exact (ht.sum_rpow_le_series hβ hp hm hs hα).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))

/-- At the critical exponent the worst power sum grows logarithmically. -/
theorem HasPowerTail.critical_le (ht : HasPowerTail p n β) (hβ : 0 < β)
    (hp : ∀ i, 0 ≤ p i) (hm : Antitone p) (hs : ∑ i ∈ range n, p i = 1)
    (hα : 0 < α) (h : (β + 1) * α = 1) :
    ∑ i ∈ range n, p i ^ α ≤ 3 * (1 + log n) := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hs)
  refine (ht.sum_rpow_le_series hβ hp hm hs hα).trans ?_
  rw [h, rpow_one, ← sum_range_add_sum_Ico _ hn, sum_range_one,
    Nat.cast_zero, zero_add, one_rpow]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by norm_num)
  have he := sum_Ico_sub (fun i : ℕ ↦ log i) hn
  rw [Nat.cast_one, log_one, sub_zero] at he
  rw [← he]
  refine sum_le_sum fun i hi ↦ ?_
  have h₀ : 0 < (i : ℝ) := by exact_mod_cast (mem_Ico.mp hi).1
  rw [Nat.cast_succ, rpow_neg_one, ← log_div (by positivity) h₀.ne']
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
  rw [inv_div]
  field_simp
  linarith

private theorem subcritical_step {r : ℝ} (hr : 0 < r) (hr' : r < 1) (i : ℕ) :
    (1 - r) * ((i : ℝ) + 1) ^ (-r) ≤
      ((i : ℝ) + 1) ^ (1 - r) - (i : ℝ) ^ (1 - r) := by
  let x : ℝ := i
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hy : 0 < x + 1 := by positivity
  have he : -1 ≤ x / (x + 1) - 1 := by linarith only [div_nonneg hx hy.le]
  have h := rpow_one_add_le_one_add_mul_self he (sub_nonneg.mpr hr'.le)
    (by linarith : 1 - r ≤ 1)
  rw [add_sub_cancel, div_rpow hx hy.le, div_le_iff₀ (by positivity),
    show x / (x + 1) - 1 = -(1 / (x + 1)) by field_simp; ring,
    show 1 - r = -r + 1 by ring, rpow_add_one hy.ne'] at h
  field_simp at h
  change (1 - r) * (x + 1) ^ (-r) ≤ (x + 1) ^ (1 - r) - x ^ (1 - r)
  rw [show 1 - r = -r + 1 by ring, rpow_add_one hy.ne']
  linarith only [h]

/-- Below the threshold the dimension power is `1 - (β+1)α`. -/
theorem HasPowerTail.subcritical_le (ht : HasPowerTail p n β) (hβ : 0 < β)
    (hp : ∀ i, 0 ≤ p i) (hm : Antitone p) (hs : ∑ i ∈ range n, p i = 1)
    (hα : 0 < α) (h : (β + 1) * α < 1) :
    let r := (β + 1) * α
    ∑ i ∈ range n, p i ^ α ≤ (3 : ℝ) ^ r * ((n : ℝ) ^ (1 - r) / (1 - r)) := by
  intro r
  refine (ht.sum_rpow_le_series hβ hp hm hs hα).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [le_div_iff₀' (sub_pos.mpr h), mul_sum]
  have he := sum_range_sub (fun i : ℕ ↦ (i : ℝ) ^ (1 - r)) n
  simp only [Nat.cast_zero, zero_rpow (show 1 - r ≠ 0 from (sub_pos.mpr h).ne'),
    sub_zero, Nat.cast_succ] at he
  exact le_trans (sum_le_sum fun i _ ↦ subcritical_step (by positivity) h i) he.le

/-- Finite power-law spectrum with the remaining mass placed at the
leading entry. All entries after rank `n` are zero. -/
def criticalSpectrum (n : ℕ) (β : ℝ) (i : ℕ) : ℝ :=
  let c := β / (β + 1)
  if i = 0 then 1 - c * ∑ j ∈ Ico 1 n, ((j : ℝ) + 1) ^ (-(β + 1))
  else if i < n then c * ((i : ℝ) + 1) ^ (-(β + 1)) else 0

private theorem critical_tail (β : ℝ) (hk : 0 < k) (n : ℕ) :
    ∑ i ∈ Ico k n, criticalSpectrum n β i =
      (β / (β + 1)) * ∑ i ∈ Ico k n, ((i : ℝ) + 1) ^ (-(β + 1)) := by
  rw [mul_sum]
  exact sum_congr rfl fun i hi ↦ by
    have hi' := hk.trans_le (mem_Ico.mp hi).1
    simp [criticalSpectrum, hi'.ne', (mem_Ico.mp hi).2]

private theorem critical_zero (hn : 0 < n) (hβ : 0 < β) :
    β / (β + 1) ≤ criticalSpectrum n β 0 := by
  have h := sum_power_le hβ (by decide : 0 < 1) hn
  rw [Nat.cast_one, one_rpow] at h
  simp only [criticalSpectrum, ↓reduceIte]
  rw [le_sub_comm]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The truncated examples obey the same envelope with coefficient one
at every rank and every dimension. -/
theorem criticalSpectrum_spec (hn : 0 < n) (hβ : 0 < β) :
    (∀ i, 0 ≤ criticalSpectrum n β i) ∧ Antitone (criticalSpectrum n β) ∧
      ∑ i ∈ range n, criticalSpectrum n β i = 1 ∧ HasPowerTail (criticalSpectrum n β) n β := by
  have hc : 0 < β / (β + 1) := by positivity
  have hp (i : ℕ) : 0 ≤ criticalSpectrum n β i := by
    by_cases hi : i = 0
    · rw [hi]
      exact hc.le.trans (critical_zero hn hβ)
    simp only [criticalSpectrum, hi, ↓reduceIte]
    split <;> positivity
  refine ⟨hp, ?_, ?_, ?_⟩
  · refine antitone_nat_of_succ_le fun i ↦ ?_
    rw [show criticalSpectrum n β (i + 1) = if i + 1 < n then
        β / (β + 1) * (((i + 1 : ℕ) : ℝ) + 1) ^ (-(β + 1)) else 0 by simp [criticalSpectrum]]
    split
    · rename_i hi
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact (mul_le_of_le_one_right hc.le (rpow_le_one_of_one_le_of_nonpos
          (by simp) (by linarith))).trans (critical_zero hn hβ)
      · rw [criticalSpectrum, ite_eq_right h.ne', ite_eq_left (by omega : i < n), Nat.cast_succ]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity)
          (by linarith) (by linarith)) hc.le
    · exact hp i
  · rw [← sum_range_add_sum_Ico _ hn, sum_range_one, critical_tail β (by decide)]
    simp [criticalSpectrum]
  · intro k hk hkn
    rw [critical_tail β hk]
    refine (mul_le_mul_of_nonneg_left (sum_power_le hβ hk hkn) hc.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hβ]
    have he : β / (β + 1) ≤ β := div_le_self hβ.le (by linarith)
    rw [mul_comm _ β]
    exact mul_le_mul_of_nonneg_right he (by positivity)

/-- The finite sum above is attained within a constant independent of rank. -/
theorem criticalSpectrum_series_le (hn : 0 < n) (hβ : 0 < β) (hα : 0 < α) :
    (β / (β + 1)) ^ α * ∑ i ∈ range n, ((i : ℝ) + 1) ^ (-((β + 1) * α)) ≤
      ∑ i ∈ range n, criticalSpectrum n β i ^ α := by
  rw [mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  rw [← neg_mul, rpow_mul (by positivity), ← mul_rpow (by positivity) (by positivity)]
  refine rpow_le_rpow (by positivity) ?_ hα.le
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · simpa using critical_zero hn hβ
  · simp [criticalSpectrum, hi'.ne', mem_range.mp hi]

/-- Matching lower dimension power below the threshold. -/
theorem criticalSpectrum_subcritical_lower (hn : 0 < n) (hβ : 0 < β) (hα : 0 < α) :
    (β / (β + 1)) ^ α * (n : ℝ) ^ (1 - (β + 1) * α) ≤
      ∑ i ∈ range n, criticalSpectrum n β i ^ α := by
  refine le_trans ?_ (criticalSpectrum_series_le hn hβ hα)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sub_eq_add_neg, rpow_add (by positivity), rpow_one,
    ← nsmul_eq_mul, ← card_range n, ← sum_const, card_range]
  refine sum_le_sum fun i hi ↦ ?_
  refine rpow_le_rpow_of_nonpos (by positivity) ?_ (neg_nonpos.mpr (by positivity))
  exact_mod_cast (show i + 1 ≤ n from mem_range.mp hi)

/-- At the critical order and below the power sum grows at least
logarithmically in the dimension. -/
theorem criticalSpectrum_lower (hn : 0 < n) (hβ : 0 < β) (hα : 0 < α)
    (h : (β + 1) * α ≤ 1) :
    (β / (β + 1)) ^ α * log ((n : ℝ) + 1) ≤ ∑ i ∈ range n, criticalSpectrum n β i ^ α := by
  let f (i : ℕ) := log ((i : ℝ) + 1)
  have he : log ((n : ℝ) + 1) = ∑ i ∈ range n, (f (i + 1) - f i) := by
    rw [sum_range_sub f n, show f 0 = 0 by simp [f], sub_zero]
  refine le_trans ?_ (criticalSpectrum_series_le hn hβ hα)
  rw [he]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi ↦ ?_) (by positivity)
  refine le_trans ?_ (rpow_le_rpow_of_exponent_le
    (show 1 ≤ (i : ℝ) + 1 by simp) (neg_le_neg h))
  unfold f
  rw [Nat.cast_succ, rpow_neg_one, ← log_div (by positivity) (by positivity)]
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

/-- **Sharp power-sum threshold for finite spectra.** A uniform bound
over all dimensions follows from the rank tail alone if and only if the
order exceeds `1/(1+β)`. -/
theorem uniform_sum_rpow_iff (hβ : 0 < β) (hα : 0 < α) :
    (∃ B : ℝ, ∀ (n : ℕ) (p : ℕ → ℝ), (∀ i, 0 ≤ p i) → Antitone p →
      ∑ i ∈ range n, p i = 1 → HasPowerTail p n β → ∑ i ∈ range n, p i ^ α ≤ B) ↔
      1 / (β + 1) < α := by
  rw [div_lt_iff₀' (by positivity)]
  refine ⟨?_, fun h ↦ ⟨_, fun _ _ hp hm hs ht ↦ ht.sum_rpow_le hβ hp hm hs hα h⟩⟩
  rintro ⟨B, hB⟩
  by_contra! h
  let c := (β / (β + 1)) ^ α
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (exp (B / c))
  have hn' : 0 < n := Nat.cast_pos.mp ((exp_pos _).trans hn)
  have hl := (lt_log_iff_exp_lt (by positivity : 0 < (n : ℝ) + 1)).mpr
    (hn.trans (lt_add_one _))
  obtain ⟨hp, hm, hs, ht⟩ := criticalSpectrum_spec hn' hβ
  have hu := (criticalSpectrum_lower hn' hβ hα h).trans (hB n _ hp hm hs ht)
  exact hu.not_gt ((div_lt_iff₀' hc).mp hl)

end Entropy
