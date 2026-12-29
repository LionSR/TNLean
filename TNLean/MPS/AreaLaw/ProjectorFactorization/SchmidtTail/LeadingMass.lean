/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.LeadingWeights

/-!
# Choosing a Schmidt rank by averaging over the spectrum

The starting rank in a power-law tail bound can depend on the cut.
If `F(k)` is the sum of the first `k` probabilities of a decreasing
distribution and `0 ≤ β ≤ 1`, some rank gives
`k^β / F(k) ≤ exp(β H + 1 - β)`. This replaces the half-mass threshold
`exp(2H)/2` by the effective rank `exp H` in the final estimate.

Project strengthening of Hastings, arXiv:0705.2024v4, lines 526–557.
-/

@[expose] public section

open Finset Real
open scoped ComplexOrder

namespace Entropy

private theorem log_increment {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) * (-log y) ≤ y - x + (negMulLog y - negMulLog x) := by
  rcases hx.eq_or_lt with he | hp
  · rw [← he, negMulLog_zero, negMulLog]
    linarith
  have hy := hp.trans_le hxy
  have h := log_le_sub_one_of_pos (div_pos hy hp)
  rw [log_div hy.ne' hp.ne'] at h
  have h₁ := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub x (y / x), mul_div_cancel₀ _ hp.ne', mul_one] at h₁
  unfold negMulLog
  linarith only [h₁]

/-- The expected negative logarithm of the cumulative mass is at most
one. No monotonicity of the individual probabilities is required. -/
theorem sum_mul_neg_log_cumulative_le {n : ℕ} (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i ∈ range n, p i = 1) :
    ∑ i ∈ range n, p i * (-log (∑ j ∈ range (i + 1), p j)) ≤ 1 := by
  let F (i : ℕ) := ∑ j ∈ range i, p j
  calc
    _ ≤ ∑ i ∈ range n, (p i + (negMulLog (F (i + 1)) - negMulLog (F i))) := by
      refine sum_le_sum fun i _ ↦ ?_
      have he : F (i + 1) - F i = p i := by simp [F, sum_range_succ]
      have h := log_increment (sum_nonneg (s := range i) (fun j _ ↦ hp j))
        (sub_nonneg.mp (by rw [he]; exact hp i : 0 ≤ F (i + 1) - F i))
      rw [he] at h
      exact h
    _ = 1 := by
      rw [sum_add_distrib, hs, sum_range_sub (fun i ↦ negMulLog (F i))]
      simp [F, hs]

/-- **Entropy-adaptive leading mass.** Some positive prefix of a
decreasing distribution has the indicated logarithmic cost. -/
theorem exists_prefix_log_le {n : ℕ} (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hm : Antitone p) (hs : ∑ i ∈ range n, p i = 1)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ 0 < ∑ j ∈ range k, p j ∧
      β * log k - log (∑ j ∈ range k, p j) ≤
        β * (∑ j ∈ range n, negMulLog (p j)) + (1 - β) := by
  let F (k : ℕ) := ∑ j ∈ range k, p j
  let M := β * (∑ j ∈ range n, negMulLog (p j)) + (1 - β)
  let g (i : ℕ) := β * negMulLog (p i) + (1 - β) * (p i * (-log (F (i + 1))))
  have hsum : ∑ i ∈ range n, g i ≤ M := by
    unfold g M F
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact add_le_add le_rfl (mul_le_of_le_one_right (sub_nonneg.mpr hβ')
      (sum_mul_neg_log_cumulative_le p hp hs))
  obtain ⟨i, hi, hpi, hg⟩ : ∃ i ∈ range n, 0 < p i ∧ g i ≤ p i * M := by
    by_contra! h
    have hlt : ∑ i ∈ range n, p i * M < ∑ i ∈ range n, g i := by
      have hw : ∃ i ∈ range n, 0 < p i := by
        by_contra! h'
        linarith only [hs, sum_nonpos h']
      obtain ⟨i, hi, hpi⟩ := hw
      refine sum_lt_sum (fun j hj ↦ ?_) ⟨i, hi, h i hi hpi⟩
      rcases (hp j).eq_or_lt with he | he
      · simp [g, ← he]
      · exact (h j hj he).le
    rw [← sum_mul, hs, one_mul] at hlt
    exact hlt.not_ge hsum
  have hk : 0 < ((i + 1 : ℕ) : ℝ) := by positivity
  have hf : ((i + 1 : ℕ) : ℝ) * p i ≤ F (i + 1) := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      sum_le_sum (s := range (i + 1)) (f := fun _ ↦ p i) (g := p)
        (fun j hj ↦ hm (Nat.le_of_lt_succ (mem_range.mp hj)))
  refine ⟨i + 1, Nat.succ_pos _, mem_range.mp hi, (mul_pos hk hpi).trans_le hf, ?_⟩
  have hlog := log_le_log (mul_pos hk hpi) hf
  rw [log_mul hk.ne' hpi.ne'] at hlog
  change β * log ((i + 1 : ℕ) : ℝ) - log (F (i + 1)) ≤ M
  apply le_of_mul_le_mul_left _ hpi
  unfold g negMulLog at hg
  linarith only [hg, mul_le_mul_of_nonneg_left hlog (mul_nonneg hpi.le hβ)]

end Entropy

namespace Matrix

/-- **Entropy-adaptive Ky Fan norm.** For a density operator, some
positive rank pays only one copy of its entropy in the power-law scale. -/
theorem exists_kyFanNorm_log_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card ι ∧ 0 < hρ.isHermitian.kyFanNorm k ∧
      β * log k - log (hρ.isHermitian.kyFanNorm k) ≤
        β * vonNeumannEntropy ρ hρ.isHermitian + (1 - β) := by
  have hs : ∑ i ∈ range (Fintype.card ι), hρ.isHermitian.descEigenvalue i = 1 := by
    rw [← IsHermitian.kyFanNorm, IsHermitian.kyFanNorm_card_eq_trace_re, htr, Complex.one_re]
  have he : ∑ i ∈ range (Fintype.card ι), negMulLog (hρ.isHermitian.descEigenvalue i) =
      vonNeumannEntropy ρ hρ.isHermitian := by
    rw [Finset.sum_range fun i ↦ negMulLog (hρ.isHermitian.descEigenvalue i),
      vonNeumannEntropy_eq_probabilityEntropy_eigenvalues₀]
    simp [Entropy.probabilityEntropy, IsHermitian.descEigenvalue]
  rw [← he]
  exact Entropy.exists_prefix_log_le _ hρ.descEigenvalue_nonneg hρ.descEigenvalue_antitone
    hs hβ hβ'

/-- Beyond exponent one the first eigenvector alone gives cost at
most the entropy. Together these estimates cover every exponent. -/
theorem exists_kyFanNorm_log_le_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ k : ℕ, 0 < k ∧ 0 < hρ.isHermitian.kyFanNorm k ∧
      β * log k - log (hρ.isHermitian.kyFanNorm k) ≤
        min β 1 * vonNeumannEntropy ρ hρ.isHermitian + (1 - min β 1) := by
  obtain ⟨k, hk, -, hp, he⟩ := exists_kyFanNorm_log_le hρ htr
    (le_min hβ zero_le_one) (min_le_right _ _)
  rcases le_total β 1 with h | h
  · rw [min_eq_left h] at he ⊢
    exact ⟨k, hk, hp, he⟩
  · rw [min_eq_right h] at he ⊢
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hm := hρ.kyFanNorm_le_mul_one k
    have hp₁ := pos_of_mul_pos_right (hp.trans_le hm) hk'.le
    have hl := log_le_log hp hm
    rw [log_mul hk'.ne' hp₁.ne'] at hl
    refine ⟨1, by decide, hp₁, ?_⟩
    rw [Nat.cast_one, log_one]
    linarith only [he, hl]

end Matrix
