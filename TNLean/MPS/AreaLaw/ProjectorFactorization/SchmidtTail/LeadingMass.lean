/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.VonNeumann.LeadingWeights
public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.PrefixEntropy

/-!
# Choosing a Schmidt rank by testing cumulative powers

The starting rank in a power-law tail bound can depend on the cut.
If `F(k)` is the sum of the first `k` probabilities of a decreasing
distribution and `0 ≤ β ≤ 1`, some rank gives
`k^β / F(k) ≤ exp(β H + 1 - β + β log β)`. This replaces the half-mass threshold
`exp(2H)/2` by the scale `β exp H` for positive tail exponents.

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
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ 0 < ∑ j ∈ range k, p j ∧
      β * log k - log (∑ j ∈ range k, p j) ≤
        β * (∑ j ∈ range n, negMulLog (p j)) + (1 - β) + β * log β := by
  rcases hβ.eq_or_lt with hb | hb
  · have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hs)
    exact ⟨n, hn, le_rfl, by simp [hs], by simp [hs, ← hb]⟩
  obtain ⟨k, hk, hkn, hp', h⟩ := exists_prefix_log_le_of_pos p hp hm hs (inv_pos.mpr hb)
  refine ⟨k, hk, hkn, hp', ?_⟩
  rw [log_inv] at h
  have h₁ := mul_le_mul_of_nonneg_left h hb.le
  linarith only [h₁, mul_inv_cancel₀ hb.ne',
    congrArg (fun x ↦ x * log (∑ j ∈ range k, p j)) (mul_inv_cancel₀ hb.ne')]

end Entropy

namespace Matrix

/-- Entropy as a sum over natural-number ranks in descending order. -/
theorem IsHermitian.sum_negMulLog_descEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    ∑ i ∈ range (Fintype.card ι), negMulLog (hρ.descEigenvalue i) =
      vonNeumannEntropy ρ hρ := by
  rw [Finset.sum_range fun i ↦ negMulLog (hρ.descEigenvalue i),
    vonNeumannEntropy_eq_probabilityEntropy_eigenvalues₀]
  simp [Entropy.probabilityEntropy, IsHermitian.descEigenvalue]

/-- **Entropy-adaptive Ky Fan norm.** For a density operator, some
positive rank pays only one copy of its entropy in the power-law scale. -/
theorem exists_kyFanNorm_log_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card ι ∧ 0 < hρ.isHermitian.kyFanNorm k ∧
      β * log k - log (hρ.isHermitian.kyFanNorm k) ≤
        β * vonNeumannEntropy ρ hρ.isHermitian + (1 - β) + β * log β := by
  have hs : ∑ i ∈ range (Fintype.card ι), hρ.isHermitian.descEigenvalue i = 1 := by
    rw [← IsHermitian.kyFanNorm, IsHermitian.kyFanNorm_card_eq_trace_re, htr, Complex.one_re]
  rw [← hρ.isHermitian.sum_negMulLog_descEigenvalue]
  exact Entropy.exists_prefix_log_le _ hρ.descEigenvalue_nonneg hρ.descEigenvalue_antitone
    hs hβ

/-- Beyond exponent one the first eigenvector alone gives cost at
most the entropy. Together these estimates cover every exponent. -/
theorem exists_kyFanNorm_log_le_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ k : ℕ, 0 < k ∧ 0 < hρ.isHermitian.kyFanNorm k ∧
      β * log k - log (hρ.isHermitian.kyFanNorm k) ≤
        min β 1 * vonNeumannEntropy ρ hρ.isHermitian + (1 - min β 1) +
          min β 1 * log (min β 1) := by
  obtain ⟨k, hk, -, hp, he⟩ := exists_kyFanNorm_log_le hρ htr
    (le_min hβ zero_le_one)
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
    rw [log_one] at he
    linarith only [he, hl]

end Matrix
