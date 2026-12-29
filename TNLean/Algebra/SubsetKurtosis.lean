/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.SubsetMoments
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A finite population bound on kurtosis

For a centered complex population the standardized fourth moment of
a sum sampled without replacement is at most the larger of three and
the standardized fourth moment of the population. The estimate below
clears all denominators, allowing zero variance and empty layers.

This is a project result.
-/

@[expose] public section

noncomputable section

namespace Finset

variable {V : Type*} {D : Finset V} {n k : ℕ}

private theorem choose_diff₂ (hn : 4 ≤ n) (hk : 2 ≤ k) :
    ((n - 2).choose k : ℝ) - 2 * (n - 3).choose k + (n - 4).choose k =
      (n - 4).choose (k - 2) := by
  have h₁ := Nat.subsetVarianceCoeff_eq_choose (n := n - 1) (k := k) (by omega) (by omega)
  have h₂ := Nat.subsetVarianceCoeff_eq_choose (n := n - 2) (k := k) (by omega) (by omega)
  have h₃ := Nat.subsetVarianceCoeff_eq_choose (n := n - 2) (k := k - 1) (by omega) (by omega)
  simp only [Nat.subsetVarianceCoeff, Nat.sub_sub] at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃]

private theorem choose_pair (hk : 0 < k) (hk' : k < n) :
    (n : ℝ) * (n - 1) * (n - 2).choose (k - 1) =
      k * (n - (k : ℝ)) * n.choose k := by
  obtain _ | k := k
  · omega
  obtain _ | n := n
  · omega
  obtain _ | n := n
  · omega
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq n k)
  have h₂ := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq (n + 1) (k + 1))
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  push_cast [show k ≤ n + 1 by omega] at h₁ h₂ ⊢
  linear_combination ((n : ℝ) + 1 + 1) * h₁ + (k + 1) * h₂

private theorem coefficient_bounds {n k A c d : ℝ} (hn : 4 ≤ n)
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : n * (n - 1) * c = k * (n - k) * A)
    (h₂ : (n - 2) * (n - 3) * d = (k - 1) * (n - k - 1) * c) :
    A * (c + (n - 6) * d) ≤ n * c ^ 2 ∧
      A * (c + 3 * (n - 2) * d) ≤ 3 * n * c ^ 2 := by
  have h : (n - 1) * (n * c ^ 2 - A * c) = A * (n - 2) * (n - 3) * d := by
    linear_combination c * h₁ - A * h₂
  have hm : 3 * (n - 2) * d ≤ (n - 1) * c := by
    apply le_of_mul_le_mul_left _ (show 0 < n - 3 by linarith)
    have hq : 3 * ((k - 1) * (n - k - 1)) ≤ (n - 3) * (n - 1) := by
      nlinarith only [sq_nonneg (n - 2 * k), mul_nonneg (show 0 ≤ n - 4 by linarith)
        (show 0 ≤ n by linarith)]
    linear_combination 3 * h₂ + c * hq
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < n - 1 by linarith)
  · have hn' : 0 ≤ n := by linarith
    linear_combination -h + 2 * n * A * hd
  · linear_combination -3 * h + 2 * A * hm


private theorem kurtosis_algebra {n k A c d Q T D R : ℝ} (hn : 4 ≤ n)
    (hA : 0 ≤ A) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : n * (n - 1) * c = k * (n - k) * A)
    (h₂ : (n - 2) * (n - 3) * d = (k - 1) * (n - k - 1) * c)
    (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hl : Q ≤ n * T) (hu : n * T ≤ R) (hq : 3 * Q ≤ R) :
    A * ((c - 6 * d) * T + d * (3 * Q - 4 * D)) ≤ c ^ 2 * R := by
  obtain ⟨ha, hb⟩ := coefficient_bounds hn hA hc hd h₁ h₂
  have hn' : 0 < n := by linarith
  have hR := (mul_nonneg (by norm_num) hQ).trans hq
  apply le_of_mul_le_mul_left _ hn'
  rcases le_total (6 * d) c with h | h
  · have hp := sub_nonneg.mpr h
    linear_combination A * (c - 6 * d) * hu + A * n * d * hq +
      4 * A * n * d * hD + R * ha
  · have hp := sub_nonneg.mpr h
    linear_combination A * (6 * d - c) * hl + 4 * A * n * d * hD +
      Q * hb + n * c ^ 2 * hq

private theorem kurtosis_interior (D : Finset V) {z : V → ℂ}
    (hz : ∑ i ∈ D, z i = 0) (hk : 2 ≤ k) (hk' : k + 2 ≤ D.card)
    (R : ℝ) (hu : D.card * (∑ i ∈ D, ‖z i‖ ^ 4) ≤ R)
    (hq : 3 * (∑ i ∈ D, ‖z i‖ ^ 2) ^ 2 ≤ R) :
    (D.card.choose k : ℝ) * (∑ S ∈ D.powersetCard k, ‖∑ i ∈ S, z i‖ ^ 4) ≤
      ((D.card - 2).choose (k - 1) : ℝ) ^ 2 * R := by
  have hn : 4 ≤ D.card := by omega
  have h₁ := choose_pair (n := D.card) (k := k) (by omega) (by omega)
  have h₂ := choose_pair (n := D.card - 2) (k := k - 1) (by omega) (by omega)
  rw [Nat.sub_sub, Nat.sub_sub, Nat.cast_sub (show 2 ≤ D.card by omega) (R := ℝ)] at h₂
  rw [Nat.cast_sub (show 1 ≤ k by omega)] at h₂
  push_cast at h₂
  rw [show (D.card : ℝ) - 2 - 1 = D.card - (3 : ℝ) by ring,
      show (D.card : ℝ) - 2 - (k - 1) = D.card - (k : ℝ) - 1 by ring] at h₂
  have hl : (∑ i ∈ D, ‖z i‖ ^ 2) ^ 2 ≤ D.card * ∑ i ∈ D, ‖z i‖ ^ 4 := by
    refine (sq_sum_le_card_mul_sum_sq (s := D) (f := fun i ↦ ‖z i‖ ^ 2)).trans_eq ?_
    exact congrArg ((D.card : ℝ) * ·) (sum_congr rfl fun i _ ↦ by ring)
  rw [sum_powersetCard_norm_pow_four_of_sum_eq_zero D k hz]
  dsimp only
  rw [← Nat.subsetVarianceCoeff, Nat.subsetVarianceCoeff_eq_choose (by omega) (by omega),
    choose_diff₂ hn hk]
  exact kurtosis_algebra (by exact_mod_cast hn) (by positivity) (by positivity)
    (by positivity) h₁ h₂ (sq_nonneg _)
    (sub_nonneg.mpr (sum_mul_sq_le_sq_mul_sq D (fun i ↦ (z i).re) (fun i ↦ (z i).im)))
    hl hu hq


private theorem kurtosis_boundary (D : Finset V) {z : V → ℂ}
    (hz : ∑ i ∈ D, z i = 0) (hk : k + 1 = D.card) :
    ∑ S ∈ D.powersetCard k, ‖∑ i ∈ S, z i‖ ^ 4 = ∑ i ∈ D, ‖z i‖ ^ 4 := by
  classical
  refine Eq.trans ?_ (show ∑ S ∈ D.powersetCard 1, ‖∑ i ∈ S, z i‖ ^ 4 = _ by
    simp [powersetCard_one])
  have h {a b : ℕ} (he : a + b = D.card) (S) (hS : S ∈ D.powersetCard a) :
      D \ S ∈ D.powersetCard b := by
    obtain ⟨hs, rfl⟩ := mem_powersetCard.mp hS
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs]; omega⟩
  refine sum_bij' (fun S _ ↦ D \ S) (fun S _ ↦ D \ S) (h hk)
    (h (by omega)) (fun S hs ↦ sdiff_sdiff_eq_self (mem_powersetCard.mp hs).1)
    (fun S hs ↦ sdiff_sdiff_eq_self (mem_powersetCard.mp hs).1) ?_
  intro S hs
  rw [sum_sdiff_eq_sub (mem_powersetCard.mp hs).1, hz, zero_sub, norm_neg]

/-- **Kurtosis under sampling without replacement.** For a centered
population and an arbitrary sample size, the ratio of the fourth moment
to the square of the second is bounded by the larger of three and the
population ratio. The two hypotheses on `R` avoid division by zero.
The factor on the right is the square of the variance coefficient. -/
theorem sum_powersetCard_norm_pow_four_le (D : Finset V) (k : ℕ) {z : V → ℂ}
    (hz : ∑ i ∈ D, z i = 0) {R : ℝ}
    (hu : D.card * (∑ i ∈ D, ‖z i‖ ^ 4) ≤ R)
    (hq : 3 * (∑ i ∈ D, ‖z i‖ ^ 2) ^ 2 ≤ R) :
    (D.card.choose k : ℝ) * (∑ S ∈ D.powersetCard k, ‖∑ i ∈ S, z i‖ ^ 4) ≤
      Nat.subsetVarianceCoeff D.card k ^ 2 * R := by
  have hR := (mul_nonneg (by norm_num) (sq_nonneg _)).trans hq
  rcases lt_trichotomy k D.card with h | rfl | h
  · rcases k.eq_zero_or_pos with rfl | hk
    · simp [Nat.subsetVarianceCoeff]
    rw [Nat.subsetVarianceCoeff_eq_choose (by omega) hk]
    by_cases h1 : k = 1
    · subst k
      simpa [powersetCard_one] using hu
    by_cases h2 : k + 1 = D.card
    · rw [kurtosis_boundary D hz h2, ← Nat.choose_symm h.le,
        show D.card - k = 1 by omega, Nat.choose_one_right,
        show D.card - 2 = k - 1 by omega, Nat.choose_self]
      simpa using hu
    exact kurtosis_interior D hz (by omega) (by omega) R hu hq
  · rw [powersetCard_self, sum_singleton, hz, norm_zero, zero_pow (by decide), mul_zero]
    positivity
  · rw [powersetCard_eq_empty.mpr h, sum_empty, mul_zero]
    positivity

end Finset
