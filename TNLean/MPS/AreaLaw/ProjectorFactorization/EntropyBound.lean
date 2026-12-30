/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.AreaLaw
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An absolute constant for the printed area law

The actual length `τ = 6ξ` satisfies `τ ≥ 48`, and `2 C ≤ τ`.
At these parameters the numerical coefficient `11/2` suffices,
independently of the range, local dimension, coupling and gap.

Project estimate for Hastings, arXiv:0705.2024v4, eq. `smd`, lines 134–142.
-/

@[expose] public section

open Real
open ManyBody (interval ChainInteraction IsGapped groundSpace)
open scoped Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.Hastings

/-- Hastings' printed expression with a universal constant. -/
noncomputable def printedEntropyBound (τ : ℝ) (q : ℕ) : ℝ :=
  11 / 2 * τ * log τ * log q * (2 : ℝ) ^ (τ * log q)

private theorem log_three_halves : 2 / 5 ≤ log (3 / 2) := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  have he : 2 * log (3 / 2) = log 2 + log (9 / 8) := by
    rw [← log_mul (by norm_num) (by norm_num), show (2 : ℝ) * (9 / 8) = (3 / 2) ^ 2 by ring,
      log_pow]
    norm_num
  norm_num at h
  linarith only [he, h, log_two_gt_d9]

private theorem log_lower {τ : ℝ} (hτ : 48 ≤ τ) : 77 / 20 ≤ log τ := by
  have h := log_le_log (by norm_num : (0 : ℝ) < (3 / 2) * 2 ^ 5)
    (show 3 / 2 * 2 ^ 5 ≤ τ by linarith)
  rw [log_mul (by norm_num) (by norm_num), log_pow] at h
  push_cast at h
  linarith only [h, log_three_halves, log_two_gt_d9]

private theorem remainder_le {τ : ℝ} {q : ℕ} (hτ : 48 ≤ τ) (hq : 2 ≤ q) :
    Entropy.tailEntropyRemainder τ q ≤ 3 * τ * log q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hl : 1 / 2 ≤ log q := by
    linarith only [log_le_log (by norm_num) hq', log_two_gt_d9]
  have hd := log_le_log (show 0 < (q : ℝ) ^ 2 - 1 by nlinarith)
    (sub_le_self _ zero_le_one)
  rw [log_pow] at hd
  push_cast at hd
  have ht := log_le_sub_one_of_pos (show 0 < τ / 2 + 1 by linarith)
  unfold Entropy.tailEntropyRemainder
  nlinarith only [hτ, hl, hd, ht]

/-- **From the dyadic estimate to the printed shape.** The same
factorization length occurs in both bounds. -/
theorem areaLawBound_le_printed {τ C : ℝ} (hτ : 48 ≤ τ) (hC : 1 ≤ C)
    (hsize : 2 * C ≤ τ) (q : ℕ) :
    areaLawBound τ C q ≤ printedEntropyBound τ q := by
  rcases lt_or_ge q 2 with hq | hq
  · have hl : log q = 0 := by interval_cases q <;> simp
    simp [areaLawBound, printedEntropyBound, hl, show q ≤ 1 by omega]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hτ₀ : 0 < τ := by linarith
  have hl : 1 / 2 ≤ log q := by
    linarith only [log_le_log (by norm_num) hq', log_two_gt_d9]
  have hp : 64 ≤ (2 : ℝ) ^ (τ * log q) := by
    calc
      _ = (2 : ℝ) ^ (6 : ℝ) := by norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hτ, hl])
  have hd : 2 * (τ * (2 * log C + relentConst)) + 4 + 3 * τ / 64 ≤
      11 / 2 * τ * log τ := by
    have hu := log_le_log (by positivity : 0 < 2 * C)
      hsize
    rw [log_mul (by norm_num) (by positivity)] at hu
    have hv : 2 * (2 * log C + relentConst) + 1 / 12 + 3 / 64 ≤
        11 / 2 * log τ := by
      unfold relentConst
      linarith only [hu, log_lower hτ, log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left hv hτ₀.le, hτ]
  have hlog := log_natCast_nonneg q
  have hr : Entropy.tailEntropyRemainder τ q ≤
      3 * τ / 64 * log q * (2 : ℝ) ^ (τ * log q) := by
    refine (remainder_le hτ hq).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 3 * τ / 64 * log q by positivity)]
  refine (areaLawBound_le hτ₀ hC hq).trans ?_
  unfold printedEntropyBound
  linarith only [hr, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd hlog) (by positivity : 0 ≤ (2 : ℝ) ^ (τ * log q))]

/-- The physical parameters meet the numerical hypotheses uniformly
in the range and in the ratio of the interaction strength to the gap. -/
theorem areaLawBound_physical_le_printed (R : ℕ) (J Δ : ℝ) (q : ℕ) :
    areaLawBound (6 * lemmaOneLength R J Δ) (lemmaOneConst R J Δ) q ≤
      printedEntropyBound (6 * lemmaOneLength R J Δ) q :=
  areaLawBound_le_printed (by linarith only [eight_le_lemmaOneLength R J Δ])
    (one_le_lemmaOneConst R J Δ) (by linarith only [lemmaOneConst_le R J Δ]) q

/-- **Hastings' main theorem at the original length.** With the same
`ξ` as in the positive and general factorization estimates, the entropy
of every prefix is bounded by `(11/2)τ log τ log q 2^(τ log q)`,
where `τ = 6ξ`. Hastings, arXiv:0705.2024v4, lines 124–144. -/
theorem regionEntropy_prefix_le_printed {L q R : ℕ} [NeZero q] {J E₀ ΔE : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hb : h.HasRangeBudget J) (hΔ : 0 < ΔE)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ ΔE)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (i : ℕ) :
    ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 i) ≤
      printedEntropyBound (6 * lemmaOneLength R J ΔE) q :=
  (regionEntropy_prefix_le_of_isGapped h hh hb hΔ hΩ hgap hspan i).trans
    (areaLawBound_physical_le_printed _ _ _ _)

end TNLean.MPS.AreaLaw.Hastings
