/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.LeadingMass
public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.SchmidtTailMPS
public import TNLean.MPS.AreaLaw.ProjectorFactorization.LemmaOneConstant
import QICLean.Analysis.Real.PowerExponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A Schmidt-tail bound at every positive rank

Use the entire family of geometric constraints with a starting rank
selected from each marginal spectrum. In the physical regime
`β = 1/(ξ log q) ≤ 1` the bound is
`C² exp(2/ξ+1-β) (β exp(S)/n)^β` at every rank `n ≥ 1`.
The leading scale is `β exp(S)`, even though no particular rank near
that scale need carry half the probability.

Project strengthening of Hastings, arXiv:0705.2024v4, lines 505–557.
-/

@[expose] public section

open Matrix Real
open ManyBody (interval)
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace TNLean.MPS.AreaLaw.Hastings

/-- Power-law exponent of the Schmidt tail for a chain of local
dimension `q` and factorization decay length `ξ`. -/
noncomputable def schmidtExponent (ξ : ℝ) (q : ℕ) : ℝ := 1 / (ξ * log q)

/-- The log rank scale. At `q = 1` the tail is always zero and this
convention returns `S`. -/
noncomputable def schmidtLogScale (ξ : ℝ) (q : ℕ) (S : ℝ) : ℝ :=
  S + log (schmidtExponent ξ q)

/-- Exponentiating the shifted entropy saves a factor `ξ log q`. -/
theorem exp_schmidtLogScale {ξ : ℝ} (hξ : 0 < ξ) {q : ℕ} (hq : 2 ≤ q) (S : ℝ) :
    exp (schmidtLogScale ξ q S) = exp S / (ξ * log q) := by
  have : 0 < log q := log_pos (by exact_mod_cast hq)
  rw [schmidtLogScale, schmidtExponent, exp_add, exp_log (by positivity), mul_one_div]

/-- Bound on the tail at rank `n ≥ 1` from entropy at most `S`. In
the fast-decay regime only the entropy multiplier is capped at one. -/
noncomputable def schmidtTailBound (ξ C : ℝ) (q : ℕ) (S : ℝ) (n : ℕ) : ℝ :=
  let β := schmidtExponent ξ q
  let a := min β 1
  if q ≤ 1 then 0 else
    min 1 (C ^ 2 * exp (2 / ξ + (a * S + (1 - a) + a * log a) - β * log n))

theorem schmidtExponent_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) (q : ℕ) :
    0 ≤ schmidtExponent ξ q :=
  div_nonneg zero_le_one (mul_nonneg hξ (log_natCast_nonneg q))

theorem schmidtTailBound_mono {ξ C : ℝ} (hξ : 0 ≤ ξ) {q n : ℕ} {S S' : ℝ} (hs : S ≤ S') :
    schmidtTailBound ξ C q S n ≤ schmidtTailBound ξ C q S' n := by
  unfold schmidtTailBound
  have := schmidtExponent_nonneg hξ q
  split
  · exact le_rfl
  · dsimp only
    gcongr

private theorem tail_power_cost {ξ C p β M : ℝ} {n k : ℕ}
    (hp : 0 < p) (hk : 0 < k) (hn : 0 < n)
    (hcost : β * log k - log p ≤ M) :
    C ^ 2 / p * exp (2 / ξ) * ((n : ℝ) / k) ^ (-β) ≤
      C ^ 2 * exp (2 / ξ + M - β * log n) := by
  have hkn : 0 < (k : ℝ) := by exact_mod_cast hk
  have hnn : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [div_eq_mul_inv (C ^ 2), show p⁻¹ = exp (-log p) by rw [exp_neg, exp_log hp],
    rpow_def_of_pos (by positivity : (0 : ℝ) < n / (k : ℝ)), log_div hnn.ne' hkn.ne',
    mul_assoc, mul_assoc, ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (sq_nonneg _)

/-- **Entropy-adaptive Schmidt tail.** The estimate holds at every
positive target rank, including ranks smaller than the chosen starting
rank. It requires only the factorization data at this cut. -/
theorem one_sub_kyFanNorm_le_adaptive {L q : ℕ} [NeZero q]
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) (j : ℕ)
    {ξ C : ℝ} (hξ : 0 < ξ) (hC : 1 ≤ C)
    (hfact : ∀ m : ℕ, j + m ≤ L → ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω j m (C * exp (-(m / ξ))) OB OL OR)
    {n : ℕ} (hn : 0 < n) :
    1 - (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 j) Ω).kyFanNorm n ≤
      schmidtTailBound ξ C q
        (ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j)) n := by
  have hρ := ManyBody.regionState_posSemidef (X := fun _ ↦ Fin q) (interval L 0 j) Ω
  have htr := ManyBody.trace_regionState_eq_one (X := fun _ ↦ Fin q) (D := interval L 0 j) hΩ
  let f := hρ.isHermitian.kyFanNorm
  have htail : 1 - f n ≤ 1 := sub_le_self _ (hρ.kyFanNorm_nonneg n)
  unfold schmidtTailBound
  split
  · rename_i hq
    have hq1 : q = 1 := by have := NeZero.one_le (n := q); omega
    subst q
    have hc : Fintype.card (ManyBody.RegionConfig (fun _ ↦ Fin 1) (interval L 0 j)) ≤ n :=
      (Fintype.card_le_one_iff_subsingleton.2 inferInstance).trans hn
    rw [IsHermitian.kyFanNorm_eq_trace_re_of_card_le _ hc, htr, Complex.one_re, sub_self]
  · rename_i hq
    have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    let β := schmidtExponent ξ q
    have hβ : 0 ≤ β := schmidtExponent_nonneg hξ.le q
    obtain ⟨k, hk, hp, hcost⟩ := exists_kyFanNorm_log_le_of_nonneg hρ htr hβ
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    refine le_min htail (le_trans ?_ (tail_power_cost (C := C) (ξ := ξ) hp hk hn hcost))
    change 1 - f n ≤ C ^ 2 / f k * exp (2 / ξ) * ((n : ℝ) / k) ^ (-β)
    rcases le_or_gt k n with hkn | hkn
    · have hb : -β = -1 / (ξ * log q) := by rw [neg_div]; rfl
      rw [hb]
      let τ (u : ℕ) := 1 - f u
      refine schmidtTail_le_rpow_of_geometric hq' hξ
        (div_nonneg (sq_nonneg C) hp.le) hk' τ ?_ (by exact_mod_cast hkn)
      intro m u hu
      refine one_sub_kyFanNorm_le_of_factorization (NeZero.one_le (n := q)) hΩ j
        (fun l hl ↦ ?_) hp m u (by exact_mod_cast hu)
      obtain ⟨B, X, Y, hf⟩ := hfact l hl
      exact ⟨B, X, Y, exists_factorization_of_isFactorizationAt hf⟩
    · have hp₁ : f k ≤ 1 := (hρ.kyFanNorm_le_trace_re k).trans_eq (by rw [htr, Complex.one_re])
      have hc : 1 ≤ C ^ 2 / f k := (one_le_div hp).mpr (hp₁.trans (one_le_pow₀ hC))
      have ht : 1 ≤ exp (2 / ξ) := one_le_exp (by positivity)
      refine htail.trans (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hc ht) ?_)
      exact one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity)
        ((div_le_one hk').mpr (by exact_mod_cast hkn.le)) (neg_nonpos.mpr hβ)

/-- Before rounding the coefficient, the starting-rank and final-rank
contributions appear as separate terms in the exponent. -/
theorem schmidtTailBound_le_exp_exact {ξ C S : ℝ} {q : ℕ}
    (hβ : schmidtExponent ξ q ≤ 1) (n : ℕ) :
    schmidtTailBound ξ C q S n ≤
      C ^ 2 * exp (2 / ξ + 1 - schmidtExponent ξ q +
        (schmidtLogScale ξ q S - log n) / (ξ * log q)) := by
  unfold schmidtTailBound
  split
  · exact by positivity
  · dsimp only
    rw [min_eq_left hβ]
    refine (min_le_right _ _).trans_eq ?_
    congr 2
    unfold schmidtLogScale schmidtExponent
    ring

/-- The rank scale is the exponential of the entropy times the tail exponent.
For the physical decay lengths the numerical cost is at most three. -/
theorem schmidtTailBound_le_exp {ξ C S : ℝ} (hξ : 21 ≤ ξ) (q n : ℕ) :
    schmidtTailBound ξ C q S n ≤
      3 * C ^ 2 * exp ((schmidtLogScale ξ q S - log n) / (ξ * log q)) := by
  by_cases hq : q ≤ 1
  · rw [schmidtTailBound, ite_eq_left hq]
    positivity
  · have hξ₀ : 0 < ξ := by linarith
    have hl : 1 / 2 ≤ log q := by
      have hq' : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
      linarith only [log_le_log (by norm_num) hq', log_two_gt_d9]
    have hβ : schmidtExponent ξ q ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith only [hl, hξ])
    have hu : 2 / ξ + 1 ≤ log 3 := by
      linarith only [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) hξ,
        log_three_gt_d9]
    refine (schmidtTailBound_le_exp_exact hβ n).trans ?_
    rw [mul_comm 3, mul_assoc, ← exp_log (by norm_num : (0 : ℝ) < 3), ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by linarith only [hu, schmidtExponent_nonneg hξ₀.le q])) (sq_nonneg _)

/-- The corresponding power-law formula for positive rank. -/
theorem schmidtTailBound_le_rpow {ξ C S : ℝ} {n : ℕ} (hξ : 21 ≤ ξ) (q : ℕ) (hn : 0 < n) :
    schmidtTailBound ξ C q S n ≤
      3 * C ^ 2 * (exp (schmidtLogScale ξ q S) / n) ^ schmidtExponent ξ q := by
  refine (schmidtTailBound_le_exp hξ q n).trans_eq ?_
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [rpow_def_of_pos (by positivity : 0 < exp (schmidtLogScale ξ q S) / n),
    log_div (exp_pos _).ne' hn'.ne', log_exp,
    schmidtExponent, mul_one_div]

/-- A sufficient integer rank to bring the single-cut probability
below a prescribed tolerance `δ`. -/
theorem schmidtTailBound_le_of_rank {ξ C S δ : ℝ} {q n : ℕ} (hξ : 21 ≤ ξ) (hC : 0 < C)
    (hδ : 0 < δ) (hn : exp (schmidtLogScale ξ q S) * (3 * C ^ 2 / δ) ^ (ξ * log q) ≤ n) :
    schmidtTailBound ξ C q S n ≤ δ := by
  rcases lt_or_ge q 2 with hq | hq
  · simpa [schmidtTailBound, show q ≤ 1 by omega] using hδ.le
  have hl : 0 < log q := log_pos (by exact_mod_cast hq)
  have ht : 0 < ξ * log q := mul_pos (by linarith) hl
  have hlog := log_le_log (by positivity) hn
  rw [log_mul (by positivity) (by positivity), log_exp, log_rpow (by positivity),
    log_div (by positivity) hδ.ne'] at hlog
  refine (schmidtTailBound_le_exp hξ q n).trans ?_
  rw [← le_div_iff₀' (by positivity), ← le_log_iff_exp_le (by positivity),
    log_div hδ.ne' (by positivity), div_le_iff₀ ht]
  linarith only [hlog]

end TNLean.MPS.AreaLaw.Hastings
