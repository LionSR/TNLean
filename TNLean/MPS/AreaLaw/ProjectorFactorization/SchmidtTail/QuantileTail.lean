/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.AdaptiveTail

/-!
# Surprisal quantiles from a power-law tail

If the probability beyond rank `k` is at most `(exp(A)/(x k))^(1/x)`,
the surprisal `-log pᵢ` at a positive atom is at most
`A + (x+1) log(1+1/x) - (x+1) log Tᵢ`, with `Tᵢ` the mass from `i` onward
and the first atom treated separately. A ceiling costs no extra factor
because the selected rank can use the first atom for rounding.

Project estimates for Hastings, arXiv:0705.2024v4, lines 392–410 and 526–557.
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped ComplexOrder

namespace Entropy

variable {n i : ℕ} {p : ℕ → ℝ} {x A H : ℝ}

/-- A positive atom of a probability vector is bounded below in its
remaining cumulative mass by any power-law bound on the rank tails.
The rank is zero-based. -/
theorem neg_log_le_of_rank_tail (hp : ∀ j, 0 ≤ p j) (hm : Antitone p)
    (hx : 0 < x)
    (ht : ∀ k : ℕ, 0 < k → 1 - ∑ j ∈ range k, p j ≤ exp ((A - log x - log k) / x))
    (hi : 0 < i) (hpi : 0 < p i) (hi' : 0 < 1 - ∑ j ∈ range i, p j) :
    -log (p i) ≤ A + (x + 1) * log ((x + 1) / x) -
      (x + 1) * log (1 - ∑ j ∈ range i, p j) := by
  let F (m : ℕ) := ∑ j ∈ range m, p j
  let T := 1 - F i
  have hT : 0 < T := hi'
  let y := T / ((x + 1) * p i)
  have hy : 0 < y := by unfold y; positivity
  let k := ⌈y⌉₊
  have hk : y ≤ (k : ℝ) := Nat.le_ceil _
  have hk' := hy.trans_le hk
  have hm' : F k - F i ≤ y * p i := by
    rcases le_total k i with hh | hh
    · have h : F k ≤ F i := sum_le_sum_of_subset_of_nonneg (range_mono hh)
        (fun j _ _ ↦ hp j)
      exact (sub_nonpos.mpr h).trans (by positivity)
    rw [show F k - F i = ∑ j ∈ Ico i k, p j from (sum_Ico_eq_sub p hh).symm]
    refine (sum_le_card_nsmul _ _ (p i) fun j hj ↦ hm (mem_Ico.mp hj).1).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hh]
    have hc : (k : ℝ) < y + 1 := Nat.ceil_lt_add_one hy.le
    have hi₁ : (1 : ℝ) ≤ i := by exact_mod_cast hi
    exact mul_le_mul_of_nonneg_right (by linarith) hpi.le
  have h₁ : x * T / (x + 1) ≤ exp ((A - log x - log k) / x) := by
    refine le_trans ?_ (ht k (Nat.cast_pos.mp hk'))
    rw [show y * p i = T / (x + 1) by unfold y; field_simp] at hm'
    have he : x * T / (x + 1) = T - T / (x + 1) := by field_simp; ring
    rw [he]
    change _ ≤ 1 - F k
    unfold T at *
    linarith only [hm']
  have h₂ := log_le_log hy hk
  have h₃ := log_le_log (by positivity) h₁
  unfold y at h₂
  rw [log_div hT.ne' (by positivity), log_mul (by positivity) hpi.ne'] at h₂
  rw [log_div (by positivity) (by positivity), log_mul hx.ne' hT.ne', log_exp,
    le_div_iff₀ hx] at h₃
  change -log (p i) ≤ A + (x + 1) * log ((x + 1) / x) - (x + 1) * log T
  rw [log_div (by positivity) hx.ne']
  linarith only [h₂, h₃]

/-- The first atom costs at most the entropy. This gives a bound uniform
in the index and the dimension. -/
theorem neg_log_le_of_entropy_tail (hp : ∀ j, 0 ≤ p j) (hm : Antitone p)
    (hs : ∑ j ∈ range n, p j = 1) (hx : 0 < x)
    (ht : ∀ k : ℕ, 0 < k → 1 - ∑ j ∈ range k, p j ≤ exp ((A - log x - log k) / x))
    (hA : A + (x + 1) * log ((x + 1) / x) ≤ H)
    (hS : ∑ j ∈ range n, negMulLog (p j) ≤ H)
    (hi : i < n) (hpi : 0 < p i) :
    -log (p i) ≤ H - (x + 1) * log (1 - ∑ j ∈ range i, p j) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · simp only [range_zero, sum_empty, sub_zero, log_one, mul_zero]
    refine le_trans ?_ hS
    rw [← one_mul (-log _), ← hs, sum_mul]
    refine sum_le_sum fun j _ ↦ ?_
    rcases (hp j).eq_or_lt with hj | hj
    · simp [← hj]
    unfold negMulLog
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_neg (log_le_log hj (hm (Nat.zero_le j)))) hj.le
  · have hle := sum_le_sum_of_subset_of_nonneg (range_mono (show i + 1 ≤ n from hi))
      (fun j _ _ ↦ hp j)
    rw [sum_range_succ, hs] at hle
    exact (neg_log_le_of_rank_tail hp hm hx ht hi' hpi (by linarith only [hle, hpi])).trans
      (sub_le_sub hA le_rfl)

end Entropy

namespace Matrix.IsHermitian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}

/-- Quantiles of surprisal, using the remaining mass before removing
the current eigenvalue. Zero eigenvalues contribute no probability. -/
def HasSurprisalBound (hρ : ρ.IsHermitian) (H g : ℝ) : Prop :=
  ∀ i < Fintype.card ι, 0 < hρ.descEigenvalue i →
    -log (hρ.descEigenvalue i) ≤ H - g * log (1 - hρ.kyFanNorm i)

end Matrix.IsHermitian

namespace TNLean.MPS.AreaLaw.Hastings

/-- Additive displacement above the true cut entropy. The argument
`x = τ log q` is the inverse Schmidt-tail exponent. -/
def surprisalCost (τ C : ℝ) (q : ℕ) : ℝ :=
  let x := τ * log q
  x * (1 + 2 * log C) + 2 * log q + 1 / x

variable {τ C S : ℝ} {q : ℕ}

theorem surprisalCost_nonneg (ht : 0 ≤ τ) (hc : 1 ≤ C) (q : ℕ) :
    0 ≤ surprisalCost τ C q := by
  have := log_nonneg hc
  have := log_natCast_nonneg q
  unfold surprisalCost
  positivity

private theorem power_bound (ht : 0 < τ) (hc : 1 ≤ C) (hx : 1 ≤ τ * log q) (S : ℝ) :
    let x := τ * log q
    ∃ A : ℝ, A + (x + 1) * log ((x + 1) / x) ≤ S + surprisalCost τ C q ∧
      ∀ k, schmidtTailBound τ C q S k ≤ exp ((A - log x - log k) / x) := by
  intro x
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hβ : schmidtExponent τ q ≤ 1 := (div_le_one hx₀).mpr hx
  refine ⟨S + x * (1 + 2 * log C) + 2 * log q - 1, ?_, fun k ↦ ?_⟩
  · have he := log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
    rw [add_div, div_self hx₀.ne'] at he ⊢
    have h₁ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ x + 1)
    have h₂ : x * (1 / x) = 1 := by field_simp
    unfold surprisalCost
    dsimp
    unfold x at *
    linarith only [h₁, h₂]
  · refine (schmidtTailBound_le_exp_exact hβ k).trans_eq ?_
    have he : C ^ 2 = exp (2 * log C) := by
      rw [two_mul, exp_add, exp_log (by linarith : 0 < C), sq]
    rw [he, ← exp_add, schmidtLogScale, schmidtExponent, one_div, log_inv]
    have hl : 0 < log q := pos_of_mul_pos_right hx₀ ht.le
    unfold x
    congr 1
    field_simp
    ring

open ManyBody (interval regionState_isHermitian regionState_posSemidef regionEntropy)

/-- At each cut the surprisal is bounded by the entropy plus an
explicit displacement and an exponential tail of scale `1 + τ log q`. -/
theorem hasSurprisalBound_of_factorization {L : ℕ} [NeZero q]
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) (j : ℕ)
    (ht : 0 < τ) (hc : 1 ≤ C) (hx : 1 ≤ τ * log q)
    (hf : ∀ m : ℕ, j + m ≤ L → ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω j m (C * exp (-(m / τ))) OB OL OR) :
    let X := interval L 0 j
    (regionState_isHermitian (X := fun _ ↦ Fin q) X Ω).HasSurprisalBound
      (regionEntropy Ω X + surprisalCost τ C q) (τ * log q + 1) := by
  intro X
  have hρ := regionState_posSemidef (X := fun _ ↦ Fin q) X Ω
  have hs := ManyBody.trace_regionState_eq_one (X := fun _ ↦ Fin q) (D := X) hΩ
  obtain ⟨A, hA, hq⟩ := power_bound ht hc hx (regionEntropy (X := fun _ ↦ Fin q) Ω X)
  intro i hi hpi
  refine Entropy.neg_log_le_of_entropy_tail hρ.descEigenvalue_nonneg
    hρ.descEigenvalue_antitone ?_ (zero_lt_one.trans_le hx)
    (fun k hk ↦ (one_sub_kyFanNorm_le_adaptive hΩ j ht hc hf hk).trans (hq k)) hA ?_ hi hpi
  · rw [← Matrix.IsHermitian.kyFanNorm, Matrix.IsHermitian.kyFanNorm_card_eq_trace_re,
      hs, Complex.one_re]
  · rw [hρ.isHermitian.sum_negMulLog_descEigenvalue]
    exact le_add_of_nonneg_right (surprisalCost_nonneg ht.le hc q)

end TNLean.MPS.AreaLaw.Hastings
