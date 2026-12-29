/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.AdaptiveTail
public import TNLean.MPS.Tensor.OpenMPS.SparseTruncation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Trading bond dimension for fewer truncations

The probability bound at rank `K` is multiplied by the number of
relevant cuts divided by `2b+1`. At bond dimension `D` choose
`K = ⌊D/q^b⌋`. The power-law tail pays essentially `exp(b/τ)` for
this, so `b = ⌊τ⌋` saves a factor proportional to the decay length.

Project strengthening of Hastings, arXiv:0705.2024v4, lines 505–557.
-/

@[expose] public section

open ManyBody (interval)
open Real Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

namespace TNLean.MPS.AreaLaw.Hastings

/-- Sparse approximation at freely chosen input rank, spacing and
boundary clearance, with only local entropy and factorization assumptions. -/
theorem exists_isOpenMPS_of_spaced_factorization {L q : ℕ} [NeZero q]
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    {τ C S : ℝ} (hτ : 0 < τ) (hC : 1 ≤ C)
    (hfact : ∀ j ∈ Ico 1 L, ∀ m : ℕ, j + m ≤ L →
      ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
        IsFactorizationAt Ω j m (C * exp (-(m / τ))) OB OL OR)
    (hS : ∀ j ∈ Ico 1 L, ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j) ≤ S)
    {a b K D : ℕ} (ha : q ^ a ≤ K) (hb : q ^ b * K ≤ D) :
    ∃ χ : EuclideanSpace ℂ (Fin L → Fin q), ‖χ‖ = 1 ∧ IsOpenMPS L q D (fun x ↦ χ x) ∧
      1 - ‖⟪χ, Ω⟫_ℂ‖ ^ 2 ≤
        ((L - a - (a + 1) : ℕ) : ℝ) * schmidtTailBound τ C q S K / (2 * b + 1) := by
  obtain ⟨χ, hm, hr, he⟩ := exists_isOpenMPS_of_spaced_tails Ω hΩ ha hb
  have hk : 0 < K := lt_of_lt_of_le (pow_pos (NeZero.pos _) _) ha
  refine ⟨χ, hm, hr, he.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
  rw [← Nat.card_Ico (a + 1) (L - a), ← nsmul_eq_mul]
  refine sum_le_card_nsmul (Ico (a + 1) (L - a)) (discardedWeight Ω K) _ fun j hj ↦ ?_
  have hj' : j ∈ Ico 1 L := mem_Ico.mpr (by have := mem_Ico.mp hj; omega)
  exact (one_sub_kyFanNorm_le_adaptive hΩ j hτ hC (hfact j hj') hk).trans
    (schmidtTailBound_mono hτ.le (hS j hj'))

private theorem exp_spacing_le {τ : ℝ} (hτ : 48 ≤ τ) :
    exp (2 + 3 / τ) / (2 * ⌊τ⌋₊ + 1) ≤ 4 / τ := by
  have ht : 0 < τ := by linarith
  have h : 3 / τ ≤ 1 / 16 := (div_le_iff₀ ht).mpr (by linarith)
  have hu : exp (2 + 3 / τ) ≤ 79 / 10 := by
    rw [show 2 + 3 / τ = 1 + 1 + 3 / τ by ring, exp_add, exp_add]
    have he : exp (1 / 16) ≤ 16 / 15 :=
      (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_eq (by norm_num)
    have h₁ : exp 1 ≤ 2.72 := by linarith only [exp_one_lt_d9]
    exact (mul_le_mul (mul_le_mul h₁ h₁ (exp_pos _).le (by norm_num))
      ((exp_le_exp.mpr h).trans he) (exp_pos _).le (by norm_num)).trans (by norm_num)
  rw [div_le_div_iff₀ (by positivity) ht]
  linarith only [mul_le_mul_of_nonneg_right hu ht.le, Nat.lt_floor_add_one τ, hτ]

private theorem floor_rank_log {q b K D : ℕ} (hq : 2 ≤ q) (hb : q ^ b ≤ D)
    (hk : K = D / q ^ b) :
    log D ≤ ((b : ℝ) + 1) * log q + log K := by
  have hp : 0 < q ^ b := by positivity
  have hK : 0 < K := hk.symm ▸ Nat.div_pos hb hp
  have hx : D ≤ q ^ (b + 1) * K := by
    have hs : K + 1 ≤ q * K := by nlinarith
    rw [pow_succ, mul_assoc]
    exact (Nat.lt_mul_div_succ D hp).le.trans (Nat.mul_le_mul_left _ (hk ▸ hs))
  have hd : 0 < (D : ℝ) := by exact_mod_cast hp.trans_le hb
  have hm : log D ≤ log ((q : ℝ) ^ (b + 1) * K) := log_le_log hd (by exact_mod_cast hx)
  rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_add, Nat.cast_one] at hm
  exact hm

/-- **A full factor of the decay length.** Round the spacing radius
down and divide the available rank accordingly. The loss from both
roundings is included in the numerical constant four. -/
theorem schmidtTailBound_spaced_le {τ C S : ℝ} {q D : ℕ}
    (hτ : 48 ≤ τ) (hD : q ^ ⌊τ⌋₊ ≤ D) :
    schmidtTailBound τ C q S (D / q ^ ⌊τ⌋₊) / (2 * ⌊τ⌋₊ + 1) ≤
      4 / τ * C ^ 2 * (exp (schmidtLogScale τ q S) / D) ^ schmidtExponent τ q := by
  have ht : 0 < τ := by linarith
  rcases lt_or_ge q 2 with hq | hq
  · rw [schmidtTailBound, ite_eq_left (show q ≤ 1 by omega), zero_div]
    positivity
  let K := D / q ^ ⌊τ⌋₊
  have hd : 0 < (D : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (show 0 < q ^ ⌊τ⌋₊ by positivity) hD
  have hl : 1 / 2 ≤ log q := by
    have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith only [log_le_log (by norm_num) hq', log_two_gt_d9]
  have hl₀ : 0 < log q := by linarith
  have hβ : schmidtExponent τ q ≤ 1 :=
    (div_le_one (by positivity)).mpr (by nlinarith only [hl, hτ])
  have hu : 2 / τ + 1 - schmidtExponent τ q + (schmidtLogScale τ q S - log K) / (τ * log q) ≤
      2 + 3 / τ + (schmidtLogScale τ q S - log D) / (τ * log q) := by
    have he : (schmidtLogScale τ q S - log K) / (τ * log q) -
        (schmidtLogScale τ q S - log D) / (τ * log q) ≤
        (τ + 1) / τ := by
      rw [← sub_div, div_le_div_iff₀ (by positivity) ht]
      have h := (floor_rank_log hq hD (rfl : K = _)).trans
        (add_le_add_left (mul_le_mul_of_nonneg_right
          (add_le_add_left (Nat.floor_le ht.le) 1) hl₀.le) _)
      linarith only [mul_le_mul_of_nonneg_right h ht.le]
    rw [add_div, div_self ht.ne'] at he
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he, schmidtExponent_nonneg ht.le q]
  rw [rpow_def_of_pos (by positivity : 0 < exp (schmidtLogScale τ q S) / D),
    log_div (exp_pos _).ne' hd.ne',
    log_exp, schmidtExponent, mul_one_div]
  refine (div_le_div_of_nonneg_right ((schmidtTailBound_le_exp_exact hβ K).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) (sq_nonneg _))) (by positivity)).trans ?_
  rw [exp_add (2 + 3 / τ)]
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (exp_spacing_le hτ) (sq_nonneg C))
      (exp_pos ((schmidtLogScale τ q S - log D) / (τ * log q))).le using 1
  ring

/-- Normalized approximation at fixed output rank, without the
factor `τ` in the error from counting every cut separately. -/
theorem exists_isOpenMPS_of_factorization_spacing {L q : ℕ} [NeZero q]
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    {τ C S : ℝ} (hτ : 48 ≤ τ) (hC : 1 ≤ C)
    (hfact : ∀ j ∈ Ico 1 L, ∀ m : ℕ, j + m ≤ L →
      ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
        IsFactorizationAt Ω j m (C * exp (-(m / τ))) OB OL OR)
    (hS : ∀ j ∈ Ico 1 L, ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j) ≤ S)
    {a D : ℕ} (hD : q ^ (⌊τ⌋₊ + a) ≤ D) :
    ∃ χ : EuclideanSpace ℂ (Fin L → Fin q), ‖χ‖ = 1 ∧ IsOpenMPS L q D (fun x ↦ χ x) ∧
      1 - ‖⟪χ, Ω⟫_ℂ‖ ^ 2 ≤
        ((L - a - (a + 1) : ℕ) : ℝ) *
          (4 / τ * C ^ 2 * (exp (schmidtLogScale τ q S) / D) ^ schmidtExponent τ q) := by
  have hp : 0 < q := NeZero.pos _
  have hd : q ^ ⌊τ⌋₊ ≤ D := (Nat.pow_le_pow_right hp (Nat.le_add_right _ a)).trans hD
  have hh : q ^ a ≤ D / q ^ ⌊τ⌋₊ :=
    (Nat.le_div_iff_mul_le (pow_pos hp _)).mpr (by rwa [mul_comm, ← pow_add])
  obtain ⟨χ, hm, hr, he⟩ := exists_isOpenMPS_of_spaced_factorization hΩ (by linarith : 0 < τ)
    hC hfact hS hh (Nat.mul_div_le D _)
  rw [mul_div_assoc] at he
  exact ⟨χ, hm, hr, he.trans
    (mul_le_mul_of_nonneg_left (schmidtTailBound_spaced_le hτ hd) (Nat.cast_nonneg _))⟩

end TNLean.MPS.AreaLaw.Hastings
