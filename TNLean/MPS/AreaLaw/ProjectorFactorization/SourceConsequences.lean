/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.PrintedAreaLawSource
public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.RenyiBootstrapLemma
public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.MPSGroundState
public import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.SpacedApproximation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Normalized MPS approximation at the common Hastings length

The physical parameters `ξ = max(2v/Δ, 8ρ)`, `τ = 6ξ` and `C = 3ξ/ρ`
now enter the source consequences directly. The overlap, Rényi and
mutual-information bounds are in `ChainBootstrap`, `RenyiBootstrapLemma`
and `RelativeEntropyGain` respectively. They no longer need a further
comparison of two different lengths or an unspecified cubic constant.

Here we prove the normalized approximation at every positive bond
dimension and invert it at a prescribed infidelity. The prefactor
`4 C²/τ` is linear in the decay length at fixed range. The entropy
enters as `exp(S)/(τ log q)` at `q ≥ 2`.

Project strengthening of Hastings, arXiv:0705.2024v4, lines 505–557.
See `docs/paper-gaps/hastings07_mps_entropy_stage.tex` and
`docs/paper-gaps/hastings07_mps_error_measure.tex`.
-/

@[expose] public section

open ManyBody (interval ChainInteraction IsGapped groundSpace)
open Real Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

namespace TNLean.MPS.AreaLaw.Hastings

private theorem entropy_budget_large {τ C : ℝ} {q : ℕ}
    (hτ : 0 < τ) (hC : 1 ≤ C) (hq : 2 ≤ q) :
    τ ^ 2 * log q ≤ areaLawBound τ C q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hl : 1 / 2 ≤ log q := by
    linarith only [log_le_log (by norm_num) hq', log_two_gt_d9]
  have hr := tailEntropyRemainder_nonneg hτ.le q
  rw [areaLawBound, ite_eq_right (show ¬q ≤ 1 by omega)]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg _)) hr
  let x := τ * log q
  let n := ⌈x⌉₊
  have hx : 0 ≤ x := mul_nonneg hτ.le (log_natCast_nonneg _)
  have hn : x ≤ (n : ℝ) := Nat.le_ceil _
  have ht : 0 < (n : ℝ) + 1 - x := by linarith
  have hn' : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have hb : 2 * τ ≤ τ * (2 * log C + relentConst) / (n + 1 - x) := by
    rw [le_div_iff₀ ht, relentConst]
    nlinarith only [mul_lt_mul_of_pos_left hn' hτ, mul_nonneg hτ.le (log_nonneg hC)]
  have hw : τ / 2 ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by
    have hh : (n : ℝ) ≤ ((2 ^ (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_succ n).trans Nat.lt_two_pow_self.le
    exact (by unfold x at hn; linarith only [hn, mul_le_mul_of_nonneg_left hl hτ.le] :
      τ / 2 ≤ n).trans hh
  rw [areaLawWindowLength, Nat.cast_mul, show τ ^ 2 = (2 * τ) * (τ / 2) by ring]
  exact mul_le_mul (hb.trans (Nat.le_ceil _)) hw (by positivity) (by positivity)

/-- If the target rank is too small to allow spacing by `⌊τ⌋`, the
single-cut bound fits directly into the final power law. -/
private theorem tail_small_rank {τ C : ℝ} {q D : ℕ}
    (hτ : 48 ≤ τ) (hC : 1 ≤ C) (hd : 0 < D) (hD : D < q ^ ⌊τ⌋₊) :
    schmidtTailBound τ C q (areaLawBound τ C q) D ≤
      4 / τ * C ^ 2 *
        (exp (schmidtLogScale τ q (areaLawBound τ C q)) / D) ^ schmidtExponent τ q := by
  have ht : 0 < τ := by linarith
  have hq : 2 ≤ q := by
    by_contra! h
    exact (not_le_of_gt hD) ((Nat.pow_le_pow_left (show q ≤ 1 by omega) _).trans
      (by rw [one_pow]; exact hd))
  have hl : 0 < log q := log_pos (by exact_mod_cast hq)
  have hd' : 0 < (D : ℝ) := by exact_mod_cast hd
  have hb := log_le_log hd' (show (D : ℝ) ≤ (q : ℝ) ^ ⌊τ⌋₊ by exact_mod_cast hD.le)
  rw [log_pow] at hb
  have hh : log D ≤ τ * log q := hb.trans (mul_le_mul_of_nonneg_right (Nat.floor_le ht.le) hl.le)
  have hp : τ / 2 ≤ (exp (schmidtLogScale τ q (areaLawBound τ C q)) / D) ^ schmidtExponent τ q := by
    rw [rpow_def_of_pos (by positivity), log_div (exp_pos _).ne' hd'.ne', log_exp,
      schmidtExponent, mul_one_div]
    refine le_trans (b := exp (τ - 2)) (by linarith only [add_one_le_exp (τ - 2), hτ])
      (exp_le_exp.mpr ((le_div_iff₀ (by positivity)).mpr ?_))
    rw [schmidtLogScale, schmidtExponent, one_div, log_inv]
    linarith only [hh, entropy_budget_large ht hC hq, log_le_sub_one_of_pos (mul_pos ht hl)]
  have hu : schmidtTailBound τ C q (areaLawBound τ C q) D ≤ 1 := by
    rw [schmidtTailBound, ite_eq_right (show ¬q ≤ 1 by omega)]
    exact min_le_left _ _
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ ht]
  have hc : 1 ≤ C ^ 2 := one_le_pow₀ hC
  linarith only [mul_le_mul_of_nonneg_right hu ht.le,
    mul_le_mul hc hp (by positivity) (sq_nonneg C), ht]

/-- **Normalized approximation from projector decay.** The same proof
works for the cut and site estimates and for any other construction with
the specified length and prefactor. -/
theorem HasProjectorDecay.exists_isOpenMPS_infidelity_le {L q : ℕ} [NeZero q]
    {τ C : ℝ} {Ω : EuclideanSpace ℂ (Fin L → Fin q)}
    (hp : HasProjectorDecay Ω τ C) (hτ : 48 ≤ τ) {D : ℕ} (hd : 0 < D) :
    let S := areaLawBound τ C q
    ∃ χ : EuclideanSpace ℂ (Fin L → Fin q), ‖χ‖ = 1 ∧ IsOpenMPS L q D (fun x ↦ χ x) ∧
      1 - ‖⟪χ, Ω⟫_ℂ‖ ^ 2 ≤
        ((L - 1 : ℕ) : ℝ) *
          (4 / τ * C ^ 2 * (exp (schmidtLogScale τ q S) / D) ^ schmidtExponent τ q) := by
  intro S
  have hC := hp.coeff
  have hs (j : ℕ) (_ : j ∈ Ico 1 L) := hp.entropy j
  have hf (j : ℕ) (_ : j ∈ Ico 1 L) := hp.factor j
  rcases le_or_gt (q ^ ⌊τ⌋₊) D with hD | hD
  · have hlarge : q ^ (⌊τ⌋₊ + 0) ≤ D := hD
    simpa using exists_isOpenMPS_of_factorization_spacing hp.unit hτ hC hf hs hlarge
  · obtain ⟨χ, hm, hr, he⟩ := exists_isOpenMPS_of_spaced_factorization hp.unit
      hp.pos hC hf hs
      (by rw [pow_zero]; exact hd : q ^ 0 ≤ D) (by simp : q ^ 0 * D ≤ D)
    refine ⟨χ, hm, hr, ?_⟩
    simp only [Nat.sub_zero, zero_add, Nat.cast_zero, mul_zero, div_one] at he
    exact he.trans (mul_le_mul_of_nonneg_left (tail_small_rank hτ hC hd hD) (Nat.cast_nonneg _))

/-- **Normalized approximation at every positive bond dimension.**
`4 C²/τ = 6ξ/ρ²`. The infidelity estimate remains valid on
short chains and with a one-dimensional local space. -/
theorem exists_isOpenMPS_infidelity_le_of_isGapped {L q R : ℕ} [NeZero q] {J E₀ ΔE : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hb : h.HasRangeBudget J) (hΔ : 0 < ΔE)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ ΔE)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    {D : ℕ} (hd : 0 < D) :
    let τ := 6 * lemmaOneLength R J ΔE
    let C := lemmaOneConst R J ΔE
    let S := areaLawBound τ C q
    ∃ χ : EuclideanSpace ℂ (Fin L → Fin q), ‖χ‖ = 1 ∧ IsOpenMPS L q D (fun x ↦ χ x) ∧
      1 - ‖⟪χ, Ω⟫_ℂ‖ ^ 2 ≤
        ((L - 1 : ℕ) : ℝ) *
          (4 / τ * C ^ 2 * (exp (schmidtLogScale τ q S) / D) ^ schmidtExponent τ q) := by
  exact (HasProjectorDecay.of_isGapped h hh hb hΔ hΩ hgap hspan).exists_isOpenMPS_infidelity_le
    (by linarith only [eight_le_lemmaOneLength R J ΔE]) hd

private theorem power_error_le {τ A ε S : ℝ} {D q : ℕ}
    (hq : 2 ≤ q) (ht : 0 < τ) (ha : 0 < A) (he : 0 < ε)
    (hD : exp S * (A / ε) ^ (τ * log q) ≤ D) :
    A * (exp S / D) ^ schmidtExponent τ q ≤ ε := by
  have hl : 0 < log q := log_pos (by exact_mod_cast hq)
  have hd : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD
  have hh := log_le_log (by positivity) hD
  rw [log_mul (by positivity) (by positivity), log_exp, log_rpow (by positivity),
    log_div ha.ne' he.ne'] at hh
  rw [rpow_def_of_pos (by positivity), log_div (exp_pos _).ne' hd.ne', log_exp,
    schmidtExponent, mul_one_div, ← le_div_iff₀' ha, ← le_log_iff_exp_le (by positivity),
    log_div he.ne' ha.ne', div_le_iff₀ (by positivity)]
  linarith only [hh]

/-- Sufficient bond dimension for infidelity at most `ε`, capped
by the exact worst-case rank on a chain of length `L`. -/
noncomputable def openMPSBondBound (L q : ℕ) (τ C ε : ℝ) : ℕ :=
  min (q ^ (L / 2)) (max 1 ⌈exp (schmidtLogScale τ q (areaLawBound τ C q)) *
    (((L - 1 : ℕ) : ℝ) * (4 / τ * C ^ 2) / ε) ^ (τ * log q)⌉₊)

/-- The explicit bond-dimension guarantee at any verified projector
decay length of at least 48. -/
theorem HasProjectorDecay.exists_isOpenMPS_of_infidelity {L q : ℕ} [NeZero q]
    {τ C : ℝ} {Ω : EuclideanSpace ℂ (Fin L → Fin q)}
    (hp : HasProjectorDecay Ω τ C) (hτ : 48 ≤ τ)
    {ε : ℝ} (he : 0 < ε) {D : ℕ}
    (hd : openMPSBondBound L q τ C ε ≤ D) :
    ∃ χ : EuclideanSpace ℂ (Fin L → Fin q), ‖χ‖ = 1 ∧ IsOpenMPS L q D (fun x ↦ χ x) ∧
      1 - ‖⟪χ, Ω⟫_ℂ‖ ^ 2 ≤ ε := by
  have ht := hp.pos
  have hc : 0 < C := zero_lt_one.trans_le hp.coeff
  by_cases hD : q ^ (L / 2) ≤ D
  · obtain ⟨χ, hχ, hm, hχ'⟩ :=
      exists_isOpenMPS_of_spaced_tails Ω hp.unit hD (by simp : q ^ 0 * D ≤ D)
    have hI : Ico (L / 2 + 1) (L - L / 2) = ∅ := Ico_eq_empty_of_le (by omega)
    rw [hI, sum_empty, zero_div] at hχ'
    exact ⟨χ, hχ, hm, hχ'.trans he.le⟩
  · have hs := (min_le_iff.mp hd).resolve_left hD
    have hd' : 0 < D := (max_le_iff.mp hs).1
    have hq : 2 ≤ q := by
      by_contra! hh
      apply hD
      exact (Nat.pow_le_pow_left (show q ≤ 1 by omega) _).trans (by rw [one_pow]; exact hd')
    have hL : 0 < L - 1 := by
      by_contra! hh
      have hu : L / 2 = 0 := by omega
      exact hD (by rw [hu, pow_zero]; exact hd')
    obtain ⟨χ, hχ, hm, hχ'⟩ :=
      hp.exists_isOpenMPS_infidelity_le hτ hd'
    refine ⟨χ, hχ, hm, hχ'.trans ?_⟩
    rw [← mul_assoc]
    exact power_error_le hq ht (by positivity) he (Nat.ceil_le.mp (max_le_iff.mp hs).2)

/-- **Bond dimension at a prescribed infidelity.** The rank scale is
`exp(S)/(τ log q)` for `q ≥ 2`, the chain length enters as `(L-1)^(τ log q)` and the scale
inside the power is `4 C²/τ`. No asymptotic restriction on `L` or `ε`. -/
theorem exists_isOpenMPS_of_isGapped_of_infidelity {L q R : ℕ} [NeZero q] {J E₀ ΔE : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hb : h.HasRangeBudget J) (hΔ : 0 < ΔE)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ ΔE)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    {ε : ℝ} (he : 0 < ε) {D : ℕ}
    (hd : openMPSBondBound L q (6 * lemmaOneLength R J ΔE) (lemmaOneConst R J ΔE) ε ≤ D) :
    ∃ χ : EuclideanSpace ℂ (Fin L → Fin q), ‖χ‖ = 1 ∧ IsOpenMPS L q D (fun x ↦ χ x) ∧
      1 - ‖⟪χ, Ω⟫_ℂ‖ ^ 2 ≤ ε := by
  exact (HasProjectorDecay.of_isGapped h hh hb hΔ hΩ hgap hspan).exists_isOpenMPS_of_infidelity
    (by linarith only [eight_le_lemmaOneLength R J ΔE]) he hd

end TNLean.MPS.AreaLaw.Hastings
