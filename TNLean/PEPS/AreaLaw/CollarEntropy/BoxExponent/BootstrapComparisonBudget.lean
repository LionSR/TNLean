/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.CollarEntropy.BoxExponent.BootstrapParameters
public import TNLean.PEPS.AreaLaw.Collar.Scales.Budgets
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The additive entropy budget for the fixed bootstrap scales

Fix an initial exponent between the final box exponent and one. The parameters
of the scan are chosen from this initial exponent. One large-scale threshold,
chosen before the current exponent and the auxiliary fraction, bounds the sum
of the shell, separation, typical-window and binary-entropy costs by the
improved power, with absolute coefficient `5 + log 2 / 4`. The threshold is given
explicitly by `bootstrapComparisonBudgetThreshold`.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, `08-scanner.tex`, `scanner:scales`, lines 32–41,
`scanner:bootstrap-parameters`, lines 693–703, and the estimates following
`scanner:bootstrap-comparison`, lines 755–787, at
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
The statement is independently formulated from the manuscript; no upstream Lean proof
text is reused.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Scan.bootstrap_binEntropy_cost_bound_of_scaleFactsThreshold_le`,
  `TNLean.PEPS.AreaLaw.Scan.exists_bootstrap_binEntropy_cost_bound`: binary-entropy cost for the
  rounded bootstrap bands.
-/

@[expose] public section

namespace TNLean.PEPS.AreaLaw.Scan

section BootstrapBinaryEntropyCost

/-!
## Binary-entropy cost for the rounded bootstrap bands

For each fixed tuple of scanner exponents, one large-scale threshold gives
positive band count and positive per-band metric weight. With total metric
weight four, the binary-entropy cost is at most `(log 2 / 4) n` above that
threshold. The coefficient is absolute; the threshold may depend on the
fixed exponent tuple and precedes every auxiliary fraction and physical
instance.

The proof uses the actual rounded bands `K = floor(L / (8m))` and the
existing scale estimates `1 ≤ K` and `L ≤ n`, together with `h(τ) ≤ log 2`.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
September 24, 2026, `08-scanner.tex`, `scanner:scales`, lines 32–41, and
the binary-entropy cost following `scanner:bootstrap-comparison`,
lines 755–787, at `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

/-- For fixed scanner exponents, at every `n` from the explicit threshold
`X.scaleFactsThreshold` on, the actual band count and the per-band weight are positive and
the binary-entropy cost is linear with absolute coefficient. Source: `08-scanner.tex`,
`scanner:scales`, lines 32–41, and the cost following `scanner:bootstrap-comparison`,
lines 755–787. -/
theorem bootstrap_binEntropy_cost_bound_of_scaleFactsThreshold_le (X : ScannerExponents)
    {n : ℕ} (hthr : X.scaleFactsThreshold ≤ n) :
    1 ≤ X.K n ∧ 0 < X.a 4 n ∧ ∀ τ : ℝ,
      Real.binEntropy τ / X.a 4 n ≤ (Real.log 2 / 4) * (n : ℝ) := by
  have hfacts := scaleFacts_of_scaleFactsThreshold_le X hthr
  have hKpos : (0 : ℝ) < X.K n := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hfacts.one_le_K)
  have ha : 0 < X.a 4 n :=
    div_pos (by norm_num : (0 : ℝ) < 4) hKpos
  have hKbound : (X.K n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.div_le_self (X.L n) (8 * X.m n)).trans hfacts.L_le_n
  have hcoefficient : 0 ≤ Real.log 2 / 4 :=
    div_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
      (by norm_num : (0 : ℝ) ≤ 4)
  refine ⟨hfacts.one_le_K, ha, fun τ ↦ ?_⟩
  calc
    Real.binEntropy τ / X.a 4 n =
        (Real.binEntropy τ / 4) * (X.K n : ℝ) := by
      rw [ScannerExponents.a, div_div_eq_mul_div]
      ring
    _ ≤ (Real.log 2 / 4) * (X.K n : ℝ) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right Real.binEntropy_le_log_two
          (by norm_num : (0 : ℝ) ≤ 4)) (Nat.cast_nonneg (X.K n))
    _ ≤ (Real.log 2 / 4) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hKbound hcoefficient

/-- For fixed scanner exponents, one threshold gives positive actual band
count, positive per-band weight, and a linear binary-entropy cost with
absolute coefficient. The threshold precedes the auxiliary fraction and
every physical instance. Source: `08-scanner.tex`, `scanner:scales`,
lines 32–41, and the cost following `scanner:bootstrap-comparison`,
lines 755–787. -/
theorem exists_bootstrap_binEntropy_cost_bound (X : ScannerExponents) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      1 ≤ X.K n ∧ 0 < X.a 4 n ∧ ∀ τ : ℝ,
        Real.binEntropy τ / X.a 4 n ≤ (Real.log 2 / 4) * (n : ℝ) :=
  ⟨_, (scaleFacts_of_scaleFactsThreshold_le X le_rfl).two_le_n.trans' (by norm_num),
    fun _ => bootstrap_binEntropy_cost_bound_of_scaleFactsThreshold_le X⟩

end BootstrapBinaryEntropyCost

section BootstrapComparisonBudget

/-- The explicit threshold of the bootstrap comparison budget: the scale-facts threshold at
the fixed bootstrap scales, the least `n ≥ 2` with `n ^ μ ≥ 2`, `n ^ (1 - ℓ) ≥ 2` and
`n ^ (1 - ℓ - μ) ≥ 48`, where `ℓ = ℓ(e₀)` and `μ = μ(e₀)` (`08-scanner.tex`, lines 32–41
and 693–703). -/
noncomputable def bootstrapComparisonBudgetThreshold (e₀ : ℝ) : ℕ :=
  max 2 (max (Real.natRpowThreshold (BootstrapParameters.mu e₀) 2)
    (max (Real.natRpowThreshold (1 - BootstrapParameters.ell e₀) 2)
      (Real.natRpowThreshold (1 - BootstrapParameters.ell e₀ - BootstrapParameters.mu e₀) 48)))

/-- The complete numerical comparison budget is bounded at every `n` from the explicit
threshold `bootstrapComparisonBudgetThreshold e₀` on, uniformly in the current exponent and
the auxiliary fraction. Source: `08-scanner.tex`, lines 32–41, 693–703 and 755–787. -/
theorem bootstrap_comparison_budget_bound_of_threshold_le {e₀ : ℝ}
    (he₀ : (Exponents.boxError : ℝ) < e₀) (he₀₁ : e₀ < 1) {n : ℕ}
    (hthr : bootstrapComparisonBudgetThreshold e₀ ≤ n) :
    let η : ℝ := 1 - BootstrapParameters.ell e₀
    let L : ℕ := Nat.floor ((n : ℝ) ^ η)
    let m : ℕ := Nat.floor ((n : ℝ) ^ BootstrapParameters.mu e₀)
    let K : ℕ := L / (8 * m)
    let D : ℕ := Nat.ceil ((n : ℝ) ^ BootstrapParameters.kappa e₀)
    let a : ℝ := 4 / (K : ℝ)
    1 ≤ K ∧ 0 < a ∧
      ∀ e : ℝ, (Exponents.boxError : ℝ) < e → e ≤ e₀ →
        ∀ τ : ℝ,
          (n : ℝ) * (L : ℝ) ^ e + (n : ℝ) * (D : ℝ) +
              (n : ℝ) ^ (3 / 5 : ℝ) + Real.binEntropy τ / a + 1 ≤
            (5 + Real.log 2 / 4) * (n : ℝ) ^ (1 + η * e) := by
  have he₀pos : 0 < e₀ := lt_trans (by norm_num [Exponents.boxError]) he₀
  obtain ⟨hg₀, hg₀half, hℓ, hℓ₁, hκ⟩ :=
    BootstrapParameters.parameter_bounds he₀pos he₀₁
  have hℓg₀ : BootstrapParameters.ell e₀ < BootstrapParameters.g0 e₀ :=
    BootstrapParameters.ell_lt_g0 he₀pos he₀₁
  have hμℓ : BootstrapParameters.mu e₀ < 1 - BootstrapParameters.ell e₀ :=
    sub_lt_sub_left hℓg₀ 1
  have hκμ : BootstrapParameters.kappa e₀ < BootstrapParameters.mu e₀ :=
    BootstrapParameters.kappa_lt_mu he₀pos he₀₁
  let X : ScannerExponents :=
    { ell := BootstrapParameters.ell e₀
      kappa := BootstrapParameters.kappa e₀
      mu := BootstrapParameters.mu e₀
      nu := BootstrapParameters.nu e₀
      e := e₀
      ell_pos := hℓ
      ell_lt_one := hℓ₁
      kappa_pos := hκ
      kappa_lt_mu := hκμ
      mu_lt_one_sub_ell := hμℓ
      nu_pos := div_pos hg₀ (by norm_num)
      e_pos := he₀pos
      e_lt_one := he₀₁
      kappa_le_e :=
        (show BootstrapParameters.kappa e₀ ≤
            (Exponents.boxError : ℝ) / 4 from min_le_right _ _).trans
          ((show (Exponents.boxError : ℝ) / 4 ≤
              (Exponents.boxError : ℝ) by norm_num [Exponents.boxError]).trans he₀.le) }
  have hcost : 1 ≤ X.K n ∧ 0 < X.a 4 n ∧ ∀ τ : ℝ,
      Real.binEntropy τ / X.a 4 n ≤ (Real.log 2 / 4) * (n : ℝ) :=
    bootstrap_binEntropy_cost_bound_of_scaleFactsThreshold_le X hthr
  refine ⟨hcost.1, hcost.2.1, fun e he hee₀ τ ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (by norm_num : 1 ≤ 2).trans ((le_max_left _ _).trans hthr)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hepos : 0 < e := lt_trans (by norm_num [Exponents.boxError]) he
  -- Everything is compared against the improved power `n ^ (1 + (1 - ℓ) e)`.
  change (n : ℝ) * (X.L n : ℝ) ^ e + (n : ℝ) * (X.D n : ℝ) + (n : ℝ) ^ (3 / 5 : ℝ)
      + Real.binEntropy τ / X.a 4 n + 1
      ≤ (5 + Real.log 2 / 4) * (n : ℝ) ^ (1 + (1 - X.ell) * e)
  have hmul : (n : ℝ) ^ (1 + (1 - X.ell) * e)
      = (n : ℝ) * (n : ℝ) ^ ((1 - X.ell) * e) := by
    rw [Real.rpow_add hnpos, Real.rpow_one]
  -- The collar depth `L ≤ n^{1-ℓ}`, so `L^e ≤ n^{(1-ℓ)e}`.
  have hLle : (X.L n : ℝ) ≤ (n : ℝ) ^ (1 - X.ell) := Nat.floor_le (by positivity)
  have hLe : (X.L n : ℝ) ^ e ≤ (n : ℝ) ^ ((1 - X.ell) * e) :=
    calc (X.L n : ℝ) ^ e ≤ ((n : ℝ) ^ (1 - X.ell)) ^ e :=
          Real.rpow_le_rpow (by positivity) hLle hepos.le
      _ = (n : ℝ) ^ ((1 - X.ell) * e) := by rw [← Real.rpow_mul hnpos.le]
  have ht1 : (n : ℝ) * (X.L n : ℝ) ^ e ≤ (n : ℝ) ^ (1 + (1 - X.ell) * e) := by
    rw [hmul]; exact mul_le_mul_of_nonneg_left hLe hnpos.le
  -- The separation exponent `κ < (1 - ℓ) e`, so `n D ≤ 2 n^{1 + (1-ℓ)e}`.
  have hκlt : X.kappa < (1 - X.ell) * e :=
    (BootstrapParameters.comparison_exponents he₀pos he).1
  have hκ1 : (1 : ℝ) ≤ (n : ℝ) ^ X.kappa := Real.one_le_rpow hn1 X.kappa_pos.le
  have hDceil : (X.D n : ℝ) ≤ (n : ℝ) ^ X.kappa + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hDn : (n : ℝ) ^ X.kappa ≤ (n : ℝ) ^ ((1 - X.ell) * e) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hκlt.le
  have hD2 : (X.D n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 - X.ell) * e) :=
    calc (X.D n : ℝ) ≤ (n : ℝ) ^ X.kappa + 1 := hDceil
      _ ≤ 2 * (n : ℝ) ^ X.kappa := by linarith
      _ ≤ 2 * (n : ℝ) ^ ((1 - X.ell) * e) := by linarith
  have ht2 : (n : ℝ) * (X.D n : ℝ) ≤ 2 * (n : ℝ) ^ (1 + (1 - X.ell) * e) := by
    rw [hmul]
    calc (n : ℝ) * (X.D n : ℝ)
        ≤ (n : ℝ) * (2 * (n : ℝ) ^ ((1 - X.ell) * e)) :=
          mul_le_mul_of_nonneg_left hD2 hnpos.le
      _ = 2 * ((n : ℝ) * (n : ℝ) ^ ((1 - X.ell) * e)) := by ring
  -- The improved power dominates `1`, `n` and the typical width `n^{3/5}`.
  have hP1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 + (1 - X.ell) * e) :=
    Real.one_le_rpow hn1 (by linarith)
  have hPn : (n : ℝ) ≤ (n : ℝ) ^ (1 + (1 - X.ell) * e) :=
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (1 + (1 - X.ell) * e) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have ht3 : (n : ℝ) ^ (3 / 5 : ℝ) ≤ (n : ℝ) ^ (1 + (1 - X.ell) * e) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  -- The binary-entropy cost contributes the single `log 2 / 4` coefficient.
  have hlog0 : (0 : ℝ) ≤ Real.log 2 / 4 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have ht4 : Real.binEntropy τ / X.a 4 n
      ≤ (Real.log 2 / 4) * (n : ℝ) ^ (1 + (1 - X.ell) * e) :=
    (hcost.2.2 τ).trans (mul_le_mul_of_nonneg_left hPn hlog0)
  have hdistrib : (5 + Real.log 2 / 4) * (n : ℝ) ^ (1 + (1 - X.ell) * e)
      = 5 * (n : ℝ) ^ (1 + (1 - X.ell) * e)
        + (Real.log 2 / 4) * (n : ℝ) ^ (1 + (1 - X.ell) * e) := by ring
  linarith [ht1, ht2, ht3, ht4, hP1, hdistrib]

/-- The complete numerical comparison budget is bounded at one threshold
depending on the initial exponent, before the current exponent or auxiliary
fraction is selected. The floors, ceiling and band weight are the scales of
`scanner:scales`; the separation exponent is fixed throughout the bootstrap.
Source: `08-scanner.tex`, lines 32–41, 693–703 and 755–787. -/
theorem exists_bootstrap_comparison_budget_bound {e₀ : ℝ}
    (he₀ : (Exponents.boxError : ℝ) < e₀) (he₀₁ : e₀ < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      let η : ℝ := 1 - BootstrapParameters.ell e₀
      let L : ℕ := Nat.floor ((n : ℝ) ^ η)
      let m : ℕ := Nat.floor ((n : ℝ) ^ BootstrapParameters.mu e₀)
      let K : ℕ := L / (8 * m)
      let D : ℕ := Nat.ceil ((n : ℝ) ^ BootstrapParameters.kappa e₀)
      let a : ℝ := 4 / (K : ℝ)
      1 ≤ K ∧ 0 < a ∧
        ∀ e : ℝ, (Exponents.boxError : ℝ) < e → e ≤ e₀ →
          ∀ τ : ℝ,
            (n : ℝ) * (L : ℝ) ^ e + (n : ℝ) * (D : ℝ) +
                (n : ℝ) ^ (3 / 5 : ℝ) + Real.binEntropy τ / a + 1 ≤
              (5 + Real.log 2 / 4) * (n : ℝ) ^ (1 + η * e) :=
  ⟨_, (by norm_num : 1 ≤ 2).trans (le_max_left _ _),
    fun _ => bootstrap_comparison_budget_bound_of_threshold_le he₀ he₀₁⟩

end BootstrapComparisonBudget

end TNLean.PEPS.AreaLaw.Scan
