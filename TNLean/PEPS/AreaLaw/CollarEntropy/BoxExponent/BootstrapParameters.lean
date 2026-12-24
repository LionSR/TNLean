/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Collar.Scales.Exponents
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import TNLean.PEPS.AreaLaw.Collar.Defs

/-!
# Fixed parameters for improvement of the safe-box exponent

For an initial exponent `0 < e₀ < 1`, the parameters used to improve the safe-box
entropy estimate are fixed throughout the iteration. The two density-error
exponents lie strictly below `-0.24 g₀`; addition of the energy-prefactor exponent
leaves both energy-error exponents strictly below `-ν / 2`. The remaining comparison
terms have exponents below the improved entropy exponent.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24,
  2026, proof of Proposition `prop:small-box`, `scanner:bootstrap-parameters` and
  `scanner:bootstrap-energy`, `08-scanner.tex`, lines 693–787.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

The proofs are independent formalizations of the manuscript's scalar calculations;
no upstream Lean proof text is reused.

## The fixed bootstrap scanner exponents

The scanner scales use exactly the manuscript's fixed bootstrap parameters.
The auxiliary entropy-exponent field is set to mu, so this construction does
not identify that field with the changing entropy exponent in the bootstrap.
Only the rounded collar, window, separation, band count and parameter interval
are used. No final-stage scanner tuple or marginal-moment margin is used.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 693--703, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

section

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan.BootstrapParameters

/-- The fixed gap `g₀ = (1 - e₀) / 2` from `scanner:bootstrap-parameters`. -/
def g0 (e0 : ℝ) : ℝ := (1 - e0) / 2

/-- The fixed scanner exponent `μ = 1 - g₀` from `scanner:bootstrap-parameters`. -/
def mu (e0 : ℝ) : ℝ := 1 - g0 e0

/-- The fixed error exponent `ν = g₀ / 1000` from `scanner:bootstrap-parameters`. -/
def nu (e0 : ℝ) : ℝ := g0 e0 / 1000

/-- The fixed improvement fraction `ℓ = ν / 100` from
`scanner:bootstrap-parameters`. -/
def ell (e0 : ℝ) : ℝ := nu e0 / 100

/-- The fixed separation exponent `κ = min(ℓ, e_* / 4)` from
`scanner:bootstrap-parameters`, using the manuscript's final box exponent. -/
def kappa (e0 : ℝ) : ℝ := min (ell e0) ((Exponents.boxError : ℝ) / 4)

/-- The fixed gap and improvement fraction lie in their required intervals, and the
separation exponent is positive. Source: `scanner:bootstrap-parameters`. -/
theorem parameter_bounds {e0 : ℝ} (h0 : 0 < e0) (h1 : e0 < 1) :
    0 < g0 e0 ∧ g0 e0 < 1 / 2 ∧ 0 < ell e0 ∧ ell e0 < 1 ∧ 0 < kappa e0 := by
  norm_num [g0, ell, nu, kappa, Exponents.boxError, lt_min_iff]
  exact ⟨h1, by linarith, h1, by linarith, h1⟩

/-- The improvement fraction lies below the fixed gap, `ℓ < g₀`.
Source: `scanner:bootstrap-parameters`. -/
theorem ell_lt_g0 {e0 : ℝ} (h0 : 0 < e0) (h1 : e0 < 1) : ell e0 < g0 e0 := by
  obtain ⟨hg₀, -⟩ := parameter_bounds h0 h1
  exact (div_lt_self (div_pos hg₀ (by norm_num : (0 : ℝ) < 1000))
    (by norm_num : (1 : ℝ) < 100)).trans
    (div_lt_self hg₀ (by norm_num : (1 : ℝ) < 1000))

/-- The separation exponent lies below the window exponent, `κ < μ`.
Source: `scanner:bootstrap-parameters`. -/
theorem kappa_lt_mu {e0 : ℝ} (h0 : 0 < e0) (h1 : e0 < 1) : kappa e0 < mu e0 := by
  obtain ⟨-, hg₀half, -⟩ := parameter_bounds h0 h1
  linarith [ell_lt_g0 h0 h1, show kappa e0 ≤ ell e0 from min_le_left _ _,
    show mu e0 = 1 - g0 e0 from rfl]

/-- The two density-error exponents have a strict margin below `-0.24 g₀`, uniformly
for every current entropy exponent `e ≤ e₀`.
Source: proof of `prop:small-box`, `08-scanner.tex`, lines 737–744. -/
theorem density_exponents {e0 e : ℝ} (h1 : e0 < 1) (he : e ≤ e0) :
    e0 - mu e0 + nu e0 = -(999 / 1000 : ℝ) * g0 e0 ∧
    -(g0 e0 - ell e0) / 4 + nu e0 = -(99599 / 400000 : ℝ) * g0 e0 ∧
    e - mu e0 + nu e0 < -(6 / 25 : ℝ) * g0 e0 ∧
    -(g0 e0 - ell e0) / 4 + nu e0 < -(6 / 25 : ℝ) * g0 e0 := by
  dsimp [mu, nu, ell, g0]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The energy prefactor has exponent at most `0.00003 g₀`. Both its products with
the error `n ^ (-ν)` and the eighth root of the density error have exponents
strictly below `-ν / 2`.
Source: proof of `scanner:bootstrap-energy`, `08-scanner.tex`, lines 744–752. -/
theorem energy_exponents {e0 : ℝ} (h1 : e0 < 1) :
    ell e0 + 2 * kappa e0 ≤ (3 / 100000 : ℝ) * g0 e0 ∧
    ell e0 + 2 * kappa e0 - nu e0 < -nu e0 / 2 ∧
    ell e0 + 2 * kappa e0 - (3 / 100 : ℝ) * g0 e0 < -nu e0 / 2 := by
  have hk : kappa e0 ≤ ell e0 := min_le_left _ _
  dsimp [ell, nu, g0] at hk ⊢
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The separation term is dominated by the improved entropy exponent, and the
entropy-continuity term has exponent strictly below one.
Source: proof of `prop:small-box`, `08-scanner.tex`, lines 772–779. -/
theorem comparison_exponents {e0 e : ℝ} (h0 : 0 < e0)
    (he : (Exponents.boxError : ℝ) < e) :
    kappa e0 < (1 - ell e0) * e ∧ g0 e0 - ell e0 - nu e0 / 4 < 1 := by
  constructor
  · have hk : kappa e0 ≤ (Exponents.boxError : ℝ) / 4 := min_le_right _ _
    norm_num [ell, nu, g0, Exponents.boxError] at he hk ⊢
    linarith [mul_pos h0 (by linarith : 0 < e)]
  · dsimp [g0, ell, nu]
    linarith

end TNLean.PEPS.AreaLaw.Scan.BootstrapParameters
end

end

section

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan.BootstrapParameters

/-- The original fixed bootstrap scales as scanner exponents. The field `e`
is mu and serves only to satisfy the numerical exponent structure; it is not
the current entropy exponent. Source: `08-scanner.tex`, lines 693--703. -/
def scannerExponents (e₀ : ℝ) (he₀ : 0 < e₀) (he₀₁ : e₀ < 1) : ScannerExponents :=
  { ell := ell e₀
    kappa := kappa e₀
    mu := mu e₀
    nu := nu e₀
    e := mu e₀
    ell_pos := by
      obtain ⟨_, _, hℓ, _, _⟩ := parameter_bounds he₀ he₀₁
      exact hℓ
    ell_lt_one := by
      obtain ⟨_, _, _, hℓ₁, _⟩ := parameter_bounds he₀ he₀₁
      exact hℓ₁
    kappa_pos := by
      obtain ⟨_, _, _, _, hκ⟩ := parameter_bounds he₀ he₀₁
      exact hκ
    kappa_lt_mu := kappa_lt_mu he₀ he₀₁
    mu_lt_one_sub_ell := sub_lt_sub_left (ell_lt_g0 he₀ he₀₁) 1
    nu_pos := by
      obtain ⟨hg₀, _, _, _, _⟩ := parameter_bounds he₀ he₀₁
      exact div_pos hg₀ (by norm_num)
    e_pos := by
      obtain ⟨_, hg₀half, _, _, _⟩ := parameter_bounds he₀ he₀₁
      change 0 < 1 - g0 e₀
      linarith
    e_lt_one := by
      obtain ⟨hg₀, _, _, _, _⟩ := parameter_bounds he₀ he₀₁
      exact sub_lt_self 1 hg₀
    kappa_le_e := (kappa_lt_mu he₀ he₀₁).le }

end TNLean.PEPS.AreaLaw.Scan.BootstrapParameters
end

end
