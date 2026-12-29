/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.ProjectorFactorization

/-!
# Linear prefactors and interpolation for Hastings' Lemma 1

We use the same length `ξ = 4ρQ` for the boundary contraction and its
positive square. The constants are `12Q = 3ξ/ρ` and `36Q = 9ξ/ρ`.
For a slower target length `κξ` one can raise each prefactor to the power
`6/κ` by using the zero approximation where it gives a better bound.

Project strengthening of Hastings, arXiv:0705.2024v4, Lemma 1, lines 246–267
and appendix, lines 766–943. See `docs/paper-gaps/hastings07_lemma1_decay_length.tex`.
-/

@[expose] public section

open ManyBody (ChainInteraction IsGapped groundSpace)
open Real
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder

namespace TNLean.MPS.AreaLaw

open Hastings

/-- The physical prefactor is at least one even for a vanishing interaction. -/
theorem one_le_lemmaOneConst (R : ℕ) (J Δ : ℝ) : 1 ≤ lemmaOneConst R J Δ :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_chainScale R (J / Δ))

/-- Linear dependence on the length with a numerical constant. -/
theorem lemmaOneConst_le (R : ℕ) (J Δ : ℝ) :
    lemmaOneConst R J Δ ≤ 3 * lemmaOneLength R J Δ :=
  (le_mul_of_one_le_right (lemmaOneConst_pos R J Δ).le (one_le_rangeStep_cast R)).trans_eq
    (lemmaOneConst_mul_rangeStep R J Δ)

/-- The logarithmic consequence used in the entropy bound. -/
theorem log_lemmaOneConst_le (R : ℕ) (J Δ : ℝ) :
    log (lemmaOneConst R J Δ) ≤ log (6 * lemmaOneLength R J Δ) :=
  log_le_log (lemmaOneConst_pos R J Δ) ((lemmaOneConst_le R J Δ).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (lemmaOneLength_pos R J Δ).le))

/-- Taking the better of a given bound and the trivial error one interpolates
the prefactor as well as the decay rate. -/
theorem factorization_error_interpolate {C ξ κ : ℝ} (hC : 0 ≤ C) (hκ : 6 ≤ κ) (l : ℕ) :
    min 1 (C * exp (-(l / (6 * ξ)))) ≤ C ^ (6 / κ) * exp (-(l / (κ * ξ))) := by
  have hk : 0 < κ := by linarith
  have ht : 6 / κ ≤ 1 := (div_le_one hk).mpr hκ
  rw [show -((l : ℝ) / (κ * ξ)) = (-(l / (6 * ξ))) * (6 / κ) by ring,
    exp_mul, ← mul_rpow hC (exp_pos _).le]
  rcases le_total 1 (C * exp (-(l / (6 * ξ)))) with h | h
  · exact (min_le_left _ _).trans (one_le_rpow h (by positivity))
  · exact (min_le_right _ _).trans (self_le_rpow_of_le_one (by positivity) h ht)

variable {L q R : ℕ} [NeZero q] {J E₀ Δ : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hb : h.HasRangeBudget J) (hΔ : 0 < Δ)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})

include hh hb hΔ hΩ hgap hspan

/-- **Hastings' factorization with explicit error at any slower rate.**
The endpoint `κ = 6` is included. -/
theorem exists_projectorFactorization_pow {κ : ℝ} (hκ : 6 ≤ κ) (c l : ℕ) :
    ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω c l (lemmaOneConst R J Δ ^ (6 / κ) *
        exp (-(l / (κ * lemmaOneLength R J Δ)))) OB OL OR := by
  have he := factorization_error_interpolate (ξ := lemmaOneLength R J Δ)
    (lemmaOneConst_pos R J Δ).le hκ l
  rcases min_le_iff.mp he with hz | he
  · exact ⟨0, 1, 1, (isFactorizationAt_zero_one_one hΩ c l).mono hz⟩
  obtain ⟨OB, OL, OR, hf, -⟩ :=
    exists_isFactorizationAt_lemmaOneConst h hh hb hΔ hΩ hgap hspan c l
  exact ⟨OB, OL, OR, hf.mono he⟩

/-- Interpolation for the positive boundary operator. -/
theorem exists_projectorFactorization_posSemidef_pow {κ : ℝ} (hκ : 6 ≤ κ) (c l : ℕ) :
    ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      OB.PosSemidef ∧ IsFactorizationAt Ω c l ((3 * lemmaOneConst R J Δ) ^ (6 / κ) *
        exp (-(l / (κ * lemmaOneLength R J Δ)))) OB OL OR := by
  have he := factorization_error_interpolate (ξ := lemmaOneLength R J Δ)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (lemmaOneConst_pos R J Δ).le) hκ l
  rcases min_le_iff.mp he with hz | he
  · exact ⟨0, 1, 1, Matrix.PosSemidef.zero, (isFactorizationAt_zero_one_one hΩ c l).mono hz⟩
  obtain ⟨OB, OL, OR, -, hp, hf⟩ :=
    exists_isFactorizationAt_lemmaOneConst h hh hb hΔ hΩ hgap hspan c l
  rw [mul_assoc] at he
  exact ⟨OBᴴ * OB, OL, OR, hp, hf.mono he⟩

/-- **Hastings' Lemma 1 at the endpoint** with constant `3ξ/ρ`. -/
theorem exists_projectorFactorization_endpoint (c l : ℕ) :
    ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω c l (lemmaOneConst R J Δ *
        exp (-(l / (6 * lemmaOneLength R J Δ)))) OB OL OR := by
  obtain ⟨OB, OL, OR, hf, -⟩ :=
    exists_isFactorizationAt_lemmaOneConst h hh hb hΔ hΩ hgap hspan c l
  exact ⟨OB, OL, OR, hf⟩

/-- **Hastings' positive Lemma 1 at the same endpoint** with constant `9ξ/ρ`. -/
theorem exists_projectorFactorization_posSemidef_endpoint (c l : ℕ) :
    ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      OB.PosSemidef ∧ IsFactorizationAt Ω c l (3 * lemmaOneConst R J Δ *
        exp (-(l / (6 * lemmaOneLength R J Δ)))) OB OL OR := by
  simpa only [div_self (by norm_num : (6 : ℝ) ≠ 0), rpow_one] using
    exists_projectorFactorization_posSemidef_pow h hh hb hΔ hΩ hgap hspan (κ := 6) le_rfl c l

end TNLean.MPS.AreaLaw
