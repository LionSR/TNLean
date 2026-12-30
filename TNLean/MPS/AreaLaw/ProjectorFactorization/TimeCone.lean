/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.ChainScale
public import TNLean.MPS.AreaLaw.ProjectorFactorization.MomentDecay

/-!
# Independent choices of propagation rate and interaction strength

Project estimates for the setting of Hastings, arXiv:0705.2024v4, lines 96–112.
Energy bounds enter the cost of the Gaussian filters. Only the time cone
enters the length. The cut and site estimates give two choices directly.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open TNLean.MPS.AreaLaw

namespace ManyBody.ChainInteraction

variable {L q R : ℕ} {a v ρ J b : ℝ} {h : ChainInteraction L q R}

/-- A uniform localization estimate with spatial length `ρ`, time rate `v`
and prefactor `a` per interval. -/
structure HasTimeCone (h : ChainInteraction L q R) (a v ρ : ℝ) : Prop where
  coeff : 0 ≤ a
  rate : 0 ≤ v
  lower : 1 ≤ ρ
  upper : ρ ≤ rangeStep R
  localize : ∀ {S : Finset (Fin L)} {A : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ},
    A ∈ supportedOperators (fun _ ↦ Fin q) S → ∀ {m : ℕ}, intervalCount S ≤ m → ∀ ℓ t : ℝ,
      ‖heisenbergEvolution h.hamiltonian t A -
          regionExpectation (graphNeighborhood (SimpleGraph.pathGraph L) S ⌊ℓ⌋₊)
            (heisenbergEvolution h.hamiltonian t A)‖ ≤
        a * (m : ℝ) * ‖A‖ * Real.exp (v * |t| - ℓ / ρ)

/-- The cone from the range budget. -/
theorem HasRangeBudget.timeCone (hh : ∀ X, (h.term X).IsHermitian) (hb : h.HasRangeBudget J) :
    h.HasTimeCone 3 (chainTimeRate R J) (rangeStep R) :=
  ⟨by norm_num, chainTimeRate_nonneg _ _, one_le_rangeStep_cast _, le_rfl,
    fun {_ _} hA {_} hn ↦ HasRangeBudget.norm_sub_regionExpectation_le hh hb hA hn⟩

/-- Cut strength can be chosen independently of the bound on the endpoint
weights. In particular the time rate vanishes when only fields remain. -/
theorem HasCutBound.timeCone (hh : ∀ X, (h.term X).IsHermitian) (hb : h.HasCutBound b)
    (hρ : 1 ≤ ρ) (hr : ρ ≤ rangeStep R) :
    h.HasTimeCone 3 (2 * b * Real.exp ((rangeStep R : ℝ) / ρ)) ρ := by
  have := hb.nonneg
  have hp : 0 < ρ := zero_lt_one.trans_le hρ
  refine ⟨by norm_num, by positivity, hρ, hr, ?_⟩
  intro S A hA m hm ℓ t
  have hl := HasCutBound.norm_sub_regionExpectation_exp hh hb hA (inv_nonneg.mpr hp.le) ℓ t
  rw [← div_eq_inv_mul, ← div_eq_inv_mul] at hl
  exact hl.trans (by gcongr)

/-- The cone from the moment at any admissible spatial scale. -/
theorem HasSiteMoment.timeCone (hh : ∀ X, (h.term X).IsHermitian)
    (hm : h.HasSiteMoment ρ⁻¹ b) (hρ : 1 ≤ ρ) (hr : ρ ≤ rangeStep R) :
    h.HasTimeCone (4 * (ρ + 1)) (2 * b) ρ := by
  have := hm.nonneg
  have hp : 0 < ρ := zero_lt_one.trans_le hρ
  exact ⟨by positivity, by positivity, hρ, hr,
    fun {_ _} hA {_} hn ↦ HasSiteMoment.norm_sub_regionExpectation_le hh hm hp hA hn⟩

/-- Energy rescaling changes only the time coefficient. -/
theorem HasTimeCone.div (ht : h.HasTimeCone a v ρ) {Δ : ℝ} (hΔ : 0 < Δ) :
    (Δ⁻¹ • h).HasTimeCone a (v / Δ) ρ := by
  refine ⟨ht.coeff, div_nonneg ht.rate hΔ.le, ht.lower, ht.upper, ?_⟩
  intro S A hA m hm ℓ t
  have hl := ht.localize hA hm ℓ (Δ⁻¹ * t)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ), ← mul_assoc v, ← div_eq_mul_inv] at hl
  have he : (Δ⁻¹ • h).hamiltonian = ((Δ⁻¹ : ℝ) : ℂ) • h.hamiltonian := by
    rw [LocalInteraction.hamiltonian_smul]
    exact (Complex.coe_smul _ _).symm
  rw [he, heisenbergEvolution_smul]
  exact hl

end ManyBody.ChainInteraction
