/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.LemmaOneConstant

/-!
# Uniform exponential projector approximation

A normalized state, a length and a prefactor determine the common input for
the entropy and bond-dimension estimates. Project consequences of the
construction for Hastings, arXiv:0705.2024v4, lines 246–267 and 766–907.
-/

@[expose] public section

open ManyBody (ChainInteraction IsGapped groundSpace)
open Real
open scoped Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.Hastings

/-- Exponential projector approximation at all cuts and all admissible
widths. The length can be independent of the norm of the on-site terms. -/
structure HasProjectorDecay {L q : ℕ} (Ω : EuclideanSpace ℂ (Fin L → Fin q))
    (τ C : ℝ) : Prop where
  unit : ‖Ω‖ = 1
  pos : 0 < τ
  coeff : 1 ≤ C
  factor : ∀ c l : ℕ, c + l ≤ L → ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
    IsFactorizationAt Ω c l (C * exp (-(l / τ))) OB OL OR

namespace HasProjectorDecay

variable {L q R : ℕ} [NeZero q] {J E₀ Δ a v ρ : ℝ}
  (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
  (hb : h.HasRangeBudget J) (hΔ : 0 < Δ)
  {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
  (hgap : IsGapped h.hamiltonian E₀ Δ)
  (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})

include hh hb hΔ hΩ hgap hspan

/-- Decay from an independently verified time cone and an energy budget. -/
theorem of_timeCone (ht : h.HasTimeCone a v ρ) :
    HasProjectorDecay Ω (6 * coneLength ρ (v / Δ)) (coneConst R (J / Δ) a (v / Δ) ρ) := by
  refine ⟨hΩ, mul_pos (by norm_num) (coneLength_pos ht.lower _),
    one_le_coneConst _ _ _ _ ht.lower ht.upper, ?_⟩
  intro c l _
  obtain ⟨OB, OL, OR, hf, -⟩ := exists_isFactorizationAt_timeCone
    h hh hb ht hΔ hΩ hgap hspan c l
  exact ⟨OB, OL, OR, hf⟩

/-- Decay from the range budget alone. -/
theorem of_isGapped :
    HasProjectorDecay Ω (6 * lemmaOneLength R J Δ) (lemmaOneConst R J Δ) :=
  ⟨hΩ, mul_pos (by norm_num) (lemmaOneLength_pos _ _ _), one_le_lemmaOneConst _ _ _,
    fun c l _ ↦ exists_projectorFactorization_endpoint h hh hb hΔ hΩ hgap hspan c l⟩

end HasProjectorDecay
end TNLean.MPS.AreaLaw.Hastings
