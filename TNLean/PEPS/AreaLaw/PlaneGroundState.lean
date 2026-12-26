/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.Models
public import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Gapped ground states of finite-range Hamiltonians on finite planar domains

The states of the two-dimensional area law: unit vectors spanning the ground space of a gapped
Hamiltonian with bounded terms of range `R` on a finite subset of the integer lattice.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*, Theorem 1.1,
`00-introduction.tex`, lines 11–53, revision
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

open ManyBody (IsGapped groundSpace PlaneInteraction)
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.AreaLaw

/-- The unit gapped ground vectors of the model: those of the Hermitian finite-range
interactions of range `R` on the finite induced domain `Λ`, with terms of norm at most `J`,
whose Hamiltonian has the gap `Δ` above a one-dimensional ground space. Source: area-law
Theorem 1.1, `00-introduction.tex`, lines 11–53. The counterpart on the open square is
`Approximation.IsSquareGroundState`. -/
def IsPlaneGroundState (R : ℕ) (J Δ : ℝ) {Λ : Finset (ℤ × ℤ)} {q : ℕ}
    (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) : Prop :=
  ∃ h : PlaneInteraction Λ q R, (∀ X, (h.term X).IsHermitian) ∧ (∀ X, ‖h.term X‖ ≤ J) ∧
    ∃ E₀ : ℝ, ‖Ω‖ = 1 ∧ IsGapped h.hamiltonian E₀ Δ ∧
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}

end TNLean.PEPS.AreaLaw
