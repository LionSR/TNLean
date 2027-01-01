/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Extraction

/-!
# Two physical copies and an arbitrary spectator

Center an observable on the joint sector, then remove the two
one-copy projections in turn. A large transition forces a visible
residual on just one active copy.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSwap

open ContinuousLinearMap TorusSweep

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

variable {S T : Finset ι} {η : ℝ}

variable {P F O R : E →L[ℂ] E} {u v z w : E} {δ ε ρ α β : ℝ}

variable [Fintype ι]

variable {a' : ι → E →L[ℂ] E} {Q W O' : E →L[ℂ] E}

/-- Project a local insertion off a quiet sector. -/
theorem SectorTests.remove (h : SectorTests a P S T d t η v)
    (hρ : 0 < ρ) (hu : ‖u‖ ≤ 1) (hfix : P u = u) (hO : ‖O‖ ≤ 1)
    (hc : ∀ i ∈ S, Commute O (a i)) :
    ‖⟪O u - P (O u), v⟫_ℂ‖ ≤ elementError t η ρ ∨
      ∃ w, Residual a P v w (residualEnergy d t η ρ) (visibility t η ρ) := by
  have ho := (O.le_opNorm u).trans ((mul_le_of_le_one_left (norm_nonneg _) hO).trans hu)
  have he := h.quiet u hu
  rw [hfix] at he
  apply h.element hρ ((remove_norm h.projection _).trans ho) (remove_zero h.projection _)
  exact h.quiet.remove h.effects ho ((budget_contract h.effects hO hc u).trans
    ((budget_mono h.effects (Finset.subset_univ S) u).trans he))

/-- Two copies of a set of tests, each acting independently on
one physical copy. The projections need not have rank one. -/
structure TestPair (a a' : ι → E →L[ℂ] E) (P Q : E →L[ℂ] E) (S T : Finset ι)
    (d t : ℕ) (η : ℝ) (u v : E) : Prop where
  first : SectorTests a P S T d t η v
  second : SectorTests a' Q S T d t η v
  norm : ‖u‖ ≤ 1
  fixFirst : P u = u
  fixSecond : Q u = u
  separate : ∀ i ∈ S, Commute P (a' i)

/-- A contraction that is physical on the joint sector and
commutes with the left tests on both copies. -/
structure Insertion (a a' : ι → E →L[ℂ] E) (P Q : E →L[ℂ] E) (S : Finset ι)
    (u : E) (O : E →L[ℂ] E) : Prop where
  contract : ‖O‖ ≤ 1
  first : ∀ i ∈ S, Commute O (a i)
  second : ∀ i ∈ S, Commute O (a' i)
  compress : Q (P (O u)) = ⟪u, O u⟫_ℂ • u

/-- The alternative to agreement of the retained marginals. -/
def Witness (a a' : ι → E →L[ℂ] E) (P Q : E →L[ℂ] E) (v : E)
    (d t : ℕ) (η ρ : ℝ) : Prop :=
  (∃ w, Residual a P v w (residualEnergy d t η ρ) (visibility t η ρ)) ∨
  (∃ w, Residual a' Q v w (residualEnergy d t η ρ) (visibility t η ρ))

/-- A transition factors through a scalar unless at least one
physical copy has a visible residual. -/
theorem TestPair.transition (h : TestPair a a' P Q S T d t η u v)
    (hρ : 0 < ρ) (hO : Insertion a a' P Q S u O)
    (hn : ¬ Witness a a' P Q v d t η ρ) :
    ‖⟪O u, v⟫_ℂ - ⟪O u, u⟫_ℂ * ⟪u, v⟫_ℂ‖ ≤ 2 * elementError t η ρ := by
  obtain h₁ | he := h.first.remove hρ h.norm h.fixFirst hO.contract hO.first
  case inr => exact False.elim (hn (Or.inl he))
  have hpo : ‖P * O‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h.first.projection.norm_le).trans hO.contract)
  obtain h₂ | he := h.second.remove hρ h.norm h.fixSecond hpo fun i hi ↦
    (h.separate i hi).mul_left (hO.second i hi)
  case inr => exact False.elim (hn (Or.inr he))
  rw [mul_apply_eq_comp, hO.compress] at h₂
  have hi := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  rwa [← inner_add_left, sub_add_sub_cancel, inner_sub_left, inner_smul_left,
    inner_conj_symm, ← two_mul] at hi

end TNLean.PEPS.TorusSwap
