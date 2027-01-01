/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSwap.Transition

/-!
# From a transition to agreement on observables

An involutive swap relates a transition to the complex conjugate
transition for the reflected adjoint observable. Both transitions
factor through the same real, nonzero scalar.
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

/-- The error on all retained observables, with overlap lower bound `α`. -/
noncomputable def swapError (t : ℕ) (η ρ α : ℝ) := 4 * elementError t η ρ / α

private theorem flip_inner (hs : IsSelfAdjoint W) (x y : E) :
    ⟪W x, y⟫_ℂ = ⟪x, W y⟫_ℂ := hs.isSymmetric x y

theorem reflected_transition (hs : IsSelfAdjoint W) (hi : W * W = 1)
    (u : E) (O : E →L[ℂ] E) :
    ⟪W u, (W * adjoint O * W) u⟫_ℂ = ⟪O u, W u⟫_ℂ := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, flip_inner hs, ← mul_apply_eq_comp,
    hi]
  exact adjoint_inner_right O u (W u)

theorem reflected_value (hs : IsSelfAdjoint W) (u : E) (O : E →L[ℂ] E) :
    ⟪u, (W * adjoint O * W) u⟫_ℂ = ⟪O (W u), W u⟫_ℂ := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← flip_inner hs, adjoint_inner_right]

/-- **Swap estimate.** The tests may act on just one copy at a time.
No gap on the intermediate system is required. -/
theorem TestPair.reflect (h : TestPair a a' P Q S T d t η u (W u))
    (hs : IsSelfAdjoint W) (hi : W * W = 1)
    (hα : 0 < α) (hz : α ≤ ‖⟪u, W u⟫_ℂ‖) (hρ : 0 < ρ)
    (hO : Insertion a a' P Q S u O)
    (hO' : Insertion a a' P Q S u (W * adjoint O * W))
    (hn : ¬ Witness a a' P Q (W u) d t η ρ) :
    ‖⟪u, O u⟫_ℂ - ⟪W u, O (W u)⟫_ℂ‖ ≤ swapError t η ρ α := by
  have hx := h.transition hρ hO hn
  have hy := h.transition hρ hO' hn
  rw [← RCLike.norm_conj (K := ℂ), map_sub, map_mul, inner_conj_symm,
    inner_conj_symm, inner_conj_symm, flip_inner hs u u, reflected_transition hs hi,
    reflected_value hs] at hy
  have he := (norm_sub_le _ _).trans (add_le_add hy hx)
  rw [sub_sub_sub_cancel_left, ← sub_mul, norm_mul] at he
  unfold swapError
  rw [le_div_iff₀ hα, ← RCLike.norm_conj (K := ℂ) (_ - _), map_sub,
    inner_conj_symm, inner_conj_symm]
  exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans (he.trans_eq (by ring))

end TNLean.PEPS.TorusSwap
