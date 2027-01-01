/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Projection

/-!
# How the reverse comparison removes the energy shift

The forward inequality contains an unknown difference of two
energy densities. The reverse product bounds its dangerous sign
by an explicit error, with no reverse gap assumption.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

variable [Fintype ι]

variable {S T : Finset ι} {η : ℝ}

variable {z : E} {P : E →L[ℂ] E} {ε δ γ β r : ℝ}

variable {F κ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [Fintype κ] {a' : κ → F →L[ℂ] F} {u v w : F} {S' : Finset κ}
    {α κ₀ e : ℝ}

/-- A Rayleigh quotient lower bound against a shifted energy gives
the missing sign of the shift. Here `κ₀` is the volume ratio. -/
theorem Bridge.no_drop (h : Bridge a S x y z ε δ) (hx : ‖x‖ ≤ 1)
    (hr : 0 < r) (hz : r + 2 * δ ≤ ‖⟪x, y⟫_ℂ‖)
    (hn : 0 ≤ ε) (hk : 0 < κ₀)
    (hl : ∀ v, (-e / κ₀ - α) * ‖v‖ ^ 2 ≤ budget a Finset.univ v) :
    -e ≤ κ₀ * (α + ε / r ^ 2) := by
  have he := h.variational hx hr hz hn hl
  rw [mul_comm, ← div_le_iff₀ hk]
  linarith

omit [CompleteSpace E] in
/-- Use the reverse lower bound in a forward estimate. The two
families can act on unrelated Hilbert spaces with spectators. -/
theorem Bridge.controls (h : Bridge a' S' u v w ε δ) (hu : ‖u‖ ≤ 1)
    (hr : 0 < r) (hz : r + 2 * δ ≤ ‖⟪u, v⟫_ℂ‖)
    (hn : 0 ≤ ε) (hk : 0 < κ₀) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hrv : ∀ v, (-e / κ₀ - α) * ‖v‖ ^ 2 ≤ budget a' Finset.univ v)
    (hfw : ∀ v, γ * ‖v - P v‖ ^ 2 ≤ budget a Finset.univ v + (β - e) * ‖v‖ ^ 2) :
    Controls a P γ (β + κ₀ * (α + ε / r ^ 2)) := by
  have he := h.no_drop hu hr hz hn hk hrv
  intro v hv
  refine (hfw v).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (by linarith :
    β - e ≤ β + κ₀ * (α + ε / r ^ 2)) (sq_nonneg _)).trans ?_
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hv)

end TNLean.PEPS.TorusSweep
