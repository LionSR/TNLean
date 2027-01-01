/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Residuals

/-!
# One pure column from a mixed operator approximation

Act on the rows of the approximating matrix by a fixed sequence
of filters, then keep a single ordinary column. Three scalar
inequalities control, respectively, spectral motion, loss on the
reference state and leakage relative to the surviving mass.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.Approximation.Empirical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ σ : Matrix ι ι ℂ}
  {L : List (Matrix ι ι ℂ)} {H b r V : ℝ} {d : ℕ}

/-- All residuals refer to the very same column of the filtered
approximation. The input `σ` can be non-Hermitian. -/
theorem Tests.extract (h : Tests L b) (hρ : ρ.PosSemidef) (hu : ρ.trace = 1)
    (hH : 0 < H) (he : vonNeumannEntropy ρ hρ.isHermitian ≤ H)
    (hσ : traceNorm (σ - ρ) ≤ 1 / 8) (hv : ∀ A ∈ L, (A ^ 2 * ρ).trace.re ≤ V)
    (hs : L.length * (d * (2 * b)) ≤ r) (hd : L.length * √(d * V) ≤ 1 / 8)
    (ht : 16 * L.length * Real.exp (4 * H) * Real.exp (d * -(r ^ 2)) ^ 2 ≤ r ^ 2) :
    ∃ z, let v := column (batch L d * σ) z
         v ≠ 0 ∧ ∀ A ∈ L, ‖toEuclideanLin A v‖ ≤ 3 * r * ‖v‖ := by
  have hr : 0 ≤ r := le_trans (by have := h.nonneg; positivity) hs
  have hw := h.weight hρ hu hH he hσ hv hd
  have hm : 0 < frobeniusNormSq (batch L d * σ) :=
    pos_of_mul_pos_right (one_pos.trans_le hw) (by positivity)
  have hsum := h.residual_sum hs (input_bound hρ hu hσ) hw ht
  obtain ⟨z, hz, hz'⟩ := exists_column (fun j ↦ tail (L.get j) (r + r)) hm hr hsum
  refine ⟨z, hz, fun A hA ↦ action_of_tail (h.hermitian A hA) (h.norm A hA) hr ?_⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hA
  exact hz' j

end TNLean.PEPS.Approximation.Empirical
