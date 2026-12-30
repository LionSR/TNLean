/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Defs

/-!
# Words of diagonal matrices

A diagonal periodic tensor represents the sum of the corresponding product states.
-/

@[expose] public section

open Matrix MPTensor

namespace MPSTensor

/-- A word of diagonal matrices evaluates to the diagonal matrix of the products of the
entries. -/
theorem evalWord_diagonal {α : Type*} {D : ℕ} (a : α → Fin D → ℂ) (l : List α) :
    Kraus.evalWord (fun i => diagonal (a i)) l =
      diagonal (fun e => (l.map fun i => a i e).prod) := by
  induction l with
  | nil => simp
  | cons i l ih => simp [ih, diagonal_mul_diagonal]

/-- The trace of a diagonal word is the sum of the coordinate products. -/
theorem mpv_diagonal {α : Type*} {D N : ℕ} (a : α → Fin D → ℂ) (σ : Fin N → α) :
    mpv (fun i ↦ Matrix.diagonal (a i)) σ = ∑ e, ∏ j, a (σ j) e := by
  rw [mpv_eq, coeff_eq, evalWord_diagonal, Matrix.trace_diagonal]
  simp [List.map_ofFn, List.prod_ofFn]

end MPSTensor
