/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Pair
import QICLean.ManyBody.Sites.RegionIndependence

/-!
# From vector estimates to local test estimates

If the vector error is small, keep the first vector and use the
second only to estimate tests crossing the first seam. The second
copy can serve as a purifying register.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

open Function

private theorem compare_inner {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℂ) (hK : ‖K‖ ≤ 1) {x y : EuclideanSpace ℂ ι}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x - y‖ ≤ δ) :
    ‖⟪x, toEuclideanLin K x⟫_ℂ - ⟪y, toEuclideanLin K y⟫_ℂ‖ ≤ 2 * δ := by
  have he := norm_inner_toEuclideanLin_sub_le K x y
  rw [hx, hy, one_add_one_eq_two, mul_comm _ (2 : ℝ)] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) hK).trans h) zero_le_two)

/-- Any fixed labelled window inherits the vector estimate. -/
theorem matches_of_close {T : Type} [Fintype T] [DecidableEq T]
    (f : T ↪ V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : ‖x - y‖ ≤ δ) :
    Matches f f x y (2 * δ) := by
  intro M hM
  exact compare_inner _ ((norm_placeAlong_le (X := Qudits V q) f M).trans hM) hx hy h

end TNLean.PEPS.TorusSeams
