/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Values on integer counts as a sum of geometric sequences

Invert a Vandermonde matrix on `0,...,h`. The number of terms only
depends on the number of possible counts, even for very sharp filters.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Empirical

open Matrix

/-- Moment interpolation on the possible counts of `h` projectors. -/
theorem moments (h : ℕ) (f : ℕ → ℂ) :
    ∃ c : Fin (h + 1) → ℂ, ∀ k ≤ h, f k = ∑ j, c j * (j.val : ℂ) ^ k := by
  let A := vandermonde (fun j : Fin (h + 1) ↦ (j.val : ℂ))
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr
    (det_vandermonde_ne_zero_iff.mpr fun i j e ↦ Fin.ext (Nat.cast_injective e))
  let y : Fin (h + 1) → ℂ := fun j ↦ f j.val
  refine ⟨y ᵥ* A⁻¹, fun k hk ↦ ?_⟩
  have e : y ᵥ* A⁻¹ ᵥ* A = y := by rw [vecMul_vecMul, nonsing_inv_mul _ ha, vecMul_one]
  exact (congrFun e ⟨k, Nat.lt_succ_of_le hk⟩).symm

end TNLean.PEPS.Approximation.Empirical
