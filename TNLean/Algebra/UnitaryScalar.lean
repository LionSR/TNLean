/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.Complex.Basic

/-!
# Unit complex numbers are unitary
-/

@[expose] public section

namespace Complex

/-- A complex number of norm one is unitary. -/
theorem mem_unitary_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z ∈ unitary ℂ := by
  rw [Unitary.mem_iff_self_mul_star, RCLike.star_def, Complex.mul_conj', hz]
  simp

end Complex
