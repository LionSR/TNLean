/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Kronecker products of differences

The Kronecker product is additive in each factor. Mathlib states this for sums; here are the two
cases of a difference.
-/

@[expose] public section

open scoped Kronecker

namespace Matrix

variable {R l m n p : Type*} [NonUnitalNonAssocRing R]

/-- The Kronecker product of a difference in the first factor. -/
theorem sub_kronecker (A B : Matrix l m R) (C : Matrix n p R) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext
  simp [sub_mul]

/-- The Kronecker product of a difference in the second factor. -/
theorem kronecker_sub (A : Matrix l m R) (B C : Matrix n p R) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext
  simp [mul_sub]

end Matrix
