/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.List.Rotate
public import QICLean.Algebra.Combinatorics.IndexInduction
public import TNLean.MPS.Tensor.Defs

/-!
# Cyclic invariance of matrix product vectors

The trace of a word product does not change when the word is rotated. Hence the matrix product
vector of a tensor on a closed chain is invariant under every cyclic shift of the configuration.
-/

@[expose] public section

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- Rotating a word does not change the trace of its product. -/
theorem trace_evalWord_rotate (A : MPTensor α (Fin D)) (w : List α) (n : ℕ) :
    Matrix.trace (Kraus.evalWord A (w.rotate n)) = Matrix.trace (Kraus.evalWord A w) := by
  rw [List.rotate_eq_drop_append_take_mod, Kraus.evalWord_append, Matrix.trace_mul_comm,
    ← Kraus.evalWord_append, List.take_append_drop]

/-- The matrix product vector is invariant under a cyclic shift of the configuration. -/
theorem mpv_comp_finRotate (A : MPTensor α (Fin D)) {N : ℕ} (σ : Fin N → α) :
    MPTensor.mpv A (σ ∘ finRotate N) = MPTensor.mpv A σ := by
  cases N with
  | zero => rfl
  | succ n => simp only [MPTensor.mpv, MPTensor.coeff, ofFn_comp_finRotate, trace_evalWord_rotate]

/-- The matrix product vector is invariant under a `p`-fold cyclic shift. -/
theorem mpv_comp_finRotate_pow (A : MPTensor α (Fin D)) {N : ℕ} (p : ℕ) (σ : Fin N → α) :
    MPTensor.mpv A (σ ∘ (finRotate N : Fin N → Fin N)^[p]) = MPTensor.mpv A σ := by
  induction p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ, ← Function.comp_assoc, mpv_comp_finRotate, ih]

end MPSTensor
