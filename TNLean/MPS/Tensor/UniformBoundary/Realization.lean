/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.Tensor.UniformBoundary.Completion
public import TNLean.MPS.Tensor.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Homogeneous open-boundary letters

The duals of the letter shifts on a stable space of word functions give
a tuple of matrices. The initial function and evaluation on the empty
word supply the two ends of the open chain.
-/

@[expose] public section

noncomputable section

open Module Submodule
namespace MPSTensor.UniformBoundary

variable {d K N : ℕ}

/-- Convert the homogeneous linear realization into a matrix product.
The boundary matrix factors through a one-dimensional space. -/
theorem Extends.exists_matrices {f : Series d} (h : Extends f N K) :
    ∃ D ≤ K, ∃ (A : MPSTensor d D) (C : Matrix (Fin D) (Fin D) ℂ),
      C.rank ≤ 1 ∧ ∀ w : List (Fin d), w.length = N →
        (C * Kraus.evalWord A w).trace = f w := by
  obtain ⟨U, hU, hd, hs, g, hg, he⟩ := h
  let b := (finBasis ℂ U).dualBasis
  let E := LinearMap.toMatrixAlgEquiv b
  let B (a : Fin d) : End ℂ U := (readWord [a]).restrict (hs a)
  let A : MPSTensor d (finrank ℂ U) := fun a ↦ E (B a).dualMap
  let e : Dual ℂ U := LinearMap.proj [] ∘ₗ U.subtype
  let c := Dual.eval ℂ U ⟨g, hg⟩
  let F (w) := E.symm (Kraus.evalWord A w)
  have hF (w) (y : U) : (F w e) y = y.val w := by
    induction w generalizing y with
    | nil =>
      have : F [] = 1 := by simp [F]
      rw [this]; rfl
    | cons a w ih =>
      have : F (a :: w) = (B a).dualMap * F w := by
        simp only [F, Kraus.evalWord_cons, map_mul, A, AlgEquiv.symm_apply_apply]
      rw [this, mul_apply_eq_comp, LinearMap.dualMap_apply, ih]
      rfl
  refine ⟨finrank ℂ U, hd, A, E (c.smulRight e), ?_, fun w hw ↦ ?_⟩
  · change (LinearMap.toMatrix b b (c.smulRight e)).rank ≤ 1
    have hM : LinearMap.toMatrix b b (c.smulRight e) =
        Matrix.vecMulVec (b.repr e) (fun i ↦ c (b i)) := by
      ext i j
      simp [LinearMap.toMatrix_apply, Matrix.vecMulVec_apply, mul_comm]
    rw [hM]
    exact Matrix.rank_vecMulVec_le _ _
  · have : E (F w) = Kraus.evalWord A w := E.apply_symm_apply _
    rw [← this, ← map_mul]
    change (LinearMap.toMatrix b b ((c.comp (F w)).smulRight e)).trace = _
    rw [← LinearMap.trace_eq_matrix_trace, LinearMap.trace_smulRight, LinearMap.comp_apply]
    exact (hF w ⟨g, hg⟩).trans (he w hw)

/-- A free boundary of rank at most one suffices, with dimension independent
of both the chain length and the physical alphabet. -/
theorem exists_boundary_of_rows {f : Series d}
    (hc : ∀ x y, f (x ++ y) = f (y ++ x))
    (hr : ∀ i ≤ K ^ 2 + 2 * K, finrank ℂ (rows f i) ≤ K) (N : ℕ) :
    ∃ D ≤ 2 * K ^ 3 + K ^ 2, ∃ (A : MPSTensor d D) (C : Matrix (Fin D) (Fin D) ℂ),
      C.rank ≤ 1 ∧ ∀ w : List (Fin d), w.length = N →
        (C * Kraus.evalWord A w).trace = f w :=
  (exists_extension hc hr N).exists_matrices

end MPSTensor.UniformBoundary
