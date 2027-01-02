/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusInformation.Information
public import QICLean.ManyBody.Sites.Placement.PlaceAlong
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# Comparing a window in two different pure states

Use the same test matrix on both systems. This is equivalent to
full trace norm on the window, and makes restriction to a subwindow
an application of functoriality of placement.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusInformation

open scoped InnerProductSpace

variable {A V W : Type} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  [Fintype W] [DecidableEq W] {q : ℕ} {δ : ℝ} {f : A ↪ V} {g : A ↪ W}
  {Ω : EuclideanSpace ℂ (V → Fin q)} {ψ : EuclideanSpace ℂ (W → Fin q)}

/-- All contraction tests on the labelled region agree up to `δ`. -/
def Matches (f : A ↪ V) (g : A ↪ W) (Ω : EuclideanSpace ℂ (V → Fin q))
    (ψ : EuclideanSpace ℂ (W → Fin q)) (δ : ℝ) : Prop :=
  ∀ M : Matrix (A → Fin q) (A → Fin q) ℂ, ‖M‖ ≤ 1 →
    ‖⟪Ω, toEuclideanLin (placeAlong (X := Qudits V q) f M) Ω⟫_ℂ -
      ⟪ψ, toEuclideanLin (placeAlong (X := Qudits W q) g M) ψ⟫_ℂ‖ ≤ δ

theorem matches_iff :
    Matches f g Ω ψ δ ↔
    let e := windowConfigEquiv (X := Qudits V q) f
    let e' := windowConfigEquiv (X := Qudits W q) g
    traceNorm ((regionState Ω (Finset.univ.map f)).submatrix e e -
      (regionState ψ (Finset.univ.map g)).submatrix e' e') ≤ δ := by
  let e := windowConfigEquiv (X := Qudits V q) f
  let e' := windowConfigEquiv (X := Qudits W q) g
  let Z := (regionState Ω (Finset.univ.map f)).submatrix e e -
    (regionState ψ (Finset.univ.map g)).submatrix e' e'
  have ht (M : Matrix (A → Fin q) (A → Fin q) ℂ) :
      trace (Z * M) = ⟪Ω, toEuclideanLin (placeAlong (X := Qudits V q) f M) Ω⟫_ℂ -
        ⟪ψ, toEuclideanLin (placeAlong (X := Qudits W q) g M) ψ⟫_ℂ := by
    unfold Z
    rw [sub_mul, trace_sub]
    exact congrArg₂ (· - ·) (trace_regionState_submatrix_mul e.symm Ω M)
      (trace_regionState_submatrix_mul e'.symm ψ M)
  change Matches f g Ω ψ δ ↔ traceNorm Z ≤ δ
  constructor
  · intro h
    have hz : Z.IsHermitian := ((regionState_isHermitian _ Ω).submatrix e).sub
      ((regionState_isHermitian _ ψ).submatrix e')
    refine traceNorm_le_of_forall_contraction _ _ fun M hM ↦ ?_
    rw [hz.eq, ht]
    exact h M hM
  · intro h M hM
    rw [← ht]
    exact (norm_trace_mul_le_l2_opNorm_mul_traceNorm Z M).trans
      ((mul_le_of_le_one_left (traceNorm_nonneg _) hM).trans h)

/-- The estimate survives any injective relabelling of a subwindow. -/
theorem Matches.restrict {B : Type} [Fintype B] [DecidableEq B]
    (h : Matches f g Ω ψ δ) (b : B ↪ A) :
    Matches (b.trans f) (b.trans g) Ω ψ δ := by
  intro M hM
  have hm := h (placeAlong (X := Qudits A q) b M)
    ((norm_placeAlong_le _ _).trans hM)
  rw [placeAlong_placeAlong, placeAlong_placeAlong] at hm
  exact hm

end TNLean.PEPS.TorusInformation
