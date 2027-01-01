/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.IndependentInsertions
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compactness of trace-preserving insertions

The Frobenius norm squared of a trace-preserving insertion matrix is
exactly its input dimension. This lets us pass to a single limiting
family of channels while removing regularization from every region.
-/

@[expose] public section

open ManyBody ManyBody.GlobalMarkov Matrix Filter
open scoped Topology

namespace TNLean.PEPS.TorusCover

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
    [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
    {Ω : EuclideanSpace ℂ (Config X)} {A C : Finset V} {l : List (Piece V)}

open scoped Matrix.Norms.Frobenius in
theorem insertion_norm (i : Piece V)
    {K : Matrix (RegionConfig X i.support) (RegionConfig X i.support) ℂ}
    (h : IsInsertion i.separate K) :
    ‖K‖ ^ 2 = (Fintype.card (RegionConfig X i.S) : ℝ) := by
  have ht := congrArg Matrix.trace h
  rw [restrictLeft, trace_partialTraceRight, trace_submatrix_equiv, trace_one] at ht
  change (Kᴴ * K).trace = (Fintype.card (RegionConfig X i.S) : ℂ) at ht
  rw [Matrix.trace_mul_comm] at ht
  have hn := (frobenius_norm_sq_eq_trace K).trans ht
  rw [← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_natCast] at hn
  exact Complex.ofReal_injective hn

theorem isCompact_insertions (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] :
    IsCompact {K : Insertions X | ∀ i, IsInsertion i.separate (K i)} := by
  apply isCompact_pi_infinite (s := fun i : Piece V ↦ {M | IsInsertion (X := X) i.separate M})
  intro i
  let α := RegionConfig X i.support
  have hc : Continuous (fun K : Matrix α α ℂ ↦ restrictLeft i.separate (Kᴴ * K)) :=
    (partialTraceRightLM.continuous_of_finiteDimensional).comp
      ((continuous_id.matrix_conjTranspose.mul continuous_id).matrix_submatrix _ _)
  open scoped Matrix.Norms.Frobenius in
    refine (isCompact_closedBall (0 : Matrix α α ℂ)
      (Real.sqrt (Fintype.card (RegionConfig X i.S)))).of_isClosed_subset
        (isClosed_eq hc continuous_const) ?_
  intro K hK
  open scoped Matrix.Norms.Frobenius in
    rw [Metric.mem_closedBall, dist_zero_right, ← insertion_norm i hK, Real.sqrt_sq (norm_nonneg _)]

theorem continuous_joint (X : V → Type*) [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] (l : List (Piece V)) :
    Continuous (fun K : Insertions X ↦ joint K l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    have h : Continuous (place (X := X) i.support) :=
      (placeHom (X := X) i.support).toLinearMap.continuous_of_finiteDimensional
    exact (h.comp (continuous_apply i)).mul ih

end TNLean.PEPS.TorusCover
