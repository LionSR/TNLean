/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Comparison
public import QICLean.ManyBody.Entropy.SumSitesProduct
import QICLean.Analysis.TraceNorm.KroneckerTraceNorm
import QICLean.Analysis.TraceNorm.TraceNormAbs
import TNLean.Algebra.KroneckerDifference
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# A second copy, keeping the spins individually accessible

The same extra state on both sides leaves trace error unchanged.
Duplicating both the state and the regions doubles mutual information.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

open scoped ComplexOrder Kronecker

/-- QICLean's product on a disjoint sum, with a common spin alphabet. -/
noncomputable abbrev pairState (x y : EuclideanSpace ℂ (V → Fin q)) :=
  sumSitesProduct (X := Qudits (V ⊕ V) q) x y

theorem pair_norm (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖pairState x y‖ = 1 :=
  (norm_sumSitesProduct _ _).trans (by rw [hx, hy, one_mul])

theorem unitary_norm {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (h : U ∈ unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) : ‖toEuclideanLin U v‖ = ‖v‖ :=
  norm_toEuclideanLin_of_conjTranspose_mul_self (mem_unitaryGroup_iff'.mp h) v

theorem pair_error {z : EuclideanSpace ℂ (V → Fin q)} (hz : ‖z‖ = 1) (A B : Finset V) :
    traceNorm (regionState (pairState x z) (A.disjSum B) -
      regionState (pairState y z) (A.disjSum B)) =
    traceNorm (regionState x A - regionState y A) := by
  unfold pairState
  rw [regionState_sumSitesProduct, regionState_sumSitesProduct, traceNorm_submatrix,
    ← Matrix.sub_kronecker, traceNorm_kronecker,
    traceNorm_eq_re_trace_of_posSemidef (regionState_posSemidef _ z),
    trace_regionState_eq_one hz, Complex.one_re, mul_one]

omit [Fintype V] in
theorem union_both (A B : Finset V) :
    A.disjSum A ∪ B.disjSum B = (A ∪ B).disjSum (A ∪ B) := by
  ext (i | i) <;> simp

omit [Fintype V] [DecidableEq V] in
theorem disjoint_sum {F : Finset V} (h : Disjoint A B) (h' : Disjoint E F) :
    Disjoint (A.disjSum E) (B.disjSum F) := by
  rw [Finset.disjoint_left] at *
  rintro (i | i) <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum]
  · exact fun hi ↦ h hi
  · exact fun hi ↦ h' hi

/-- Both regions consist of one part in each replica. -/
theorem pair_information (hy : ‖y‖ = 1) (B E : Finset V) :
    regionMutualInformation (pairState y y) (B.disjSum B) (E.disjSum E) =
      2 * regionMutualInformation y B E := by
  have h := regionEntropy_sumSitesProduct (X := Qudits (V ⊕ V) q) hy hy
  unfold regionMutualInformation pairState
  rw [union_both, h, h, h]
  ring

end TNLean.PEPS.TorusSeams
