/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Exchange
import QICLean.Analysis.TraceNorm.TraceNormAbs

/-!
# Moving one of two gaps to a second copy

The first state need only agree with the reference away from the
two gaps. After the exchange, all the error can be corrected on
one gap of each copy.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

theorem permuted_error (π : Equiv.Perm V) (h : ∀ i, i ∈ A ↔ π i ∈ B) :
    traceNorm (regionState (toEuclideanLin (sitePermOp (α := Fin q) π) x) B -
      regionState (toEuclideanLin (sitePermOp (α := Fin q) π) y) B) =
      traceNorm (regionState x A - regionState y A) := by
  have he (z : EuclideanSpace ℂ (V → Fin q)) :
      toEuclideanLin (sitePermOp (α := Fin q) π) z =
      relabelVector (X := Qudits V q) (X' := Qudits V q) π (fun _ ↦ Equiv.refl _) z :=
    sitePermOp_mulVec_eq_relabelVector (α := Fin q) π z
  rw [he, he, regionState_relabel A B π h, regionState_relabel A B π h, traceNorm_submatrix]

private theorem outside (hd : Disjoint B D) (v : V ⊕ V) :
    v ∈ (B ∪ D)ᶜ.disjSum Finset.univ ↔ replicaSwap B v ∈ (D.disjSum B)ᶜ := by
  rcases v with (i | i)
  · by_cases hi : i ∈ B <;> simp [hi]
  · by_cases hi : i ∈ B
    · simp [hi, Finset.disjoint_left.mp hd hi]
    · simp [hi]

/-- Exact transport of trace error. The region on the second copy
before exchange is the entire system. -/
theorem moved_error (hy : ‖y‖ = 1) (hd : Disjoint B D) :
    traceNorm (regionState (toEuclideanLin (exchange q B) (pairState y y)) (D.disjSum B)ᶜ -
      regionState (toEuclideanLin (exchange q B) (pairState x y)) (D.disjSum B)ᶜ) =
    traceNorm (regionState x (B ∪ D)ᶜ - regionState y (B ∪ D)ᶜ) := by
  rw [traceNorm_sub_comm]
  exact (permuted_error (replicaSwap B) (outside hd)).trans (pair_error hy _ _)

theorem moved_unitary [NeZero q] (hy : ‖y‖ = 1) (hd : Disjoint B D)
    (h : traceNorm (regionState x (B ∪ D)ᶜ - regionState y (B ∪ D)ᶜ) ≤ δ) :
    ∃ R ∈ unitaryGroup (V ⊕ V → Fin q) ℂ,
      R ∈ supportedOperators (Qudits (V ⊕ V) q) (D.disjSum B) ∧
      ‖toEuclideanLin R (toEuclideanLin (exchange q B) (pairState y y)) -
        toEuclideanLin (exchange q B) (pairState x y)‖ ≤ √δ := by
  obtain ⟨R, hu, hs, hr⟩ := correct ((moved_error hy hd).trans_le h)
  rw [compl_compl] at hs
  exact ⟨R, hu, hs, hr⟩

end TNLean.PEPS.TorusSeams
