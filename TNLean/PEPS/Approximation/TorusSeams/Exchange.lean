/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Product

/-!
# A partial exchange on two identical copies

The exchanged and untouched parts have exactly the original
individual marginals. This includes the two copies of a region as
one joint marginal.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {V : Type} [Fintype V] [DecidableEq V] {q : ℕ}
  {x y : EuclideanSpace ℂ (V → Fin q)} {A B D E S : Finset V} {δ μ : ℝ}

/-- The exchange of the spins in `B` between two copies of the lattice. -/
noncomputable abbrev exchange (q : ℕ) (B : Finset V) :=
  sitePermOp (α := Fin q) (replicaSwap B)

theorem exchange_unitary (q : ℕ) (B : Finset V) :
    exchange q B ∈ unitaryGroup (V ⊕ V → Fin q) ℂ := sitePermOp_mem_unitary _

theorem exchange_support (q : ℕ) (B : Finset V) :
    exchange q B ∈ supportedOperators (Qudits (V ⊕ V) q) (B.disjSum B) := by
  apply sitePermOp_mem_supportedOperators
  rintro (v | v) h
  · exact replicaSwap_inl_of_notMem (mt Finset.inl_mem_disjSum.mpr h)
  · exact replicaSwap_inr_of_notMem (mt Finset.inr_mem_disjSum.mpr h)

/-- On two identical copies one can swap the complementary set instead. -/
theorem exchange_compl (B : Finset V) (y : EuclideanSpace ℂ (V → Fin q)) :
    toEuclideanLin (exchange q B) (pairState y y) =
      toEuclideanLin (exchange q Bᶜ) (pairState y y) := by
  apply WithLp.ofLp_injective 2
  change sitePermOp (replicaSwap B) *ᵥ (pairState y y).ofLp =
    sitePermOp (replicaSwap Bᶜ) *ᵥ (pairState y y).ofLp
  rw [sitePermOp_mulVec, sitePermOp_mulVec]
  funext c
  simp only [pairState, sumSitesProduct, Function.comp_apply, replicaSwap_inl, replicaSwap_inr,
    Finset.mem_compl, ite_not]
  exact mul_comm _ _

theorem exchange_inside (B : Finset V) (y : EuclideanSpace ℂ (V → Fin q)) :
    regionState (toEuclideanLin (exchange q B) (pairState y y)) (B.disjSum B) =
      regionState (pairState y y) (B.disjSum B) := by
  rw [exchange_compl]
  exact regionState_toEuclideanLin_of_mem_supportedOperators
    (disjoint_sum disjoint_compl_left disjoint_compl_left) (exchange_support _ _)
    (mem_unitaryGroup_iff'.mp (exchange_unitary _ _)) _

theorem exchange_outside (h : Disjoint B E) (y : EuclideanSpace ℂ (V → Fin q)) :
    regionState (toEuclideanLin (exchange q B) (pairState y y)) (E.disjSum E) =
      regionState (pairState y y) (E.disjSum E) :=
  regionState_toEuclideanLin_of_mem_supportedOperators (disjoint_sum h h) (exchange_support _ _)
    (mem_unitaryGroup_iff'.mp (exchange_unitary _ _)) _

end TNLean.PEPS.TorusSeams
