/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.SeedRank
public import TNLean.PEPS.Approximation.TorusExtension.Partial

/-!
# Cycling a subset of the sites in a tensor power

Write the cyclic trace formula as the actual permutation of
replicas. The sites outside the chosen cut keep their labels.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

open TorusExtension

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {q k : ℕ} [NeZero k] {S A B : Finset V} {u : EuclideanSpace ℂ (V → Fin q)}

/-- Cycle the replica labels on exactly the listed sites. -/
noncomputable def rotate (q k : ℕ) [NeZero k] (S : Finset V) :=
  sitePermOp (α := Fin q) (partialPerm (Equiv.addRight (1 : Fin k)) S)

theorem rotate_unitary (q k : ℕ) [NeZero k] (S : Finset V) :
    rotate q k S ∈ unitaryGroup (Fin k × V → Fin q) ℂ :=
  sitePermOp_mem_unitary _

omit [Fintype V] in
private theorem rotate_coefficient (u : EuclideanSpace ℂ (V → Fin q))
    (S : Finset V) (c : Fin k × V → Fin q) (j : Fin k) :
    let e := cutEquiv (Qudits V q) S
    let a (j : Fin k) := e (fun v ↦ c (j, v))
    cutMatrix S u.ofLp (a (j + 1)).1 (a j).2 =
      u (fun v ↦ c (partialPerm (Equiv.addRight (1 : Fin k)) S (j, v))) := by
  intro e a
  rw [cutMatrix_apply]
  apply congrArg u.ofLp
  funext v
  by_cases hv : v ∈ S
  · rw [cutEquiv_symm_apply_mem _ _ hv, partialPerm_on _ (z := (j, v)) hv]
    rfl
  · rw [cutEquiv_symm_apply_not_mem _ _ hv, partialPerm_off _ (z := (j, v)) hv]
    rfl

/-- The trace of the power of the reduction is the overlap with
one partial replica rotation. No normalization is required. -/
theorem rotation_overlap (k : ℕ) [NeZero k] (S : Finset V)
    (u : EuclideanSpace ℂ (V → Fin q)) :
    ⟪toEuclideanLin (rotate q k S) (copies (Fin k) u), copies (Fin k) u⟫_ℂ =
      cycleOverlap k S u := by
  let e := cutEquiv (Qudits V q) S
  let F := (Equiv.curry (Fin k) V (Fin q)).trans
    ((Equiv.piCongrRight (fun _ : Fin k ↦ e)).trans (Equiv.arrowProdEquivProdArrow _ _ _))
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, cycleOverlap, ← Finset.sum_product']
  refine Fintype.sum_equiv F _ _ fun c ↦ ?_
  let π := partialPerm (Equiv.addRight (1 : Fin k)) S
  change copies (Fin k) u c * star ((sitePermOp π *ᵥ (copies (Fin k) u).ofLp) c) = _
  rw [sitePermOp_mulVec]
  dsimp only
  rw [copies_apply, copies_apply, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change u (fun v ↦ c (j, v)) * _ =
    cutMatrix S u.ofLp (e (fun v ↦ c (j, v))).1 (e (fun v ↦ c (j, v))).2 *
      star (cutMatrix S u.ofLp (e (fun v ↦ c (j + 1, v))).1 (e (fun v ↦ c (j, v))).2)
  rw [cutMatrix_cutEquiv]
  exact congrArg (fun z ↦ u (fun v ↦ c (j, v)) * star z) (rotate_coefficient u S c j).symm

end TNLean.PEPS.TorusPreparation
