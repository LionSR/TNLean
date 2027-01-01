/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.Grid
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing independent copies of a patch

An injection labels active sites by a tile and a point inside it.
The remaining sites are individual filler spins. The same finite
sum identity separates both virtual contractions and physical
matrix elements.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

/-- Disjoint copies of a common shape `P` indexed by `T` inside `V`. -/
abbrev Layout (V T P : Type) := (T × P) ↪ V

namespace Layout

variable {V T P A R : Type} (e : Layout V T P)

abbrev Filler := {v : V // v ∉ Set.range e}

noncomputable instance (priority := high) [Fintype V] : Fintype e.Filler :=
  Fintype.ofInjective Subtype.val Subtype.val_injective

/-- Restrict a configuration to a copy. -/
def atTile (t : T) (u : V → A) (p : P) : A := u (e (t, p))

open Classical in
noncomputable def places : (T × P) ⊕ e.Filler ≃ V :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

noncomputable def split (A : Type) : (V → A) ≃ (T → P → A) × (e.Filler → A) :=
  (Equiv.arrowCongr e.places.symm (Equiv.refl _)).trans <|
    (Equiv.sumArrowEquivProdArrow _ _ _).trans <|
      Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)

@[simp]
theorem split_apply (u : V → A) :
    e.split A u = (fun t ↦ e.atTile t u, fun v ↦ u v.val) := rfl

variable [Fintype V] [Fintype T] [Fintype P]

theorem product [CommMonoid R] (f : V → R) :
    ∏ v, f v = (∏ t, ∏ p, f (e (t, p))) * ∏ v : e.Filler, f v.val := by
  rw [← Equiv.prod_comp e.places, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

variable [DecidableEq V] [DecidableEq P] [Fintype A] [CommSemiring R]

/-- Sum once per independent patch configuration and once per filler.
No independence is required between points of the same patch. -/
theorem sum_products (f : T → (P → A) → R) (h : e.Filler → A → R) :
    (∑ u : V → A, (∏ t, f t (e.atTile t u)) * ∏ v : e.Filler, h v (u v.val)) =
      (∏ t, ∑ z, f t z) * ∏ v, ∑ s, h v s := by
  classical
  rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (e.split A) _ _ fun _ ↦ rfl

end Layout

end TNLean.PEPS.Approximation.Periodic
