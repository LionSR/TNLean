/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusExtension.Copies

/-!
# Splitting off any chosen copy

A factorization is an equality of vectors after relabelling the
sites. Both the entropy calculation and the labelled marginal
calculation use the same identification.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusExtension

open Approximation TorusInformation TorusSeams
open scoped InnerProductSpace

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {q : ℕ} {x : EuclideanSpace ℂ (V → Fin q)} {A B : Finset V}

/-- Separate the spins in copy `i` from all other copies. -/
def separate (i : I) (V : Type) : I × V ≃ V ⊕ ({j // j ≠ i} × V) :=
  (((Equiv.sumCompl (· = i)).symm.prodCongr (Equiv.refl V)).trans
    (Equiv.sumProdDistrib _ _ _)).trans
    ((Equiv.uniqueProd V _).sumCongr (Equiv.refl _))

omit [Fintype V] [DecidableEq V] [Fintype I] in
@[simp] theorem separate_left (i : I) (v : V) :
    separate i V (i, v) = Sum.inl v := by
  simp [separate]

omit [Fintype V] [DecidableEq V] [Fintype I] in
@[simp] theorem separate_right (i : I) (j : {j // j ≠ i}) (v : V) :
    separate i V (j.val, v) = Sum.inr (j, v) := by
  simp [separate, j.property]

omit [Fintype V] [DecidableEq V] in
theorem copies_separate (i : I) (x : EuclideanSpace ℂ (V → Fin q)) :
    relabelVector (X := Qudits (I × V) q) (X' := Qudits (V ⊕ ({j // j ≠ i} × V)) q)
      (separate i V) (fun _ ↦ Equiv.refl _) (copies I x) =
    sumSitesProduct (X := Qudits (V ⊕ ({j // j ≠ i} × V)) q) x (copies {j // j ≠ i} x) := by
  ext c
  let f (j : I) : ℂ := x (fun v ↦ c (separate i V (j, v)))
  change (∏ j, f j) = x (c ∘ Sum.inl) * ∏ j : {j // j ≠ i}, x (fun v ↦ c (.inr (j, v)))
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    Finset.prod_subtype (p := (· ≠ i)) _ (by simp)]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j _ ↦ ?_)
  · exact congrArg x.ofLp (funext fun v ↦ congrArg (fun u ↦ (c u : Fin q)) (separate_left i v))
  · exact congrArg x.ofLp (funext fun v ↦ congrArg (fun u ↦ (c u : Fin q)) (separate_right i j v))

omit [Fintype V] [DecidableEq V] in
theorem separate_across (i : I) (A : Finset V) (v : I × V) :
    v ∈ across I A ↔ separate i V v ∈ A.disjSum (across {j // j ≠ i} A) := by
  rcases v with ⟨j, v⟩
  by_cases h : j = i
  · subst j
    simp
  · rw [separate_right i ⟨j, h⟩]
    simp

end TNLean.PEPS.TorusExtension
