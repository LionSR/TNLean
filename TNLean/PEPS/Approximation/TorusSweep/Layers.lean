/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Pass
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-!
# Layers of commuting checks

The gates inherit commutation from their effects. Within a layer,
a selected subfamily can therefore be moved to the front.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

/-- Every inner list is a commuting layer. -/
def Layered (a : ι → E →L[ℂ] E) (L : List (List ι)) : Prop :=
  ∀ l ∈ L, ∀ i ∈ l, ∀ j ∈ l, Commute (a i) (a j)

/-- Effects commute when their scalar coordinates differ by more
than the specified range. -/
def RangeBound (a : ι → E →L[ℂ] E) (f : ι → ℕ) (g : ℕ) : Prop :=
  ∀ i j, f j + g < f i → Commute (a i) (a j)

theorem gate_commute {A B : E →L[ℂ] E} (h : Commute A B) :
    Commute (gate A) (gate B) := by
  have h' : Commute (1 - A) (1 - B) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right h)
  exact (h'.symm.cfcₙ_nnreal NNReal.sqrt).symm.cfcₙ_nnreal NNReal.sqrt

theorem pass_commute (h : ∀ i ∈ l, ∀ j ∈ s, Commute (a i) (a j)) :
    Commute (pass a l) (pass a s) := by
  refine Commute.list_prod_left _ _ fun M hM ↦ ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hM
  refine Commute.list_prod_right _ _ fun N hN ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hN
  exact gate_commute (h i hi j hj)

theorem split_layer (p : ι → Bool) (h : ∀ i ∈ l, ∀ j ∈ l, Commute (a i) (a j)) :
    pass a l = pass a (l.filter p) * pass a (l.filter fun i ↦ !p i) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have ht := ih (fun j hj k hk ↦ h j (List.mem_cons_of_mem _ hj)
      k (List.mem_cons_of_mem _ hk))
    have hc : Commute (gate (a i)) (pass a (l.filter p)) := by
      refine Commute.list_prod_right _ _ fun M hM ↦ ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hM
      exact gate_commute (h _ List.mem_cons_self _ (List.mem_cons_of_mem _
        (List.mem_filter.mp hj).1))
    rw [pass_cons, ht]
    cases hp : p i
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        pass_cons, ← mul_assoc, hc.eq]
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
        pass_cons, mul_assoc]

end TNLean.PEPS.TorusSweep
