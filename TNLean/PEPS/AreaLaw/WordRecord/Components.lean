/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.Placement
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Connected components of configurations with column words

Suppose every move preserves the reduced words and configurations with
the same unreduced words communicate. If every single cancellation can
be realized from some such configuration, the reduced words distinguish
the components. Indeed a configuration of minimum total word length in
its component admits no cancellation.

For weighted move equations this gives one free coefficient per realized
tuple of reduced words. See §6 of `docs/new-results/word-record-area-law.md`.
-/

@[expose] public section

open Finset FreeGroup

namespace WordRecord

variable {X I α β : Type*} {G : SimpleGraph X}

/-- To connect a fibre of the unreduced words, it suffices to cover it by
placements of a fixed particle order whose vertical moves are edges of `G`. -/
theorem reachable_of_raw_eq_of_placements {R : ℕ} (raw : X → β)
    (hplace : ∀ x, ∃ (P : Type*) (_ : Finite P) (E : P → P → Prop)
      (f : SimpleGraph.Hom (Placement.moves E R) G), ∀ y, raw y = raw x → y ∈ Set.range f)
    (x y : X) (h : raw x = raw y) : G.Reachable x y := by
  obtain ⟨P, _, E, f, hcover⟩ := hplace x
  obtain ⟨a, ha⟩ := hcover x rfl
  obtain ⟨b, hb⟩ := hcover y h.symm
  rw [← ha, ← hb]
  exact (Placement.preconnected_moves E R a b).map f

private theorem eq_of_reachable (f : X → β) (h : ∀ x y, G.Adj x y → f x = f y)
    {x y : X} (hxy : G.Reachable x y) : f x = f y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
  induction hxy with
  | refl => rfl
  | tail _ huv ih => exact ih.trans (h _ _ huv)

/-- Reduce each column independently by cancelling consecutive inverse pairs. -/
def reduced [DecidableEq α] (raw : X → I → List (α × Bool)) (x : X) : I → List (α × Bool) :=
  reduce ∘ raw x

/-- The reduced columns classify the connected components. The deletion
hypothesis asks for a move sequence from just one representative of each
realized tuple for each possible single cancellation. -/
theorem reachable_iff_reduced_eq [Finite I] [DecidableEq α] (raw : X → I → List (α × Bool))
    (hmove : ∀ x y, G.Adj x y → reduced raw x = reduced raw y)
    (hfiber : ∀ x y, raw x = raw y → G.Reachable x y)
    (hstep : ∀ x i w, Red.Step (raw x i) w →
      ∃ y z, raw y = raw x ∧ G.Reachable y z ∧ raw z i = w ∧ ∀ j, j ≠ i → raw z j = raw x j)
    (x y : X) : G.Reachable x y ↔ reduced raw x = reduced raw y := by
  refine ⟨eq_of_reachable _ hmove, fun h ↦ ?_⟩
  let := Fintype.ofFinite I
  let size (z : X) := ∑ i, (raw z i).length
  have hex (u : X) : ∃ z, G.Reachable u z ∧ raw z = reduced raw u := by
    obtain ⟨z, huz, hmin⟩ := (measure size).wf.has_min {z | G.Reachable u z} ⟨u, .rfl⟩
    change G.Reachable u z at huz
    refine ⟨z, huz, ?_⟩
    rw [eq_of_reachable _ hmove huz]
    funext i
    apply Eq.symm
    apply IsReduced.reduce_eq
    apply IsReduced.of_forall_not_step
    intro w hdel
    obtain ⟨a, b, ha, hab, hb, hrest⟩ := hstep z i w hdel
    apply hmin b (huz.trans ((hfiber z a ha.symm).trans hab))
    have hi : (raw b i).length < (raw z i).length := by rw [hb, ← hdel.length]; omega
    change (∑ j, (raw b j).length) < ∑ j, (raw z j).length
    refine sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ _, hi⟩
    by_cases hj : j = i
    · exact hj.symm ▸ hi.le
    · rw [hrest j hj]
  obtain ⟨a, hxa, ha⟩ := hex x
  obtain ⟨b, hyb, hb⟩ := hex y
  exact hxa.trans ((hfiber a b (ha.trans (h.trans hb.symm))).trans hyb.symm)

/-- A complete invariant of components parametrizes all solutions of the
weighted move equations. Only the values of `c` on realized records matter. -/
theorem move_equations_iff_factorization (record : X → β)
    (h : ∀ x y, G.Reachable x y ↔ record x = record y)
    {K : Type*} [Field K] (w ψ : X → K) (hw : ∀ x, w x ≠ 0) :
    (∀ x y, G.Adj x y → ψ x * w y = ψ y * w x) ↔
      ∃ c : β → K, ∀ x, ψ x = w x * c (record x) := by
  constructor
  · intro hm
    have hf : Function.FactorsThrough (fun x ↦ ψ x / w x) record := by
      intro x y heq
      exact eq_of_reachable _ (fun u v huv ↦ (div_eq_div_iff (hw u) (hw v)).mpr (hm u v huv))
        ((h x y).mpr heq)
    obtain ⟨c, hc⟩ := (Function.factorsThrough_iff _).mp hf
    exact ⟨c, fun x ↦ ((div_eq_iff (hw x)).mp (congrFun hc x)).trans (mul_comm _ _)⟩
  · rintro ⟨c, hc⟩ x y hxy
    rw [hc x, hc y, (h x y).mp hxy.reachable]
    ac_rfl

end WordRecord
