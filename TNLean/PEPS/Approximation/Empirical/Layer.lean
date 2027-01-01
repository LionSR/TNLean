/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Action
public import TNLean.PEPS.Approximation.Local.PathProduct
public import QICLean.ManyBody.Sites.PlacedConfiguration

/-!
# A disjoint layer on short paths

Use QICLean's subsystem placement and the path product construction.
A layer has constant bond when the path lengths are uniformly bounded,
even for an arbitrarily large number of simultaneous gates.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.Approximation.Empirical

variable {V K : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (T : PathPartition G K) {q R : ℕ}

/-- The ordered sites of a path, as a QICLean placement. -/
def block (k : K) : Fin (T.size k) ↪ V :=
  ⟨fun j ↦ T.site ⟨k, j⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (T.site.injective h)).2⟩

/-- The matrix on each path has one input and one output word. -/
abbrev Blocks (q : ℕ) := (k : K) → Matrix (Fin (T.size k) → Fin q) (Fin (T.size k) → Fin q) ℂ

/-- Lift one block to the whole graph. -/
noncomputable def term (P : Blocks T q) (k : K) : Matrix (V → Fin q) (V → Fin q) ℂ :=
  placeAlong (X := fun _ ↦ Fin q) (block T k) (P k)

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
theorem block_disjoint {k l : K} (h : k ≠ l) :
    Disjoint (Set.range (block T k)) (Set.range (block T l)) := by
  exact Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦
    h (Sigma.mk.inj (T.site.injective (hi.trans hj.symm))).1

omit [DecidableRel G.Adj] in
theorem commute_term (P : Blocks T q) (k l : K) : Commute (term T P k) (term T P l) := by
  by_cases h : k = l
  · subst l
    exact Commute.refl _
  apply commute_placeAlong_of_disjoint
  simpa [← Finset.disjoint_coe] using block_disjoint T h

variable [Fintype K]

omit [DecidableRel G.Adj] in
private theorem product_apply (P : Blocks T q) (x y : V → Fin q) :
    ((Finset.univ.toList.map (term T P)).prod) x y =
      ∏ k, P k (x ∘ block T k) (y ∘ block T k) := by
  classical
  let s := (Finset.univ : Finset K).toList
  have hc : (s.toFinset : Set K).Pairwise (Function.onFun Commute (term T P)) :=
    fun _ _ _ _ _ ↦ commute_term T P _ _
  have hd : (s.toFinset : Set K).PairwiseDisjoint (fun k ↦ Set.range (block T k)) :=
    fun _ _ _ _ h ↦ block_disjoint T h
  rw [← Finset.noncommProd_toFinset s _ hc Finset.univ.nodup_toList]
  have he := QuantumCircuit.noncommProd_placeAlong_apply
    (fun k ↦ block T k) (fun k ↦ (block T k).injective) P s.toFinset hd hc x y
  refine he.trans ?_
  simp only [s, Finset.toList_toFinset]
  apply ite_eq_left
  intro v hv
  obtain ⟨⟨k, i⟩, hi⟩ := T.site.surjective v
  exact absurd hi (hv k (Finset.mem_univ _) i)

/-- Vectorize the layer and route each paired physical letter to the
middle of its path. -/
theorem layer_bond (hq : 1 ≤ q) (hR : ∀ k, T.size k ≤ R) (P : Blocks T q) :
    OperatorBond G ((q * q) ^ (R / 2)) (Finset.univ.toList.map (term T P)).prod := by
  let f (k : K) (s : Fin (T.size k) → Fin (q * q)) :=
    P k (fun i ↦ (finProdFinEquiv.symm (s i)).1) (fun i ↦ (finProdFinEquiv.symm (s i)).2)
  obtain ⟨A, hA, ha⟩ := T.exists_tensor (Nat.mul_pos hq hq) hR f
  refine ⟨A, hA, fun x y ↦ ?_⟩
  rw [ha, product_apply]
  simp only [f, pair, Equiv.symm_apply_apply]
  rfl

end TNLean.PEPS.Approximation.Empirical
