/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Routing.RoutedContraction
import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Complex.Basic

/-!
# Exact PEPS representation of a product over disjoint paths

Transport one physical basis index per site to the middle of its path, and store the
path amplitude there. A path edge carries indices from just one side of the midpoint,
so at most half the path length in sites. Unused graph edges have one-dimensional bonds.
-/

@[expose] public section

open ManyBody TNLean.Network
open scoped BigOperators

namespace TNLean.PEPS.Approximation

/-- A partition of the vertices into nonempty, nearest-neighbor paths. -/
structure PathPartition {V : Type*} (G : SimpleGraph V) (K : Type*) where
  /-- Number of sites on each path. -/
  size : K → ℕ
  /-- Every listed path contains a site. -/
  pos : ∀ k, 0 < size k
  /-- Enumeration of all sites without repetitions. -/
  site : (Σ k, Fin (size k)) ≃ V
  /-- Consecutive sites on each path are graph neighbors. -/
  adj : ∀ k (a b : Fin (size k)), a.val + 1 = b.val → G.Adj (site ⟨k,a⟩) (site ⟨k,b⟩)

namespace PathPartition

variable {V K : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  [Fintype K] [DecidableEq K] (P : PathPartition G K) {q : ℕ}

private abbrev Sites := Σ k, Fin (P.size k)

private def middle (k : K) : Fin (P.size k) := ⟨P.size k / 2, by have := P.pos k; omega⟩

private def parties : P.Sites ⊕ K → V :=
  Sum.elim P.site (fun k ↦ P.site ⟨k, P.middle k⟩)

private def network (f : (k : K) → (Fin (P.size k) → Fin q) → ℂ) :
    PartyNetwork (P.Sites ⊕ K) P.Sites q where
  dim _ := q
  src := Sum.inl
  tgt a := Sum.inr a.1
  tensor
    | .inl a, η, s => if η ⟨a, Or.inl rfl⟩ = s then 1 else 0
    | .inr k, η, _ => f k fun j ↦ η ⟨⟨k,j⟩, Or.inr rfl⟩

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
private theorem network_coeff (f : (k : K) → (Fin (P.size k) → Fin q) → ℂ) (σ : V → Fin q) :
    (P.network f).coeff P.parties σ = ∏ k, f k (fun i ↦ σ (P.site ⟨k,i⟩)) := by
  classical
  let lab : P.Sites → Fin q := σ ∘ P.site
  unfold PartyNetwork.coeff
  change (∑ z : P.Sites → Fin q, ∏ p,
    (P.network f).tensor p (fun i ↦ z i.val) (σ (P.parties p))) = _
  rw [Finset.sum_eq_single lab]
  · rw [Fintype.prod_sum_type]
    simp [network, parties, lab]
  · intro z _ hz
    apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl (Classical.choose (Function.ne_iff.mp hz))))
    have h := Classical.choose_spec (Function.ne_iff.mp hz)
    exact ite_eq_right h
  · simp

private def distance (a : P.Sites) : ℕ := Nat.dist a.2.val (P.middle a.1).val

private def step (a : P.Sites) (i : Fin (P.distance a + 1)) : Fin (P.size a.1) :=
  ⟨if a.2.val ≤ (P.middle a.1).val then a.2.val + i.val else a.2.val - i.val, by
    have hi := i.isLt
    have ha := a.2.isLt
    have hm := (P.middle a.1).isLt
    unfold distance Nat.dist at hi
    split <;> omega⟩

private def routing (f : (k : K) → (Fin (P.size k) → Fin q) → ℂ) :
    Routing G (P.network f) P.parties where
  len := P.distance
  route a i := P.site ⟨a.1, P.step a i⟩
  route_zero a := by
    apply congrArg P.site
    apply congrArg (Sigma.mk a.1)
    exact Fin.ext (by simp [step])
  route_last a := by
    apply congrArg P.site
    apply congrArg (Sigma.mk a.1)
    apply Fin.ext
    simp only [step, Fin.val_last, distance, Nat.dist]
    split <;> omega
  route_adj a i := by
    have hi := i.isLt
    unfold distance Nat.dist at hi
    by_cases h : a.2.val ≤ (P.middle a.1).val
    · apply P.adj
      simp [step, h]; omega
    · apply SimpleGraph.Adj.symm
      apply P.adj
      simp [step, h]; omega

private def edgeTile (e : Edge G) := (P.site.symm e.val.1).1

omit [Fintype V] [DecidableRel G.Adj] [Fintype K] [DecidableEq K] in
private theorem crossing_indices (f : (k : K) → (Fin (P.size k) → Fin q) → ℂ)
    (e : Edge G) (z : (P.routing f).Traversal e) :
    z.val.1.1 = P.edgeTile e ∧
    ((P.step z.val.1 z.val.2.castSucc).val = (P.site.symm e.val.1).2.val ∧
      (P.step z.val.1 z.val.2.succ).val = (P.site.symm e.val.2).2.val ∨
     (P.step z.val.1 z.val.2.castSucc).val = (P.site.symm e.val.2).2.val ∧
      (P.step z.val.1 z.val.2.succ).val = (P.site.symm e.val.1).2.val) := by
  rcases z.property with ⟨ha,hb⟩ | ⟨ha,hb⟩
  all_goals
    have h₁ := congrArg P.site.symm ha
    have h₂ := congrArg P.site.symm hb
    change P.site.symm (P.site _) = _ at h₁ h₂
    rw [Equiv.symm_apply_apply] at h₁ h₂
  · refine ⟨?_, Or.inl ?_⟩
    · have hk := congrArg (fun a : P.Sites ↦ a.1) h₁
      exact hk
    · exact ⟨congrArg (fun a : P.Sites ↦ a.2.val) h₁,
      congrArg (fun a : P.Sites ↦ a.2.val) h₂⟩
  · refine ⟨?_, Or.inr ?_⟩
    · have hk := congrArg (fun a : P.Sites ↦ a.1) h₂
      exact hk
    · exact ⟨congrArg (fun a : P.Sites ↦ a.2.val) h₁,
      congrArg (fun a : P.Sites ↦ a.2.val) h₂⟩

omit [Fintype V] [DecidableRel G.Adj] [DecidableEq K] in
/-- The indices crossing a path edge are determined by their distance from the midpoint.
All come from the same side, and each crosses the edge exactly once. -/
private theorem card_traversals (f : (k : K) → (Fin (P.size k) → Fin q) → ℂ) (e : Edge G) :
    Fintype.card ((P.routing f).Traversal e) ≤ P.size (P.edgeTile e) / 2 := by
  classical
  let code (z : (P.routing f).Traversal e) : Fin (P.size (P.edgeTile e) / 2) :=
    ⟨P.distance z.val.1 - 1, by
      have hk := (P.crossing_indices f e z).1
      have h := z.val.2.isLt
      change z.val.2.val < P.distance z.val.1 at h
      have ha := z.val.1.2.isLt
      rw [← hk]
      simp only [distance, middle, Nat.dist] at h ⊢
      omega⟩
  have inj : Function.Injective code := by
    rintro ⟨⟨⟨k,a⟩,i⟩,hi⟩ ⟨⟨⟨l,b⟩,j⟩,hj⟩ heq
    obtain ⟨hk, h₁⟩ := P.crossing_indices f e ⟨⟨⟨k,a⟩,i⟩,hi⟩
    obtain ⟨hl, h₂⟩ := P.crossing_indices f e ⟨⟨⟨l,b⟩,j⟩,hj⟩
    change k = _ at hk
    change l = _ at hl
    subst k; subst l
    have hc : P.distance ⟨_,a⟩ - 1 = P.distance ⟨_,b⟩ - 1 := congrArg Fin.val heq
    have hai := i.isLt
    have hbj := j.isLt
    dsimp only [routing] at hai hbj
    dsimp only [code, step, distance, middle, Nat.dist, Fin.val_succ, Fin.val_castSucc]
      at hc h₁ h₂ hai hbj
    have low {c m : ℕ} (h : c ≤ m) : c - m + (m - c) = m - c := by omega
    have high {c m : ℕ} (h : ¬c ≤ m) : c - m + (m - c) = c - m := by omega
    have hab : a.val = b.val ∧ i.val = j.val := by
      by_cases ha : a.val ≤ P.size (P.edgeTile e) / 2 <;>
        by_cases hb : b.val ≤ P.size (P.edgeTile e) / 2 <;>
          simp only [ha, hb, low, high, not_false_eq_true, ite_true, ite_false]
            at h₁ h₂ hc hai hbj <;>
          omega
    obtain rfl := Fin.ext hab.1
    obtain rfl := Fin.ext hab.2
    rfl
  simpa using Fintype.card_le_of_injective code inj

/-- An edge lies on a partition path when it joins consecutive positions on that path. -/
def IsPathEdge (e : Edge G) : Prop :=
  ∃ (k : K) (a b : Fin (P.size k)), (a.val + 1 = b.val ∨ b.val + 1 = a.val) ∧
    P.site ⟨k,a⟩ = e.val.1 ∧ P.site ⟨k,b⟩ = e.val.2

omit [Fintype V] [DecidableRel G.Adj] [Fintype K] [DecidableEq K] in
private theorem isPathEdge_of_traversal (f : (k : K) → (Fin (P.size k) → Fin q) → ℂ)
    (e : Edge G) (z : (P.routing f).Traversal e) : P.IsPathEdge e := by
  obtain ⟨⟨a,i⟩, h⟩ := z
  have hi := i.isLt
  change i.val < P.distance a at hi
  have hadj : (P.step a i.castSucc).val + 1 = (P.step a i.succ).val ∨
      (P.step a i.succ).val + 1 = (P.step a i.castSucc).val := by
    simp only [step, distance, Nat.dist, Fin.val_castSucc, Fin.val_succ] at *
    split <;> omega
  rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact ⟨a.1, _, _, hadj, ha, hb⟩
  · exact ⟨a.1, _, _, hadj.symm, hb, ha⟩

omit [DecidableEq K] in
/-- The path product uses only consecutive path edges. Unused graph edges carry the
one-dimensional alphabet, and each path edge costs at most half its own path length in
base-`q` units. -/
theorem exists_tensor_path_bonds (hq : 1 ≤ q)
    (f : (k : K) → (Fin (P.size k) → Fin q) → ℂ) :
    ∃ A : Tensor G q, (∀ e, 0 < A.bondDim e ∧
      A.bondDim e ≤ q ^ (P.size (P.site.symm e.val.1).1 / 2) ∧
      (¬ P.IsPathEdge e → A.bondDim e = 1)) ∧
      ∀ σ, stateCoeff A σ = ∏ k, f k (fun j ↦ σ (P.site ⟨k,j⟩)) := by
  classical
  let R := P.routing f
  refine ⟨R.toTensor, fun e ↦ ⟨?_, ?_, ?_⟩, fun σ ↦
    (R.toTensor_stateCoeff σ).trans (P.network_coeff f σ)⟩
  · rw [R.toTensor_bondDim]
    exact Finset.prod_pos fun _ _ ↦ hq
  · exact (R.toTensor_bondDim_le (D := q) (fun _ ↦ le_rfl) e).trans
      (Nat.pow_le_pow_right hq (P.card_traversals f e))
  · intro h
    have : IsEmpty (R.Traversal e) := ⟨fun z ↦ h (P.isPathEdge_of_traversal f e z)⟩
    simp [R.toTensor_bondDim]

omit [DecidableEq K] in
/-- A product of arbitrary amplitudes on disjoint paths is a native PEPS. Its bond on
each edge is bounded by `q^⌊N/2⌋` when all paths contain at most `N` sites. -/
theorem exists_tensor {N : ℕ} (hq : 1 ≤ q) (hN : ∀ k, P.size k ≤ N)
    (f : (k : K) → (Fin (P.size k) → Fin q) → ℂ) :
    ∃ A : Tensor G q, (∀ e, 0 < A.bondDim e ∧ A.bondDim e ≤ q ^ (N / 2)) ∧
      ∀ σ, stateCoeff A σ = ∏ k, f k (fun j ↦ σ (P.site ⟨k,j⟩)) := by
  obtain ⟨A, hb, he⟩ := P.exists_tensor_path_bonds hq f
  exact ⟨A, fun e ↦ ⟨(hb e).1, (hb e).2.1.trans
    (Nat.pow_le_pow_right hq (Nat.div_le_div_right (hN _)))⟩, he⟩

end PathPartition
end TNLean.PEPS.Approximation
