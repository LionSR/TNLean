/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.ReplicaPlacement
import QICLean.ManyBody.Hamiltonian.ClusterExpansion.ProductForm

/-!
# Layers of commuting tests

Separate the product of the tests into two layers, each organized into batches.
Empty positions in a batch can be padded with identities. When the batches in one
layer are supported on disjoint blocks, its entries are just products of entries.
-/

@[expose] public section

open Matrix ManyBody Finset

namespace TNLean.PEPS.CommutingTorus

section Group

variable {ι κ η X : Type*} [Fintype ι] [Fintype κ] [Fintype η]
    [Fintype X] [DecidableEq X]
    {P : ι → Matrix X X ℂ} {A B : κ → η → Matrix X X ℂ}

private theorem commute_joint {M : Matrix X X ℂ} (h : ∀ i, Commute M (P i)) :
    Commute M (joint P) := by
  apply Commute.list_prod_right
  intro R hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact h i

theorem mul_joint_of_forall {M : Matrix X X ℂ} (h : ∀ i, M * P i = M) : M * joint P = M := by
  unfold joint
  induction (univ : Finset ι).toList with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, h, ih]

theorem joint_mul_of_forall {M : Matrix X X ℂ} (h : ∀ i, P i * M = M) : joint P * M = M := by
  unfold joint
  induction (univ : Finset ι).toList with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, h]

/-- Every entry of a layer is a test or padding. -/
def LayerOf (A : κ → η → Matrix X X ℂ) (P : ι → Matrix X X ℂ) : Prop :=
  ∀ j t, A j t = 1 ∨ ∃ i, A j t = P i

omit [Fintype ι] [Fintype κ] [Fintype η] in
private theorem LayerOf.comm (ha : LayerOf A P) (h : Compatible P) (j l : κ) (s t : η) :
    Commute (A j s) (A l t) := by
  rcases ha j s with he | ⟨i, he⟩
  · rw [he]; exact Commute.one_left _
  rw [he]
  rcases ha l t with hf | ⟨k, hf⟩
  · rw [hf]; exact Commute.one_right _
  rw [hf]
  exact h.comm i k

omit [Fintype ι] [Fintype κ] [Fintype η] in
private theorem LayerOf.batch (ha : LayerOf A P) (h : Compatible P) (j : κ) :
    Compatible (A j) where
  proj t := by
    rcases ha j t with he | ⟨i, he⟩
    · rw [he]; exact IsStarProjection.one _
    rw [he]
    exact h.proj i
  comm := ha.comm h j j

omit [Fintype ι] in
private theorem LayerOf.absorb (ha : LayerOf A P) (h : Compatible P) (j : κ) (s : η) :
    A j s * joint (fun l ↦ joint (A l)) = joint (fun l ↦ joint (A l)) := by
  have g : Compatible (fun l ↦ joint (A l)) := by
    refine ⟨fun l ↦ (ha.batch h l).isStarProjection, ?_⟩
    exact fun l k ↦ commute_joint fun t ↦
      (commute_joint fun u ↦ ha.comm h k l t u).symm
  exact calc
    _ = A j s * (joint (A j) * joint (fun l ↦ joint (A l))) := by rw [g.test_mul]
    _ = _ := by rw [← Matrix.mul_assoc, (ha.batch h j).test_mul, g.test_mul]

private theorem LayerOf.fixed (ha : LayerOf A P) (h : Compatible P) :
    joint P * joint (fun l ↦ joint (A l)) = joint P := by
  apply mul_joint_of_forall
  intro j
  apply mul_joint_of_forall
  intro t
  rcases ha j t with he | ⟨i, he⟩
  · rw [he, Matrix.mul_one]
  rw [he, h.mul_test]

/-- Regroup a commuting family into two layers covering all the tests. -/
theorem Compatible.two_layers (h : Compatible P) (ha : LayerOf A P) (hb : LayerOf B P)
    (cover : ∀ i, ∃ j t, P i = A j t ∨ P i = B j t) :
    joint P = joint (fun j ↦ joint (A j)) * joint (fun j ↦ joint (B j)) := by
  have he : joint P * (joint (fun j ↦ joint (A j)) * joint (fun j ↦ joint (B j))) =
      joint P := by rw [← Matrix.mul_assoc, ha.fixed h, hb.fixed h]
  refine he.symm.trans (joint_mul_of_forall ?_)
  intro i
  rw [← Matrix.mul_assoc]
  obtain ⟨j, t, hj | hj⟩ := cover i
  · rw [hj, ha.absorb h]
  have hc : Commute (P i) (joint (fun l ↦ joint (A l))) := by
    apply commute_joint
    intro l
    apply commute_joint
    intro s
    rcases ha l s with hs | ⟨k, hs⟩
    · rw [hs]; exact Commute.one_right _
    rw [hs]
    exact h.comm i k
  rw [hc.eq, Matrix.mul_assoc, hj, hb.absorb h]

end Group


/-- The entries of one disjoint layer factor. Blocks may have different sizes. -/
theorem joint_disjoint_apply {κ W α : Type*} {V : κ → Type*} [Fintype κ] [Fintype W]
    [DecidableEq W] [Fintype α] [DecidableEq α] [∀ i, Fintype (V i)]
    (e : ∀ i, V i ↪ W) (R : ∀ i, Matrix (V i → α) (V i → α) ℂ)
    (hd : ∀ i j, i ≠ j → ∀ x y, e i x ≠ e j y) (hu : ∀ w, ∃ i x, e i x = w)
    (σ τ : W → α) :
    joint (fun i ↦ placeAlong (X := fun _ ↦ α) (e i) (R i)) σ τ =
      ∏ i, R i (σ ∘ e i) (τ ∘ e i) := by
  classical
  let D i := univ.map (e i)
  let O i := placeAlong (X := fun _ ↦ α) (e i) (R i)
  have hs : (↑(univ : Finset κ) : Set κ).PairwiseDisjoint D := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro w hi hj
    obtain ⟨x, _, rfl⟩ := mem_map.mp hi
    obtain ⟨y, _, hy⟩ := mem_map.mp hj
    exact hd i j h x y hy.symm
  have hc : (↑(univ : Finset κ) : Set κ).Pairwise (Function.onFun Commute O) :=
    fun i hi j hj h ↦ commute_placeAlong_of_disjoint (e i) (hs hi hj h) _ _
  have he : univ.noncommProd O hc = joint O := by
    have hg : (↑(univ : Finset κ).toList.toFinset : Set κ).Pairwise
        (Function.onFun Commute O) := by simpa using hc
    simpa [joint] using noncommProd_toFinset univ.toList O hg univ.nodup_toList
  have hall : univ.biUnion D = univ := by
    refine eq_univ_of_forall fun w ↦ ?_
    obtain ⟨i, x, rfl⟩ := hu w
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_map.mpr ⟨x, mem_univ _, rfl⟩⟩
  change joint O σ τ = _
  rw [← he, ClusterExpansion.noncommProd_apply_of_pairwiseDisjoint D O univ
    (fun i _ ↦ placeAlong_mem_supportedOperators _ _) hs hc, hall, compl_univ, prod_empty,
    one_mul]
  refine prod_congr rfl fun i _ ↦ ?_
  have hf (w : W) (hw : ∀ x, e i x ≠ w) : w ∉ D i := by simpa [D] using hw
  unfold O
  rw [placeAlong_apply, ite_eq_left (fun w h ↦ (ite_eq_right (hf w h)).symm)]
  congr 1
  funext x
  exact ite_eq_left (mem_map.mpr ⟨x, mem_univ _, rfl⟩)


end TNLean.PEPS.CommutingTorus
