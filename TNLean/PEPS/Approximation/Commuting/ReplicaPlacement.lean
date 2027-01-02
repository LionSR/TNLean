/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Commuting.ReplicaDescent
public import TNLean.PEPS.Approximation.Commuting.JointProjection
public import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Joining copies of a commuting constraint system

Label the new sites by a copy number and an old site. Each new test is an old test
on one copy, either before or after cyclically permuting a strip. Thus the two
vectors from the replica identity pass complementary sets of tests. Projecting the
product vector never gives zero. Consequently existence passes up to a larger system
and uniqueness passes back down.
-/

@[expose] public section

open Matrix ManyBody Finset

namespace TNLean.PEPS.CommutingTorus

variable {V W α ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ]
  {P : ι → Matrix (V → α) (V → α) ℂ} {Q : κ → Matrix (W → α) (W → α) ℂ}

omit [Fintype ι] in
theorem Compatible.place (hp : Compatible P) (e : V ↪ W) :
    Compatible (fun i ↦ placeAlong (X := fun _ ↦ α) e (P i)) where
  proj i := (hp.proj i).map (placeAlongHom (X := fun _ ↦ α) e)
  comm i j := (hp.comm i j).map (placeAlongHom (X := fun _ ↦ α) e)

theorem joint_place (e : V ↪ W) (P : ι → Matrix (V → α) (V → α) ℂ) :
    joint (fun i ↦ placeAlong (X := fun _ ↦ α) e (P i)) =
      placeAlong (X := fun _ ↦ α) e (joint P) := by
  rw [← placeAlongHom_apply, joint, joint, map_list_prod, List.map_map]
  rfl

omit [DecidableEq V] in
/-- Move both a test and the vector on which it acts by the same permutation. -/
theorem placed_perm_fixes (e : V ↪ W) (π : Equiv.Perm W)
    {R : Matrix (V → α) (V → α) ℂ} {u : (W → α) → ℂ}
    (h : placeAlong (X := fun _ ↦ α) e R *ᵥ u = u) :
    placeAlong (X := fun _ ↦ α) (e.trans π.toEmbedding) R *ᵥ (sitePermOp π *ᵥ u) =
      sitePermOp π *ᵥ u := by
  have he : (sitePermOp (α := α) π)ᴴ * sitePermOp π = 1 :=
    (sitePermOp_mem_unitary π).1
  rw [← sitePermOp_mul_placeAlong_mul_conjTranspose, mulVec_mulVec, Matrix.mul_assoc,
    he, Matrix.mul_one, ← mulVec_mulVec, h]

variable {k : ℕ}

/-- Include the sites of copy `i` in the replicated system. -/
def copySites (i : Fin k) : V ↪ Fin k × V :=
  ⟨Prod.mk i, fun _ _ h ↦ congrArg Prod.snd h⟩

/-- A test fixing a single vector fixes the product on each copy separately. -/
theorem placed_copy_fixes (i : Fin k) {R : Matrix (V → α) (V → α) ℂ}
    {u : (V → α) → ℂ} (h : R *ᵥ u = u) :
    placeAlong (X := fun _ ↦ α) (copySites i) R *ᵥ copies k u = copies k u := by
  funext σ
  let g (a : V → α) (p : Fin k × V) := if p.1 = i then a p.2 else σ p
  have hg (a : V → α) (x : V) : g a (copySites i x) = a x := by
    exact ite_eq_left (show i = i from rfl)
  have hg' (a : V → α) (p : Fin k × V) (hp : ∀ x, copySites i x ≠ p) :
      g a p = σ p := by
    exact ite_eq_right (fun he ↦ hp p.2 (Prod.ext he.symm rfl))
  let rest := ∏ j ∈ univ.erase i, u (fun x ↦ σ (j, x))
  have hcopy (a : V → α) : copies k u (g a) = u a * rest := by
    rw [copies, ← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [g]
    · exact prod_congr rfl fun j hj ↦ by simp [g, (mem_erase.mp hj).1]
  rw [placeAlong_mulVec_apply_of _ R _ σ g hg hg']
  simp only [hcopy, ← mul_assoc, ← sum_mul]
  change (R *ᵥ u) (fun x ↦ σ (i, x)) * rest = _
  rw [h]
  exact mul_prod_erase univ (fun j ↦ u (fun x ↦ σ (j, x))) (mem_univ i)

variable [NeZero k]

/-- In replica coordinates each target test is either a test on one copy, or such
a test with its sites on `S` moved one copy forward. -/
def Joined (P : ι → Matrix (V → α) (V → α) ℂ)
    (Q : κ → Matrix (W → α) (W → α) ℂ) (e : Fin k × V ≃ W) (S : Finset V) : Prop :=
  ∀ b, ∃ a i,
    placeAlong (X := fun _ ↦ α) e.symm.toEmbedding (Q b) =
      placeAlong (X := fun _ ↦ α) (copySites (k := k) i) (P a) ∨
    placeAlong (X := fun _ ↦ α) e.symm.toEmbedding (Q b) =
      placeAlong (X := fun _ ↦ α)
        ((copySites i).trans (seamCycle k S).toEmbedding) (P a)

variable {e : Fin k × V ≃ W} {S : Finset V}

/-- Projecting identical copies of any joint eigenvector onto the joined tests
gives a nonzero vector. -/
theorem Joined.project_ne_zero (j : Joined P Q e S) (hp : Compatible P) (hq : Compatible Q)
    {u : (V → α) → ℂ} (hu : u ∈ (joint P).mulVecLin.range) (hne : u ≠ 0) :
    placeAlong (X := fun _ ↦ α) e.symm.toEmbedding (joint Q) *ᵥ copies k u ≠ 0 := by
  rw [← joint_place]
  apply (hq.place e.symm.toEmbedding).mulVec_ne_zero (seamCycle_overlap_ne_zero k S hne)
  intro b
  obtain ⟨a, i, he | he⟩ := j b
  · left
    rw [he]
    exact placed_copy_fixes i (hp.mem_range.mp hu a)
  · right
    rw [he]
    exact placed_perm_fixes _ _ (placed_copy_fixes i (hp.mem_range.mp hu a))

/-- A nonempty joint space stays nonempty after a cyclic join. -/
theorem Joined.ne_zero (j : Joined P Q e S) (hp : Compatible P) (hq : Compatible Q)
    (hne : joint P ≠ 0) : joint Q ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_mulVec_ne_zero hne
  intro hz
  exact j.project_ne_zero hp hq ⟨u, rfl⟩ hu (by rw [hz, placeAlong_zero, zero_mulVec])

/-- A cyclic join cannot turn degeneracy into uniqueness. -/
theorem Joined.rank_le_one (j : Joined P Q e S) (hp : Compatible P) (hq : Compatible Q)
    (hr : (joint Q).rank ≤ 1) : (joint P).rank ≤ 1 := by
  let A := placeAlong (X := fun _ ↦ α) e.symm.toEmbedding (joint Q)
  rw [← finrank_range_mulVecLin]
  apply finrank_le_one_of_copies (T := A.mulVecLin.range) A
  · exact fun u hu hne ↦ ⟨⟨copies k u, rfl⟩, j.project_ne_zero hp hq hu hne⟩
  · rw [finrank_range_mulVecLin, show A = _ from placeAlong_equiv (X := fun _ ↦ α) _ _,
      rank_reindex]
    exact hr

end TNLean.PEPS.CommutingTorus
