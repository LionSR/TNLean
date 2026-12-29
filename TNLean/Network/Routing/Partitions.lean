/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.EquivFin

/-!
# Partitions detecting an obstruction to sending indices

If every point belongs to an admissible set, the apparent obstacle to
choosing a partition is overlap. It suffices that, for two admissible
sets, at least one of their two differences is admissible. For instance
this holds for strict sublevel sets of a posimodular function.
-/

@[expose] public section

open Finset
namespace TNLean.Network.Routing

variable {V : Type*} [DecidableEq V]

/-- Every vertex belongs to a part. -/
private def Covers (P : Finset (Finset V)) : Prop :=
  ∀ v, ∃ A ∈ P, v ∈ A

private theorem covers_replace {P : Finset (Finset V)} (h : Covers P)
    {A B : Finset V} (hB : B ∈ P) (hne : A ≠ B) :
    Covers (insert (A \ B) (P.erase A)) := by
  intro v
  obtain ⟨C, hC, hv⟩ := h v
  by_cases he : C = A
  · subst C
    by_cases h : v ∈ B
    · exact ⟨B, mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm hne, hB⟩), h⟩
    · exact ⟨A \ B, mem_insert_self .., mem_sdiff.mpr ⟨hv, h⟩⟩
  · exact ⟨C, mem_insert_of_mem (mem_erase.mpr ⟨he, hC⟩), hv⟩

private theorem replace_lt {P : Finset (Finset V)}
    {A B : Finset V} (hA : A ∈ P) (h : ¬Disjoint A B) :
    ∑ S ∈ insert (A \ B) (P.erase A), S.card < ∑ S ∈ P, S.card := by
  have hc : (A \ B).card < A.card := by
    refine card_lt_card (ssubset_def.mpr ⟨sdiff_subset, fun hsub ↦ h ?_⟩)
    exact disjoint_left.mpr fun _ hv ↦ (mem_sdiff.mp (hsub hv)).2
  rw [← sum_erase_add P card hA]
  by_cases hm : A \ B ∈ P.erase A
  · rw [insert_eq_of_mem hm]
    omega
  · rw [sum_insert hm]
    omega

/-- A cover can be replaced by a partition if admissibility of two sets implies
admissibility of one of their differences. Use a cover of minimum total size. -/
theorem exists_partition_of_cover [Fintype V] (good : Finset V → Prop)
    (hd : ∀ A B, good A → good B → good (A \ B) ∨ good (B \ A))
    (h : ∀ v, ∃ A, v ∈ A ∧ good A) :
    ∃ P : Finpartition (univ : Finset V), ∀ A ∈ P.parts, good A := by
  classical
  let c : Finset (Finset (Finset V)) := univ.filter fun P ↦ Covers P ∧ ∀ A ∈ P, good A
  have hc : c.Nonempty := by
    refine ⟨univ.filter good, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
    · intro v
      obtain ⟨A, hv, ha⟩ := h v
      exact ⟨A, mem_filter.mpr ⟨mem_univ _, ha⟩, hv⟩
    · exact fun _ ha ↦ (mem_filter.mp ha).2
  obtain ⟨P, hp, hmin⟩ := exists_min_image c (fun P ↦ ∑ A ∈ P, A.card) hc
  obtain ⟨hcov, hgood⟩ := (mem_filter.mp hp).2
  have hdj {A B : Finset V} (ha : A ∈ P) (hb : B ∈ P)
      (hne : A ≠ B) (hsub : good (A \ B)) : Disjoint A B := by
    by_contra hn
    refine (not_le.mpr (replace_lt ha hn)) (hmin _ ?_)
    refine mem_filter.mpr ⟨mem_univ _, covers_replace hcov hb hne, ?_⟩
    intro S hs
    rcases mem_insert.mp hs with rfl | hs
    · exact hsub
    · exact hgood _ (mem_of_mem_erase hs)
  have hu (v : V) (_ : v ∈ (univ : Finset V)) :
      ∃! A ∈ P.filter Finset.Nonempty, v ∈ A := by
    obtain ⟨A, ha, hv⟩ := hcov v
    refine ⟨A, ⟨mem_filter.mpr ⟨ha, v, hv⟩, hv⟩, ?_⟩
    rintro B ⟨hB, hw⟩
    have hb := (mem_filter.mp hB).1
    by_contra hn
    rcases hd A B (hgood A ha) (hgood B hb) with hl | hr
    · exact disjoint_left.mp (hdj ha hb (Ne.symm hn) hl) hv hw
    · exact disjoint_left.mp (hdj hb ha hn hr) hw hv
  exact ⟨Finpartition.ofExistsUnique (P.filter Finset.Nonempty)
    (fun _ _ ↦ subset_univ _) hu (by simp), fun _ hs ↦ hgood _ (mem_filter.mp hs).1⟩

end TNLean.Network.Routing
