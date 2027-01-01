/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusPreparation.Pieces

/-!
# Exact partition into kept sites and insertions

In particular the shoulders avoid every gap, including those belonging
to a different cell or to the other line.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusPreparation

open TorusCover TorusSeams Function ManyBody.GlobalMarkov
open scoped InnerProductSpace Kronecker

open Approximation TorusInformation TorusHorizontal TorusExtension

variable {m n b h q R : ℕ} [NeZero m] [NeZero n]
  {I : Type} (σ : Cells m h I) (Y : Rows n h)

variable [Fintype I]

theorem both_missing : missing (both σ Y) = holes σ Y := by
  ext x
  simp only [mem_missing, mem_both, holes, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, ⟨p, rfl⟩, hx⟩
    exact ⟨p, hx⟩
  · rintro ⟨p, hp⟩
    exact ⟨piece σ Y p, ⟨p, rfl⟩, hp⟩

/-- The two rows of tapered gaps give a valid independent insertion
problem on the original torus. -/
theorem horizontal_split : Split (inside σ Y) (outside σ Y) (both σ Y) := by
  refine ⟨retained_disjoint σ Y, ?_, ?_, independent_pieces σ Y⟩
  · rw [both_missing, retained_union, compl_compl]
  · intro i hi
    obtain ⟨p, rfl⟩ := (mem_both σ Y).mp hi
    rw [retained_union]
    intro x hx
    refine Finset.mem_compl.mpr fun hm ↦ ?_
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hm
    by_cases he : p = r
    · subst r
      exact (Finset.mem_sdiff.mp hx).2 hr
    exact Finset.disjoint_left.mp (slabs_disjoint σ Y he)
      (Finset.mem_sdiff.mp hx).1 (mem_gap.mp hr).1

theorem flat_band : ∀ v ∉ collar m Y false ∪ collar m Y true,
    v ∈ inside σ Y ↔ v ∈ rows m Y := by
  intro v hv
  have hh : v ∉ holes σ Y := by
    rw [← both_missing, mem_missing]
    rintro ⟨i, hi, hm⟩
    have hs : v ∈ i.support := Finset.mem_union_right _ hm
    apply hv
    rcases List.mem_append.mp hi with h | h
    · exact Finset.mem_union_left _ (side_collar σ Y false _ h hs)
    · exact Finset.mem_union_right _ (side_collar σ Y true _ h hs)
  simp [inside, hh]

end TNLean.PEPS.TorusPreparation
