/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.HeightPartition

/-!
# Placing both cuts without a divisibility assumption

Every sufficiently long segment splits into lengths from `t+1` to
`2(t+1)`. Either exterior may be shorter, even empty. Thus the existence
of a common partition requires only a lower bound on the prism height.
-/

@[expose] public section

open Finset ManyBody

namespace TNLean.MPS.AreaLaw.FilteredWires.Slabs

variable {L t b z : ℕ}

private theorem widths (t m : ℕ) :
    ∃ l : List ℕ, 0 < l.length ∧ l.sum = m ∧
      ∀ a ∈ l, a ≤ 2 * (t + 1) ∧ (t + 1 ≤ a ∨ l.length = 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m ≤ 2 * (t + 1)
    · exact ⟨[m], by simp, by simp, by simp [h]⟩
    obtain ⟨l, hl, hs, ha⟩ := ih (m - (t + 1)) (by omega)
    refine ⟨(t + 1) :: l, by simp, by rw [List.sum_cons, hs]; omega, ?_⟩
    intro a hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by omega, Or.inl le_rfl⟩
    refine ⟨(ha a hx).1, Or.inl ?_⟩
    rcases (ha a hx).2 with hh | hh
    · exact hh
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hh
    rw [List.mem_singleton] at hx
    simp only [List.sum_singleton] at hs
    omega

/-- No user-supplied cells or incidence data are needed for a prism. -/
theorem exists_partition (hb : b + t + 1 ≤ z) (hz : z ≤ L) :
    ∃ (n : ℕ) (o : Slabs (Fin n) L t), o.b = b ∧ o.d = z := by
  obtain ⟨p, hp, sp, wp⟩ := widths t b
  obtain ⟨m, hm, sm, wm⟩ := widths t (z - b)
  obtain ⟨u, hu, su, wu⟩ := widths t (L - z)
  let l := p ++ m ++ u
  have hl : l.sum = L := by simp only [l, List.sum_append, sp, sm, su]; omega
  have hr : p.length ≤ (p ++ m).length := by simp
  have he : (p ++ m).length < l.length := by simp [l, hu]
  have hw (i : Fin l.length) : l.get i ≤ 2 * (t + 1) := by
    have hi := List.get_mem l i
    simp only [l, List.mem_append] at hi
    rcases hi with (h | h) | h
    · exact (wp _ h).1
    · exact (wm _ h).1
    · exact (wu _ h).1
  have hd (i : Fin l.length) : t + 1 ≤ l.get i ∨ i.val = 0 ∨ i.val + 1 = l.length := by
    simp only [l, List.get_eq_getElem]
    by_cases h : i.val < (p ++ m).length
    · rw [List.getElem_append_left h]
      by_cases h' : i.val < p.length
      · rw [List.getElem_append_left h']
        exact (wp _ (List.getElem_mem _)).2.imp_right fun h₁ ↦ Or.inl (by omega)
      · rw [List.getElem_append_right (Nat.le_of_not_gt h')]
        left
        rcases (wm _ (List.getElem_mem _)).2 with ha | ha
        · exact ha
        have hsum : ∀ a ∈ m, t + 1 ≤ a := by
          obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp ha
          rw [hx, List.sum_singleton] at sm
          rw [hx]
          intro a h
          rw [List.mem_singleton] at h
          omega
        exact hsum _ (List.getElem_mem _)
    · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
      apply (wu _ (List.getElem_mem _)).2.imp_right
      intro h₁
      right
      have hi : i.val < (p ++ m).length + u.length :=
        lt_of_lt_of_eq i.isLt List.length_append
      exact Eq.trans (b := (p ++ m).length + u.length) (by omega) List.length_append.symm
  obtain ⟨o, ho, ho'⟩ := of_widths l hl hp hr he hw hd
  refine ⟨_, o, ?_, ?_⟩
  · rw [ho, show l = p ++ (m ++ u) from List.append_assoc .., List.take_left, sp]
  · rw [ho', show l = (p ++ m) ++ u from rfl, List.take_left, List.sum_append, sm, sp]
    omega

end TNLean.MPS.AreaLaw.FilteredWires.Slabs
