/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Pass

/-!
# Detection with an arbitrary schedule

The analytic estimate is QICLean's positive-contraction detectability
lemma. This file identifies its numerical ordering with a list of
labels and bounds the count by the degree on the original labels.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

/-- At most `d` other tests can fail to commute with a given one.
An upper bound by geometric neighbours is sufficient. -/
def Degree (a : ι → E →L[ℂ] E) (d : ℕ) : Prop :=
  ∀ i, ∃ s : Finset ι, s.card ≤ d ∧ ∀ j, j ≠ i → j ∉ s → Commute (a i) (a j)

private noncomputable def enumeration (a : ι → E →L[ℂ] E) (l : List ι) (i : ℕ) :=
  if hi : i < l.length then a l[i] else 0

private theorem enumerate_prefix (a : ι → E →L[ℂ] E) (l : List ι)
    {m : ℕ} (hm : m ≤ l.length) :
    (∑ i ∈ Finset.range m, enumeration a l i) = ((l.take m).map a).sum ∧
    sqrtComplementProd (enumeration a l) m = pass a (l.take m).reverse := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hs, hp⟩ := ih (Nat.le_of_succ_le hm)
    have h : m < l.length := hm
    rw [Finset.sum_range_succ, hs, sqrtComplementProd_succ, hp,
      List.take_succ_eq_append_getElem h]
    rw [enumeration, dite_eq_left h, List.map_append, List.sum_append, List.reverse_append]
    exact ⟨by simp, rfl⟩

open scoped Classical in
omit [CompleteSpace E] in
private theorem Degree.enumerated (hd : Degree a d) (hn : l.Nodup)
    (i : ℕ) (hi : i < l.length) :
    ((Finset.range l.length).filter (fun j ↦
      j ≠ i ∧ ¬Commute (enumeration a l i) (enumeration a l j))).card ≤ d := by
  obtain ⟨s, hs, he⟩ := hd l[i]
  let f (j : ℕ) := if h : j < l.length then l[j] else l[i]
  refine (Finset.card_le_card_of_injOn (t := s) f ?_ ?_).trans hs
  · intro j hj
    obtain ⟨hj, hne, hnc⟩ := Finset.mem_filter.mp hj
    have hj' := Finset.mem_range.mp hj
    rw [enumeration, dite_eq_left hi, enumeration, dite_eq_left hj'] at hnc
    by_contra h
    apply hnc
    change f j ∉ s at h
    exact he l[j] (mt hn.getElem_inj_iff.mp hne) (by simpa only [f, dite_eq_left hj'] using h)
  · intro j hj k hk h
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    simp only [f, dite_eq_left hj', dite_eq_left hk'] at h
    exact hn.getElem_inj_iff.mp h

/-- The post-sweep energy is paid for by the loss of squared norm,
with no assumption on a common ground space. -/
theorem detect (ha : Effects a) (hd : Degree a d) (hn : l.Nodup) (x : E) :
    cost a l (pass a l x) ≤ ((d : ℝ) + 1) ^ 2 * (‖x‖ ^ 2 - ‖pass a l x‖ ^ 2) := by
  have he := re_inner_sum_sqrtComplementProd_le (k := enumeration a l.reverse)
    (m := l.reverse.length)
    (fun i hi ↦ by rw [enumeration, dite_eq_left hi]; exact ha.nonneg _)
    (fun i hi ↦ by rw [enumeration, dite_eq_left hi]; exact ha.le_one _)
    (hd.enumerated (List.nodup_reverse.mpr hn)) x
  obtain ⟨hs, hp⟩ := enumerate_prefix a l.reverse le_rfl
  rw [hs, hp, List.take_length, List.reverse_reverse, List.map_reverse, List.sum_reverse] at he
  exact he

end TNLean.PEPS.TorusSweep
