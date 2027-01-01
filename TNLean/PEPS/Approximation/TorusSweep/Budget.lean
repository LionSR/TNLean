/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Schedule

/-!
# Local energy budgets for parts of the circuit

An ordered subword using only checks in a region is controlled by
the energy on that region. This also works for the adjoint, hence
for the factor that will act on a bra.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

variable [Fintype ι]

/-- Energy of a subset of the effects. -/
noncomputable def budget (a : ι → E →L[ℂ] E) (S : Finset ι) (x : E) : ℝ :=
  RCLike.re ⟪x, (∑ i ∈ S, a i) x⟫_ℂ

omit [CompleteSpace E] [Fintype ι] in
theorem budget_eq_sum (a : ι → E →L[ℂ] E) (S : Finset ι) (x : E) :
    budget a S x = ∑ i ∈ S, RCLike.re ⟪x, a i x⟫_ℂ := by
  rw [budget, sum_apply, inner_sum, map_sum]

omit [CompleteSpace E] in
theorem Complete.cost_eq (h : Complete L) (a : ι → E →L[ℂ] E) (x : E) :
    cost a L.flatten x = budget a Finset.univ x := by
  classical
  have he : L.flatten.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i ↦ List.mem_toFinset.mpr (h.covers i)
  rw [cost, ← List.sum_toFinset a h.nodup, he]
  rfl

omit [CompleteSpace E] [Fintype ι] in
theorem Complete.cost_filter [DecidableEq ι] (h : Complete L)
    (a : ι → E →L[ℂ] E) (S : Finset ι) (x : E) :
    cost a (L.flatten.filter fun i ↦ decide (i ∈ S)) x = budget a S x := by
  have he : (L.flatten.filter fun i ↦ decide (i ∈ S)).toFinset = S := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, h.covers i, true_and, decide_eq_true_eq]
  rw [cost, ← List.sum_toFinset a (h.nodup.filter _), he]
  rfl

omit [Fintype ι] in
theorem Complete.subword (h : Complete L) (ha : Effects a) {S : Finset ι}
    (hs : s.Sublist (schedule L.flatten t)) (hi : ∀ i ∈ s, i ∈ S) (x : E) :
    ‖x - pass a s x‖ ^ 2 ≤ 2 * t * budget a S x := by
  classical
  rw [← h.cost_filter]
  exact ha.schedule_defect (sublist_restrict hs fun i h' ↦ decide_eq_true (hi i h')) x

omit [Fintype ι] in
theorem Complete.subword_star (h : Complete L) (ha : Effects a) {S : Finset ι}
    (hs : s.Sublist (schedule L.flatten t)) (hi : ∀ i ∈ s, i ∈ S) (x : E) :
    ‖x - (star (pass a s)) x‖ ^ 2 ≤ 2 * t * budget a S x := by
  classical
  let p (i : ι) := decide (i ∈ S)
  have hr := sublist_restrict (p := p) hs (fun i h' ↦ decide_eq_true (hi i h'))
  rw [← pass_reverse]
  exact (ha.sublist_defect hr.reverse x).trans_eq (by
    rw [cost_reverse, cost_schedule, h.cost_filter])

theorem Complete.output (h : Complete L) (ha : Effects a) (hd : Degree a d)
    (ht : 0 < t) (hx : ‖x‖ ≤ 1) :
    budget a Finset.univ ((roundTrip a L.flatten ^ t) x) ≤ ((d : ℝ) + 1) ^ 2 / t := by
  rw [← h.cost_eq, ← pass_schedule]
  exact filtered_cost_le ha hd h.nodup ht hx

end TNLean.PEPS.TorusSweep
