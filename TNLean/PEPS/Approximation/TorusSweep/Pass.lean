/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Step

/-!
# Ordered tests and low-energy vectors

Read a list in matrix multiplication order. The rightmost test
acts first. An arbitrary sublist moves a vector by at most the
square root of the initial total energy.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

/-- Product of retained branches in the prescribed order. -/
noncomputable def pass (a : ι → E →L[ℂ] E) (l : List ι) : E →L[ℂ] E :=
  (l.map fun i ↦ gate (a i)).prod

/-- Total energy in a list of tests, counted with multiplicity. -/
noncomputable def cost (a : ι → E →L[ℂ] E) (l : List ι) (x : E) : ℝ :=
  RCLike.re ⟪x, (l.map a).sum x⟫_ℂ

@[simp] theorem pass_nil (a : ι → E →L[ℂ] E) : pass a [] = 1 := rfl

theorem pass_cons (a : ι → E →L[ℂ] E) (i : ι) (l : List ι) :
    pass a (i :: l) = gate (a i) * pass a l := rfl

theorem pass_append (a : ι → E →L[ℂ] E) (l s : List ι) :
    pass a (l ++ s) = pass a l * pass a s := by
  simp only [pass, List.map_append, List.prod_append]

theorem pass_reverse (a : ι → E →L[ℂ] E) (l : List ι) :
    pass a l.reverse = star (pass a l) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.reverse_cons, pass_append, ih, pass_cons, pass_nil, mul_one, pass_cons, star_mul,
      show star (gate (a i)) = gate (a i) from (gate_nonneg (a i)).isSelfAdjoint]

omit [CompleteSpace E] in
@[simp] theorem cost_nil (a : ι → E →L[ℂ] E) (x : E) : cost a [] x = 0 := by
  simp [cost]

omit [CompleteSpace E] in
theorem cost_cons (a : ι → E →L[ℂ] E) (i : ι) (l : List ι) (x : E) :
    cost a (i :: l) x = RCLike.re ⟪x, a i x⟫_ℂ + cost a l x := by
  simp only [cost, List.map_cons, List.sum_cons, add_apply, inner_add_right, map_add]

omit [CompleteSpace E] in
theorem cost_append (a : ι → E →L[ℂ] E) (l s : List ι) (x : E) :
    cost a (l ++ s) x = cost a l x + cost a s x := by
  simp only [cost, List.map_append, List.sum_append, add_apply, inner_add_right, map_add]

omit [CompleteSpace E] in
theorem cost_reverse (a : ι → E →L[ℂ] E) (l : List ι) (x : E) :
    cost a l.reverse x = cost a l x := by simp only [cost, List.map_reverse, List.sum_reverse]

theorem Effects.cost_mono (h : Effects a) (hs : s.Sublist l) (x : E) :
    cost a s x ≤ cost a l x := by
  induction hs with
  | slnil => exact le_rfl
  | cons i _ ih =>
    rw [cost_cons]
    exact ih.trans (le_add_of_nonneg_left (energy_nonneg (h.nonneg i) _))
  | cons_cons i _ ih =>
    rw [cost_cons, cost_cons]
    exact add_le_add le_rfl ih

theorem Effects.cost_nonneg (h : Effects a) (l : List ι) (x : E) : 0 ≤ cost a l x := by
  simpa using h.cost_mono (List.nil_sublist l) x

theorem Effects.pass_apply_le (h : Effects a) (l : List ι) (x : E) :
    ‖pass a l x‖ ≤ ‖x‖ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [pass_cons, mul_apply_eq_comp]
    exact ((gate (a i)).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (gate_norm (h.nonneg _) (h.le_one _))).trans ih)

theorem Effects.pass_norm (h : Effects a) (l : List ι) : ‖pass a l‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun x ↦ by simpa using h.pass_apply_le l x

/-- A low-energy reference is nearly unchanged by every ordered
sublist, with no factor depending on the length or overlap degree. -/
theorem Effects.sublist_defect (h : Effects a) (hs : s.Sublist l) (x : E) :
    ‖x - pass a s x‖ ^ 2 ≤ cost a l x := by
  refine le_trans ?_ (h.cost_mono hs x)
  clear hs
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [pass_cons, mul_apply_eq_comp, cost_cons, add_comm]
    exact (gate_step (h.nonneg i) (h.le_one i) x _).trans (add_le_add ih le_rfl)

end TNLean.PEPS.TorusSweep
