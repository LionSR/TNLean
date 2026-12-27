/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Torus.TorusLatticeGraph
import Mathlib.Tactic.Abel

/-!
# Integrating a current on the periodic square lattice

The two seam sums are the only obstructions to writing a conserved current
as the differences of a periodic dual spin. Integration uses only addition
and subtraction, including at composite modulus.
-/

@[expose] public section

namespace TNLean.PEPS.ColouredCurrent

variable {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]

omit [AddCommGroup A] in
private theorem constant_of_periodic {f : ZMod n → A} (h : ∀ x, f x = f (x - 1))
    (x y : ZMod n) : f x = f y := by
  have ha (i : ℕ) : f i = f 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.cast_succ, h, add_sub_cancel_right, ih]
  simpa using (ha x.val).trans (ha y.val).symm

private theorem sum_difference (f : ZMod n → A) :
    (∑ i, (f i - f (i - 1))) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.subRight 1) f).symm

variable [Fact (1 < n)]

private theorem primitive {f : ZMod n → A} (h : ∑ i, f i = 0) :
    ∃ g : ZMod n → A, g (-1) = 0 ∧ ∀ i, g i - g (i - 1) = f i := by
  let S (i : ZMod n) := Finset.univ.filter fun j : ZMod n ↦ j.val ≤ i.val
  have he : S (-1) = Finset.univ := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      rw [ZMod.val_neg_one]
      exact Nat.le_of_lt_succ j.val_lt
  let g (i : ZMod n) := ∑ j ∈ S i, f j
  have h0 : g (-1) = 0 := by rw [show g (-1) = ∑ j ∈ S (-1), f j from rfl, he, h]
  refine ⟨g, h0, fun i ↦ ?_⟩
  by_cases hi : i = 0
  · subst i
    have hs : S 0 = {0} := by ext j; simp [S, ZMod.val_eq_zero]
    rw [zero_sub, h0, sub_zero]
    simp [g, hs]
  · have hp : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero _).mp hi)
    have hv : (i-1).val = i.val - 1 := by
      rw [ZMod.val_sub (by rw [ZMod.val_one]; exact hp), ZMod.val_one]
    have hs : S i = insert i (S (i - 1)) := by
      ext j
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hv,
        ← (ZMod.val_injective n).eq_iff (a := j) (b := i)]
      omega
    have hn : i ∉ S (i - 1) := by simp [S, hv]; omega
    simp only [g, hs, Finset.sum_insert hn, add_sub_cancel_right]

local notation "T" => TorusVertex n n

/-- Horizontal edges carry differences of the dual spins above and below. -/
def horizontal (s : T → A) (u : T) : A := s u - s (u.1, u.2 - 1)

/-- Vertical edges carry differences of the dual spins on the right and left. -/
def vertical (s : T → A) (u : T) : A := s u - s (u.1 - 1, u.2)

/-- Conservation at every vertex, in the orientation of `torusLegRep`. -/
def Conserved (h v : T → A) : Prop :=
  ∀ x y, v (x,y) - v (x,y-1) = h (x,y) - h (x-1,y)

/-- The two periods dual to the twists in `torusGClosure`. -/
def periods (h v : T → A) : A × A := (∑ x, v (x,-1), ∑ y, h (-1,y))

omit [Fact (1 < n)] [NeZero n] in
theorem conserved_difference (s : T → A) : Conserved (horizontal s) (vertical s) := by
  intro x y
  simp only [vertical, horizontal]
  abel

omit [Fact (1 < n)] in
theorem periods_difference (s : T → A) : periods (horizontal s) (vertical s) = 0 :=
  Prod.ext (sum_difference (fun x ↦ s (x,-1))) (sum_difference (fun y ↦ s (-1,y)))

/-- Every zero-period conserved current comes from periodic dual spins. -/
theorem exists_potential {h v : T → A} (hc : Conserved h v) (hp : periods h v = 0) :
    ∃ s : T → A, horizontal s = h ∧ vertical s = v := by
  obtain ⟨a, _, ha⟩ := primitive (f := fun x ↦ v (x,-1)) (congrArg Prod.fst hp)
  have hz (x : ZMod n) : ∑ y, h (x,y) = 0 := by
    refine Eq.trans (constant_of_periodic (f := fun i ↦ ∑ y, h (i,y)) ?_ x (-1))
      (congrArg Prod.snd hp)
    intro i
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← hc i]
    exact sum_difference (fun j ↦ v (i,j))
  choose b hb db using fun x ↦ primitive (f := fun y ↦ h (x,y)) (hz x)
  let s : T → A := fun u ↦ a u.1 + b u.1 u.2
  have hh : horizontal s = h := by
    ext ⟨x,y⟩
    simp [horizontal, s, add_sub_add_left_eq_sub, db]
  have hs := conserved_difference s
  rw [hh] at hs
  refine ⟨s, hh, ?_⟩
  funext ⟨x,y⟩
  have hd (j) : vertical s (x,j) - v (x,j) = vertical s (x,j-1) - v (x,j-1) := by
    rw [sub_eq_sub_iff_sub_eq_sub, hs, hc]
  refine sub_eq_zero.mp ((constant_of_periodic (f := fun j ↦ vertical s (x,j) - v (x,j))
    hd y (-1)).trans ?_)
  simp [vertical, s, hb, ha]

omit [Fact (1 < n)] in
/-- Two representatives of the same currents differ by one global colour shift. -/
theorem shift_of_same_current {s t : T → A}
    (hh : horizontal s = horizontal t) (hv : vertical s = vertical t) :
    ∃ c, ∀ u, s u - t u = c := by
  refine ⟨s (0,0) - t (0,0), ?_⟩
  rintro ⟨x,y⟩
  refine Eq.trans (constant_of_periodic (f := fun i ↦ s (i,y) - t (i,y))
      (fun i ↦ sub_eq_sub_iff_sub_eq_sub.mpr (congrFun hv (i,y))) x 0)
    (constant_of_periodic (f := fun j ↦ s (0,j) - t (0,j))
      (fun j ↦ sub_eq_sub_iff_sub_eq_sub.mpr (congrFun hh (0,j))) y 0)

end TNLean.PEPS.ColouredCurrent
