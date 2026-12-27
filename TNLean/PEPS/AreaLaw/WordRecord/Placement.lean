/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Vertical moves of ordered particles

Fix the particle words in all columns, before inverse pairs are removed.
A monomer is one particle, and so is a domino shared by two columns.
Consecutive particles impose inequalities on the heights of these particles.

A single particle may move by one level whenever the new heights still
satisfy all inequalities. The resulting graph is connected whenever it
has a vertex. In particular the weighted move equations determine every
amplitude from one coefficient, even when the weights vary with height.
-/

@[expose] public section

open Finset

namespace WordRecord

variable {P : Type*}

/-- Heights in `[1,R]` increasing along the precedence relation `E`.
Any such placement witnesses acyclicity of `E`. -/
abbrev Placement (E : P → P → Prop) (R : ℕ) :=
  {h : P → ℕ // (∀ i, 1 ≤ h i ∧ h i ≤ R) ∧ ∀ i j, E i j → h i < h j}

namespace Placement

/-- Two placements are adjacent if exactly one particle moves by one level. -/
def moves (E : P → P → Prop) (R : ℕ) : SimpleGraph (Placement E R) where
  Adj x y := ∃ i, (x.val i + 1 = y.val i ∨ y.val i + 1 = x.val i) ∧ ∀ j, j ≠ i → x.val j = y.val j
  symm.symm := by
    rintro x y ⟨i, hi, h⟩
    exact ⟨i, hi.symm, fun j hj ↦ (h j hj).symm⟩
  loopless.irrefl := by
    rintro x ⟨i, hi, _⟩
    omega

variable {E : P → P → Prop} {R : ℕ} [Finite P]

private theorem reachable_of_le (x y : Placement E R) (hle : y ≤ x) :
    (moves E R).Reachable x y := by
  classical
  let := Fintype.ofFinite P
  induction x using (measure fun z : Placement E R ↦ ∑ i, z.val i).wf.induction with
  | h x ih =>
    let s := univ.filter fun i ↦ y.val i < x.val i
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmin⟩ := s.exists_min_image x.val hs
      have hi' := (mem_filter.mp hi).2
      let z := Function.update x.val i (x.val i - 1)
      have hzi : z i = x.val i - 1 := Function.update_self ..
      have heq {j : P} (hj : j ≠ i) : z j = x.val j := Function.update_of_ne hj ..
      have hyz (j : P) : y.val j ≤ z j := by
        by_cases hj : j = i
        · subst j
          exact hzi.symm ▸ Nat.le_sub_one_of_lt hi'
        · exact (hle j).trans_eq (heq hj).symm
      have hzx (j : P) : z j ≤ x.val j := by
        by_cases hj : j = i <;> simp [z, hj]
      have hstrict (j k : P) (hjk : E j k) : z j < z k := by
        apply lt_of_le_of_lt (hzx j)
        by_cases hk : k = i
        · subst k
          have hji := x.property.2 _ _ hjk
          have hnot : ¬y.val j < x.val j := fun h ↦
            (not_le_of_gt hji) (hmin j (mem_filter.mpr ⟨mem_univ _, h⟩))
          exact ((le_of_not_gt hnot).trans_lt (y.property.2 _ _ hjk)).trans_le (hyz i)
        · exact (x.property.2 _ _ hjk).trans_eq (heq hk).symm
      let u : Placement E R := ⟨z, fun j ↦ ⟨(y.property.1 j).1.trans (hyz j),
        (hzx j).trans (x.property.1 j).2⟩, hstrict⟩
      have hstep : u.val i + 1 = x.val i := by
        change z i + 1 = _
        rw [hzi, Nat.sub_add_cancel (Nat.one_le_of_lt hi')]
      have hadj : (moves E R).Adj x u :=
        ⟨i, .inr hstep, fun j hj ↦ (heq hj).symm⟩
      apply hadj.reachable.trans
      exact ih u (sum_lt_sum (fun j _ ↦ hzx j) ⟨i, mem_univ _, Nat.lt_of_succ_le hstep.le⟩) hyz
    · have hxy : x ≤ y := fun j ↦ le_of_not_gt fun h ↦
        hs ⟨j, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      rw [le_antisymm hxy hle]

/-- Every pair of placements can be joined by legal single-particle moves,
by lowering each to their pointwise minimum. -/
theorem preconnected_moves (E : P → P → Prop) (R : ℕ) : (moves E R).Preconnected := by
  intro x y
  let z : Placement E R := ⟨fun i ↦ min (x.val i) (y.val i),
    fun i ↦ ⟨le_min (x.property.1 i).1 (y.property.1 i).1,
      (min_le_left _ _).trans (x.property.1 i).2⟩,
    fun i j h ↦ lt_min ((min_le_left _ _).trans_lt (x.property.2 i j h))
      ((min_le_right _ _).trans_lt (y.property.2 i j h))⟩
  exact (reachable_of_le x z (fun _ ↦ min_le_left _ _)).trans
    (reachable_of_le y z (fun _ ↦ min_le_right _ _)).symm

/-- For nonvanishing weights on a nonempty set of placements, the solutions
of the weighted move equations are exactly the scalar multiples of the
weight vector. In particular, positive products of local particle weights
give a one-dimensional common kernel in each fixed particle order. -/
theorem move_equations_iff [Nonempty (Placement E R)] {K : Type*} [Field K]
    (w ψ : Placement E R → K) (hw : ∀ x, w x ≠ 0) :
    (∀ x y, (moves E R).Adj x y → ψ x * w y = ψ y * w x) ↔
      ∃! c : K, ∀ x, ψ x = c * w x := by
  constructor
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty (Placement E R)›
    refine ⟨ψ x₀ / w x₀, ?_, fun c hc ↦ (eq_div_iff (hw x₀)).mpr (hc x₀).symm⟩
    intro x
    apply (div_eq_iff (hw x)).mp
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (preconnected_moves E R x₀ x)
    induction hr with
    | refl => rfl
    | @tail u v _ huv ih => exact ((div_eq_div_iff (hw u) (hw v)).mpr (h u v huv)).symm.trans ih
  · rintro ⟨c, hc, _⟩ x y _
    rw [hc x, hc y, mul_assoc, mul_assoc, mul_comm (w x)]

end Placement

end WordRecord
