/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Torus.TorusLatticeGraph
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Opening a cycle with bandwidth two

Starting at a chosen center, order the sites `0, -1, 1, -2, 2, ...`.
A cyclic step changes the position in this list by at most two.
The construction is a permutation on the original sites, for both
even and odd lengths.
-/

@[expose] public section

namespace TNLean.PEPS.TorusInformation

variable {n : ℕ}

/-- Shorter of the two cyclic distances. -/
def arcGap (x y : ZMod n) : ℕ := (x - y).valMinAbs.natAbs

theorem arcGap_comm (x y : ZMod n) : arcGap x y = arcGap y x := by
  rw [arcGap, arcGap, ← neg_sub y x, ZMod.natAbs_valMinAbs_neg]

@[simp] theorem arcGap_self (x : ZMod n) : arcGap x x = 0 := by simp [arcGap]

@[simp] theorem arcGap_sub (x y c : ZMod n) :
    arcGap (x - c) (y - c) = arcGap x y := by
  simp [arcGap]

variable [NeZero n]

private theorem gap_of_le {x y : ZMod n} (h : x.val ≤ y.val) :
    arcGap x y = min (y.val - x.val) (n - (y.val - x.val)) := by
  have := y.val_lt
  rw [arcGap_comm, arcGap, ZMod.valMinAbs_def_pos, ZMod.val_sub h]
  split <;> omega

theorem arcGap_eq (x y : ZMod n) :
    arcGap x y = min (Nat.dist x.val y.val) (n - Nat.dist x.val y.val) := by
  rcases le_total x.val y.val with h | h
  · rw [Nat.dist_eq_sub_of_le h, gap_of_le h]
  · rw [arcGap_comm, Nat.dist_comm, Nat.dist_eq_sub_of_le h, gap_of_le h]

/-- Even positions on the increasing side, odd positions on the decreasing side. -/
def index (x : ZMod n) : Fin n :=
  ⟨min (2 * x.val) (2 * (n - x.val) - 1), by have := x.val_lt; omega⟩

theorem index_injective (n : ℕ) [NeZero n] : Function.Injective (index (n := n)) := by
  intro x y h
  have hx := x.val_lt
  have hy := y.val_lt
  apply ZMod.val_injective n
  simp only [index, Fin.mk.injEq] at h
  omega

/-- A linear order on the cycle, with the specified first site. -/
noncomputable def axis (c : ZMod n) : ZMod n ≃ Fin n :=
  Equiv.ofBijective (fun x ↦ index (x - c))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ sub_left_inj.mp (index_injective n h), by simp [ZMod.card]⟩)

theorem axis_val (c x : ZMod n) :
    (axis c x).val = min (2 * (x - c).val) (2 * (n - (x - c).val) - 1) := rfl

/-- The sharp Lipschitz constant for cycles of arbitrary length. -/
theorem axis_dist (c x y : ZMod n) :
    Nat.dist (axis c x).val (axis c y).val ≤ 2 * arcGap x y := by
  rw [← arcGap_sub x y c, arcGap_eq, axis_val, axis_val]
  have hx := (x - c).val_lt
  have hy := (y - c).val_lt
  unfold Nat.dist
  omega

end TNLean.PEPS.TorusInformation
