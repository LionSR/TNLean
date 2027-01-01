/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Projection.Fold
public import QICLean.ManyBody.Sites.Lattice.Rectangle

/-!
# The fold does not lengthen a path

A horizontal or vertical step becomes one open-grid edge or a
stationary step. This includes the wrap at the identified sides.
-/

@[expose] public section

open ManyBody Matrix
open TNLean.PEPS.Approximation.Periodic
open scoped ComplexConjugate

namespace TNLean.PEPS.Approximation.Projection

namespace Fold

variable {m : ℕ} [NeZero m]

/-- The physical site that holds a given spin. -/
def owner (u : Site (2 * m)) : Point m := ((site m).symm u).1

theorem owner_site (p : Point m) (s : Sheet) : owner (site m (p, s)) = p := by
  rw [owner, Equiv.symm_apply_apply]

private def coord (x : ZMod (2 * m)) : Fin m := ((axis m).symm x).1

private theorem coord_eq (x : ZMod (2 * m)) :
    (coord x).val = min x.val (2 * m - 1 - x.val) := by
  change ((reflect m).symm ⟨x.val, x.val_lt⟩).1.val = _
  simp only [reflect, Equiv.coe_fn_symm_mk]
  split <;> dsimp only <;> omega

private theorem step (x : ZMod (2 * m)) :
    (coord x).val + 1 = (coord (x + 1)).val ∨
    (coord (x + 1)).val + 1 = (coord x).val ∨ coord x = coord (x + 1) := by
  have hm := NeZero.pos m
  have hx := x.val_lt
  have h := ZMod.val_one'' (n := 2 * m) (by omega)
  rw [Fin.ext_iff, coord_eq, coord_eq]
  by_cases hv : x.val + 1 < 2 * m
  · rw [ZMod.val_add_of_lt (by omega), h]
    omega
  · rw [ZMod.val_add_of_le (by omega), h]
    omega

private theorem right (x y : ZMod (2 * m)) :
    (squareLatticeGraph m m).edist (owner (x, y)) (owner (x + 1, y)) ≤ 1 := by
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  change (squareLatticeGraph m m).Adj (coord x, coord y) (coord (x + 1), coord y) ∨
    (coord x, coord y) = (coord (x + 1), coord y)
  rcases step x with h | h | h
  · exact Or.inl (Or.inl ⟨rfl, Or.inl h⟩)
  · exact Or.inl (Or.inl ⟨rfl, Or.inr h⟩)
  · exact Or.inr (Prod.ext h rfl)

private theorem up (x y : ZMod (2 * m)) :
    (squareLatticeGraph m m).edist (owner (x, y)) (owner (x, y + 1)) ≤ 1 := by
  apply SimpleGraph.edist_le_one_iff_adj_or_eq.mpr
  change (squareLatticeGraph m m).Adj (coord x, coord y) (coord x, coord (y + 1)) ∨
    (coord x, coord y) = (coord x, coord (y + 1))
  rcases step y with h | h | h
  · exact Or.inl (Or.inr ⟨rfl, Or.inl h⟩)
  · exact Or.inl (Or.inr ⟨rfl, Or.inr h⟩)
  · exact Or.inr (Prod.ext rfl h)

private theorem along_line {U : Type} (G : SimpleGraph U) (a : ℕ → U)
    (h : ∀ i, G.edist (a i) (a (i + 1)) ≤ 1) (k : ℕ) :
    G.edist (a 0) (a k) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact SimpleGraph.edist_triangle.trans (add_le_add ih (h k))

theorem owner_offset (u : Site (2 * m)) (a b : ℕ) :
    (squareLatticeGraph m m).edist (owner u)
      (owner (u + ((a : ZMod (2 * m)), (b : ZMod (2 * m))))) ≤ ↑(a + b) := by
  obtain ⟨x, y⟩ := u
  let X := x + (a : ZMod (2 * m))
  have hh := along_line (squareLatticeGraph m m) (fun i ↦ owner (x + (i : ZMod (2 * m)), y))
    (by
      intro i
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using
        right (x + (i : ZMod (2 * m))) y) a
  have hv := along_line (squareLatticeGraph m m) (fun i ↦ owner (X, y + (i : ZMod (2 * m))))
    (by
      intro i
      simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using up X (y + (i : ZMod (2 * m)))) b
  simp only [Nat.cast_zero, add_zero] at hh hv
  rw [Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add hh hv)

end Fold

end TNLean.PEPS.Approximation.Projection
