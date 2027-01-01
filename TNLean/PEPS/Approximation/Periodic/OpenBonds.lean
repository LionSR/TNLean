/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.PatchRule

/-!
# Reading open-square edge indices in the four-leg convention

At the top and right borders there is no outgoing edge. Its place
in the pair holds a fixed default. The incident-edge convention of
the native PEPS and the four data arguments of the patch rule give
the same label at either endpoint of each actual edge.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.Approximation.Periodic

namespace OpenBonds

abbrev Bonds (m : ℕ) := Edge (squareLatticeGraph m m)
abbrev ArrayAt (m : ℕ) (α : Type) := Point m → α × α

variable {m : ℕ} {α : Type}

def write (z : α) (f : Bonds m → α) (p : Point m) : α × α :=
  (if h : p.2.val + 1 < m then f (squareLatticeUpEdge p.1.val p.2.val p.1.isLt h) else z,
    if h : p.1.val + 1 < m then f (squareLatticeRightEdge p.1.val p.2.val h p.2.isLt) else z)

/-- The terminal slots of the array have no corresponding open edge. -/
def Ends (z : α) (p : Point m) (u : α × α) : Prop :=
  (¬ p.2.val + 1 < m → u.1 = z) ∧ (¬ p.1.val + 1 < m → u.2 = z)

theorem ends_write (z : α) (f : Bonds m → α) (p : Point m) : Ends z p (write z f p) :=
  ⟨fun h ↦ dite_eq_right h, fun h ↦ dite_eq_right h⟩

def read (u : ArrayAt m α) (e : Bonds m) : α :=
  if e.val.1.2 = e.val.2.2 then (u e.val.1).2 else (u e.val.1).1

@[simp]
theorem read_write (z : α) (f : Bonds m → α) : read (write z f) = f := by
  funext e
  rcases squareLatticeEdge_horizontal_or_vertical e with h | h
  · have he := horizontalSquareLatticeEdge_coords e h
    have ht : e.val.1.1.val + 1 < m := he.2.trans_lt e.val.2.1.isLt
    simp only [read, ite_eq_left he.1, write, dite_eq_left ht]
    exact congrArg f (horizontalSquareLatticeEdge_eq_rightEdge e h).symm
  · have he := verticalSquareLatticeEdge_coords e h
    have hd : e.val.1.2 ≠ e.val.2.2 := by omega
    have ht : e.val.1.2.val + 1 < m := he.2.trans_lt e.val.2.2.isLt
    simp only [read, ite_eq_right hd, write, dite_eq_left ht]
    exact congrArg f (verticalSquareLatticeEdge_eq_upEdge e h).symm

theorem write_read {z : α} {u : ArrayAt m α} (h : ∀ p, Ends z p (u p)) :
    write z (read u) = u := by
  funext p
  refine Prod.ext ?_ ?_
  · dsimp only [write]
    split
    · rename_i hy
      have hne : p.2 ≠ (⟨p.2.val + 1, hy⟩ : Fin m) := by
        intro he
        have := congrArg Fin.val he
        simp at this
      exact ite_eq_right hne
    · exact ((h p).1 ‹_›).symm
  · dsimp only [write]
    split
    · exact ite_eq_left (rfl : p.2 = p.2)
    · exact ((h p).2 ‹_›).symm

/-- Read from the four arguments on an incident edge. -/
def localRead (p : Point m) (u : α × α) (d l : α) (i : IncidentEdge (squareLatticeGraph m m) p) :
    α :=
  if i.val.val.1.2 = i.val.val.2.2 then
    if i.val.val.1 = p then u.2 else l
  else if i.val.val.1 = p then u.1 else d

/-- Local reading agrees with the global edge labelling, including the
replacement of the two missing incoming indices on the boundary. -/
theorem incident (z : α) (u : ArrayAt m α) (p : Point m)
    (i : IncidentEdge (squareLatticeGraph m m) p) :
    localRead p (u p)
      (if p.2.val = 0 then z else (u (p.1, Patch.prior p.2)).1)
      (if p.1.val = 0 then z else (u (Patch.prior p.1, p.2)).2) i = read u i.val := by
  rcases i with ⟨e, h⟩
  rcases h with rfl | rfl
  · simp [localRead, read]
  have hn : e.val.1 ≠ e.val.2 := (squareLatticeGraph m m).ne_of_adj e.property.2
  rcases squareLatticeEdge_horizontal_or_vertical e with h | h
  · have he := horizontalSquareLatticeEdge_coords e h
    have hd : e.val.2.1.val ≠ 0 := by omega
    have hp : Patch.prior e.val.2.1 = e.val.1.1 := by
      apply Fin.ext
      simp only [Patch.prior]
      omega
    simp only [localRead, he.1, ite_true, ite_eq_right hn, ite_eq_right hd, read, hp]
    rw [← he.1]
  · have he := verticalSquareLatticeEdge_coords e h
    have hd : e.val.2.2.val ≠ 0 := by omega
    have hy : e.val.1.2 ≠ e.val.2.2 := by omega
    have hp : Patch.prior e.val.2.2 = e.val.1.2 := by
      apply Fin.ext
      simp only [Patch.prior]
      omega
    simp only [localRead, ite_eq_right hy, ite_eq_right hn, ite_eq_right hd, read, hp]
    rw [← he.1]

end OpenBonds

end TNLean.PEPS.Approximation.Periodic
