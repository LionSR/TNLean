/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Partition
public import TNLean.PEPS.Approximation.TorusHorizontal.Taper

/-!
# Three kinds of rectangle

The missing pieces are in cells along the two horizontal cuts.
For the two-family estimate, translate the column partition and
place a vertical wedge across each new boundary.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

/-- A horizontal band with room for two disjoint collars. -/
structure Rows (n h : ℕ) where
  start : ZMod n
  len : ℕ
  lower : 4 * h ≤ len
  upper : len + 4 * h ≤ n

variable {I : Type} (σ : Cells m h I) (Y : Rows n h)

include Y in
omit [NeZero n] in
theorem Rows.fits : 4 * h ≤ n := (Nat.le_add_left _ _).trans Y.upper

def Rows.line (c : Bool) : ZMod n :=
  if c then Y.start + ↑Y.len else Y.start

/-- Columns in a single cell and rows around one of the cuts. -/
def slab (p : Bool × I) : Box m n :=
  ⟨(σ.start p.2, Y.line p.1 - ↑(2 * h)), σ.len p.2, 4 * h, σ.fits _, Y.fits⟩

/-- The shifted cells span the entire retained band. -/
def slice (i : I) : Box m n :=
  ⟨(σ.mid i, Y.start), σ.len i, Y.len, σ.fits _, (Nat.le_add_right _ _).trans Y.upper⟩

/-- A vertical rectangle across a boundary of shifted cells.
The rows are confined to the flat part of the band. -/
def shield (i : I) : Box m n :=
  ⟨(σ.mid i - ↑(2 * h), Y.start + ↑h), 4 * h, Y.len - 2 * h,
    by have := σ.lower i; have := σ.fits i; omega,
    by have := Y.upper; omega⟩

/-- All rows of the band in every column. -/
def rows (m : ℕ) [NeZero m] (Y : Rows n h) : Finset (TorusVertex m n) :=
  Finset.univ.filter fun x ↦ (x.2 - Y.start).val < Y.len

variable {σ Y} {i : I} {p : Bool × I} {x : TorusVertex m n}

theorem mem_rows : x ∈ rows m Y ↔ (x.2 - Y.start).val < Y.len := by
  simp [rows]

theorem mem_slice : x ∈ (slice σ Y i).sites ↔
    (x.1 - σ.mid i).val < σ.len i ∧ (x.2 - Y.start).val < Y.len := by
  rw [Box.mem_sites]
  rfl

theorem mem_shield : x ∈ (shield σ Y i).sites ↔
    (x.1 - (σ.mid i - ↑(2 * h))).val < 4 * h ∧
    (h ≤ (x.2 - Y.start).val ∧ (x.2 - Y.start).val + h < Y.len) := by
  rw [Box.mem_sites]
  have := Y.lower
  have := Y.upper
  exact and_congr Iff.rfl ((advance_iff (r := h) (a := Y.start) (x := x.2)
    (l := Y.len - 2 * h) (by omega) (by omega)).trans (by omega))

end TNLean.PEPS.TorusHorizontal
