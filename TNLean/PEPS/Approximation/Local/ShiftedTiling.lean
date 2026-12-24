/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Lattice.Square
public import Mathlib.Data.ZMod.Basic

/-!
# Shifted rectangular tiles in an open square

On either axis a branch with shift `t` has complete blocks of length `m` starting at
`t, t+m, …`. Attach the initial fragment to the first block and the terminal fragment to the
last. Products of these intervals give the tiles. An explicit rectangle inside each complete
block supplies physical sites for purification.

Local PEPS approximations on an open square, Sections II–III and Appendix A.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m w : ℕ} [NeZero m]

/-- The complete blocks before attaching the two end fragments. -/
abbrev AxisIndex (L : ℕ) (t : ZMod m) := Fin ((L - t.val) / m)

/-- Start of the complete block inside an axis interval. -/
def anchor (t : ZMod m) (i : AxisIndex L t) : ℕ := t.val + i.val * m

/-- Left endpoint after attaching the initial fragment. -/
def left (t : ZMod m) (i : AxisIndex L t) : ℕ := if i.val = 0 then 0 else anchor t i

/-- Exclusive right endpoint after attaching the terminal fragment. -/
def right (t : ZMod m) (i : AxisIndex L t) : ℕ :=
  if i.val + 1 = (L - t.val) / m then L else anchor t i + m

private theorem anchor_add_le (t : ZMod m) (i : AxisIndex L t) : anchor t i + m ≤ L := by
  have h := (Nat.le_div_iff_mul_le (NeZero.pos m)).mp (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h
  have ht : t.val ≤ L := by
    by_contra hh
    have hz : L - t.val = 0 := by omega
    have hi := i.isLt
    simp [hz] at hi
  unfold anchor
  omega

/-- Every merged interval contains its complete block and stays on the original axis. -/
theorem core_bounds (t : ZMod m) (i : AxisIndex L t) :
    left t i ≤ anchor t i ∧ anchor t i + m ≤ right t i ∧ right t i ≤ L := by
  have h := anchor_add_le t i
  simp only [left, right]
  split_ifs <;> omega

/-- Both side lengths of every tile lie between `m` and `3m`, including boundary tiles. -/
theorem side_bounds (t : ZMod m) (i : AxisIndex L t) :
    m ≤ right t i - left t i ∧ right t i - left t i ≤ 3 * m := by
  obtain ⟨h₁, h₂, _⟩ := core_bounds t i
  constructor
  · omega
  have ht := t.val_lt
  have hc := anchor_add_le t i
  have hlast (h : i.val + 1 = (L - t.val) / m) : L < anchor t i + 2 * m := by
    have hdiv := Nat.mod_add_div (L - t.val) m
    rw [← h, Nat.mul_comm m _, Nat.succ_mul] at hdiv
    have hmod := Nat.mod_lt (L - t.val) (NeZero.pos m)
    unfold anchor at *
    omega
  unfold left right
  split_ifs with h₃ h₄ h₄
  · have := hlast h₃
    simp [anchor, h₄] at this
    omega
  · have := hlast h₃
    omega
  · simp [anchor, h₄]
    omega
  · omega

/-- A large square has a complete block for each shift. -/
theorem axisIndex_pos (hL : 3 * m ≤ L) (t : ZMod m) : 0 < (L - t.val) / m := by
  apply Nat.div_pos _ (NeZero.pos m)
  have := t.val_lt
  omega

/-- The interval containing coordinate `x`. The truncations attach the end fragments. -/
def locate (hL : 3 * m ≤ L) (t : ZMod m) (x : Fin L) : AxisIndex L t :=
  ⟨min ((x.val - t.val) / m) ((L - t.val) / m - 1),
    lt_of_le_of_lt (min_le_right ..) (by have := axisIndex_pos hL t; omega)⟩

/-- Membership in a merged interval determines its index uniquely. -/
theorem locate_eq_iff (hL : 3 * m ≤ L) (t : ZMod m) (x : Fin L) (i : AxisIndex L t) :
    locate hL t x = i ↔ left t i ≤ x.val ∧ x.val < right t i := by
  have hm := NeZero.pos m
  have hi := i.isLt
  have hx := x.isLt
  have hlow : i.val ≤ (x.val - t.val) / m ↔ i.val = 0 ∨ anchor t i ≤ x.val := by
    rw [Nat.le_div_iff_mul_le hm]
    unfold anchor
    by_cases h : i.val = 0
    · simp [h]
    · have := Nat.mul_pos (Nat.pos_of_ne_zero h) hm
      omega
  have hhigh : (x.val - t.val) / m ≤ i.val ↔ x.val < anchor t i + m := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hm, Nat.succ_mul]
    unfold anchor
    omega
  rw [Fin.ext_iff]
  change min _ _ = i.val ↔ _
  rw [le_antisymm_iff, min_le_iff, le_min_iff, hlow, hhigh]
  unfold left right
  split_ifs <;> omega

/-- The rectangular tile indexed by the two merged axis intervals. -/
def tile (t : ZMod m) (i j : AxisIndex L t) : Finset (SquareLatticeVertex L L) :=
  Finset.univ.filter fun v ↦ left t i ≤ v.1.val ∧ v.1.val < right t i ∧
    left t j ≤ v.2.val ∧ v.2.val < right t j

/-- The actual rectangles partition the open square. -/
theorem mem_tile_iff (hL : 3 * m ≤ L) (t : ZMod m) (i j : AxisIndex L t)
    (v : SquareLatticeVertex L L) :
    v ∈ tile t i j ↔ locate hL t v.1 = i ∧ locate hL t v.2 = j := by
  simp [tile, locate_eq_iff, and_assoc]

/-- The original physical site storing register column `a` and row `b` of a tile.
Offset zero is reserved for the markers. -/
def registerSite (hw : w < m) (t : ZMod m) (i j : AxisIndex L t)
    (p : Fin (m - 1) × Fin w) : SquareLatticeVertex L L :=
  (⟨anchor t i + (p.1.val + 1), by have := anchor_add_le t i; have := p.1.isLt; omega⟩,
   ⟨anchor t j + (p.2.val + 1), by have := anchor_add_le t j; have := p.2.isLt; omega⟩)

/-- The purification register is a set of sites of its own tile. -/
def register (hw : w < m) (t : ZMod m) (i j : AxisIndex L t) :=
  Finset.univ.image (registerSite hw t i j)

/-- The selected purification sites are all physical sites of their own tile. -/
theorem register_subset_tile (hw : w < m) (t : ZMod m) (i j : AxisIndex L t) :
    register hw t i j ⊆ tile t i j := by
  intro v hv
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨ha, hb, _⟩ := core_bounds t i
  obtain ⟨hc, hd, _⟩ := core_bounds t j
  have := p.1.isLt
  have := p.2.isLt
  simp only [tile, Finset.mem_filter, Finset.mem_univ, true_and, registerSite]
  omega

/-- The register has exactly `w(m−1)` sites, also on the boundary. -/
theorem card_register (hw : w < m) (t : ZMod m) (i j : AxisIndex L t) :
    (register hw t i j).card = w * (m - 1) := by
  have hinj : Function.Injective (registerSite hw t i j) := by
    intro a b h
    have hx := congrArg (fun v : SquareLatticeVertex L L ↦ v.1.val) h
    have hy := congrArg (fun v : SquareLatticeVertex L L ↦ v.2.val) h
    simpa [registerSite, Prod.ext_iff, Fin.ext_iff] using And.intro hx hy
  rw [register, Finset.card_image_of_injective _ hinj]
  simp [Nat.mul_comm]

/-- The first site of every complete block has the chosen shift residue. -/
@[simp] theorem cast_anchor (t : ZMod m) (i : AxisIndex L t) : (anchor t i : ZMod m) = t := by
  simp [anchor]

/-- Register sites avoid both marker lines. Their row residue is between `t+1` and `t+w`. -/
theorem register_residues (hw : w < m) {t : ZMod m} {i j : AxisIndex L t}
    {v : SquareLatticeVertex L L} (hv : v ∈ register hw t i j) :
    (v.1.val : ZMod m) ≠ t ∧ ∃ b < w, (v.2.val : ZMod m) = t + ↑(b + 1) ∧
      (v.2.val : ZMod m) ≠ t := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
  have ne (k : ℕ) (hk : k + 1 < m) : (↑(k+1) : ZMod m) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast_of_lt hk, ZMod.val_zero] at this
    omega
  have hx := ne p.1.val (by have := p.1.isLt; omega)
  have hy := ne p.2.val (by have := p.2.isLt; omega)
  simp only [registerSite, Nat.cast_add, cast_anchor, Nat.cast_one] at *
  exact ⟨by simpa using hx, p.2.val, p.2.isLt, rfl, by simpa using hy⟩

end TNLean.PEPS.Approximation.ShiftedTiling
