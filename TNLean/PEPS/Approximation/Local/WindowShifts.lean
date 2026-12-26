/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.ShiftedTiling
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Good shifts of a square window

A column marker excludes at most `w` shifts. Row markers and all purification rows together
exclude at most `2w`: subtracting the consecutive offsets `0,…,w` from a consecutive row
interval gives one interval. At any other shift the window misses the cuts and is contained in
the data sites of a single tile. The window may be clipped by the open boundary.

Local PEPS approximations on an open square, Section III and Appendix A.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m w : ℕ} [NeZero m]

/-- A square window with lower corner `(x,y)`, restricted to the open square. -/
def window (L w x y : ℕ) : Finset (SquareLatticeVertex L L) :=
  Finset.univ.filter fun v ↦ x ≤ v.1.val ∧ v.1.val < x + w ∧ y ≤ v.2.val ∧ v.2.val < y + w

/-- Shifts excluded by the column markers, or by row markers and the purification rows. -/
def badShifts (m w x y : ℕ) : Finset (ZMod m) :=
  (Finset.range w).image (fun k ↦ ((x + k : ℕ) : ZMod m)) ∪
    (Finset.range (2 * w)).image (fun k : ℕ ↦ (y : ZMod m) + k - w)

/-- A window excludes at most one column interval and one double-width row interval. -/
theorem card_badShifts_le (m w x y : ℕ) : (badShifts m w x y).card ≤ 3 * w := by
  exact (Finset.card_union_le ..).trans <| (Nat.add_le_add
    (Finset.card_image_le.trans_eq (Finset.card_range w))
    (Finset.card_image_le.trans_eq (Finset.card_range (2 * w)))).trans_eq (by omega)

omit [NeZero m] in
/-- A good shift avoids every marked column and every potential purification or marker row
of the window. -/
theorem avoid_residues {x y : ℕ} {t : ZMod m} (ht : t ∉ badShifts m w x y) :
    (∀ a, x ≤ a → a < x + w → (a : ZMod m) ≠ t) ∧
    (∀ b, y ≤ b → b < y + w → ∀ d ≤ w, (b : ZMod m) ≠ t + (d : ℕ)) := by
  constructor
  · intro a hlo hhi ha
    apply ht
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨a - x, Finset.mem_range.mpr (by omega), by rwa [Nat.add_sub_of_le hlo]⟩)
  · intro b hlo hhi d hd hb
    apply ht
    let k := (b - y) + (w - d)
    refine Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (by dsimp only [k]; omega), ?_⟩)
    have heq : y + k + d = b + w := by dsimp only [k]; omega
    have hc := congrArg (Nat.cast : ℕ → ZMod m) heq
    push_cast at hc
    rw [hb] at hc
    exact sub_eq_iff_eq_add.mpr (add_right_cancel (show (y : ZMod m) + k + d = (t + w) + d by
      rw [hc]; abel))

/-- If an entire coordinate interval avoids the cut residue, all its sites have the same owner. -/
theorem locate_eq_of_avoids_interval (hL : 3 * m ≤ L) (t : ZMod m) {x : ℕ} {a b : Fin L}
    (ha : x ≤ a.val ∧ a.val < x + w) (hb : x ≤ b.val ∧ b.val < x + w)
    (havoid : ∀ c, x ≤ c → c < x + w → (c : ZMod m) ≠ t) :
    locate hL t a = locate hL t b := by
  wlog hab : a.val ≤ b.val generalizing a b
  · exact (this hb ha (by omega)).symm
  let i := locate hL t a
  obtain ⟨hl, hr⟩ := (locate_eq_iff hL t a i).mp rfl
  symm
  apply (locate_eq_iff hL t b i).mpr
  refine ⟨by omega, ?_⟩
  by_contra! hc
  have hi : i.val + 1 ≠ (L - t.val) / m := by
    intro he
    rw [right, ite_eq_left he] at hc
    exact b.isLt.not_ge hc
  have heq : right t i = anchor t i + m := ite_eq_right hi
  exact havoid (right t i) (by omega) (by omega) (by simp [heq])

/-- Sites whose two coordinates both avoid the shift residue. -/
def unmarked (L : ℕ) (t : ZMod m) : Finset (SquareLatticeVertex L L) :=
  Finset.univ.filter fun v ↦ (v.1.val : ZMod m) ≠ t ∧ (v.2.val : ZMod m) ≠ t

/-- The data sites of a tile, after reserving its markers and purification register. -/
def dataSites (hw : w < m) (t : ZMod m) (i j : AxisIndex L t) :
    Finset (SquareLatticeVertex L L) := (tile t i j ∩ unmarked L t) \ register hw t i j

/-- Every good window lies in the data sites of one actual tile. This includes empty windows,
single-site tests and clipped windows at the boundary. -/
theorem window_subset_dataSites (hL : 3 * m ≤ L) (hw : w < m) {x y : ℕ} {t : ZMod m}
    (ht : t ∉ badShifts m w x y) :
    ∃ i j : AxisIndex L t, window L w x y ⊆ dataSites hw t i j := by
  obtain ⟨hx, hy⟩ := avoid_residues ht
  rcases (window L w x y).eq_empty_or_nonempty with h | ⟨p, hp⟩
  · exact ⟨⟨0, axisIndex_pos hL t⟩, ⟨0, axisIndex_pos hL t⟩, by simp [h]⟩
  obtain ⟨px, px', py, py'⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨locate hL t p.1, locate hL t p.2, fun v hv ↦ ?_⟩
  obtain ⟨vx, vx', vy, vy'⟩ := (Finset.mem_filter.mp hv).2
  have hy₀ (b : ℕ) (hb : y ≤ b) (hb' : b < y + w) : (b : ZMod m) ≠ t := by
    simpa using hy b hb hb' 0 (Nat.zero_le _)
  apply Finset.mem_sdiff.mpr
  constructor
  · apply Finset.mem_inter.mpr
    refine ⟨(mem_tile_iff hL ..).mpr ⟨?_, ?_⟩, ?_⟩
    · exact locate_eq_of_avoids_interval hL t ⟨vx, vx'⟩ ⟨px, px'⟩ hx
    · exact locate_eq_of_avoids_interval hL t ⟨vy, vy'⟩ ⟨py, py'⟩ hy₀
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx _ vx vx', hy₀ _ vy vy'⟩
  · intro hreg
    obtain ⟨_, b, hb, heq, _⟩ := register_residues hw hreg
    exact hy _ vy vy' (b + 1) hb heq

end TNLean.PEPS.Approximation.ShiftedTiling
