/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.WindowShifts

/-!
# The finite family of measurements on a tile

Use integer lower corners to include ambient translates crossing the open boundary.
Only the `W+w-1` by `H+w-1` possible corners meeting a tile of width `W` and
height `H` matter. Pad this family to `(4m)²` so every tile uses the same index set.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m w : ℕ} [NeZero m]

/-- A translated window restricted to a physical site set, indexed by those sites. -/
def windowOn (B : Finset (SquareLatticeVertex L L)) (w : ℕ) (x y : ℤ) : Finset B :=
  Finset.univ.filter fun v ↦ x ≤ v.val.1.val ∧ (v.val.1.val : ℤ) < x + w ∧
    y ≤ v.val.2.val ∧ (v.val.2.val : ℤ) < y + w

/-- At most `w²` sites, even for a clipped window or a disconnected data set. -/
theorem card_windowOn_le (B : Finset (SquareLatticeVertex L L)) (w : ℕ) (x y : ℤ) :
    (windowOn B w x y).card ≤ w ^ 2 := by
  let f (v : windowOn B w x y) : Fin w × Fin w :=
    let h := (Finset.mem_filter.mp v.property).2
    (⟨(↑v.val.val.1.val - x).toNat, by omega⟩, ⟨(↑v.val.val.2.val - y).toNat, by omega⟩)
  have hf : Function.Injective f := by
    intro a b hab
    have ha := (Finset.mem_filter.mp a.property).2
    have hb := (Finset.mem_filter.mp b.property).2
    have hx := congrArg (fun p : Fin w × Fin w ↦ p.1.val) hab
    have hy := congrArg (fun p : Fin w × Fin w ↦ p.2.val) hab
    dsimp only [f] at hx hy
    apply Subtype.ext ∘ Subtype.ext
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa [pow_two] using Fintype.card_le_of_injective f hf

/-- Padded list of ambient window intersections to impose on the data of one tile. -/
def tileMeasurement (hw : w < m) (t : ZMod m) (i j : AxisIndex L t)
    (p : Fin (4 * m) × Fin (4 * m)) : Finset (dataSites hw t i j) :=
  windowOn (dataSites hw t i j) w (↑(left t i) - (w : ℤ) + 1 + p.1.val)
    (↑(left t j) - (w : ℤ) + 1 + p.2.val)

/-- Every ambient square meeting the data sites occurs in the finite measurement family. -/
theorem exists_tileMeasurement (hw : w < m) (t : ZMod m) (i j : AxisIndex L t) (x y : ℤ)
    (h : (windowOn (dataSites hw t i j) w x y).Nonempty) :
    ∃ p, tileMeasurement hw t i j p = windowOn (dataSites hw t i j) w x y := by
  obtain ⟨v, hv⟩ := h
  have hxy := (Finset.mem_filter.mp hv).2
  have ht := (Finset.mem_inter.mp (Finset.mem_sdiff.mp v.property).1).1
  have hv' := (Finset.mem_filter.mp ht).2
  have hi := (side_bounds t i).2
  have hj := (side_bounds t j).2
  let a : Fin (4 * m) := ⟨(x - left t i + w - 1).toNat, by omega⟩
  let b : Fin (4 * m) := ⟨(y - left t j + w - 1).toNat, by omega⟩
  refine ⟨(a,b), ?_⟩
  unfold tileMeasurement
  congr 1 <;> dsimp only [a, b] <;> omega

end TNLean.PEPS.Approximation.ShiftedTiling
