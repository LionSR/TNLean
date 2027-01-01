/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Frames

/-!
# Disjoint supports

Each family of rectangles is disjoint for a separate reason.
The horizontal collars have disjoint rows on opposite cuts. The
vertical wedges have their entire support inside the original
column partition.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

variable {I : Type} (σ : Cells m h I) (Y : Rows n h)

variable {σ Y} {i : I} {x : TorusVertex m n}

theorem separate_rows {y : ZMod n}
    (h₀ : (y - (Y.line false - ↑(2 * h))).val < 4 * h)
    (h₁ : (y - (Y.line true - ↑(2 * h))).val < 4 * h) : False := by
  have he : Y.line true - ↑(2 * h) = Y.line false - ↑(2 * h) + ↑Y.len := by
    simp only [Rows.line, Bool.false_eq_true, ↓reduceIte]
    abel
  rw [he, advance_iff ((Nat.le_add_right _ _).trans Y.upper) Y.upper] at h₁
  exact (not_lt.mpr (Y.lower.trans h₁.1)) h₀

theorem shield_column (hx : x ∈ (shield σ Y i).sites) :
    (x.1 - σ.start i).val < σ.len i := by
  have hz := (mem_shield.mp hx).1
  have ha := σ.lower i
  have hb := σ.fits i
  have he : σ.mid i - ↑(2 * h) = σ.start i + ↑(2 * h) := by
    rw [Cells.mid, show 4 * h = 2 * h + 2 * h by omega, Nat.cast_add, ← add_assoc,
      add_sub_cancel_right]
  rw [he, advance_iff (by omega) (by omega)] at hz
  omega

variable (σ Y)

theorem slabs_disjoint : Pairwise fun p q ↦ Disjoint (slab σ Y p).sites (slab σ Y q).sites := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  apply Finset.disjoint_left.mpr
  intro x hi hj
  obtain ⟨hi, hi'⟩ := Box.mem_sites.mp hi
  obtain ⟨hj, hj'⟩ := Box.mem_sites.mp hj
  have hij := σ.unique i j x.1 hi hj
  subst j
  cases a <;> cases b
  · exact h rfl
  · exact separate_rows (Y := Y) (y := x.2) hi' hj'
  · exact separate_rows (Y := Y) (y := x.2) hj' hi'
  · exact h rfl

theorem slices_disjoint : Pairwise fun i j ↦ Disjoint (slice σ Y i).sites (slice σ Y j).sites :=
  fun _ _ h ↦ Finset.disjoint_left.mpr fun _ hi hj ↦
    h (σ.unique_shift (mem_slice.mp hi).1 (mem_slice.mp hj).1)

theorem shields_disjoint : Pairwise fun i j ↦ Disjoint (shield σ Y i).sites (shield σ Y j).sites :=
  fun _ _ h ↦ Finset.disjoint_left.mpr fun x hi hj ↦
    h (σ.unique _ _ x.1 (shield_column hi) (shield_column hj))

end TNLean.PEPS.TorusHorizontal
