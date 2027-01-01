/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusHorizontal.Coordinates

/-!
# Consecutive cells on the horizontal circle

Cell lengths can vary by a factor of two. Translating the entire
partition by four buffer widths places each new boundary in the
flat part of an original cell.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusHorizontal

open Approximation TorusInformation TorusSeams Function

variable {m n b h H k q R : ℕ} [NeZero m] [NeZero n]

/-- Consecutive cells, including the possibly longer last cell. -/
structure Cells (m h : ℕ) (I : Type) [NeZero m] where
  start : I → ZMod m
  len : I → ℕ
  next : I → I
  lower : ∀ i, 8 * h ≤ len i
  upper : ∀ i, len i ≤ 16 * h
  fits : ∀ i, len i ≤ m
  joint : ∀ i, start (next i) = start i + ↑(len i)
  cover : ∀ x : ZMod m, ∃ i, (x - start i).val < len i
  unique : ∀ (i j : I) (x : ZMod m), (x - start i).val < len i →
    (x - start j).val < len j → i = j

variable {I : Type} (σ : Cells m h I) (i : I) {x : ZMod m}

/-- Each midpoint is four buffer widths after the left edge. -/
def Cells.mid : ZMod m := σ.start i + ↑(4 * h)

theorem Cells.cover_shift (x : ZMod m) :
    ∃ i, (x - σ.mid i).val < σ.len i := by
  obtain ⟨j, hj⟩ := σ.cover (x - ↑(4 * h))
  exact ⟨j, by rwa [mid, add_comm, ← sub_sub]⟩

theorem Cells.unique_shift {i j : I} (hi : (x - σ.mid i).val < σ.len i)
    (hj : (x - σ.mid j).val < σ.len j) : i = j := by
  simp only [mid, add_comm (σ.start _), ← sub_sub] at hi hj
  exact σ.unique i j _ hi hj

theorem Cells.mid_next : σ.mid (σ.next i) = σ.mid i + ↑(σ.len i) := by
  rw [mid, mid, σ.joint, add_right_comm]

/-- A column in a shifted interval belongs to the end of the
original cell or to the beginning of its successor. -/
theorem Cells.locate (hx : (x - σ.mid i).val < σ.len i) :
    let s := (x - σ.mid i).val
    (s + 4 * h < σ.len i ∧ (x - σ.start i).val = s + 4 * h) ∨
    (σ.len i ≤ s + 4 * h ∧ (x - σ.start (σ.next i)).val = s + 4 * h - σ.len i) := by
  intro s
  have ha := σ.lower i
  have hb := σ.fits i
  by_cases he : s + 4 * h < σ.len i
  · have hr := retreat (he.trans_le hb)
    rw [mid, add_sub_cancel_right] at hr
    exact Or.inl ⟨he, hr⟩
  · right
    refine ⟨le_of_not_gt he, ?_⟩
    have hu := σ.fits (σ.next i)
    have hv := σ.lower (σ.next i)
    have hs : σ.start (σ.next i) = σ.mid i + ↑(σ.len i - 4 * h) := by
      rw [σ.joint, mid, Nat.cast_sub (by omega : 4 * h ≤ σ.len i)]
      abel
    rw [hs, advance (by dsimp [s] at he; omega : σ.len i - 4 * h ≤ (x - σ.mid i).val)]
    dsimp [s] at *
    omega

end TNLean.PEPS.TorusHorizontal
