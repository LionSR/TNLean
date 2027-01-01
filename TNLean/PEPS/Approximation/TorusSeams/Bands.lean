/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSeams.Sides

/-!
# Full-height bands around the join

A band of `l` high columns and `r` low columns straddles the origin.
Its exterior is a single interval. All clearance estimates reduce to
the distances to its two ends.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.TorusSeams

open Approximation TorusInformation

variable {m n H b c : ℕ} [NeZero m] [NeZero n] [NeZero H]

/-- A rectangle of full height starting `l` columns before the origin. -/
def band (n H l r : ℕ) (h : l + r ≤ n) : Box n H :=
  ⟨(-↑l, 0), l + r, H, h, le_rfl⟩

variable {l r : ℕ} {i j : TorusVertex n H}

theorem val_add_offset (x : ZMod n) (l : ℕ) :
    (x + ↑l).val = (x.val + l) % n := by
  have h := ZMod.natCast_zmod_val x
  exact (congrArg ZMod.val (congrArg (· + (l : ZMod n)) h)).symm.trans
    (by rw [← Nat.cast_add, ZMod.val_natCast])

theorem mem_band {h : l + r ≤ n} :
    i ∈ (band n H l r h).sites ↔ i.1.val < r ∨ n - l ≤ i.1.val := by
  rw [Box.mem_sites]
  change (i.1 - -↑l).val < l + r ∧ (i.2 - 0).val < H ↔ _
  rw [sub_neg_eq_add, val_add_offset, sub_zero, and_iff_left i.2.val_lt]
  have := i.1.val_lt
  by_cases hi : i.1.val + l < n
  · rw [Nat.mod_eq_of_lt hi]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem band_clearance {h : l + r ≤ n} (hj : j ∉ (band n H l r h).sites)
    (hi : i.1.val + b ≤ r ∧ b ≤ i.1.val + l ∨
      n - l + b ≤ i.1.val ∧ i.1.val + b ≤ n + r) :
    (b : ℝ) ≤ (boxGap i j : ℝ) := by
  apply Nat.cast_le.mpr
  apply le_trans _ (le_max_left _ _)
  rw [arcGap_eq]
  rw [mem_band] at hj
  have := i.1.val_lt
  unfold Nat.dist
  omega

/-- The central gap, extending `b` columns in each direction. -/
def gapSites (n H b : ℕ) [NeZero n] [NeZero H] : Finset (TorusVertex n H) :=
  Finset.univ.filter fun x ↦ x.1.val < b ∨ n - b ≤ x.1.val

@[simp] theorem mem_gapSites : i ∈ gapSites n H b ↔ i.1.val < b ∨ n - b ≤ i.1.val := by
  simp [gapSites]

theorem gapSites_eq (h : 2 * b + 2 * b ≤ n) :
    gapSites n H (2 * b) = (band n H (2 * b) (2 * b) h).sites := by
  ext i
  rw [mem_gapSites, mem_band]

theorem gapSites_mono : gapSites n H b ⊆ gapSites n H (2 * b) := by
  intro i hi
  rw [mem_gapSites] at *
  omega

end TNLean.PEPS.TorusSeams
