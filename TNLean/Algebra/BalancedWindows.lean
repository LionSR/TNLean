/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.BoundaryPairs
import Mathlib.Tactic.Abel

/-!
# Enlarging cyclic windows by balanced blocks

A run of `k` consecutive logical blocks of mean width `N/n` can be
balanced within `⌈k*N/n⌉ + 2` sites, or exactly `k*N/n` when `n ∣ N`.
These are project results.
-/

@[expose] public section

open Fin.CommRing Finset

namespace BalancedIntervals

variable {N n k L : ℕ}

/-- Sufficient arithmetic conditions for balancing every `k`-block
window into a cyclic interval of `L` sites. -/
def Fits (N n k L : ℕ) : Prop :=
  (n ∣ N ∧ k * N ≤ L * n) ∨ (2 * n ≤ N ∧ k * N + 2 * n ≤ L * n)

variable [NeZero N] [NeZero n]

omit [NeZero n] in
theorem Fits.le (h : Fits N n k L) : n ≤ N := by
  rcases h with ⟨hd, _⟩ | ⟨he, _⟩
  · exact Nat.le_of_dvd (NeZero.pos N) hd
  · omega

theorem Fits.sum_pair (h : Fits N n k L) (i : Fin N) :
    ∑ v : Fin N with pair n v = i, mass N n v.val =
      ∑ v : Fin N with pair n v = i, n := by
  rcases h with ⟨hd, _⟩ | ⟨he, _⟩
  · simp [mass, remainder_eq_zero_of_dvd hd]
  · exact sum_mass_pair he i

omit [NeZero n] in
private theorem pair_close {u v : Fin N} (he : pair n u = pair n v) :
    ∃ r ∈ range 3, v + 1 = u + (r : Fin N) := by
  rcases pair_eq n u with hu | hu <;> rcases pair_eq n v with hv | hv <;>
    rw [hu, hv] at he
  · exact ⟨1, by decide, by simp [he]⟩
  · exact ⟨0, by decide, by simpa using he.symm⟩
  · exact ⟨2, by decide, by rw [← he]; simp [add_assoc, one_add_one_eq_two]⟩
  · exact ⟨1, by decide, by simpa using he.symm⟩

/-- All sites touched by pairs meeting the selected run of blocks
fit inside a single common window. -/
theorem Fits.window (h : Fits N n k L) (i : Fin n) :
    ∃ a : Fin N, ∀ u v : Fin N, pair n u = pair n v →
      block n u ∈ (range k).image (fun j : ℕ ↦ i + (j : Fin n)) →
      v ∈ (range L).image (fun j : ℕ ↦ a + (j : Fin N)) := by
  rcases h with ⟨hd, he⟩ | ⟨_, he⟩
  · refine ⟨cut N n i.val, fun u v huv hu ↦ ?_⟩
    rw [pair_of_dvd hd, pair_of_dvd hd] at huv
    exact huv ▸ block_window he hu
  have hl : 2 ≤ L := (Nat.mul_le_mul_right_iff (NeZero.pos n)).mp (by omega)
  have he' : k * N ≤ (L - 2) * n := by rw [Nat.sub_mul]; omega
  refine ⟨(cut N n i.val : Fin N) - 1, fun u v huv hu ↦ ?_⟩
  obtain ⟨r, hr, hv⟩ := pair_close huv
  obtain ⟨j, hj, hj'⟩ := mem_image.mp (block_window he' hu)
  rw [mem_range] at hr hj
  refine mem_image.mpr ⟨j + r, mem_range.mpr (by omega), ?_⟩
  apply add_right_cancel (b := (1 : Fin N))
  rw [hv, ← hj', Nat.cast_add]
  abel

end BalancedIntervals
