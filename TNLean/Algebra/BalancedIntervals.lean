/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced interval partitions

Partition `N` ordered sites into `n` consecutive blocks at the cuts
`⌊i N / n⌋`. Every run of `k` consecutive blocks, even across the
cyclic boundary, occupies at most `⌈k N / n⌉` sites. The residual
fractions at the cuts can be balanced by moving mass across edges.
These are project results.
-/

@[expose] public section

open Fin.CommRing Finset

namespace BalancedIntervals

variable {N n : ℕ}

/-- Boundary between consecutive blocks, with the index allowed
to run past the end. -/
def cut (N n i : ℕ) := i * N / n

theorem cut_mono (N n : ℕ) : Monotone (cut N n) :=
  fun _ _ h ↦ Nat.div_le_div_right (Nat.mul_le_mul_right N h)

@[simp] theorem cut_zero (N n : ℕ) : cut N n 0 = 0 := by simp [cut]

variable [NeZero n]

theorem cut_shift (N n : ℕ) [NeZero n] (i r : ℕ) :
    cut N n (i + r * n) = cut N n i + r * N := by
  unfold cut
  rw [add_mul, mul_right_comm r n N, Nat.add_mul_div_right _ _ (NeZero.pos n)]

@[simp] theorem cut_end (N n : ℕ) [NeZero n] : cut N n n = N := by
  simpa using cut_shift N n 0 1

/-- An upper bound on the length of any run follows from the
corresponding bound on its mean length. -/
theorem cut_add_le (i : ℕ) {k L : ℕ} (h : k * N ≤ L * n) :
    cut N n (i + k) ≤ cut N n i + L := by
  unfold cut
  rw [add_mul, ← Nat.add_mul_div_right _ _ (NeZero.pos n)]
  exact Nat.div_le_div_right (Nat.add_le_add_left h _)

variable [NeZero N]

/-- Index of the block containing a physical site. -/
def block (n : ℕ) [NeZero n] (v : Fin N) : Fin n :=
  ⟨((v.val + 1) * n - 1) / N, by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr
    have h : (v.val + 1) * n ≤ N * n := Nat.mul_le_mul_right n v.isLt
    rw [mul_comm n N]
    have hp := Nat.mul_pos (NeZero.pos N) (NeZero.pos n)
    omega⟩

theorem block_lt_iff (v : Fin N) (i : ℕ) :
    (block n v).val < i ↔ v.val < cut N n i := by
  unfold block cut
  rw [Nat.div_lt_iff_lt_mul (NeZero.pos N), ← Nat.succ_le_iff (n := i * N / n),
    Nat.le_div_iff_mul_le (NeZero.pos n)]
  rw [Nat.succ_eq_add_one]
  have h : 0 < (v.val + 1) * n := Nat.mul_pos (Nat.succ_pos v.val) (NeZero.pos n)
  omega

theorem block_eq_iff (v : Fin N) (i : Fin n) :
    block n v = i ↔ cut N n i.val ≤ v.val ∧ v.val < cut N n (i.val + 1) := by
  rw [← not_lt, ← block_lt_iff, ← block_lt_iff, Fin.ext_iff]
  omega

/-- Wrap a run of consecutive blocks on a ring. -/
theorem block_window {v : Fin N} {i : Fin n} {k L : ℕ}
    (h : k * N ≤ L * n)
    (hv : block n v ∈ (range k).image (fun j : ℕ ↦ i + (j : Fin n))) :
    v ∈ (range L).image (fun j : ℕ ↦ (cut N n i.val : Fin N) + (j : Fin N)) := by
  obtain ⟨j, hj, he⟩ := mem_image.mp hv
  have hj' := mem_range.mp hj
  let r := (i.val + j) / n
  have hmod : (block n v).val + r * n = i.val + j := by
    rw [← he, show i + (j : Fin n) = ((i.val + j : ℕ) : Fin n) by simp,
      Fin.val_natCast, mul_comm r]
    exact Nat.mod_add_div _ _
  obtain ⟨h₀, h₁⟩ := (block_eq_iff v (block n v)).mp rfl
  have hlo : cut N n i.val ≤ v.val + r * N := by
    refine (cut_mono N n (show i.val ≤ (block n v).val + r * n by omega)).trans ?_
    rw [cut_shift]
    exact Nat.add_le_add_right h₀ _
  have hhi : v.val + r * N < cut N n i.val + L := by
    refine lt_of_lt_of_le ?_ (cut_add_le i.val h)
    refine lt_of_lt_of_le ?_ (cut_mono N n
      (show (block n v).val + 1 + r * n ≤ i.val + k by omega))
    rw [cut_shift]
    exact Nat.add_lt_add_right h₁ _
  refine mem_image.mpr ⟨v.val + r * N - cut N n i.val, mem_range.mpr (by omega), ?_⟩
  rw [← Nat.cast_add, Nat.add_sub_of_le hlo]
  simp

end BalancedIntervals
