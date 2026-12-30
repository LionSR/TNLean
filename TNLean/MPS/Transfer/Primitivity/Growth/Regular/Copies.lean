/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Period
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Rank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.CharZero.Infinite

/-!
# The dimension cost of a short orbit

If all conjugation eigenvectors in a cyclic subspace of the commutator
image have rank at least `r`, then its first `r` translates by left
multiplication are independent. Combined with the cost of saturating
observations this leaves only high-rank modes in a short orbit.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Regular

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable {B : (End F V)ˣ} {r t D : ℕ}

/-- Dimension bound from the minimum rank of the eigenmodes in one
cyclic subspace of the commutator image. -/
theorem copies_of_modes [IsAlgClosed F] (hb : IsRegular B.val)
    (hr : ∀ (μ : F) Y, Y ∈ orbit (turn B) (diff B X) → Y ≠ 0 → turn B Y = μ • Y →
      r ≤ finrank F (range Y)) :
    r * finrank F (orbit (turn B) (diff B X)) ≤ finrank F V * (finrank F V - 1) := by
  obtain ⟨v, hv⟩ := hb.cyclic
  apply le_trans _ (finrank_commutator_le B.val)
  rw [← range_diff]
  apply copies_le (X := turn B) (A := turn B) (fun i : Fin r ↦ mulLeft F (B.val ^ i.val))
  · intro i Z
    change B.val ^ i.val * turn B Z = turn B (B.val ^ i.val * Z)
    have h := diff_mul_pow B i.val Z
    rw [diff_apply, diff_apply, mul_sub, sub_left_inj] at h
    exact h.symm
  · intro μ Y hy hn he
    exact hv.independent_mul ((turn_eq_smul B).mp he) (eigen_ne_zero hn he) (hr μ Y hy hn he)
  · have hl : orbit (turn B) (diff B X) ≤ range (diff B) := by
      refine orbit_le (mem_range_self _ _) ?_
      rintro _ ⟨Z, rfl⟩
      exact ⟨turn B Z, diff_turn _ _⟩
    intro i Y hy
    obtain ⟨Z, rfl⟩ := hl hy
    exact ⟨_, diff_mul_pow B i.val Z⟩

private lemma short_bound (hd : 5 ≤ D) (ht : 2 * t ≤ D * (D - 1))
    (hc : r * t ≤ D * (D - 1)) (hr : D * (D - 1) + 1 < D * r + t) :
    t ≤ D + 1 := by
  by_contra! hh
  let M := D * (D - 1)
  have hM : M + D = D * D := by
    unfold M
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (by nlinarith : D ≤ D * D)]
  change 2 * t ≤ M at ht
  change r * t ≤ M at hc
  change M + 1 < D * r + t at hr
  have hp : (D + 2) * (M + 2) + t * t ≤ t * (M + 2) + (D + 2) * (D + 2) := by
    nlinarith [Nat.mul_le_mul (show D + 2 ≤ t by omega) (show t + D + 2 ≤ M by omega),
      Nat.mul_le_mul_left (D + 2) (show D + 2 ≤ t by omega)]
  have hl : M * D + t * t < t * (M + 2) := by
    nlinarith [congrArg (· * 2) hM]
  have hu : t * (M + 2) ≤ M * D + t * t := by
    nlinarith [Nat.mul_le_mul_left t (show M + 2 ≤ D * r + t by omega),
      Nat.mul_le_mul_right D hc]
  exact hl.not_ge hu

/-- If the orbit occupies at most half of the commutator space, the
rank cost from complementary lengths already forces a period. -/
theorem periodic_of_short [CharZero F] [IsAlgClosed F] (hd : 5 ≤ D)
    (hD : D = finrank F V) (hb : IsRegular B.val) (hz : trace F V B.val = 0)
    (he : finrank F (orbit (turn B) (diff B X)) = t) (ht : 2 * t ≤ D * (D - 1))
    (hr : ∀ (μ : F) Y, Y ∈ orbit (turn B) (diff B X) → Y ≠ 0 → turn B Y = μ • Y →
      D * (D - 1) + 1 < D * finrank F (range Y) + t) :
    (turn B ^ D) X = X := by
  let r := (D * (D - 1) + 1 - t) / D + 1
  have hr' (μ : F) (Y : End F V) (hy : Y ∈ orbit (turn B) (diff B X))
      (hn : Y ≠ 0) (hh : turn B Y = μ • Y) : r ≤ finrank F (range Y) := by
    have := hr μ Y hy hn hh
    apply (Nat.div_lt_iff_lt_mul (show 0 < D by omega)).mpr
    rw [mul_comm (finrank F (range Y)) D]
    omega
  have hc := copies_of_modes hb hr'
  rw [he, ← hD] at hc
  have hbnd := short_bound hd ht hc (by
    have hl := (Nat.div_lt_iff_lt_mul (show 0 < D by omega)).mp
      (show (D * (D - 1) + 1 - t) / D < r from Nat.lt_succ_self _)
    rw [mul_comm r D] at hl
    omega)
  rw [hD]
  refine periodic_of_rank (by omega) hb hz ?_
  intro μ Y hy hn hh
  have := hr μ Y hy hn hh
  rw [← hD]
  by_contra! hf
  have hm := Nat.mul_le_mul_left D (show finrank F (range Y) + 1 ≤ D - 1 from hf)
  rw [Nat.mul_add, mul_one] at hm
  omega

end MPSTensor.WordGrowth.Regular
