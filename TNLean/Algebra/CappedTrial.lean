/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IntervalTrial
public import TNLean.Algebra.IntervalPolynomials

/-!
# A plateau with quadratic boundary layers

For a length-`L` window omitting `d` sites, use the constant `d²`
away from the endpoints of the relative coordinate. Subtract a
square on each of the two intervals of length `d` adjacent to a
collision. Symmetry of both the full ring and the rectangle reduces
the computations to sums at one end.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalTrial

variable {N d L : ℕ}

/-- The quadratic ends meet the plateau with zero first derivative. -/
def capped (L d r : ℕ) : ℝ :=
  (d : ℝ) ^ 2 - ((d - r : ℕ) : ℝ) ^ 2 - ((d - (L + d - r) : ℕ) : ℝ) ^ 2

theorem capped_symmetric (L d : ℕ) : Symmetric (L + d) (capped L d) := by
  refine ⟨by simp [capped], fun i hi ↦ ?_⟩
  rw [capped, capped, Nat.sub_sub_self hi]
  ring

theorem capped_one_pos (hd : 0 < d) (hl : 0 < L) : 0 < capped L d 1 := by
  rw [capped, Nat.sub_eq_zero_of_le (show d ≤ L + d - 1 by omega),
    Nat.cast_sub hd, Nat.cast_zero, Nat.cast_one]
  nlinarith [show 1 ≤ (d : ℝ) by exact_mod_cast hd]

/-- Loss in squared amplitude at distance `k` inside an end. -/
def edgeLoss (d k : ℕ) : ℝ := 2 * (d : ℝ) ^ 2 * k ^ 2 - (k : ℝ) ^ 4

theorem capped_sq (hd : d ≤ L) (r : ℕ) :
    capped L d r ^ 2 = (d : ℝ) ^ 4 - edgeLoss d (d - r) - edgeLoss d (d - (L + d - r)) := by
  have he : d - r = 0 ∨ d - (L + d - r) = 0 := by omega
  unfold capped edgeLoss
  rcases he with h | h <;> rw [h, Nat.cast_zero] <;> ring

/-- A reflected pair of edge sums on the whole ring. The missing
endpoint appears just once. -/
theorem sum_cap_ends (F : ℕ → ℝ) (h : F 0 = 0) (hd : d < N) :
    (∑ i : Fin N, F (d - i.val)) + (∑ i : Fin N, F (d - (N - i.val))) =
      F d + 2 * ∑ i ∈ range d, F i := by
  cases N with
  | zero => omega
  | succ n =>
    have he := sum_reversed F h (show d ≤ n by omega)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub,
      Nat.sub_eq_zero_of_le hd.le, h, zero_add]
    have h₁ : (∑ i : Fin n, F (d - (i.val + 1))) = ∑ j ∈ range d, F j := by
      simpa only [Nat.sub_sub, add_comm 1] using he
    have h₂ : (∑ i : Fin n, F (d - (n - i.val))) = ∑ j ∈ range d, F j := by
      rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin n ↦ F (d - (n - i.val)))]
      refine (sum_congr rfl ?_).trans he
      intro i _
      rw [Fin.revPerm_apply, Fin.val_rev]
      exact congrArg F (by omega)
    rw [h₁, h₂]
    ring

theorem sum_sq_capped (hl : 0 < L) (hd : d ≤ L) :
    ∑ i : Fin (L + d), capped L d i.val ^ 2 =
      d * ((d : ℝ) ^ 4 + 15 * d ^ 3 * (L : ℝ) - 1) / 15 := by
  simp only [capped_sq hd, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add]
  rw [sub_sub, sum_cap_ends (edgeLoss d) (by simp [edgeLoss]) (by omega : d < L + d)]
  simp only [edgeLoss, sum_sub_distrib, ← mul_sum, sum_sq, sum_fourth, s₂, s₄]
  ring

end IntervalTrial
