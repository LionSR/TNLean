/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CosineMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Even and odd profiles on a finite interval

The translate Gram matrix of the sine splits into two rank-one
terms. On restricting to a subinterval their traces give exactly
the mass removed from the two orthogonal directions.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalDispersion

variable {N L : ℕ}

/-- Odd component at frequency `t`. -/
def oddWave (t : ℝ) (i : Fin L) : ℝ := sin (t * coord i)

/-- Even component at frequency `t`. -/
def evenWave (t : ℝ) (i : Fin L) : ℝ := cos (t * coord i)

/-- Squared norm in the odd direction. -/
def oddMass (L : ℕ) (t : ℝ) : ℝ := ∑ i : Fin L, oddWave t i ^ 2

/-- Squared norm in the even direction. -/
def evenMass (L : ℕ) (t : ℝ) : ℝ := ∑ i : Fin L, evenWave t i ^ 2

theorem oddMass_nonneg (L : ℕ) (t : ℝ) : 0 ≤ oddMass L t :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem evenMass_nonneg (L : ℕ) (t : ℝ) : 0 ≤ evenMass L t :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem oddMass_add_evenMass (L : ℕ) (t : ℝ) : oddMass L t + evenMass L t = L := by
  simp [oddMass, evenMass, oddWave, evenWave, ← sum_add_distrib, sin_sq_add_cos_sq]

theorem odd_even_orthogonal (L : ℕ) (t : ℝ) :
    ∑ i : Fin L, oddWave t i * evenWave t i = 0 := by
  have h := Equiv.sum_comp (Fin.revPerm (n := L)) fun i ↦ oddWave t i * evenWave t i
  simp only [Fin.revPerm_apply, oddWave, evenWave, coord_rev, mul_neg, sin_neg, cos_neg,
    neg_mul, sum_neg_distrib] at h
  unfold oddWave evenWave
  linarith

theorem oddMass_le (L : ℕ) (t : ℝ) : oddMass L t ≤ t ^ 2 * (L * variance L) := by
  rw [← sum_sq_coord, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← mul_pow]
  exact sin_sq_le_sq

theorem sum_sin_sq (hN : 2 ≤ N) (x : ℝ) :
    ∑ y : Fin N, sin (π / N * (x - y.val)) ^ 2 = N / 2 := by
  simpa only [sq, sub_self, mul_zero, cos_zero, mul_one] using sum_sin_mul_sin hN x x

/-- The even direction of a subinterval has at most the mass of a
whole half-period. -/
theorem evenMass_le_half (hN : 2 ≤ N) (hL : L ≤ N) : evenMass L (π / N) ≤ N / 2 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let x := ((L : ℝ) - 1) / 2 + N / 2
  let e : Fin L ↪ Fin N := ⟨Fin.castLE hL, Fin.castLE_injective hL⟩
  rw [← sum_sin_sq hN x]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.map e)) (fun _ _ _ ↦ sq_nonneg _))
  rw [sum_map, evenMass]
  refine sum_le_sum fun i _ ↦ le_of_eq ?_
  have he : π / N * (x - (e i).val) = π / 2 - π / N * coord i := by
    change π / N * (x - i.val) = _
    unfold x coord
    field_simp
    ring
  rw [he, sin_pi_div_two_sub, evenWave]

/-- Exact Gram matrix of all signed displacements within one interval. -/
theorem sum_sin_sub_mul_sin_sub (i j : Fin L) (t : ℝ) :
    (∑ k : Fin L, sin (t * (i.val - (k.val : ℝ))) * sin (t * (j.val - (k.val : ℝ)))) =
      oddMass L t * (evenWave t i * evenWave t j) +
        evenMass L t * (oddWave t i * oddWave t j) := by
  have hs (a b : Fin L) : sin (t * (a.val - (b.val : ℝ))) =
      oddWave t a * evenWave t b - evenWave t a * oddWave t b := by
    rw [← coord_sub a b, mul_sub, sin_sub]
    rfl
  let d := oddWave t i * evenWave t j + evenWave t i * oddWave t j
  calc
    _ = ∑ k : Fin L, (oddWave t k ^ 2 * (evenWave t i * evenWave t j) +
        evenWave t k ^ 2 * (oddWave t i * oddWave t j) - oddWave t k * evenWave t k * d) := by
      refine sum_congr rfl fun k _ ↦ ?_
      rw [hs, hs]
      unfold d
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
        odd_even_orthogonal, zero_mul, sub_zero]
      rfl

end IntervalDispersion
