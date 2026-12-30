/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IntervalDrift
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A positive sine on a cut ring

Place a Dirichlet boundary two window lengths beyond each end of
a ring opened at a pinned site. This shift makes the row estimates
uniform, including at both ends of the cut.
-/

@[expose] public section

noncomputable section

open Finset Real

namespace IntervalDispersion

variable {N L : ℕ} {x y : ℝ}

/-- Ground frequency for the enlarged interval. -/
def frequency (N L : ℕ) : ℝ := π / ((N : ℝ) + 4 * L)

/-- Phase at distance `x` clockwise from the cut. -/
def phase (N L : ℕ) (x : ℝ) : ℝ := frequency N L * (x + 2 * L)

/-- Logarithmic derivative in phase units. -/
def drift (N L : ℕ) (x : ℝ) : ℝ := cos (phase N L x) / sin (phase N L x)

/-- Reward of an empty window which balances the vacuum and pair tests. -/
def vacuumWeight (N L : ℕ) : ℝ := (mass L ^ 2 - loss L (frequency N L)) / L

theorem frequency_pos (hL : 2 ≤ L) (N : ℕ) : 0 < frequency N L := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  unfold frequency
  positivity

theorem frequency_le (hL : 2 ≤ L) (hN : L ≤ N) :
    frequency N L * L ≤ 2 / 3 := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hn : (L : ℝ) ≤ N := by exact_mod_cast hN
  rw [frequency, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right pi_lt_d2.le hl.le]

theorem phase_symm (hL : 2 ≤ L) (N : ℕ) (x : ℝ) :
    phase N L ((N : ℝ) - x) = π - phase N L x := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  unfold phase frequency
  field_simp
  ring

theorem sin_phase_lower (hL : 2 ≤ L) (hx : x ∈ Set.Icc (0 : ℝ) N) :
    4 / π * (frequency N L * L) ≤ sin (phase N L x) := by
  have ht := frequency_pos hL N
  have h (u : ℝ) (hu : 0 ≤ u) (hp : phase N L u ≤ π / 2) :
      4 / π * (frequency N L * L) ≤ sin (phase N L u) := by
    apply le_trans _ (mul_le_sin (by unfold phase; positivity) hp)
    rw [phase]
    field_simp
    linarith [mul_nonneg ht.le hu]
  rcases le_total (phase N L x) (π / 2) with hh | hh
  · exact h x hx.1 hh
  rw [← sin_pi_sub, ← phase_symm hL]
  exact h _ (sub_nonneg.mpr hx.2) (by rw [phase_symm hL]; linarith)

theorem sin_phase_pos (hL : 2 ≤ L) (hx : x ∈ Set.Icc (0 : ℝ) N) :
    0 < sin (phase N L x) := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have ht := frequency_pos hL N
  exact lt_of_lt_of_le (by positivity) (sin_phase_lower hL hx)

theorem drift_bound (hL : 2 ≤ L) (hx : x ∈ Set.Icc (0 : ℝ) N) :
    |drift N L x| * (frequency N L * L) ≤ 4 / 5 := by
  have ht := frequency_pos hL N
  rw [drift, abs_div, abs_of_pos (sin_phase_pos hL hx), div_mul_eq_mul_div,
    div_le_iff₀ (sin_phase_pos hL hx)]
  calc
    _ ≤ 1 * (frequency N L * L) := by gcongr; exact abs_cos_le_one _
    _ ≤ 4 / 5 * (4 / π * (frequency N L * L)) := by
      rw [← mul_assoc (4 / 5)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← mul_div_assoc, le_div_iff₀ pi_pos]
      linarith [pi_lt_d2]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sin_phase_lower hL hx) (by norm_num)

/-- The logarithmic derivative converts a translation on the cut
ring to the same row formula for every window. -/
theorem sin_phase_eq (hL : 2 ≤ L) (hx : x ∈ Set.Icc (0 : ℝ) N) (y : ℝ) :
    sin (phase N L y) = (cos (frequency N L * (y - x)) +
      drift N L x * sin (frequency N L * (y - x))) * sin (phase N L x) := by
  have he : phase N L y = phase N L x + frequency N L * (y - x) := by
    unfold phase
    ring
  rw [he, sin_add, drift]
  have := sin_phase_pos hL hx
  field_simp

theorem loss_frequency_pos (hL : 2 ≤ L) (hN : L ≤ N) : 0 < loss L (frequency N L) :=
  loss_pos hL (frequency_pos hL N) ((frequency_le hL hN).trans (by norm_num))

theorem vacuumWeight_mul (N : ℕ) (hL : 2 ≤ L) :
    L * vacuumWeight N L = mass L ^ 2 - loss L (frequency N L) :=
  mul_div_cancel₀ _ (by exact_mod_cast (by omega : L ≠ 0))

theorem vacuumWeight_mem (hL : 2 ≤ L) (hN : L ≤ N) : vacuumWeight N L ∈ Set.Icc (0 : ℝ) 1 := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hu := loss_le_mass_sq hL (frequency_pos hL N).le
    ((frequency_le hL hN).trans (by norm_num))
  exact ⟨div_nonneg (by linarith [sq_nonneg (mass L)]) hl.le, (div_le_one hl).mpr
    (by linarith [mass_sq_le hL, loss_frequency_pos hL hN])⟩

theorem sum_cost_eq_zero (hL : 2 ≤ L) (N : ℕ) (b : ℝ) :
    ∑ i : Fin L, (vacuumWeight N L - tilted (frequency N L) b i) = 0 := by
  rw [sum_sub_distrib, sum_tilted hL, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    vacuumWeight_mul N hL, sub_self]

theorem cost_le_half (hL : 2 ≤ L) (hN : L ≤ N) (hx : x ∈ Set.Icc (0 : ℝ) N)
    (i : Fin L) :
    vacuumWeight N L - tilted (frequency N L) (drift N L x) i ≤ vacuumWeight N L / 2 := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have ht := tilted_lower hL (frequency_pos hL N).le (frequency_le hL hN) (drift_bound hL hx) i
  apply le_of_mul_le_mul_left _ hl
  linarith [vacuumWeight_mul N hL, loss_frequency_pos hL hN]

/-- A rational finite-size lower bound in terms of the exact curvature. -/
theorem loss_frequency_lower (hL : 2 ≤ L) (hN : L ≤ N) :
    stiffness L * (π / ((N : ℝ) + 5 * L)) ^ 2 ≤ loss L (frequency N L) := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  let a := (N : ℝ) + 4 * L
  let b := (N : ℝ) + 5 * L
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have he : a + L = b := by unfold a b; ring
  have hr : (frequency N L * L) ^ 2 / 12 ≤ (L : ℝ) / b := by
    calc
      _ ≤ frequency N L * L * (2 / 3) / 12 := by
        have := frequency_pos hL N
        rw [sq]
        gcongr
        exact frequency_le hL hN
      _ = π * L / (18 * a) := by
        change π / a * L * (2 / 3) / 12 = _
        field_simp
        ring
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) hb]
        have hab : b ≤ 2 * a := by unfold a b; linarith [Nat.cast_nonneg (α := ℝ) N]
        linarith only [mul_le_mul_of_nonneg_right (mul_le_mul pi_lt_four.le hab
          hb.le (by norm_num)) hl.le, mul_pos hl ha]
  have hx : (a / b) ^ 2 ≤ 1 - (frequency N L * L) ^ 2 / 12 := by
    have hu : a / b ≤ 1 := (div_le_one hb).mpr (by linarith)
    have hy : a / b + (L : ℝ) / b = 1 := by rw [← add_div, he, div_self hb.ne']
    nlinarith [div_pos ha hb]
  refine le_trans ?_ (loss_lower hL _)
  calc
    _ = (a / b) ^ 2 * (stiffness L * frequency N L ^ 2) := by
      change stiffness L * (π / b) ^ 2 = _ * (stiffness L * (π / a) ^ 2)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hx (mul_nonneg (stiffness_pos hL).le (sq_nonneg _))

end IntervalDispersion
