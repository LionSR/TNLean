/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.PairTrial
public import TNLean.Algebra.IntervalContraction

/-!
# Cancellation of the finite-window overlap

Eliminating the vacuum parameter between the two trial inequalities
cancels the first-order loss from excluding the occupied window. The
remaining error is at most twice the squared odd mass divided by
volume. The even-wave deficit absorbs it entirely at `N ≥ 16L`.
These are project estimates.
-/

@[expose] public section

noncomputable section

open Matrix Finset IntervalDispersion
open scoped ComplexOrder MatrixOrder Real

namespace MPSTensor.WState

open Dicke

private theorem eliminate_vacuum {n l u v s a b w δ : ℝ} (hl : 0 < l) (hn : l ≤ n)
    (hm : u + v = l) (hu : 0 ≤ u) (hv : v ≤ n / 2)
    (ha : a ≤ v) (hb : 0 ≤ b) (h₀ : l * w + δ ≤ s)
    (h₂ : (u * v - n / 4 * l) * w + (n / 2 - u) * a + (n / 2 - v) * b ≤ n / 4 * (s - δ)) :
    δ ≤ s - a + 2 * u ^ 2 / n := by
  let D := n / 2 * l - u * v
  have hc : 0 ≤ n / 4 * l - u * v := by
    nlinarith only [sq_nonneg (u - v), congrArg (· ^ 2) hm, mul_le_mul_of_nonneg_right hn hl.le]
  have hp : 0 < D := by
    unfold D
    linarith [mul_pos (hl.trans_le hn) hl]
  have ht : D * (δ - (s - a)) ≤ u ^ 2 * a := by
    unfold D
    linarith only [mul_le_mul_of_nonneg_left h₀ hc, mul_le_mul_of_nonneg_left h₂ hl.le,
      mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hv)) hb, congrArg (fun x ↦ x * u * a) hm]
  have hd : n * v ≤ 2 * D := by
    unfold D
    linarith only [congrArg (· * n) hm, mul_le_mul_of_nonneg_left hv hu]
  have hn' := hl.trans_le hn
  rw [← sub_le_iff_le_add', le_div_iff₀ hn']
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_right ht hn'.le,
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ha hn'.le).trans hd) (sq_nonneg u)]

variable {N L : ℕ} [NeZero N] {δ : ℝ}

local notation "θ" => (π / (N : ℝ))

/-- Trial test on a single length-`L` matrix, with no local vacuum
entry left to optimize. -/
theorem exists_contraction_bound (h : AdmitsGap N 1 L δ) (hL : 2 ≤ L) (hN : L ≤ N) :
    ∃ X : Matrix (Fin L) (Fin L) ℂ, 0 ≤ X ∧ X ≤ 1 ∧
      δ ≤ X.realForm (fun _ ↦ 1) - X.realForm (evenWave θ) + 2 * oddMass L θ ^ 2 / N := by
  obtain ⟨X, w, hp, hu, h₀, h₂⟩ := exists_trial_bounds h hL hN
  have ha := realForm_mono hu (evenWave θ)
  rw [realForm_one] at ha
  exact ⟨X, hp, hu, eliminate_vacuum (by exact_mod_cast (by omega : 0 < L))
    (Nat.cast_le.mpr hN) (oddMass_add_evenMass L θ) (oddMass_nonneg L θ)
    (evenMass_le_half (hL.trans hN) hN) ha (realForm_nonneg hp (oddWave θ)) h₀ h₂⟩

/-- Quantitative upper bound with its negative fourth-order correction. -/
theorem gap_add_evenError_le (h : AdmitsGap N 1 L δ) (hL : 2 ≤ L) (hN : L ≤ N) :
    δ + evenError L θ / 2 ≤ stiffness L * θ ^ 2 + 2 * oddMass L θ ^ 2 / N := by
  obtain ⟨X, hp, hu, hx⟩ := exists_contraction_bound h hL hN
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  linarith only [hx, realForm_const_sub_evenWave_le hp hu hL (show 0 < θ by positivity)]

/-- The correction has the favorable sign beyond a fixed aspect ratio. -/
theorem gap_le_stiffness (h : AdmitsGap N 1 L δ) (hL : 2 ≤ L) (hN : 16 * L ≤ N) :
    δ ≤ stiffness L * θ ^ 2 := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hb : 2 * oddMass L θ ^ 2 / N ≤ evenError L θ / 2 := by
    rw [div_le_iff₀ hn]
    have hc : 16 * (L : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [oddMass_sq_le_error L θ, mul_le_mul_of_nonneg_right hc (evenError_nonneg L θ)]
  linarith only [gap_add_evenError_le h hL (by omega), hb]

/-- A uniform cubic relative error at every aspect ratio. -/
theorem gap_le_stiffness_mul (h : AdmitsGap N 1 L δ) (hL : 2 ≤ L) (hN : L ≤ N) :
    δ ≤ stiffness L * θ ^ 2 * (1 + π ^ 2 / 6 * ((L : ℝ) / N) ^ 3) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have ht := oddMass_le L θ
  have hv : L * variance L ≤ (L : ℝ) ^ 3 / 12 := by
    unfold variance
    linarith [Nat.cast_nonneg (α := ℝ) L]
  have hu : oddMass L θ ^ 2 ≤ (θ ^ 2 * stiffness L) * (θ ^ 2 * ((L : ℝ) ^ 3 / 12)) := by
    rw [sq]
    have := oddMass_nonneg L θ
    have := stiffness_pos hL
    exact mul_le_mul (ht.trans (by gcongr; exact sum_sq_le_stiffness hL))
      (ht.trans (by gcongr)) (oddMass_nonneg L θ) (by positivity)
  have hb := gap_add_evenError_le h hL hN
  calc
    _ ≤ stiffness L * θ ^ 2 + 2 * oddMass L θ ^ 2 / N := by
      linarith [evenError_nonneg L θ]
    _ ≤ stiffness L * θ ^ 2 + 2 * ((θ ^ 2 * stiffness L) * (θ ^ 2 * ((L : ℝ) ^ 3 / 12))) / N := by
      gcongr
    _ = _ := by field_simp; ring

end MPSTensor.WState
