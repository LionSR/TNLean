/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.IntervalCosine
public import TNLean.Algebra.RealQuadraticForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Chebyshev

/-!
# A sharp curvature bound for a local positive contraction

Polarize between the constant wave and the even wave. The sum
has norm at most twice the norm of the constant. The difference
is bounded by the squared coordinates, so the fourth moment
controls the remainder. We keep a negative term for finite volumes.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real
open scoped ComplexOrder MatrixOrder

namespace IntervalDispersion

variable {L : ℕ} {t : ℝ}

/-- Squared distance of the even wave to the constant. -/
def evenError (L : ℕ) (t : ℝ) : ℝ := ∑ i : Fin L, (1 - evenWave t i) ^ 2

theorem evenError_nonneg (L : ℕ) (t : ℝ) : 0 ≤ evenError L t := sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem oddMass_add_error (L : ℕ) (t : ℝ) :
    oddMass L t + evenError L t = 2 * ∑ i : Fin L, (1 - evenWave t i) := by
  rw [oddMass, evenError, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold oddWave evenWave
  linarith [sin_sq_add_cos_sq (t * coord i)]

theorem oddMass_sq_le_error (L : ℕ) (t : ℝ) :
    oddMass L t ^ 2 ≤ 4 * L * evenError L t := by
  have ht := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i : Fin L ↦ 1 - evenWave t i)
  rw [card_univ, Fintype.card_fin] at ht
  calc
    _ ≤ (oddMass L t + evenError L t) ^ 2 := by
      gcongr
      · exact oddMass_nonneg _ _
      exact le_add_of_nonneg_right (evenError_nonneg _ _)
    _ = 4 * (∑ i : Fin L, (1 - evenWave t i)) ^ 2 := by rw [oddMass_add_error]; ring
    _ ≤ _ := by unfold evenError; linarith

theorem oddMass_add_evenError_le (L : ℕ) (t : ℝ) :
    oddMass L t + evenError L t ≤ t ^ 2 * (L * variance L) := by
  rw [oddMass_add_error, ← sum_sq_coord, mul_sum, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  unfold evenWave
  linarith [one_sub_sq_div_two_le_cos (x := t * coord i)]

theorem evenError_le (L : ℕ) (t : ℝ) :
    evenError L t ≤ t ^ 4 / 4 * (L * rms L ^ 2) := by
  rw [← sum_fourth_coord, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have h : 1 - evenWave t i ≤ (t * coord i) ^ 2 / 2 :=
    sub_le_comm.mp one_sub_sq_div_two_le_cos
  exact (pow_le_pow_left₀ (sub_nonneg.mpr (cos_le_one _)) h 2).trans_eq (by ring)

private theorem sum_sq_add_evenWave_le (L : ℕ) (t : ℝ) :
    ∑ i : Fin L, (1 + evenWave t i) ^ 2 ≤ 4 * (L : ℝ) := by
  refine (sum_le_card_nsmul _ _ (4 : ℝ) fun i _ ↦ ?_).trans_eq ?_
  · unfold evenWave
    nlinarith [cos_le_one (t * coord i), neg_one_le_cos (t * coord i)]
  rw [nsmul_eq_mul, card_univ, Fintype.card_fin, mul_comm]

/-- **Optimal quadratic coefficient.** The contraction need not commute
with reflection and can have complex matrix elements. -/
theorem realForm_const_sub_evenWave_le {A : Matrix (Fin L) (Fin L) ℂ} (hp : 0 ≤ A)
    (hu : A ≤ 1) (hL : 2 ≤ L) (ht : 0 < t) :
    A.realForm (fun _ ↦ 1) - A.realForm (evenWave t) + evenError L t / 2 ≤
      stiffness L * t ^ 2 := by
  let r := 4 / (t ^ 2 * rms L)
  have hq := rms_pos hL
  have hr : 0 < r := by unfold r; positivity
  have he : r * (t ^ 2 * rms L) = 4 := div_mul_cancel₀ _ (by positivity)
  have hb := realForm_sub_le hp hu (fun _ ↦ 1) (evenWave t) r
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, one_pow, mul_one] at hb
  have hm : (L : ℝ) - ∑ i : Fin L, evenWave t i ^ 2 = oddMass L t :=
    sub_eq_of_eq_add (oddMass_add_evenMass L t).symm
  rw [hm] at hb
  have hv : r ^ 2 * evenError L t ≤ 4 * L := by
    apply (mul_le_mul_of_nonneg_left (evenError_le L t) (sq_nonneg r)).trans_eq
    linarith only [congrArg (fun a : ℝ ↦ a ^ 2 * L) he]
  have ha := mul_le_mul_of_nonneg_left (oddMass_add_evenError_le L t) hr.le
  apply le_of_mul_le_mul_left _ hr
  unfold stiffness
  unfold evenError at hv ha ⊢
  linarith only [ha, hv, hb, sum_sq_add_evenWave_le L t, congrArg (· * (L : ℝ)) he]

end IntervalDispersion
