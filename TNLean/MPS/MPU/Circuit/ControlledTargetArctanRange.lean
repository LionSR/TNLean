/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetArctanUnit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Reciprocal reduction for fixed-width arctangent

Above one, evaluate the unit-interval routine at the rounded reciprocal
and subtract from a fixed approximation of half of pi. These two rounding
steps add at most two units of the last place. The branch shares the
unit-interval word calculation with inputs below one.

This is the reciprocal reduction used in Proposition
`prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

namespace MPUCircuit

/-- The nonnegative unit-interval evaluation yields a code at most equal
to the scale. -/
theorem arctanUnitNat_le {S a : ℕ} (ha : a ≤ S) (n : ℕ) :
    arctanUnitNat S a n ≤ S := by
  unfold arctanUnitNat
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul (two_mul_arctanReducedNat_le ha)
    ((arctanHornerNat_le _ _ _ _).trans (Nat.div_le_self _ _))

/-- The constant code for half of pi at scale `S`. It can be fixed in
advance, independently of the input word. -/
noncomputable def arctanHalfPiNat (S : ℕ) : ℕ := ⌊(S : ℝ) * (Real.pi / 2)⌋₊

/-- The half-pi code lies between `S` and `2 * S`. -/
theorem arctanHalfPiNat_bounds (S : ℕ) :
    S ≤ arctanHalfPiNat S ∧ arctanHalfPiNat S ≤ 2 * S := by
  have hp : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hq : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  unfold arctanHalfPiNat
  constructor
  · apply Nat.le_floor
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg S)
  · apply Nat.floor_le_of_le
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg S)

/-- The rounded half-pi constant has error at most one unit at its scale. -/
theorem norm_arctanHalfPiNat_error {S : ℕ} (hS : 0 < S) :
    ‖(arctanHalfPiNat S : ℝ) / S - Real.pi / 2‖ ≤ (S : ℝ)⁻¹ := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hl := Nat.floor_le (show 0 ≤ (S : ℝ) * (Real.pi / 2) by positivity)
  have hu := Nat.lt_floor_add_one ((S : ℝ) * (Real.pi / 2))
  change (arctanHalfPiNat S : ℝ) ≤ (S : ℝ) * (Real.pi / 2) at hl
  change (S : ℝ) * (Real.pi / 2) < (arctanHalfPiNat S : ℝ) + 1 at hu
  have hl' : (arctanHalfPiNat S : ℝ) / S ≤ Real.pi / 2 := (div_le_iff₀ hs).mpr
    (by simpa only [mul_comm] using hl)
  have hu' : Real.pi / 2 - (arctanHalfPiNat S : ℝ) / S ≤ (S : ℝ)⁻¹ := by
    rw [← one_div, ← mul_div_cancel_right₀ (Real.pi / 2) hs.ne', ← sub_div,
      div_le_div_iff_of_pos_right hs]
    linarith
  rw [norm_sub_rev, Real.norm_of_nonneg (sub_nonneg.mpr hl')]
  exact hu'

/-- The arctangent changes by at most the change in its argument. -/
theorem norm_arctan_sub_le (x y : ℝ) :
    ‖Real.arctan x - Real.arctan y‖ ≤ ‖x - y‖ := by
  have h : LipschitzWith 1 Real.arctan := by
    apply lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan
    intro x
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.deriv_arctan,
      Real.norm_of_nonneg (by positivity)]
    exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg x))
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using h.dist_le_mul x y

/-- Fixed-point arctangent on a nonnegative argument. For an input
above the unit interval, evaluate at its rounded reciprocal and
subtract from the supplied half-pi code. -/
def arctanNonnegNat (S halfPi a n : ℕ) : ℕ :=
  if a ≤ S then arctanUnitNat S a n
  else halfPi - arctanUnitNat S (S * S / a) n

/-- Reciprocal range reduction adds at most two units of the last place,
one from forming the reciprocal and one from the half-pi constant. -/
theorem norm_arctanNonnegNat_sub_le {S a : ℕ} (hS : 0 < S) (n : ℕ) :
    ‖(arctanNonnegNat S (arctanHalfPiNat S) a n : ℝ) / S - Real.arctan ((a : ℝ) / S)‖ ≤
      (4 / 3) * (1 / 4 : ℝ) ^ n + 15 / S := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  by_cases ha : a ≤ S
  · rw [arctanNonnegNat, ite_eq_left ha]
    exact (norm_arctanUnitNat_sub_le hS ha n).trans (by gcongr; norm_num)
  · let r := S * S / a
    let x := (a : ℝ) / S
    have ha' : S < a := lt_of_not_ge ha
    have ha0 : 0 < a := hS.trans ha'
    have hxr : 0 < x := by dsimp [x]; positivity
    have hr : r ≤ S :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right S ha'.le)
    have hround := scaled_nat_div_error (S * S) a S ha0 hs
    rw [sub_div] at hround
    have hq : (↑(S * S) : ℝ) / a / S = x⁻¹ := by
      dsimp [x]
      push_cast
      field_simp
    rw [hq] at hround
    have hv : ‖Real.arctan ((r : ℝ) / S) - Real.arctan x⁻¹‖ ≤ (S : ℝ)⁻¹ := by
      refine (norm_arctan_sub_le _ _).trans ?_
      rw [norm_sub_rev, Real.norm_of_nonneg hround.1]
      exact hround.2.le
    have hunit := norm_arctanUnitNat_sub_le hS hr n
    have hpi := norm_arctanHalfPiNat_error hS
    have hsub : arctanUnitNat S r n ≤ arctanHalfPiNat S :=
      (arctanUnitNat_le hr n).trans (arctanHalfPiNat_bounds S).1
    rw [arctanNonnegNat, ite_eq_right ha, Nat.cast_sub hsub, sub_div]
    change ‖(arctanHalfPiNat S : ℝ) / S - (arctanUnitNat S r n : ℝ) / S - Real.arctan x‖ ≤ _
    rw [show Real.arctan x = Real.pi / 2 - Real.arctan x⁻¹ by
      rw [Real.arctan_inv_of_pos hxr]; ring]
    rw [show (arctanHalfPiNat S : ℝ) / S - (arctanUnitNat S r n : ℝ) / S -
        (Real.pi / 2 - Real.arctan x⁻¹) =
        ((arctanHalfPiNat S : ℝ) / S - Real.pi / 2) -
          (((arctanUnitNat S r n : ℝ) / S - Real.arctan ((r : ℝ) / S)) +
            (Real.arctan ((r : ℝ) / S) - Real.arctan x⁻¹)) by ring]
    calc
      _ ≤ (S : ℝ)⁻¹ + (((4 / 3) * (1 / 4 : ℝ) ^ n + 13 / S) + (S : ℝ)⁻¹) :=
        (norm_sub_le _ _).trans (add_le_add hpi ((norm_add_le _ _).trans (add_le_add hunit hv)))
      _ = _ := by ring

/-- Word evaluation at an input selected by the comparison with one. The
unit-interval circuit is shared between the two branches. -/
def arctanNonnegWord {w : ℕ} (f n : ℕ) (halfPi a : BitVec w) : BitVec w :=
  let S := BitVec.ofNat w (2 ^ f)
  let above := S.ult a
  let input := if above then (S * S) / a else a
  let angle := arctanUnitWord f n input
  if above then halfPi - angle else angle

/-- Under the same product and denominator bounds as the unit-interval
routine, the reciprocal branch also agrees with the integer computation. -/
theorem toNat_arctanNonnegWord {w f n : ℕ} {a halfPi : BitVec w}
    (hpi : 2 ^ f ≤ halfPi.toNat) (hw : (2 ^ (f + 1)) ^ 2 < 2 ^ w)
    (hcoeff : 2 * n + 1 < 2 ^ w) :
    (arctanNonnegWord f n halfPi a).toNat = arctanNonnegNat (2 ^ f) halfPi.toNat a.toNat n := by
  let S : ℕ := 2 ^ f
  let s := BitVec.ofNat w S
  have hS0 : 0 < S := by dsimp [S]; positivity
  have hw' : (2 * S) ^ 2 < 2 ^ w := by simpa only [S, pow_succ, Nat.mul_comm] using hw
  have hS : S < 2 ^ w := by nlinarith only [hw']
  have hSS : S * S < 2 ^ w := by linarith
  have hs : s.toNat = S := (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hS)
  have hc : s.ult a = true ↔ S < a.toNat := by rw [BitVec.ult_eq_decide, decide_eq_true_eq, hs]
  by_cases ha : a.toNat ≤ S
  · have hnot : ¬s.ult a := fun h ↦ (Nat.not_lt_of_ge ha) (hc.mp h)
    rw [arctanNonnegNat, ite_eq_left (show a.toNat ≤ 2 ^ f from ha)]
    unfold arctanNonnegWord
    simp only [← show s = BitVec.ofNat w (2 ^ f) from rfl, ite_eq_right hnot]
    exact toNat_arctanUnitWord ha hw hcoeff
  · have hyes : s.ult a := hc.mpr (Nat.lt_of_not_ge ha)
    let r := (s * s) / a
    have hr : r.toNat = S * S / a.toNat := by
      change ((s * s) / a).toNat = _
      rw [BitVec.toNat_udiv, BitVec.toNat_mul, hs, Nat.mod_eq_of_lt hSS]
    have hrS : r.toNat ≤ S := by
      rw [hr]
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right S (Nat.le_of_lt (Nat.lt_of_not_ge ha)))
    have hy := toNat_arctanUnitWord hrS hw hcoeff
    have hsub : arctanUnitWord f n r ≤ halfPi := by
      apply BitVec.le_def.mpr
      rw [hy]
      exact (arctanUnitNat_le hrS n).trans hpi
    rw [arctanNonnegNat, ite_eq_right (show ¬a.toNat ≤ 2 ^ f from ha)]
    unfold arctanNonnegWord
    simp only [← show s = BitVec.ofNat w (2 ^ f) from rfl, ite_eq_left hyes]
    change (halfPi - arctanUnitWord f n r).toNat = _
    rw [BitVec.toNat_sub_of_le hsub, hy, hr]

/-- At width `2p + 13` the reciprocal-reduced word routine
approximates arctangent on every nonnegative representable input to
error at most `2⁻ᵖ`. -/
theorem norm_arctanNonnegWord_sub_le (p : ℕ) (a : BitVec (2 * p + 13)) :
    let S : ℕ := 2 ^ (p + 5)
    let halfPi := BitVec.ofNat (2 * p + 13) (arctanHalfPiNat S)
    ‖((arctanNonnegWord (p + 5) (p + 1) halfPi a).toNat : ℝ) / S -
      Real.arctan ((a.toNat : ℝ) / S)‖ ≤ (1 / 2 : ℝ) ^ p := by
  intro S halfPi
  have hS0 : 0 < S := by dsimp [S]; positivity
  have hw : (2 ^ (p + 5 + 1)) ^ 2 < 2 ^ (2 * p + 13) := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hw' : (2 * S) ^ 2 < 2 ^ (2 * p + 13) := by
    simpa only [S, pow_succ, Nat.mul_comm] using hw
  have hhalf : halfPi.toNat = arctanHalfPiNat S :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt
      ((arctanHalfPiNat_bounds S).2.trans_lt (by nlinarith)))
  have hc : 2 * (p + 1) + 1 < 2 ^ (2 * p + 13) :=
    (show 2 * (p + 1) + 1 ≤ 2 * p + 13 by omega).trans_lt Nat.lt_two_pow_self
  have hpi : 2 ^ (p + 5) ≤ halfPi.toNat := hhalf.symm ▸ (arctanHalfPiNat_bounds S).1
  rw [toNat_arctanNonnegWord hpi hw hc, hhalf]
  refine (norm_arctanNonnegNat_sub_le hS0 (p + 1)).trans ?_
  have hpow : (1 / 4 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ p :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hround : (15 : ℝ) / S = (15 / 32 : ℝ) * (1 / 2 : ℝ) ^ p := by
    dsimp [S]
    push_cast
    rw [pow_add, one_div, inv_pow]
    norm_num
    field_simp
  rw [hround, pow_succ]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p]

/-- A sign-magnitude input and output use the same sign bit. The
arctangent error bound is unchanged when the sign is negative. -/
theorem norm_arctanSignedWord_sub_le (p : ℕ) (a : BitVec (2 * p + 13)) (negative : Bool) :
    let S : ℕ := 2 ^ (p + 5)
    let halfPi := BitVec.ofNat (2 * p + 13) (arctanHalfPiNat S)
    let v := ((arctanNonnegWord (p + 5) (p + 1) halfPi a).toNat : ℝ) / S
    let x := (a.toNat : ℝ) / S
    ‖(if negative then -v else v) - Real.arctan (if negative then -x else x)‖ ≤
      (1 / 2 : ℝ) ^ p := by
  intro S halfPi v x
  have h : ‖v - Real.arctan x‖ ≤ (1 / 2 : ℝ) ^ p := norm_arctanNonnegWord_sub_le p a
  cases negative
  · exact h
  · change ‖-v - Real.arctan (-x)‖ ≤ _
    rw [Real.arctan_neg, show -v - -Real.arctan x = -(v - Real.arctan x) by ring, norm_neg]
    exact h

end MPUCircuit
