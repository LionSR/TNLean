/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetDotProduct
public import TNLean.MPS.MPU.Circuit.ControlledTargetFixedPoint

/-!
# Fixed-point division and length for QR elimination

The Givens numerators are Gaussian integers at the squared scale.
Divide their signed coordinates by an unsigned word at the input
scale, using truncation toward zero. The divisor is the integer
square root of the four squared components of the pivot pair.

This is the row arithmetic in Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

namespace MPUCircuit

/-- Divide a signed word by an unsigned word, rounding toward zero. -/
def signedDivUnsigned {w : ℕ} (x d : BitVec w) : BitVec w :=
  let q := x.abs / d
  if x.msb then -q else q

private theorem abs_toNat_of_fits {w : ℕ} (x : BitVec w) (hx : 2 * |x.toInt| < (2 : ℤ) ^ w) :
    x.abs.toNat = x.toInt.natAbs := by
  rcases w with rfl | w
  · simp [BitVec.eq_nil x]
  have hw : 0 < w + 1 := Nat.succ_pos w
  have hne : x ≠ BitVec.intMin (w + 1) := by
    intro h
    rw [h, BitVec.toInt_intMin_of_pos hw, abs_neg, abs_of_nonneg (by positivity),
      ← pow_succ', show w + 1 - 1 + 1 = w + 1 by omega] at hx
    exact (lt_irrefl _ hx)
  have he := BitVec.toInt_abs_eq_natAbs_of_ne_intMin hne
  have hx' : x.abs.msb = false := by
    rw [BitVec.msb_eq_toInt, he]
    simp
  rw [← BitVec.toNat_toInt_of_msb _ hx', he, Int.toNat_natCast]

/-- The signed quotient agrees with integer division truncated toward zero.
The numerator is strictly inside the symmetric signed range, so its absolute
value and the quotient are representable. -/
theorem toInt_signedDivUnsigned {w : ℕ} (x d : BitVec w)
    (hx : 2 * |x.toInt| < (2 : ℤ) ^ w) :
    (signedDivUnsigned x d).toInt = x.toInt.tdiv (d.toNat : ℤ) := by
  let q := x.abs / d
  have hx' := abs_toNat_of_fits x hx
  have hcast : 2 * x.toInt.natAbs < (2 : ℕ) ^ w := by
    exact_mod_cast (show 2 * (x.toInt.natAbs : ℤ) < (2 : ℤ) ^ w from by simpa using hx)
  have hq : q.toNat = x.toInt.natAbs / d.toNat := by
    simp only [q, BitVec.toNat_udiv, hx']
  have hq' : 2 * q.toNat < (2 : ℕ) ^ w := by
    rw [hq]
    exact (Nat.mul_le_mul_left 2 (Nat.div_le_self _ _)).trans_lt hcast
  have hmsb : q.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr hq'
  have hqint := BitVec.toInt_eq_toNat_of_lt hq'
  unfold signedDivUnsigned
  change (if x.msb then -q else q).toInt = _
  cases hs : x.msb with
  | false =>
    rw [ite_eq_right Bool.false_ne_true, hqint, hq, Int.ofNat_tdiv]
    have hp := BitVec.toInt_nonneg_of_msb_false hs
    rw [Int.natAbs_of_nonneg hp]
  | true =>
    rw [ite_eq_left rfl, BitVec.toInt_neg_eq_of_msb hmsb, hqint, hq, Int.ofNat_tdiv, ← Int.neg_tdiv]
    have hn := BitVec.toInt_neg_of_msb_true hs
    have he : -(x.toInt.natAbs : ℤ) = x.toInt := by omega
    rw [he]

private theorem abs_tdiv_sub_div_le (a : ℤ) (d : ℕ) (hd : 0 < d) (S : ℝ) (hS : 0 < S) :
    |((a.tdiv (d : ℤ) : ℤ) : ℝ) / S - (a : ℝ) / ((d : ℝ) * S)| ≤ S⁻¹ := by
  have hn (n : ℕ) : |((n / d : ℕ) : ℝ) / S - (n : ℝ) / ((d : ℝ) * S)| ≤ S⁻¹ := by
    have h := scaled_nat_div_error n d S hd hS
    rw [← div_div, abs_sub_comm, ← sub_div, abs_of_nonneg h.1]
    exact h.2.le
  by_cases ha : 0 ≤ a
  · lift a to ℕ using ha
    simpa only [← Int.ofNat_tdiv, Int.cast_natCast] using hn a
  · have he : a = -(a.natAbs : ℤ) := by omega
    have h := hn a.natAbs
    nth_rw 1 2 [he]
    rw [Int.neg_tdiv, ← Int.ofNat_tdiv, Int.cast_neg, Int.cast_natCast, Int.cast_neg,
      Int.cast_natCast, neg_div, neg_div, ← neg_sub, abs_neg]
    simpa only [neg_sub_neg] using h

namespace ComplexWord

/-- Divide the unscaled integer accumulator by the positive length word.
The accumulator uses the squared scale and the divisor uses the input scale. -/
def divideRawDot {w : ℕ} (xs : List (ComplexWord w × ComplexWord w)) (d : BitVec w) :
    ComplexWord w :=
  let z := rawDot xs
  (signedDivUnsigned z.1 d, signedDivUnsigned z.2 d)

/-- Dividing both integer accumulator coordinates by the same positive
length word costs at most two units of the last place in complex modulus. -/
theorem norm_decode_divideRawDot_sub_le {w : ℕ} (f : ℕ)
    (xs : List (ComplexWord w × ComplexWord w)) (d : BitVec w) (hd : 0 < d.toNat)
    (hr : 2 * |(gaussianDot xs).re| < (2 : ℤ) ^ w)
    (hi : 2 * |(gaussianDot xs).im| < (2 : ℤ) ^ w) :
    ‖(divideRawDot xs d).decode f - (xs.map fun p ↦ p.1.decode f * p.2.decode f).sum /
      (((d.toNat : ℝ) / 2 ^ f : ℝ) : ℂ)‖ ≤ 2 * (2 ^ f : ℝ)⁻¹ := by
  let z := gaussianDot xs
  let S : ℝ := 2 ^ f
  have hS : 0 < S := by positivity
  have hscale : (2 : ℂ) ^ f = (S : ℂ) := by simp [S]
  have hcast : (d.toNat : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hcastS : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hout : (divideRawDot xs d).toGaussian =
      ⟨z.re.tdiv (d.toNat : ℤ), z.im.tdiv (d.toNat : ℤ)⟩ := by
    unfold divideRawDot
    rw [rawDot_eq_ofGaussian]
    have hr' : 2 * |(BitVec.ofInt w z.re).toInt| < (2 : ℤ) ^ w := by
      rwa [toInt_ofInt_of_abs_lt hr]
    have hi' : 2 * |(BitVec.ofInt w z.im).toInt| < (2 : ℤ) ^ w := by
      rwa [toInt_ofInt_of_abs_lt hi]
    change (⟨(signedDivUnsigned (BitVec.ofInt w z.re) d).toInt,
      (signedDivUnsigned (BitVec.ofInt w z.im) d).toInt⟩ : GaussianInt) = _
    rw [toInt_signedDivUnsigned _ _ hr', toInt_signedDivUnsigned _ _ hi',
      toInt_ofInt_of_abs_lt hr, toInt_ofInt_of_abs_lt hi]
  rw [decode, hout, sum_decode_mul, hscale]
  have he : (z : ℂ) / ((S : ℂ) * (S : ℂ)) / (((d.toNat : ℝ) / S : ℝ) : ℂ) =
      (z : ℂ) / (((d.toNat : ℝ) * S : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [he]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, GaussianInt.re_toComplex,
    GaussianInt.im_toComplex, ← GaussianInt.intCast_re z, ← GaussianInt.intCast_im z, two_mul]
  exact add_le_add (abs_tdiv_sub_div_le z.re d.toNat hd S hS)
    (abs_tdiv_sub_div_le z.im d.toNat hd S hS)

/-- The sum of the four squared integer components of a complex pair. -/
def pairLengthSq {w : ℕ} (a b : ComplexWord w) : ℤ :=
  a.1.toInt ^ 2 + a.2.toInt ^ 2 + b.1.toInt ^ 2 + b.2.toInt ^ 2

/-- The integer sum of squares represented in the word ring. -/
def pairLengthSqWord {w : ℕ} (a b : ComplexWord w) : BitVec w :=
  a.1 * a.1 + a.2 * a.2 + b.1 * b.1 + b.2 * b.2

/-- Rounded length of a pair of complex numbers, computed from one
integer square root of the four squared coordinates. -/
def pairLengthWord {w : ℕ} (f : ℕ) (a b : ComplexWord w) : BitVec w :=
  sqrtBisectWord (pairLengthSqWord a b) (f + 2) 0 (BitVec.ofNat w (2 ^ (f + 2)))

private theorem pairLengthSqWord_eq {w : ℕ} (a b : ComplexWord w) :
    pairLengthSqWord a b = BitVec.ofInt w (pairLengthSq a b) := by
  simp [pairLengthSqWord, pairLengthSq, pow_two, BitVec.ofInt_add, BitVec.ofInt_mul]

private theorem norm_decode_sq_mul_scale_sq {w : ℕ} (f : ℕ) (a : ComplexWord w) :
    ‖a.decode f‖ ^ 2 * (2 ^ f : ℝ) ^ 2 = (a.1.toInt : ℝ) ^ 2 + (a.2.toInt : ℝ) ^ 2 := by
  rw [decode, Complex.norm_div, Complex.norm_pow, Complex.norm_ofNat, div_pow,
    div_mul_cancel₀ _ (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  simp only [toGaussian, pow_two]

/-- Compute the squared modulus of a represented entry at the squared scale. -/
def modulusSqWord {w : ℕ} (a : ComplexWord w) : BitVec w :=
  a.1 * a.1 + a.2 * a.2

/-- The unsigned score used for pivot selection agrees with the squared
modulus of the represented number, times the square of the scale. -/
theorem toReal_modulusSqWord {w f : ℕ} (a : ComplexWord w) (ha : ‖a.decode f‖ ≤ 2)
    (hw : 2 * f + 2 < w) :
    ((a.modulusSqWord.toNat : ℕ) : ℝ) = ‖a.decode f‖ ^ 2 * (2 ^ f : ℝ) ^ 2 := by
  let z : ℤ := a.1.toInt ^ 2 + a.2.toInt ^ 2
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have he : (z : ℝ) = ‖a.decode f‖ ^ 2 * (2 ^ f : ℝ) ^ 2 := by
    push_cast [z]
    exact (norm_decode_sq_mul_scale_sq f a).symm
  have hfit : z < (2 : ℤ) ^ w := by
    have hs : (z : ℝ) ≤ (2 : ℝ) ^ (2 * f + 2) := by
      rw [he]
      calc
        _ ≤ 4 * (2 ^ f : ℝ) ^ 2 := by
          have hsq : ‖a.decode f‖ ^ 2 ≤ 4 := by
            exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq (by norm_num)
          exact mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = _ := by
          rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
          congr 1
          omega
    exact_mod_cast hs.trans_lt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hw)
  have hword : a.modulusSqWord = BitVec.ofInt w z := by
    simp [modulusSqWord, z, pow_two, BitVec.ofInt_add, BitVec.ofInt_mul]
  have hz' := Int.toNat_of_nonneg hz
  have hfit' : z.toNat < (2 : ℕ) ^ w := by
    exact_mod_cast (show (z.toNat : ℤ) < (2 : ℤ) ^ w by rwa [hz'])
  have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast hz'
  rw [hword, ← hz', BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit', hcast, he]

private theorem pairLengthSq_toReal {w : ℕ} (f : ℕ) (a b : ComplexWord w) :
    ((pairLengthSq a b : ℤ) : ℝ) =
      (‖a.decode f‖ ^ 2 + ‖b.decode f‖ ^ 2) * (2 ^ f : ℝ) ^ 2 := by
  push_cast [pairLengthSq]
  rw [add_mul, norm_decode_sq_mul_scale_sq, norm_decode_sq_mul_scale_sq]
  ring

/-- The rounded length of two represented entries of modulus at most two
is below the exact length by less than one unit in its last place. -/
theorem pairLengthWord_error {w f : ℕ} (a b : ComplexWord w)
    (ha : ‖a.decode f‖ ≤ 2) (hb : ‖b.decode f‖ ≤ 2) (hw : 2 * f + 4 < w) :
    let r := Real.sqrt (‖a.decode f‖ ^ 2 + ‖b.decode f‖ ^ 2)
    let R := ((pairLengthWord f a b).toNat : ℝ) / 2 ^ f
    0 ≤ r - R ∧ r - R < (2 ^ f : ℝ)⁻¹ := by
  intro r R
  let n := (pairLengthSq a b).toNat
  let h : ℕ := 2 ^ (f + 2)
  let S : ℝ := 2 ^ f
  have hS : 0 < S := by positivity
  have hn : (n : ℤ) = pairLengthSq a b := Int.toNat_of_nonneg (by unfold pairLengthSq; positivity)
  have he : (n : ℝ) = (‖a.decode f‖ ^ 2 + ‖b.decode f‖ ^ 2) * S ^ 2 := by
    rw [← pairLengthSq_toReal]
    exact_mod_cast hn
  have hn' : n < h ^ 2 := by
    have hbnd : (‖a.decode f‖ ^ 2 + ‖b.decode f‖ ^ 2) ≤ 8 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) ha 2, pow_le_pow_left₀ (norm_nonneg _) hb 2]
    have hbnd' := mul_le_mul_of_nonneg_right hbnd (sq_nonneg S)
    have hh : (h : ℝ) = 4 * S := by simp [h, S, pow_add, mul_comm]
    have hn'' : (n : ℝ) < (h : ℝ) ^ 2 := by
      rw [he, hh]
      linarith [sq_pos_of_pos hS]
    exact_mod_cast hn''
  have hfit : h ^ 2 < 2 ^ w := by
    change (2 ^ (f + 2) : ℕ) ^ 2 < 2 ^ w
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hword : (pairLengthSqWord a b).toNat = n := by
    rw [pairLengthSqWord_eq, ← hn, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hn'.trans hfit)]
  have hh : (BitVec.ofNat w h).toNat = h := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((by nlinarith only : h ≤ h ^ 2).trans_lt hfit)]
  have h2 : 2 < 2 ^ w := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ))
      (show 1 < w by omega)
  have hlen : (pairLengthWord f a b).toNat = n.sqrt := by
    unfold pairLengthWord
    change (sqrtBisectWord (pairLengthSqWord a b) (f + 2) 0 (BitVec.ofNat w h)).toNat = _
    rw [toNat_sqrtBisectWord h2 _ _ _ (by simp) (by rwa [hh]), hword, hh]
    exact sqrtBisect_word_eq_sqrt n (f + 2) hn'
  have hreal : Real.sqrt n / S = r := by
    rw [he, Real.sqrt_mul (by positivity), Real.sqrt_sq hS.le, mul_div_cancel_right₀ _ hS.ne']
  simpa only [R, hlen, hreal] using scaled_sqrt_error n S hS

end ComplexWord
end MPUCircuit
