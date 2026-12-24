/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt

/-!
# Fixed-point division and square roots

Integer division of a scaled numerator and bisection for the integer square
root give downward rounding. After division by the scale, the error is less
than one unit of the last binary place. The number of bisections is bounded
by the number of bits needed to represent the square root.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

namespace MPUCircuit

/-- Bisection for the largest integer whose square is at most `n`.
The interval has a certified lower endpoint and an excluded upper endpoint. -/
def sqrtBisect (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | steps + 1, lo, hi =>
    let mid := lo + (hi - lo) / 2
    if mid ^ 2 ≤ n then
      sqrtBisect n steps mid hi
    else
      sqrtBisect n steps lo mid

/-- An interval of length at most `2^steps` needs at most `steps`
bisections. This is the integer square-root step in the finite-precision
arithmetic of Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem sqrtBisect_eq_sqrt (n steps lo hi : ℕ)
    (hlo : lo ^ 2 ≤ n) (hhi : n < hi ^ 2) (hwidth : hi - lo ≤ 2 ^ steps) :
    sqrtBisect n steps lo hi = n.sqrt := by
  induction steps generalizing lo hi with
  | zero =>
    change lo = n.sqrt
    have h₁ := Nat.le_sqrt'.2 hlo
    have h₂ := Nat.sqrt_lt'.2 hhi
    rw [pow_zero] at hwidth
    omega
  | succ steps ih =>
    rw [sqrtBisect]
    dsimp only
    rw [pow_succ] at hwidth
    split
    · exact ih _ _ (by assumption) hhi (by omega)
    · exact ih _ _ hlo (by omega) (by omega)

/-- For an unsigned input strictly below `(2^w)^2`, the interval
from zero to `2^w` gives the integer square root in `w` steps. -/
theorem sqrtBisect_word_eq_sqrt (n w : ℕ) (hn : n < (2 ^ w) ^ 2) :
    sqrtBisect n w 0 (2 ^ w) = n.sqrt :=
  sqrtBisect_eq_sqrt n w 0 _ (by simp) hn (by simp)

/-- Viewing an integer quotient at positive scale `s` introduces a
downward rounding error smaller than `1 / s`. -/
theorem scaled_nat_div_error (a b : ℕ) (s : ℝ) (hb : 0 < b) (hs : 0 < s) :
    0 ≤ ((a : ℝ) / b - (a / b : ℕ)) / s ∧
      ((a : ℝ) / b - (a / b : ℕ)) / s < s⁻¹ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hdiv : (a % b : ℝ) + (b : ℝ) * (a / b : ℕ) = a := by
    exact_mod_cast Nat.mod_add_div a b
  have hmod : (a % b : ℝ) < b := by exact_mod_cast Nat.mod_lt a hb
  have hid : (a : ℝ) / b - (a / b : ℕ) = (a % b : ℝ) / b := by
    field_simp
    linarith
  rw [hid]
  refine ⟨by positivity, ?_⟩
  exact (div_lt_div_of_pos_right ((div_lt_one hb').2 hmod) hs).trans_eq (one_div s)

/-- Placing the binary point after `f` fractional digits in the quotient
obtained by integer division of the scaled numerator gives downward
rounding with error strictly less than one unit in its last place. -/
theorem scaled_div_error (a b f : ℕ) (hb : 0 < b) :
    let scale : ℝ := 2 ^ f
    let approx : ℝ := ((a * 2 ^ f / b : ℕ) : ℝ) / scale
    0 ≤ (a : ℝ) / b - approx ∧ (a : ℝ) / b - approx < scale⁻¹ := by
  intro scale approx
  have hs : 0 < scale := by dsimp [scale]; positivity
  have h := scaled_nat_div_error (a * 2 ^ f) b scale hb hs
  have hn : (↑(a * 2 ^ f : ℕ) : ℝ) = (a : ℝ) * scale := by
    simp [scale]
  have hid : ((↑(a * 2 ^ f : ℕ) : ℝ) / b - (a * 2 ^ f / b : ℕ)) / scale =
      (a : ℝ) / b - approx := by
    rw [hn, sub_div]
    congr 1
    field_simp
  simpa only [hid] using h

/-- After placing the binary point at a positive scale, an integer square
root rounds downward and differs from the real square root by less than
one unit at that scale. -/
theorem scaled_sqrt_error (n : ℕ) (s : ℝ) (hs : 0 < s) :
    0 ≤ Real.sqrt n / s - (n.sqrt : ℝ) / s ∧
      Real.sqrt n / s - (n.sqrt : ℝ) / s < s⁻¹ := by
  have hle : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg n.sqrt)]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.sqrt_le' n
  have hlt : Real.sqrt n < (n.sqrt : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (n.sqrt : ℝ) + 1)]
    apply Real.sqrt_lt_sqrt (Nat.cast_nonneg n)
    exact_mod_cast (Nat.sqrt_lt'.1 (Nat.lt_succ_self n.sqrt))
  rw [← sub_div]
  exact ⟨div_nonneg (sub_nonneg.mpr hle) hs.le,
    (div_lt_div_of_pos_right (by linarith : Real.sqrt n - (n.sqrt : ℝ) < 1) hs).trans_eq
      (one_div s)⟩

/-- The bisection recurrence performed on unsigned words. -/
def sqrtBisectWord {w : ℕ} (q : BitVec w) : ℕ → BitVec w → BitVec w → BitVec w
  | 0, lo, _ => lo
  | steps + 1, lo, hi =>
    let mid := lo + (hi - lo) / 2
    if mid * mid ≤ q then
      sqrtBisectWord q steps mid hi
    else
      sqrtBisectWord q steps lo mid

/-- Bisection on unsigned words implements the integer recurrence
when the square of the upper endpoint fits. -/
theorem toNat_sqrtBisectWord {w steps : ℕ} (hw : 2 < 2 ^ w) (q lo hi : BitVec w)
    (horder : lo.toNat ≤ hi.toNat) (hhi : hi.toNat ^ 2 < 2 ^ w) :
    (sqrtBisectWord q steps lo hi).toNat = sqrtBisect q.toNat steps lo.toNat hi.toNat := by
  induction steps generalizing lo hi with
  | zero => rfl
  | succ steps ih =>
    let b := lo + (hi - lo) / 2
    let m := lo.toNat + (hi.toNat - lo.toNat) / 2
    have hlom : lo.toNat ≤ m := Nat.le_add_right _ _
    have hmhi : m ≤ hi.toNat := by
      have hh := Nat.div_le_self (hi.toNat - lo.toNat) 2
      dsimp [m]
      omega
    have hm : b.toNat = m := by
      dsimp [b]
      rw [BitVec.toNat_udiv, BitVec.toNat_sub_of_le (BitVec.le_def.mpr horder)]
      change (lo.toNat + (hi.toNat - lo.toNat) / (BitVec.ofNat w 2).toNat) % 2 ^ w = m
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (hmhi.trans_lt hi.isLt)]
    have hsq : m ^ 2 < 2 ^ w := (Nat.pow_le_pow_left hmhi _).trans_lt hhi
    have hcmp : (b * b ≤ q) ↔ m ^ 2 ≤ q.toNat := by
      rw [BitVec.le_def, BitVec.toNat_mul, hm, ← sq, Nat.mod_eq_of_lt hsq]
    rw [sqrtBisectWord, sqrtBisect]
    change (if b * b ≤ q then sqrtBisectWord q steps b hi
      else sqrtBisectWord q steps lo b).toNat =
      if m ^ 2 ≤ q.toNat then sqrtBisect q.toNat steps m hi.toNat
      else sqrtBisect q.toNat steps lo.toNat m
    by_cases h : m ^ 2 ≤ q.toNat
    · rw [ite_eq_left (hcmp.mpr h), ite_eq_left h,
        ih b hi (by rwa [hm]) hhi, hm]
    · rw [ite_eq_right (fun hb ↦ h (hcmp.mp hb)), ite_eq_right h,
        ih lo b (by rwa [hm]) (by rwa [hm]), hm]

end MPUCircuit
