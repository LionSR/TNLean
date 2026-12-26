/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetArctanFixedPoint
public import TNLean.MPS.MPU.Circuit.ControlledTargetFixedPoint
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Rounding bound for fixed-point arctangent on the unit interval

Compute the reduced argument by an integer square root and a scaled
quotient. Evaluate the Horner polynomial at the square of this
argument and multiply by twice the argument. Each operation uses an
explicit integer scale, and the total error is the series tail plus
thirteen units in the last place.

Source: the angle calculation in Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

namespace MPUCircuit

/-- The nonnegative half-angle argument, represented at integer scale
`S`. The input `a` represents `a / S`. -/
def arctanReducedNat (S a : ℕ) : ℕ :=
  S * a / (S + (S ^ 2 + a ^ 2).sqrt)

/-- For an input in the unit interval the reduced argument occupies at
most half of the unit interval, including after square-root rounding. -/
theorem two_mul_arctanReducedNat_le {S a : ℕ} (ha : a ≤ S) :
    2 * arctanReducedNat S a ≤ S := by
  let d := S + (S ^ 2 + a ^ 2).sqrt
  let r := arctanReducedNat S a
  have hd : 2 * S ≤ d := by
    have := (Nat.le_sqrt'.2 (Nat.le_add_right (S ^ 2) (a ^ 2)) : S ≤ (S ^ 2 + a ^ 2).sqrt)
    dsimp [d]
    omega
  have hr : r * d ≤ S * a := Nat.div_mul_le_self (S * a) d
  have hp : (2 * r) * S ≤ S * S := calc
    (2 * r) * S = r * (2 * S) := by ring
    _ ≤ r * d := Nat.mul_le_mul_left r hd
    _ ≤ S * a := hr
    _ ≤ S * S := Nat.mul_le_mul_left S ha
  by_cases hS : S = 0
  · simp [hS, arctanReducedNat]
  · exact Nat.le_of_mul_le_mul_right hp (Nat.pos_of_ne_zero hS)

/-- The downward rounding of the square root and of the quotient changes
the reduced argument by at most two units in the last place. -/
theorem norm_arctanReducedNat_sub_le {S a : ℕ} (hS : 0 < S) (ha : a ≤ S) :
    ‖(arctanReducedNat S a : ℝ) / S - arctanReducedArgument ((a : ℝ) / S)‖ ≤ 2 / S := by
  let q := S ^ 2 + a ^ 2
  let d := S + q.sqrt
  let D : ℝ := S + Real.sqrt q
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hd₀ : S ≤ d := Nat.le_add_right _ _
  have hd : 0 < d := hS.trans_le hd₀
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : (S : ℝ) ≤ d := by exact_mod_cast hd₀
  have hsa : (a : ℝ) ≤ S := by exact_mod_cast ha
  have hroot := scaled_sqrt_error q 1 (by norm_num)
  simp only [div_one, inv_one] at hroot
  have hDd : 0 ≤ D - d ∧ D - d ≤ 1 := by
    dsimp [D, d]
    push_cast
    constructor <;> linarith only [hroot.1, hroot.2]
  have hD : 0 < D := by linarith only [hDd.1, hd']
  have hSD : (S : ℝ) ≤ D := by linarith only [hDd.1, hsd]
  have hsqrt : Real.sqrt (1 + ((a : ℝ) / S) ^ 2) = Real.sqrt q / S := by
    have hq : (q : ℝ) = (S : ℝ) ^ 2 + (a : ℝ) ^ 2 := by simp [q]
    have heq : 1 + ((a : ℝ) / S) ^ 2 = (q : ℝ) / (S : ℝ) ^ 2 := by
      rw [hq]
      field_simp
    rw [heq, Real.sqrt_div (Nat.cast_nonneg q), Real.sqrt_sq hs.le]
  have hx : arctanReducedArgument ((a : ℝ) / S) = (a : ℝ) / D := by
    rw [arctanReducedArgument, hsqrt]
    dsimp [D]
    field_simp
  have hdiff : (a : ℝ) / d - (a : ℝ) / D = (a : ℝ) * (D - d) / (d * D) := by
    field_simp
  have hδ : 0 ≤ (a : ℝ) / d - (a : ℝ) / D ∧ (a : ℝ) / d - (a : ℝ) / D ≤ (S : ℝ)⁻¹ := by
    rw [hdiff]
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg a) hDd.1) (by positivity), ?_⟩
    calc
      _ ≤ (S : ℝ) / (d * D) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [mul_one] using mul_le_mul hsa hDd.2 hDd.1 hs.le
      _ ≤ (S : ℝ) / (S * S) :=
        div_le_div_of_nonneg_left hs.le (by positivity) (mul_le_mul hsd hSD hs.le hd'.le)
      _ = _ := by field_simp
  have hround := scaled_nat_div_error (S * a) d S hd hs
  rw [sub_div] at hround
  have hquot : ((↑(S * a) : ℝ) / d) / S = (a : ℝ) / d := by
    push_cast
    field_simp
  rw [hquot] at hround
  rw [hx]
  change ‖(↑(S * a / d) : ℝ) / S - (a : ℝ) / D‖ ≤ _
  rw [Real.norm_eq_abs, abs_le, show 2 / (S : ℝ) = 2 * (S : ℝ)⁻¹ from div_eq_mul_inv _ _]
  constructor <;> linarith only [hround.1, hround.2, hδ.1, hδ.2]

/-- Fixed-point approximation of arctangent on a nonnegative input
`a / S ≤ 1`, with `n` terms of the reduced series. -/
def arctanUnitNat (S a n : ℕ) : ℕ :=
  let r := arctanReducedNat S a
  let m := r * r / S
  2 * r * arctanHornerNat S m 0 n / S

/-- The fixed-point approximation has the error from the series tail
plus at most thirteen units in the last place of the chosen scale. -/
theorem norm_arctanUnitNat_sub_le {S a : ℕ} (hS : 0 < S) (ha : a ≤ S) (n : ℕ) :
    ‖(arctanUnitNat S a n : ℝ) / S - Real.arctan ((a : ℝ) / S)‖ ≤
      (4 / 3) * (1 / 4 : ℝ) ^ n + 13 / S := by
  let r := arctanReducedNat S a
  let m := r * r / S
  let y := arctanHornerNat S m 0 n
  let x := (a : ℝ) / S
  let e := arctanReducedArgument x
  let z := (r : ℝ) / S
  let H := arctanHorner (e ^ 2) 0 n
  let Y := (y : ℝ) / S
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hr := two_mul_arctanReducedNat_le ha
  change 2 * r ≤ S at hr
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z ≤ 1 / 2 := by
    have hh : 2 * (r : ℝ) ≤ S := by exact_mod_cast hr
    rw [show z = (r : ℝ) / S from rfl, div_le_iff₀ hs]
    linarith only [hh]
  have hx : ‖x‖ ≤ 1 := by
    change ‖(a : ℝ) / S‖ ≤ 1
    rw [Real.norm_of_nonneg (by positivity), div_le_one hs]
    exact_mod_cast ha
  have he : 0 ≤ e := by dsimp [e, arctanReducedArgument, x]; positivity
  have he' : e ≤ 1 / 2 := by
    have hh : ‖e‖ ≤ 1 / 2 := norm_arctanReducedArgument_le x hx
    rwa [Real.norm_of_nonneg he] at hh
  have ht : ‖e ^ 2‖ ≤ 1 / 4 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ he he' 2).trans_eq (by norm_num)
  have hm : 4 * m ≤ S := by
    have hm' : m * S ≤ r * r := Nat.div_mul_le_self _ _
    have hh := Nat.mul_le_mul hr hr
    refine Nat.le_of_mul_le_mul_right ?_ hS
    calc
      4 * m * S = 4 * (m * S) := Nat.mul_assoc _ _ _
      _ ≤ 4 * (r * r) := Nat.mul_le_mul_left 4 hm'
      _ = 2 * r * (2 * r) := by ring
      _ ≤ S * S := hh
  have hre : ‖z - e‖ ≤ 2 / S := norm_arctanReducedNat_sub_le hS ha
  have hmul := scaled_nat_div_error (r * r) S S hS hs
  rw [sub_div] at hmul
  have hmul' : (↑(r * r) : ℝ) / S / S = z ^ 2 := by
    dsimp [z]
    push_cast
    ring
  rw [hmul'] at hmul
  change 0 ≤ z ^ 2 - (m : ℝ) / S ∧ z ^ 2 - (m : ℝ) / S < _ at hmul
  have hmerr : ‖(m : ℝ) / S - e ^ 2‖ ≤ 3 / S := by
    have h₁ : ‖(m : ℝ) / S - z ^ 2‖ ≤ (S : ℝ)⁻¹ := by
      rw [norm_sub_rev, Real.norm_of_nonneg hmul.1]
      exact hmul.2.le
    have h₂ : ‖z ^ 2 - e ^ 2‖ ≤ 2 / S := by
      rw [show z ^ 2 - e ^ 2 = (z - e) * (z + e) by ring, norm_mul,
        Real.norm_of_nonneg (add_nonneg hz he)]
      have hsum : z + e ≤ 1 := by linarith only [hz', he']
      exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)).trans (by simpa using hre)
    calc
      _ ≤ ‖(m : ℝ) / S - z ^ 2‖ + ‖z ^ 2 - e ^ 2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (S : ℝ)⁻¹ + 2 / S := add_le_add h₁ h₂
      _ = _ := by ring
  have hH : ‖H‖ ≤ 4 / 3 := norm_arctanHorner_le _ ht 0 n
  have hY : ‖Y - H‖ ≤ (20 / 3) / S := by
    refine (norm_arctanHornerNat_sub_le hS hm ht hmerr 0 n).trans_eq ?_
    ring
  have hout := scaled_nat_div_error (2 * r * y) S S hS hs
  rw [sub_div] at hout
  have hout' : (↑(2 * r * y) : ℝ) / S / S = 2 * z * Y := by
    dsimp [z, Y]
    push_cast
    ring
  rw [hout'] at hout
  have hround : ‖(arctanUnitNat S a n : ℝ) / S - 2 * z * Y‖ ≤ (S : ℝ)⁻¹ := by
    change ‖(↑(2 * r * y / S) : ℝ) / S - 2 * z * Y‖ ≤ _
    rw [norm_sub_rev, Real.norm_of_nonneg hout.1]
    exact hout.2.le
  have hseries : arctanReducedSeries x n = 2 * e * H := arctanReducedSeries_eq_horner x n
  have hmain : ‖2 * z * Y - arctanReducedSeries x n‖ ≤ 12 / S := by
    rw [hseries, show 2 * z * Y - 2 * e * H =
      (2 * z) * (Y - H) + 2 * (z - e) * H by ring]
    calc
      _ ≤ ‖(2 * z) * (Y - H)‖ + ‖2 * (z - e) * H‖ := norm_add_le _ _
      _ ≤ 1 * ((20 / 3) / S) + 2 * (2 / S) * (4 / 3) := by
        simp only [norm_mul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
          Real.norm_of_nonneg hz]
        exact add_le_add (mul_le_mul (by linarith only [hz']) hY (norm_nonneg _) zero_le_one)
          (mul_le_mul (mul_le_mul_of_nonneg_left hre (by norm_num)) hH
            (norm_nonneg _) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ ‖(arctanUnitNat S a n : ℝ) / S - 2 * z * Y‖ + ‖2 * z * Y - Real.arctan x‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (S : ℝ)⁻¹ + (12 / S + (4 / 3) * (1 / 4 : ℝ) ^ n) := by
      apply add_le_add hround
      refine (norm_sub_le_norm_sub_add_norm_sub _ (arctanReducedSeries x n) _).trans ?_
      exact add_le_add hmain
        (by rw [norm_sub_rev]; exact norm_arctan_sub_arctanReducedSeries_le x hx n)
    _ = _ := by ring

/-- With `p + 5` fractional digits and `p + 1` terms, the absolute
error on the unit interval is at most `2⁻ᵖ`. -/
theorem norm_arctanUnitNat_sub_le_binary (p a : ℕ) (ha : a ≤ 2 ^ (p + 5)) :
    ‖(arctanUnitNat (2 ^ (p + 5)) a (p + 1) : ℝ) / (2 ^ (p + 5) : ℕ) -
      Real.arctan ((a : ℝ) / (2 ^ (p + 5) : ℕ))‖ ≤ (1 / 2 : ℝ) ^ p := by
  refine (norm_arctanUnitNat_sub_le (by positivity) ha (p + 1)).trans ?_
  have hpow : (1 / 4 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ p :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hround : (13 : ℝ) / (2 ^ (p + 5) : ℕ) = (13 / 32 : ℝ) * (1 / 2 : ℝ) ^ p := by
    push_cast
    rw [pow_add, one_div, inv_pow]
    norm_num
    field_simp
  rw [hround, pow_succ]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p]

/-- Word evaluation of the arctangent approximation on the unit
interval. The square root is computed in `f + 1` bisections. -/
def arctanUnitWord {w : ℕ} (f n : ℕ) (a : BitVec w) : BitVec w :=
  let S := BitVec.ofNat w (2 ^ f)
  let root := sqrtBisectWord (S * S + a * a) (f + 1) 0 (BitVec.ofNat w (2 ^ (f + 1)))
  let r := S * a / (S + root)
  let m := r * r / S
  2 * r * arctanHornerWord S m 0 n / S

/-- The word evaluation agrees with its integer specification. The
word width accommodates the squares in the bisection and all coefficient
denominators. These bounds also cover every other intermediate value. -/
theorem toNat_arctanUnitWord {w f n : ℕ} {a : BitVec w}
    (ha : a.toNat ≤ 2 ^ f) (hw : (2 ^ (f + 1)) ^ 2 < 2 ^ w)
    (hcoeff : 2 * n + 1 < 2 ^ w) :
    (arctanUnitWord f n a).toNat = arctanUnitNat (2 ^ f) a.toNat n := by
  let S : ℕ := 2 ^ f
  let s := BitVec.ofNat w S
  let hi := BitVec.ofNat w (2 ^ (f + 1))
  let q := S ^ 2 + a.toNat ^ 2
  let v := s * s + a * a
  let b := sqrtBisectWord v (f + 1) 0 hi
  let r := arctanReducedNat S a.toNat
  let m := r * r / S
  let y := arctanHornerNat S m 0 n
  let r' := s * a / (s + b)
  let m' := r' * r' / s
  have hS0 : 0 < S := by dsimp [S]; positivity
  have hhi : 2 ^ (f + 1) = 2 * S := by simp [S, pow_succ, Nat.mul_comm]
  have hW : (2 * S) ^ 2 < 2 ^ w := hhi ▸ hw
  have hsq : (2 * S) ^ 2 = 4 * (S * S) := by ring
  rw [hsq] at hW
  have hle : S ≤ S * S := Nat.le_mul_self S
  have hS : S < 2 ^ w := by omega
  have hSS : S * S < 2 ^ w := by omega
  have htwo : 2 < 2 ^ w := by omega
  have hhiW : 2 ^ (f + 1) < 2 ^ w := by rw [hhi]; omega
  have hs : s.toNat = S := by simp [s, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS]
  have hq : q < (2 ^ (f + 1)) ^ 2 := by
    rw [hhi, hsq]
    have ha' : a.toNat ≤ S := ha
    have haa := Nat.mul_le_mul ha' ha'
    simp only [q, sq]
    omega
  have hv : v.toNat = q := by
    have haa : a.toNat * a.toNat < 2 ^ w :=
      (Nat.mul_le_mul ha ha).trans_lt hSS
    rw [show v = s * s + a * a from rfl, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
      hs, Nat.mod_eq_of_lt hSS, Nat.mod_eq_of_lt haa]
    simpa only [q, sq] using Nat.mod_eq_of_lt (hq.trans hw)
  have hbin : b.toNat = q.sqrt := by
    have hhiNat : hi.toNat = 2 ^ (f + 1) := by
      exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hhiW)
    change (sqrtBisectWord v (f + 1) 0 hi).toNat = _
    rw [toNat_sqrtBisectWord htwo v 0 hi (by simp) (by rwa [hhiNat]), hv, hhiNat]
    exact sqrtBisect_word_eq_sqrt q (f + 1) hq
  have hroot : q.sqrt < 2 * S := hhi ▸ Nat.sqrt_lt'.2 hq
  have hd : S + q.sqrt < 2 ^ w := by omega
  have hr' : r'.toNat = r := by
    have hSa : S * a.toNat < 2 ^ w := (Nat.mul_le_mul_left S ha).trans_lt hSS
    change (s * a / (s + b)).toNat = _
    rw [BitVec.toNat_udiv, BitVec.toNat_mul, BitVec.toNat_add, hs, hbin,
      Nat.mod_eq_of_lt hSa, Nat.mod_eq_of_lt hd]
    rfl
  have hr : 2 * r ≤ S := two_mul_arctanReducedNat_le ha
  have hm' : m'.toNat = m := by
    have hrr : r * r < 2 ^ w := (Nat.mul_le_mul (by omega : r ≤ S) (by omega)).trans_lt hSS
    change (r' * r' / s).toNat = _
    rw [BitVec.toNat_udiv, BitVec.toNat_mul, hr', hs, Nat.mod_eq_of_lt hrr]
  have hm : m ≤ S := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul (by omega) (by omega)
  have hmw : m' = BitVec.ofNat w m := by
    apply BitVec.eq_of_toNat_eq
    rw [hm', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hm.trans_lt hS)]
  have hy : (arctanHornerWord s m' 0 n).toNat = y := by
    rw [hmw]
    exact toNat_arctanHornerWord hm hS hSS (by simpa only [zero_add] using hcoeff)
  have hyS : y ≤ S := (arctanHornerNat_le S m 0 n).trans (Nat.div_le_self _ _)
  have h2r : 2 * r < 2 ^ w := hr.trans_lt hS
  have hprod : 2 * r * y < 2 ^ w := (Nat.mul_le_mul hr hyS).trans_lt hSS
  change (2 * r' * arctanHornerWord s m' 0 n / s).toNat = 2 * r * y / S
  rw [BitVec.toNat_udiv, BitVec.toNat_mul, hy, BitVec.toNat_mul, hr', hs]
  change ((2 % 2 ^ w * r % 2 ^ w) * y % 2 ^ w) / S = 2 * r * y / S
  rw [Nat.mod_eq_of_lt htwo, Nat.mod_eq_of_lt h2r, Nat.mod_eq_of_lt hprod]

/-- The nonnegative unit-interval arctangent computation attains
`2⁻ᵖ` accuracy with words of width `2p + 13`, using `p + 5`
fractional digits and `p + 1` terms. -/
theorem norm_arctanUnitWord_sub_le (p : ℕ) {a : BitVec (2 * p + 13)}
    (ha : a.toNat ≤ 2 ^ (p + 5)) :
    ‖((arctanUnitWord (p + 5) (p + 1) a).toNat : ℝ) / (2 ^ (p + 5) : ℕ) -
      Real.arctan ((a.toNat : ℝ) / (2 ^ (p + 5) : ℕ))‖ ≤ (1 / 2 : ℝ) ^ p := by
  have hw : (2 ^ (p + 5 + 1)) ^ 2 < 2 ^ (2 * p + 13) := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hc : 2 * (p + 1) + 1 < 2 ^ (2 * p + 13) :=
    (show 2 * (p + 1) + 1 ≤ 2 * p + 13 by omega).trans_lt Nat.lt_two_pow_self
  rw [toNat_arctanUnitWord ha hw hc]
  exact norm_arctanUnitNat_sub_le_binary p a.toNat ha

end MPUCircuit
