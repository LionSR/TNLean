/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TNLean.MPS.MPU.Circuit.ControlledTargetGivens
import TNLean.MPS.MPU.Circuit.ControlledTargetArctanRange

/-!
# Fixed-width extraction of complex phases

The first-quadrant angle is recovered from the ratio of the smaller
component magnitude to the larger one. The component signs determine
the quadrant. The unit complex phase is independent of the choice of
representative at the negative real axis.

The fixed-width computation has a uniform error bound in angle and
in chord distance. This implements the argument extraction in
Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

namespace MPUCircuit

/-- An angle in the first quadrant computed by dividing the smaller
component by the larger. -/
noncomputable def componentAngle (x y : ℝ) : ℝ :=
  if y ≤ x then Real.arctan (y / x) else Real.pi / 2 - Real.arctan (x / y)

/-- Choose the quadrant from the component signs, including the two
possible representatives at the negative real axis. -/
noncomputable def componentPhaseAngle (x y : ℝ) (negRe negIm : Bool) : ℝ :=
  let t := componentAngle x y
  let u := if negRe then Real.pi - t else t
  if negIm then -u else u

/-- Interpret the two magnitudes and signs as a complex number. -/
def signedComponents (x y : ℝ) (negRe negIm : Bool) : ℂ :=
  ⟨if negRe then -x else x, if negIm then -y else y⟩

private theorem sqrt_one_add_componentRatio_sq {x y : ℝ} (hx : 0 < x) :
    Real.sqrt (1 + (y / x) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) / x := by
  have heq : 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 := by field_simp
  rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]

private theorem cos_sin_componentAngle {x y : ℝ} (hx : 0 ≤ x)
    (hne : 0 < x + y) :
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    Real.cos (componentAngle x y) = x / r ∧ Real.sin (componentAngle x y) = y / r := by
  intro r
  by_cases h : y ≤ x
  · have hx' : 0 < x := by linarith
    rw [componentAngle, ite_eq_left h, Real.cos_arctan, Real.sin_arctan,
      sqrt_one_add_componentRatio_sq hx']
    change 1 / (r / x) = x / r ∧ (y / x) / (r / x) = y / r
    rw [one_div_div, div_div_div_cancel_right₀ hx'.ne']
    exact ⟨rfl, rfl⟩
  · have hy' : 0 < y := hx.trans_lt (lt_of_not_ge h)
    rw [componentAngle, ite_eq_right h, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      Real.cos_arctan, Real.sin_arctan, sqrt_one_add_componentRatio_sq hy', add_comm (y ^ 2)]
    change (x / y) / (r / y) = x / r ∧ 1 / (r / y) = y / r
    rw [one_div_div, div_div_div_cancel_right₀ hy'.ne']
    exact ⟨rfl, rfl⟩

/-- The selected denominator is at least the complex modulus divided by
the square root of two. -/
theorem norm_le_sqrt_two_mul_max_components (z : ℂ) :
    ‖z‖ ≤ Real.sqrt 2 * max |z.re| |z.im| := by
  let m := max |z.re| |z.im|
  have hm : 0 ≤ m := (abs_nonneg z.re).trans (le_max_left _ _)
  have hr : z.re ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs z.re]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
  have hi : z.im ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs z.im]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
  change ‖z‖ ≤ Real.sqrt 2 * m
  have hs : (Real.sqrt 2 * m) ^ 2 = 2 * m ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [z.sq_norm, Complex.normSq_apply, sq, sq]
  exact le_of_sq_le_sq (by linarith) (by positivity)

/-- Quadrant selection recovers the unit complex phase. The statement
uses the phase itself, so either sign at a zero component is allowed. -/
theorem norm_mul_phaseOfAngle_componentPhaseAngle {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hne : 0 < x + y) (negRe negIm : Bool) :
    let z := signedComponents x y negRe negIm
    (‖z‖ : ℂ) * phaseOfAngle (componentPhaseAngle x y negRe negIm) = z := by
  intro z
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  have hr : 0 < r := by
    apply Real.sqrt_pos.mpr
    rcases hy.lt_or_eq with hy' | hy'
    · exact add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_pos hy')
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (sq_nonneg y)
  have hnorm : ‖z‖ = r := by
    dsimp [r]
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    dsimp [z, signedComponents]
    cases negRe <;> cases negIm <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> ring
  have ⟨hc, hs⟩ := cos_sin_componentAngle hx hne
  change Real.cos (componentAngle x y) = x / r at hc
  change Real.sin (componentAngle x y) = y / r at hs
  have hc' : Real.cos (componentPhaseAngle x y negRe negIm) = (if negRe then -x else x) / r := by
    cases negRe <;> cases negIm <;>
      simp [componentPhaseAngle, Real.cos_pi_sub, hc, neg_div]
  have hs' : Real.sin (componentPhaseAngle x y negRe negIm) = (if negIm then -y else y) / r := by
    cases negRe <;> cases negIm <;>
      simp [componentPhaseAngle, Real.sin_pi_sub, hs, neg_div]
  rw [hnorm, phaseOfAngle, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    hc', hs', mul_add, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have hmul (a : ℝ) : r * (a / r) = a := by field_simp
  rw [hmul, hmul]
  apply Complex.ext <;> simp [z, signedComponents]

/-- The smaller component divided by the larger and rounded downward
at scale `S`. -/
def componentRatioNat (S a b : ℕ) : ℕ := S * min a b / max a b

private theorem componentRatioNat_le (S a b : ℕ) : componentRatioNat S a b ≤ S := by
  apply Nat.div_le_of_le_mul
  simpa only [Nat.mul_comm S] using Nat.mul_le_mul_right S (min_le_max (a := a) (b := b))

private theorem norm_arctanRatioUnitNat_sub_le {S a b : ℕ}
    (hS : 0 < S) (hab : a ≤ b) (hb : 0 < b) (n : ℕ) :
    ‖(arctanUnitNat S (S * a / b) n : ℝ) / S - Real.arctan ((a : ℝ) / b)‖ ≤
      (4 / 3) * (1 / 4 : ℝ) ^ n + 14 / S := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hr : S * a / b ≤ S := Nat.div_le_of_le_mul (by
    simpa only [Nat.mul_comm S] using Nat.mul_le_mul_right S hab)
  have he := scaled_nat_div_error (S * a) b S hb hs
  rw [sub_div] at he
  have hquot : ((↑(S * a) : ℝ) / b) / S = (a : ℝ) / b := by
    push_cast
    field_simp
  rw [hquot] at he
  have hv : ‖Real.arctan ((↑(S * a / b) : ℝ) / S) - Real.arctan ((a : ℝ) / b)‖ ≤
      (S : ℝ)⁻¹ := by
    refine (norm_arctan_sub_le _ _).trans ?_
    rw [norm_sub_rev, Real.norm_of_nonneg he.1]
    exact he.2.le
  calc
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (Real.arctan ((↑(S * a / b) : ℝ) / S)) _
    _ ≤ ((4 / 3) * (1 / 4 : ℝ) ^ n + 13 / S) + (S : ℝ)⁻¹ :=
      add_le_add (norm_arctanUnitNat_sub_le hS hr n) hv
    _ = _ := by ring

/-- Fixed-point first-quadrant angle, with the supplied half-pi code. -/
def componentAngleNat (S halfPi a b n : ℕ) : ℕ :=
  let t := arctanUnitNat S (componentRatioNat S a b) n
  if b ≤ a then t else halfPi - t

private theorem componentAngleNat_le {S halfPi : ℕ} (h : S ≤ halfPi) (a b n : ℕ) :
    componentAngleNat S halfPi a b n ≤ halfPi := by
  unfold componentAngleNat
  split
  · exact (arctanUnitNat_le (componentRatioNat_le S a b) n).trans h
  · exact Nat.sub_le _ _

private theorem norm_componentAngleNat_sub_le {S a b : ℕ} (hS : 0 < S)
    (hne : 0 < a + b) (n : ℕ) :
    ‖(componentAngleNat S (arctanHalfPiNat S) a b n : ℝ) / S -
      componentAngle ((a : ℝ) / S) ((b : ℝ) / S)‖ ≤ (4 / 3) * (1 / 4 : ℝ) ^ n + 15 / S := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hur := (arctanUnitNat_le (componentRatioNat_le S a b) n).trans (arctanHalfPiNat_bounds S).1
  have hcmp : (b : ℝ) / S ≤ (a : ℝ) / S ↔ b ≤ a := by
    rw [div_le_div_iff_of_pos_right hs, Nat.cast_le]
  by_cases h : b ≤ a
  · have hh : 0 < a := by omega
    rw [componentAngleNat, ite_eq_left h, componentAngle, ite_eq_left (hcmp.mpr h),
      div_div_div_cancel_right₀ hs.ne', componentRatioNat, min_eq_right h, max_eq_left h]
    exact (norm_arctanRatioUnitNat_sub_le hS h hh n).trans (by gcongr; norm_num)
  · have hh : 0 < b := by omega
    have hh' : a ≤ b := by omega
    rw [componentAngle, ite_eq_right (fun he ↦ h (hcmp.mp he)),
      div_div_div_cancel_right₀ hs.ne']
    rw [componentAngleNat, ite_eq_right h, Nat.cast_sub hur, sub_div, componentRatioNat,
      min_eq_left hh', max_eq_right hh']
    rw [show (arctanHalfPiNat S : ℝ) / S - (arctanUnitNat S (S * a / b) n : ℝ) / S -
        (Real.pi / 2 - Real.arctan ((a : ℝ) / b)) =
        ((arctanHalfPiNat S : ℝ) / S - Real.pi / 2) -
          ((arctanUnitNat S (S * a / b) n : ℝ) / S - Real.arctan ((a : ℝ) / b)) by ring]
    calc
      _ ≤ (S : ℝ)⁻¹ + ((4 / 3) * (1 / 4 : ℝ) ^ n + 14 / S) :=
        (norm_sub_le _ _).trans (add_le_add (norm_arctanHalfPiNat_error hS)
          (norm_arctanRatioUnitNat_sub_le hS hh' hh n))
      _ = _ := by ring

/-- Magnitude of the fixed-point phase angle. It is interpreted with
the sign of the imaginary component. -/
def componentPhaseAngleNat (S halfPi a b n : ℕ) (negRe : Bool) : ℕ :=
  let t := componentAngleNat S halfPi a b n
  if negRe then 2 * halfPi - t else t

/-- Rounding the component ratio and quadrant constants contributes
at most seventeen units in the last place to the phase angle. -/
theorem norm_componentPhaseAngleNat_sub_le {S a b : ℕ} (hS : 0 < S) (hne : 0 < a + b)
    (n : ℕ) (negRe negIm : Bool) :
    let theta := (componentPhaseAngleNat S (arctanHalfPiNat S) a b n negRe : ℝ) / S
    ‖(if negIm then -theta else theta) -
      componentPhaseAngle ((a : ℝ) / S) ((b : ℝ) / S) negRe negIm‖ ≤
      (4 / 3) * (1 / 4 : ℝ) ^ n + 17 / S := by
  intro theta
  let c := (componentAngleNat S (arctanHalfPiNat S) a b n : ℝ) / S
  let t := componentAngle ((a : ℝ) / S) ((b : ℝ) / S)
  have hct : ‖c - t‖ ≤ (4 / 3) * (1 / 4 : ℝ) ^ n + 15 / S :=
    norm_componentAngleNat_sub_le hS hne n
  have hbound : componentAngleNat S (arctanHalfPiNat S) a b n ≤ 2 * arctanHalfPiNat S :=
    (componentAngleNat_le (arctanHalfPiNat_bounds S).1 a b n).trans (by omega)
  let u := if negRe then Real.pi - t else t
  have htheta : ‖theta - u‖ ≤ (4 / 3) * (1 / 4 : ℝ) ^ n + 17 / S := by
    cases negRe
    · change ‖c - t‖ ≤ _
      exact hct.trans (by gcongr; norm_num)
    · change ‖((↑(2 * arctanHalfPiNat S - componentAngleNat S (arctanHalfPiNat S) a b n) : ℝ) / S)
        - (Real.pi - t)‖ ≤ _
      rw [Nat.cast_sub hbound, sub_div, Nat.cast_mul, Nat.cast_ofNat]
      change ‖(2 * (arctanHalfPiNat S : ℝ)) / S - c - (Real.pi - t)‖ ≤ _
      rw [show (2 * (arctanHalfPiNat S : ℝ)) / S - c - (Real.pi - t) =
        2 * ((arctanHalfPiNat S : ℝ) / S - Real.pi / 2) - (c - t) by ring]
      calc
        _ ≤ ‖2 * ((arctanHalfPiNat S : ℝ) / S - Real.pi / 2)‖ + ‖c - t‖ := norm_sub_le _ _
        _ ≤ 2 * (S : ℝ)⁻¹ + ((4 / 3) * (1 / 4 : ℝ) ^ n + 15 / S) := by
          rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact add_le_add (mul_le_mul_of_nonneg_left (norm_arctanHalfPiNat_error hS) (by norm_num))
            hct
        _ = _ := by ring
  cases negIm
  · exact htheta
  · change ‖-theta - -u‖ ≤ _
    rw [show -theta - -u = -(theta - u) by ring, norm_neg]
    exact htheta


/-- Compute a first-quadrant ratio by a single selected division, then
reflect the angle magnitude if the real component is negative. -/
def componentPhaseAngleWord {w : ℕ} (f n : ℕ) (halfPi a b : BitVec w) (negRe : Bool) : BitVec w :=
  let S := BitVec.ofNat w (2 ^ f)
  let swap := a.ult b
  let small := if swap then a else b
  let large := if swap then b else a
  let t := arctanUnitWord f n (S * small / large)
  let q := if swap then halfPi - t else t
  if negRe then halfPi + halfPi - q else q

/-- The selected word division and both reflections implement the
integer phase-angle computation. The width includes the product
used to form the scaled ratio and twice the half-pi code. -/
theorem toNat_componentPhaseAngleWord {w f n : ℕ} {a b halfPi : BitVec w} (negRe : Bool)
    (hpi : 2 ^ f ≤ halfPi.toNat) (hpiWidth : 2 * halfPi.toNat < 2 ^ w)
    (hWidth : (2 ^ (f + 1)) ^ 2 < 2 ^ w) (hden : 2 * n + 1 < 2 ^ w)
    (hratio : 2 ^ f * min a.toNat b.toNat < 2 ^ w) :
    (componentPhaseAngleWord f n halfPi a b negRe).toNat =
      componentPhaseAngleNat (2 ^ f) halfPi.toNat a.toNat b.toNat n negRe := by
  let S : ℕ := 2 ^ f
  let s := BitVec.ofNat w S
  let swap := a.ult b
  let small := if swap then a else b
  let large := if swap then b else a
  let r := s * small / large
  let t := arctanUnitWord f n r
  let q := if swap then halfPi - t else t
  let m := componentRatioNat S a.toNat b.toNat
  have hS0 : 0 < S := by dsimp [S]; positivity
  have hs : s.toNat = S := by
    have hh : (2 * S) ^ 2 < 2 ^ w := by simpa only [S, pow_succ, Nat.mul_comm] using hWidth
    have hw : S < 2 ^ w := by nlinarith
    exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hw)
  have hc : swap = true ↔ a.toNat < b.toNat := by rw [show swap = a.ult b from rfl,
    BitVec.ult_eq_decide, decide_eq_true_eq]
  have hsmall : small.toNat = min a.toNat b.toNat := by
    by_cases h : a.toNat < b.toNat
    · change (if swap then a else b).toNat = _
      rw [ite_eq_left (hc.mpr h), min_eq_left h.le]
    · change (if swap then a else b).toNat = _
      rw [ite_eq_right (fun hs ↦ h (hc.mp hs)), min_eq_right (Nat.le_of_not_gt h)]
  have hlarge : large.toNat = max a.toNat b.toNat := by
    by_cases h : a.toNat < b.toNat
    · change (if swap then b else a).toNat = _
      rw [ite_eq_left (hc.mpr h), max_eq_right h.le]
    · change (if swap then b else a).toNat = _
      rw [ite_eq_right (fun hs ↦ h (hc.mp hs)), max_eq_left (Nat.le_of_not_gt h)]
  have hr : r.toNat = m := by
    change (s * small / large).toNat = _
    rw [BitVec.toNat_udiv, BitVec.toNat_mul, hsmall, hlarge, hs, Nat.mod_eq_of_lt hratio]
    rfl
  have hm : r.toNat ≤ S := hr.symm ▸ componentRatioNat_le S a.toNat b.toNat
  have ht : t.toNat = arctanUnitNat S m n := by
    exact (toNat_arctanUnitWord hm hWidth hden).trans (congrArg (fun u ↦ arctanUnitNat S u n) hr)
  have hq : q.toNat = componentAngleNat S halfPi.toNat a.toNat b.toNat n := by
    by_cases h : b.toNat ≤ a.toNat
    · change (if swap then halfPi - t else t).toNat = _
      rw [ite_eq_right (fun hs ↦ (Nat.not_lt_of_ge h) (hc.mp hs)), ht, componentAngleNat,
        ite_eq_left h]
    · have hlt : a.toNat < b.toNat := Nat.lt_of_not_ge h
      have hsub : t ≤ halfPi := BitVec.le_def.mpr
        (ht.symm ▸ (arctanUnitNat_le (componentRatioNat_le S a.toNat b.toNat) n).trans hpi)
      change (if swap then halfPi - t else t).toNat = _
      rw [ite_eq_left (hc.mpr hlt), BitVec.toNat_sub_of_le hsub, ht, componentAngleNat,
        ite_eq_right h]
  cases negRe
  · exact hq
  · have hπ : (halfPi + halfPi).toNat = 2 * halfPi.toNat := by
      rw [BitVec.toNat_add, ← two_mul, Nat.mod_eq_of_lt hpiWidth]
    have hsub : q ≤ halfPi + halfPi := BitVec.le_def.mpr (by
      rw [hπ, hq]
      have h : componentAngleNat S halfPi.toNat a.toNat b.toNat n ≤ halfPi.toNat :=
        componentAngleNat_le hpi a.toNat b.toNat n
      exact h.trans (by omega))
    change (halfPi + halfPi - q).toNat =
      2 * halfPi.toNat - componentAngleNat S halfPi.toNat a.toNat b.toNat n
    rw [BitVec.toNat_sub_of_le hsub, hπ, hq]

/-- At scale `2^(p+6)`, for components of magnitude at most four,
the fixed-width quadrant computation has error at most `2⁻ᵖ`.
The original imaginary sign interprets the returned magnitude. -/
theorem norm_componentPhaseAngleWord_sub_le (p : ℕ) (a b : BitVec (2 * p + 15))
    (hmag : max a.toNat b.toNat ≤ 4 * 2 ^ (p + 6))
    (hne : 0 < a.toNat + b.toNat) (negRe negIm : Bool) :
    let S : ℕ := 2 ^ (p + 6)
    let halfPi := BitVec.ofNat (2 * p + 15) (arctanHalfPiNat S)
    let v := ((componentPhaseAngleWord (p + 6) (p + 1) halfPi a b negRe).toNat : ℝ) / S
    ‖(if negIm then -v else v) -
      componentPhaseAngle ((a.toNat : ℝ) / S) ((b.toNat : ℝ) / S) negRe negIm‖ ≤
      (1 / 2 : ℝ) ^ p := by
  intro S halfPi v
  have hs : 0 < S := by dsimp [S]; positivity
  have hw : (2 ^ (p + 6 + 1)) ^ 2 < 2 ^ (2 * p + 15) := by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hw' : (2 * S) ^ 2 < 2 ^ (2 * p + 15) := by
    simpa only [S, pow_succ, Nat.mul_comm] using hw
  have hhalf : halfPi.toNat = arctanHalfPiNat S :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt
      ((arctanHalfPiNat_bounds S).2.trans_lt (by nlinarith)))
  have hpi : 2 ^ (p + 6) ≤ halfPi.toNat := hhalf.symm ▸ (arctanHalfPiNat_bounds S).1
  have hpiWidth : 2 * halfPi.toNat < 2 ^ (2 * p + 15) := by
    rw [hhalf]
    have h := (arctanHalfPiNat_bounds S).2
    nlinarith only [hs, hw', h]
  have hden : 2 * (p + 1) + 1 < 2 ^ (2 * p + 15) :=
    (show 2 * (p + 1) + 1 ≤ 2 * p + 15 by omega).trans_lt Nat.lt_two_pow_self
  have hratio : S * min a.toNat b.toNat < 2 ^ (2 * p + 15) := by
    have hmag' : max a.toNat b.toNat ≤ 4 * S := hmag
    have h := Nat.mul_le_mul_left S ((min_le_max (a := a.toNat) (b := b.toNat)).trans hmag')
    linarith
  dsimp only [v]
  rw [toNat_componentPhaseAngleWord negRe hpi hpiWidth hw hden hratio, hhalf]
  refine (norm_componentPhaseAngleNat_sub_le hs hne _ negRe negIm).trans ?_
  have hpow : (1 / 4 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ p :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hround : (17 : ℝ) / S = (17 / 64 : ℝ) * (1 / 2 : ℝ) ^ p := by
    dsimp [S]
    push_cast
    rw [pow_add, one_div, inv_pow]
    norm_num
    field_simp
  rw [hround, pow_succ]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p]

/-- The selected angle has the same unit phase as the principal
argument, even when the two angles use different representatives. -/
theorem phaseOfAngle_componentPhaseAngle_eq_phaseOfAngle_arg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hne : 0 < x + y) (negRe negIm : Bool) :
    phaseOfAngle (componentPhaseAngle x y negRe negIm) =
      phaseOfAngle (signedComponents x y negRe negIm).arg := by
  let z := signedComponents x y negRe negIm
  have hz : z ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    cases negRe <;> cases negIm <;> simp [z, signedComponents] at hr hi <;> linarith
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  apply mul_left_cancel₀ hnorm
  exact (norm_mul_phaseOfAngle_componentPhaseAngle hx hy hne negRe negIm).trans
    (Complex.norm_mul_exp_arg_mul_I z).symm

/-- The computed phase is close in chord distance to the normalized
complex input. This estimate also applies on the negative real axis. -/
theorem norm_phaseOfAngle_componentPhaseAngleWord_sub_le (p : ℕ) (a b : BitVec (2 * p + 15))
    (hmag : max a.toNat b.toNat ≤ 4 * 2 ^ (p + 6))
    (hne : 0 < a.toNat + b.toNat) (negRe negIm : Bool) :
    let S : ℕ := 2 ^ (p + 6)
    let halfPi := BitVec.ofNat (2 * p + 15) (arctanHalfPiNat S)
    let v := ((componentPhaseAngleWord (p + 6) (p + 1) halfPi a b negRe).toNat : ℝ) / S
    let z := signedComponents ((a.toNat : ℝ) / S) ((b.toNat : ℝ) / S) negRe negIm
    ‖phaseOfAngle (if negIm then -v else v) - phaseOfAngle z.arg‖ ≤ (1 / 2 : ℝ) ^ p := by
  intro S halfPi v z
  have hpos : (0 : ℝ) < (↑a.toNat + ↑b.toNat) := by exact_mod_cast hne
  have hs : (0 : ℝ) < S := by dsimp [S]; positivity
  have hab : 0 < (a.toNat : ℝ) / S + (b.toNat : ℝ) / S := by
    rw [← add_div]
    exact div_pos hpos hs
  change ‖phaseOfAngle (if negIm then -v else v) -
    phaseOfAngle (signedComponents ((a.toNat : ℝ) / S) ((b.toNat : ℝ) / S) negRe negIm).arg‖ ≤ _
  rw [← phaseOfAngle_componentPhaseAngle_eq_phaseOfAngle_arg
    (by positivity) (by positivity) hab]
  exact (norm_phaseOfAngle_sub_le _ _).trans
    (norm_componentPhaseAngleWord_sub_le p a b hmag hne negRe negIm)

private theorem phaseOfAngle_arg_eq_normalized (z : ℂ) (hz : z ≠ 0) :
    phaseOfAngle z.arg = (‖z‖⁻¹ : ℝ) • z := by
  calc
    _ = (‖z‖⁻¹ : ℝ) • (‖z‖ • phaseOfAngle z.arg) := by
      rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
    _ = _ := congrArg (fun a : ℂ ↦ (‖z‖⁻¹ : ℝ) • a) (Complex.norm_mul_exp_arg_mul_I z)

/-- The unit phase varies in chord distance at most twice the error
in the entries divided by the modulus of the reference entry. -/
theorem norm_phaseOfAngle_arg_sub_le (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    ‖phaseOfAngle z.arg - phaseOfAngle w.arg‖ ≤ 2 * ‖z - w‖ / ‖z‖ := by
  rw [phaseOfAngle_arg_eq_normalized z hz, phaseOfAngle_arg_eq_normalized w hw]
  exact norm_normalized_sub_le z w (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hw)

end MPUCircuit
