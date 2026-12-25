/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetPhase

/-!
# Rounded magnitudes and mixing angles for complex Givens steps

The modulus of a represented entry is rounded by an integer square
root of the squared real and imaginary component magnitudes. Two
rounded moduli then enter the same first-quadrant ratio computation
used for complex phases. A lower bound on the pivot modulus controls
the mixing-angle error from rounding these moduli.

This verifies the Givens angle calculation in Proposition
`prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace MPUCircuit

/-- The selected component ratio recovers the first-quadrant
mixing angle when the first component is positive. -/
theorem componentAngle_eq_arctan_div {x y : ℝ} (hx : 0 < x) :
    componentAngle x y = Real.arctan (y / x) := by
  by_cases h : y ≤ x
  · rw [componentAngle, ite_eq_left h]
  · have hy : 0 < y := hx.trans (lt_of_not_ge h)
    have hpos : 0 < y / x := div_pos hy hx
    rw [componentAngle, ite_eq_right h, ← inv_div y x, Real.arctan_inv_of_pos hpos]
    ring

/-- At scale `S`, take the integer square root of the sum of the
two squared component codes. -/
def complexModulusNat (x y : ℕ) : ℕ := (x ^ 2 + y ^ 2).sqrt

private theorem norm_signedComponents_eq_sqrt (x y : ℝ) (negRe negIm : Bool) :
    ‖signedComponents x y negRe negIm‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  cases negRe <;> cases negIm <;> simp [signedComponents, pow_two]

private theorem norm_signedComponents_div_eq {S : ℕ} (hS : 0 < S) (x y : ℕ)
    (negRe negIm : Bool) :
    ‖signedComponents ((x : ℝ) / S) ((y : ℝ) / S) negRe negIm‖ =
      Real.sqrt (↑(x ^ 2 + y ^ 2) : ℝ) / S := by
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hq : ((x : ℝ) / S) ^ 2 + ((y : ℝ) / S) ^ 2 =
      (↑(x ^ 2 + y ^ 2) : ℝ) / (S : ℝ) ^ 2 := by
    push_cast
    field_simp
  rw [norm_signedComponents_eq_sqrt, hq, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hs.le]

/-- The integer modulus rounds downward with error smaller than one
unit of the last place. -/
theorem complexModulusNat_error {S : ℕ} (hS : 0 < S) (x y : ℕ) (negRe negIm : Bool) :
    let z := signedComponents ((x : ℝ) / S) ((y : ℝ) / S) negRe negIm
    let r := (complexModulusNat x y : ℝ) / S
    0 ≤ ‖z‖ - r ∧ ‖z‖ - r < (S : ℝ)⁻¹ := by
  intro z r
  change 0 ≤ ‖signedComponents ((x : ℝ) / S) ((y : ℝ) / S) negRe negIm‖ - r ∧ _
  simpa only [z, r, complexModulusNat, norm_signedComponents_div_eq hS] using
    scaled_sqrt_error (x ^ 2 + y ^ 2) S (by exact_mod_cast hS)

private theorem componentSquares_le_of_norm_le {S : ℕ} (hS : 0 < S) {x y : ℕ}
    {negRe negIm : Bool}
    (h : ‖signedComponents ((x : ℝ) / S) ((y : ℝ) / S) negRe negIm‖ ≤ 2) :
    x ^ 2 + y ^ 2 ≤ (2 * S) ^ 2 := by
  rw [norm_signedComponents_div_eq hS] at h
  have hs : (0 : ℝ) < S := by exact_mod_cast hS
  have hh := (div_le_iff₀ hs).mp h
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (↑(x ^ 2 + y ^ 2) : ℝ)) hh 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact_mod_cast hsq

/-- The word circuit for a complex modulus, using a bisection interval
strictly containing every modulus at most two at the chosen scale. -/
def complexModulusWord {w : ℕ} (f : ℕ) (x y : BitVec w) : BitVec w :=
  sqrtBisectWord (x * x + y * y) (f + 2) 0 (BitVec.ofNat w (2 ^ (f + 1) + 1))

/-- The word modulus agrees with the integer modulus when the upper
endpoint can be squared within the register. -/
theorem toNat_complexModulusWord {w f : ℕ} {x y : BitVec w}
    (hq : x.toNat ^ 2 + y.toNat ^ 2 ≤ (2 ^ (f + 1)) ^ 2)
    (hw : (2 ^ (f + 1) + 1) ^ 2 < 2 ^ w) :
    (complexModulusWord f x y).toNat = complexModulusNat x.toNat y.toNat := by
  let hi := 2 ^ (f + 1) + 1
  let q := x.toNat ^ 2 + y.toNat ^ 2
  have hhi : 2 ≤ hi := by
    dsimp [hi]
    have h := Nat.one_le_pow (f + 1) 2 (by decide : 0 < (2 : ℕ))
    omega
  have hq' : q < hi ^ 2 := hq.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
  have hhi' : hi < 2 ^ w := (by nlinarith only : hi ≤ hi ^ 2).trans_lt hw
  have ht : 2 < 2 ^ w := hhi.trans_lt hhi'
  have hx : x.toNat * x.toNat < 2 ^ w := by
    rw [← sq x.toNat]
    exact (Nat.le_add_right _ _).trans_lt (hq'.trans hw)
  have hy : y.toNat * y.toNat < 2 ^ w := by
    rw [← sq y.toNat]
    exact (Nat.le_add_left _ _).trans_lt (hq'.trans hw)
  have hsum : (x * x + y * y).toNat = q := by
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_mul,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    simpa only [q, sq] using Nat.mod_eq_of_lt (hq'.trans hw)
  unfold complexModulusWord complexModulusNat
  have hb : (BitVec.ofNat w hi).toNat = hi :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hhi')
  have hlo : (0 : BitVec w).toNat ≤ (BitVec.ofNat w hi).toNat := by simp
  rw [toNat_sqrtBisectWord ht _ _ _ hlo (by rwa [hb]), hb, hsum]
  refine sqrtBisect_eq_sqrt q (f + 2) 0 hi (by simp) hq' ?_
  have h := Nat.one_le_pow (f + 1) 2 (by decide : 0 < (2 : ℕ))
  dsimp [hi]
  rw [show f + 2 = f + 1 + 1 by omega, pow_succ]
  omega

/-- The mixing angle uses the two rounded moduli and the first-quadrant
branch of the component-ratio computation. -/
def mixingAngleWord {w : ℕ} (f n : ℕ) (halfPi ar ai br bi : BitVec w) : BitVec w :=
  componentPhaseAngleWord f n halfPi (complexModulusWord f ar ai) (complexModulusWord f br bi) false

private theorem norm_rounded_ratio_sub_le {x y X Y s e : ℝ}
    (hs : 0 < s) (hx : s ≤ x) (hX : s / 2 ≤ X) (hY : 0 ≤ Y) (hY' : Y ≤ 2)
    (hxx : 0 ≤ x - X) (hxx' : x - X ≤ e) (hyy : 0 ≤ y - Y) (hyy' : y - Y ≤ e) :
    ‖Y / X - y / x‖ ≤ (1 / s + 4 / s ^ 2) * e := by
  have hx0 : 0 < x := hs.trans_le hx
  have hX0 : 0 < X := (half_pos hs).trans_le hX
  have he : 0 ≤ e := hxx.trans hxx'
  have hsplit : Y / X - y / x = (Y - y) / x + Y * (x - X) / (x * X) := by field_simp; ring
  rw [hsplit]
  calc
    _ ≤ ‖(Y - y) / x‖ + ‖Y * (x - X) / (x * X)‖ := norm_add_le _ _
    _ ≤ e / s + (2 * e) / (s * (s / 2)) := by
      rw [norm_div, norm_div, norm_mul, norm_mul, Real.norm_of_nonneg hx0.le,
        Real.norm_of_nonneg hX0.le, Real.norm_of_nonneg hY, Real.norm_of_nonneg hxx,
        norm_sub_rev Y y, Real.norm_of_nonneg hyy]
      exact add_le_add
        ((div_le_div_of_nonneg_right hyy' hx0.le).trans (div_le_div_of_nonneg_left he hs hx))
        ((div_le_div_of_nonneg_right (mul_le_mul hY' hxx' hxx (by norm_num))
          (mul_nonneg hx0.le hX0.le)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul hx hX (by positivity) hx0.le)))
    _ = _ := by field_simp; ring

/-- For represented complex entries of modulus at most two with
pivot modulus at least `s`, the computed mixing angle has the
phase-word error plus the contribution from flooring the two moduli. -/
theorem norm_mixingAngleWord_sub_le (p : ℕ) (ar ai br bi : BitVec (2 * p + 15))
    (nar nai nbr nbi : Bool) (s : ℝ) (hs : 0 < s) :
    let S : ℕ := 2 ^ (p + 6)
    let halfPi := BitVec.ofNat (2 * p + 15) (arctanHalfPiNat S)
    let a := signedComponents ((ar.toNat : ℝ) / S) ((ai.toNat : ℝ) / S) nar nai
    let b := signedComponents ((br.toNat : ℝ) / S) ((bi.toNat : ℝ) / S) nbr nbi
    let t := ((mixingAngleWord (p + 6) (p + 1) halfPi ar ai br bi).toNat : ℝ) / S
    s ≤ ‖a‖ → ‖a‖ ≤ 2 → ‖b‖ ≤ 2 → (S : ℝ)⁻¹ ≤ s / 2 →
    ‖t - Real.arctan (‖b‖ / ‖a‖)‖ ≤
      (1 / 2 : ℝ) ^ p + (1 / s + 4 / s ^ 2) * (S : ℝ)⁻¹ := by
  intro S halfPi a b t hsa ha hb heps
  let f := p + 6
  let A := complexModulusWord f ar ai
  let B := complexModulusWord f br bi
  let X := (A.toNat : ℝ) / S
  let Y := (B.toNat : ℝ) / S
  have hS0 : 0 < S := by dsimp [S]; positivity
  have hS : (0 : ℝ) < S := by exact_mod_cast hS0
  have hS2 : 2 ≤ S := by
    dsimp [S]
    simpa only [pow_one] using Nat.pow_le_pow_right
      (by decide : 0 < (2 : ℕ)) (show 1 ≤ p + 6 by omega)
  have hscale : 2 ^ (f + 1) = 2 * S := by simp [S, f, pow_succ, Nat.mul_comm]
  have hw : (2 ^ (f + 1) + 1) ^ 2 < 2 ^ (2 * p + 15) := by
    rw [hscale]
    have hw' : 2 ^ (2 * p + 15) = 8 * S ^ 2 := by
      dsimp [S]
      rw [show 2 * p + 15 = (p + 6) * 2 + 3 by omega, pow_add, pow_mul]
      norm_num
      ring
    rw [hw']
    nlinarith only [hS2]
  have hA := toNat_complexModulusWord (x := ar) (y := ai)
    (by rw [hscale]; exact componentSquares_le_of_norm_le hS0 ha) hw
  have hB := toNat_complexModulusWord (x := br) (y := bi)
    (by rw [hscale]; exact componentSquares_le_of_norm_le hS0 hb) hw
  have heA : 0 ≤ ‖a‖ - X ∧ ‖a‖ - X < (S : ℝ)⁻¹ := by
    simpa only [X, A, hA, a] using complexModulusNat_error hS0 ar.toNat ai.toNat nar nai
  have heB : 0 ≤ ‖b‖ - Y ∧ ‖b‖ - Y < (S : ℝ)⁻¹ := by
    simpa only [Y, B, hB, b] using complexModulusNat_error hS0 br.toNat bi.toNat nbr nbi
  have hX : s / 2 ≤ X := by linarith [heA.2]
  have hX0 : 0 < X := (half_pos hs).trans_le hX
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hY' : Y ≤ 2 := by linarith [heB.1]
  have hA2 : (A.toNat : ℝ) ≤ ((2 * S : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (div_le_iff₀ hS).mp (show X ≤ 2 by linarith [heA.1])
  have hB2 : (B.toNat : ℝ) ≤ ((2 * S : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (div_le_iff₀ hS).mp hY'
  have hmag : max A.toNat B.toNat ≤ 4 * S :=
    (max_le (Nat.cast_le.mp hA2) (Nat.cast_le.mp hB2)).trans
      (Nat.mul_le_mul_right S (by decide : 2 ≤ 4))
  have hne : 0 < A.toNat + B.toNat := by
    have hh : (0 : ℝ) < A.toNat := (div_pos_iff_of_pos_right hS).mp hX0
    exact Nat.add_pos_left (by exact_mod_cast hh) _
  have hθ : ‖t - Real.arctan (Y / X)‖ ≤ (1 / 2 : ℝ) ^ p := by
    have hh := norm_componentPhaseAngleWord_sub_le p A B hmag hne false false
    change ‖t - componentAngle X Y‖ ≤ _ at hh
    rwa [componentAngle_eq_arctan_div hX0] at hh
  have hangle := (norm_arctan_sub_le (Y / X) (‖b‖ / ‖a‖)).trans
    (norm_rounded_ratio_sub_le hs hsa hX hY hY' heA.1 heA.2.le heB.1 heB.2.le)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Real.arctan (Y / X)) _).trans
    (add_le_add hθ hangle)

private def signedAngleValue (angle : ℝ) (negative : Bool) : ℝ :=
  if negative then -angle else angle

private theorem exists_phaseRepresentative_of_word (p : ℕ) (x y : BitVec (2 * p + 15))
    (negRe negIm : Bool) :
    let S : ℕ := 2 ^ (p + 6)
    let halfPi := BitVec.ofNat (2 * p + 15) (arctanHalfPiNat S)
    let z := signedComponents ((x.toNat : ℝ) / S) ((y.toNat : ℝ) / S) negRe negIm
    let a := (↑(componentPhaseAngleWord (p + 6) (p + 1) halfPi x y negRe).toNat : ℝ) / S
    ‖z‖ ≤ 2 →
    ∃ α, (‖z‖ : ℂ) * phaseOfAngle α = z ∧ ‖signedAngleValue a negIm - α‖ ≤ (1 / 2 : ℝ) ^ p := by
  intro S halfPi z a hz
  have hS0 : 0 < S := by dsimp [S]; positivity
  have hs : (0 : ℝ) < S := by exact_mod_cast hS0
  by_cases hn : 0 < x.toNat + y.toNat
  · have hq := componentSquares_le_of_norm_le hS0 hz
    have hm : max x.toNat y.toNat ≤ 4 * S := by
      have hh := Nat.pow_le_pow_iff_left (a := x.toNat) (b := 2 * S) (by decide : (2 : ℕ) ≠ 0)
      have hk := Nat.pow_le_pow_iff_left (a := y.toNat) (b := 2 * S) (by decide : (2 : ℕ) ≠ 0)
      exact (max_le (hh.mp ((Nat.le_add_right _ _).trans hq))
        (hk.mp ((Nat.le_add_left _ _).trans hq))).trans (Nat.mul_le_mul_right S (by decide))
    have hpos : (0 : ℝ) < (↑x.toNat + ↑y.toNat) := by exact_mod_cast hn
    have hsum : 0 < (x.toNat : ℝ) / S + (y.toNat : ℝ) / S := by
      rw [← add_div]
      exact div_pos hpos hs
    exact ⟨componentPhaseAngle ((x.toNat : ℝ) / S) ((y.toNat : ℝ) / S) negRe negIm,
      norm_mul_phaseOfAngle_componentPhaseAngle (by positivity) (by positivity) hsum negRe negIm,
      norm_componentPhaseAngleWord_sub_le p x y hm hn negRe negIm⟩
  · have hx : x.toNat = 0 := by omega
    have hy : y.toNat = 0 := by omega
    have hz0 : z = 0 := by
      apply Complex.ext <;> simp [z, signedComponents, hx, hy]
    exact ⟨signedAngleValue a negIm, by simp [hz0], by
      rw [sub_self, norm_zero]
      positivity⟩

/-- The three decoded angles give a unitary Givens approximation with
error bounded by the phase, mixing-angle, and modulus-rounding errors.
This includes an exactly zero second entry. -/
theorem norm_givensEuler_of_words_sub_le (p : ℕ) (ar ai br bi : BitVec (2 * p + 15))
    (nar nai nbr nbi : Bool) (s : ℝ) (hs : 0 < s) :
    let S : ℕ := 2 ^ (p + 6)
    let halfPi := BitVec.ofNat (2 * p + 15) (arctanHalfPiNat S)
    let a := signedComponents ((ar.toNat : ℝ) / S) ((ai.toNat : ℝ) / S) nar nai
    let b := signedComponents ((br.toNat : ℝ) / S) ((bi.toNat : ℝ) / S) nbr nbi
    let α := (↑(componentPhaseAngleWord (p + 6) (p + 1) halfPi ar ai nar).toNat : ℝ) / S
    let β := (↑(componentPhaseAngleWord (p + 6) (p + 1) halfPi br bi nbr).toNat : ℝ) / S
    let θ := (↑(mixingAngleWord (p + 6) (p + 1) halfPi ar ai br bi).toNat : ℝ) / S
    s ≤ ‖a‖ → ‖a‖ ≤ 2 → ‖b‖ ≤ 2 → (S : ℝ)⁻¹ ≤ s / 2 →
    ‖givensEuler (if nai then -α else α) (if nbi then -β else β) θ - givensPair a b‖ ≤
      4 * (1 / 2 : ℝ) ^ p + 2 * ((1 / s + 4 / s ^ 2) * (S : ℝ)⁻¹) := by
  intro S halfPi a b α β θ hsa ha hb heps
  obtain ⟨α₀, hα₀, hα⟩ := exists_phaseRepresentative_of_word p ar ai nar nai ha
  obtain ⟨β₀, hβ₀, hβ⟩ := exists_phaseRepresentative_of_word p br bi nbr nbi hb
  have hθ : ‖θ - Real.arctan (‖b‖ / ‖a‖)‖ ≤
      (1 / 2 : ℝ) ^ p + (1 / s + 4 / s ^ 2) * (S : ℝ)⁻¹ :=
    norm_mixingAngleWord_sub_le p ar ai br bi nar nai nbr nbi s hs hsa ha hb heps
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (hs.trans_le hsa).ne'
  change ‖givensEuler (signedAngleValue α nai) (signedAngleValue β nbi) θ - givensPair a b‖ ≤ _
  refine (norm_givensEuler_sub_givensPair_le a b ha0 α₀ β₀ _ _ θ hα₀ hβ₀).trans ?_
  have hα' : ‖signedAngleValue α nai - α₀‖ ≤ (1 / 2 : ℝ) ^ p := hα
  have hβ' : ‖signedAngleValue β nbi - β₀‖ ≤ (1 / 2 : ℝ) ^ p := hβ
  linarith

end MPUCircuit
