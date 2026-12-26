/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRArithmetic
public import TNLean.MPS.MPU.Circuit.ControlledTargetGivens
import QICLean.Circuit.Gate.Givens
import TNLean.MPS.MPU.Circuit.ControlledTargetFixedPointContraction
import Mathlib.Algebra.Order.Star.Real

/-!
# Rounded Givens row updates

A square root gives the common denominator for the two output
numerators. Integer accumulation and signed division give a checked
entrywise error for the rounded update. A matrix norm bound and the
same-pivot Givens perturbation estimate propagate the error for one
step of numerical elimination.

This realizes the row update in Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix QuantumCircuit
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit
namespace ComplexWord

/-- Conjugate a complex word by negating its imaginary coordinate. -/
def conj {w : ℕ} (a : ComplexWord w) : ComplexWord w := (a.1, -a.2)

/-- Negate a complex word coordinatewise. -/
def neg {w : ℕ} (a : ComplexWord w) : ComplexWord w := (-a.1, -a.2)

private theorem toInt_neg_of_fit {w : ℕ} (x : BitVec w) (h : 2 * |x.toInt| < (2 : ℤ) ^ w) :
    (-x).toInt = -x.toInt := by
  have he : -x = BitVec.ofInt w (-x.toInt) := by rw [BitVec.ofInt_neg, BitVec.ofInt_toInt]
  rw [he]
  exact toInt_ofInt_of_abs_lt (by rwa [abs_neg])

private theorem component_fits {w f : ℕ} (a : ComplexWord w) (ha : ‖a.decode f‖ ≤ 2)
    (hw : f + 2 < w) : 2 * |a.1.toInt| < (2 : ℤ) ^ w ∧ 2 * |a.2.toInt| < (2 : ℤ) ^ w := by
  have h := componentAbs_le_of_norm_decode a ha
  have h' (x : ℤ) (hx : |x| ≤ componentAbs a.toGaussian) : 2 * |x| < (2 : ℤ) ^ w := by
    calc
      _ ≤ 2 * (2 : ℤ) ^ (f + 1) := mul_le_mul_of_nonneg_left (hx.trans h) (by decide)
      _ = (2 : ℤ) ^ (f + 2) := (pow_succ' (2 : ℤ) (f + 1)).symm
      _ < _ := pow_lt_pow_right₀ (by decide) hw
  exact ⟨h' _ (le_max_left ..), h' _ (le_max_right ..)⟩

/-- Conjugating a represented number within the input bound is exact. -/
theorem decode_conj {w f : ℕ} (a : ComplexWord w) (ha : ‖a.decode f‖ ≤ 2) (hw : f + 2 < w) :
    a.conj.decode f = star (a.decode f) := by
  have he : a.conj.toGaussian = star a.toGaussian := by
    change (⟨a.1.toInt, (-a.2).toInt⟩ : GaussianInt) = _
    rw [toInt_neg_of_fit _ (component_fits a ha hw).2]
    rfl
  rw [decode, decode, he, GaussianInt.toComplex_star]
  simp

/-- Negating a represented number within the input bound is exact. -/
theorem decode_neg {w f : ℕ} (a : ComplexWord w) (ha : ‖a.decode f‖ ≤ 2) (hw : f + 2 < w) :
    a.neg.decode f = -a.decode f := by
  have hb := component_fits a ha hw
  have he : a.neg.toGaussian = -a.toGaussian := by
    change (⟨(-a.1).toInt, (-a.2).toInt⟩ : GaussianInt) = _
    rw [toInt_neg_of_fit _ hb.1, toInt_neg_of_fit _ hb.2]
    rfl
  rw [decode, decode, he, GaussianInt.toComplex_neg, neg_div]

private theorem norm_decode_divideRawDot_two_sub_le {w f : ℕ} (a b x y : ComplexWord w)
    (ha : ‖a.decode f‖ ≤ 2) (hb : ‖b.decode f‖ ≤ 2)
    (hx : ‖x.decode f‖ ≤ 2) (hy : ‖y.decode f‖ ≤ 2) (d : BitVec w) (hd : 0 < d.toNat)
    (hw : 2 * f + 5 < w) :
    ‖(divideRawDot [(a, x), (b, y)] d).decode f -
      (a.decode f * x.decode f + b.decode f * y.decode f) /
        (((d.toNat : ℝ) / 2 ^ f : ℝ) : ℂ)‖ ≤ 2 * (2 ^ f : ℝ)⁻¹ := by
  let K : ℤ := 2 ^ (f + 1)
  let L := [(a, x), (b, y)]
  have hbounds (p : ComplexWord w × ComplexWord w) (hp : p ∈ L) :
      componentAbs p.1.toGaussian ≤ K ∧ componentAbs p.2.toGaussian ≤ K := by
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨componentAbs_le_of_norm_decode _ ha, componentAbs_le_of_norm_decode _ hx⟩
    · exact ⟨componentAbs_le_of_norm_decode _ hb, componentAbs_le_of_norm_decode _ hy⟩
  have hfit : 2 * componentAbs (gaussianDot L) < (2 : ℤ) ^ w := by
    have hbnd : componentAbs (gaussianDot L) ≤ 4 * K ^ 2 := by
      simpa [L] using componentAbs_gaussianDot_le L K (by positivity) hbounds
    calc
      _ ≤ 8 * K ^ 2 := by linarith
      _ = (2 : ℤ) ^ (2 * f + 5) := by
        dsimp only [K]
        rw [← pow_mul, show (8 : ℤ) = 2 ^ 3 by decide, ← pow_add]
        congr 1
        omega
      _ < _ := pow_lt_pow_right₀ (by decide) hw
  have hr : 2 * |(gaussianDot L).re| < (2 : ℤ) ^ w :=
    (mul_le_mul_of_nonneg_left (le_max_left ..) (by decide : (0 : ℤ) ≤ 2)).trans_lt hfit
  have hi : 2 * |(gaussianDot L).im| < (2 : ℤ) ^ w :=
    (mul_le_mul_of_nonneg_left (le_max_right ..) (by decide : (0 : ℤ) ≤ 2)).trans_lt hfit
  simpa only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
    norm_decode_divideRawDot_sub_le f L d hd hr hi

/-- Round the two output coordinates of a Givens update on a single
column, using the same denominator for the two complex numerators. -/
def roundedGivensPair {w : ℕ} (f : ℕ) (a b x y : ComplexWord w) : ComplexWord w × ComplexWord w :=
  let d := pairLengthWord f a b
  (divideRawDot [(a.conj, x), (b.conj, y)] d, divideRawDot [(b.neg, x), (a, y)] d)

private theorem norm_div_sub_div_of_floor_le (u : ℂ) {r R s e : ℝ}
    (hs : 0 < s) (hr : s ≤ r) (hR : s / 2 ≤ R) (hδ : 0 ≤ r - R) (he : r - R ≤ e)
    (hu : ‖u‖ ≤ 4 * r) :
    ‖u / (R : ℂ) - u / (r : ℂ)‖ ≤ (8 / s) * e := by
  have hr₀ := hs.trans_le hr
  have hR₀ := (half_pos hs).trans_le hR
  have he₀ := hδ.trans he
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr₀.ne'
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR₀.ne'
  have hspl : u / (R : ℂ) - u / (r : ℂ) = u * (((r - R) / (R * r) : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [hspl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hδ (mul_nonneg hR₀.le hr₀.le))]
  calc
    _ ≤ (4 * r) * (e / (R * r)) :=
      mul_le_mul hu (div_le_div_of_nonneg_right he (mul_nonneg hR₀.le hr₀.le))
        (div_nonneg hδ (mul_nonneg hR₀.le hr₀.le)) (by positivity)
    _ = 4 * e / R := by field_simp
    _ ≤ 4 * e / (s / 2) := div_le_div_of_nonneg_left (by positivity) (half_pos hs) hR
    _ = _ := by ring

/-- Both rounded outputs approximate the corresponding entries of the exact
Givens update on the represented data. The length bound protects the division
and the width accommodates all four products in each complex numerator. -/
theorem norm_decode_roundedGivensPair_sub_le {w f : ℕ} (a b x y : ComplexWord w)
    (ha : ‖a.decode f‖ ≤ 2) (hb : ‖b.decode f‖ ≤ 2)
    (hx : ‖x.decode f‖ ≤ 2) (hy : ‖y.decode f‖ ≤ 2) (hw : 2 * f + 5 < w)
    {s : ℝ} (hs : 0 < s) (hpair : s ≤ Real.sqrt (‖a.decode f‖ ^ 2 + ‖b.decode f‖ ^ 2))
    (hprec : (2 ^ f : ℝ)⁻¹ ≤ s / 2) :
    let t := givensPair (a.decode f) (b.decode f) *ᵥ ![x.decode f, y.decode f]
    let out := roundedGivensPair f a b x y
    ‖out.1.decode f - t 0‖ ≤ (2 + 8 / s) * (2 ^ f : ℝ)⁻¹ ∧
      ‖out.2.decode f - t 1‖ ≤ (2 + 8 / s) * (2 ^ f : ℝ)⁻¹ := by
  intro t out
  let d := pairLengthWord f a b
  let r := Real.sqrt (‖a.decode f‖ ^ 2 + ‖b.decode f‖ ^ 2)
  let R : ℝ := d.toNat / 2 ^ f
  have hw' : f + 2 < w := by omega
  have hlength : 0 ≤ r - R ∧ r - R < (2 ^ f : ℝ)⁻¹ := pairLengthWord_error a b ha hb (by omega)
  have hR : s / 2 ≤ R := by linarith [hlength.2]
  have hd : 0 < d.toNat := by
    by_contra hn
    have hd' : d.toNat = 0 := by omega
    simp [R, hd'] at hR
    linarith
  have ha' : ‖a.decode f‖ ≤ r :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hb' : ‖b.decode f‖ ≤ r :=
    (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg _))
  have hnum (A B : ℂ) (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) :
      ‖A * x.decode f + B * y.decode f‖ ≤ 4 * r := by
    calc
      _ ≤ ‖A * x.decode f‖ + ‖B * y.decode f‖ := norm_add_le _ _
      _ ≤ r * 2 + r * 2 := by rw [norm_mul, norm_mul]; gcongr
      _ = _ := by ring
  have hcompare (v u : ℂ) (hv : ‖v - u / (R : ℂ)‖ ≤ 2 * (2 ^ f : ℝ)⁻¹) (hu : ‖u‖ ≤ 4 * r) :
      ‖v - u / (r : ℂ)‖ ≤ (2 + 8 / s) * (2 ^ f : ℝ)⁻¹ := by
    calc
      _ = ‖(v - u / (R : ℂ)) + (u / (R : ℂ) - u / (r : ℂ))‖ := by rw [sub_add_sub_cancel]
      _ ≤ 2 * (2 ^ f : ℝ)⁻¹ + (8 / s) * (2 ^ f : ℝ)⁻¹ :=
        (norm_add_le _ _).trans (add_le_add hv
          (norm_div_sub_div_of_floor_le u hs hpair hR hlength.1 hlength.2.le hu))
      _ = _ := by ring
  have hca := decode_conj a ha hw'
  have hcb := decode_conj b hb hw'
  have hnb := decode_neg b hb hw'
  have ht := givensPair_mulVec_eq_div (a.decode f) (b.decode f) (x.decode f) (y.decode f)
  change t = ![(star (a.decode f) * x.decode f + star (b.decode f) * y.decode f) / (r : ℂ),
    (-b.decode f * x.decode f + a.decode f * y.decode f) / (r : ℂ)] at ht
  rw [ht]
  constructor
  · apply hcompare
    · simpa only [out, roundedGivensPair, hca, hcb] using
        norm_decode_divideRawDot_two_sub_le a.conj b.conj x y (by simpa [hca])
          (by simpa [hcb]) hx hy d hd hw
    · apply hnum <;> simpa
  · apply hcompare
    · simpa only [out, roundedGivensPair, hnb] using
        norm_decode_divideRawDot_two_sub_le b.neg a x y (by simpa [hnb]) ha hx hy d hd hw
    · apply hnum <;> simpa

/-- The rounded Givens update of an entire matrix. The other rows are
copied, and the same pivot pair determines every updated column. -/
def roundedGivensRowStep {w : ℕ} {ρ : Type*} [DecidableEq ρ] (f : ℕ) (p q k : ρ)
    (M : Matrix ρ ρ (ComplexWord w)) : Matrix ρ ρ (ComplexWord w) :=
  Matrix.of fun i j ↦
    let t := roundedGivensPair f (M p k) (M q k) (M p j) (M q j)
    if i = p then t.1 else if i = q then t.2 else M i j

/-- The operator-norm arithmetic error in a rounded row update is bounded
by the entrywise error times the matrix dimension. -/
theorem norm_decode_roundedGivensRowStep_sub_le {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {w f : ℕ} (X : Matrix ρ ρ (ComplexWord w)) {p q k : ρ} (hpq : p ≠ q)
    (hX : ∀ i j, ‖(X i j).decode f‖ ≤ 2) (hw : 2 * f + 5 < w) {s : ℝ} (hs : 0 < s)
    (hpair : s ≤ Real.sqrt (‖(X p k).decode f‖ ^ 2 + ‖(X q k).decode f‖ ^ 2))
    (hprec : (2 ^ f : ℝ)⁻¹ ≤ s / 2) :
    let M : Matrix ρ ρ ℂ := Matrix.of fun i j ↦ (X i j).decode f
    let Y : Matrix ρ ρ ℂ := Matrix.of fun i j ↦ (roundedGivensRowStep f p q k X i j).decode f
    ‖Y - givensRowStep p q k M‖ ≤ (Fintype.card ρ : ℝ) * ((2 + 8 / s) * (2 ^ f : ℝ)⁻¹) := by
  intro M Y
  let e := (2 + 8 / s) * (2 ^ f : ℝ)⁻¹
  have he : 0 ≤ e := by positivity
  have happ (i j : ρ) : ‖(Y - givensRowStep p q k M) i j‖ ≤ e := by
    have hb := norm_decode_roundedGivensPair_sub_le (X p k) (X q k) (X p j) (X q j)
      (hX p k) (hX q k) (hX p j) (hX q j) hw hs hpair hprec
    rw [Matrix.sub_apply, givensRowStep, twoLevel_mul_apply hpq]
    by_cases hp : i = p
    · simpa only [Y, roundedGivensRowStep, Matrix.of_apply, hp, ite_true, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, M] using hb.1
    by_cases hq : i = q
    · simpa only [Y, roundedGivensRowStep, Matrix.of_apply, hq, ite_eq_right hpq.symm, ite_true,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, M]
        using hb.2
    simp only [Y, roundedGivensRowStep, Matrix.of_apply, ite_eq_right hp, ite_eq_right hq,
      M, sub_self, norm_zero]
    exact he
  have hentry := (Matrix.norm_le_iff (A := Y - givensRowStep p q k M) he).mpr happ
  have hop := l2_opNorm_le_sqrt_card_mul_norm (Y - givensRowStep p q k M)
  rw [← pow_two, Real.sqrt_sq (Nat.cast_nonneg _)] at hop
  exact hop.trans (mul_le_mul_of_nonneg_left hentry (Nat.cast_nonneg _))

/-- One step of the numerical comparison with exact elimination. An exact
pivot length of at least `s` and a matrix error of at most `s/4` ensure that
the computed pivot pair has length at least `s/2`. -/
theorem norm_decode_roundedGivensRowStep_sub_exact_le {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    {w f : ℕ} (X : Matrix ρ ρ (ComplexWord w)) (A : Matrix ρ ρ ℂ) {p q k : ρ} (hpq : p ≠ q)
    (hX : ∀ i j, ‖(X i j).decode f‖ ≤ 2) (hw : 2 * f + 5 < w) {s : ℝ} (hs : 0 < s)
    (hpair : s ≤ Real.sqrt (‖A p k‖ ^ 2 + ‖A q k‖ ^ 2)) (hprec : (2 ^ f : ℝ)⁻¹ ≤ s / 4) :
    let M : Matrix ρ ρ ℂ := Matrix.of fun i j ↦ (X i j).decode f
    let Y : Matrix ρ ρ ℂ := Matrix.of fun i j ↦ (roundedGivensRowStep f p q k X i j).decode f
    ‖M - A‖ ≤ s / 4 →
    ‖Y - givensRowStep p q k A‖ ≤ (1 + 4 * ‖A‖ / s) * ‖M - A‖ +
      (Fintype.card ρ : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) := by
  intro M Y hnear
  have hentry (i : ρ) : ‖A i k - M i k‖ ≤ ‖M - A‖ := by
    rw [norm_sub_rev (A i k) (M i k)]
    exact norm_apply_le_l2_opNorm (M - A) i k
  have hlip := givensPair_length_sub_le (A p k) (A q k) (M p k) (M q k)
  have hlen : s / 2 ≤ Real.sqrt (‖M p k‖ ^ 2 + ‖M q k‖ ^ 2) := by
    have hdiff : Real.sqrt (‖A p k - M p k‖ ^ 2 + ‖A q k - M q k‖ ^ 2) ≤ 2 * ‖M - A‖ := by
      refine (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hentry p) 2,
        pow_le_pow_left₀ (norm_nonneg _) (hentry q) 2]
    linarith [hlip.trans hdiff]
  have hround := norm_decode_roundedGivensRowStep_sub_le X hpq hX hw (half_pos hs) hlen
    (show (2 ^ f : ℝ)⁻¹ ≤ (s / 2) / 2 by linarith)
  have hround' : ‖Y - givensRowStep p q k M‖ ≤
      (Fintype.card ρ : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) := by
    have he : 8 / (s / 2) = 16 / s := by ring
    simpa only [he] using hround
  have hpert := norm_givensRowStep_sub_le A M hpq hs hpair hnear
  calc
    _ = ‖(Y - givensRowStep p q k M) + (givensRowStep p q k M - givensRowStep p q k A)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by rw [add_comm]; exact add_le_add hpert hround')

end ComplexWord
end MPUCircuit
