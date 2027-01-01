/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.TransferInversion
public import TNLean.MPS.Operator.Boundary.TransferNormalization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Energy versus momentum for a rational transfer eigenvalue

On a simultaneous eigenline the shift eigenvalue is a phase at zero.
The derivative of the unnormalized row there reads off the energy.
The theorem converts the two-row inversion identity and an edge estimate
on the auxiliary row into a lower bound, uniform in the eigenline.

The proof is finite volume. The normalization is an alternating rational
product and one sine correction. Only the number of factors in that
product tends to infinity.
-/

@[expose] public section

noncomputable section

open Complex Set
open scoped ComplexConjugate Real

namespace MPOTensor.TransferRow

private lemma geometric {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (m : ℕ) :
    (m : ℝ) * t ^ m * (1 - t ^ 2) ≤ t * (1 - (t ^ m) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have rem := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
      (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht ht' (n := m)))
        (sub_nonneg.mpr (pow_le_one₀ ht ht' (n := m + 1))))
    rw [pow_succ] at rem
    rw [Nat.cast_succ, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left ih ht, rem]

private lemma radius_sinh (y : ℝ) :
    Real.sinh (π * y) * (1 - radius y ^ 2) = 2 * radius y := by
  rw [Real.sinh_eq, Real.exp_neg, radius]
  have p := Real.exp_pos (π * y)
  field_simp
  ring

private lemma radius_power (y : ℝ) (m : ℕ) :
    2 * (m : ℝ) * |radius y| ^ m ≤ |Real.sinh (π * y)| := by
  have p := radius_lt y
  have h := congrArg abs (radius_sinh y)
  have q : 0 < 1 - radius y ^ 2 := by nlinarith [sq_abs (radius y), abs_nonneg (radius y)]
  rw [abs_mul, abs_mul, abs_of_pos q, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  apply le_of_mul_le_mul_right _ q
  rw [h, ← sq_abs]
  have g := geometric (abs_nonneg _) p.le m
  linarith only [g, mul_nonneg (abs_nonneg (radius y)) (sq_nonneg (|radius y| ^ m))]

/-- Scalar correction which absorbs the inversion error while its
slope at zero is only of inverse order in the volume. -/
def correction (n : ℕ) (z : ℂ) :=
  1 + ((Real.sqrt 3 / n : ℝ) : ℂ) * Complex.sin (π * z)

theorem correction_zero (n : ℕ) : correction n 0 = 1 := by simp [correction]

theorem correction_derivative (n : ℕ) :
    HasDerivAt (correction n) (((Real.sqrt 3 * π / n : ℝ) : ℂ)) 0 := by
  have d := ((((hasDerivAt_id' (0 : ℂ)).const_mul (π : ℂ)).csin).const_mul
    ((Real.sqrt 3 / n : ℝ) : ℂ)).const_add 1
  convert d using 1
  · rfl
  · simp
    ring

theorem correction_reflect (n : ℕ) (z : ℂ) :
    correction n (1 - conj z) = conj (correction n z) := by
  rw [correction, mul_sub, mul_one, Complex.sin_pi_sub, correction,
    map_add, map_one, map_mul, Complex.conj_ofReal, ← Complex.sin_conj, map_mul,
    Complex.conj_ofReal]

private lemma sin_realpart (z : ℂ) :
    (Complex.sin z).re = Real.sin z.re * Real.cosh z.im := by
  have h := Complex.sin_add (z.re : ℂ) (z.im * I)
  rw [Complex.re_add_im, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh] at h
  rw [h]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]

theorem correction_lower (n : ℕ) {z : ℂ} (hz : z.re ∈ Icc 0 1) : 1 ≤ ‖correction n z‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  simp only [correction, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, sin_realpart,
    le_add_iff_nonneg_right]
  have h := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hz.1)
    (mul_le_of_le_one_right Real.pi_pos.le hz.2)
  exact mul_nonneg (by positivity) (mul_nonneg h (Real.cosh_pos _).le)

theorem correction_square {n : ℕ} (hn : 0 < n) (he : Even n) (y : ℝ) :
    1 + 3 * |radius y| ^ n ≤ ‖correction n (I * y)‖ ^ 2 := by
  have p : 0 < (n : ℝ) := by exact_mod_cast hn
  have eq : (π : ℂ) * (I * y) = ((π * y : ℝ) : ℂ) * I := by push_cast; ring
  rw [correction, eq, Complex.sin_mul_I, ← Complex.ofReal_sinh,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
    Complex.I_re, mul_zero, sub_zero, add_zero, zero_add, mul_one]
  have est : (n : ℝ) ^ 2 * |radius y| ^ n ≤ Real.sinh (π * y) ^ 2 := by
    obtain ⟨m, hm⟩ := he
    have h := pow_le_pow_left₀ (by positivity) (radius_power y m) 2
    rw [sq_abs, mul_pow, ← pow_mul, Nat.mul_two, ← hm, show (2 : ℝ) * m = n by
      rw [hm, Nat.cast_add, two_mul]] at h
    exact h
  rw [← sq, mul_pow, div_pow, Real.sq_sqrt (by norm_num),
    div_mul_eq_mul_div, add_le_add_iff_left, le_div_iff₀ (by positivity)]
  linarith only [est]

private def normalized (n m : ℕ) (T : ℂ → ℂ) (z : ℂ) :=
  T z * bulkFactor m z ^ n / correction n z

private lemma normalized_diff {n m : ℕ} {T : ℂ → ℂ} (ht : RowGrowth n T)
    (z : ℂ) (hz : z.re ∈ Icc 0 1) : DifferentiableAt ℂ (normalized n m T) z := by
  have d : DifferentiableAt ℂ (correction n) z := by unfold correction; fun_prop
  exact ((ht.diff z).mul ((bulkFactor_differentiable m hz).pow n)).div d
    (norm_pos_iff.mp (zero_lt_one.trans_le (correction_lower n hz)))

private lemma normalized_bound {n m : ℕ} {T : ℂ → ℂ} (ht : RowGrowth n T) :
    ∃ B : ℝ, ∀ z : ℂ, z.re ∈ Icc 0 1 → ‖normalized n m T z‖ ≤ B := by
  obtain ⟨B, hB, h⟩ := ht.bound
  refine ⟨B * (2 * (2 * 3 ^ m)) ^ n, fun z hz ↦ ?_⟩
  rw [normalized, norm_div, norm_mul, norm_pow]
  apply (div_le_self (by positivity) (correction_lower n hz)).trans
  apply le_trans (mul_le_mul_of_nonneg_right (h z) (by positivity))
  rw [mul_assoc, ← mul_pow, mul_comm (1 + ‖z‖)]
  gcongr B * ?_ ^ n
  apply le_trans _ (mul_le_mul_of_nonneg_left (bulkFactor_bound m hz)
    (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_left_comm (2 : ℝ)]
  gcongr
  nlinarith [sq_nonneg (‖z‖ - 1)]

private lemma normalized_reflect (n m : ℕ) {T : ℂ → ℂ}
    (symm : ∀ z, T (1 - conj z) = conj (T z)) (z : ℂ) :
    normalized n m T (1 - conj z) = conj (normalized n m T z) := by
  rw [normalized, symm, correction_reflect, bulkFactor_reflect, normalized,
    map_div₀, map_mul, map_pow]

private lemma normalized_derivative (n m : ℕ) {T : ℂ → ℂ} {d : ℝ}
    (h : HasDerivAt T (-d * T 0) 0) :
    HasDerivAt (normalized n m T)
      (-((d + n * bulkSlope m + Real.sqrt 3 * π / n : ℝ) : ℂ) * normalized n m T 0) 0 := by
  have h0 := (h.mul ((bulkFactor_derivative m).pow n)).div (correction_derivative n)
    (by rw [correction_zero]; exact one_ne_zero)
  convert h0 using 1
  · rfl
  · simp only [normalized, Pi.mul_apply, Pi.pow_apply, bulkFactor_zero, correction_zero,
      one_pow, mul_one, div_one]
    push_cast
    ring

private lemma normalized_edge {n : ℕ} (hn : 0 < n) (he : Even n) (m : ℕ)
    {T : ℂ → ℂ}
    (h : ∀ y : ℝ, ‖T (I * y)‖ ^ 2 ≤ (1 + y ^ 2) ^ n * (1 + 3 * |radius y| ^ n))
    (z : ℂ) (hz : z.re = 0) : ‖normalized n m T z‖ ≤ 1 := by
  have p := zero_lt_one.trans_le (correction_lower n
    (show z.re ∈ Icc 0 1 by simp [hz]))
  rw [normalized, norm_div, div_le_iff₀ p, one_mul, norm_mul, norm_pow,
    ← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  have v : I * z.im = z := by
    rw [mul_comm, ← zero_add ((z.im : ℂ) * I), ← Complex.ofReal_zero, ← hz, Complex.re_add_im]
  have e := correction_square hn he z.im
  rw [v] at e
  have d := h z.im
  rw [v] at d
  have small : (1 + z.im ^ 2) * ‖bulkFactor m z‖ ^ 2 ≤ 1 := by
    rw [mul_comm]
    have hr := bulkFactor_square m hz
    exact (le_mul_of_one_le_right (by positivity)
      (show 1 ≤ 1 + z.im ^ 2 / (2 * m + 2 : ℝ) ^ 2 by
        exact le_add_of_nonneg_right (by positivity))).trans_eq hr
  apply le_trans _ e
  apply le_trans (mul_le_mul_of_nonneg_right d (by positivity))
  rw [mul_right_comm, ← mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) small)

private lemma regularized_slope {n : ℕ} (hn : 0 < n) (he : Even n) {T : ℂ → ℂ}
    (ht : RowGrowth n T) (symm : ∀ z, T (1 - conj z) = conj (T z))
    (h : ∀ y : ℝ, ‖T (I * y)‖ ^ 2 ≤ (1 + y ^ 2) ^ n * (1 + 3 * |radius y| ^ n))
    (unit : ‖T 0‖ = 1) {d : ℝ} (h' : HasDerivAt T (-d * T 0) 0) (m : ℕ) :
    π * |(T 0).im| ≤ d + n * bulkSlope m + Real.sqrt 3 * π / n := by
  have u : normalized n m T 0 = T 0 := by simp [normalized, bulkFactor_zero, correction_zero]
  have right (z : ℂ) (hz : z.re = 1) : ‖normalized n m T z‖ ≤ 1 := by
    have h0 : (1 - conj z).re = 0 := by simp [hz]
    simpa only [normalized_reflect n m symm, Complex.norm_conj] using
      normalized_edge hn he m h _ h0
  rw [← u]
  exact strip_slope
    (fun z hz ↦ (normalized_diff ht z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
    (fun z hz ↦ strip_max zero_lt_one (normalized_diff ht) (normalized_bound ht)
      (normalized_edge hn he m h) right (Ioo_subset_Icc_self hz))
    (fun z _ ↦ normalized_reflect n m symm z) (by rw [u, unit]) (normalized_derivative n m h')

/-- Energy bound for one transfer eigenvalue. The number of sites is
even and positive. The inputs are the crossing and derivative identities,
the inversion identity and the bound from the auxiliary triplet.
In particular no assumptions on roots of `T` are made. -/
theorem energy_momentum_bound {n : ℕ} (hn : 0 < n) (he : Even n)
    {T F : ℂ → ℂ} (ht : RowGrowth n T) (hf : RowGrowth n F)
    (symm : ∀ z, T (1 - conj z) = conj (T z))
    (inv : ∀ z, T (z + 1) * T z = (1 - z ^ 2) ^ n + (-z) ^ n * F z)
    (edges : ∀ z : ℂ, |z.re| = 1 / 2 → ‖F z‖ ≤ 3 * ‖3 / 2 + I * (z.im : ℂ)‖ ^ n)
    (unit : ‖T 0‖ = 1) {E : ℝ}
    (der : HasDerivAt T (-((2 * E + n : ℝ) : ℂ) * T 0) 0) :
    π / 2 * |(T 0).im| - Real.sqrt 3 * π / (2 * n) ≤ E + n * Real.log 2 := by
  have s := regularized_slope hn he ht symm (inversion_estimate hn hf symm inv edges) unit der
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let ε := π / 2 * |(T 0).im| - Real.sqrt 3 * π / (2 * n) - (E + n * Real.log 2)
  by_contra! h
  have he' : 0 < ε := sub_pos.mpr h
  obtain ⟨m, hm⟩ := exists_nat_gt (n / ε)
  have err : (n : ℝ) * (1 / (2 * m + 2 : ℝ)) < ε := by
    rw [div_lt_iff₀ he'] at hm
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity)]
    nlinarith
  have e := mul_le_mul_of_nonneg_left (bulkSlope_le m) hn'.le
  have hdiv : Real.sqrt 3 * π / (2 * n) = Real.sqrt 3 * π / n / 2 := by
    field_simp
  unfold ε at err he'
  rw [hdiv] at err he'
  linarith only [s m, e, err, he']

end MPOTensor.TransferRow
