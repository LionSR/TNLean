/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.TransferSlope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A finite product for transfer-matrix normalization

For a rational transfer matrix on the strip between zero and one the
squared norm per site on the boundary has leading factor $1+y^2$.
One can remove it by elementary rational functions with no poles in the
strip. This avoids any hypothesis about convergence of a bulk free energy
or about the locations of zeros of the original transfer matrix.

The alternating factors telescope in squared modulus. Their logarithmic
slopes at zero are controlled by a harmonic sum.
-/

@[expose] public section

noncomputable section

open Complex Finset Set
open scoped ComplexConjugate

namespace MPOTensor.TransferRow

/-- The real harmonic sum used to bound the cost of a finite product. -/
def harmonicSum (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

private lemma harmonicSum_succ (n : ℕ) :
    harmonicSum (n + 1) = harmonicSum n + 1 / ((n : ℝ) + 1) :=
  sum_range_succ _ _

private lemma harmonicSum_le {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    harmonicSum m - harmonicSum n ≤ Real.log m - Real.log n := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have mp : 0 < (m : ℝ) := by exact_mod_cast hn.trans_le hm
    have bound := Real.one_sub_inv_le_log_of_pos (show 0 < (m + 1 : ℝ) / m by positivity)
    rw [Real.log_div (by positivity) mp.ne', inv_div,
        show (1 : ℝ) - m / (m + 1) = 1 / (m + 1 : ℝ) by field_simp; ring] at bound
    rw [harmonicSum_succ, Nat.cast_succ]
    linarith

/-- The negative logarithmic derivative of the normalizer at zero. -/
def bulkSlope (n : ℕ) : ℝ :=
  2 * (harmonicSum (2 * n + 2) - harmonicSum (n + 1)) - 1 + 1 / (2 * n + 2 : ℝ)

theorem bulkSlope_le (n : ℕ) :
    bulkSlope n ≤ 2 * Real.log 2 - 1 + 1 / (2 * n + 2 : ℝ) := by
  have h := harmonicSum_le (Nat.succ_pos n) (m := 2 * n + 2) (by omega)
  rw [show ((2 * n + 2 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.log_mul (by positivity) (by positivity)] at h
  unfold bulkSlope
  change harmonicSum (2 * n + 2) - harmonicSum (n + 1) ≤
    Real.log 2 + Real.log ↑(n + 1) - Real.log ↑(n + 1) at h
  linarith

private lemma bulkSlope_succ (n : ℕ) :
    bulkSlope (n + 1) = bulkSlope n - 1 / ((2 * n + 2 : ℝ) * (2 * n + 3)) +
      1 / ((2 * n + 3 : ℝ) * (2 * n + 4)) := by
  unfold bulkSlope
  rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by omega, harmonicSum_succ,
    harmonicSum_succ (2*n+2), harmonicSum_succ (n+1)]
  push_cast
  field_simp
  ring

/-- The compensating factor for two consecutive vertical boundary terms. -/
def quadratic (r : ℝ) (z : ℂ) := 1 + z * (1 - z) / ((r : ℂ) * (r + 1))

private lemma quadratic_real (r : ℝ) (z : ℂ) :
    (quadratic r z).re = 1 + (z.re * (1 - z.re) + z.im ^ 2) / (r * (r+1)) := by
  unfold quadratic
  rw [show (r : ℂ) * (r + 1) = ((r * (r + 1) : ℝ) : ℂ) by push_cast; rfl,
    Complex.add_re, Complex.div_ofReal_re]
  simp [Complex.mul_re]
  ring

private lemma quadratic_one_le {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z.re ∈ Set.Icc 0 1) :
    1 ≤ ‖quadratic r z‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [quadratic_real]
  exact le_add_of_nonneg_right (div_nonneg
    (add_nonneg (mul_nonneg hz.1 (sub_nonneg.mpr hz.2)) (sq_nonneg _)) (by positivity))

private lemma quadratic_ne {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z.re ∈ Set.Icc 0 1) :
    quadratic r z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (quadratic_one_le hr hz))

private lemma quadratic_square {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z.re = 0) :
    ‖quadratic r z‖ ^ 2 = (1 + z.im ^ 2 / r ^ 2) * (1 + z.im ^ 2 / (r + 1) ^ 2) := by
  have eq : quadratic r z = ((r + z) * (r + 1 - z)) / ((r : ℂ) * (r + 1)) := by
    have h1 : (r : ℂ) + 1 ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    rw [quadratic]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    ring
  rw [eq, norm_div, norm_mul, norm_mul, div_pow, mul_pow, mul_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
    Complex.ofReal_im, hz]
  simp
  field_simp

/-- Product of the first $2n+1$ factors with alternating signs in the
exponent, starting with the reciprocal. It is used as a multiplier. -/
def bulkFactor : ℕ → ℂ → ℂ
  | 0, z => (quadratic 1 z)⁻¹
  | n + 1, z => bulkFactor n z * quadratic (2 * n + 2) z / quadratic (2 * n + 3) z

theorem bulkFactor_zero (n : ℕ) : bulkFactor n 0 = 1 := by
  induction n with
  | zero => simp [bulkFactor, quadratic]
  | succ n ih => simp [bulkFactor, ih, quadratic]

theorem bulkFactor_square (n : ℕ) {z : ℂ} (hz : z.re = 0) :
    ‖bulkFactor n z‖ ^ 2 * (1 + z.im ^ 2) * (1 + z.im ^ 2 / (2 * n + 2 : ℝ) ^ 2) = 1 := by
  induction n with
  | zero =>
    rw [bulkFactor, norm_inv, inv_pow, quadratic_square zero_lt_one hz]
    push_cast
    field_simp
    ring
  | succ n ih =>
    rw [bulkFactor, norm_div, norm_mul, div_pow, mul_pow,
      quadratic_square (by positivity) hz, quadratic_square (by positivity) hz]
    push_cast
    rw [show (2 * (n + 1) + 2 : ℝ) = 2 * n + 3 + 1 by ring,
        show (2 * n + 2 + 1 : ℝ) = 2 * n + 3 by ring]
    calc
      _ = ‖bulkFactor n z‖ ^ 2 * (1 + z.im ^ 2) *
            (1 + z.im ^ 2 / (2 * n + 2 : ℝ) ^ 2) := by field_simp
      _ = _ := ih

private lemma quadratic_derivative (r : ℝ) :
    HasDerivAt (quadratic r) (((1 / (r * (r + 1)) : ℝ) : ℂ)) 0 := by
  have h := hasDerivAt_id' (0 : ℂ)
  have hv := (((h.mul (h.const_sub 1)).div_const ((r : ℂ) * (r + 1))).const_add 1)
  unfold quadratic
  simpa using hv

/-- The normalization cost comes from an alternating harmonic sum. -/
theorem bulkFactor_derivative (n : ℕ) :
    HasDerivAt (bulkFactor n) (-(bulkSlope n : ℂ)) 0 := by
  induction n with
  | zero =>
    have hd := (quadratic_derivative 1).inv (by simp [quadratic])
    change HasDerivAt ((quadratic 1)⁻¹) (-(bulkSlope 0 : ℂ)) 0
    norm_num [bulkSlope, harmonicSum, Finset.sum_range_succ, quadratic] at hd ⊢
    exact hd
  | succ n ih =>
    have hd := (ih.mul (quadratic_derivative (2 * n + 2))).div
      (quadratic_derivative (2 * n + 3)) (by simp [quadratic])
    rw [Pi.mul_apply, bulkFactor_zero, show quadratic (2 * n + 2) 0 = 1 by simp [quadratic],
      show quadratic (2 * n + 3) 0 = 1 by simp [quadratic]] at hd
    rw [bulkSlope_succ]
    convert hd using 1
    · rfl
    · push_cast
      ring

theorem bulkFactor_differentiable (n : ℕ) {z : ℂ} (hz : z.re ∈ Set.Icc 0 1) :
    DifferentiableAt ℂ (bulkFactor n) z := by
  have d (r : ℝ) : DifferentiableAt ℂ (quadratic r) z := by unfold quadratic; fun_prop
  induction n with
  | zero => exact (d 1).inv (quadratic_ne zero_lt_one hz)
  | succ n ih => exact (ih.mul (d _)).div (d _) (quadratic_ne (by positivity) hz)

theorem bulkFactor_reflect (n : ℕ) (z : ℂ) :
    bulkFactor n (1 - conj z) = conj (bulkFactor n z) := by
  have h (r : ℝ) : quadratic r (1 - conj z) = conj (quadratic r z) := by
    simp [quadratic, mul_comm]
  induction n with
  | zero => rw [bulkFactor, h, bulkFactor, map_inv₀]
  | succ n ih => rw [bulkFactor, ih, h, h, bulkFactor, map_div₀, map_mul]

private lemma quadratic_ratio {z : ℂ} (hz : z.re ∈ Set.Icc 0 1) {r : ℝ} (hr : 2 ≤ r) :
    ‖quadratic r z‖ ≤ 3 * ‖quadratic (r + 1) z‖ := by
  have a : 0 < r := by linarith
  have b : (r : ℂ) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have c : (r : ℂ) + 1 + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have rel : (r : ℂ) * quadratic r z = ((r + 2 : ℝ) : ℂ) * quadratic (r + 1) z - 2 := by
    unfold quadratic
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr a.ne']
    ring
  have e := (congrArg norm rel).trans_le (norm_sub_le _ _)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg a.le, Real.norm_of_nonneg (by positivity), Complex.norm_ofNat] at e
  apply le_of_mul_le_mul_left _ a
  have p := quadratic_one_le (show 0 < r + 1 by positivity) hz
  nlinarith

/-- Uniform polynomial decay on the closed strip. The constant can
depend on the number of factors. -/
theorem bulkFactor_bound (n : ℕ) {z : ℂ} (hz : z.re ∈ Set.Icc 0 1) :
    ‖bulkFactor n z‖ * (1 + ‖z‖ ^ 2) ≤ 2 * 3 ^ n := by
  induction n with
  | zero =>
    rw [bulkFactor, norm_inv, inv_mul_le_iff₀
      (norm_pos_iff.mpr (quadratic_ne zero_lt_one hz))]
    have h := Complex.re_le_norm (quadratic 1 z)
    rw [quadratic_real] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hz.1, hz.2, mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  | succ n ih =>
    have h := quadratic_ratio hz (r := 2 * n + 2) (by simp)
    rw [show (2 * n + 2 + 1 : ℝ) = 2 * n + 3 by ring] at h
    rw [bulkFactor, norm_div, norm_mul, mul_div_assoc]
    calc
      _ ≤ ‖bulkFactor n z‖ * 3 * (1 + ‖z‖ ^ 2) := by
        gcongr
        exact (div_le_iff₀ (norm_pos_iff.mpr (quadratic_ne (by positivity) hz))).mpr h
      _ = 3 * (‖bulkFactor n z‖ * (1 + ‖z‖ ^ 2)) := by ring
      _ ≤ 3 * (2 * 3 ^ n) := by gcongr
      _ = _ := by ring

end MPOTensor.TransferRow
