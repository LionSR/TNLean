/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetDotCircuit
import TNLean.MPS.MPU.Circuit.ControlledTargetFixedPointContraction
import Std.Tactic.BVDecide.Normalize.BitVec

/-!
# Fixed-width rescaling of Choi coefficients

The physical matrix entries have scale `sqrt (2^N)` relative to the
normalized coefficients. A rounded real constant and two signed word
products implement this rescaling. The error grows by at most the
scale factor, plus the rounding of the constant and the output words.

This is the rescaling step in Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix Std.Internal.Sat
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit

/-- The factor undoing the normalization of the coefficient tensor of an
`N`-qubit operator. -/
noncomputable def choiScale (N : ℕ) : ℝ := Real.sqrt ((2 : ℝ) ^ N)

/-- The Choi scale is positive. -/
theorem choiScale_pos (N : ℕ) : 0 < choiScale N := by
  unfold choiScale
  positivity

/-- A power of two with `⌈N/2⌉` in its exponent bounds the Choi scale. -/
theorem choiScale_le (N : ℕ) : choiScale N ≤ (2 : ℝ) ^ ((N + 1) / 2) := by
  let h := (N + 1) / 2
  change Real.sqrt ((2 : ℝ) ^ N) ≤ 2 ^ h
  rw [← Real.sqrt_sq (show 0 ≤ (2 : ℝ) ^ h by positivity), ← pow_mul]
  exact Real.sqrt_le_sqrt (pow_le_pow_right₀ (by norm_num) (by dsimp [h]; omega))

/-- The Choi scale is at least one. -/
theorem one_le_choiScale (N : ℕ) : 1 ≤ choiScale N := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (one_le_pow₀ (by norm_num))

namespace ComplexWord

/-- The word for a nonnegative real scaling factor, rounded downward. -/
noncomputable def realScaleWord (w f : ℕ) (c : ℝ) : BitVec w :=
  BitVec.ofInt w ⌊(2 ^ f : ℝ) * c⌋

/-- Multiply both complex coordinates by the same real word and shift
back to the original scale. -/
def scaleRealWord {w : ℕ} (f : ℕ) (k : BitVec w) (a : ComplexWord w) : ComplexWord w :=
  ((k * a.1).sshiftRight f, (k * a.2).sshiftRight f)

private theorem scaleRealWord_eq_dot {w : ℕ} (f : ℕ) (k : BitVec w) (a : ComplexWord w) :
    scaleRealWord f k a = dot f [((k, 0), a)] := by
  simp [scaleRealWord, dot, rawDot, rawMul, add]

private theorem decode_realWord {w f : ℕ} (k : BitVec w) :
    decode f (k, 0) = (((k.toInt : ℝ) / 2 ^ f : ℝ) : ℂ) := by
  simp [decode, toGaussian, GaussianInt.toComplex_def']

/-- Scaling a bounded represented coefficient by a rounded nonnegative
constant. The width bound gives room for the unshifted integer products.
The real scaling word has absolute error at most one unit in its last place. -/
theorem norm_decode_scaleRealWord_sub_le {w f h : ℕ} (c : ℝ) (hc : 0 ≤ c)
    (hc₂ : c ≤ 2 ^ h) (hw : 2 * f + h + 2 < w) (a : ComplexWord w) (ha : ‖a.decode f‖ ≤ 2)
    (z : ℂ) :
    ‖(scaleRealWord f (realScaleWord w f c) a).decode f - (c : ℂ) * z‖ ≤
      c * ‖a.decode f - z‖ + (2 + ‖z‖) * (2 ^ f : ℝ)⁻¹ := by
  let S : ℝ := 2 ^ f
  let p : ℤ := ⌊S * c⌋
  let k := realScaleWord w f c
  let r : ℝ := (p : ℝ) / S
  have hS : 0 < S := by positivity
  have hp₀ : 0 ≤ p := Int.floor_nonneg.mpr (mul_nonneg hS.le hc)
  have hp : p ≤ (2 : ℤ) ^ (f + h) := by
    have hl := (Int.floor_le (S * c)).trans (mul_le_mul_of_nonneg_left hc₂ hS.le)
    rw [show S * (2 : ℝ) ^ h = (2 : ℝ) ^ (f + h) from (pow_add _ _ _).symm] at hl
    exact_mod_cast hl
  have hpow : (2 : ℤ) ^ (2 * f + h + 2) < 2 ^ w :=
    pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2) hw
  have hfit : 2 * |p| < (2 : ℤ) ^ w := by
    rw [abs_of_nonneg hp₀]
    calc
      _ ≤ 2 * (2 : ℤ) ^ (f + h) := mul_le_mul_of_nonneg_left hp (by decide)
      _ = (2 : ℤ) ^ (f + h + 1) := by rw [pow_succ']
      _ ≤ (2 : ℤ) ^ (2 * f + h + 2) := pow_le_pow_right₀ (by decide) (by omega)
      _ < _ := hpow
  have hk : k.toInt = p := toInt_ofInt_of_abs_lt hfit
  have haBound := componentAbs_le_of_norm_decode a ha
  have hprod (u : ℤ) (hu : |u| ≤ (2 : ℤ) ^ (f + 1)) : 2 * |p * u| < (2 : ℤ) ^ w := by
    rw [abs_mul, abs_of_nonneg hp₀]
    calc
      _ ≤ 2 * ((2 : ℤ) ^ (f + h) * (2 : ℤ) ^ (f + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hp hu (abs_nonneg _) (by positivity)) (by decide)
      _ = (2 : ℤ) ^ (2 * f + h + 2) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      _ < _ := hpow
  have hR : 2 * |(gaussianDot [((k, 0), a)]).re| < (2 : ℤ) ^ w := by
    simpa [gaussianDot, toGaussian, Zsqrtd.re_mul, hk] using
      hprod a.toGaussian.re ((le_max_left ..).trans haBound)
  have hI : 2 * |(gaussianDot [((k, 0), a)]).im| < (2 : ℤ) ^ w := by
    simpa [gaussianDot, toGaussian, Zsqrtd.im_mul, hk] using
      hprod a.toGaussian.im ((le_max_right ..).trans haBound)
  have hround : ‖(scaleRealWord f k a).decode f - (r : ℂ) * a.decode f‖ ≤ 2 * S⁻¹ := by
    simpa only [scaleRealWord_eq_dot, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, decode_realWord, hk] using
      norm_decode_dot_sub_le f [((k, 0), a)] hR hI
  have hr₀ : 0 ≤ r := div_nonneg (by exact_mod_cast hp₀) hS.le
  have hr : r ≤ c := (div_le_iff₀ hS).mpr (by
    rw [mul_comm c S]
    exact Int.floor_le (S * c))
  have hrc : |r - c| ≤ S⁻¹ := abs_scaled_floor_sub_le S c hS
  have hlin : (r : ℂ) * a.decode f - (c : ℂ) * z =
      (r : ℂ) * (a.decode f - z) + ((r - c : ℝ) : ℂ) * z := by
    push_cast
    ring
  calc
    _ = ‖((scaleRealWord f k a).decode f - (r : ℂ) * a.decode f) +
          ((r : ℂ) * a.decode f - (c : ℂ) * z)‖ := by rw [sub_add_sub_cancel]
    _ ≤ 2 * S⁻¹ + (c * ‖a.decode f - z‖ + S⁻¹ * ‖z‖) := by
      refine (norm_add_le _ _).trans (add_le_add hround ?_)
      rw [hlin]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hr₀]
      exact add_le_add (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hrc (norm_nonneg _))
    _ = _ := by ring

/-- Undo the Choi normalization with a fixed-width multiplication by a
rounded real constant. -/
noncomputable def rescaleChoi {w : ℕ} (f N : ℕ) (a : ComplexWord w) : ComplexWord w :=
  scaleRealWord f (realScaleWord w f (choiScale N)) a

/-- Rescaling one approximate normalized Choi coefficient multiplies its
input error by at most the Choi scale and adds at most three units in the
last place. The width is sufficient also for odd chain lengths. -/
theorem norm_decode_rescaleChoi_sub_le {w f N : ℕ} (a : ComplexWord w) (ha : ‖a.decode f‖ ≤ 2)
    (v : ℂ) (hv : ‖v‖ ≤ 1) (hw : 2 * f + (N + 1) / 2 + 2 < w) {ε : ℝ}
    (herr : ‖a.decode f - (((choiScale N)⁻¹ : ℝ) : ℂ) * v‖ ≤ ε) :
    ‖(rescaleChoi f N a).decode f - v‖ ≤ choiScale N * ε + 3 * (2 ^ f : ℝ)⁻¹ := by
  let C := choiScale N
  let z := ((C⁻¹ : ℝ) : ℂ) * v
  have hC := choiScale_pos N
  have hz : ‖z‖ ≤ 1 := by
    rw [show z = ((C⁻¹ : ℝ) : ℂ) * v from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hC.le)]
    exact (mul_le_mul ((inv_le_one₀ hC).mpr (one_le_choiScale N)) hv
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hv' : (C : ℂ) * z = v := by
    dsimp only [z]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hC.ne', Complex.ofReal_one, one_mul]
  have he := norm_decode_scaleRealWord_sub_le C hC.le (choiScale_le N) hw a ha z
  rw [hv'] at he
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_left herr hC.le) ?_)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Converting a matrix of approximate Choi coefficients back to physical
units adds the entrywise rounding error before passing to operator norm. -/
theorem norm_decode_rescaleChoiMatrix_sub_le {w f N : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (u : Matrix ρ ρ (ComplexWord w)) (v : Matrix ρ ρ ℂ) (hv : ‖v‖ ≤ 1)
    (hu : ∀ i j, ‖(u i j).decode f‖ ≤ 2)
    (hw : 2 * f + (N + 1) / 2 + 2 < w) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ i j, ‖(u i j).decode f - (((choiScale N)⁻¹ : ℝ) : ℂ) * v i j‖ ≤ ε) :
    ‖(Matrix.of fun i j ↦ (rescaleChoi f N (u i j)).decode f) - v‖ ≤
      (Fintype.card ρ : ℝ) * (choiScale N * ε + 3 * (2 ^ f : ℝ)⁻¹) := by
  let M := (Matrix.of fun i j ↦ (rescaleChoi f N (u i j)).decode f) - v
  have hC := choiScale_pos N
  have hnon : 0 ≤ choiScale N * ε + 3 * (2 ^ f : ℝ)⁻¹ := by positivity
  have hM := (Matrix.norm_le_iff (A := M) hnon).mpr fun i j ↦
      norm_decode_rescaleChoi_sub_le (u i j) (hu i j) (v i j)
        ((norm_apply_le_l2_opNorm v i j).trans hv) hw (herr i j)
  have hnorm := l2_opNorm_le_sqrt_card_mul_norm M
  rw [← pow_two, Real.sqrt_sq (Nat.cast_nonneg _)] at hnorm
  exact hnorm.trans (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _))

end ComplexWord

namespace ArctanCircuit

variable {α : Type} [Hashable α] [DecidableEq α] {aig : AIG α} {w : ℕ}

/-- Multiply by a fixed real word using two word multiplications and
sign-preserving shifts. -/
def scaleComplex (f : ℕ) (k : BitVec w) {v : (α → Bool) → ComplexWord w}
    (u : ComplexWordRef aig v) :
    Built aig (30 * w ^ 2 + 6 * w) (fun g ↦ ComplexWordRef g
      (fun a ↦ ComplexWord.scaleRealWord f k (v a))) :=
  ((mul (constant aig k) u.real).bind fun h re ↦
    (mul (constant _ k) (u.imag.cast h)).map fun h' im ↦
      (⟨(re.cast h').sshiftRight f, im.sshiftRight f⟩ : ComplexWordRef _
        (fun a ↦ ComplexWord.scaleRealWord f k (v a)))).enlarge (by ring_nf; omega)

/-- Apply the Choi rescaling to a complex word already present in the graph. -/
noncomputable def rescaleChoi (f N : ℕ) {v : (α → Bool) → ComplexWord w}
    (u : ComplexWordRef aig v) :
    Built aig (30 * w ^ 2 + 6 * w) (fun g ↦ ComplexWordRef g
      (fun a ↦ ComplexWord.rescaleChoi f N (v a))) :=
  scaleComplex f (ComplexWord.realScaleWord w f (choiScale N)) u

end ArctanCircuit
end MPUCircuit
