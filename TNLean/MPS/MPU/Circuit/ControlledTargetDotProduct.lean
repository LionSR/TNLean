/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Complex fixed-point dot products

The real and imaginary parts are signed binary words at the same scale.
Products are accumulated at the squared scale, then an arithmetic shift
rounds both coordinates once. Reduction modulo the word modulus commutes
with the accumulator operations. Only the exact final sum has to fit to
recover its signed value before the shift.

This is the scalar arithmetic of Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

namespace MPUCircuit

/-- The two signed words encode the real and imaginary parts at a common scale. -/
abbrev ComplexWord (w : ℕ) := BitVec w × BitVec w

namespace ComplexWord

/-- Interpret the two words as signed integers. -/
def toGaussian {w : ℕ} (a : ComplexWord w) : GaussianInt := ⟨a.1.toInt, a.2.toInt⟩

/-- Reduce both integer coordinates modulo the word modulus. -/
def ofGaussian (w : ℕ) (z : GaussianInt) : ComplexWord w :=
  (BitVec.ofInt w z.re, BitVec.ofInt w z.im)

/-- Decode at binary scale `2^f`. -/
noncomputable def decode {w : ℕ} (f : ℕ) (a : ComplexWord w) : ℂ :=
  (a.toGaussian : ℂ) / (2 : ℂ) ^ f

/-- Ring addition of the two integer coordinates modulo the word modulus. -/
def add {w : ℕ} (a b : ComplexWord w) : ComplexWord w := (a.1 + b.1, a.2 + b.2)

/-- Unscaled complex multiplication modulo the word modulus. -/
def rawMul {w : ℕ} (a b : ComplexWord w) : ComplexWord w :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Sum products at the product scale, using modular word operations. -/
def rawDot {w : ℕ} : List (ComplexWord w × ComplexWord w) → ComplexWord w
  | [] => (0, 0)
  | (a, b) :: xs => (a.rawMul b).add (rawDot xs)

/-- Round each signed coordinate down to return to the input scale. -/
def dot {w : ℕ} (f : ℕ) (xs : List (ComplexWord w × ComplexWord w)) : ComplexWord w :=
  let z := rawDot xs
  (z.1.sshiftRight f, z.2.sshiftRight f)

private theorem ofGaussian_toGaussian {w : ℕ} (a : ComplexWord w) :
    ofGaussian w a.toGaussian = a := by
  simp [ofGaussian, toGaussian]

private theorem ofGaussian_add (w : ℕ) (z t : GaussianInt) :
    ofGaussian w (z + t) = (ofGaussian w z).add (ofGaussian w t) := by
  simp [ofGaussian, add, BitVec.ofInt_add]

private theorem ofGaussian_mul (w : ℕ) (z t : GaussianInt) :
    ofGaussian w (z * t) = (ofGaussian w z).rawMul (ofGaussian w t) := by
  apply Prod.ext <;>
    simp [ofGaussian, rawMul, BitVec.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_mul,
      BitVec.ofInt_neg]

/-- The exact Gaussian-integer dot product at the product scale. -/
def gaussianDot {w : ℕ} (xs : List (ComplexWord w × ComplexWord w)) : GaussianInt :=
  (xs.map fun p ↦ p.1.toGaussian * p.2.toGaussian).sum

/-- The raw word calculation reduces the exact Gaussian-integer dot product
modulo the word modulus. This equality holds even for overflowing partial sums. -/
theorem rawDot_eq_ofGaussian {w : ℕ} (xs : List (ComplexWord w × ComplexWord w)) :
    rawDot xs = ofGaussian w (gaussianDot xs) := by
  induction xs with
  | nil => simp [rawDot, ofGaussian, gaussianDot]
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    simp only [gaussianDot, rawDot, List.map_cons, List.sum_cons, ih, ofGaussian_add,
      ofGaussian_mul, ofGaussian_toGaussian]

/-- The signed coordinate of an integer word is exact in its representable range. -/
theorem toInt_ofInt_of_abs_lt {w : ℕ} {a : ℤ} (h : 2 * |a| < (2 : ℤ) ^ w) :
    (BitVec.ofInt w a).toInt = a := by
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le_mul_two]
  · push_cast
    linarith [neg_abs_le a]
  · push_cast
    linarith [le_abs_self a]

private theorem norm_div_ediv_sub_div_le (f : ℕ) (a : ℤ) :
    |((a / 2 ^ f : ℤ) : ℝ) / 2 ^ f - (a : ℝ) / (2 ^ f * 2 ^ f)| ≤ (2 ^ f : ℝ)⁻¹ := by
  let S : ℤ := 2 ^ f
  let s : ℝ := 2 ^ f
  have hS : 0 < S := by dsimp [S]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hcast : (S : ℝ) = s := by simp [S, s]
  have he : (s * ((a / S : ℤ) : ℝ) + ((a % S : ℤ) : ℝ)) = (a : ℝ) := by
    rw [← hcast, ← Int.cast_mul, ← Int.cast_add, Int.mul_ediv_add_emod]
  have hn : (0 : ℝ) ≤ ((a % S : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a hS.ne'
  have hl : ((a % S : ℤ) : ℝ) < s := by rw [← hcast]; exact_mod_cast Int.emod_lt_of_pos a hS
  change |((a / S : ℤ) : ℝ) / s - (a : ℝ) / (s * s)| ≤ s⁻¹
  have heq : ((a / S : ℤ) : ℝ) / s - (a : ℝ) / (s * s) = -((a % S : ℤ) : ℝ) / (s * s) := by
    field_simp [hs.ne']
    linarith
  rw [heq, abs_div, abs_neg, abs_of_nonneg hn, abs_of_pos (mul_pos hs hs)]
  exact (div_le_div_of_nonneg_right hl.le (mul_nonneg hs.le hs.le)).trans_eq (by field_simp)

/-- Decoding the exact integer accumulator divides by the square of the input scale. -/
theorem sum_decode_mul {w : ℕ} (f : ℕ) (xs : List (ComplexWord w × ComplexWord w)) :
    (xs.map fun p ↦ p.1.decode f * p.2.decode f).sum =
      (gaussianDot xs : ℂ) / ((2 : ℂ) ^ f * (2 : ℂ) ^ f) := by
  induction xs with
  | nil => simp [gaussianDot, GaussianInt.toComplex_zero]
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    simp only [gaussianDot, List.map_cons, List.sum_cons, GaussianInt.toComplex_add,
      GaussianInt.toComplex_mul, add_div]
    rw [show (List.map (fun p ↦ p.1.decode f * p.2.decode f) xs).sum = _ from ih]
    rw [decode, decode, div_mul_div_comm]
    rfl

/-- In a dot product of signed complex fixed-point words, the total complex
error is at most twice one unit in the last place. The two exact, unscaled
integer output coordinates must fit before the rounding shift. -/
theorem norm_decode_dot_sub_le {w : ℕ} (f : ℕ) (xs : List (ComplexWord w × ComplexWord w))
    (hr : 2 * |(gaussianDot xs).re| < (2 : ℤ) ^ w)
    (hi : 2 * |(gaussianDot xs).im| < (2 : ℤ) ^ w) :
    ‖(dot f xs).decode f - (xs.map fun p ↦ p.1.decode f * p.2.decode f).sum‖ ≤
      2 * (2 ^ f : ℝ)⁻¹ := by
  let z := gaussianDot xs
  have hout : (dot f xs).toGaussian = ⟨z.re / 2 ^ f, z.im / 2 ^ f⟩ := by
    unfold dot
    rw [rawDot_eq_ofGaussian]
    simp only [toGaussian, ofGaussian, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
      toInt_ofInt_of_abs_lt hr, toInt_ofInt_of_abs_lt hi]
    push_cast
    rfl
  rw [decode, hout, sum_decode_mul]
  have hs : (2 : ℂ) ^ f = ((2 ^ f : ℝ) : ℂ) := by simp
  rw [hs, ← Complex.ofReal_mul]
  change ‖(⟨z.re / 2 ^ f, z.im / 2 ^ f⟩ : GaussianInt) / ((2 ^ f : ℝ) : ℂ) -
    (z : ℂ) / (((2 ^ f : ℝ) * 2 ^ f : ℝ) : ℂ)‖ ≤ _
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im, GaussianInt.re_toComplex,
    GaussianInt.im_toComplex,
    ← GaussianInt.intCast_re z, ← GaussianInt.intCast_im z, two_mul]
  exact add_le_add (norm_div_ediv_sub_div_le f z.re)
    (norm_div_ediv_sub_div_le f z.im)

/-- The maximum of the two absolute integer coordinates. -/
def componentAbs (z : GaussianInt) : ℤ := max |z.re| |z.im|

private theorem componentAbs_add_le (z t : GaussianInt) :
    componentAbs (z + t) ≤ componentAbs z + componentAbs t := by
  apply max_le
  · rw [Zsqrtd.re_add]
    exact (abs_add_le _ _).trans (add_le_add (le_max_left ..) (le_max_left ..))
  · rw [Zsqrtd.im_add]
    exact (abs_add_le _ _).trans (add_le_add (le_max_right ..) (le_max_right ..))

private theorem componentAbs_mul_le {z t : GaussianInt} {K : ℤ} (hK : 0 ≤ K)
    (hz : componentAbs z ≤ K) (ht : componentAbs t ≤ K) :
    componentAbs (z * t) ≤ 2 * K ^ 2 := by
  rw [componentAbs, max_le_iff] at hz ht ⊢
  have hm (r s : ℤ) (hr : |r| ≤ K) (hs : |s| ≤ K) : |r * s| ≤ K ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hr hs (abs_nonneg _) hK
  rw [two_mul, Zsqrtd.re_mul, Zsqrtd.im_mul, neg_one_mul, neg_mul]
  constructor
  · refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (hm _ _ hz.1 ht.1) (hm _ _ hz.2 ht.2)
  · exact (abs_add_le _ _).trans (add_le_add (hm _ _ hz.1 ht.2) (hm _ _ hz.2 ht.1))

/-- The final raw accumulator fits if the width includes room for twice the
number of terms times the square of the coordinate bound. -/
theorem componentAbs_gaussianDot_le {w : ℕ} (xs : List (ComplexWord w × ComplexWord w))
    (K : ℤ) (hK : 0 ≤ K)
    (hxy : ∀ p ∈ xs, componentAbs p.1.toGaussian ≤ K ∧ componentAbs p.2.toGaussian ≤ K) :
    componentAbs (gaussianDot xs) ≤ 2 * (xs.length : ℤ) * K ^ 2 := by
  induction xs with
  | nil => simp [gaussianDot, componentAbs]
  | cons p xs ih =>
    have hp := hxy p (List.mem_cons_self ..)
    have ht := ih (fun q hq ↦ hxy q (List.mem_cons_of_mem _ hq))
    change componentAbs (p.1.toGaussian * p.2.toGaussian + gaussianDot xs) ≤ _
    calc
      _ ≤ componentAbs (p.1.toGaussian * p.2.toGaussian) + componentAbs (gaussianDot xs) :=
        componentAbs_add_le _ _
      _ ≤ 2 * K ^ 2 + 2 * (xs.length : ℤ) * K ^ 2 :=
        add_le_add (componentAbs_mul_le hK hp.1 hp.2) ht
      _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- Uniform input-coordinate bounds suffice for the fixed-width dot product
error estimate. -/
theorem norm_decode_dot_sub_le_of_bound {w : ℕ} (f : ℕ)
    (xs : List (ComplexWord w × ComplexWord w)) (K : ℤ) (hK : 0 ≤ K)
    (hxy : ∀ p ∈ xs, componentAbs p.1.toGaussian ≤ K ∧ componentAbs p.2.toGaussian ≤ K)
    (hwidth : 4 * (xs.length : ℤ) * K ^ 2 < (2 : ℤ) ^ w) :
    ‖(dot f xs).decode f - (xs.map fun p ↦ p.1.decode f * p.2.decode f).sum‖ ≤
      2 * (2 ^ f : ℝ)⁻¹ := by
  have h := componentAbs_gaussianDot_le xs K hK hxy
  apply norm_decode_dot_sub_le
  · linarith [((le_max_left |(gaussianDot xs).re| |(gaussianDot xs).im|).trans h)]
  · linarith [((le_max_right |(gaussianDot xs).re| |(gaussianDot xs).im|).trans h)]

/-- Matrix–vector multiplication with one rounding operation per output entry. -/
def matVec {w m d : ℕ} (f : ℕ) (A : Fin m → Fin d → ComplexWord w) (x : Fin d → ComplexWord w) :
    Fin m → ComplexWord w :=
  fun i ↦ dot f (List.ofFn fun j ↦ (A i j, x j))

/-- Contract a sequence of rectangular letter matrices, rounding each
matrix–vector product to the original scale. -/
def contract {w : ℕ} {b : ℕ → ℕ} (f : ℕ)
    (A : ∀ k, Fin (b (k + 1)) → Fin (b k) → ComplexWord w) (x : Fin (b 0) → ComplexWord w) :
    (n : ℕ) → Fin (b n) → ComplexWord w
  | 0 => x
  | n + 1 => matVec f (A n) (contract f A x n)

/-- Quantize each real coordinate of a complex coefficient downward. -/
noncomputable def quantize (w f : ℕ) (z : ℂ) : ComplexWord w :=
  ofGaussian w ⟨⌊(2 ^ f : ℝ) * z.re⌋, ⌊(2 ^ f : ℝ) * z.im⌋⟩

private theorem abs_floor_le_abs_add_one (r : ℝ) : |(⌊r⌋ : ℝ)| ≤ |r| + 1 := by
  rcases abs_le.mp (le_refl |r|) with ⟨hl, hu⟩
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one r], by linarith [Int.floor_le r]⟩

/-- Downward quantization at a positive scale has error at most its reciprocal. -/
theorem abs_scaled_floor_sub_le (s r : ℝ) (hs : 0 < s) :
    |(⌊s * r⌋ : ℝ) / s - r| ≤ s⁻¹ := by
  have h₁ := Int.floor_le (s * r)
  have h₂ := Int.lt_floor_add_one (s * r)
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le]
    calc
      -s⁻¹ + r = (r * s - 1) / s := by field_simp [hs.ne']; ring
      _ ≤ (⌊s * r⌋ : ℝ) / s := (div_le_div_iff_of_pos_right hs).mpr (by linarith)
  · have h := (div_le_iff₀ hs).mpr (show (⌊s * r⌋ : ℝ) ≤ r * s by linarith)
    linarith [inv_nonneg.mpr hs.le]

/-- Each quantized coefficient is within two units in the last place.
The width condition includes the possible one-unit increase in magnitude
from rounding a negative coordinate downward. -/
theorem norm_decode_quantize_sub_le (w f : ℕ) (z : ℂ) (R : ℝ) (hz : ‖z‖ ≤ R)
    (hw : 2 * ((2 ^ f : ℝ) * R + 1) < 2 ^ w) :
    ‖(quantize w f z).decode f - z‖ ≤ 2 * (2 ^ f : ℝ)⁻¹ := by
  let s : ℝ := 2 ^ f
  have hs : 0 < s := by positivity
  have hfit (r : ℝ) (hr : |r| ≤ R) : 2 * |⌊s * r⌋| < (2 : ℤ) ^ w := by
    have hb : |(⌊s * r⌋ : ℝ)| ≤ s * R + 1 := (abs_floor_le_abs_add_one (s * r)).trans (by
      rw [abs_mul, abs_of_pos hs]
      exact add_le_add (mul_le_mul_of_nonneg_left hr hs.le) le_rfl)
    have hb' : (2 : ℝ) * |(⌊s * r⌋ : ℝ)| < 2 ^ w :=
      (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_lt hw
    exact_mod_cast hb'
  have hreal := hfit z.re ((Complex.abs_re_le_norm z).trans hz)
  have himag := hfit z.im ((Complex.abs_im_le_norm z).trans hz)
  rw [decode, quantize]
  change ‖(⟨(BitVec.ofInt w ⌊s * z.re⌋).toInt,
    (BitVec.ofInt w ⌊s * z.im⌋).toInt⟩ : GaussianInt) / (2 : ℂ) ^ f - z‖ ≤ _
  rw [toInt_ofInt_of_abs_lt hreal, toInt_ofInt_of_abs_lt himag]
  have hscale : (2 : ℂ) ^ f = (s : ℂ) := by simp [s]
  rw [hscale]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im,
    GaussianInt.re_toComplex, GaussianInt.im_toComplex, two_mul]
  exact add_le_add (abs_scaled_floor_sub_le s z.re hs) (abs_scaled_floor_sub_le s z.im hs)

end ComplexWord
end MPUCircuit
