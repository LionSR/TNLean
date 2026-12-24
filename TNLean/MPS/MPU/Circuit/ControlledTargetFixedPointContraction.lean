/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetDotProduct
public import Mathlib.Analysis.CStarAlgebra.Matrix
import TNLean.MPS.MPU.Circuit.ControlledTargetContraction
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Fixed-point evaluation of contractive matrix products

The dot products in a matrix–vector multiplication round once per
output coordinate. Entrywise quantization of contractive letter
matrices gives a small operator-norm perturbation. An inductive
bound keeps the intermediate vectors within the range of the words
and gives a linear error estimate for each prefix.

This is the quantized contraction of Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit.ComplexWord

/-- A word decoding to modulus at most two has both signed integer
coordinates bounded by twice the fixed-point scale. -/
theorem componentAbs_le_of_norm_decode {w f : ℕ} (a : ComplexWord w)
    (ha : ‖a.decode f‖ ≤ 2) : componentAbs a.toGaussian ≤ (2 : ℤ) ^ (f + 1) := by
  have hs : (0 : ℝ) < 2 ^ f := by positivity
  rw [decode, norm_div, norm_pow, Complex.norm_ofNat] at ha
  have h := (div_le_iff₀ hs).mp ha
  rw [componentAbs, max_le_iff]
  constructor
  · have hre := (Complex.abs_re_le_norm (a.toGaussian : ℂ)).trans h
    rw [← GaussianInt.intCast_re] at hre
    rw [pow_succ']; exact_mod_cast hre
  · have him := (Complex.abs_im_le_norm (a.toGaussian : ℂ)).trans h
    rw [← GaussianInt.intCast_im] at him
    rw [pow_succ']; exact_mod_cast him

/-- The arithmetic error in a fixed-width matrix–vector multiplication.
If all decoded input entries have modulus at most two, a word of width `w`
is sufficient whenever the displayed bound holds for the number of columns. -/
theorem norm_decode_matVec_sub_le {w f m d : ℕ} (A : Fin m → Fin d → ComplexWord w)
    (x : Fin d → ComplexWord w) (hA : ∀ i j, ‖(A i j).decode f‖ ≤ 2)
    (hx : ∀ j, ‖(x j).decode f‖ ≤ 2) (hw : (2 : ℤ) ^ (2 * f + 4) * d < 2 ^ w) :
    let y : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun i ↦ (matVec f A x i).decode f)
    let B : Matrix (Fin m) (Fin d) ℂ := fun i j ↦ (A i j).decode f
    let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun j ↦ (x j).decode f)
    ‖y - toEuclideanLin B v‖ ≤ Real.sqrt m * (2 * (2 ^ f : ℝ)⁻¹) := by
  intro y B v
  have hstep (i : Fin m) : ‖(y - toEuclideanLin B v) i‖ ≤ 2 * (2 ^ f : ℝ)⁻¹ := by
    let xs := List.ofFn fun j : Fin d ↦ (A i j, x j)
    have hb (p : ComplexWord w × ComplexWord w) (hp : p ∈ xs) :
        componentAbs p.1.toGaussian ≤ (2 : ℤ) ^ (f + 1) ∧
          componentAbs p.2.toGaussian ≤ (2 : ℤ) ^ (f + 1) := by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact ⟨componentAbs_le_of_norm_decode _ (hA i j), componentAbs_le_of_norm_decode _ (hx j)⟩
    have hw' : 4 * (xs.length : ℤ) * ((2 : ℤ) ^ (f + 1)) ^ 2 < 2 ^ w := by
      have he : 4 * (xs.length : ℤ) * ((2 : ℤ) ^ (f + 1)) ^ 2 = 2 ^ (2 * f + 4) * d := by
        simp only [xs, List.length_ofFn, pow_add]
        ring
      rwa [he]
    have h := norm_decode_dot_sub_le_of_bound f xs (2 ^ (f + 1)) (by positivity) hb hw'
    have he : (xs.map fun p ↦ p.1.decode f * p.2.decode f).sum = (toEuclideanLin B v) i := by
      simp only [xs, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [he] at h
    exact h
  have hs : 0 ≤ (2 * (2 ^ f : ℝ)⁻¹) := by positivity
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hs, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin m, (2 * (2 ^ f : ℝ)⁻¹) ^ 2 :=
      Finset.sum_le_sum (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hstep i) 2)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- The fixed-width contraction has a uniform error bound over all its
prefixes. The precision requirement keeps every decoded intermediate vector
within norm two, so the word-width estimate applies at the next multiplication. -/
theorem norm_decode_contract_sub_le {w f D : ℕ} {b : ℕ → ℕ} (hb : ∀ i, b i ≤ D)
    (A : ∀ k, Matrix (Fin (b (k + 1))) (Fin (b k)) ℂ)
    (B : ∀ k, Fin (b (k + 1)) → Fin (b k) → ComplexWord w)
    (u : Fin (b 0) → ComplexWord w) (x : ∀ k, EuclideanSpace ℂ (Fin (b k))) {δ : ℝ}
    (hδ : 0 ≤ δ) (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i j k, ‖(B i j k).decode f‖ ≤ 2)
    (hclose : ∀ i, ‖(Matrix.of fun j k ↦ (B i j k).decode f) - A i‖ ≤ δ)
    (hwidth : (2 : ℤ) ^ (2 * f + 4) * D < 2 ^ w)
    (h0 : WithLp.toLp 2 (fun j ↦ (u j).decode f) = x 0) (hx0 : ‖x 0‖ ≤ 1)
    (hx : ∀ i, x (i + 1) = toEuclideanLin (A i) (x i)) (N : ℕ) :
    let η := Real.sqrt D * (2 * (2 ^ f : ℝ)⁻¹)
    (δ + η) * N * (1 + δ) ^ N ≤ 1 →
    ∀ k ≤ N, ‖WithLp.toLp 2 (fun j ↦ (contract f B u k j).decode f) - x k‖ ≤
      (δ + η) * k * (1 + δ) ^ k := by
  intro η hprec
  let E (k : ℕ) : ℝ := (δ + η) * k * (1 + δ) ^ k
  let y (k : ℕ) : EuclideanSpace ℂ (Fin (b k)) :=
    WithLp.toLp 2 (fun j ↦ (contract f B u k j).decode f)
  have hη : 0 ≤ η := by positivity
  have hbase : 1 ≤ 1 + δ := by linarith
  have hE (k : ℕ) (hk : k ≤ N) : E k ≤ 1 := by
    refine le_trans ?_ hprec
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) (add_nonneg hδ hη))
      (pow_le_pow_right₀ hbase hk) (by positivity) (by positivity)
  have hxNorm (k : ℕ) : ‖x k‖ ≤ 1 := by
    induction k with
    | zero => exact hx0
    | succ k ih =>
      rw [hx k]
      exact (norm_toEuclideanLin_apply_le_of_norm_le_one (hA k) _).trans ih
  intro k hk
  change ‖y k - x k‖ ≤ E k
  induction k with
  | zero => simp [y, contract, h0, E]
  | succ k ih =>
    have hk' : k ≤ N := (Nat.le_succ k).trans hk
    have herr := ih hk'
    have hy : ‖y k‖ ≤ 2 := by
      calc
        ‖y k‖ = ‖(y k - x k) + x k‖ := by rw [sub_add_cancel]
        _ ≤ ‖y k - x k‖ + ‖x k‖ := norm_add_le _ _
        _ ≤ 2 := by linarith [herr.trans (hE k hk'), hxNorm k]
    have hw' : (2 : ℤ) ^ (2 * f + 4) * b k < 2 ^ w :=
      (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hb k)) (by positivity)).trans_lt hwidth
    have hd := norm_decode_matVec_sub_le (B k) (contract f B u k) (hB k)
      (fun j ↦ (PiLp.norm_apply_le (y k) j).trans hy) hw'
    have hround : ‖y (k + 1) - toEuclideanLin (fun j l ↦ (B k j l).decode f) (y k)‖ ≤ η :=
      hd.trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hb (k + 1)))) (by positivity))
    have htotal := norm_approximateContraction_step_le (A k) (fun j l ↦ (B k j l).decode f)
      (x k) (y k) (y (k + 1)) hδ (hA k) (hclose k) (hxNorm k) hround
    rw [hx k]
    refine htotal.trans ((add_le_add
      (mul_le_mul_of_nonneg_left herr (by positivity)) le_rfl).trans ?_)
    have hpow : 1 ≤ (1 + δ) ^ (k + 1) := one_le_pow₀ hbase
    calc
      (1 + δ) * E k + (δ + η) = (δ + η) * k * (1 + δ) ^ (k + 1) + (δ + η) := by
        simp only [E, pow_succ]
        ring
      _ ≤ (δ + η) * k * (1 + δ) ^ (k + 1) + (δ + η) * (1 + δ) ^ (k + 1) :=
        add_le_add le_rfl (le_mul_of_one_le_right (add_nonneg hδ hη) hpow)
      _ = E (k + 1) := by push_cast [E]; ring

/-- Rounding the contractive letter matrices to binary coefficients and then
contracting with word arithmetic gives an error linear in the chain length.
The two smallness conditions keep the perturbed factors and the intermediate
vectors bounded, respectively. -/
theorem norm_decode_contract_quantize_sub_le {w f D : ℕ} {b : ℕ → ℕ} (hb : ∀ i, b i ≤ D)
    (A : ∀ k, Matrix (Fin (b (k + 1))) (Fin (b k)) ℂ)
    (u : Fin (b 0) → ComplexWord w) (x : ∀ k, EuclideanSpace ℂ (Fin (b k)))
    (hA : ∀ i, ‖A i‖ ≤ 1) (hf : 1 ≤ f) (hcoeff : 2 * ((2 ^ f : ℝ) + 1) < 2 ^ w)
    (hwidth : (2 : ℤ) ^ (2 * f + 4) * D < 2 ^ w)
    (h0 : WithLp.toLp 2 (fun j ↦ (u j).decode f) = x 0) (hx0 : ‖x 0‖ ≤ 1)
    (hx : ∀ i, x (i + 1) = toEuclideanLin (A i) (x i)) (N : ℕ) :
    let κ := 2 * (2 ^ f : ℝ)⁻¹
    let B k i j := quantize w f (A k i j)
    N * ((D : ℝ) * κ) ≤ 1 → ((D : ℝ) + Real.sqrt D) * κ * N * Real.exp 1 ≤ 1 →
    ∀ k ≤ N, ‖WithLp.toLp 2 (fun j ↦ (contract f B u k j).decode f) - x k‖ ≤
      ((D : ℝ) + Real.sqrt D) * κ * k * Real.exp 1 := by
  intro κ B hδN hsmall
  let δ : ℝ := D * κ
  let η : ℝ := Real.sqrt D * κ
  have hκ : 0 ≤ κ := by positivity
  have hδ : 0 ≤ δ := by positivity
  have hη : 0 ≤ η := by positivity
  have hκ₁ : κ ≤ 1 := by
    change 2 * (2 ^ f : ℝ)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hf
  have hentry (k : ℕ) (i : Fin (b (k + 1))) (j : Fin (b k)) : ‖A k i j‖ ≤ 1 :=
    (norm_apply_le_l2_opNorm (A k) i j).trans (hA k)
  have harr (k : ℕ) (i : Fin (b (k + 1))) (j : Fin (b k)) :
      ‖(B k i j).decode f - A k i j‖ ≤ κ := by
    exact norm_decode_quantize_sub_le w f (A k i j) 1 (hentry k i j) (by simpa using hcoeff)
  have hB (k : ℕ) (i : Fin (b (k + 1))) (j : Fin (b k)) : ‖(B k i j).decode f‖ ≤ 2 := by
    calc
      _ = ‖((B k i j).decode f - A k i j) + A k i j‖ := by rw [sub_add_cancel]
      _ ≤ ‖(B k i j).decode f - A k i j‖ + ‖A k i j‖ := norm_add_le _ _
      _ ≤ 2 := by linarith [hentry k i j, (harr k i j).trans hκ₁]
  have hclose (k : ℕ) : ‖(Matrix.of fun i j ↦ (B k i j).decode f) - A k‖ ≤ δ := by
    let F : Matrix (Fin (b (k + 1))) (Fin (b k)) ℂ :=
      (Matrix.of fun i j ↦ (B k i j).decode f) - A k
    have hF : (open scoped Matrix.Norms.Elementwise in ‖F‖) ≤ κ :=
      (Matrix.norm_le_iff hκ).mpr (harr k)
    have hcard : Real.sqrt (Fintype.card (Fin (b (k + 1))) * Fintype.card (Fin (b k))) ≤ D := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg D)]
      apply Real.sqrt_le_sqrt
      simp only [Fintype.card_fin, pow_two]
      exact mul_le_mul (Nat.cast_le.mpr (hb _)) (Nat.cast_le.mpr (hb _))
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact (l2_opNorm_le_sqrt_card_mul_norm F).trans
      (mul_le_mul hcard hF (open scoped Matrix.Norms.Elementwise in norm_nonneg F)
        (Nat.cast_nonneg _))
  have hpow (k : ℕ) (hk : k ≤ N) : (1 + δ) ^ k ≤ Real.exp 1 := by
    calc
      _ ≤ Real.exp δ ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) k
      _ = Real.exp (k * δ) := (Real.exp_natCast_mul k δ).symm
      _ ≤ _ := Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hδ).trans hδN)
  have hb' (k : ℕ) (hk : k ≤ N) : (δ + η) * k * (1 + δ) ^ k ≤
      ((D : ℝ) + Real.sqrt D) * κ * k * Real.exp 1 := by
    have he : δ + η = ((D : ℝ) + Real.sqrt D) * κ := by
      dsimp [δ, η]
      ring
    rw [← he]
    exact mul_le_mul_of_nonneg_left (hpow k hk)
      (mul_nonneg (add_nonneg hδ hη) (Nat.cast_nonneg _))
  intro k hk
  exact (norm_decode_contract_sub_le hb A B u x hδ hA hB hclose hwidth h0 hx0 hx N
    ((hb' N le_rfl).trans hsmall) k hk).trans (hb' k hk)

end MPUCircuit.ComplexWord
