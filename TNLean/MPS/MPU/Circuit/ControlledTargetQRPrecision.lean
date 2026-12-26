/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Precision for adaptive pivoted QR

Logarithms of bounds for the per-step amplification and rounding cost
give a common word precision for every column.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

namespace MPUCircuit

/-- Input accuracy required to leave (p) bits of accuracy after the sweep. -/
def qrInputBits (q p : ℕ) : ℕ :=
  q * q * ((2 + 24 * q).log2 + 1) + ((16 * q).log2 + 1) + p

/-- Fractional word precision for the full sweep, including the cost of
the rounding performed within a column. -/
def qrFractionBits (q p : ℕ) : ℕ :=
  qrInputBits q p + ((q * (2 + 64 * q)).log2 + 1)

/-- The pivot threshold for lower gain one half admits common dyadic
precision for every column, with (p) bits of final operator accuracy. -/
theorem qrPrecision_correct (q p f w : ℕ) (hq : 0 < q)
    (hf : qrFractionBits q p ≤ f) (hw : 2 * f + 5 < w) :
    let s : ℝ := (1 / 2) / (2 * Real.sqrt (q : ℝ))
    let C : ℝ := 2 + 6 / s
    let u : ℝ := (2 ^ qrInputBits q p : ℝ)⁻¹
    q ≤ 2 ^ w ∧
    (2 ^ f : ℝ)⁻¹ ≤ s / 4 ∧
    (q : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) ≤ u ∧
    C ^ (q * q) * u ≤ min (s / 4) (min (1 / 2) (2 ^ p : ℝ)⁻¹) := by
  intro s C u
  let L := (2 + 24 * q).log2 + 1
  let P := (16 * q).log2 + 1
  let R := (q * (2 + 64 * q)).log2 + 1
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsqrt : Real.sqrt (q : ℝ) ≤ q := by
    calc
      _ ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hq₁ (by decide))
      _ = _ := Real.sqrt_sq hq₀.le
  have hroot := Real.sqrt_pos.mpr hq₀
  have hs : s = (4 * Real.sqrt (q : ℝ))⁻¹ := by dsimp [s]; ring
  have hs' : s / 4 = (16 * Real.sqrt (q : ℝ))⁻¹ := by rw [hs]; ring
  have hPL : 16 * q ≤ 2 ^ P := (Nat.lt_log2_self (n := 16 * q)).le
  have hP : (16 : ℝ) * q ≤ 2 ^ P := by exact_mod_cast hPL
  have hPpow : (0 : ℝ) < 2 ^ P := by positivity
  have hPsmall : (2 ^ P : ℝ)⁻¹ ≤ s / 4 := by
    rw [hs']
    apply inv_anti₀ (by positivity)
    linarith
  have hPsmall' : (2 ^ P : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    apply inv_anti₀ (by norm_num)
    linarith
  have hPf : P ≤ f := by dsimp [P, qrFractionBits, qrInputBits] at *; omega
  have hindex : q ≤ 2 ^ w := calc
    q ≤ 16 * q := by omega
    _ ≤ 2 ^ P := hPL
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hscale : (2 ^ f : ℝ)⁻¹ ≤ s / 4 :=
    (inv_anti₀ hPpow (pow_le_pow_right₀ (by norm_num) hPf)).trans hPsmall
  have hround : (q : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) ≤ u := by
    have hb : (q : ℝ) * (2 + 64 * (q : ℝ)) ≤ 2 ^ R := by
      exact_mod_cast (Nat.lt_log2_self (n := q * (2 + 64 * q))).le
    have hdiv : 16 / s = 64 * Real.sqrt (q : ℝ) := by rw [hs, div_inv_eq_mul]; ring
    have hR : qrInputBits q p + R ≤ f := hf
    calc
      _ ≤ (2 ^ R : ℝ) * (2 ^ f : ℝ)⁻¹ := by
        rw [← mul_assoc, hdiv]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (by linarith) hq₀.le).trans hb) (by positivity)
      _ ≤ (2 ^ R : ℝ) * (2 ^ (qrInputBits q p + R) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num) hR)) (by positivity)
      _ = u := by
        dsimp only [u]
        rw [pow_add (2 : ℝ) (qrInputBits q p) R]
        field_simp
  have hC : C ≤ (2 : ℝ) ^ L := by
    have hb : (2 : ℝ) + 24 * q ≤ (2 : ℝ) ^ L := by
      exact_mod_cast (Nat.lt_log2_self (n := 2 + 24 * q)).le
    have hdiv : 6 / s = 24 * Real.sqrt (q : ℝ) := by rw [hs, div_inv_eq_mul]; ring
    exact (show C ≤ (2 : ℝ) + 24 * q by dsimp [C]; rw [hdiv]; linarith).trans hb
  have hC₀ : 0 ≤ C := by dsimp [C]; rw [hs]; positivity
  have he : C ^ (q * q) * u ≤ (2 ^ P : ℝ)⁻¹ * (2 ^ p : ℝ)⁻¹ := by
    calc
      _ ≤ ((2 : ℝ) ^ L) ^ (q * q) * u :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₀ hC _) (by positivity)
      _ = _ := by
        rw [← pow_mul, Nat.mul_comm L]
        dsimp only [u]
        rw [show qrInputBits q p = q * q * L + P + p by rfl,
          pow_add (2 : ℝ) (q * q * L + P) p, pow_add (2 : ℝ) (q * q * L) P]
        field_simp
  have hp : (2 ^ p : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hleP : (2 ^ P : ℝ)⁻¹ * (2 ^ p : ℝ)⁻¹ ≤ (2 ^ P : ℝ)⁻¹ :=
    mul_le_of_le_one_right (by positivity) hp
  have hleP' : (2 ^ P : ℝ)⁻¹ * (2 ^ p : ℝ)⁻¹ ≤ (2 ^ p : ℝ)⁻¹ :=
    mul_le_of_le_one_left (by positivity) (hPsmall'.trans (by norm_num))
  exact ⟨hindex, hscale, hround,
    he.trans (le_min (hleP.trans hPsmall) (le_min (hleP.trans hPsmall') hleP'))⟩

end MPUCircuit
