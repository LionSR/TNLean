/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetChoiCoefficients
import TNLean.MPS.MPU.Circuit.ControlledTargetContraction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Precision for the Choi contraction

The precision is chosen for a dyadic target error and includes the
possible Choi normalization factor. The word width leaves room both
for the integer dot products and for the final rescaling. The same
contractive representation gives the estimate for all selected blocks.

This is the precision selection in Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MPUCircuit

/-- Fractional digits sufficient to obtain operator-norm error `2⁻ᵖ` in a
`q`-dimensional target block of an `N`-site operator with bond bound `D`. -/
def choiFractionBits (N D q p : ℕ) : ℕ :=
  (N + 1) / 2 + p + (16 * (N + 1) * (D + 1) * (q + 1)).log2 + 1

/-- Width sufficient for the two-scale products in the contraction and
for multiplication by the Choi normalization factor. -/
def choiWordWidth (N D q p : ℕ) : ℕ :=
  2 * choiFractionBits N D q p + (N + 1) / 2 + D.log2 + 7

/-- At the prescribed precision, all word-width and smallness conditions for
Choi contraction and rescaling hold, and their operator-norm error is at most
`2⁻ᵖ`. The proof uses the ceiling of `N/2` for a chain of either parity. -/
theorem choiPrecision_correct (N D q p : ℕ) (hD : 1 ≤ D) (hq : 1 ≤ q) :
    let f := choiFractionBits N D q p
    let w := choiWordWidth N D q p
    let κ := 2 * (2 ^ f : ℝ)⁻¹
    let E := ((D : ℝ) + Real.sqrt D) * κ * N * Real.exp 1
    1 ≤ f ∧
      2 * ((2 ^ f : ℝ) + 1) < 2 ^ w ∧
      (2 : ℤ) ^ (2 * f + 4) * D < 2 ^ w ∧
      2 * f + (N + 1) / 2 + 2 < w ∧
      N * ((D : ℝ) * κ) ≤ 1 ∧ E ≤ 1 ∧
      (q : ℝ) * (choiScale N * E + 3 * (2 ^ f : ℝ)⁻¹) ≤ (2 ^ p : ℝ)⁻¹ := by
  intro f w κ E
  let h := (N + 1) / 2
  let P := 16 * (N + 1) * (D + 1) * (q + 1)
  let S : ℝ := 2 ^ f
  let t : ℝ := ((D : ℝ) + Real.sqrt D) * 2 * N * Real.exp 1
  have hS : 0 < S := by positivity
  have hS₁ : 1 ≤ S := one_le_pow₀ (by norm_num)
  have hκ : 0 ≤ κ := by positivity
  have hE : 0 ≤ E := by positivity
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hDpow : (D : ℤ) < 2 ^ (D.log2 + 1) := by exact_mod_cast Nat.lt_log2_self (n := D)
  have hwidth : (2 : ℤ) ^ (2 * f + 4) * D < 2 ^ w := by
    calc
      _ < (2 : ℤ) ^ (2 * f + 4) * 2 ^ (D.log2 + 1) :=
        mul_lt_mul_of_pos_left hDpow (by positivity)
      _ = (2 : ℤ) ^ (2 * f + 4 + (D.log2 + 1)) := by rw [← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by dsimp [w, choiWordWidth, f]; omega)
  have hletter : 2 * (S + 1) < (2 : ℝ) ^ w := by
    have hw' : (2 : ℝ) ^ (2 * f + 4) * D < 2 ^ w := by exact_mod_cast hwidth
    refine (show 2 * (S + 1) ≤ (2 : ℝ) ^ (2 * f + 4) * D from ?_).trans_lt hw'
    rw [show 2 * f + 4 = f * 2 + 4 by omega, pow_add, pow_mul]
    rw [show (2 : ℝ) ^ 4 = 16 by norm_num]
    change 2 * (S + 1) ≤ S ^ 2 * 16 * D
    have he := mul_le_mul_of_nonneg_left hD' (show 0 ≤ S ^ 2 * 16 by positivity)
    linarith [sq_nonneg (S - 1)]
  have hlog : (P : ℝ) ≤ 2 ^ (P.log2 + 1) := by exact_mod_cast (Nat.lt_log2_self (n := P)).le
  have hSf : (2 : ℝ) ^ h * P * 2 ^ p ≤ S := by
    calc
      _ ≤ (2 : ℝ) ^ h * 2 ^ (P.log2 + 1) * 2 ^ p := by gcongr
      _ = S := by
        simp only [← pow_add]
        congr 1
        dsimp [S, f, choiFractionBits, h, P]
        omega
  have hsqrt : Real.sqrt D ≤ (D : ℝ) := by
    calc
      _ ≤ Real.sqrt ((D : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ((D : ℝ) - 1)])
      _ = _ := Real.sqrt_sq (Nat.cast_nonneg D)
  have ht : t ≤ 12 * (D : ℝ) * N := by
    calc
      _ ≤ ((D : ℝ) + D) * 2 * N * 3 := by
        dsimp only [t]
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (add_le_add le_rfl hsqrt) (by norm_num)) (Nat.cast_nonneg N))
          Real.exp_one_lt_three.le (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
  have hEeq : E = t / S := by simp only [E, t, κ, S, div_eq_mul_inv]; ring
  have hP : (q : ℝ) * (12 * (D : ℝ) * N + 3) ≤ P := by
    have he : 12 * (D : ℝ) * N + 3 ≤ 16 * ((N : ℝ) + 1) * ((D : ℝ) + 1) := by
      linarith [mul_nonneg (Nat.cast_nonneg D : (0 : ℝ) ≤ D) (Nat.cast_nonneg N)]
    push_cast [P]
    calc
      _ ≤ ((q : ℝ) + 1) * (16 * ((N : ℝ) + 1) * ((D : ℝ) + 1)) := by gcongr; linarith
      _ = _ := by ring
  have hfinal : (q : ℝ) * (choiScale N * E + 3 * S⁻¹) ≤ (2 ^ p : ℝ)⁻¹ := by
    have hC : choiScale N ≤ (2 : ℝ) ^ h := choiScale_le N
    have hh : 1 ≤ (2 : ℝ) ^ h := one_le_pow₀ (by norm_num)
    have hp : (0 : ℝ) < 2 ^ p := by positivity
    calc
      _ = (q : ℝ) * (choiScale N * t + 3) / S := by
        rw [hEeq]
        ring
      _ ≤ (2 : ℝ) ^ h * P / S := by
        apply (div_le_div_iff_of_pos_right hS).mpr
        calc
          _ ≤ (q : ℝ) * ((2 : ℝ) ^ h * (12 * (D : ℝ) * N) + (2 : ℝ) ^ h * 3) := by
            gcongr
            · exact le_mul_of_one_le_left (by norm_num) hh
          _ = (2 : ℝ) ^ h * ((q : ℝ) * (12 * (D : ℝ) * N + 3)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ _ := (div_le_iff₀ hS).mpr (by
        rw [show (2 ^ p : ℝ)⁻¹ * S = S / 2 ^ p by rw [div_eq_mul_inv, mul_comm],
          le_div_iff₀ hp]
        exact hSf)
  have hE₁ : E ≤ 1 := by
    calc
      E ≤ (q : ℝ) * (choiScale N * E + 3 * S⁻¹) := by
        have he := le_mul_of_one_le_left hE (one_le_choiScale N)
        have hR : 0 ≤ choiScale N * E + 3 * S⁻¹ :=
          add_nonneg (mul_nonneg (choiScale_pos N).le hE) (by positivity)
        exact (he.trans (le_add_of_nonneg_right (by positivity))).trans
          (le_mul_of_one_le_left hR hq')
      _ ≤ (2 ^ p : ℝ)⁻¹ := hfinal
      _ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hδN : N * ((D : ℝ) * κ) ≤ E := by
    have he := le_mul_of_one_le_right
      (show 0 ≤ ((D : ℝ) + Real.sqrt D) * κ * N by positivity) (Real.one_le_exp zero_le_one)
    have hb : (D : ℝ) ≤ (D : ℝ) + Real.sqrt D := le_add_of_nonneg_right (by positivity)
    calc
      _ = (D : ℝ) * κ * N := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hκ)
        (Nat.cast_nonneg N)).trans he
  exact ⟨by dsimp [f, choiFractionBits]; omega, hletter, hwidth,
    by dsimp [w, choiWordWidth, f]; omega, hδN.trans hE₁, hE₁, hfinal⟩

/-- The normalized contractive representation of a qubit operator yields a
fixed-width approximation to every selected block with dyadic error at most
`2⁻ᵖ`. The representation is chosen once for all blocks and precisions. -/
theorem exists_roundedOperatorBlocks {n D : ℕ}
    (U : Matrix (Fin (n + 1) → Fin 2) (Fin (n + 1) → Fin 2) ℂ)
    (hU : U ∈ unitaryGroup (Fin (n + 1) → Fin 2) ℂ)
    (A : OBCChainTensor 4 D (n + 1)) (hA : A.coeff = operatorCoefficientTensor U) :
    ∃ B : OBCChainTensor 4 D (n + 1),
      B.coeff = (choiScale (n + 1))⁻¹ • operatorCoefficientTensor U ∧
      (∀ k, B.bondDim k ≤ A.bondDim k) ∧ (∀ k j, ‖B.tensor k j‖ ≤ 1) ∧
      ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ]
        (a b : ρ → Fin (n + 1) → Fin 2), Function.Injective a → Function.Injective b →
        ∀ p : ℕ,
          let q := Fintype.card ρ
          let f := choiFractionBits (n + 1) D q p
          let w := choiWordWidth (n + 1) D q p
          ‖(Matrix.of fun i j ↦ (roundedOperatorBlock B a b w f i j).decode f) - U.submatrix a b‖ ≤
            (2 ^ p : ℝ)⁻¹ := by
  obtain ⟨B, hB, hbond, hletters⟩ :=
    exists_contractive_normalized_operator_coeff (by decide : 0 < 2) U hU A hA
  have hB' : B.coeff = (choiScale (n + 1))⁻¹ • operatorCoefficientTensor U := by
    simpa [choiScale] using hB
  have hD : 1 ≤ D := A.left_dim ▸ A.bondDim_le 0
  refine ⟨B, hB', hbond, hletters, ?_⟩
  intro ρ _ _ _ a b ha hb p q f w
  have hq : 1 ≤ q := Fintype.card_pos
  obtain ⟨hf, hletter, hwidth, hscale, hδN, hsmall, hfinal⟩ :=
    choiPrecision_correct (n + 1) D q p hD hq
  exact (norm_decode_roundedOperatorBlock_sub_le U (CStarRing.norm_of_mem_unitary hU).le B
    hletters hB' a b ha hb w f hf hletter hwidth hscale hδN hsmall).trans hfinal

end MPUCircuit
