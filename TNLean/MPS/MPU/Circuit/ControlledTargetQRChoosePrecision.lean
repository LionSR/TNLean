/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Circuit.ControlledTargetQRProduct
public import TNLean.MPS.MPU.Circuit.ControlledTargetQRPrecision
public import TNLean.MPS.MPU.Circuit.ControlledTargetChoiPrecision

/-!
# Choosing a common precision for controlled QR

The input approximation and the individual rotation errors are assigned
dyadic tolerances whose contributions sum to the requested accuracy.

Source: Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

namespace MPUCircuit

/-- The accuracy needed from each computed elimination stage when the
whole target is required to have error at most `2⁻ᵏ`. -/
def qrStagePrecision (q k : ℕ) : ℕ := k + 12 + 4 * (q + 1)

/-- The input accuracy covers both the amplification in the triangular
factor and the common word precision needed for elimination. -/
def qrChoiPrecision (q k : ℕ) : ℕ :=
  max (qrFractionBits q (qrStagePrecision q k) + 6) (k + 3 + (4 * q + 2) * (q + 1))

private theorem inv_two_pow_le_of_le {m n : ℕ} (h : m ≤ n) :
    (2 ^ n : ℝ)⁻¹ ≤ (2 ^ m : ℝ)⁻¹ :=
  inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) h)

private theorem mul_inv_two_pow_add (m n : ℕ) :
    (2 : ℝ) ^ m * (2 ^ (m + n) : ℝ)⁻¹ = (2 ^ n : ℝ)⁻¹ := by
  rw [pow_add]
  field_simp

/-- The prescribed exponents make both error terms at most half the
requested error. The same scale is used in the Choi contraction, the
sweep and the angle circuits. -/
theorem qrSynthesis_precision (N D q k : ℕ) (hq : 0 < q) :
    let P := qrChoiPrecision q k
    let r := qrStagePrecision q k
    let f := choiFractionBits N D q P
    let w := choiWordWidth N D q P
    let p := f - 6
    let s : ℝ := (1 / 2) / (2 * Real.sqrt (q : ℝ))
    let δ : ℝ := (2 ^ P : ℝ)⁻¹
    let u : ℝ := (2 ^ qrInputBits q r : ℝ)⁻¹
    let E : ℝ := (2 + 6 / s) ^ (q * q) * u
    p + 6 = f ∧ 2 * f + 5 < w ∧ q ≤ 2 ^ w ∧
    0 ≤ δ ∧ δ ≤ 1 / 2 ∧ 0 ≤ u ∧
    (2 ^ f : ℝ)⁻¹ ≤ s / 4 ∧
    (q : ℝ) * ((2 + 16 / s) * (2 ^ f : ℝ)⁻¹) ≤ u ∧
    E ≤ min (s / 4) (1 / 2) ∧
    δ + (q : ℝ) * (2 + 4 * (q : ℝ)) ^ q * (3 * δ) +
        ((2 * q * q + 1 : ℕ) : ℝ) * qrStageErrorBound p s (1 / 2) E ≤ (2 ^ k : ℝ)⁻¹ := by
  intro P r f w p s δ u E
  have hPf : P ≤ f := by dsimp [f, choiFractionBits]; omega
  have hqr : qrFractionBits q r + 6 ≤ f := (le_max_left _ _ : qrFractionBits q r + 6 ≤ P).trans hPf
  have hp : p + 6 = f := Nat.sub_add_cancel (by omega)
  have hrp : r ≤ p := by
    have hr : r ≤ qrFractionBits q r := by dsimp [qrFractionBits, qrInputBits]; omega
    dsimp [p]
    omega
  have hw : 2 * f + 5 < w := by dsimp [w, choiWordWidth]; omega
  obtain ⟨hidx, hprec, hround, hE⟩ := qrPrecision_correct q r f w hq (by omega) hw
  have hE₀ : 0 ≤ E := by dsimp [E, u, s]; positivity
  have hE_bound : E ≤ (2 ^ r : ℝ)⁻¹ :=
    (hE.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hp_bound : (1 / 2 : ℝ) ^ p ≤ (2 ^ r : ℝ)⁻¹ := by
    rw [one_div, inv_pow]
    exact inv_two_pow_le_of_le hrp
  have hS_bound : (2 ^ (p + 6) : ℝ)⁻¹ ≤ (2 ^ r : ℝ)⁻¹ :=
    inv_two_pow_le_of_le (by omega)
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsqrt : Real.sqrt (q : ℝ) ≤ q := by
    calc
      _ ≤ Real.sqrt ((q : ℝ) ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hq₁ (by decide))
      _ = _ := Real.sqrt_sq hq₀.le
  have hroot := Real.sqrt_pos.mpr hq₀
  have hs : s = (4 * Real.sqrt (q : ℝ))⁻¹ := by dsimp [s]; ring
  have hs₀ : 0 < s := by rw [hs]; positivity
  have hi : 1 / (s / 2) ≤ 8 * (q : ℝ) := by
    rw [hs]
    calc
      _ = 8 * Real.sqrt (q : ℝ) := by field_simp; ring
      _ ≤ _ := by gcongr
  have hii : 4 / (s / 2) ^ 2 ≤ 256 * (q : ℝ) ^ 2 := by
    have he : 4 / (s / 2) ^ 2 = 4 * (1 / (s / 2)) ^ 2 := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [he]
    calc
      _ ≤ 4 * (8 * (q : ℝ)) ^ 2 := by gcongr
      _ = _ := by ring
  have his : 4 / s ≤ 16 * (q : ℝ) := by
    rw [hs, div_inv_eq_mul]
    linarith only [hsqrt]
  have hstage : qrStageErrorBound p s (1 / 2) E ≤ 600 * ((q : ℝ) + 1) ^ 2 * (2 ^ r : ℝ)⁻¹ := by
    unfold qrStageErrorBound
    rw [show 4 * E / s = (4 / s) * E by ring, show 2 * E / (1 / 2 : ℝ) = 4 * E by ring]
    have h₁ := mul_le_mul_of_nonneg_left hp_bound (by norm_num : (0 : ℝ) ≤ 4)
    have h₂ : 2 * ((1 / (s / 2) + 4 / (s / 2) ^ 2) * (2 ^ (p + 6) : ℝ)⁻¹) ≤
        2 * ((8 * (q : ℝ) + 256 * (q : ℝ) ^ 2) * (2 ^ r : ℝ)⁻¹) := by gcongr
    have h₃ : (4 / s) * E ≤ (16 * (q : ℝ)) * (2 ^ r : ℝ)⁻¹ := by gcongr
    have h₄ := mul_le_mul_of_nonneg_left hE_bound (by norm_num : (0 : ℝ) ≤ 4)
    have hf : 4 + 2 * (8 * (q : ℝ) + 256 * (q : ℝ) ^ 2) + 16 * (q : ℝ) + (1 + 4) ≤
        600 * ((q : ℝ) + 1) ^ 2 := by linarith only [hq₀, sq_nonneg (q : ℝ)]
    have h := mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (2 ^ r : ℝ)⁻¹)
    linarith only [h₁, h₂, h₃, h₄, h]
  have hcount : ((2 * q * q + 1 : ℕ) : ℝ) ≤ 3 * ((q : ℝ) + 1) ^ 2 := by
    push_cast
    linarith only [hq₀, sq_nonneg (q : ℝ)]
  have hstage_total :
      ((2 * q * q + 1 : ℕ) : ℝ) * qrStageErrorBound p s (1 / 2) E ≤ (2 ^ (k + 1) : ℝ)⁻¹ := by
    have hqpow : ((q : ℝ) + 1) ≤ 2 ^ (q + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := q + 1)).le
    calc
      _ ≤ (3 * ((q : ℝ) + 1) ^ 2) * (600 * ((q : ℝ) + 1) ^ 2 * (2 ^ r : ℝ)⁻¹) := by
        exact mul_le_mul hcount hstage (by unfold qrStageErrorBound; positivity) (by positivity)
      _ = 1800 * ((q : ℝ) + 1) ^ 4 * (2 ^ r : ℝ)⁻¹ := by ring
      _ ≤ (2 : ℝ) ^ 11 * ((2 : ℝ) ^ (q + 1)) ^ 4 * (2 ^ r : ℝ)⁻¹ := by
        gcongr
        norm_num
      _ = (2 : ℝ) ^ (11 + (q + 1) * 4) * (2 ^ r : ℝ)⁻¹ := by rw [← pow_mul, ← pow_add]
      _ = _ := by
        have hr : r = (11 + (q + 1) * 4) + (k + 1) := by dsimp [r, qrStagePrecision]; omega
        rw [hr, mul_inv_two_pow_add]
  let M : ℝ := 2 + 4 * (q : ℝ)
  let m := (4 * q + 2) * (q + 1)
  have hm : k + 3 + m ≤ P := le_max_right _ _
  have hδ₁ : δ ≤ 1 / 2 := by
    simpa using inv_two_pow_le_of_le (show 1 ≤ P by omega)
  have hM : 1 ≤ M := by dsimp [M]; linarith only [hq₀]
  have hMp : M ≤ (2 : ℝ) ^ (4 * q + 2) := by
    have h := (Nat.lt_two_pow_self (n := 4 * q + 2)).le
    dsimp [M]
    exact_mod_cast (show 2 + 4 * q ≤ 2 ^ (4 * q + 2) by omega)
  have hnorm_total : δ + (q : ℝ) * M ^ q * (3 * δ) ≤ (2 ^ (k + 1) : ℝ)⁻¹ := by
    have hb : (q : ℝ) * M ^ q ≤ M ^ (q + 1) := by
      rw [pow_succ, mul_comm (M ^ q)]
      gcongr
      dsimp [M]
      linarith only [hq₀]
    have hMpow : 1 ≤ M ^ (q + 1) := one_le_pow₀ hM
    calc
      _ = (1 + 3 * ((q : ℝ) * M ^ q)) * δ := by ring
      _ ≤ 4 * M ^ (q + 1) * δ := by
        exact mul_le_mul_of_nonneg_right (by linarith only [hb, hMpow]) (by positivity)
      _ ≤ (2 : ℝ) ^ 2 * ((2 : ℝ) ^ (4 * q + 2)) ^ (q + 1) * δ := by
        norm_num
        gcongr
      _ = (2 : ℝ) ^ (2 + m) * δ := by rw [← pow_mul, ← pow_add]
      _ ≤ (2 : ℝ) ^ (2 + m) * (2 ^ ((2 + m) + (k + 1)) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_two_pow_le_of_le (by omega)) (by positivity)
      _ = _ := mul_inv_two_pow_add _ _
  have hsum : (2 ^ (k + 1) : ℝ)⁻¹ + (2 ^ (k + 1) : ℝ)⁻¹ = (2 ^ k : ℝ)⁻¹ := by
    rw [pow_succ]
    field_simp
    ring
  exact ⟨hp, hw, hidx, by positivity, hδ₁, by positivity, hprec, hround,
    hE.trans (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))),
    (add_le_add hnorm_total hstage_total).trans_eq hsum⟩

end MPUCircuit
