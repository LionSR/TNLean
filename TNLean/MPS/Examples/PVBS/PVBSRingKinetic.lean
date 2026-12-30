/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingNumber
public import TNLean.Algebra.FilledMomenta
import TNLean.MPS.Examples.PVBS.PVBSPeriodicDispersion

/-!
# Finite-size cost of filling the PVBS ring

Subtracting `k` times the bulk gap leaves a nonnegative kinetic energy.
The second moment of the occupied momenta gives sharp asymptotics with
a uniform relative error. In particular the correction has order
`k³/N²` for `2 ≤ k ≤ N` at criticality, regardless of the hopping phase.
-/

@[expose] public section

noncomputable section

open Real

namespace MPSTensor

variable {N k : ℕ}

/-- Finite-size excess above `k` times the bottom of the infinite band. -/
def pvbsRingKinetic (q : ℂ) (N k : ℕ) : ℝ :=
  pvbsRingSectorEnergy q N k - k * ((‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2))

/-- Exact centred-band decomposition at every filling. -/
theorem pvbsRingKinetic_eq_sum (q : ℂ) (hN : 2 ≤ N) (k : ℕ) :
    pvbsRingKinetic q N k = 2 * ‖q‖ / (1 + ‖q‖ ^ 2) *
      ∑ j ∈ Finset.range k, (1 - cos (filledMomentum (q ^ N).arg k j / N)) := by
  rw [pvbsRingKinetic, pvbsRingSectorEnergy, pvbsBulkGap_eq_one_sub, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sum_cos_filledMomentum _ _ hN]
  ring

/-- Two-sided bounds at all particle densities. The comparison
constant remains positive even in the fully occupied sector. -/
theorem pvbsRingKinetic_bounds (q : ℂ) (hN : 2 ≤ N) (hk : k ≤ N) :
    let K := 2 * ‖q‖ / (1 + ‖q‖ ^ 2) * filledKinetic (q ^ N).arg k
    4 / π ^ 2 * K ≤ (N : ℝ) ^ 2 * pvbsRingKinetic q N k ∧
      (N : ℝ) ^ 2 * pvbsRingKinetic q N k ≤ K := by
  have hn : 0 < N := by omega
  have hv : 0 ≤ 2 * ‖q‖ / (1 + ‖q‖ ^ 2) := by positivity
  have ha := Complex.abs_arg_le_pi (q ^ N)
  have hl := filledKinetic_lower ha hk hn
  have hu := (filledKinetic_error ha k (Nat.cast_pos.mpr hn)).1
  dsimp only
  rw [pvbsRingKinetic_eq_sum q hN, mul_left_comm (4 / π ^ 2), mul_left_comm ((N : ℝ) ^ 2)]
  exact ⟨mul_le_mul_of_nonneg_left hl hv, mul_le_mul_of_nonneg_left (sub_nonneg.mp hu) hv⟩

/-- Relative error of the quadratic approximation, of order `(k/N)²`
uniformly in the phase and modulus. -/
theorem pvbsRingKinetic_error (q : ℂ) (hN : 2 ≤ N) (k : ℕ) :
    let K := 2 * ‖q‖ / (1 + ‖q‖ ^ 2) * filledKinetic (q ^ N).arg k
    0 ≤ K - (N : ℝ) ^ 2 * pvbsRingKinetic q N k ∧
      K - (N : ℝ) ^ 2 * pvbsRingKinetic q N k ≤ (k * π / N) ^ 2 / 12 * K := by
  have hn : 0 < N := by omega
  have hv : 0 ≤ 2 * ‖q‖ / (1 + ‖q‖ ^ 2) := by positivity
  obtain ⟨hl, hu⟩ := filledKinetic_error (Complex.abs_arg_le_pi (q ^ N)) k (Nat.cast_pos.mpr hn)
  dsimp only
  rw [pvbsRingKinetic_eq_sum q hN, mul_left_comm ((N : ℝ) ^ 2), ← mul_sub,
    mul_left_comm (_ / 12)]
  exact ⟨mul_nonneg hv hl, mul_le_mul_of_nonneg_left hu hv⟩

private theorem kinetic_moment_bounds {a : ℝ} (ha : |a| ≤ π) (hk : 1 ≤ k) :
    |filledKinetic a k - (k : ℝ) ^ 3 * (π ^ 2 / 6)| ≤ k * (π ^ 2 / 3) ∧
    filledKinetic a k ≤ (k : ℝ) ^ 3 * (π ^ 2 / 2) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at h
  have hk₃ := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ (k : ℝ) ^ 3 from
    le_self_pow₀ hk' (by decide : 3 ≠ 0)) (sq_nonneg π)
  rw [filledKinetic, abs_le]
  constructor
  · constructor <;> linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k),
      mul_nonneg (Nat.cast_nonneg k) (sq_nonneg a), mul_nonneg (Nat.cast_nonneg k) (sq_nonneg π)]
  · linarith only [hk₃, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)]

/-- Explicit uniform error for the cubic law. It vanishes whenever the
particle number diverges and its density tends to zero. -/
theorem pvbsRingKinetic_cubic_error (q : ℂ) (hN : 2 ≤ N) (hk : 1 ≤ k) :
    let v := 2 * ‖q‖ / (1 + ‖q‖ ^ 2)
    |(N : ℝ) ^ 2 * pvbsRingKinetic q N k / (k : ℝ) ^ 3 - v * (π ^ 2 / 6)| ≤
      v * ((π ^ 2 / 3) / (k : ℝ) ^ 2 + (k / (N : ℝ)) ^ 2 * (π ^ 4 / 24)) := by
  have hk' : (0 : ℝ) < k := by positivity
  let v := 2 * ‖q‖ / (1 + ‖q‖ ^ 2)
  have hv : 0 ≤ v := by unfold v; positivity
  obtain ⟨h₁, h₂⟩ := kinetic_moment_bounds (Complex.abs_arg_le_pi (q ^ N)) hk
  obtain ⟨hl, hu⟩ := pvbsRingKinetic_error q hN k
  let K := v * filledKinetic (q ^ N).arg k
  let E := (N : ℝ) ^ 2 * pvbsRingKinetic q N k
  have he : |E - K| ≤ (k * π / N) ^ 2 / 12 * (v * ((k : ℝ) ^ 3 * (π ^ 2 / 2))) := by
    rw [abs_sub_comm, abs_of_nonneg hl]
    exact hu.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hv) (by positivity))
  have hK : |K - v * ((k : ℝ) ^ 3 * (π ^ 2 / 6))| ≤ v * (k * (π ^ 2 / 3)) := by
    unfold K
    rw [← mul_sub, abs_mul, abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_left h₁ hv
  dsimp only
  rw [div_sub' (by positivity : (k : ℝ) ^ 3 ≠ 0), abs_div,
    abs_of_pos (by positivity : 0 < (k : ℝ) ^ 3),
    div_le_iff₀ (by positivity)]
  calc
    _ = |E - v * ((k : ℝ) ^ 3 * (π ^ 2 / 6))| := by unfold E v; congr 1; ring
    _ ≤ _ := (abs_sub_le E K _).trans ((add_le_add he hK).trans_eq (by
      unfold v
      field_simp
      ring))

end MPSTensor
