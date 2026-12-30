/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingField

/-!
# Gaps between consecutive addition thresholds

Inside an interior plateau of the magnetization, the full gap is
the smaller of the internal excitation gap and the distance to the
nearest threshold. If the residual twist is at most a quarter turn,
the second quantity always wins. At the centre this gives the largest
gap on the plateau.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody ManyBody.Fermion Finset Real
open scoped ComplexOrder

namespace MPSTensor

variable {N k : ℕ} {q : ℂ} {μ δ : ℝ}

/-- An interior sector uniquely minimizes the sector energies precisely
on the open interval about its centre of the indicated half-width. -/
theorem pvbsFieldCost_singleton_iff (hk : 0 < k) (hkN : k < N) :
    IsMinimumInterval (pvbsFieldCost q N μ) N k k ↔
      |μ - pvbsRingCentre q N k| < pvbsRingHalfWidth q N k := by
  have hN : 2 ≤ N := by omega
  rw [pvbsFieldCost_minimumInterval_iff hN le_rfl hkN.le, imp_iff_right hk, imp_iff_right hkN,
    (pvbsRingThreshold_pair q hN hk).1, (pvbsRingThreshold_pair q hN hk).2,
    and_iff_right (show ∀ i, k ≤ i → i < k → pvbsRingThreshold q N i = μ from
      fun i hi hi' ↦ (hi.not_gt hi').elim), abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private theorem sin_half_bounds (hN : 2 ≤ N) {b : ℝ} (hb : π / 2 ≤ b) (hb' : b ≤ π) :
    tan (π / N / 2) ≤ 2 * sin (b / N) := by
  have hN' : 0 < N := by omega
  have hu : b / N ≤ π / 2 := (div_le_div_of_nonneg_right hb' (by positivity)).trans
    (div_le_div_of_nonneg_left pi_pos.le (by positivity) (by exact_mod_cast hN))
  have hl : π / N / 2 ≤ b / N := by
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right hb (by positivity)
  have hx : 0 ≤ π / N / 2 := by positivity
  have hc : 1 / 2 ≤ cos (π / N / 2) := by
    rw [← cos_pi_div_three]
    apply cos_le_cos_of_nonneg_of_le_pi hx (by linarith [pi_pos])
    have hh := div_le_div_of_nonneg_left pi_pos.le (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ N by exact_mod_cast hN)
    linarith [pi_pos]
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π / 2) ≤ π / N / 2)
    hu hl
  have hs' := sin_nonneg_of_nonneg_of_le_pi (hx.trans hl) (by linarith [pi_pos])
  rw [tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
  nlinarith

/-- Up to a quarter turn of residual twist, the internal excitation
cannot be cheaper than the half-width of the field interval. -/
theorem pvbsRingHalfWidth_le_spacing (hk : 0 < k) (hkN : k < N)
    (ha : |(q ^ N).arg| ≤ π / 2) :
    pvbsRingHalfWidth q N k ≤ pvbsRingSpacing q N k (π - |(q ^ N).arg|) := by
  have hN : 2 ≤ N := by omega
  have hs : 0 ≤ sin (k * (π / N)) := by
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkN.le) pi_pos.le
  have ht : 0 ≤ tan (π / N / 2) := (tan_pos_of_pos_of_lt_pi_div_two (by positivity)
    (by linarith [div_lt_self pi_pos (show (1 : ℝ) < N by exact_mod_cast hN)])).le
  have hh : pvbsEffectiveHopping q N ≤ 2 * ‖q‖ / (1 + ‖q‖ ^ 2) :=
    mul_le_of_le_one_right (by positivity) (cos_le_one _)
  have h := sin_half_bounds hN (b := π - |(q ^ N).arg|) (by linarith)
    (sub_le_self _ (abs_nonneg _))
  unfold pvbsRingHalfWidth pvbsRingSpacing
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hs) ht).trans ?_
  convert mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2 * ‖q‖ / (1 + ‖q‖ ^ 2) * sin (k * (π / N)) by positivity) using 1
  ring

variable [NeZero N]

/-- Each interior plateau retains just the multiplicity of its selected sector. -/
theorem finrank_groundSpace_pvbsRingWithField_of_lt (hk : 0 < k) (hkN : k < N)
    (hμ : |μ - pvbsRingCentre q N k| < pvbsRingHalfWidth q N k) :
    Module.finrank ℂ (ManyBody.groundSpace (pvbsRingWithField q N μ).hamiltonian
      (pvbsFieldCost q N μ k)) = pvbsRingSectorMultiplicity q N k := by
  rw [finrank_groundSpace_pvbsRingWithField (by omega : 2 ≤ N)
    ((pvbsFieldCost_singleton_iff hk hkN).mpr hμ), Icc_self, sum_singleton]

/-- The two boundary tests combine into the distance to the nearer
threshold. The internal excitation test is independent of the field. -/
theorem isGapped_pvbsRingWithField_iff_of_lt (hk : 0 < k) (hkN : k < N)
    (hμ : |μ - pvbsRingCentre q N k| < pvbsRingHalfWidth q N k) :
    IsGapped (pvbsRingWithField q N μ).hamiltonian (pvbsFieldCost q N μ k) δ ↔
      δ ≤ pvbsRingHalfWidth q N k - |μ - pvbsRingCentre q N k| ∧
      IsGapped (numberSector (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian k)
        (pvbsRingSectorEnergy q N k) δ := by
  have hN : 2 ≤ N := by omega
  rw [isGapped_pvbsRingWithField_iff hN ((pvbsFieldCost_singleton_iff hk hkN).mpr hμ),
    imp_iff_right hk, imp_iff_right hkN, (pvbsRingThreshold_pair q hN hk).1,
    (pvbsRingThreshold_pair q hN hk).2, ← and_assoc]
  refine and_congr ?_ ⟨fun h ↦ h k le_rfl le_rfl, fun h j hj hj' ↦ (le_antisymm hj hj') ▸ h⟩
  conv_rhs => rw [le_sub_comm, abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **Triangular gap profile.** Throughout a plateau at residual
twist at most `π/2`, the gap is exactly the distance to its edge. -/
theorem isGapped_pvbsRingWithField_iff_of_small_arg (hk : 0 < k) (hkN : k < N)
    (hμ : |μ - pvbsRingCentre q N k| < pvbsRingHalfWidth q N k)
    (ha : |(q ^ N).arg| ≤ π / 2) :
    IsGapped (pvbsRingWithField q N μ).hamiltonian (pvbsFieldCost q N μ k) δ ↔
      δ ≤ pvbsRingHalfWidth q N k - |μ - pvbsRingCentre q N k| := by
  rw [isGapped_pvbsRingWithField_iff_of_lt hk hkN hμ,
    isGapped_numberSector_parentRingInteraction_pvbs_iff q (by omega) hkN.le,
    ite_eq_right (by linarith [pi_pos] : |(q ^ N).arg| ≠ π)]
  exact and_iff_left_of_imp fun h _ _ _ ↦
    h.trans ((sub_le_self _ (abs_nonneg _)).trans (pvbsRingHalfWidth_le_spacing hk hkN ha))

/-- **Exact unique-ground-state test for any field.** The smaller
of the distance to the threshold and the internal particle-hole
spacing is the attainable gap for the proposed interior sector.
A zero spacing rules out uniqueness, including at a half turn. -/
theorem isGapped_and_finrank_pvbsRingWithField_iff (hk : 0 < k) (hkN : k < N) (hδ : 0 < δ) :
    (IsGapped (pvbsRingWithField q N μ).hamiltonian (pvbsFieldCost q N μ k) δ ∧
      Module.finrank ℂ (ManyBody.groundSpace (pvbsRingWithField q N μ).hamiltonian
        (pvbsFieldCost q N μ k)) = 1) ↔
      δ ≤ pvbsRingHalfWidth q N k - |μ - pvbsRingCentre q N k| ∧
      δ ≤ pvbsRingSpacing q N k (π - |(q ^ N).arg|) := by
  have hN : 2 ≤ N := by omega
  by_cases hμ : |μ - pvbsRingCentre q N k| < pvbsRingHalfWidth q N k
  case neg =>
    exact iff_of_false (fun h ↦ hμ ((pvbsFieldCost_singleton_iff hk hkN).mp
      (pvbsFieldCost_singleton_of_unique hkN.le hN hδ h.1 h.2)))
      (fun h ↦ hμ (sub_pos.mp (hδ.trans_le h.1)))
  have hq : q ≠ 0 := by
    intro he
    rw [he, pvbsRingHalfWidth, pvbsEffectiveHopping] at hμ
    simp only [norm_zero, mul_zero, zero_div, zero_mul] at hμ
    exact (abs_nonneg _).not_gt hμ
  rw [isGapped_pvbsRingWithField_iff_of_lt hk hkN hμ,
    isGapped_numberSector_parentRingInteraction_pvbs_iff q hN hkN.le,
    imp_iff_right hq, imp_iff_right hk, imp_iff_right hkN,
    finrank_groundSpace_pvbsRingWithField_of_lt hk hkN hμ,
    pvbsRingSectorMultiplicity, ite_eq_right hq]
  by_cases hp : |(q ^ N).arg| = π
  · simp [hp, hk, hkN, pvbsRingSpacing, hδ.not_ge]
  simp [hp]

/-- At small residual twist, a single closed inequality in the field
gives both the gap and uniqueness. -/
theorem isGapped_and_finrank_pvbsRingWithField_iff_of_small_arg
    (hk : 0 < k) (hkN : k < N) (hδ : 0 < δ) (ha : |(q ^ N).arg| ≤ π / 2) :
    (IsGapped (pvbsRingWithField q N μ).hamiltonian (pvbsFieldCost q N μ k) δ ∧
      Module.finrank ℂ (ManyBody.groundSpace (pvbsRingWithField q N μ).hamiltonian
        (pvbsFieldCost q N μ k)) = 1) ↔
      δ ≤ pvbsRingHalfWidth q N k - |μ - pvbsRingCentre q N k| := by
  rw [isGapped_and_finrank_pvbsRingWithField_iff hk hkN hδ]
  exact and_iff_left_of_imp fun h ↦
    h.trans ((sub_le_self _ (abs_nonneg _)).trans (pvbsRingHalfWidth_le_spacing hk hkN ha))

end MPSTensor
