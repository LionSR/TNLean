/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingSpectrum
public import TNLean.MPS.Examples.PVBS.PVBSOpenSpectrum
import TNLean.Algebra.CosineGrid

/-!
# Exact periodic gap for one PVBS species at every complex parameter

At a finite-volume critical resonance the lowest one-particle mode
belongs to the ground space. Two particles with half-step momenta
realize the first excitation. In every other case a single particle
realizes the gap. These are project results for the periodic model built
from arXiv:1112.4097, Section II, equations (4)--(8).
-/

@[expose] public section

noncomputable section

open Real

namespace MPSTensor

variable {N : ℕ}

/-- Two distinct energies on either Fourier grid cost at least twice
the open-chain gap. -/
theorem two_mul_pvbsOpenGap_le_pair (q : ℂ) (θ : ℝ) (hN : 2 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    2 * pvbsOpenGap q N ≤
      pvbsPeriodicDispersion ‖q‖ θ N i + pvbsPeriodicDispersion ‖q‖ θ N j := by
  have h := mul_le_mul_of_nonneg_left (cos_grid_pair_le θ hN hij)
    (show 0 ≤ 2 * ‖q‖ / (1 + ‖q‖ ^ 2) by positivity)
  rw [pvbsOpenGap, pvbsPeriodicDispersion, pvbsPeriodicDispersion]
  linarith only [h]

private theorem periodicMin_le (q : ℂ) (i : Fin N) :
    pvbsPeriodicMinDispersion ‖q‖ q.arg N ≤ pvbsPeriodicDispersion ‖q‖ q.arg N i := by
  rw [pvbsPeriodicMinDispersion, dite_eq_left i.pos]
  exact Finset.inf'_le _ (Finset.mem_univ _)

private theorem abs_arg_div_le (q : ℂ) (N : ℕ) :
    |(q ^ N).arg / N| ≤ π / N := by
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  exact div_le_div_of_nonneg_right (Complex.abs_arg_le_pi _) (Nat.cast_nonneg N)

/-- The phase mismatch is the principal angle of `q^N`, divided by `N`.
The formula computes the minimum without a search over Fourier labels. -/
theorem pvbsPeriodicMinDispersion_eq_arg_pow (q : ℂ) (hN : 2 ≤ N) :
    pvbsPeriodicMinDispersion ‖q‖ q.arg N =
      1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * cos ((q ^ N).arg / N) := by
  have hn : 0 < N := by omega
  obtain ⟨i, hi⟩ := exists_cos_grid_arg_pow q hn
  have he : pvbsPeriodicDispersion ‖q‖ q.arg N i =
      1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * cos ((q ^ N).arg / N) := by
    rw [pvbsPeriodicDispersion]
    have h := hi 0
    rw [add_zero, add_zero] at h
    rw [h]
  rw [← he]
  refine le_antisymm (periodicMin_le q i) ?_
  have hle : pvbsPeriodicDispersion ‖q‖ q.arg N i ≤ pvbsOpenGap q N := by
    rw [he, pvbsOpenGap, ← cos_abs ((q ^ N).arg / N)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (div_le_self pi_pos.le (by exact_mod_cast hn)) (abs_arg_div_le q N)) (by positivity)) _
  rw [pvbsPeriodicMinDispersion, dite_eq_left hn, Finset.le_inf'_iff]
  intro j _
  rcases eq_or_ne i j with rfl | hij
  · exact le_rfl
  linarith only [hle, two_mul_pvbsOpenGap_le_pair q q.arg hN hij]

/-- A one-particle zero mode occurs exactly at a critical resonance. -/
theorem pvbsPeriodicMinDispersion_eq_zero_iff (q : ℂ) (hN : 2 ≤ N) :
    pvbsPeriodicMinDispersion ‖q‖ q.arg N = 0 ↔ q ^ N = 1 := by
  have hn : 0 < N := by omega
  constructor
  · intro h
    have hb := (pvbsPeriodicMinDispersion_bounds ‖q‖ (norm_nonneg q) q.arg hn).1
    rw [h] at hb
    have hr : ‖q‖ = 1 := by
      by_contra hne
      exact (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)).not_ge hb
    rw [pvbsPeriodicMinDispersion_eq_arg_pow q hN, hr] at h
    have hc : cos ((q ^ N).arg / N) = 1 := by linarith only [h]
    have ha : |(q ^ N).arg / N| = 0 := strictAntiOn_cos.injOn
      ⟨abs_nonneg _, (abs_arg_div_le q N).trans (div_le_self pi_pos.le (by exact_mod_cast hn))⟩
      ⟨le_rfl, pi_pos.le⟩ (by rw [cos_abs, hc, cos_zero])
    have hz := (div_eq_zero_iff.mp (abs_eq_zero.mp ha)).resolve_right (Nat.cast_ne_zero.mpr hn.ne')
    simpa [hz, norm_pow, hr] using (Complex.norm_mul_exp_arg_mul_I (q ^ N)).symm
  · intro h
    rw [pvbsPeriodicMinDispersion_eq_arg_pow q hN, h,
      Complex.norm_eq_one_of_pow_eq_one h hn.ne']
    norm_num

/-- **Closed formula for the true ring gap.** At resonance the zero
one-particle mode is skipped and the least two-particle energy is used. -/
def pvbsRingGap (q : ℂ) (N : ℕ) : ℝ :=
  if q ^ N = 1 then 2 * (1 - cos (π / N))
  else 1 - (2 * ‖q‖ / (1 + ‖q‖ ^ 2)) * cos ((q ^ N).arg / N)

private theorem exists_resonant_pair (q : ℂ) (hN : 2 ≤ N) (hq : q ^ N = 1) :
    ∃ i j, i ≠ j ∧ pvbsPeriodicDispersion ‖q‖ q.arg N i = 0 ∧
      pvbsParityDispersion q N 1 i + pvbsParityDispersion q N 1 j = 2 * pvbsOpenGap q N := by
  obtain ⟨i, hi⟩ := exists_cos_grid_arg_pow q (by omega : 0 < N)
  obtain ⟨j, hij, hj⟩ := exists_cos_grid_half_pair hN i
  have he (t : ℝ) : cos (2 * π * i.val / N + (q.arg + t)) = cos t := by
    rw [hi, hq, Complex.arg_one, zero_div, zero_add]
  refine ⟨i, j, hij, ?_, ?_⟩
  · have h := he 0
    rw [add_zero, cos_zero] at h
    rw [pvbsPeriodicDispersion, h, Complex.norm_eq_one_of_pow_eq_one hq (by omega)]
    norm_num
  · simp only [pvbsParityDispersion, ↓reduceIte, pvbsPeriodicDispersion, pvbsOpenGap]
    have h := he (-(π / N))
    rw [← add_assoc, ← sub_eq_add_neg, cos_neg] at h
    rw [he, hj, h]
    ring

variable [NeZero N]

/-- **Exact finite-ring PVBS gap for all complex parameters.** No
restriction on the phase, on the length beyond `N ≥ 2`, or on the
number of particles. -/
theorem isGapped_hamiltonian_parentRingInteraction_pvbs_iff (q : ℂ) (hN : 2 ≤ N) {γ : ℝ} :
    ManyBody.IsGapped (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian 0 γ ↔
      γ ≤ pvbsRingGap q N := by
  have hn : 0 < N := by omega
  have hp := pvbsOpenGap_pos q hN
  have hpairs (i j : Fin N) (hij : i ≠ j) : 2 * pvbsOpenGap q N ≤
      pvbsParityDispersion q N 1 i + pvbsParityDispersion q N 1 j :=
    two_mul_pvbsOpenGap_le_pair q _ hN hij
  rw [isGapped_hamiltonian_parentRingInteraction_pvbs_iff_modes q hN, pvbsRingGap]
  split
  · rename_i hq
    obtain ⟨i, j, hij, hi, hpair⟩ := exists_resonant_pair q hN hq
    have he : 1 - cos (π / N) = pvbsOpenGap q N := by
      rw [pvbsOpenGap, Complex.norm_eq_one_of_pow_eq_one hq hn.ne']
      norm_num
    rw [he]
    constructor
    · rintro ⟨_, h⟩
      have hle := h i j hij
      rw [hpair] at hle
      exact hle.resolve_left (by positivity)
    intro h
    refine ⟨fun k ↦ ?_, fun a b hab ↦ Or.inr (h.trans (hpairs a b hab))⟩
    rcases eq_or_ne i k with rfl | hik
    · exact Or.inl hi
    have hle := two_mul_pvbsOpenGap_le_pair q q.arg hN hik
    rw [hi, zero_add] at hle
    exact Or.inr (h.trans hle)
  · rename_i hq
    rw [← pvbsPeriodicMinDispersion_eq_arg_pow q hN]
    have hmin : 0 < pvbsPeriodicMinDispersion ‖q‖ q.arg N := by
      have hne := mt (pvbsPeriodicMinDispersion_eq_zero_iff q hN).mp hq
      exact lt_of_le_of_ne ((show 0 ≤ (‖q‖ - 1) ^ 2 / (1 + ‖q‖ ^ 2) by positivity).trans
        (pvbsPeriodicMinDispersion_bounds ‖q‖ (norm_nonneg q) q.arg hn).1) (Ne.symm hne)
    constructor
    · rintro ⟨h, _⟩
      rw [pvbsPeriodicMinDispersion, dite_eq_left hn, Finset.le_inf'_iff]
      exact fun i _ ↦ (h i).resolve_left (hmin.trans_le (periodicMin_le q i)).ne'
    intro h
    have ho : γ ≤ pvbsOpenGap q N :=
      h.trans (pvbsPeriodicMinDispersion_bounds ‖q‖ (norm_nonneg q) q.arg hn).2
    exact ⟨fun i ↦ Or.inr (h.trans (periodicMin_le q i)),
      fun i j hij ↦ Or.inr (le_trans (by linarith only [ho, hp]) (hpairs i j hij))⟩

end MPSTensor
