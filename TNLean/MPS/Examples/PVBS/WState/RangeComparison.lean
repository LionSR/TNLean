/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.PairTrial
public import TNLean.MPS.Examples.PVBS.WState.Shortening
public import TNLean.MPS.Examples.PVBS.WStateBlocking

/-!
# Stability of the optimal W gap under shortening

We can assume every translated reward is supported at occupations
zero and one. This truncation fixes its W energy and only lowers
competitor energies. Restriction to the vacuum on the omitted sites
then changes the extensive gap by at most a constant times the
square root of the discarded fraction. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]


local notation "P" => stateProjection (Fin N) 1

/-- An optimal reward can always vanish on all local occupations above one. -/
theorem exists_low_reward {δ : ℝ} (h : AdmitsGap N 1 L δ) (hL : L ≤ N) :
    ∃ (B : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) (E : ℝ),
      (0 ≤ B ∧ B ≤ 1) ∧ (∀ σ τ, weight σ ≠ weight τ → B σ τ = 0) ∧
      (∀ σ τ, 2 ≤ weight σ → B σ τ = 0) ∧
      (Interaction.translationInvariant N B).hamiltonian * P = E • P ∧
      (Interaction.translationInvariant N B).hamiltonian ≤
        (E - δ) • (1 : Matrix _ _ ℂ) + δ • P := by
  obtain ⟨A, E, hp, ha, hc, he, hu⟩ := exists_reward h hL
  have hb := truncateReward_nonneg hp hc
  have hw := truncateReward_weight hc
  refine ⟨truncateReward A, E, ⟨hb, (truncateReward_le hp hc).trans ha⟩, hw, ?_, ?_, ?_⟩
  · intro σ τ hs
    simp [truncateReward, show ¬weight σ ≤ 1 by omega]
  · rw [mul_wave hL (nonneg_iff_posSemidef.mp hb).isHermitian hw, ← he,
      mul_wave hL (nonneg_iff_posSemidef.mp hp).isHermitian hc]
    have hm : siteMatrix (truncateReward A) = siteMatrix A := by
      ext i j
      simp [siteMatrix, truncateReward, weight_singleDown]
    have hz : weight (0 : Fin L → Fin 2) = 0 := (weight_eq_zero_iff _).mpr rfl
    rw [hm]
    simp only [truncateReward, of_apply, hz, zero_le, ↓reduceIte]
  refine le_trans ?_ hu
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hL,
    Interaction.hamiltonian_translationInvariant_of_le _ hL]
  exact sum_le_sum fun i _ ↦ placeAlong_truncateReward_le _ hp hc

variable {K : ℕ}

/-- The shortened interaction is a witness at any positive gap remaining
after the indicated loss. -/
theorem admitsGap_of_shortening {δ t : ℝ} (h : AdmitsGap N 1 L δ) (hK : K ≤ L)
    (hL : L ≤ N) (hl : 0 < L) (ht : 0 < t)
    (hδ : 0 < δ - 2 * (N * (t + (2 * ((L : ℝ) - K) / L) / t))) :
    AdmitsGap N 1 K (δ - 2 * (N * (t + (2 * ((L : ℝ) - K) / L) / t))) := by
  obtain ⟨A, E, ha, hw, hz, he, hu⟩ := exists_low_reward h hL
  let B := vacuumRestriction (Fin.castLEEmb hK) A
  have hb := vacuumRestriction_bounds (Fin.castLEEmb hK) ha
  have hm : B.IsHermitian := (nonneg_iff_posSemidef.mp hb.1).isHermitian
  have hv := mul_wave (hK.trans hL) hm (vacuumRestriction_weight (Fin.castLEEmb hK) hw)
  have hp : IsStarProjection P :=
    isStarProjection_stateProjection (by rw [Fintype.card_fin]; exact NeZero.pos N)
  have hh := Interaction.isHermitian_hamiltonian (Φ := Interaction.translationInvariant N B)
    (Interaction.isHermitian_translationInvariant_term hm)
  obtain ⟨hc, hd⟩ := hamiltonian_vacuumRestriction hK hL hl ha hz ht
  have hg := topGap_of_perturbation hp waveProjection_pos hh he hv hu hc hd
  rw [← two_mul, Nat.cast_ofNat] at hg
  exact admitsGap_of_translationInvariant (hK.trans hL) hδ
    (realizesGap_of_reward (NeZero.pos N) (hK.trans hL) hδ hb (by rw [sub_add_cancel]; exact hv) hg)

/-- **Finite-size range continuity.** The loss per site is uniform in
the circumference. There is no lower cut on the shorter range. -/
theorem maximumGap_shortening (hK : K ≤ L) (hl : 2 ≤ L) (hL : L ≤ N) :
    maximumGap N 1 L - maximumGap N 1 K ≤
      4 * N * Real.sqrt (2 * ((L : ℝ) - K) / L) := by
  rcases hK.eq_or_lt with rfl | hk
  · simp
  let s := Real.sqrt (2 * ((L : ℝ) - K) / L)
  have hs : 0 < s := Real.sqrt_pos.mpr (by
    have : (K : ℝ) < L := by exact_mod_cast hk
    have := sub_pos.mpr this
    positivity)
  have he : 2 * ((L : ℝ) - K) / L / s = s := by
    rw [div_eq_iff hs.ne', ← sq, Real.sq_sqrt (Real.sqrt_pos.mp hs).le]
  have ht : maximumGap N 1 L - 2 * (N * (s + 2 * ((L : ℝ) - K) / L / s)) ≤
      maximumGap N 1 K := by
    rcases le_or_gt (maximumGap N 1 L - 2 * (N * (s + 2 * ((L : ℝ) - K) / L / s))) 0 with h | h
    · exact h.trans (maximumGap_nonneg _ _ _)
    exact (admitsGap_of_shortening (maximumGap_admits hl hL) hK hL (by omega) hs h).le_maximumGap
      (NeZero.pos N) (hK.trans hL)
  rw [he] at ht
  linarith only [ht]

end MPSTensor.WState
