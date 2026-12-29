/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Dispersion
public import TNLean.MPS.Examples.PVBS.WState.Comparison
public import TNLean.MPS.Examples.PVBS.DickeMaximum
import TNLean.MPS.Examples.PVBS.WStatePairTest

/-!
# An asymptotically optimal W interaction at arbitrary range

The complement of the local reward is a positive contraction on
a single length-`L` window. The sum of its translates selects the
uniform one-particle line with a gap of at least `Γ π² / (N+5L)²`,
where `Γ` is the positive eigenvalue of the squared-distance kernel.
This is a project result.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion Fin.CommRing IntervalDispersion
open scoped ComplexOrder MatrixOrder Real

namespace ManyBody

/-- Translating complements on the ring. -/
theorem Interaction.hamiltonian_translationInvariant_one_sub {N L : ℕ} [NeZero N]
    {α : Type*} [Fintype α] [DecidableEq α] (hN : L ≤ N)
    (A : Matrix (Fin L → α) (Fin L → α) ℂ) :
    (Interaction.translationInvariant N (1 - A)).hamiltonian =
      (N : ℝ) • (1 : Matrix _ _ ℂ) - (Interaction.translationInvariant N A).hamiltonian := by
  simp only [Interaction.hamiltonian_translationInvariant_of_le _ hN, placeAlong_sub,
    placeAlong_one, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- Dual form of the linear gap conditions at the top of a spectrum. -/
theorem gapBounds_sub_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H P : Matrix ι ι ℂ} {c E δ : ℝ} :
    GapBounds (c • 1 - H) P E δ ↔ H * P = (c - E) • P ∧
      H ≤ (c - E - δ) • (1 : Matrix _ _ ℂ) + δ • P := by
  have he : c • (1 : Matrix ι ι ℂ) - (E • 1 + δ • (1 - P)) =
      (c - E - δ) • (1 : Matrix ι ι ℂ) + δ • P := by
    rw [sub_smul, sub_smul, smul_sub]; abel
  have hev : H * P = (c - E) • P ↔ (c • 1 - H) * P = E • P := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, sub_smul,
      eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm, eq_comm]
  rw [← he, hev, le_sub_comm]
  exact ⟨fun h ↦ ⟨h.eigen, h.lower⟩, fun h ↦ ⟨h.1, h.2⟩⟩

end ManyBody

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

local notation "R" => windowReward N L
local notation "H" => LocalInteraction.hamiltonian (Interaction.translationInvariant N R)
local notation "P" => stateProjection (Fin N) 1
local notation "w" => vacuumWeight N L
local notation "δ" => loss L (frequency N L)

/-- Sharp reward comparison. The vacuum saturates the scalar part. -/
theorem hamiltonian_windowReward_le (hL : 2 ≤ L) (hN : L ≤ N) :
    H ≤ (N * w) • (1 : Matrix _ _ ℂ) + δ • P := by
  apply (le_iff_numberSector ?_).mpr
  · intro k _
    by_cases hk : k = 1
    · subst k
      exact numberSector_one_windowReward_le hL hN
    rw [numberSector_add, numberSector_smul, numberSector_one, numberSector_smul,
      numberSector_stateProjection_of_ne hk, smul_zero, add_zero]
    exact numberSector_windowReward_le hL hN hk
  intro σ τ h
  have hn : weight σ ≠ weight τ := h
  have ho : ¬(weight σ = 1 ∧ weight τ = 1) := by omega
  simp only [weight_translationInvariant hN (windowReward_weight N L) σ τ hn,
    Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (ne_of_apply_ne _ hn),
    stateProjection_apply, ite_eq_right ho, smul_zero, add_zero]

/-- Explicit repeated contraction selecting the W line, with a gap
achieved against the vacuum. -/
theorem realizesGap_windowReward (hL : 2 ≤ L) (hN : L ≤ N) :
    (Interaction.translationInvariant N (1 - R)).RealizesGap (amplitude (Fin N) 1)
      ((N : ℝ) - (N * w + δ)) δ := by
  have h : GapBounds (Interaction.translationInvariant N (1 - R)).hamiltonian P
      ((N : ℝ) - (N * w + δ)) δ := by
    rw [Interaction.hamiltonian_translationInvariant_one_sub hN, gapBounds_sub_iff,
      sub_sub_cancel, add_sub_cancel_right]
    exact ⟨windowReward_mul_stateProjection hL hN, hamiltonian_windowReward_le hL hN⟩
  obtain ⟨_, hg, hw⟩ := (gapBounds_stateProjection_iff
    (by rw [Fintype.card_fin]; omega) (loss_frequency_pos hL hN)).mp h
  obtain ⟨hl, hu⟩ := windowReward_bounds hL hN
  exact ⟨Interaction.translationInvariant_term_nonneg (sub_nonneg.mpr hu),
    Interaction.translationInvariant_term_le_one (sub_le_self _ hl), hg, hw⟩

/-- Finite lower bound for arbitrary ranges and ring lengths,
with the optimal leading coefficient at sublinear range. -/
theorem maximumGap_lower (hL : 2 ≤ L) (hN : L ≤ N) :
    stiffness L * (π / ((N : ℝ) + 5 * L)) ^ 2 ≤ maximumGap N 1 L :=
  (loss_frequency_lower hL hN).trans
    ((admitsGap_of_translationInvariant hN (loss_frequency_pos hL hN)
      (realizesGap_windowReward hL hN)).le_maximumGap (by omega) hN)

end MPSTensor.WState
