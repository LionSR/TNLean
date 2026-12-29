/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Construction
public import TNLean.MPS.Examples.PVBS.WState.PairEnergy

/-!
# Necessary conditions from the vacuum and the sine pair

For every attainable gap there is a single local contraction
that satisfies two scalar trial inequalities. The variables are
one vacuum entry and the one-particle matrix, irrespective of
the number of physical interaction terms.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing IntervalDispersion
open scoped ComplexOrder MatrixOrder Real

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

local notation "P" => stateProjection (Fin N) 1

variable {A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ} {E δ : ℝ}

private theorem exists_reward (h : AdmitsGap N 1 L δ) (hN : L ≤ N) :
    ∃ (B : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ) (F : ℝ),
      0 ≤ B ∧ B ≤ 1 ∧ (∀ σ τ, weight σ ≠ weight τ → B σ τ = 0) ∧
      (Interaction.translationInvariant N B).hamiltonian * P = F • P ∧
      (Interaction.translationInvariant N B).hamiltonian ≤
        (F - δ) • (1 : Matrix _ _ ℂ) + δ • P := by
  obtain ⟨C, F, hp, hu, _, hc, hg⟩ := h.exists_symmetric (NeZero.pos N) hN
  refine ⟨1 - C, (N : ℝ) - F, sub_nonneg.mpr hu, sub_le_self _ hp, fun σ τ hs ↦ ?_, ?_⟩
  · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_apply_ne _ hs), hc _ _ hs, sub_zero]
  rw [← gapBounds_sub_iff, ← Interaction.hamiltonian_translationInvariant_one_sub hN,
    sub_sub_cancel]
  exact (gapBounds_stateProjection_iff (by rw [Fintype.card_fin]; exact NeZero.pos N) h.1).mpr
    ⟨Interaction.isHermitian_hamiltonian hg.isHermitian, hg.gap, hg.ground⟩

private theorem vacuum_test (hN : L ≤ N)
    (hu : (Interaction.translationInvariant N A).hamiltonian ≤
      (E - δ) • (1 : Matrix _ _ ℂ) + δ • P) :
    (N : ℝ) * (A 0 0).re ≤ E - δ := by
  have hv := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp hu).diag_nonneg (i := 0))).1
  have h₀ : weight (0 : Fin N → Fin 2) = 0 := (weight_eq_zero_iff _).mpr rfl
  have he : (Interaction.translationInvariant N A).hamiltonian 0 0 = (N : ℂ) * A 0 0 := by
    rw [Interaction.hamiltonian_translationInvariant_of_le _ hN, Matrix.sum_apply]
    have he (a : Fin N) : placeAlong (X := fun _ ↦ Fin 2) (ringWindow hN a) A 0 0 = A 0 0 := by
      rw [placeAlong_apply, ite_eq_left (fun _ _ ↦ rfl)]
      rfl
    simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa [Matrix.sub_apply, he, stateProjection_apply, h₀, Complex.real_smul, Complex.mul_re,
    sub_nonneg] using hv

private theorem wave_value (hN : L ≤ N) (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (he : (Interaction.translationInvariant N A).hamiltonian * P = E • P) :
    E = ((N : ℝ) - L) * (A 0 0).re + (siteMatrix A).realForm (fun _ ↦ 1) := by
  let x : Fin N := 0
  let H := (Interaction.translationInvariant N A).hamiltonian
  have hc : Matrix.col P (singleDown x) = (N : ℂ)⁻¹ • oneMagnon (fun _ ↦ 1) := by
    funext σ
    simp only [Matrix.col_apply, stateProjection_apply, weight_singleDown, and_true,
      Fintype.card_fin, Nat.choose_one_right, Pi.smul_apply, smul_eq_mul]
    by_cases h : weight σ = 1
    · obtain ⟨i, rfl⟩ := (weight_eq_one_iff _).mp h
      rw [ite_eq_left h, oneMagnon_singleDown, mul_one]
    rw [ite_eq_right h, oneMagnon_eq_zero_of_not_singleDown _
      (not_exists.mp (mt (weight_eq_one_iff _).mpr h)), mul_zero]
  have hh : (H *ᵥ Matrix.col P (singleDown x)) (singleDown x) =
      (E : ℂ) * Matrix.col P (singleDown x) (singleDown x) := by
    change (H * P) (singleDown x) (singleDown x) = _
    rw [show H * P = _ from he, Matrix.smul_apply, Complex.real_smul]
    rfl
  rw [hc, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    oneMagnon_singleDown, mul_one, mul_comm (E : ℂ), ← siteMatrix_mulVec] at hh
  have hv := mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))) hh
  unfold H at hv
  rw [siteMatrix_translationInvariant_one hN hA] at hv
  simpa [realForm_eq_sum, Complex.mul_re] using (congrArg Complex.re hv).symm

/-- A single charge-preserving contraction suffices for all upper
tests. The vacuum gives a lower bound on the uniform wave reward. -/
theorem exists_reward_constraints (h : AdmitsGap N 1 L δ) (hN : L ≤ N) :
    ∃ B : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ,
      0 ≤ B ∧ (∀ σ τ, weight σ ≠ weight τ → B σ τ = 0) ∧
      0 ≤ siteMatrix B ∧ siteMatrix B ≤ 1 ∧
      L * (B 0 0).re + δ ≤ (siteMatrix B).realForm (fun _ ↦ 1) ∧
      (Interaction.translationInvariant N B).hamiltonian ≤
        (((N : ℝ) - L) * (B 0 0).re + (siteMatrix B).realForm (fun _ ↦ 1) - δ) •
          (1 : Matrix _ _ ℂ) + δ • P := by
  obtain ⟨B, F, hp, hu, hB, he, hb⟩ := exists_reward h hN
  have hw := wave_value hN hB he
  have ht := vacuum_test hN hb
  refine ⟨B, hp, hB, nonneg_iff_posSemidef.mpr
    ((nonneg_iff_posSemidef.mp hp).submatrix singleDown),
    (submatrix_mono singleDown hu).trans_eq (submatrix_one _ singleDown_injective),
    by linarith only [ht, hw], ?_⟩
  rwa [← hw]

local notation "θ" => (π / (N : ℝ))
local notation "u" => oddMass L θ
local notation "v" => evenMass L θ

/-- Exact vacuum constraint and the pair constraint after dropping
the nonnegative block with two excitations inside the window. -/
theorem exists_trial_bounds (h : AdmitsGap N 1 L δ) (hL : 2 ≤ L) (hN : L ≤ N) :
    ∃ (X : Matrix (Fin L) (Fin L) ℂ) (w : ℝ), 0 ≤ X ∧ X ≤ 1 ∧
      L * w + δ ≤ X.realForm (fun _ ↦ 1) ∧
      (u * v - (N : ℝ) / 4 * L) * w + (N / 2 - u) * X.realForm (evenWave θ) +
        (N / 2 - v) * X.realForm (oddWave θ) ≤
          N / 4 * (X.realForm (fun _ ↦ 1) - δ) := by
  obtain ⟨B, hp, hB, hx, hy, hw, hb⟩ := exists_reward_constraints h hN
  refine ⟨siteMatrix B, (B 0 0).re, hx, hy, hw, ?_⟩
  have hi := (realForm_translationInvariant_pair_lower (hL.trans hN) hN hp hB).trans
    (realForm_mono hb _)
  rw [realForm_add, realForm_smul, realForm_smul, realForm_one, sum_sineTrial_sq (hL.trans hN),
    realForm_stateProjection_sineTrial] at hi
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos N) : (0 : ℝ) < N)
  linarith only [hi]

end MPSTensor.WState
