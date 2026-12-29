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

/-- A translation-invariant charge-preserving reward realizes the gap. -/
theorem exists_reward (h : AdmitsGap N 1 L δ) (hN : L ≤ N) :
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

/-- Every translation-invariant, charge-preserving Hermitian operator
has the uniform wave as an eigenvector, with this explicit eigenvalue. -/
theorem mul_wave (hN : L ≤ N) (hh : A.IsHermitian)
    (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) :
    (Interaction.translationInvariant N A).hamiltonian * P =
      (((N : ℝ) - L) * (A 0 0).re + (siteMatrix A).realForm (fun _ ↦ 1)) • P := by
  apply mul_stateProjection_one_of_siteMatrix (weight_translationInvariant hN hA)
  rw [siteMatrix_translationInvariant_one hN hA]
  have hv : ((A 0 0).re : ℂ) = A 0 0 := Complex.conj_eq_iff_re.mp (hh.apply _ _)
  have hx : (siteMatrix A).IsHermitian := hh.submatrix _
  have hr : (((∑ i, ∑ j, siteMatrix A i j).re : ℝ) : ℂ) = ∑ i, ∑ j, siteMatrix A i j := by
    apply Complex.conj_eq_iff_re.mp
    change star _ = _
    rw [star_sum, sum_comm (f := fun i j ↦ siteMatrix A i j)]
    exact sum_congr rfl fun i _ ↦ by rw [star_sum]; exact sum_congr rfl fun j _ ↦ hx.apply _ _
  funext x
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    Complex.ofReal_natCast, hv]
  congr 1
  simpa [realForm_eq_sum] using hr.symm

/-- The uniform wave projection never vanishes on a nonempty ring. -/
theorem waveProjection_pos : 0 < P := by
  have hp := (isStarProjection_stateProjection (V := Fin N) (k := 1)
    (by rw [Fintype.card_fin]; exact NeZero.pos N)).nonneg
  refine lt_of_le_of_ne hp (fun he ↦ ?_)
  have hv := congrArg (fun M : Matrix (Fin N → Fin 2) _ ℂ ↦ M (singleDown 0) (singleDown 0)) he
  simp [stateProjection_apply, weight_singleDown] at hv
  exact Nat.cast_ne_zero.mpr (NeZero.ne N) hv.symm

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
  have hw := (smul_left_injective ℝ waveProjection_pos.ne')
    (he.symm.trans (mul_wave hN (nonneg_iff_posSemidef.mp hp).isHermitian hB))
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
