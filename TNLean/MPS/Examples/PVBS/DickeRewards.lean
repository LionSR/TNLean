/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.DickeRewardCriterion
import TNLean.Algebra.PositiveVectorSum

/-!
# Interactions built from local Dicke projections

A scalar function of the local weight specifies a reward for each
local Dicke line. The result is a number-conserving positive contraction
whenever these numbers lie in the unit interval. The row sum on every
configuration can be read off without computing a matrix.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.Dicke

variable {V : Type*} [Fintype V] {a : ℕ → ℝ}

/-- Weight `a j` times the projection onto the local Dicke line at `j`,
on each local number sector. -/
def layerReward (V : Type*) [Fintype V] (a : ℕ → ℝ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  .of fun σ τ ↦ if weight τ = weight σ then
    (a (weight σ) : ℂ) * ((Fintype.card V).choose (weight σ) : ℂ)⁻¹ else 0

theorem layerReward_weight (a : ℕ → ℝ) (σ τ : V → Fin 2) (h : weight σ ≠ weight τ) :
    layerReward V a σ τ = 0 := ite_eq_right (Ne.symm h)

theorem numberSector_layerReward (a : ℕ → ℝ) (k : ℕ) :
    numberSector (layerReward V a) k =
      a k • numberSector (stateProjection V k) k := by
  ext σ τ
  have hσ : weight σ.val = k := σ.property
  have hτ : weight τ.val = k := τ.property
  simp [numberSector, layerReward, stateProjection_apply, hσ, hτ, Complex.real_smul]

theorem layerReward_bounds (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ layerReward V a ∧ layerReward V a ≤ 1 := by
  classical
  have he (k) (hk : k ≤ Fintype.card V) :
      0 ≤ numberSector (layerReward V a) k ∧ numberSector (layerReward V a) k ≤ 1 := by
    rw [numberSector_layerReward]
    have hp := isStarProjection_stateProjection hk
    have h0 : 0 ≤ numberSector (stateProjection V k) k := numberSector_mono k hp.nonneg
    have h1 := numberSector_mono k (sub_nonneg.mp hp.one_sub.nonneg)
    rw [numberSector_one] at h1
    exact ⟨smul_nonneg (ha _).1 h0, (smul_le_of_le_one_left h0 (ha _).2).trans h1⟩
  constructor
  · exact (le_iff_numberSector
      (fun σ τ h ↦ (layerReward_weight a σ τ h).symm)).mpr fun k hk ↦ (he k hk).1
  apply (le_iff_numberSector ?_).mpr
  · intro k hk
    rw [numberSector_one]
    exact (he k hk).2
  intro σ τ h
  have hn : weight σ ≠ weight τ := h
  rw [layerReward_weight a σ τ h, Matrix.one_apply_ne (ne_of_apply_ne weight hn)]

theorem layerReward_entry_nonneg (ha : ∀ i, 0 ≤ a i) (σ τ : V → Fin 2) :
    0 ≤ layerReward V a σ τ := by
  rw [layerReward, Matrix.of_apply]
  split
  · exact mul_nonneg (by exact_mod_cast ha _)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact le_rfl

/-- The local row sum is the scalar reward for the local occupation. -/
theorem sum_layerReward [DecidableEq V] (a : ℕ → ℝ) (σ : V → Fin 2) :
    ∑ τ, layerReward V a σ τ = (a (weight σ) : ℂ) := by
  have hp : ((Fintype.card V).choose (weight σ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (weight_le_card σ)).ne'
  simp only [layerReward, Matrix.of_apply, ← sum_filter, sum_const, nsmul_eq_mul, card_weight]
  field_simp

variable {N L k : ℕ} [NeZero N] {c δ : ℝ}

/-- Total score of a classical configuration under translated windows. -/
def windowScore (hL : L ≤ N) (a : ℕ → ℝ) (σ : Fin N → Fin 2) : ℝ :=
  ∑ i, a (weight (σ ∘ ringWindow hL i))

local notation "R" => layerReward (Fin L) a
local notation "H" => LocalInteraction.hamiltonian (Interaction.translationInvariant N R)

theorem layerReward_row (hL : L ≤ N) (σ : Fin N → Fin 2) :
    (H *ᵥ fun _ ↦ 1) σ = (windowScore hL a σ : ℂ) := by
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hL, sum_mulVec,
    Finset.sum_apply, windowScore, Complex.ofReal_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [placeAlong_mulVec_apply]
    simp only [mul_one, sum_layerReward]

theorem layerReward_mul_stateProjection (hL : L ≤ N) (he : ∀ σ : Fin N → Fin 2,
    weight σ = k → windowScore hL a σ = c) :
    H * stateProjection (Fin N) k = c • stateProjection (Fin N) k := by
  have hw := weight_translationInvariant hL (layerReward_weight (V := Fin L) a)
  apply mul_stateProjection_of_mem_groundSpace
  rw [mem_groundSpace_iff_mulVec]
  change H *ᵥ amplitude _ k = (c : ℂ) • amplitude _ k
  funext σ
  rw [Pi.smul_apply, smul_eq_mul]
  have ht : (H *ᵥ amplitude _ k) σ = (H *ᵥ fun _ ↦ 1) σ * amplitude _ k σ := by
    rw [mulVec, mulVec, dotProduct, dotProduct, sum_mul]
    refine sum_congr rfl fun τ _ ↦ ?_
    by_cases h : weight σ = weight τ
    · simp [amplitude, h]
    simp [hw _ _ h]
  rw [ht, layerReward_row hL]
  by_cases h : weight σ = k
  · rw [he _ h]
  simp [amplitude, h]

/-- A positive test function only has to satisfy the row inequalities
on the sector being estimated. -/
theorem numberSector_layerReward_le_of_test (hL : L ≤ N)
    (ha : ∀ j, a j ∈ Set.Icc (0 : ℝ) 1) {f : (Fin N → Fin 2) → ℝ}
    (hf : ∀ σ, 0 < f σ)
    (hu : ∀ σ, weight σ = k → ((H *ᵥ fun τ ↦ (f τ : ℂ)) σ).re ≤ c * f σ) :
    numberSector H k ≤ c • (1 : Matrix _ _ ℂ) := by
  have hh := Interaction.isHermitian_hamiltonian (Φ := Interaction.translationInvariant N
    (layerReward (Fin L) a)) (Interaction.isHermitian_translationInvariant_term
      (nonneg_iff_posSemidef.mp (layerReward_bounds ha).1).isHermitian)
  have hn (σ τ) : 0 ≤ H σ τ := by
    rw [Interaction.hamiltonian_translationInvariant_of_le _ hL, Matrix.sum_apply]
    refine sum_nonneg fun i _ ↦ ?_
    rw [placeAlong_apply]
    split
    · exact layerReward_entry_nonneg (fun j ↦ (ha j).1) _ _
    exact le_rfl
  refine (hh.submatrix_le_diagonal_of_positive_vector
    (fun σ ↦ (occupied σ).card = k) (d := fun _ ↦ c) hn hf hu).trans_eq ?_
  rw [← Complex.coe_smul, smul_one_eq_diagonal]

/-- Pointwise upper bounds on a classical score control the quantum
block, even if the score varies from one configuration to another. -/
theorem numberSector_layerReward_le (hL : L ≤ N) (ha : ∀ j, a j ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ σ : Fin N → Fin 2, weight σ = k → windowScore hL a σ ≤ c) :
    numberSector H k ≤ c • (1 : Matrix _ _ ℂ) := by
  refine numberSector_layerReward_le_of_test hL ha (fun _ ↦ one_pos) fun σ hσ ↦ ?_
  simpa only [Complex.ofReal_one, layerReward_row hL, Complex.ofReal_re, mul_one] using
    hu σ hσ

/-- A score construction reduces to one operator inequality on the
selected block, together with two scalar tests on classical configurations. -/
theorem realizesGap_of_windowScore (hk : k ≤ N) (hL : L ≤ N) (hδ : 0 < δ)
    (ha : ∀ j, a j ∈ Set.Icc (0 : ℝ) 1)
    (he : ∀ σ : Fin N → Fin 2, weight σ = k → windowScore hL a σ = c + δ)
    (hu : ∀ σ : Fin N → Fin 2, weight σ ≠ k → windowScore hL a σ ≤ c)
    (ht : numberSector H k ≤ numberSector (c • (1 : Matrix _ _ ℂ) +
      δ • stateProjection (Fin N) k) k) :
    (Interaction.translationInvariant N (1 - R)).RealizesGap (amplitude (Fin N) k)
      ((N : ℝ) - (c + δ)) δ := by
  refine realizesGap_of_reward hk hL hδ (layerReward_bounds ha)
    (layerReward_mul_stateProjection hL he) ?_
  refine le_of_numberSector_reward
    (weight_translationInvariant hL (layerReward_weight a)) ht fun j _ hj ↦ ?_
  exact numberSector_layerReward_le hL ha fun σ hσ ↦ hu σ (hσ ▸ hj)

end MPSTensor.Dicke
