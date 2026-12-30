/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Placement

/-!
# Local restrictions for two particles

In a number-conserving reward one can discard all blocks of local
weight at least two without changing its vacuum value or its site
matrix. On a pair with just one particle inside a window, the site
matrix acts with the exterior particle fixed.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.Dicke

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]
  {A : Matrix (W → Fin 2) (W → Fin 2) ℂ}

/-- Retain the vacuum and one-particle blocks of a local reward. -/
def truncateReward (A : Matrix (W → Fin 2) (W → Fin 2) ℂ) :
    Matrix (W → Fin 2) (W → Fin 2) ℂ :=
  Matrix.of fun σ τ ↦ if weight σ ≤ 1 then A σ τ else 0

omit [DecidableEq W] in
theorem truncateReward_weight (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (σ τ : W → Fin 2) (h : weight σ ≠ weight τ) : truncateReward A σ τ = 0 := by
  simp [truncateReward, hA σ τ h]

omit [DecidableEq W] in
/-- Truncating to low occupations preserves positivity. -/
theorem truncateReward_nonneg (hp : 0 ≤ A)
    (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) : 0 ≤ truncateReward A := by
  classical
  let D : Matrix (W → Fin 2) (W → Fin 2) ℂ :=
    diagonal fun σ ↦ if weight σ ≤ 1 then 1 else 0
  have he : truncateReward A = Dᴴ * A * D := by
    ext σ τ
    unfold D
    rw [truncateReward, Matrix.of_apply, mul_diagonal, diagonal_conjTranspose,
      diagonal_mul, Pi.star_apply]
    by_cases h : weight σ = weight τ
    · simp only [h]
      split <;> simp
    simp [hA σ τ h]
  rw [nonneg_iff_posSemidef, he]
  exact (nonneg_iff_posSemidef.mp hp).conjTranspose_mul_mul_same D

omit [DecidableEq W] in
/-- Discarding the high blocks can only decrease the reward. -/
theorem truncateReward_le (hp : 0 ≤ A) (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) :
    truncateReward A ≤ A := by
  classical
  let D : Matrix (W → Fin 2) (W → Fin 2) ℂ :=
    diagonal fun σ ↦ if weight σ ≤ 1 then 0 else 1
  have he : A - truncateReward A = Dᴴ * A * D := by
    ext σ τ
    rw [Matrix.sub_apply, truncateReward, Matrix.of_apply]
    unfold D
    rw [mul_diagonal, diagonal_conjTranspose, diagonal_mul, Pi.star_apply]
    by_cases h : weight σ = weight τ
    · simp only [h]
      split <;> simp
    simp [hA σ τ h]
  rw [Matrix.le_iff, he]
  exact (nonneg_iff_posSemidef.mp hp).conjTranspose_mul_mul_same D

omit [DecidableEq W] in
theorem placeAlong_truncateReward_le (w : W ↪ V)
    (hp : 0 ≤ A) (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) :
    placeAlong (X := fun _ ↦ Fin 2) w (truncateReward A) ≤ placeAlong w A := by
  classical
  rw [Matrix.le_iff, ← placeAlong_sub]
  exact posSemidef_placeAlong _ (Matrix.le_iff.mp (truncateReward_le hp hA))

variable {e : W ↪ V} {x y : V}

omit [DecidableEq W] in
theorem pairConfig_restrict_zero (hx : x ∈ (univ.map e)ᶜ) (hy : y ∈ (univ.map e)ᶜ) :
    pairConfig x y ∘ e = 0 := by
  funext j
  have hx' : e j ≠ x := fun he ↦ mem_compl.mp hx (mem_map.mpr ⟨j, mem_univ _, he⟩)
  have hy' : e j ≠ y := fun he ↦ mem_compl.mp hy (mem_map.mpr ⟨j, mem_univ _, he⟩)
  simp [pairConfig_apply, hx', hy']

theorem pairConfig_restrict_one (i : W) (hy : y ∈ (univ.map e)ᶜ) :
    pairConfig (e i) y ∘ e = singleDown i := by
  funext j
  have hy' : e j ≠ y := fun he ↦ mem_compl.mp hy (mem_map.mpr ⟨j, mem_univ _, he⟩)
  simp [pairConfig_apply, hy', singleDown, e.injective.eq_iff]

theorem extend_pairConfig (i j : W) (hy : y ∈ (univ.map e)ᶜ) :
    Function.extend e (singleDown j) (pairConfig (e i) y) = pairConfig (e j) y := by
  funext p
  by_cases h : ∃ k, e k = p
  · obtain ⟨k, rfl⟩ := h
    rw [e.injective.extend_apply]
    exact (congrFun (pairConfig_restrict_one j hy) k).symm
  rw [Function.extend_apply' _ _ _ h]
  simp [pairConfig_apply, show p ≠ e i from fun he ↦ h ⟨_, he.symm⟩,
    show p ≠ e j from fun he ↦ h ⟨_, he.symm⟩]

/-- A pair spanning the window boundary. -/
theorem placeAlong_pairConfig_one (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (i : W) (hy : y ∈ (univ.map e)ᶜ) (ψ : (V → Fin 2) → ℂ) :
    (placeAlong (X := fun _ ↦ Fin 2) e (truncateReward A) *ᵥ ψ) (pairConfig (e i) y) =
      ∑ j, siteMatrix A i j * ψ (pairConfig (e j) y) := by
  rw [placeAlong_singleDown (truncateReward_weight hA) (pairConfig_restrict_one i hy)]
  simp only [extend_pairConfig _ _ hy, truncateReward, Matrix.of_apply,
    weight_singleDown, le_refl, ↓reduceIte, siteMatrix, submatrix_apply]

omit [DecidableEq W] in
/-- A pair entirely inside the window. -/
theorem placeAlong_pairConfig_two (A : Matrix (W → Fin 2) (W → Fin 2) ℂ)
    (e : W ↪ V) {i j : W} (h : i ≠ j) (ψ : (V → Fin 2) → ℂ) :
    (placeAlong (X := fun _ ↦ Fin 2) e (truncateReward A) *ᵥ ψ) (pairConfig (e i) (e j)) = 0 := by
  classical
  have he : pairConfig (e i) (e j) ∘ e = pairConfig i j := by
    funext p
    simp [pairConfig_apply, e.injective.eq_iff]
  have hw : weight (pairConfig i j) = 2 := by
    change (occupied (pairConfig i j)).card = _
    rw [occupied_pairConfig, card_pair h]
  rw [placeAlong_mulVec_apply, he]
  simp [truncateReward, hw]

end MPSTensor.Dicke
