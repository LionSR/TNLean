/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStatePairs
public import TNLean.MPS.ParentHamiltonian.Interaction.RingCoordinates
public import TNLean.MPS.ParentHamiltonian.Gap.SiteExtension.OneMagnon
public import TNLean.MPS.ParentHamiltonian.Gap.Fermion.TwoParticle

/-!
# Local sectors of a spin window

Block diagonal terms act on a window by fixing its exterior and
varying the inside configuration at the original particle number.
These formulas apply to arbitrary placements, including windows
that wrap around the ring.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.Dicke

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  {w : W ↪ V} {σ : V → Fin 2} {i : W}
  {A : Matrix (W → Fin 2) (W → Fin 2) ℂ}

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem extend_restrict (w : W ↪ V) (σ : V → Fin 2) :
    Function.extend w (σ ∘ w) σ = σ := by
  funext x
  by_cases h : ∃ j, w j = x
  · obtain ⟨j, rfl⟩ := h
    exact w.injective.extend_apply _ _ j
  exact Function.extend_apply' _ _ _ h

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
theorem restrict_extend (w : W ↪ V) (σ : V → Fin 2) (τ : W → Fin 2) :
    Function.extend w τ σ ∘ w = τ :=
  funext (w.injective.extend_apply _ _)

theorem weight_singleDown (x : V) : weight (singleDown x) = 1 :=
  (weight_eq_one_iff _).mpr ⟨x, rfl⟩

omit [Fintype V] [Fintype W] in
theorem singleDown_restrict (w : W ↪ V) (i : W) : singleDown (w i) ∘ w = singleDown i := by
  ext j
  simp [singleDown, w.injective.eq_iff]

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem singleDown_restrict_of_outside {x : V} (hx : ∀ j, w j ≠ x) :
    singleDown x ∘ w = 0 := by
  ext j
  simp [singleDown, hx j]

omit [Fintype V] [Fintype W] in
theorem extend_singleDown (w : W ↪ V) (i j : W) :
    Function.extend w (singleDown j) (singleDown (w i)) = singleDown (w j) := by
  funext x
  by_cases h : ∃ p, w p = x
  · obtain ⟨p, rfl⟩ := h
    rw [w.injective.extend_apply]
    exact (congrFun (singleDown_restrict w j) p).symm
  rw [Function.extend_apply' _ _ _ h]
  simp [singleDown, show x ≠ w i from fun he ↦ h ⟨i, he.symm⟩,
    show x ≠ w j from fun he ↦ h ⟨j, he.symm⟩]

omit [DecidableEq W] in
/-- A local number conservation law holds for every embedding. -/
theorem weight_placeAlong (w : W ↪ V) (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (σ τ : V → Fin 2) (h : weight σ ≠ weight τ) :
    placeAlong (X := fun _ ↦ Fin 2) w A σ τ = 0 := by
  rw [placeAlong_apply]
  split
  · next ho => exact hA _ _ (mt (weight_eq_iff_comp w ho).mpr h)
  rfl

theorem weight_translationInvariant {N L : ℕ} [NeZero N] (hL : L ≤ N)
    {A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ}
    (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (σ τ : Fin N → Fin 2) (h : weight σ ≠ weight τ) :
    (Interaction.translationInvariant N A).hamiltonian σ τ = 0 := by
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hL, Matrix.sum_apply]
  exact sum_eq_zero fun _ _ ↦ weight_placeAlong _ hA _ _ h

omit [DecidableEq W] in
/-- Action of a number-conserving term on an empty window. -/
theorem placeAlong_vacuum (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (hσ : σ ∘ w = 0) (x : (V → Fin 2) → ℂ) :
    (placeAlong (X := fun _ ↦ Fin 2) w A *ᵥ x) σ = A 0 0 * x σ := by
  classical
  rw [placeAlong_mulVec_apply, hσ, sum_eq_single (0 : W → Fin 2)]
  · rw [show Function.extend w (0 : W → Fin 2) σ = σ by rw [← hσ, extend_restrict]]
  · intro τ _ hτ
    rw [hA _ _ (by
      rw [(weight_eq_zero_iff _).mpr rfl, ne_comm, ne_eq, weight_eq_zero_iff]
      exact hτ), zero_mul]
  simp

/-- Action of a number-conserving term on a singly occupied window. -/
theorem placeAlong_singleDown (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (hσ : σ ∘ w = singleDown i) (x : (V → Fin 2) → ℂ) :
    (placeAlong (X := fun _ ↦ Fin 2) w A *ᵥ x) σ =
      ∑ j, A (singleDown i) (singleDown j) * x (Function.extend w (singleDown j) σ) := by
  rw [placeAlong_mulVec_apply, hσ]
  let e : W ↪ (W → Fin 2) := ⟨singleDown, singleDown_injective⟩
  rw [← sum_subset (subset_univ (univ.map e)) (by
    intro τ _ hτ
    rw [hA _ _ (by
      rw [weight_singleDown, ne_comm, ne_eq, weight_eq_one_iff]
      exact fun ⟨j, hj⟩ ↦ hτ (mem_map.mpr ⟨j, mem_univ _, hj.symm⟩)), zero_mul]), sum_map]
  rfl

end MPSTensor.Dicke
