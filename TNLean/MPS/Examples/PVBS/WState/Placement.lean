/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Windows

/-!
# One-particle compression of a translated interaction

Only the vacuum value and the one-particle matrix of the local
interaction can appear in its one-particle dispersion. No spatial
reflection or reality assumption is needed.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.Dicke

variable {V : Type*} [Fintype V] [DecidableEq V] {N L : ℕ} [NeZero N]
  {H K : Matrix (V → Fin 2) (V → Fin 2) ℂ}
  {A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ}

/-- Compression of a many-spin operator to the one-particle space
in site coordinates. -/
def siteMatrix (H : Matrix (V → Fin 2) (V → Fin 2) ℂ) : Matrix V V ℂ :=
  H.submatrix singleDown singleDown

theorem siteMatrix_mulVec (H : Matrix (V → Fin 2) (V → Fin 2) ℂ) (f : V → ℂ) (x : V) :
    (siteMatrix H *ᵥ f) x = (H *ᵥ oneMagnon f) (singleDown x) :=
  (dotProduct_oneMagnon (H (singleDown x)) f).symm

/-- Site order suffices to certify order in the full one-particle block. -/
theorem numberSector_one_le_of_siteMatrix (h : siteMatrix H ≤ siteMatrix K) :
    numberSector H 1 ≤ numberSector K 1 := by
  have he (σ : {σ : V → Fin 2 // (occupied σ).card = 1}) : ∃ i, σ.val = singleDown i :=
    (weight_eq_one_iff _).mp σ.property
  choose f hf using he
  have hv : singleDown ∘ f = Subtype.val := funext fun σ ↦ (hf σ).symm
  simpa only [numberSector, siteMatrix, submatrix_submatrix, hv] using submatrix_mono f h

theorem mulVec_oneMagnon (hH : ∀ σ τ, weight σ ≠ weight τ → H σ τ = 0) (f : V → ℂ) :
    H *ᵥ oneMagnon f = oneMagnon (siteMatrix H *ᵥ f) := by
  funext σ
  by_cases h : weight σ = 1
  · obtain ⟨i, rfl⟩ := (weight_eq_one_iff _).mp h
    rw [oneMagnon_singleDown, siteMatrix_mulVec]
  rw [oneMagnon_eq_zero_of_not_singleDown _ (not_exists.mp (mt (weight_eq_one_iff σ).mpr h)),
    mulVec, dotProduct_oneMagnon]
  exact sum_eq_zero fun i _ ↦ by rw [hH _ _ (by rwa [weight_singleDown]), zero_mul]

/-- Action on the uniform one-particle wave determines the action on
the corresponding projection. -/
theorem mul_stateProjection_one_of_siteMatrix (hH : ∀ σ τ, weight σ ≠ weight τ → H σ τ = 0)
    {E : ℝ} (he : siteMatrix H *ᵥ (fun _ ↦ 1) = fun _ ↦ (E : ℂ)) :
    H * stateProjection V 1 = E • stateProjection V 1 := by
  apply mul_stateProjection_of_mem_groundSpace
  rw [ManyBody.groundSpace, Module.End.mem_eigenspace_iff, state_one_eq_oneMagnon]
  ext σ
  change (H *ᵥ oneMagnon fun _ ↦ 1) σ = (E : ℂ) * oneMagnon (fun _ ↦ 1) σ
  rw [mulVec_oneMagnon hH, he, ← oneMagnon_smul]
  simp

omit [NeZero N] in
private theorem placeAlong_magnon (hL : L ≤ N)
    (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) (a x : Fin N) (f : Fin N → ℂ) :
    (placeAlong (X := fun _ ↦ Fin 2) (ringWindow hL a) A *ᵥ oneMagnon f) (singleDown x) =
      A 0 0 * f x + ∑ i, if ringWindow hL a i = x then
        (∑ j, siteMatrix A i j * f (ringWindow hL a j)) - A 0 0 * f x else 0 := by
  by_cases h : ∃ i, ringWindow hL a i = x
  · obtain ⟨i, rfl⟩ := h
    rw [placeAlong_singleDown hA (singleDown_restrict _ _)]
    simp only [extend_singleDown, oneMagnon_singleDown, (ringWindow hL a).injective.eq_iff,
      sum_ite_eq', mem_univ, ↓reduceIte, add_sub_cancel]
    rfl
  rw [placeAlong_vacuum hA (singleDown_restrict_of_outside (not_exists.mp h)), oneMagnon_singleDown]
  simp only [ite_eq_right (not_exists.mp h _), sum_const_zero, add_zero]

/-- Compression to one particle is a circular convolution, including
the local vacuum energy of every omitted term. -/
theorem siteMatrix_translationInvariant_mulVec (hL : L ≤ N)
    (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) (f : Fin N → ℂ) (x : Fin N) :
    (siteMatrix (Interaction.translationInvariant N A).hamiltonian *ᵥ f) x =
      ((N : ℂ) - L) * A 0 0 * f x +
        ∑ i, ∑ j, siteMatrix A i j * f (x - Fin.castLE hL i + Fin.castLE hL j) := by
  rw [siteMatrix_mulVec, Interaction.hamiltonian_translationInvariant_of_le _ hL,
    sum_mulVec, Finset.sum_apply]
  simp_rw [placeAlong_magnon hL hA]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_comm]
  have hi (i : Fin L) :
      (∑ a, if ringWindow hL a i = x then
        (∑ j, siteMatrix A i j * f (ringWindow hL a j)) - A 0 0 * f x else 0) =
        (∑ j, siteMatrix A i j * f (x - Fin.castLE hL i + Fin.castLE hL j)) - A 0 0 * f x := by
    simp only [ringWindow_apply, ← eq_sub_iff_add_eq, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [sum_congr rfl (fun i _ ↦ hi i), sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Exact reward on the uniform wave. -/
theorem siteMatrix_translationInvariant_one (hL : L ≤ N)
    (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) :
    siteMatrix (Interaction.translationInvariant N A).hamiltonian *ᵥ (fun _ ↦ 1) =
      fun _ ↦ ((N : ℂ) - L) * A 0 0 + ∑ i, ∑ j, siteMatrix A i j := by
  funext x
  simp only [siteMatrix_translationInvariant_mulVec hL hA, mul_one]

end MPSTensor.Dicke
