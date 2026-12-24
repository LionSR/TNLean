/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Endpoint.MixedEndpointSwap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Endpoint.RingEndpointComparison
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Endpoint.MixedEndpointRightComparison
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Endpoint.MixedEndpointProjectorComparison
import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# Periodic comparison at the second mixed endpoint

Instantiates the shared periodic three-term comparison engine of `RingEndpointComparison` at
parameter one, using the sector-exchanged local bounds of `MixedEndpointRightComparison`, and
combines both endpoints into a uniform two-endpoint spectral gap over all rings `N ≥ 2`.

Source: arXiv:2203.12563, Section 5, lines 1690–1692.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace MPSTensor
namespace MPOSymmetry

open scoped MatrixOrder
open ManyBody.Interaction (translationInvariant)

variable {N D₀ D₁ : ℕ}

/-- One term of the embedded second-endpoint parent interaction on the ring is at most three
adjacent translates of the extended interaction.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem parentRingInteraction_mixedEndpointRightTensor_term_le_three_extended
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hN : 2 ≤ N) (i : Fin N) :
    haveI : NeZero N := ⟨by omega⟩;
    (parentRingInteraction (mixedEndpointRightTensor A₁ D₀) 2 N).term i ≤
      (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 1)).term i +
      (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 1)).term
        ((finRotate N).symm i) +
      (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 1)).term (finRotate N i) :=
  parentRingInteraction_term_le_three_of_diagonal_bounds
    (mixedEndpointRightTensor A₁ D₀) (mixedEndpointParentInteraction A₀ A₁ 1)
    (fun q => bondInterpolationWeight D₀ D₁ 0 (finProdFinEquiv.symm q).1)
    (fun q => bondInterpolationWeight D₀ D₁ 0 (finProdFinEquiv.symm q).2)
    (parentInteraction_mixedEndpointRightTensor_le A₀ A₁)
    (mixedEndpoint_rowSector_one_le_parentInteraction_one A₀ A₁)
    (mixedEndpoint_columnSector_zero_le_parentInteraction_one A₀ A₁)
    hN i

/-- Factor-three Hamiltonian comparison `H′ ≤ K ≤ 3 H′` at the second mixed endpoint on any ring
`N ≥ 2`. Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem mixedEndpoint_hamiltonian_translationInvariant_one_comparison
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 1)).hamiltonian ≤
        (parentRingInteraction (mixedEndpointRightTensor A₁ D₀) 2 N).hamiltonian ∧
      (parentRingInteraction (mixedEndpointRightTensor A₁ D₀) 2 N).hamiltonian ≤
        (3 : ℂ) •
          (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 1)).hamiltonian :=
  (hamiltonian_translationInvariant_three_comparison (mixedEndpointRightTensor A₁ D₀)
    (mixedEndpointParentInteraction A₀ A₁ 1) (posSemidef_mixedEndpointParentInteraction A₀ A₁ 1)
    (mixedEndpointParentInteraction_one_le_parentInteraction A₀ A₁) hN
    (parentRingInteraction_mixedEndpointRightTensor_term_le_three_extended A₀ A₁ hN)).1

/-- Kernel equality at the second mixed endpoint on any ring `N ≥ 2`.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem mixedEndpoint_ker_hamiltonian_translationInvariant_one_eq
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin
      (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 1)).hamiltonian) =
      LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction (mixedEndpointRightTensor A₁ D₀) 2 N).hamiltonian) :=
  (hamiltonian_translationInvariant_three_comparison (mixedEndpointRightTensor A₁ D₀)
    (mixedEndpointParentInteraction A₀ A₁ 1) (posSemidef_mixedEndpointParentInteraction A₀ A₁ 1)
    (mixedEndpointParentInteraction_one_le_parentInteraction A₀ A₁) hN
    (parentRingInteraction_mixedEndpointRightTensor_term_le_three_extended A₀ A₁ hN)).2.1

/-- Spectral-gap transfer `δ ↦ δ / 3` at the second mixed endpoint on any ring `N ≥ 2`.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem mixedEndpoint_hamiltonian_translationInvariant_one_gap
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hN : 2 ≤ N) {δ : ℝ}
    (hGap : haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (parentRingInteraction (mixedEndpointRightTensor A₁ D₀) 2 N).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ) :
    haveI : NeZero N := ⟨by omega⟩;
    ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
      (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 1)).hamiltonian) μ →
      μ = 0 ∨ ((δ / 3 : ℝ) : ℂ) ≤ μ :=
  (hamiltonian_translationInvariant_three_comparison (mixedEndpointRightTensor A₁ D₀)
    (mixedEndpointParentInteraction A₀ A₁ 1) (posSemidef_mixedEndpointParentInteraction A₀ A₁ 1)
    (mixedEndpointParentInteraction_one_le_parentInteraction A₀ A₁) hN
    (parentRingInteraction_mixedEndpointRightTensor_term_le_three_extended A₀ A₁ hN)).2.2 hGap

/-- Unique embedded periodic MPS ground line at an injective second endpoint on any ring `N ≥ 2`.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem mixedEndpoint_groundSpace_hamiltonian_translationInvariant_one_eq_span [NeZero D₁]
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hA₁ : Kraus.IsInjective A₁) (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    ManyBody.groundSpace
        (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 1)).hamiltonian 0 =
        ℂ ∙ mpvState (mixedEndpointRightTensor A₁ D₀) N ∧
      mpvState (mixedEndpointRightTensor A₁ D₀) N ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  rw [ManyBody.groundSpace_zero,
    mixedEndpoint_ker_hamiltonian_translationInvariant_one_eq A₀ A₁ hN,
    ← ManyBody.groundSpace_zero]
  exact groundSpace_unique_periodic
    (isInjective_mixedEndpointRightTensor A₁ hA₁ D₀) (by decide) hN

/-- Uniform spectral gap at an injective second mixed endpoint over all rings `N ≥ 2`.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem exists_uniform_isGapped_mixedEndpoint_hamiltonian_translationInvariant_one [NeZero D₁]
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hA₁ : Kraus.IsInjective A₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped
        (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 1)).hamiltonian 0 δ :=
  exists_uniform_isGapped_hamiltonian_translationInvariant_of_three_comparison
    (mixedEndpointRightTensor A₁ D₀) (isInjective_mixedEndpointRightTensor A₁ hA₁ D₀)
    (mixedEndpointParentInteraction A₀ A₁ 1) (posSemidef_mixedEndpointParentInteraction A₀ A₁ 1)
    (mixedEndpointParentInteraction_one_le_parentInteraction A₀ A₁)
    (fun _ hN => parentRingInteraction_mixedEndpointRightTensor_term_le_three_extended A₀ A₁ hN)

/-- One strictly positive gap works for both extended endpoint Hamiltonians on every ring `N ≥ 2`.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem exists_uniform_isGapped_mixedEndpoint_hamiltonian_translationInvariant_endpoints
    [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, p = 0 ∨ p = 1 → ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped
        (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ p)).hamiltonian 0 δ := by
  obtain ⟨δ₀, hδ₀, hGap₀⟩ :=
    exists_uniform_isGapped_mixedEndpoint_hamiltonian_translationInvariant A₀ A₁ hA₀
  obtain ⟨δ₁, hδ₁, hGap₁⟩ :=
    exists_uniform_isGapped_mixedEndpoint_hamiltonian_translationInvariant_one A₀ A₁ hA₁
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  rintro p (rfl | rfl) N hN
  · exact (hGap₀ N hN).mono (min_le_left δ₀ δ₁)
  · exact (hGap₁ N hN).mono (min_le_right δ₀ δ₁)

end MPOSymmetry
end MPSTensor
