/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.ArbitraryPhysicalMixedInterpolation
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Endpoint.MixedEndpointBoundaryFactors
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointOpenKernel
public import TNLean.MPS.ParentHamiltonian.Interaction.LocalEquivalenceBounds
public import TNLean.MPS.ParentHamiltonian.Gap.BlockParentGap
public import TNLean.MPS.ParentHamiltonian.Gap.Filtration.SpectatorTransport
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointRightOpenTransport
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Endpoint.MixedEndpointPeriodicStates
public import TNLean.MPS.ParentHamiltonian.Deformation.IsometricDeformationSymmetry
public import TNLean.MPS.ParentHamiltonian.Gap.Comparison.CyclicWindowOpenHamiltonian
public import QICLean.Analysis.TensorProduct.EuclideanFiberwiseMap
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
public import QICLean.Spectral.Gap.PositiveComparisonGap
public import QICLean.ManyBody.Hamiltonian.KernelGap
public import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
public import TNLean.MPS.Operator.Interaction.GappedInteractionPath
public import TNLean.MPS.Symmetry.GappedPath.PhysicalIsometricGapTransport
public import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalEndpoints

/-!
# The mixed interaction for arbitrary physical alphabets

Polar decomposition restricts each one-site injective tensor to its occupied physical support. The
mixed interpolation of these support tensors is included in one common physical space, which
retains the original alphabets in orthogonal embeddings; the unused physical directions receive a
unit local penalty. The resulting interaction is positive, continuous through both endpoints, and
equal to the canonical two-site parent of the included tensor at interior parameters.

The ground spaces and the uniform gap are proved, for several blocks at once and with the full
alphabets, in `TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGap`.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563, Section 5, lines 1584–1601 and 1687–1692.
-/

@[expose] public section

open MPTensor

open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

open ManyBody

namespace MPSTensor
namespace MPOSymmetry

variable {d₀ d₁ D₀ D₁ N : ℕ}

/-- The actual mixed local interaction in the common enlarged physical space.
It is the support-coordinate interaction conjugated by the common inclusion,
with energy one on its unused two-site complement.
Source: arXiv:2203.12563, Section 5, lines 1584–1601 and 1690–1692. -/
noncomputable def arbitraryPhysicalMixedInteraction
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁) (γ : ℝ) :
    MPOTensor.ChainOperator ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) 2 :=
  isometricInteractionExtension
    (commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)
    (mixedEndpointParentInteraction (polarPosTensor A₀) (polarPosTensor A₁) γ)

/-- The enlarged mixed interaction is positive at every parameter.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem arbitraryPhysicalMixedInteraction_posSemidef
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁) (γ : ℝ) :
    (arbitraryPhysicalMixedInteraction A₀ A₁ γ).PosSemidef :=
  isometricInteractionExtension_posSemidef _
    (commonFixedPointInclusion_isometry _ d₀ d₁)
    (posSemidef_mixedEndpointParentInteraction _ _ γ)

/-- For arbitrary injective physical alphabets, the actual enlarged local
interactions vary continuously through both rank-changing endpoints.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem continuous_arbitraryPhysicalMixedInteraction [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (h₀ : Kraus.IsInjective A₀) (h₁ : Kraus.IsInjective A₁) :
    Continuous (arbitraryPhysicalMixedInteraction A₀ A₁) := by
  let T := (Matrix.piKronecker fun _ : Fin 2 ↦ (commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀
      d₁))
  change Continuous (fun γ => 1 - T *
    (1 - mixedEndpointParentInteraction (polarPosTensor A₀) (polarPosTensor A₁) γ) * Tᴴ)
  exact continuous_const.sub
    ((continuous_const.matrix_mul (continuous_const.sub
      (continuous_mixedEndpointParentInteraction _ _
        (isInjective_polarPosTensor h₀) (isInjective_polarPosTensor h₁)
        (NeZero.pos D₀) (NeZero.pos D₁)))).matrix_mul
      continuous_const)

/-- In the open interval the enlarged interaction is the canonical two-site
parent of the actual enlarged mixed tensor. This equality is not claimed
at either endpoint. Source: arXiv:2203.12563, Section 5, line 1692. -/
theorem arbitraryPhysicalMixedInteraction_eq_parent_of_mem_Ioo
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    arbitraryPhysicalMixedInteraction A₀ A₁ γ =
      LinearMap.toMatrix'
        (parentInteraction (arbitraryPhysicalMixedInterpolation A₀ A₁ γ) 2) := by
  rw [arbitraryPhysicalMixedInterpolation,
    parentInteraction_matrix_rotatePhysical_eq_isometricInteractionExtension _
      (commonFixedPointInclusion_isometry _ d₀ d₁)]
  unfold arbitraryPhysicalMixedInteraction
  rw [mixedEndpointParentInteraction_eq_toMatrix'_parentInteraction _ _ hγ]

/-- An operator that commutes with the enlarged mixed interaction at every
parameter of the open interval commutes with it on the closed interval,
including both endpoints, because the interaction is continuous there.
Source: arXiv:2203.12563, Section 5, lines 1689–1692. -/
theorem arbitraryPhysicalMixedInteraction_commute_of_forall_mem_Ioo
    [NeZero D₀] [NeZero D₁] (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    {B : MPOTensor.ChainOperator ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) 2}
    (hB : ∀ γ ∈ Set.Ioo (0 : ℝ) 1, Commute (arbitraryPhysicalMixedInteraction A₀ A₁ γ) B)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    Commute (arbitraryPhysicalMixedInteraction A₀ A₁ γ) B := by
  have hf := continuous_arbitraryPhysicalMixedInteraction A₀ A₁ hInj₀ hInj₁
  have hclosed : IsClosed {t : ℝ | arbitraryPhysicalMixedInteraction A₀ A₁ t * B =
      B * arbitraryPhysicalMixedInteraction A₀ A₁ t} :=
    isClosed_eq (hf.matrix_mul continuous_const) (continuous_const.matrix_mul hf)
  rw [← closure_Ioo (zero_ne_one' ℝ)] at hγ
  exact closure_minimal (fun t ht ↦ (hB t ht).eq) hclosed hγ

end MPOSymmetry
end MPSTensor
