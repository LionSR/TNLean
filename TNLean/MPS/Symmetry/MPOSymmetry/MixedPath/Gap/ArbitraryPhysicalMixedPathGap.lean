/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.ArbitraryPhysicalMixedInterpolation
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointOpenGap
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
# The mixed path for arbitrary physical alphabets

Polar decomposition restricts each one-site injective tensor to its occupied
physical support without changing its periodic state after the polar inclusion.
The mixed interpolation of these support tensors is included in one common
physical space, retaining the full original alphabets in orthogonal embeddings.
The unused physical directions receive a unit local penalty.

The actual extended interactions are continuous through the endpoints. Their
periodic kernels are exactly the lines of the included mixed periodic vectors,
and one positive gap works for every parameter and every ring of length at
least two. No gap, kernel identification, or continuity conclusion is assumed.
The endpoint interactions use the extended supports; they are not asserted to
be the canonical endpoint projections. Attaching canonical endpoint comparison
paths and constructing a common MPO symmetry are separate questions.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563, Section 5,
lines 1584–1601 and 1687–1692.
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

/-- The enlarged periodic kernel is exactly the line of the actual mixed
periodic vector, including both endpoints. Neither kernel equality nor a
limiting-state hypothesis is supplied.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem arbitraryPhysicalMixedInteraction_groundSpace_eq_span_mpv
    [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (h₀ : Kraus.IsInjective A₀) (h₁ : Kraus.IsInjective A₁)
    (γ : unitInterval) (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩; LinearMap.ker (Matrix.toEuclideanLin
      (Interaction.translationInvariant N
        (arbitraryPhysicalMixedInteraction A₀ A₁ γ)).hamiltonian) =
      Submodule.span ℂ {(WithLp.toLp 2
        (mpv (N := N) (arbitraryPhysicalMixedInterpolation A₀ A₁ γ)))} := by
  have : NeZero N := ⟨by omega⟩
  rw [arbitraryPhysicalMixedInteraction,
    isometricInteractionExtension_ker_eq_map_of_posSemidef _
      (commonFixedPointInclusion_isometry _ d₀ d₁)
      (posSemidef_mixedEndpointParentInteraction _ _ γ) hN,
    mixedEndpoint_periodic_ker_eq_range_periodicMpvLineMap _ _
      (isInjective_polarPosTensor h₀) (isInjective_polarPosTensor h₁) γ hN]
  have hline := ContinuousLinearMap.range_smulRight_apply
    (by norm_num : (1 : ℂ →L[ℂ] ℂ) ≠ 0)
    (WithLp.toLp 2 (mpv (N := N)
      (mixedEndpointInterpolation (polarPosTensor A₀) (polarPosTensor A₁) γ)))
  simp only [show (periodicMpvLineMap
      (mixedEndpointInterpolation (polarPosTensor A₀) (polarPosTensor A₁) γ) N).range =
      Submodule.span ℂ {(WithLp.toLp 2 (mpv (N := N)
        (mixedEndpointInterpolation (polarPosTensor A₀) (polarPosTensor A₁) γ)))}
      from hline,
    Submodule.map_span, Set.image_singleton,
    toEuclideanLin_piKronecker_mpv_rotatePhysical,
    arbitraryPhysicalMixedInterpolation]

/-- The ground space of the actual enlarged path is one-dimensional on the
whole closed interval, including the two-site ring and both endpoints.
Source: arXiv:2203.12563, Section 5, lines 1690–1692. -/
theorem arbitraryPhysicalMixedInteraction_groundSpace_finrank
    [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (h₀ : Kraus.IsInjective A₀) (h₁ : Kraus.IsInjective A₁)
    (γ : unitInterval) (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩; Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (Interaction.translationInvariant N
        (arbitraryPhysicalMixedInteraction A₀ A₁ γ)).hamiltonian)) = 1 := by
  have : NeZero N := ⟨by omega⟩
  rw [arbitraryPhysicalMixedInteraction_groundSpace_eq_span_mpv A₀ A₁ h₀ h₁ γ hN]
  apply finrank_span_singleton
  intro hzero
  apply mpv_arbitraryPhysicalMixedInterpolation_ne_zero A₀ A₁ h₀ h₁ γ hN
  exact congrArg WithLp.ofLp hzero

/-- One positive gap works for the actual enlarged mixed path on the entire
closed interval and all periodic lengths at least two: every periodic Hamiltonian
is gapped above its zero ground energy, whose eigenspace is the line of the
periodic vector. Polar support injectivity, local positivity, and the
support-path gap are all derived from the original endpoint tensors. The chosen
lower bound is the minimum of the support-path gap and the unit unused-space
penalty. Source: arXiv:2203.12563, Section 5, lines 1584–1601 and 1687–1692. -/
theorem exists_uniform_arbitraryPhysicalMixed_periodic_path_gap
    [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (h₀ : Kraus.IsInjective A₀) (h₁ : Kraus.IsInjective A₁) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ N : ℕ, ∀ hN : 2 ≤ N,
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N
        (arbitraryPhysicalMixedInteraction A₀ A₁ γ)).hamiltonian 0 δ := by
  obtain ⟨δ, hδ, hgap⟩ :=
    exists_uniform_isGapped_mixedEndpoint_hamiltonian_translationInvariant_path
    (polarPosTensor A₀) (polarPosTensor A₁)
    (isInjective_polarPosTensor h₀) (isInjective_polarPosTensor h₁)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, min_le_right _ _, ?_⟩
  intro γ N hN
  have : NeZero N := ⟨by omega⟩
  let h := mixedEndpointParentInteraction (polarPosTensor A₀) (polarPosTensor A₁) γ
  have hA : h.PosSemidef := posSemidef_mixedEndpointParentInteraction _ _ γ
  refine ⟨fun hbot ↦ ?_, ?_⟩
  · have hdim := arbitraryPhysicalMixedInteraction_groundSpace_finrank A₀ A₁ h₀ h₁ γ hN
    rw [← groundSpace_zero, hbot, finrank_bot] at hdim
    exact zero_ne_one hdim
  · intro μ hμ
    have hμ' := isometricInteractionExtension_eigenvalue_gap _
      (commonFixedPointInclusion_isometry _ d₀ d₁) hA hN
      (isGapped_zero_iff.mp (hgap γ N hN)).2 μ hμ
    simpa only [Complex.ofReal_zero, zero_add] using hμ'

end MPOSymmetry
end MPSTensor
