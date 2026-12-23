/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.ArbitraryPhysicalEndpointAttachment
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointFusionAdjoint
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointMPONormality

/-!
# Endpoint parent compatibility, attachment commutation, and normality of the mixed MPO

This module supplies the local symmetry and normality bridges needed to attach the
actual embedded canonical endpoint parents to the arbitrary-alphabet mixed path of
Garre-Rubio, Lootens, and Molnár (`arXiv:2203.12563v3`, Section 5):

1. **Exact action on embedded original endpoint tensors:** the common mixed operator
   `arbitraryPhysicalMixedMPO` acts by an exact biorthogonal decomposition on both
   fully embedded original endpoint tensors
   `rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀` and
   `rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁`.
2. **Commutation along canonical-parent attachments:** whenever the two-site boundary
   ranges of the common MPO family are union-adjoint-closed (in particular under
   `DualEndpointGaugeData`, scalar-Gram multiplicity-one periodic adjoint duality, or
   the arbitrary-multiplicity unit-channel `actionLMatrix` criterion), both embedded
   canonical endpoint parents and both affine attachments
   `arbitraryPhysicalEndpointAttachment A₀ A₁ right t` commute with every periodic
   common MPO on every ring of length `N ≥ 2`.
3. **Normality of `arbitraryPhysicalMixedMPO`:** isometric physical coordinate changes
   preserve `k`-site injectivity, lifting 3-site injectivity (and 1-site injectivity
   when `m = 1`) from `mixedEndpointMPO` to `arbitraryPhysicalMixedMPO`.

**Scope restriction (adjoint closure and support injectivity):** periodic commutation
of the canonical endpoint parents and attachments requires union adjoint closure of
the common MPO family's two-site boundary range (refuted without it in
`MixedEndpointAdjointObstruction`); normality uses injectivity of the
polar-support-compressed endpoint operators. See
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex` and
`docs/paper-gaps/glm23_mixed_operator_one_site_injectivity.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, `REsubmission.tex`,
Section 5 (`defphase`, lines 1240–1331 and 1582–1692).
-/

open MPTensor ManyBody
open scoped Matrix MatrixOrder ComplexOrder BigOperators
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis changePhysicalBasis_apply_eq_sum)

namespace MPSTensor
namespace MPOSymmetry

/-! ### Exact action of the common mixed MPO on embedded endpoint tensors -/

section EndpointCompatibility

variable {d₀ d₁ D₀ D₁ χ₀ χ₁ m : ℕ}

private def leftSectorAnalysis
    (V₀ : Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ) :
    Matrix (Fin D₀) (Fin ((χ₀ + χ₁) * D₀)) ℂ :=
  fun r a =>
    match finSumFinEquiv.symm (finProdFinEquiv.symm a).1 with
    | .inl α => V₀ r (finProdFinEquiv (α, (finProdFinEquiv.symm a).2))
    | .inr _ => 0

private def leftSectorSynthesis
    (W₀ : Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ) :
    Matrix (Fin ((χ₀ + χ₁) * D₀)) (Fin D₀) ℂ :=
  fun a r =>
    match finSumFinEquiv.symm (finProdFinEquiv.symm a).1 with
    | .inl α => W₀ (finProdFinEquiv (α, (finProdFinEquiv.symm a).2)) r
    | .inr _ => 0

private def rightSectorAnalysis
    (V₁ : Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ) :
    Matrix (Fin D₁) (Fin ((χ₀ + χ₁) * D₁)) ℂ :=
  fun r a =>
    match finSumFinEquiv.symm (finProdFinEquiv.symm a).1 with
    | .inl _ => 0
    | .inr α => V₁ r (finProdFinEquiv (α, (finProdFinEquiv.symm a).2))

private def rightSectorSynthesis
    (W₁ : Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ) :
    Matrix (Fin ((χ₀ + χ₁) * D₁)) (Fin D₁) ℂ :=
  fun a r =>
    match finSumFinEquiv.symm (finProdFinEquiv.symm a).1 with
    | .inl _ => 0
    | .inr α => W₁ (finProdFinEquiv (α, (finProdFinEquiv.symm a).2)) r

private theorem leftSectorAnalysis_mul_synthesis
    (V₀ : Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (W₀ : Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ) :
    leftSectorAnalysis (χ₁ := χ₁) V₀ * leftSectorSynthesis (χ₁ := χ₁) W₀ = V₀ * W₀ := by
  ext r s
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [leftSectorAnalysis, leftSectorSynthesis, Equiv.symm_apply_apply,
    zero_mul, Finset.sum_const_zero, add_zero]
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

private theorem rightSectorAnalysis_mul_synthesis
    (V₁ : Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₁ : Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ) :
    rightSectorAnalysis (χ₀ := χ₀) V₁ * rightSectorSynthesis (χ₀ := χ₀) W₁ = V₁ * W₁ := by
  ext r s
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp only [rightSectorAnalysis, rightSectorSynthesis, Equiv.symm_apply_apply,
    zero_mul, Finset.sum_const_zero, zero_add]
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

private theorem isBiorthogonalDecomposition_mixedEndpointMPO_leftTensor
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (B₀ : MPSTensor (D₀ * D₀) D₀)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ B₀)
      (fun _ : Fin m => B₀) V₀ W₀) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁)
        (mixedEndpointLeftTensor B₀ D₁))
      (fun _ : Fin m => mixedEndpointLeftTensor B₀ D₁)
      (fun μ => leftSectorAnalysis (V₀ μ))
      (fun μ => leftSectorSynthesis (W₀ μ)) where
  retract μ := by rw [leftSectorAnalysis_mul_synthesis, h₀.retract μ]
  orthogonal μ ν hμν := by rw [leftSectorAnalysis_mul_synthesis, h₀.orthogonal μ ν hμν]
  letter p := by
    obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective p
    ext a b
    obtain ⟨⟨α, i⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨β, j⟩, rfl⟩ := finProdFinEquiv.surjective b
    obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
    obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
    rw [MPOTensor.actTensor_apply_finProdFinEquiv,
      ← (mixedEndpointPhysicalEquiv D₀ D₁).sum_comp, Fintype.sum_prod_type]
    have hLeft (k l : Fin D₀ ⊕ Fin D₁) :
        mixedEndpointLeftTensor B₀ D₁ (mixedEndpointPhysicalEquiv D₀ D₁ (k, l)) =
          match k, l with
          | .inl k, .inl l => B₀ (finProdFinEquiv (k, l))
          | _, _ => 0 := by
      cases k <;> cases l <;>
        simp [mixedEndpointLeftTensor, mixedEndpointPhysicalEquiv]
    simp only [mixedEndpointMPO_physicalEquiv, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      hLeft, Matrix.sum_apply, Matrix.mul_apply, leftSectorSynthesis, leftSectorAnalysis]
    rcases r with r | r <;> rcases s with s | s <;> rcases α with α | α <;> rcases β with β | β
    · simp only [Fintype.sum_sum_type, mixedEndpointMPOLetter_inl_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      have hlet := congrFun (congrFun (h₀.letter (finProdFinEquiv (r, s)))
        (finProdFinEquiv (α, i))) (finProdFinEquiv (β, j))
      rw [MPOTensor.actTensor_apply_finProdFinEquiv,
        ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at hlet
      simpa only [Matrix.sum_apply, Matrix.mul_apply] using hlet
    all_goals
      simp only [Fintype.sum_sum_type, mixedEndpointMPOLetter_inl_fst_inr,
        mixedEndpointMPOLetter_inr_fst_inl,
        mixedEndpointMPOLetter_inl_snd_inr, mixedEndpointMPOLetter_inr_snd_inl,
        mixedEndpointMPOLetter_inl_inl,
        mixedEndpointMPOLetter_inr_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]

private theorem isBiorthogonalDecomposition_mixedEndpointMPO_rightTensor
    (T₀ : MPOTensor (D₀ * D₀) χ₀) (T₁ : MPOTensor (D₁ * D₁) χ₁)
    (B₁ : MPSTensor (D₁ * D₁) D₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ B₁)
      (fun _ : Fin m => B₁) V₁ W₁) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor (mixedEndpointMPO T₀ T₁ V₀ V₁ W₀ W₁)
        (mixedEndpointRightTensor B₁ D₀))
      (fun _ : Fin m => mixedEndpointRightTensor B₁ D₀)
      (fun μ => rightSectorAnalysis (V₁ μ))
      (fun μ => rightSectorSynthesis (W₁ μ)) where
  retract μ := by rw [rightSectorAnalysis_mul_synthesis, h₁.retract μ]
  orthogonal μ ν hμν := by rw [rightSectorAnalysis_mul_synthesis, h₁.orthogonal μ ν hμν]
  letter p := by
    obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective p
    ext a b
    obtain ⟨⟨α, i⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨β, j⟩, rfl⟩ := finProdFinEquiv.surjective b
    obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
    obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
    rw [MPOTensor.actTensor_apply_finProdFinEquiv,
      ← (mixedEndpointPhysicalEquiv D₀ D₁).sum_comp, Fintype.sum_prod_type]
    have hRight (k l : Fin D₀ ⊕ Fin D₁) :
        mixedEndpointRightTensor B₁ D₀ (mixedEndpointPhysicalEquiv D₀ D₁ (k, l)) =
          match k, l with
          | .inr k, .inr l => B₁ (finProdFinEquiv (k, l))
          | _, _ => 0 := by
      cases k <;> cases l <;>
        simp [mixedEndpointRightTensor_apply, mixedEndpointPhysicalEquiv]
    simp only [mixedEndpointMPO_physicalEquiv, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      hRight, Matrix.sum_apply, Matrix.mul_apply, rightSectorSynthesis, rightSectorAnalysis]
    rcases r with r | r <;> rcases s with s | s <;> rcases α with α | α <;> rcases β with β | β
    case inr.inr.inr.inr =>
      simp only [Fintype.sum_sum_type, mixedEndpointMPOLetter_inr_inr,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
      have hlet := congrFun (congrFun (h₁.letter (finProdFinEquiv (r, s)))
        (finProdFinEquiv (α, i))) (finProdFinEquiv (β, j))
      rw [MPOTensor.actTensor_apply_finProdFinEquiv,
        ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at hlet
      simpa only [Matrix.sum_apply, Matrix.mul_apply] using hlet
    all_goals
      simp only [Fintype.sum_sum_type, mixedEndpointMPOLetter_inl_fst_inr,
        mixedEndpointMPOLetter_inr_fst_inl,
        mixedEndpointMPOLetter_inl_snd_inr, mixedEndpointMPOLetter_inr_snd_inl,
        mixedEndpointMPOLetter_inl_inr,
        mixedEndpointMPOLetter_inr_inr,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
        add_zero]

/-- The common mixed MPO acts by an exact biorthogonal decomposition on the fully embedded
original left endpoint tensor `rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1584–1665. -/
theorem isBiorthogonalDecomposition_arbitraryPhysicalMixedMPO_commonPhysicalEmbeddingLeft
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀)
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ A₀)
      (fun _ : Fin m => A₀) V₀ W₀) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁)
        (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀))
      (fun _ : Fin m => rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀)
      (fun μ => leftSectorAnalysis (V₀ μ))
      (fun μ => leftSectorSynthesis (W₀ μ)) := by
  have hsq := isBiorthogonalDecomposition_mixedEndpointMPO_leftTensor
    (polarSupportMPO A₀ T₀) (polarSupportMPO A₁ T₁) (polarPosTensor A₀)
    V₀ V₁ W₀ W₁ (isBiorthogonalDecomposition_polarSupportMPO h₀)
  have hJ : rotatePhysical (commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)ᴴ
      (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀) =
        mixedEndpointLeftTensor (polarPosTensor A₀) D₁ := by
    rw [← rotatePhysical_mixedEndpointLeftTensor_polarPosTensor d₁ D₁ hInj₀,
      rotatePhysical_rotatePhysical, commonFixedPointInclusion_isometry, rotatePhysical_one]
  rw [← rotatePhysical_mixedEndpointLeftTensor_polarPosTensor d₁ D₁ hInj₀]
  have hsq' : IsBiorthogonalDecomposition
      (MPOTensor.actTensor
        (mixedEndpointMPO (polarSupportMPO A₀ T₀) (polarSupportMPO A₁ T₁) V₀ V₁ W₀ W₁)
        (rotatePhysical (commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)ᴴ
          (rotatePhysical (commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)
            (mixedEndpointLeftTensor (polarPosTensor A₀) D₁))))
      (fun _ : Fin m => mixedEndpointLeftTensor (polarPosTensor A₀) D₁)
      (fun μ => leftSectorAnalysis (V₀ μ))
      (fun μ => leftSectorSynthesis (W₀ μ)) := by
    rw [rotatePhysical_mixedEndpointLeftTensor_polarPosTensor d₁ D₁ hInj₀, hJ]
    exact hsq
  exact hsq'.actTensor_changePhysicalBasis _ _ _

/-- The common mixed MPO acts by an exact biorthogonal decomposition on the fully embedded
original right endpoint tensor `rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1584–1665. -/
theorem isBiorthogonalDecomposition_arbitraryPhysicalMixedMPO_commonPhysicalEmbeddingRight
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hInj₁ : Kraus.IsInjective A₁)
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ A₁)
      (fun _ : Fin m => A₁) V₁ W₁) :
    IsBiorthogonalDecomposition
      (MPOTensor.actTensor (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁)
        (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁))
      (fun _ : Fin m => rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁)
      (fun μ => rightSectorAnalysis (V₁ μ))
      (fun μ => rightSectorSynthesis (W₁ μ)) := by
  have hsq := isBiorthogonalDecomposition_mixedEndpointMPO_rightTensor
    (polarSupportMPO A₀ T₀) (polarSupportMPO A₁ T₁) (polarPosTensor A₁)
    V₀ V₁ W₀ W₁ (isBiorthogonalDecomposition_polarSupportMPO h₁)
  have hJ : rotatePhysical (commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)ᴴ
      (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁) =
        mixedEndpointRightTensor (polarPosTensor A₁) D₀ := by
    rw [← rotatePhysical_mixedEndpointRightTensor_polarPosTensor d₀ D₀ hInj₁,
      rotatePhysical_rotatePhysical, commonFixedPointInclusion_isometry, rotatePhysical_one]
  rw [← rotatePhysical_mixedEndpointRightTensor_polarPosTensor d₀ D₀ hInj₁]
  have hsq' : IsBiorthogonalDecomposition
      (MPOTensor.actTensor
        (mixedEndpointMPO (polarSupportMPO A₀ T₀) (polarSupportMPO A₁ T₁) V₀ V₁ W₀ W₁)
        (rotatePhysical (commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)ᴴ
          (rotatePhysical (commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)
            (mixedEndpointRightTensor (polarPosTensor A₁) D₀))))
      (fun _ : Fin m => mixedEndpointRightTensor (polarPosTensor A₁) D₀)
      (fun μ => rightSectorAnalysis (V₁ μ))
      (fun μ => rightSectorSynthesis (W₁ μ)) := by
    rw [rotatePhysical_mixedEndpointRightTensor_polarPosTensor d₀ D₀ hInj₁, hJ]
    exact hsq
  exact hsq'.actTensor_changePhysicalBasis _ _ _

/-- Arbitrary-boundary compatibility of `arbitraryPhysicalMixedMPO` with the embedded left
original endpoint tensor. Source: GLM23, `arXiv:2203.12563v3`, `eq:compatible`. -/
theorem isBoundaryCompatible_arbitraryPhysicalMixedMPO_commonPhysicalEmbeddingLeft
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀)
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ A₀)
      (fun _ : Fin m => A₀) V₀ W₀) :
    MPOTensor.IsBoundaryCompatible
      (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁)
      (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀) :=
  MPOTensor.isBoundaryCompatible_of_biorthogonalDecomposition _ _ _ _
    (isBiorthogonalDecomposition_arbitraryPhysicalMixedMPO_commonPhysicalEmbeddingLeft
      A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ h₀)

/-- Arbitrary-boundary compatibility of `arbitraryPhysicalMixedMPO` with the embedded right
original endpoint tensor. Source: GLM23, `arXiv:2203.12563v3`, `eq:compatible`. -/
theorem isBoundaryCompatible_arbitraryPhysicalMixedMPO_commonPhysicalEmbeddingRight
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hInj₁ : Kraus.IsInjective A₁)
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ A₁)
      (fun _ : Fin m => A₁) V₁ W₁) :
    MPOTensor.IsBoundaryCompatible
      (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁)
      (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁) :=
  MPOTensor.isBoundaryCompatible_of_biorthogonalDecomposition _ _ _ _
    (isBiorthogonalDecomposition_arbitraryPhysicalMixedMPO_commonPhysicalEmbeddingRight
      A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₁ h₁)

end EndpointCompatibility

/-! ### Commutation along endpoint attachments -/

section EndpointAttachmentCommutation

open MPOTensor

variable {ι : Type*} {d₀ d₁ D₀ D₁ N : ℕ} {χ₀ χ₁ m : ι → ℕ}
  (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
  (T₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (T₁ : ∀ a, MPOTensor d₁ (χ₁ a))
  (V₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
  (V₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
  (W₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
  (W₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)

/-- Under union adjoint closure of the two-site boundary ranges of the common MPO family, the
embedded canonical parent interaction at either endpoint commutes with every two-site boundary
operator of every label. Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1276–1331. -/
theorem arbitraryPhysicalEndpointParentInteraction_commute_mpoWithBoundary_of_union
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
            (W₀ a) (W₁ a)) X 2)ᴴ =
          mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b)
            (W₀ b) (W₁ b)) Y 2)
    (right : Bool) (a : ι) (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ) :
    Commute (arbitraryPhysicalEndpointParentInteraction A₀ A₁ right)
      (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
        (W₀ a) (W₁ a)) X 2) := by
  cases right
  · exact parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep
      (χ := fun b => χ₀ b + χ₁ b)
      (T := fun b => arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b) (W₀ b) (W₁ b))
      (fun b => isBoundaryCompatible_arbitraryPhysicalMixedMPO_commonPhysicalEmbeddingLeft
        A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b) (W₀ b) (W₁ b) hInj₀ (h₀ b))
      (by norm_num) hstar a X
  · exact parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep
      (χ := fun b => χ₀ b + χ₁ b)
      (T := fun b => arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b) (W₀ b) (W₁ b))
      (fun b => isBoundaryCompatible_arbitraryPhysicalMixedMPO_commonPhysicalEmbeddingRight
        A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b) (W₀ b) (W₁ b) hInj₁ (h₁ b))
      (by norm_num) hstar a X

/-- Under union adjoint closure of the two-site boundary ranges of the common MPO family, the
enlarged mixed interaction commutes with every two-site boundary operator on `[0, 1]`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1687–1692. -/
theorem arbitraryPhysicalMixedInteraction_commute_mpoWithBoundary_of_union
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
            (W₀ a) (W₁ a)) X 2)ᴴ =
          mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b)
            (W₀ b) (W₁ b)) Y 2)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (a : ι)
    (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ) :
    Commute (arbitraryPhysicalMixedInteraction A₀ A₁ γ)
      (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
        (W₀ a) (W₁ a)) X 2) := by
  refine arbitraryPhysicalMixedInteraction_commute_of_forall_mem_Ioo A₀ A₁ hInj₀ hInj₁
    (fun t ht => ?_) hγ
  rw [arbitraryPhysicalMixedInteraction_eq_parent_of_mem_Ioo A₀ A₁ ht]
  exact parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep
    (χ := fun b => χ₀ b + χ₁ b)
    (T := fun b => arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b) (W₀ b) (W₁ b))
    (fun b => isBoundaryCompatible_arbitraryPhysicalMixedInterpolation A₀ A₁ (T₀ b) (T₁ b)
      (V₀ b) (V₁ b) (W₀ b) (W₁ b) (h₀ b) (h₁ b) t)
    (by norm_num) hstar a X

/-- Under union adjoint closure, the affine endpoint attachment
`arbitraryPhysicalEndpointAttachment A₀ A₁ right t` commutes with every two-site boundary
operator of every label at every `t : ℝ`. Source: GLM23, Section 5, lines 1328–1331. -/
theorem arbitraryPhysicalEndpointAttachment_commute_mpoWithBoundary_of_union
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
            (W₀ a) (W₁ a)) X 2)ᴴ =
          mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b)
            (W₀ b) (W₁ b)) Y 2)
    (right : Bool) (t : ℝ) (a : ι)
    (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ) :
    Commute (arbitraryPhysicalEndpointAttachment A₀ A₁ right t)
      (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
        (W₀ a) (W₁ a)) X 2) := by
  have hlim : Commute (arbitraryPhysicalMixedInteraction A₀ A₁ (if right then 1 else 0))
      (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
        (W₀ a) (W₁ a)) X 2) := by
    refine arbitraryPhysicalMixedInteraction_commute_mpoWithBoundary_of_union
      A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ hstar ?_ a X
    cases right <;> simp
  have hpar := arbitraryPhysicalEndpointParentInteraction_commute_mpoWithBoundary_of_union
    A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ hstar right a X
  exact hlim.add_left ((hpar.sub_left hlim).smul_left t)

/-- Periodic ring Hamiltonian commutation along `arbitraryPhysicalEndpointAttachment` under
union adjoint closure of the common MPO family's two-site boundary ranges.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1253–1259 and 1328–1331. -/
theorem hamiltonian_arbitraryPhysicalEndpointAttachment_commute_mpo_of_union
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
            (W₀ a) (W₁ a)) X 2)ᴴ =
          mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b)
            (W₀ b) (W₁ b)) Y 2)
    (right : Bool) (t : ℝ) (hN : 2 ≤ N) (a : ι) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (arbitraryPhysicalEndpointAttachment A₀ A₁ right t)).hamiltonian
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a)) N) := by
  have : NeZero N := ⟨by omega⟩
  rw [← mpoWithBoundary_one]
  refine Commute.sum_left _ _ _ fun i _ => ?_
  rw [Interaction.translationInvariant_term_of_le _ hN i]
  exact placeAlong_ringWindow_commute_mpoWithBoundary _ hN i _
    (arbitraryPhysicalEndpointAttachment_commute_mpoWithBoundary_of_union
      A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ hstar right t a)
    (Subalgebra.one_mem _)

/-- Periodic ring Hamiltonian commutation along `arbitraryPhysicalEndpointAttachment` under
`DualEndpointGaugeData` (general non-self-dual family with dependent bond dimensions).
Source: GLM23, Section 5, lines 1328–1331 and 1600–1631. -/
theorem hamiltonian_arbitraryPhysicalEndpointAttachment_commute_mpo_of_dual_gauge
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    {dual : ι → ι}
    (hGauge : ∀ a, DualEndpointGaugeData (T₀ a) (T₀ (dual a)) (T₁ a) (T₁ (dual a))
      (V₀ a) (V₀ (dual a)) (V₁ a) (V₁ (dual a))
      (W₀ a) (W₀ (dual a)) (W₁ a) (W₁ (dual a)))
    (right : Bool) (t : ℝ) (hN : 2 ≤ N) (a : ι) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (arbitraryPhysicalEndpointAttachment A₀ A₁ right t)).hamiltonian
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a)) N) :=
  hamiltonian_arbitraryPhysicalEndpointAttachment_commute_mpo_of_union
    A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁
    (fun b X => ⟨dual b,
      exists_conjTranspose_mpoWithBoundary_arbitraryPhysicalMixedMPO_of_dual_gauge
        A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hGauge b X 2⟩)
    right t hN a

/-- Union adjoint closure of the two-site boundary ranges of the common MPO family for
normal periodic-adjoint multiplicity-one families on scalar-Gram endpoints. -/
theorem union_adjoint_arbitraryPhysicalMixedMPO_of_scalarGram
    [NeZero D₀] [NeZero D₁]
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (hm : ∀ a, m a = 1)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    {dual : ι → ι} (hdual : Function.Involutive dual)
    (hAdj₀ : IsPeriodicAdjointFamily T₀ dual) (hAdj₁ : IsPeriodicAdjointFamily T₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (T₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (T₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (b : ι) (X : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ) :
    ∃ c, ∃ Y : Matrix (Fin (χ₀ c + χ₁ c)) (Fin (χ₀ c + χ₁ c)) ℂ,
      (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b) (V₀ b) (V₁ b)
          (W₀ b) (W₁ b)) X 2)ᴴ =
        mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ c) (T₁ c) (V₀ c) (V₁ c)
          (W₀ c) (W₁ c)) Y 2 := by
  obtain ⟨H₀, G₀, hHG₀, hGH₀, hT₀, -⟩ := hAdj₀.exists_boundaryGauge hdual hNorm₀ hDim₀ b
  obtain ⟨H₁, G₁, hHG₁, hGH₁, hT₁, -⟩ := hAdj₁.exists_boundaryGauge hdual hNorm₁ hDim₁ b
  let d := dualEndpointGaugeData_of_scalarGram_multOne
    (Nat.pos_of_ne_zero (NeZero.ne D₀)) (Nat.pos_of_ne_zero (NeZero.ne D₁))
    (hm b) (hm (dual b)) hlam₀ hlam₁ hGram₀ hGram₁
    (h₀ b) (h₀ (dual b)) (h₁ b) (h₁ (dual b)) hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁
  exact ⟨dual b, _, conjTranspose_mpoWithBoundary_arbitraryPhysicalMixedMPO_of_gauge A₀ A₁
    d.hc d.hGH₀ d.hHG₀ d.hGH₁ d.hHG₁ d.hT₀ d.hT₁ d.hW₀ d.hW₁ d.hV₀ d.hV₁
    d.hMN₀₁ d.hMN₁₀ X 2⟩

/-- Automatic periodic ring Hamiltonian commutation along `arbitraryPhysicalEndpointAttachment`
for normal periodic-adjoint multiplicity-one families on scalar-Gram endpoints (including
arbitrary non-on-site group MPOs). Source: GLM23, Section 5, lines 1328–1331 and 1600–1692. -/
theorem hamiltonian_arbitraryPhysicalEndpointAttachment_commute_mpo_of_scalarGram
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (hm : ∀ a, m a = 1)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    {dual : ι → ι} (hdual : Function.Involutive dual)
    (hAdj₀ : IsPeriodicAdjointFamily T₀ dual) (hAdj₁ : IsPeriodicAdjointFamily T₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (T₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (T₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (right : Bool) (t : ℝ) (hN : 2 ≤ N) (a : ι) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (arbitraryPhysicalEndpointAttachment A₀ A₁ right t)).hamiltonian
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a)) N) :=
  hamiltonian_arbitraryPhysicalEndpointAttachment_commute_mpo_of_union
    A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁
    (union_adjoint_arbitraryPhysicalMixedMPO_of_scalarGram A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁
      hlam₀ hlam₁ hGram₀ hGram₁ hm h₀ h₁ hdual hAdj₀ hAdj₁ hNorm₀ hNorm₁ hDim₀ hDim₁)
    right t hN a

/-- Periodic ring Hamiltonian commutation along `arbitraryPhysicalEndpointAttachment` for
arbitrary bond dimensions and arbitrary multiplicities from unit-channel `actionLMatrix`
matching. Source: GLM23, Section 5, lines 517–552, 1328–1331, and 1600–1692. -/
theorem hamiltonian_arbitraryPhysicalEndpointAttachment_commute_mpo_of_fusion_lMatrix
    {r : ℕ} {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (T₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (T₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    [NeZero D₀] [NeZero D₁]
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (VA₀ a) (WA₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (VA₁ a) (WA₁ a))
    {dual : Fin r → Fin r} (e : Fin r) (he₀ : χ₀ e = 1) (he₁ : χ₁ e = 1)
    (m_e : Fin (m e)) (k_e : ∀ a, Fin (Nf a (dual a) e))
    (G₀ : ∀ a, Matrix (Fin (χ₀ a)) (Fin (χ₀ (dual a))) ℂ)
    (H₀ : ∀ a, Matrix (Fin (χ₀ (dual a))) (Fin (χ₀ a)) ℂ)
    (G₁ : ∀ a, Matrix (Fin (χ₁ a)) (Fin (χ₁ (dual a))) ℂ)
    (H₁ : ∀ a, Matrix (Fin (χ₁ (dual a))) (Fin (χ₁ a)) ℂ)
    (hGH₀ : ∀ a, G₀ a * H₀ a = 1) (hHG₀ : ∀ a, H₀ a * G₀ a = 1)
    (hGH₁ : ∀ a, G₁ a * H₁ a = 1) (hHG₁ : ∀ a, H₁ a * G₁ a = 1)
    (hT₀ : ∀ a i j,
      physicalAdjointTensor (T₀ a) (i, j) = G₀ a * T₀ (dual a) (i, j) * H₀ a)
    (hT₁ : ∀ a i j,
      physicalAdjointTensor (T₁ a) (i, j) = G₁ a * T₁ (dual a) (i, j) * H₁ a)
    {ρ₀ κ₀ ρ₁ κ₁ : Fin r → ℂ}
    (hρ₀ : ∀ a, ρ₀ a ≠ 0) (hκ₀ : ∀ a, κ₀ a ≠ 0)
    (hρ₁ : ∀ a, ρ₁ a ≠ 0) (hκ₁ : ∀ a, κ₁ a ≠ 0)
    (hIso₀ : ∀ a μ r' β l,
      VA₀ a μ r' (finProdFinEquiv (β, l)) =
        ρ₀ a * star (WA₀ a μ (finProdFinEquiv (β, l)) r'))
    (hIso₁ : ∀ a μ r' β l,
      VA₁ a μ r' (finProdFinEquiv (β, l)) =
        ρ₁ a * star (WA₁ a μ (finProdFinEquiv (β, l)) r'))
    (hUnit₀ : ∀ (u : Fin (χ₀ e)) (k r' : Fin D₀),
      WA₀ e m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hUnit₁ : ∀ (u : Fin (χ₁ e)) (k r' : Fin D₁),
      WA₁ e m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
    (hCap₀ : ∀ a (β : Fin (χ₀ a)) (β' : Fin (χ₀ (dual a))) (u : Fin (χ₀ e)),
      WF₀ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₀ a * H₀ a β' β)
    (hCap₁ : ∀ a (β : Fin (χ₁ a)) (β' : Fin (χ₁ (dual a))) (u : Fin (χ₁ e)),
      WF₁ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₁ a * H₁ a β' β)
    (hLmatch : ∀ a (μ : Fin (m a)) (ν : Fin (m (dual a))),
      actionLMatrix (D := fun _ : Fin 1 => D₁) (M := fun c _ _ => m c)
          WF₁ (fun c _ _ => VA₁ c) (fun c _ _ => WA₁ c) a (dual a) 0 0
          ⟨0, μ, ν⟩ ⟨e, m_e, k_e a⟩ =
        actionLMatrix (D := fun _ : Fin 1 => D₀) (M := fun c _ _ => m c)
          WF₀ (fun c _ _ => VA₀ c) (fun c _ _ => WA₀ c) a (dual a) 0 0
          ⟨0, μ, ν⟩ ⟨e, m_e, k_e a⟩)
    (right : Bool) (t : ℝ) (hN : 2 ≤ N) (a : Fin r) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (arbitraryPhysicalEndpointAttachment A₀ A₁ right t)).hamiltonian
      (mpo (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a)
        (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) N) :=
  hamiltonian_arbitraryPhysicalEndpointAttachment_commute_mpo_of_dual_gauge
    A₀ A₁ T₀ T₁ VA₀ VA₁ WA₀ WA₁ hInj₀ hInj₁ h₀ h₁ (dual := dual)
    (fun b => dualEndpointGaugeData_of_actionLMatrix
      (Nat.pos_of_ne_zero (NeZero.ne D₀)) (Nat.pos_of_ne_zero (NeZero.ne D₁))
      hlam₀ hlam₁ hGram₀ hGram₁ WF₀ WF₁ VA₀ WA₀ VA₁ WA₁ b (dual b) e he₀ he₁ m_e (k_e b)
      (h₀ b) (h₀ (dual b)) (h₁ b) (h₁ (dual b))
      (hGH₀ b) (hHG₀ b) (hGH₁ b) (hHG₁ b) (hT₀ b) (hT₁ b)
      (hρ₀ b) (hκ₀ b) (hρ₁ b) (hκ₁ b) one_ne_zero
      (hIso₀ b) (hIso₁ b) hUnit₀ hUnit₁ (hCap₀ b) (hCap₁ b)
      (fun μ ν => by simpa only [one_mul] using hLmatch b μ ν))
    right t hN a

end EndpointAttachmentCommutation

/-! ### Normality of the arbitrary-alphabet common mixed MPO -/

section ArbitraryPhysicalMixedMPONormality

/-- Isometric physical coordinate change preserves the one-letter matrix span. -/
private theorem wordSpan_one_le_changePhysicalBasis {d e χ : ℕ}
    (V : Matrix (Fin e) (Fin d) ℂ) (hV : Vᴴ * V = 1) (M : MPOTensor d χ) :
    Kraus.wordSpan M 1 ≤ Kraus.wordSpan (changePhysicalBasis V M) 1 := by
  rw [Kraus.wordSpan_one, Kraus.wordSpan_one, Submodule.span_le]
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have hrec : M (a, b) =
      ∑ i : Fin e, ∑ j : Fin e,
        (star (V i a) * V j b) • changePhysicalBasis V M (i, j) := by
    ext α β
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      changePhysicalBasis_apply_eq_sum, Fintype.sum_prod_type]
    have hV_id (x y : Fin d) : ∑ k : Fin e, star (V k x) * V k y = if x = y then 1 else 0 := by
      have h := congrFun (congrFun hV x) y
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hsum :
        (∑ i : Fin e, ∑ j : Fin e,
          star (V i a) * V j b * ∑ p : Fin d, ∑ q : Fin d,
            V i p * star (V j q) * M (p, q) α β) =
        ∑ p : Fin d, ∑ q : Fin d,
          (∑ i : Fin e, star (V i a) * V i p) *
            (∑ j : Fin e, star (V j q) * V j b) * M (p, q) α β := by
      calc _ = ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin e, ∑ j : Fin e,
            (star (V i a) * V i p) * (star (V j q) * V j b) * M (p, q) α β := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            trans ∑ j : Fin e, ∑ p : Fin d, ∑ q : Fin d, ∑ i : Fin e,
                star (V i a) * V j b * (V i p * star (V j q) * M (p, q) α β)
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsum]
    simp_rw [hV_id]
    simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hrec]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- An isometric physical coordinate change preserves `k`-site injectivity of an MPO tensor.
Source context: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1687–1689. -/
theorem isNBlkInjective_changePhysicalBasis_of_isometry {d e χ k : ℕ}
    (V : Matrix (Fin e) (Fin d) ℂ) (hV : Vᴴ * V = 1) (M : MPOTensor d χ)
    (hk : Kraus.IsNBlkInjective M k) :
    Kraus.IsNBlkInjective (changePhysicalBasis V M) k := by
  have h1 := wordSpan_one_le_changePhysicalBasis V hV M
  have hle : ∀ n : ℕ, Kraus.wordSpan M n ≤ Kraus.wordSpan (changePhysicalBasis V M) n := by
    intro n
    induction n with
    | zero => simp [Kraus.wordSpan_zero]
    | succ n ih =>
      rw [Kraus.wordSpan_add, Kraus.wordSpan_add]
      exact Submodule.mul_le.mpr fun x hx y hy => Submodule.mul_mem_mul (ih hx) (h1 hy)
  exact top_unique (hk ▸ hle k)

/-- The arbitrary-alphabet common mixed MPO is 3-site injective (hence normal) whenever both
support-compressed endpoint MPOs are injective, both endpoint state bond dimensions and the
common action multiplicity are positive, and both endpoint actions are biorthogonal.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1687–1689; see
`docs/paper-gaps/glm23_mixed_operator_one_site_injectivity.tex`. -/
theorem isNBlkInjective_arbitraryPhysicalMixedMPO_three {d₀ d₁ D₀ D₁ χ₀ χ₁ m : ℕ}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : Fin m → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin m → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin m → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin m → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hD₀ : 0 < D₀) (hD₁ : 0 < D₁) (hm : 0 < m)
    (hT₀ : Kraus.IsInjective (polarSupportMPO A₀ T₀))
    (hT₁ : Kraus.IsInjective (polarSupportMPO A₁ T₁))
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ A₀)
      (fun _ : Fin m => A₀) V₀ W₀)
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ A₁)
      (fun _ : Fin m => A₁) V₁ W₁) :
    Kraus.IsNBlkInjective (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁) 3 :=
  isNBlkInjective_changePhysicalBasis_of_isometry _ (commonFixedPointInclusion_isometry _ _ _) _
    (isNBlkInjective_mixedEndpointMPO_three
      (polarSupportMPO A₀ T₀) (polarSupportMPO A₁ T₁) V₀ V₁ W₀ W₁
      hD₀ hD₁ hm hT₀ hT₁ h₀.retract h₁.retract h₀.orthogonal h₁.orthogonal)

/-- At action multiplicity one (`m = 1`), the arbitrary-alphabet common mixed MPO is already
one-site injective whenever both endpoint states and both support-compressed endpoint MPOs
are one-site injective with exact actions.
Source: `docs/paper-gaps/glm23_mixed_operator_one_site_injectivity.tex`, paragraph
"Multiplicity one". -/
theorem isInjective_arbitraryPhysicalMixedMPO_of_multiplicity_one {d₀ d₁ D₀ D₁ χ₀ χ₁ : ℕ}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : Fin 1 → Matrix (Fin D₀) (Fin (χ₀ * D₀)) ℂ)
    (V₁ : Fin 1 → Matrix (Fin D₁) (Fin (χ₁ * D₁)) ℂ)
    (W₀ : Fin 1 → Matrix (Fin (χ₀ * D₀)) (Fin D₀) ℂ)
    (W₁ : Fin 1 → Matrix (Fin (χ₁ * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (hT₀ : Kraus.IsInjective (polarSupportMPO A₀ T₀))
    (hT₁ : Kraus.IsInjective (polarSupportMPO A₁ T₁))
    (h₀ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ A₀)
      (fun _ : Fin 1 => A₀) V₀ W₀)
    (h₁ : IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ A₁)
      (fun _ : Fin 1 => A₁) V₁ W₁) :
    Kraus.IsInjective (arbitraryPhysicalMixedMPO A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁) := by
  have h1 := isNBlkInjective_changePhysicalBasis_of_isometry _
    (commonFixedPointInclusion_isometry ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁) _
    (isNBlkInjective_mixedEndpointMPO_one_of_exact_action
      (polarSupportMPO A₀ T₀) (polarSupportMPO A₁ T₁)
      (polarPosTensor A₀) (polarPosTensor A₁) V₀ V₁ W₀ W₁
      hT₀ hT₁ (isInjective_polarPosTensor hInj₀) (isInjective_polarPosTensor hInj₁)
      (isBiorthogonalDecomposition_polarSupportMPO h₀)
      (isBiorthogonalDecomposition_polarSupportMPO h₁))
  rwa [Kraus.IsNBlkInjective, Kraus.wordSpan_one] at h1

end ArbitraryPhysicalMixedMPONormality

end MPOSymmetry
end MPSTensor
