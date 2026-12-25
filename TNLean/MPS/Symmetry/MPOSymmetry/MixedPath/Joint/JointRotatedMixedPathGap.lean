/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Deformation.PhysicalActionWordTupleSpan
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointRotatedMixedPath
import QICLean.ManyBody.Hamiltonian.KernelGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointOpenKernel
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointOpenGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointRightPeriodicGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGroundSpace
import TNLean.MPS.Tensor.Gauge.JointOneSiteSpan
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.FiniteRangeKnabeGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointInsertedOpenKernel
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointSupport
import TNLean.MPS.ParentHamiltonian.Gap.BlockParentGap
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Analysis.Topology.MatrixRankClosed

/-!
# Uniform gap of the joint mixed path with a crossing metric

For endpoint blocks whose one-site words span the full block algebra, the two-site interactions
of the path with crossing metric `R` form a continuous family on `[0, 1]`. On the open interval
they are the canonical parent interactions of the path. For every `γ ∈ [0, 1]` and every ring of
`N ≥ 2` sites their ground space is spanned by the periodic block vectors, and one positive
constant bounds all nonzero eigenvalues.

Source: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Section 5, lines 1690–1777; the
finite-window compactness argument follows arXiv:1010.3732, Appendix A, lines 2575–2578.
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction Matrix

open scoped BigOperators Topology ComplexOrder

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

noncomputable section

variable {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}
  {R : Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
    (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ}

theorem toEuclideanLin_rotatedJointMixedInteraction (R)
    (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x)) (γ : ℝ) :
    Matrix.toEuclideanLin (rotatedJointMixedInteraction R A₀ A₁ γ) =
      (1 - (blockInsertedBoundaryMap (rotatedJointMixedBase R A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range.starProjection).toLinearMap :=
  LinearEquiv.apply_symm_apply _ _

theorem posSemidef_rotatedJointMixedInteraction (R)
    (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x)) (γ : ℝ) :
    (rotatedJointMixedInteraction R A₀ A₁ γ).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff, toEuclideanLin_rotatedJointMixedInteraction]
  let S := (blockInsertedBoundaryMap (rotatedJointMixedBase R A₀ A₁)
    (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range
  exact (show (1 - S.starProjection.toLinearMap).IsSymmetricProjection from
    ⟨(Submodule.isSymmetricProjection_starProjection S).isIdempotentElem.one_sub,
      LinearMap.IsSymmetric.id.sub
        (Submodule.isSymmetricProjection_starProjection S).isSymmetric⟩).isPositive

open scoped Matrix.Norms.L2Operator in
theorem rotatedJointMixedInteraction_norm_le_one (R)
    (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x)) (γ : ℝ) :
    ‖rotatedJointMixedInteraction R A₀ A₁ γ‖ ≤ 1 := by
  refine IsStarProjection.norm_le _ ⟨?_, (posSemidef_rotatedJointMixedInteraction R A₀ A₁ γ).1⟩
  apply Matrix.toEuclideanLin.injective
  let S := (blockInsertedBoundaryMap (rotatedJointMixedBase R A₀ A₁)
    (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range
  have h := (Submodule.isSymmetricProjection_starProjection S).isIdempotentElem.one_sub
  rw [Matrix.toEuclideanLin_mul, toEuclideanLin_rotatedJointMixedInteraction]
  exact h

variable (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))

theorem wordTupleSpanTop_rotatedJointMixedBase (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) :
    WordTupleSpanTop (rotatedJointMixedBase R A₀ A₁) 1 :=
  (wordTupleSpanTop_rotatePhysical_iff R hR.isUnit _ 1).mpr
    (wordTupleSpanTop_jointMixedEndpointBase A₀ A₁ h₀ h₁)

/-- Simultaneous one-site spanning of `rotatedJointMixedInterpolation R A₀ A₁ γ` on
`(0, 1)`. -/
theorem wordTupleSpanTop_rotatedJointMixedInterpolation (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    WordTupleSpanTop (rotatedJointMixedInterpolation R A₀ A₁ γ) 1 := by
  classical
  choose u hu using fun x : Fin s ↦
    isUnit_bondInterpolationMatrix_of_mem_Ioo (D₀ := D₀ x) (D₁ := D₁ x) hγ
  simpa only [Matrix.one_mul, ← rotatedJointMixedInterpolation_eq_base_mul] using
    wordTupleSpanTop_one_of_mul_mul
      (wordTupleSpanTop_rotatedJointMixedBase A₀ A₁ hR h₀ h₁) (fun _ ↦ Matrix.one_mul 1)
      (fun x ↦ (congrArg (↑(u x)⁻¹ * ·) (hu x)).symm.trans (u x).inv_mul)

/-- Continuity of `rotatedJointMixedInterpolation R A₀ A₁` on `ℝ`. -/
theorem continuous_rotatedJointMixedInterpolation (R) :
    Continuous (rotatedJointMixedInterpolation R A₀ A₁) := by
  refine continuous_pi fun x ↦ continuous_pi fun p ↦ ?_
  simp only [rotatedJointMixedInterpolation, rotatePhysical_apply]
  exact continuous_finsetSum _ fun q _ ↦ ((continuous_apply q).comp ((continuous_apply x).comp
    (continuous_jointMixedEndpointInterpolation A₀ A₁))).const_smul (R p q)

/-- Injectivity of the rotated inserted boundary map through both singular endpoints. -/
theorem rotatedJointMixed_blockInsertedBoundaryMap_injective (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : ℝ) {L : ℕ} (hL : 0 < L) :
    Function.Injective (blockInsertedBoundaryMap (rotatedJointMixedBase R A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) L) :=
  blockInsertedBoundaryMap_injective _
    (wordTupleSpanTop_rotatedJointMixedBase A₀ A₁ hR h₀ h₁) _
    (fun x ↦ bondInterpolationMatrix_ne_zero (hD₀ x) (hD₁ x) γ) hL

/-- Constant rank `∑ x, (D₀ x + D₁ x)^2` of the rotated extended boundary support on all of `ℝ`. -/
theorem finrank_rotatedJointMixed_extendedBoundarySupport (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : ℝ) {L : ℕ} (hL : 0 < L) :
    Module.finrank ℂ (blockInsertedBoundaryMap (rotatedJointMixedBase R A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) L).range =
        ∑ x, (D₀ x + D₁ x) * (D₀ x + D₁ x) :=
  finrank_range_blockInsertedBoundaryMap _
    (wordTupleSpanTop_rotatedJointMixedBase A₀ A₁ hR h₀ h₁) _
    (fun x ↦ bondInterpolationMatrix_ne_zero (hD₀ x) (hD₁ x) γ) hL

/-- Continuity of `rotatedJointMixedInteraction R A₀ A₁` on all of `ℝ`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem continuous_rotatedJointMixedInteraction (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    Continuous fun γ : ℝ ↦ rotatedJointMixedInteraction R A₀ A₁ γ := by
  have hP := ContinuousLinearMap.continuous_injectiveRangeProjector
    (fun γ : ℝ ↦ blockInsertedBoundaryMap (rotatedJointMixedBase R A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2)
    (continuous_blockInsertedBoundaryMap_family (fun _ ↦ rotatedJointMixedBase R A₀ A₁)
      (fun _ ↦ continuous_const) _
      (fun x ↦ continuous_bondInterpolationMatrix (D₀ x) (D₁ x)) 2)
    (fun γ ↦ rotatedJointMixed_blockInsertedBoundaryMap_injective A₀ A₁ hR h₀ h₁ hD₀ hD₁
      γ (by decide))
  simp only [ContinuousLinearMap.injectiveRangeProjector_eq_starProjection] at hP
  exact continuous_of_toEuclideanLin_eq_one_sub hP fun γ ↦
    toEuclideanLin_rotatedJointMixedInteraction R A₀ A₁ γ

/-- On `(0, 1)`, `rotatedJointMixedInteraction R A₀ A₁ γ` equals the canonical
two-site parent interaction of `toTensorFromBlocks (fun _ ↦ 1) (A_w(γ))`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem rotatedJointMixedInteraction_eq_toMatrix'_parentInteraction (R)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    rotatedJointMixedInteraction R A₀ A₁ γ =
      LinearMap.toMatrix' (parentInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1)
          (rotatedJointMixedInterpolation R A₀ A₁ γ)) 2) := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_rotatedJointMixedInteraction,
    toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal']
  congr 2
  have hrange : (blockInsertedBoundaryMap (rotatedJointMixedBase R A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range =
      ((blockInsertedGroundSpaceMap (rotatedJointMixedBase R A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap := by
    ext v; exact ⟨fun ⟨u, hu⟩ ↦ ⟨_, ⟨blockBoundaryEquiv u, rfl⟩, hu⟩,
      fun ⟨_, ⟨X, rfl⟩, hv⟩ ↦ ⟨blockBoundaryEquiv.symm X, hv⟩⟩
  have hgt : (blockInsertedGroundSpaceMap (rotatedJointMixedBase R A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range =
      ⨆ x, groundSpace (rotatedJointMixedInterpolation R A₀ A₁ γ x) 2 := by
    rw [range_blockInsertedGroundSpaceMap_eq_of_isUnit _ _
      (fun x ↦ isUnit_bondInterpolationMatrix_of_mem_Ioo hγ) (by decide),
      show (fun x p ↦ rotatedJointMixedBase R A₀ A₁ x p *
        bondInterpolationMatrix (D₀ x) (D₁ x) γ) =
        rotatedJointMixedInterpolation R A₀ A₁ γ from
        funext fun x ↦ funext fun p ↦ (rotatedJointMixedInterpolation_eq_base_mul ..).symm]
    exact range_blockGroundSpaceMap _ 2
  rw [hrange, hgt, map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero),
    Submodule.map_iSup]

/-- The periodic vectors of the rotated path are the images of those of the direct path under the
tensor power. -/
theorem blockPeriodicMpvMapES_rotatedJointMixedInterpolation (R' : Matrix _ _ ℂ) (γ : ℝ) (N : ℕ)
    (c : EuclideanSpace ℂ (Fin s)) :
    blockPeriodicMpvMapES (rotatedJointMixedInterpolation (R' * R) A₀ A₁ γ) N c =
      toEuclideanLin (piKronecker fun _ : Fin N ↦ R')
        (blockPeriodicMpvMapES (rotatedJointMixedInterpolation R A₀ A₁ γ) N c) := by
  have h (x : Fin s) : rotatedJointMixedInterpolation (R' * R) A₀ A₁ γ x =
      rotatePhysical R' (rotatedJointMixedInterpolation R A₀ A₁ γ x) :=
    (rotatePhysical_rotatePhysical R' R _).symm
  apply PiLp.ext
  intro σ
  simp only [blockPeriodicMpvMapES_apply, h, toLpLin_apply, mulVec, dotProduct,
    mpv_rotatePhysical, Finset.mul_sum, piKronecker_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _

theorem rotatedJointMixedInterpolation_one (γ : ℝ) :
    rotatedJointMixedInterpolation 1 A₀ A₁ γ = jointMixedEndpointInterpolation A₀ A₁ γ :=
  funext fun _ ↦ rotatePhysical_one _

/-- The endpoint blocks of the direct path are recovered from the rotated one. -/
theorem blockPeriodicMpvMapES_jointMixed_eq (hR : IsCrossingMetric R) (γ : ℝ) (N : ℕ)
    (c : EuclideanSpace ℂ (Fin s)) :
    blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N c =
      toEuclideanLin (piKronecker fun _ : Fin N ↦ R⁻¹)
        (blockPeriodicMpvMapES (rotatedJointMixedInterpolation R A₀ A₁ γ) N c) := by
  rw [← blockPeriodicMpvMapES_rotatedJointMixedInterpolation, hR.inv_mul,
    rotatedJointMixedInterpolation_one]

/-- Injectivity of `blockPeriodicMpvMapES` for the rotated joint mixed path on `[0, 1]` and
every ring length `N ≥ 1`. Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1695–1777. -/
theorem blockPeriodicMpvMapES_rotatedJointMixedInterpolation_injective (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : unitInterval) {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective
      (blockPeriodicMpvMapES (rotatedJointMixedInterpolation R A₀ A₁ γ) N) := by
  intro c c' h
  refine blockPeriodicMpvMapES_jointMixedEndpointInterpolation_injective A₀ A₁ h₀ h₁ hD₀ hD₁ γ hN ?_
  rw [blockPeriodicMpvMapES_jointMixed_eq A₀ A₁ hR, h, blockPeriodicMpvMapES_jointMixed_eq A₀ A₁ hR]

/-- Linear independence of the rotated periodic block states on `[0, 1]` for all `N ≥ 1`. -/
theorem linearIndependent_mpv_rotatedJointMixedInterpolation (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : unitInterval) {N : ℕ} (hN : 1 ≤ N) :
    LinearIndependent ℂ (fun x : Fin s ↦
      (mpv (rotatedJointMixedInterpolation R A₀ A₁ γ x) :
        NSiteSpace (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) N)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hzero : blockPeriodicMpvMapES (rotatedJointMixedInterpolation R A₀ A₁ γ) N
      (WithLp.toLp 2 c) = 0 := by
    apply PiLp.ext; intro σ
    simpa only [blockPeriodicMpvMapES_apply, PiLp.zero_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc σ
  have hc0 := blockPeriodicMpvMapES_rotatedJointMixedInterpolation_injective A₀ A₁ hR
    h₀ h₁ hD₀ hD₁ γ hN (hzero.trans (map_zero _).symm)
  exact fun x ↦ congrArg (fun v : EuclideanSpace ℂ (Fin s) ↦ v x) hc0

/-- **Ground space of the rotated path.** For every `γ ∈ [0, 1]` and every ring of `N ≥ 2` sites
the ground space is the span of the periodic block vectors.
Source: arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem ker_hamiltonian_translationInvariant_rotatedJointMixedInteraction
    (hR : IsCrossingMetric R) (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
      (rotatedJointMixedInteraction R A₀ A₁ γ)).hamiltonian) =
      (blockPeriodicMpvMapES (rotatedJointMixedInterpolation R A₀ A₁ γ) N).range := by
  have : NeZero N := ⟨by omega⟩
  have hdirect := ker_hamiltonian_translationInvariant_jointMixedEndpointParentInteraction
    A₀ A₁ h₀ h₁ hD₀ hD₁ γ hN
  rw [← rotatedJointMixedInteraction_one, hamiltonian_translationInvariant_of_le _ hN] at hdirect
  rw [hamiltonian_translationInvariant_of_le _ hN]
  have hinv : (piKronecker fun _ : Fin N ↦ R) * (piKronecker fun _ : Fin N ↦ R⁻¹) = 1 := by
    rw [piKronecker_mul]; simp only [hR.mul_inv, piKronecker_one]
  have hcomp (v) : toEuclideanLin (piKronecker fun _ : Fin N ↦ R)
      (toEuclideanLin (piKronecker fun _ : Fin N ↦ R⁻¹) v) = v := by
    simp [toLpLin_apply, mulVec_mulVec, hinv]
  have himage (c) : blockPeriodicMpvMapES (rotatedJointMixedInterpolation R A₀ A₁ γ) N c =
      toEuclideanLin (piKronecker fun _ : Fin N ↦ R)
        (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N c) := by
    rw [blockPeriodicMpvMapES_jointMixed_eq A₀ A₁ hR, hcomp]
  apply le_antisymm
  · intro v hv
    have h := toEuclideanLin_piKronecker_mem_ker_sum_placeAlong_complementMatrix
      (ringWindow hN) (R := R⁻¹) (U' := rotatedJointMixedLocalSpace 1 A₀ A₁ γ)
      (fun u hu ↦ by
        simpa only [hR.inv_mul] using
          piKronecker_mem_rotatedJointMixedLocalSpace A₀ A₁ _ (R' := R⁻¹) hu) hv
    obtain ⟨c, hc⟩ := hdirect.le h
    exact ⟨c, (himage c).trans ((congrArg _ hc).trans (hcomp v))⟩
  · rintro _ ⟨c, rfl⟩
    have h := toEuclideanLin_piKronecker_mem_ker_sum_placeAlong_complementMatrix
      (ringWindow hN) (R := R) (U' := rotatedJointMixedLocalSpace R A₀ A₁ γ)
      (fun u hu ↦ by
        simpa only [Matrix.mul_one] using
          piKronecker_mem_rotatedJointMixedLocalSpace A₀ A₁ _ (R' := R) hu)
      (hdirect.ge ⟨c, rfl⟩)
    exact (congrArg (· ∈ _) (himage c)).mpr h

/-- **Uniform gaps at the two endpoints of the rotated path**, for open chains and for rings. -/
theorem exists_uniform_rotatedJointMixed_open_endpoints_gap (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    ∃ W : ℕ, 3 ≤ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ γ : ℝ, γ = 0 ∨ γ = 1 → ∀ N : ℕ, W ≤ N →
        ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (chainTranslates 2 N
          (rotatedJointMixedInteraction R A₀ A₁ γ)).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨W, hW, δ, hδ, hGap⟩ :=
    exists_uniform_jointMixedEndpoint_open_endpoints_gap A₀ A₁ h₀ h₁ hD₀ hD₁
  obtain ⟨η, hη, h⟩ := exists_pos_forall_endpoint_gap A₀ A₁ hR hδ
  refine ⟨W, hW, η, hη, fun γ hγ N hWN ↦ ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, γ = endpointParam b := by
    rcases hγ with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hg := hGap _ hγ N hWN
  simp only [LocalInteraction.hamiltonian, chainTranslates, ofPlaceAlong_term] at hg ⊢
  exact h b N _ _ (fun t ht ↦ ⟨⟨t, by omega⟩, rfl⟩) hg

theorem exists_uniform_rotatedJointMixed_periodic_endpoints_gap (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ, γ = 0 ∨ γ = 1 → ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (rotatedJointMixedInteraction R A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨δ, hδ, hGap⟩ :=
    exists_uniform_jointMixedEndpoint_periodic_endpoints_gap A₀ A₁ h₀ h₁ hD₀ hD₁
  obtain ⟨η, hη, h⟩ := exists_pos_forall_endpoint_gap A₀ A₁ hR hδ
  refine ⟨η, hη, fun γ hγ N hN ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, γ = endpointParam b := by
    rcases hγ with rfl | rfl
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hg := hGap _ hγ N hN
  rw [hamiltonian_translationInvariant_of_le _ hN] at hg ⊢
  refine h b N _ (ringWindow hN) (fun t ht ↦ ⟨⟨t, by omega⟩, ?_⟩) hg
  ext j
  simp only [ringWindow_apply, Fin.val_add, Fin.val_castLE, val_chainWindow]
  exact Nat.mod_eq_of_lt (by omega)

/-- Continuity of the periodic ground-space orthogonal projector across `[0, 1]` for all `N ≥ 2`. -/
theorem continuous_rotatedJointMixedInteraction_groundSpace_starProjection
    (hR : IsCrossingMetric R) (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Continuous fun γ : unitInterval ↦
      (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        (rotatedJointMixedInteraction R A₀ A₁ γ)).hamiltonian)).starProjection := by
  have : NeZero N := ⟨by omega⟩
  refine (ContinuousLinearMap.continuous_injectiveRangeProjector
    (fun γ : unitInterval ↦
      blockPeriodicMpvMapES (rotatedJointMixedInterpolation R A₀ A₁ γ) N)
    (continuous_blockPeriodicMpvMapES_family _ (fun x ↦ (continuous_apply x).comp
      ((continuous_rotatedJointMixedInterpolation A₀ A₁ R).comp continuous_subtypeVal)) N)
    (fun γ ↦ blockPeriodicMpvMapES_rotatedJointMixedInterpolation_injective A₀ A₁ hR
      h₀ h₁ hD₀ hD₁ γ (by omega))).congr fun γ ↦ ?_
  rw [ContinuousLinearMap.injectiveRangeProjector_eq_starProjection,
    ker_hamiltonian_translationInvariant_rotatedJointMixedInteraction A₀ A₁ hR
      h₀ h₁ hD₀ hD₁ γ hN]

private theorem exists_strict_rotatedJointMixed_open_window (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) (hs : 0 < s)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ : unitInterval) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ η : ℝ, 1 < (m : ℝ) * η ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (chainTranslates 2 (m + 1)
          (rotatedJointMixedInteraction R A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (η : ℂ) ≤ μ := by
  by_cases hend : (γ : ℝ) = 0 ∨ (γ : ℝ) = 1
  · obtain ⟨W, hW, η, hη, hgap⟩ :=
      exists_uniform_rotatedJointMixed_open_endpoints_gap A₀ A₁ hR h₀ h₁ hD₀ hD₁
    obtain ⟨n, hn⟩ := exists_lt_nsmul hη (1 : ℝ); let m := n + W
    have hnum : 1 < (m : ℝ) * η := lt_of_lt_of_le (by simpa [nsmul_eq_mul] using hn)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ m)) hη.le)
    exact ⟨m, by omega, η, hnum, hgap γ hend (m + 1) (by omega)⟩
  · have hIoo := mem_Ioo_of_not_endpoint hend
    have : ∀ x, NeZero (D₀ x + D₁ x) := fun x ↦ ⟨by have := hD₀ x; omega⟩
    let x₀ : Fin s := ⟨0, hs⟩
    let q : JointMixedPhysical d₀ d₁ D₀ D₁ := .inr (.inl ⟨x₀, ⟨0, hD₀ x₀⟩, ⟨0, hD₁ x₀⟩⟩)
    have : Nonempty (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :=
      ⟨Fintype.equivFin _ q⟩
    obtain ⟨m, hm, η, _, hnum, hgap⟩ :=
      exists_strict_window_of_parentChainInteraction_gap _ one_le_two
        (exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
          (fun _ ↦ 1) (rotatedJointMixedInterpolation R A₀ A₁ γ) (fun _ ↦ one_ne_zero)
          one_pos (wordTupleSpanTop_rotatedJointMixedInterpolation A₀ A₁ hR h₀ h₁ hIoo)
          (by decide : 1 + 1 ≤ 2))
    refine ⟨m, hm, η, by simpa only [Nat.cast_ofNat, show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num]
      using hnum, ?_⟩
    rw [rotatedJointMixedInteraction_eq_toMatrix'_parentInteraction A₀ A₁ R hIoo]
    rwa [show m + 2 - 1 = m + 1 by omega] at hgap

private theorem eventually_rotatedJointMixed_periodic_long_gap (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) (hs : 0 < s)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (γ₀ : unitInterval) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ᶠ γ : unitInterval in 𝓝 γ₀,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
          (rotatedJointMixedInteraction R A₀ A₁ γ)).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨m, hm, η, hnum, hgap⟩ :=
    exists_strict_rotatedJointMixed_open_window A₀ A₁ hR h₀ h₁ hs hD₀ hD₁ γ₀
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨η', hη'lower, hη'upper⟩ :=
    exists_between ((div_lt_iff₀ hmpos).2 (by simpa only [mul_comm] using hnum))
  have hcont := continuous_rotatedJointMixedInteraction A₀ A₁ hR h₀ h₁ hD₀ hD₁
  have hnearReal : ∀ᶠ γ : ℝ in 𝓝 (γ₀ : ℝ),
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (chainTranslates 2 (m + 1)
          (rotatedJointMixedInteraction R A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (η' : ℂ) ≤ μ :=
    ManyBody.eventually_forall_hasEigenvalue
      ((ManyBody.Interaction.continuous_hamiltonian_chainTranslates 2 (m + 1)).comp
        hcont).continuousAt
      (Filter.Eventually.of_forall fun γ ↦ posSemidef_hamiltonian_chainTranslates
        (posSemidef_rotatedJointMixedInteraction R A₀ A₁ γ) (m + 1))
      (by simp_rw [ManyBody.groundSpace_zero]; exact
        (continuous_ker_hamiltonian_chainTranslates_blockInserted_starProjection
          (fun _ ↦ rotatedJointMixedBase R A₀ A₁) (fun _ ↦ continuous_const)
          (fun γ x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ)
          (fun x ↦ continuous_bondInterpolationMatrix (D₀ x) (D₁ x))
          (fun _ ↦ wordTupleSpanTop_rotatedJointMixedBase A₀ A₁ hR h₀ h₁)
          (fun γ x ↦ bondInterpolationMatrix_ne_zero (hD₀ x) (hD₁ x) γ)
          (by omega : 2 ≤ m + 1)).continuousAt) hgap hη'upper
  have hnear := continuous_subtypeVal.continuousAt.eventually hnearReal
  have hnum' : 1 < (m : ℝ) * η' := by
    simpa only [mul_comm] using (div_lt_iff₀ hmpos).1 hη'lower
  let δK : ℝ := ((m : ℝ) * η' - 1) / ((m : ℝ) - 1)
  have hδK : 0 < δK := div_pos (sub_pos.mpr hnum')
    (by have : (2 : ℝ) ≤ m := (by exact_mod_cast hm); linarith)
  obtain ⟨δE, hδE, hEndpoint⟩ :=
    exists_uniform_rotatedJointMixed_periodic_endpoints_gap A₀ A₁ hR h₀ h₁ hD₀ hD₁
  refine ⟨min δK δE, lt_min hδK hδE, 2 * m, ?_⟩
  filter_upwards [hnear] with γ hOpen; intro N _ hN
  by_cases hend : (γ : ℝ) = 0 ∨ (γ : ℝ) = 1
  · exact ManyBody.forall_hasEigenvalue_mono (min_le_right δK δE) (hEndpoint γ hend N (by omega))
  · have hIoo := mem_Ioo_of_not_endpoint hend
    have hKnabe :=
      (hamiltonian_parentRingInteraction_gap_of_hamiltonian_parentChainInteraction_gap
        (toTensorFromBlocks (μ := fun _ ↦ 1)
          (rotatedJointMixedInterpolation R A₀ A₁ γ)) (R := 2) (m := m) (by norm_num) hm
        (by simpa only [Nat.cast_ofNat, show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num] using hnum')
        (by rw [show m + 2 - 1 = m + 1 by omega]
            rwa [rotatedJointMixedInteraction_eq_toMatrix'_parentInteraction
              A₀ A₁ R hIoo] at hOpen)).2 N hN
    rw [rotatedJointMixedInteraction_eq_toMatrix'_parentInteraction A₀ A₁ R hIoo]
    refine ManyBody.forall_hasEigenvalue_mono (min_le_left δK δE) ?_
    simpa only [δK, Nat.cast_ofNat, show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num,
      show (m : ℝ) - 2 + 1 = (m : ℝ) - 1 by ring] using hKnabe

/-- **Closed-interval uniform periodic spectral gap for the physically rotated joint mixed path:**
one positive constant `δ > 0` bounds every nonzero eigenvalue of the periodic Hamiltonian of
`rotatedJointMixedInteraction R A₀ A₁ γ` uniformly over all `γ ∈ [0, 1]` and all
ring lengths `N ≥ 2`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777; arXiv:1010.3732, Appendix A. -/
theorem exists_uniform_rotatedJointMixedInteraction_gap (hR : IsCrossingMetric R)
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (rotatedJointMixedInteraction R A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  by_cases hs : s = 0
  · subst hs
    have hbase (γ : ℝ) : rotatedJointMixedInteraction R A₀ A₁ γ =
        jointMixedEndpointParentInteraction A₀ A₁ γ := by
      have h : rotatedJointMixedBase R A₀ A₁ = jointMixedEndpointBase A₀ A₁ :=
        funext fun x ↦ Fin.elim0 x
      rw [rotatedJointMixedInteraction, rotatedJointMixedLocalSpace, h, complementMatrix,
        jointMixedEndpointParentInteraction]
    simp only [hbase]
    exact exists_uniform_jointMixedEndpointParentInteraction_gap A₀ A₁ h₀ h₁ hD₀ hD₁
  have hcompact : IsCompact (Set.univ : Set unitInterval) := isCompact_univ
  obtain ⟨δ₀, hδ₀, N₀, hlong⟩ := hcompact.exists_uniform_pos_nat_bounds
    (fun δ N₀ γ ↦ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (rotatedJointMixedInteraction R A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ)
    (fun hle hgap N _ hN ↦ ManyBody.forall_hasEigenvalue_mono hle (hgap N hN))
    (fun hle hgap N _ hN ↦ hgap N (hle.trans hN))
    (fun γ _ ↦ eventually_rotatedJointMixed_periodic_long_gap A₀ A₁ hR h₀ h₁ (by omega)
      hD₀ hD₁ γ)
  obtain ⟨δ, hδ, hgap⟩ := Nat.exists_pos_forall_of_eventually
    (P := fun N δ ↦ ∀ hN : 2 ≤ N, ∀ γ : unitInterval,
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (rotatedJointMixedInteraction R A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ)
    (fun N η δ hle h hN γ ↦ ManyBody.forall_hasEigenvalue_mono hle (h hN γ))
    (fun N ↦ by
      by_cases hN : 2 ≤ N
      · have : NeZero N := ⟨by omega⟩
        obtain ⟨η, hη, hfixed⟩ := hcompact.exists_uniform_forall_hasEigenvalue
          (((ManyBody.Interaction.continuous_hamiltonian_translationInvariant 2 N).comp
            (continuous_rotatedJointMixedInteraction A₀ A₁ hR h₀ h₁ hD₀ hD₁)).comp
            continuous_subtypeVal)
          (fun γ ↦ posSemidef_hamiltonian_translationInvariant
            (posSemidef_rotatedJointMixedInteraction R A₀ A₁ γ))
          (by
            simp_rw [ManyBody.groundSpace_zero]
            exact continuous_rotatedJointMixedInteraction_groundSpace_starProjection
              A₀ A₁ hR h₀ h₁ hD₀ hD₁ hN)
        exact ⟨η, hη, fun _ γ ↦ hfixed γ (Set.mem_univ γ)⟩
      · exact ⟨1, one_pos, fun h ↦ (hN h).elim⟩)
    hδ₀ (fun N hN _ γ ↦ by have : NeZero N := ⟨by omega⟩; exact hlong γ (Set.mem_univ γ) N hN)
  exact ⟨δ, hδ, fun γ N hN ↦ hgap N hN γ⟩

end

end MPSTensor.MPOSymmetry
