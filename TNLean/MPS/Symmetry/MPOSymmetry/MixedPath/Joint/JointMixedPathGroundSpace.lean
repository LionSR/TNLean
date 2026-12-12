/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointEdgeCompression
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointRightPeriodicGap
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockBoundaryTraceDuality
import QICLean.Spectral.Gap.PositiveComparisonGap

/-!
# Closed-interval ground space and continuity for arbitrary-alphabet joint mixed paths

This module establishes the continuity, interior identification, linear independence of periodic
block states, exact periodic ground space, and ground-projection continuity across the entire
closed interval `[0, 1]` for the arbitrary-alphabet block-injective mixed path
`jointMixedEndpointInterpolation A₀ A₁ γ`, with no physical sector-separation hypothesis.

For two endpoint block families `A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)` and
`A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)` with positive block dimensions and simultaneous one-site
spanning (`WordTupleSpanTop A₀ 1`, `WordTupleSpanTop A₁ 1`):

* `jointMixedEndpointParentInteraction A₀ A₁` is continuous on all of `ℝ` and coincides with the
  canonical two-site parent interaction on `(0, 1)`;
* for every `γ ∈ [0, 1]` and every ring length `N ≥ 1`, the periodic block states are linearly
  independent;
* for every `γ ∈ [0, 1]` and every ring length `N ≥ 2`, the periodic kernel of both the continuous
  extended Hamiltonian `translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ γ)` and
  the literal canonical parent Hamiltonian `parentRingInteraction (toTensorFromBlocks (fun _ ↦ 1)
  (jointMixedEndpointInterpolation A₀ A₁ γ)) 2 N` equals
  `range (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N)`, with continuous
  ground-space projection on `[0, 1]`;
* at both endpoints `γ = 0, 1`, the literal canonical parent Hamiltonian dominates the continuous
  extended Hamiltonian while sharing the exact same periodic kernel.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, `REsubmission.tex`, Section 5,
lines 1690–1777.
-/

open MPTensor ManyBody ManyBody.Interaction

open scoped Matrix BigOperators Topology ComplexOrder MatrixOrder InnerProductSpace

namespace MPSTensor.MPOSymmetry

noncomputable section

variable {d₀ d₁ r : ℕ} {D₀ D₁ : Fin r → ℕ}

private theorem starProjection_le_of_le_joint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {S T : Submodule ℂ E} (h : S ≤ T) :
    S.starProjection.toLinearMap ≤ T.starProjection.toLinearMap := by
  change (T.starProjection.toLinearMap - S.starProjection.toLinearMap).IsPositive
  refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
  · simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, inner_sub_left, inner_sub_right,
      Submodule.inner_starProjection_left_eq_right]
  · have hPT : S.starProjection (T.starProjection v) = S.starProjection v := by
      have horth : v - T.starProjection v ∈ Sᗮ :=
        Submodule.orthogonal_le h (Submodule.sub_starProjection_mem_orthogonal v)
      have h0 : S.starProjection (v - T.starProjection v) = 0 := by
        rw [Submodule.starProjection_apply,
          Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal horth, Submodule.coe_zero]
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    have hnorm : ‖S.starProjection v‖ ≤ ‖T.starProjection v‖ := by
      rw [← hPT]
      exact Submodule.norm_starProjection_apply_le S (T.starProjection v)
    have hinner (U : Submodule ℂ E) :
        ⟪U.starProjection v, v⟫_ℂ = ((‖U.starProjection v‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : ⟪U.starProjection v, U.starProjection v⟫_ℂ = ⟪U.starProjection v, v⟫_ℂ := by
        rw [← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem U v)]
      rw [← h1, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, inner_sub_left, hinner,
      ← Complex.ofReal_sub, RCLike.re_to_complex, Complex.ofReal_re]
    nlinarith [norm_nonneg (S.starProjection v), norm_nonneg (T.starProjection v)]

/-- Any parameter `γ ∈ [0, 1]` distinct from the endpoints `0` and `1` lies in `(0, 1)`. -/
theorem jointMixed_mem_Ioo_of_not_endpoint {γ : unitInterval}
    (hend : ¬((γ : ℝ) = 0 ∨ (γ : ℝ) = 1)) : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_ne γ.property.1 (fun h ↦ hend (Or.inl h.symm)),
    lt_of_le_of_ne γ.property.2 (fun h ↦ hend (Or.inr h))⟩

section ContinuityAndInteriorIdentification

/-- The continuous extended two-site interaction `jointMixedEndpointParentInteraction A₀ A₁`
depends continuously on `γ : ℝ` through both singular endpoints `γ = 0, 1`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem continuous_jointMixedEndpointParentInteraction
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    Continuous fun γ : ℝ ↦ jointMixedEndpointParentInteraction A₀ A₁ γ := by
  let Φ : (EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) →L[ℂ]
      EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)) →ₗ[ℂ]
      Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
        (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) ℂ :=
    Matrix.toEuclideanLin.symm.toLinearMap.comp (ContinuousLinearMap.coeLM ℂ)
  have hΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hP := continuous_jointMixedEndpoint_extendedBoundarySupport_starProjection A₀ A₁ h₀ h₁
    hD₀ hD₁ (by decide : 0 < 2)
  have hfun : (fun γ : ℝ ↦ jointMixedEndpointParentInteraction A₀ A₁ γ) =
      fun γ ↦ Φ (1 - (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range.starProjection) := by
    funext γ
    apply Matrix.toEuclideanLin.injective
    simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ContinuousLinearMap.coeLM_apply, LinearEquiv.apply_symm_apply,
      toEuclideanLin_jointMixedEndpointParentInteraction]
  rw [hfun]
  exact hΦ.comp (continuous_const.sub hP)

/-- On the open interval `(0, 1)`, the continuous extended interaction
`jointMixedEndpointParentInteraction A₀ A₁ γ` coincides with the canonical two-site parent
interaction of the block-diagonal tensor
`toTensorFromBlocks (fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ)`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem jointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    jointMixedEndpointParentInteraction A₀ A₁ γ =
      LinearMap.toMatrix'
        (parentInteraction
          (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ)) 2) := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_jointMixedEndpointParentInteraction,
    toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal']
  congr 2
  have hrange :
      (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range =
      ((blockInsertedGroundSpaceMap (jointMixedEndpointBase A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨blockInsertedGroundSpaceMap (jointMixedEndpointBase A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2 (blockBoundaryEquiv w),
        ⟨blockBoundaryEquiv w, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
      exact ⟨blockBoundaryEquiv.symm X, rfl⟩
  rw [hrange, jointMixedEndpoint_extendedGroundSpace_eq_iSup A₀ A₁ hγ (by decide),
    map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero),
    Submodule.map_iSup]

/-- On `(0, 1)`, the open-chain Hamiltonian of `jointMixedEndpointParentInteraction` equals the
canonical open-chain parent Hamiltonian `parentChainInteraction`. -/
theorem jointMixedEndpoint_hamiltonian_chainTranslates_eq_of_mem_Ioo
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    (chainTranslates 2 N (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian =
      (parentChainInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ))
        2 N).hamiltonian := by
  rw [jointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction A₀ A₁ hγ]

/-- On `(0, 1)`, the periodic Hamiltonian of `jointMixedEndpointParentInteraction` equals the
canonical periodic parent Hamiltonian `parentRingInteraction`. -/
theorem jointMixedEndpoint_hamiltonian_translationInvariant_eq_of_mem_Ioo
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) [NeZero N] :
    (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian =
      (parentRingInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ))
        2 N).hamiltonian := by
  rw [jointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction A₀ A₁ hγ]

end ContinuityAndInteriorIdentification

section ClosedIntervalGroundSpace

/-- The block periodic MPS map `blockPeriodicMpvMapES` for the arbitrary-alphabet joint mixed path
is injective at every parameter `γ ∈ [0, 1]` and every ring length `N ≥ 1`, with no physical
sector-separation assumption.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1695–1777. -/
theorem blockPeriodicMpvMapES_jointMixedEndpointInterpolation_injective
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (γ : unitInterval) {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective
      (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N) := by
  by_cases h0 : (γ : ℝ) = 0
  · have hEq : blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N =
        blockPeriodicMpvMapES (jointMixedEndpointLeftTensor A₀ d₁ D₁) N := by
      apply ContinuousLinearMap.ext; intro c; apply PiLp.ext; intro σ
      simp only [blockPeriodicMpvMapES_apply, h0]
      exact Finset.sum_congr rfl fun x _ ↦
        congrArg (fun f : Cfg _ N → ℂ ↦ c x * f σ)
          (mpv_jointMixedEndpointInterpolation_zero A₀ A₁ x (by omega))
    rw [hEq]
    have : ∀ x, NeZero (D₀ x) := fun x ↦ ⟨Nat.ne_of_gt (hD₀ x)⟩
    exact blockPeriodicMpvMapES_injective_of_wordTupleSpanTop
      (jointMixedEndpointLeftTensor A₀ d₁ D₁)
      (wordTupleSpanTop_of_ge_of_pos _
        (wordTupleSpanTop_jointMixedEndpointLeftTensor A₀ A₁ h₀ h₁) one_pos hN)
  · by_cases h1 : (γ : ℝ) = 1
    · have hEq : blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N =
          (physicalReindexLinearIsometryEquiv
            (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) N).toContinuousLinearMap.comp
            (blockPeriodicMpvMapES (jointMixedEndpointLeftTensor A₁ d₀ D₀) N) := by
        apply ContinuousLinearMap.ext; intro c
        rw [ContinuousLinearMap.comp_apply, h1]
        change blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ 1) N c =
          physicalReindexLinearIsometryEquiv (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) N
            (blockPeriodicMpvMapES (jointMixedEndpointLeftTensor A₁ d₀ D₀) N c)
        have hswap := blockPeriodicMpvMapES_jointMixed_reflect_swap A₀ A₁ 1 N c
        rw [sub_self] at hswap
        rw [← hswap]
        congr 1
        apply PiLp.ext; intro σ
        simp only [blockPeriodicMpvMapES_apply]
        exact Finset.sum_congr rfl fun x _ ↦
          congrArg (fun f : Cfg _ N → ℂ ↦ c x * f σ)
            (mpv_jointMixedEndpointInterpolation_zero A₁ A₀ x (by omega))
      rw [hEq]
      have : ∀ x, NeZero (D₁ x) := fun x ↦ ⟨Nat.ne_of_gt (hD₁ x)⟩
      exact (physicalReindexLinearIsometryEquiv
        (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) N).injective.comp
        (blockPeriodicMpvMapES_injective_of_wordTupleSpanTop
          (jointMixedEndpointLeftTensor A₁ d₀ D₀)
          (wordTupleSpanTop_of_ge_of_pos _
            (wordTupleSpanTop_jointMixedEndpointLeftTensor A₁ A₀ h₁ h₀) one_pos hN))
    · have hIoo : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        jointMixed_mem_Ioo_of_not_endpoint (by tauto)
      have : ∀ x, NeZero (D₀ x + D₁ x) := fun x ↦ ⟨by have := hD₀ x; omega⟩
      exact blockPeriodicMpvMapES_injective_of_wordTupleSpanTop
        (jointMixedEndpointInterpolation A₀ A₁ γ)
        (wordTupleSpanTop_of_ge_of_pos _
          (wordTupleSpanTop_jointMixedEndpointInterpolation A₀ A₁ h₀ h₁ hIoo) one_pos hN)

/-- The periodic block states `mpv (jointMixedEndpointInterpolation A₀ A₁ γ x)` are linearly
independent for every `γ ∈ [0, 1]` and every ring length `N ≥ 1`, without sector separation.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1775–1777. -/
theorem linearIndependent_mpv_jointMixedEndpointInterpolation
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (γ : unitInterval) {N : ℕ} (hN : 1 ≤ N) :
    LinearIndependent ℂ (fun x : Fin r ↦
      (mpv (jointMixedEndpointInterpolation A₀ A₁ γ x) :
        NSiteSpace (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) N)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero : blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N
      (WithLp.toLp 2 c) = 0 := by
    apply PiLp.ext; intro σ
    have hσ := congrFun hc σ
    simpa only [blockPeriodicMpvMapES_apply, PiLp.zero_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hσ
  have hc0 : WithLp.toLp 2 c = 0 :=
    blockPeriodicMpvMapES_jointMixedEndpointInterpolation_injective A₀ A₁ h₀ h₁ hD₀ hD₁ γ hN
      (hzero.trans (map_zero _).symm)
  intro x
  exact congrArg (fun v : EuclideanSpace ℂ (Fin r) ↦ v x) hc0

/-- **Exact periodic ground space over the entire closed interval `[0, 1]` without sector
separation.** For every `γ ∈ [0, 1]` and every ring length `N ≥ 2`, the periodic kernel of the
continuous extended interaction `jointMixedEndpointParentInteraction A₀ A₁ γ` equals
`range (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N)`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem ker_hamiltonian_translationInvariant_jointMixedEndpointParentInteraction
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) =
      (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N).range := by
  have : NeZero N := ⟨by omega⟩
  by_cases hend : (γ : ℝ) = 0 ∨ (γ : ℝ) = 1
  · exact jointMixedEndpoint_periodic_groundSpace_endpoints_eq_actual A₀ A₁ h₀ h₁ hD₀ hD₁
      γ hend hN
  · have hIoo := jointMixed_mem_Ioo_of_not_endpoint hend
    rw [jointMixedEndpoint_hamiltonian_translationInvariant_eq_of_mem_Ioo A₀ A₁ hIoo N]
    by_cases hd : jointMixedPhysicalDim d₀ d₁ D₀ D₁ = 0
    · ext v
      have hv0 : v = 0 := by
        apply PiLp.ext; intro σ
        exact Fin.elim0 (hd ▸ σ ⟨0, by omega⟩)
      subst hv0
      simp
    · have : Nonempty (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
      have : ∀ x, NeZero (D₀ x + D₁ x) := fun x ↦ ⟨by have := hD₀ x; omega⟩
      exact ker_hamiltonian_parentRingInteraction_toTensorFromBlocks_eq_range_blockPeriodicMpvMapES
        (fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ) (fun _ ↦ one_ne_zero)
        (by decide : 0 < 1)
        (wordTupleSpanTop_jointMixedEndpointInterpolation A₀ A₁ h₀ h₁ hIoo)
        (by decide : 1 + 1 ≤ 2) hN

/-- The periodic ground-space projection of `jointMixedEndpointParentInteraction A₀ A₁` varies
continuously across the entire closed parameter interval `[0, 1]` for every ring length `N ≥ 2`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem continuous_jointMixedEndpointParentInteraction_groundSpace_starProjection
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Continuous fun γ : unitInterval ↦
      (LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N
          (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian)).starProjection := by
  have : NeZero N := ⟨by omega⟩
  have hcont_map : Continuous fun γ : unitInterval ↦
      blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N :=
    continuous_blockPeriodicMpvMapES_family
      (fun γ : unitInterval ↦ jointMixedEndpointInterpolation A₀ A₁ γ)
      (fun x ↦ (continuous_apply x).comp
        ((continuous_jointMixedEndpointInterpolation A₀ A₁).comp continuous_subtypeVal)) N
  have hcont_proj := ContinuousLinearMap.continuous_injectiveRangeProjector
    (fun γ : unitInterval ↦ blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N)
    hcont_map
    (fun γ ↦ blockPeriodicMpvMapES_jointMixedEndpointInterpolation_injective A₀ A₁ h₀ h₁ hD₀ hD₁
      γ (by omega))
  refine hcont_proj.congr fun γ ↦ ?_
  rw [ContinuousLinearMap.injectiveRangeProjector_eq_starProjection,
    ker_hamiltonian_translationInvariant_jointMixedEndpointParentInteraction A₀ A₁ h₀ h₁ hD₀ hD₁
      γ hN]

end ClosedIntervalGroundSpace

section CanonicalParentSandwich

/-- At `γ = 0`, the literal canonical two-site parent interaction of
`toTensorFromBlocks (fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ 0)` lies sandwiched between
the continuous extended interaction and the canonical parent of `jointMixedEndpointLeftTensor`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem jointMixedEndpointParentInteraction_zero_le_canonical_le_left
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) :
    jointMixedEndpointParentInteraction A₀ A₁ 0 ≤
        LinearMap.toMatrix'
          (parentInteraction
            (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ 0)) 2) ∧
      LinearMap.toMatrix'
          (parentInteraction
            (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ 0)) 2) ≤
        LinearMap.toMatrix'
          (parentInteraction
            (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointLeftTensor A₀ d₁ D₁)) 2) := by
  let e := (WithLp.linearEquiv 2 ℂ
    (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2 → ℂ)).symm.toLinearMap
  have hleft_le :
      (groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1)
          (jointMixedEndpointLeftTensor A₀ d₁ D₁)) 2).map e ≤
        (groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1)
          (jointMixedEndpointInterpolation A₀ A₁ 0)) 2).map e := by
    rw [map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero),
      map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero)]
    refine iSup_mono fun x ↦ ?_
    rintro _ ⟨_, ⟨Y, rfl⟩, rfl⟩
    let V := Matrix.coordinateInclusion
      (Fin.castAddEmb (D₁ x) : Fin (D₀ x) ↪ Fin (D₀ x + D₁ x))
    have hiso : Vᴴ * V = 1 := Matrix.coordinateInclusion_isometry _
    have hP : bondInterpolationMatrix (D₀ x) (D₁ x) 0 = V * Vᴴ :=
      coordinateInclusion_first_projection_eq_bondWeight.symm
    refine ⟨groundSpaceMap (jointMixedEndpointInterpolation A₀ A₁ 0 x) 2 (V * Y * Vᴴ),
      ⟨V * Y * Vᴴ, rfl⟩, ?_⟩
    apply PiLp.ext; intro σ
    change groundSpaceMap (jointMixedEndpointInterpolation A₀ A₁ 0 x) 2 (V * Y * Vᴴ) σ =
      groundSpaceMap (jointMixedEndpointLeftTensor A₀ d₁ D₁ x) 2 Y σ
    have hcomp (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
        Vᴴ * jointMixedEndpointBase A₀ A₁ x p * V = jointMixedEndpointLeftTensor A₀ d₁ D₁ x p :=
      jointMixedEndpointBase_first_compression A₀ A₁ x p
    have hLHS : Matrix.trace (jointMixedEndpointInterpolation A₀ A₁ 0 x (σ 0) *
          jointMixedEndpointInterpolation A₀ A₁ 0 x (σ 1) * (V * Y * Vᴴ)) =
        Matrix.trace (jointMixedEndpointLeftTensor A₀ d₁ D₁ x (σ 0) *
          jointMixedEndpointLeftTensor A₀ d₁ D₁ x (σ 1) * Y) := by
      simp only [jointMixedEndpointInterpolation, hP, ← hcomp]
      calc Matrix.trace (jointMixedEndpointBase A₀ A₁ x (σ 0) * (V * Vᴴ) *
              (jointMixedEndpointBase A₀ A₁ x (σ 1) * (V * Vᴴ)) * (V * Y * Vᴴ))
          = Matrix.trace ((jointMixedEndpointBase A₀ A₁ x (σ 0) * (V * Vᴴ) *
              (jointMixedEndpointBase A₀ A₁ x (σ 1) * (V * Vᴴ)) * (V * Y)) * Vᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Vᴴ * (jointMixedEndpointBase A₀ A₁ x (σ 0) * (V * Vᴴ) *
              (jointMixedEndpointBase A₀ A₁ x (σ 1) * (V * Vᴴ)) * (V * Y))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Vᴴ * jointMixedEndpointBase A₀ A₁ x (σ 0) * V *
              (Vᴴ * jointMixedEndpointBase A₀ A₁ x (σ 1) * V) * ((Vᴴ * V) * Y)) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hiso, Matrix.one_mul]
    simpa only [groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
      Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one] using hLHS
  have hcan_le :
      (groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1)
          (jointMixedEndpointInterpolation A₀ A₁ 0)) 2).map e ≤
        (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
          (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) 0) 2).range := by
    classical
    rw [map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero)]
    refine iSup_le fun x ↦ ?_
    rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
    let X' : (y : Fin r) → Matrix (Fin (D₀ y + D₁ y)) (Fin (D₀ y + D₁ y)) ℂ :=
      fun y ↦ if h : y = x then h ▸ (bondInterpolationMatrix (D₀ x) (D₁ x) 0 * X) else 0
    refine ⟨blockBoundaryEquiv.symm X', ?_⟩
    apply PiLp.ext; intro σ
    change (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
        (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) 0) 2 (blockBoundaryEquiv.symm X')) σ =
      groundSpaceMap (jointMixedEndpointInterpolation A₀ A₁ 0 x) 2 X σ
    rw [blockInsertedBoundaryMap_two_apply]
    rw [Finset.sum_eq_single x]
    · simp only [X', ↓reduceDIte, groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero,
        Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one,
        jointMixedEndpointInterpolation, Matrix.mul_assoc]
    · intro y _ hyx
      simp [X', hyx]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  constructor
  · rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff,
      toEuclideanLin_jointMixedEndpointParentInteraction,
      toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal',
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one]
    exact sub_le_sub_left (starProjection_le_of_le_joint hcan_le) 1
  · rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff, toEuclideanLin_toMatrix'_parentInteraction,
      toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal',
      Submodule.starProjection_orthogonal', ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_one]
    exact sub_le_sub_left (starProjection_le_of_le_joint hleft_le) 1

private theorem parentInteraction_jointMixed_eq_conj_reflect_swap
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (γ : ℝ) :
    Matrix.toEuclideanLin
        (LinearMap.toMatrix' (parentInteraction
          (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ)) 2)) =
      (physicalReindexLinearIsometryEquiv
        (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) 2).toLinearEquiv.conj
        (Matrix.toEuclideanLin
          (LinearMap.toMatrix' (parentInteraction
            (toTensorFromBlocks (μ := fun _ ↦ 1)
              (jointMixedEndpointInterpolation A₁ A₀ (1 - γ))) 2))) := by
  let U := physicalReindexLinearIsometryEquiv (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) 2
  let e := (WithLp.linearEquiv 2 ℂ
    (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2 → ℂ)).symm.toLinearMap
  let e' := (WithLp.linearEquiv 2 ℂ
    (Cfg (jointMixedPhysicalDim d₁ d₀ D₁ D₀) 2 → ℂ)).symm.toLinearMap
  have hS :
      ((groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1)
          (jointMixedEndpointInterpolation A₁ A₀ (1 - γ))) 2).map e').map U.toLinearMap =
        (groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1)
          (jointMixedEndpointInterpolation A₀ A₁ γ)) 2).map e := by
    rw [map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero),
      map_groundSpace_toTensorFromBlocks_eq_iSup _ _ (fun _ ↦ one_ne_zero),
      Submodule.map_iSup]
    refine iSup_congr fun x ↦ ?_
    let Φ := Matrix.reindexAlgEquiv ℂ ℂ (mixedEndpointBondSwap (D₀ x) (D₁ x))
    have htr (X : Matrix (Fin (D₀ x + D₁ x)) (Fin (D₀ x + D₁ x)) ℂ) :
        U (e' (groundSpaceMap (jointMixedEndpointInterpolation A₁ A₀ (1 - γ) x) 2 (Φ X))) =
          e (groundSpaceMap (jointMixedEndpointInterpolation A₀ A₁ γ x) 2 X) := by
      apply PiLp.ext; intro σ
      simp only [U, physicalReindexLinearIsometryEquiv_apply_apply]
      change groundSpaceMap (jointMixedEndpointInterpolation A₁ A₀ (1 - γ) x) 2 (Φ X)
          (fun k ↦ jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁ (σ k)) =
        groundSpaceMap (jointMixedEndpointInterpolation A₀ A₁ γ x) 2 X σ
      simp only [groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
        Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one,
        jointMixedEndpointInterpolation_reflect_swap]
      rw [← map_mul Φ, ← map_mul Φ]
      exact Matrix.trace_reindex (mixedEndpointBondSwap (D₀ x) (D₁ x)) _
    ext w
    constructor
    · rintro ⟨_, ⟨_, ⟨Y, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨X, rfl⟩ := Φ.surjective Y
      exact ⟨_, ⟨X, rfl⟩, (htr X).symm⟩
    · rintro ⟨_, ⟨X, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨Φ X, rfl⟩, rfl⟩, htr X⟩
  rw [toEuclideanLin_toMatrix'_parentInteraction, toEuclideanLin_toMatrix'_parentInteraction]
  let P₁ : EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₁ d₀ D₁ D₀) 2) →ₗ[ℂ]
      EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₁ d₀ D₁ D₀) 2) :=
    ((groundSpace (toTensorFromBlocks (μ := fun _ ↦ 1)
      (jointMixedEndpointInterpolation A₁ A₀ (1 - γ))) 2).map e')ᗮ.starProjection.toLinearMap
  have hP₁ : P₁.IsSymmetricProjection := Submodule.isSymmetricProjection_starProjection _
  apply symmetricProjections_eq_of_ker_eq (Submodule.isSymmetricProjection_starProjection _)
  · refine ⟨?_, ?_⟩
    · change U.toLinearEquiv.conj P₁ ∘ₗ U.toLinearEquiv.conj P₁ = U.toLinearEquiv.conj P₁
      apply LinearMap.ext; intro u
      change U (P₁ (U.symm (U (P₁ (U.symm u))))) = U (P₁ (U.symm u))
      rw [U.symm_apply_apply]
      have hsq := LinearMap.congr_fun hP₁.isIdempotentElem.eq (U.symm u)
      simpa only [mul_apply_eq_comp] using congrArg U hsq
    · intro u v
      change ⟪U (P₁ (U.symm u)), v⟫_ℂ = ⟪u, U (P₁ (U.symm v))⟫_ℂ
      calc
        ⟪U (P₁ (U.symm u)), v⟫_ℂ = ⟪U (P₁ (U.symm u)), U (U.symm v)⟫_ℂ := by
          rw [U.apply_symm_apply]
        _ = ⟪P₁ (U.symm u), U.symm v⟫_ℂ := U.inner_map_map _ _
        _ = ⟪U.symm u, P₁ (U.symm v)⟫_ℂ := hP₁.isSymmetric _ _
        _ = ⟪U (U.symm u), U (P₁ (U.symm v))⟫_ℂ := (U.inner_map_map _ _).symm
        _ = ⟪u, U (P₁ (U.symm v))⟫_ℂ := by rw [U.apply_symm_apply]
  · rw [U.ker_eq_map_of_conj _ _ rfl, Submodule.ker_starProjection, Submodule.ker_starProjection,
      Submodule.orthogonal_orthogonal, Submodule.orthogonal_orthogonal, hS]

private theorem jointMixedEndpoint_canonical_ker_and_ge_extended_zero
    {a₀ a₁ : ℕ} {E₀ E₁ : Fin r → ℕ}
    (B₀ : (x : Fin r) → MPSTensor a₀ (E₀ x)) (B₁ : (x : Fin r) → MPSTensor a₁ (E₁ x))
    (hB₀ : WordTupleSpanTop B₀ 1) (hB₁ : WordTupleSpanTop B₁ 1)
    (hE₀ : ∀ x, 0 < E₀ x) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    (translationInvariant N (jointMixedEndpointParentInteraction B₀ B₁ 0)).hamiltonian ≤
        (parentRingInteraction
          (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation B₀ B₁ 0))
          2 N).hamiltonian ∧
      LinearMap.ker (Matrix.toEuclideanLin
          (parentRingInteraction
            (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation B₀ B₁ 0))
            2 N).hamiltonian) =
        (blockPeriodicMpvMapES (jointMixedEndpointInterpolation B₀ B₁ 0) N).range := by
  have : NeZero N := ⟨by omega⟩
  have hsand := jointMixedEndpointParentInteraction_zero_le_canonical_le_left B₀ B₁
  have hlow : (translationInvariant N (jointMixedEndpointParentInteraction B₀ B₁ 0)).hamiltonian ≤
      (parentRingInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation B₀ B₁ 0))
        2 N).hamiltonian :=
    ManyBody.Interaction.hamiltonian_translationInvariant_mono hsand.1
  have hup : (parentRingInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation B₀ B₁ 0))
        2 N).hamiltonian ≤
      (parentRingInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointLeftTensor B₀ a₁ E₁))
        2 N).hamiltonian :=
    ManyBody.Interaction.hamiltonian_translationInvariant_mono hsand.2
  have hP_pos : (Matrix.toEuclideanLin (translationInvariant N
      (jointMixedEndpointParentInteraction B₀ B₁ 0)).hamiltonian).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_hamiltonian_translationInvariant
        (posSemidef_jointMixedEndpointParentInteraction B₀ B₁ 0))
  have hQ_pos : (Matrix.toEuclideanLin
      (parentRingInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation B₀ B₁ 0))
        2 N).hamiltonian).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr (posSemidef_hamiltonian_parentRingInteraction _ 2 N)
  have hcomp := (jointMixedEndpoint_periodic_comparison B₀ B₁ hN).2
  have hpen := jointMixedPeriodicPhasePenalty_le_twice B₀ B₁ hN
  have h3 : Matrix.toEuclideanLin
      (parentRingInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation B₀ B₁ 0))
        2 N).hamiltonian ≤
      (3 : ℂ) • Matrix.toEuclideanLin
        (translationInvariant N (jointMixedEndpointParentInteraction B₀ B₁ 0)).hamiltonian := by
    have h3' : Matrix.toEuclideanLin
        (translationInvariant N (jointMixedEndpointParentInteraction B₀ B₁ 0)).hamiltonian +
        (2 : ℂ) • Matrix.toEuclideanLin
          (translationInvariant N (jointMixedEndpointParentInteraction B₀ B₁ 0)).hamiltonian =
        (3 : ℂ) • Matrix.toEuclideanLin
          (translationInvariant N (jointMixedEndpointParentInteraction B₀ B₁ 0)).hamiltonian := by
      rw [show (3 : ℂ) = 1 + 2 by norm_num, add_smul, one_smul]
    exact (Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hup).trans
      (hcomp.trans ((add_le_add_right hpen _).trans_eq h3'))
  have hker : LinearMap.ker (Matrix.toEuclideanLin
      (translationInvariant N (jointMixedEndpointParentInteraction B₀ B₁ 0)).hamiltonian) =
      LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction
          (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation B₀ B₁ 0))
          2 N).hamiltonian) :=
    hP_pos.ker_eq_of_smul_le_of_le_smul hQ_pos one_pos one_pos (by norm_num : (0 : ℝ) < 3)
      (by simpa only [Complex.ofReal_one, one_smul] using
        Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hlow)
      (by simpa only [Complex.ofReal_one, one_smul, Complex.ofReal_ofNat] using h3)
  exact ⟨hlow, hker.symm.trans
    (jointMixedEndpoint_periodic_groundSpace_eq_actual B₀ B₁ hB₀ hB₁ hE₀ hN)⟩

/-- On every ring of length `N ≥ 2` and every `γ ∈ [0, 1]`, the literal canonical parent
Hamiltonian of `toTensorFromBlocks (fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ)`
dominates the continuous extended Hamiltonian and has the exact same periodic kernel.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem jointMixedEndpoint_canonical_ker_and_ge_extended
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian ≤
        (parentRingInteraction
          (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ))
          2 N).hamiltonian ∧
      LinearMap.ker (Matrix.toEuclideanLin
          (parentRingInteraction
            (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ))
            2 N).hamiltonian) =
        (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N).range := by
  have : NeZero N := ⟨by omega⟩
  by_cases h0 : (γ : ℝ) = 0
  · rw [h0]
    exact jointMixedEndpoint_canonical_ker_and_ge_extended_zero A₀ A₁ h₀ h₁ hD₀ hN
  · by_cases h1 : (γ : ℝ) = 1
    · rw [h1]
      let U := physicalReindexLinearIsometryEquiv (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁) N
      have hconjExt : Matrix.toEuclideanLin
          (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ 1)).hamiltonian =
          U.toLinearEquiv.conj (Matrix.toEuclideanLin (translationInvariant N
            (jointMixedEndpointParentInteraction A₁ A₀ 0)).hamiltonian) := by
        simpa only [sub_self] using jointMixedEndpoint_periodic_eq_conj_reflect_swap A₀ A₁ 1 N
      have hconjCan : Matrix.toEuclideanLin
          (parentRingInteraction
            (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ 1))
            2 N).hamiltonian =
          U.toLinearEquiv.conj (Matrix.toEuclideanLin
            (parentRingInteraction
              (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₁ A₀ 0))
              2 N).hamiltonian) := by
        simpa only [sub_self] using
          toEuclideanLin_hamiltonian_translationInvariant_physicalReindex_conj
            (jointMixedEndpointPhysicalSwap d₀ d₁ D₀ D₁)
            (parentInteraction_jointMixed_eq_conj_reflect_swap A₀ A₁ 1) N
      have h1_swap := jointMixedEndpoint_canonical_ker_and_ge_extended_zero A₁ A₀ h₁ h₀ hD₁ hN
      constructor
      · rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff, hconjExt, hconjCan]
        let D : EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₁ d₀ D₁ D₀) N) →ₗ[ℂ]
            EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₁ d₀ D₁ D₀) N) :=
          Matrix.toEuclideanLin
            (parentRingInteraction
              (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₁ A₀ 0))
              2 N).hamiltonian -
          Matrix.toEuclideanLin
            (translationInvariant N (jointMixedEndpointParentInteraction A₁ A₀ 0)).hamiltonian
        have hdiff : D.IsPositive := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr h1_swap.1
        change (U.toLinearEquiv.conj _ - U.toLinearEquiv.conj _).IsPositive
        rw [← map_sub]
        change (U.toLinearEquiv.conj D).IsPositive
        refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
        · change ⟪U (D (U.symm u)), v⟫_ℂ = ⟪u, U (D (U.symm v))⟫_ℂ
          calc
            ⟪U (D (U.symm u)), v⟫_ℂ = ⟪U (D (U.symm u)), U (U.symm v)⟫_ℂ := by
              rw [U.apply_symm_apply]
            _ = ⟪D (U.symm u), U.symm v⟫_ℂ := U.inner_map_map _ _
            _ = ⟪U.symm u, D (U.symm v)⟫_ℂ := hdiff.isSymmetric _ _
            _ = ⟪U (U.symm u), U (D (U.symm v))⟫_ℂ := (U.inner_map_map _ _).symm
            _ = ⟪u, U (D (U.symm v))⟫_ℂ := by rw [U.apply_symm_apply]
        · change 0 ≤ RCLike.re ⟪U (D (U.symm v)), v⟫_ℂ
          calc
            (0 : ℝ) ≤ RCLike.re ⟪D (U.symm v), U.symm v⟫_ℂ := hdiff.re_inner_nonneg_left _
            _ = RCLike.re ⟪U (D (U.symm v)), U (U.symm v)⟫_ℂ := by rw [U.inner_map_map]
            _ = RCLike.re ⟪U (D (U.symm v)), v⟫_ℂ := by rw [U.apply_symm_apply]
      · rw [U.ker_eq_map_of_conj _ _ hconjCan.symm, h1_swap.2]
        have hMap (c : EuclideanSpace ℂ (Fin r)) :
            U (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₁ A₀ 0) N c) =
              blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ 1) N c := by
          simpa only [sub_self] using blockPeriodicMpvMapES_jointMixed_reflect_swap A₀ A₁ 1 N c
        apply le_antisymm
        · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, (hMap c).symm⟩
        · rintro _ ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, hMap c⟩
    · have hIoo := jointMixed_mem_Ioo_of_not_endpoint (by tauto)
      rw [← jointMixedEndpoint_hamiltonian_translationInvariant_eq_of_mem_Ioo A₀ A₁ hIoo N]
      exact ⟨le_rfl,
        ker_hamiltonian_translationInvariant_jointMixedEndpointParentInteraction A₀ A₁ h₀ h₁
          hD₀ hD₁ γ hN⟩

/-- **Exact periodic ground space of the literal canonical parent Hamiltonian on `[0, 1]` without
sector separation.**
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem ker_hamiltonian_parentRingInteraction_jointMixedTensor_unitInterval
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction
          (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ))
          2 N).hamiltonian) =
      (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N).range :=
  (jointMixedEndpoint_canonical_ker_and_ge_extended A₀ A₁ h₀ h₁ hD₀ hD₁ γ hN).2

/-- The periodic ground-space projection of the literal canonical parent Hamiltonian is continuous
across the entire closed parameter interval `[0, 1]` for every ring length `N ≥ 2`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem continuous_jointMixed_parentRingInteraction_groundSpace_starProjection_unitInterval
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Continuous fun γ : unitInterval ↦
      (LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction
          (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ))
          2 N).hamiltonian)).starProjection := by
  have : NeZero N := ⟨by omega⟩
  refine (continuous_jointMixedEndpointParentInteraction_groundSpace_starProjection
    A₀ A₁ h₀ h₁ hD₀ hD₁ hN).congr fun γ ↦ ?_
  rw [ker_hamiltonian_translationInvariant_jointMixedEndpointParentInteraction
      A₀ A₁ h₀ h₁ hD₀ hD₁ γ hN,
    ker_hamiltonian_parentRingInteraction_jointMixedTensor_unitInterval
      A₀ A₁ h₀ h₁ hD₀ hD₁ γ hN]

end CanonicalParentSandwich

end
end MPSTensor.MPOSymmetry
