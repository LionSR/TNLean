/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.BlockMixedGroundSpace
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.SectorBlockInteraction
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointUniformPathGap

/-!
# Closed-interval kernels, ground-projection continuity, and uniform periodic gap of the
block-injective mixed path

This module resolves the endpoint kernel identification and uniform periodic spectral gap for the
sector-separated block-injective mixed path `A(γ) = ⊕ₓ A_x(γ)` (`blockMixedTensor A₀ A₁ γ`) across
the entire closed parameter interval `[0, 1]` and all rings of length `N ≥ 2`.

Combining `SectorBlockInteraction` with the single-block closed-interval kernel and uniform gap
(`MixedEndpointUniformPathGap`) and the endpoint operator sandwich between the continuous extended
interaction and the canonical parent of the embedded endpoint tensor yields:

* exact periodic kernel `range (blockPeriodicMpvMapES (blockMixedInterpolation A₀ A₁ γ) N)` for
  every `γ ∈ [0, 1]` and every `N ≥ 2`, for both the continuous extended interaction
  `blockMixedParentInteraction A₀ A₁ γ` and the literal canonical parent
  `parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N`;
* continuity of the periodic ground-space projection on the entire closed interval `[0, 1]`,
  identifying the endpoint limits of `tendsto_blockMixed_groundSpace_starProjection` directly with
  the kernels of the endpoint canonical and extended Hamiltonians;
* a single positive spectral gap `δ > 0` uniform over all `γ ∈ [0, 1]` and all `N ≥ 2`, for both
  the extended Hamiltonian and the literal canonical parent Hamiltonian.

Note that `blockMixedParentInteraction A₀ A₁` is continuous on all of `ℝ` and coincides with
`parentInteraction (blockMixedTensor A₀ A₁ γ) 2` on `(0, 1)`, whereas the literal canonical local
interaction jumps in rank at `γ = 0, 1` even though its periodic kernel and uniform gap agree on
`[0, 1]`.

**Scope restriction (sector-separated blocks):** the endpoint blocks are square-alphabet tensors in
disjoint physical sectors; the arbitrary-alphabet (non-sector-separated) construction is treated
separately via `JointPolarSupport` and `JointMixedMPO`. See
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, `REsubmission.tex`, lines 1690–1692 and
1726–1777.
-/

open MPTensor

open scoped Matrix BigOperators Topology ComplexOrder MatrixOrder InnerProductSpace

open ManyBody.Interaction (translationInvariant)
open Filter

namespace MPSTensor.MPOSymmetry

section SingleBlockCanonicalEndpoints

variable {D₀ D₁ : ℕ}

/-- Monotonicity of orthogonal projections onto nested submodules in the
Loewner order. -/
private theorem starProjection_le_of_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {S T : Submodule ℂ E} (h : S ≤ T) :
    S.starProjection.toLinearMap ≤ T.starProjection.toLinearMap := by
  change (T.starProjection.toLinearMap - S.starProjection.toLinearMap).IsPositive
  refine ⟨fun u v => ?_, fun v => ?_⟩
  · simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe, inner_sub_left, inner_sub_right,
      Submodule.inner_starProjection_left_eq_right]
  · have hPT : S.starProjection (T.starProjection v) = S.starProjection v := by
      have horth : v - T.starProjection v ∈ Sᗮ :=
        Submodule.orthogonal_le h (Submodule.sub_starProjection_mem_orthogonal v)
      have h0 : S.starProjection (v - T.starProjection v) = 0 := by
        rw [Submodule.starProjection_apply,
          Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal horth,
          Submodule.coe_zero]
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

/-- At `γ = 0`, the literal canonical two-site parent interaction of `mixedEndpointInterpolation`
lies sandwiched between the continuous extended interaction and the canonical parent of the
embedded left endpoint. Source: GLM23, arXiv:2203.12563v3, lines 1690–1692. -/
theorem mixedEndpointParentInteraction_zero_le_canonical_le_left
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁) :
    mixedEndpointParentInteraction A₀ A₁ 0 ≤
        LinearMap.toMatrix' (parentInteraction (mixedEndpointInterpolation A₀ A₁ 0) 2) ∧
      LinearMap.toMatrix' (parentInteraction (mixedEndpointInterpolation A₀ A₁ 0) 2) ≤
        LinearMap.toMatrix' (parentInteraction (mixedEndpointLeftTensor A₀ D₁) 2) := by
  let V := Matrix.coordinateInclusion (Fin.castAddEmb D₁ : Fin D₀ ↪ Fin (D₀ + D₁))
  have hiso : Vᴴ * V = 1 := Matrix.coordinateInclusion_isometry _
  have hP : bondInterpolationMatrix D₀ D₁ 0 = V * Vᴴ :=
    coordinateInclusion_first_projection_eq_bondWeight.symm
  let e := (WithLp.linearEquiv 2 ℂ (Cfg ((D₀ + D₁) * (D₀ + D₁)) 2 → ℂ)).symm.toLinearMap
  have hleft_le : (groundSpace (mixedEndpointLeftTensor A₀ D₁) 2).map e ≤
      (groundSpace (mixedEndpointInterpolation A₀ A₁ 0) 2).map e := by
    rintro _ ⟨_, ⟨Y, rfl⟩, rfl⟩
    refine ⟨groundSpaceMap (mixedEndpointInterpolation A₀ A₁ 0) 2 (V * Y * Vᴴ),
      ⟨V * Y * Vᴴ, rfl⟩, ?_⟩
    apply PiLp.ext
    intro σ
    change groundSpaceMap (mixedEndpointInterpolation A₀ A₁ 0) 2 (V * Y * Vᴴ) σ =
      groundSpaceMap (mixedEndpointLeftTensor A₀ D₁) 2 Y σ
    have hcomp (p : Fin ((D₀ + D₁) * (D₀ + D₁))) :
        Vᴴ * mixedEndpointBase A₀ A₁ p * V = mixedEndpointLeftTensor A₀ D₁ p :=
      mixedEndpointBase_first_compression A₀ A₁ p
    have hLHS : Matrix.trace (mixedEndpointInterpolation A₀ A₁ 0 (σ 0) *
          mixedEndpointInterpolation A₀ A₁ 0 (σ 1) * (V * Y * Vᴴ)) =
        Matrix.trace (mixedEndpointLeftTensor A₀ D₁ (σ 0) *
          mixedEndpointLeftTensor A₀ D₁ (σ 1) * Y) := by
      simp only [mixedEndpointInterpolation, hP, ← hcomp]
      calc Matrix.trace (mixedEndpointBase A₀ A₁ (σ 0) * (V * Vᴴ) *
              (mixedEndpointBase A₀ A₁ (σ 1) * (V * Vᴴ)) * (V * Y * Vᴴ))
          = Matrix.trace ((mixedEndpointBase A₀ A₁ (σ 0) * (V * Vᴴ) *
              (mixedEndpointBase A₀ A₁ (σ 1) * (V * Vᴴ)) * (V * Y)) * Vᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Vᴴ * (mixedEndpointBase A₀ A₁ (σ 0) * (V * Vᴴ) *
              (mixedEndpointBase A₀ A₁ (σ 1) * (V * Vᴴ)) * (V * Y))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Vᴴ * mixedEndpointBase A₀ A₁ (σ 0) * V *
              (Vᴴ * mixedEndpointBase A₀ A₁ (σ 1) * V) * ((Vᴴ * V) * Y)) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hiso, Matrix.one_mul]
    simpa only [groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
      Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one] using hLHS
  have hcan_le : (groundSpace (mixedEndpointInterpolation A₀ A₁ 0) 2).map e ≤
      (insertedTwoSiteMap (mixedEndpointBase A₀ A₁) (bondInterpolationMatrix D₀ D₁ 0)).range := by
    rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
    refine ⟨WithLp.toLp 2 (fun p : Fin (D₀ + D₁) × Fin (D₀ + D₁) =>
      (bondInterpolationMatrix D₀ D₁ 0 * X) p.1 p.2), ?_⟩
    apply PiLp.ext
    intro σ
    change insertedTwoSiteMap (mixedEndpointBase A₀ A₁) (bondInterpolationMatrix D₀ D₁ 0)
        (WithLp.toLp 2 (fun p : Fin (D₀ + D₁) × Fin (D₀ + D₁) =>
          (bondInterpolationMatrix D₀ D₁ 0 * X) p.1 p.2)) σ =
      groundSpaceMap (mixedEndpointInterpolation A₀ A₁ 0) 2 X σ
    have hmat : Matrix.of (fun a b => (bondInterpolationMatrix D₀ D₁ 0 * X) a b) =
        bondInterpolationMatrix D₀ D₁ 0 * X := by ext a b; rfl
    simp only [insertedTwoSiteMap_apply, groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero,
      Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one,
      mixedEndpointInterpolation, hmat, Matrix.mul_assoc]
  constructor
  · rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff,
      toEuclideanLin_mixedEndpointParentInteraction,
      toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal',
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one]
    exact sub_le_sub_left (starProjection_le_of_le hcan_le) 1
  · rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff, toEuclideanLin_toMatrix'_parentInteraction,
      toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal',
      Submodule.starProjection_orthogonal', ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_one]
    exact sub_le_sub_left (starProjection_le_of_le hleft_le) 1

/-- At `γ = 1`, the literal canonical two-site parent interaction of `mixedEndpointInterpolation`
lies sandwiched between the continuous extended interaction and the canonical parent of the
embedded right endpoint. Source: GLM23, arXiv:2203.12563v3, lines 1690–1692. -/
theorem mixedEndpointParentInteraction_one_le_canonical_le_right
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁) :
    mixedEndpointParentInteraction A₀ A₁ 1 ≤
        LinearMap.toMatrix' (parentInteraction (mixedEndpointInterpolation A₀ A₁ 1) 2) ∧
      LinearMap.toMatrix' (parentInteraction (mixedEndpointInterpolation A₀ A₁ 1) 2) ≤
        LinearMap.toMatrix' (parentInteraction (mixedEndpointRightTensor A₁ D₀) 2) := by
  let V := Matrix.coordinateInclusion (Fin.natAddEmb D₀ : Fin D₁ ↪ Fin (D₀ + D₁))
  have hiso : Vᴴ * V = 1 := Matrix.coordinateInclusion_isometry _
  have hP : bondInterpolationMatrix D₀ D₁ 1 = V * Vᴴ := by
    ext a b
    simp only [bondInterpolationMatrix, Matrix.diagonal_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, V, Matrix.coordinateInclusion]
    obtain ⟨a' | a', rfl⟩ := finSumFinEquiv.surjective a
    · have hsum0 : ∑ k : Fin D₁,
          (if finSumFinEquiv (Sum.inl a') = Fin.natAddEmb D₀ k then (1 : ℂ) else 0) *
            star (if b = Fin.natAddEmb D₀ k then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : finSumFinEquiv (Sum.inl a') ≠ Fin.natAddEmb D₀ k := by
          intro h
          have hval := congrArg Fin.val h
          have ha' := a'.isLt
          simp only [finSumFinEquiv_apply_left, Fin.natAddEmb_apply, Fin.val_castAdd,
            Fin.val_natAdd] at hval
          omega
        rw [ite_eq_right_iff.mpr (fun h => (hne h).elim), zero_mul]
      rw [hsum0]
      split_ifs with hab
      · norm_num [bondInterpolationWeight]
      · rfl
    · have ha_eq : finSumFinEquiv (Sum.inr a') = Fin.natAddEmb D₀ a' := by
        apply Fin.ext
        simp only [finSumFinEquiv_apply_right, Fin.natAddEmb_apply, Fin.val_natAdd]
      rw [Finset.sum_eq_single a']
      · by_cases hab : finSumFinEquiv (Sum.inr a') = b
        · subst hab
          rw [ha_eq]
          simp [bondInterpolationWeight]
        · have hab' : Fin.natAddEmb D₀ a' ≠ b := by rwa [← ha_eq]
          rw [ite_eq_right_iff.mpr (fun h => (hab h).elim), ha_eq, ite_eq_left_iff.mpr (fun h =>
            (h rfl).elim), ite_eq_right_iff.mpr (fun h => (hab' h.symm).elim)]
          simp
      · intro k _ hk
        rw [ha_eq]
        have hne : Fin.natAddEmb D₀ a' ≠ Fin.natAddEmb D₀ k :=
          fun h => hk ((Fin.natAddEmb D₀).injective h).symm
        rw [ite_eq_right_iff.mpr (fun h => (hne h).elim), zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hcomp (p : Fin ((D₀ + D₁) * (D₀ + D₁))) :
      Vᴴ * mixedEndpointBase A₀ A₁ p * V = mixedEndpointRightTensor A₁ D₀ p := by
    ext i j
    have hsw := congrFun (congrFun (mixedEndpointBase_first_compression A₁ A₀
      (mixedEndpointPhysicalSwap D₀ D₁ p)) i) j
    have hbase := congrFun (congrFun (mixedEndpointBase_swap A₀ A₁ p) (Fin.castAdd D₀ i))
      (Fin.castAdd D₀ j)
    rw [Matrix.coordinateInclusion_compression] at hsw ⊢
    change mixedEndpointBase A₀ A₁ p (Fin.natAdd D₀ i) (Fin.natAdd D₀ j) =
      mixedEndpointLeftTensor A₁ D₀ (mixedEndpointPhysicalSwap D₀ D₁ p) i j
    rw [← hsw]
    simpa [mixedEndpointBondSwap, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd] using hbase.symm
  let e := (WithLp.linearEquiv 2 ℂ (Cfg ((D₀ + D₁) * (D₀ + D₁)) 2 → ℂ)).symm.toLinearMap
  have hright_le : (groundSpace (mixedEndpointRightTensor A₁ D₀) 2).map e ≤
      (groundSpace (mixedEndpointInterpolation A₀ A₁ 1) 2).map e := by
    rintro _ ⟨_, ⟨Y, rfl⟩, rfl⟩
    refine ⟨groundSpaceMap (mixedEndpointInterpolation A₀ A₁ 1) 2 (V * Y * Vᴴ),
      ⟨V * Y * Vᴴ, rfl⟩, ?_⟩
    apply PiLp.ext
    intro σ
    change groundSpaceMap (mixedEndpointInterpolation A₀ A₁ 1) 2 (V * Y * Vᴴ) σ =
      groundSpaceMap (mixedEndpointRightTensor A₁ D₀) 2 Y σ
    have hLHS : Matrix.trace (mixedEndpointInterpolation A₀ A₁ 1 (σ 0) *
          mixedEndpointInterpolation A₀ A₁ 1 (σ 1) * (V * Y * Vᴴ)) =
        Matrix.trace (mixedEndpointRightTensor A₁ D₀ (σ 0) *
          mixedEndpointRightTensor A₁ D₀ (σ 1) * Y) := by
      simp only [mixedEndpointInterpolation, hP, ← hcomp]
      calc Matrix.trace (mixedEndpointBase A₀ A₁ (σ 0) * (V * Vᴴ) *
              (mixedEndpointBase A₀ A₁ (σ 1) * (V * Vᴴ)) * (V * Y * Vᴴ))
          = Matrix.trace ((mixedEndpointBase A₀ A₁ (σ 0) * (V * Vᴴ) *
              (mixedEndpointBase A₀ A₁ (σ 1) * (V * Vᴴ)) * (V * Y)) * Vᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Vᴴ * (mixedEndpointBase A₀ A₁ (σ 0) * (V * Vᴴ) *
              (mixedEndpointBase A₀ A₁ (σ 1) * (V * Vᴴ)) * (V * Y))) :=
              Matrix.trace_mul_comm _ _
        _ = Matrix.trace (Vᴴ * mixedEndpointBase A₀ A₁ (σ 0) * V *
              (Vᴴ * mixedEndpointBase A₀ A₁ (σ 1) * V) * ((Vᴴ * V) * Y)) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hiso, Matrix.one_mul]
    simpa only [groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
      Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one] using hLHS
  have hcan_le : (groundSpace (mixedEndpointInterpolation A₀ A₁ 1) 2).map e ≤
      (insertedTwoSiteMap (mixedEndpointBase A₀ A₁) (bondInterpolationMatrix D₀ D₁ 1)).range := by
    rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
    refine ⟨WithLp.toLp 2 (fun p : Fin (D₀ + D₁) × Fin (D₀ + D₁) =>
      (bondInterpolationMatrix D₀ D₁ 1 * X) p.1 p.2), ?_⟩
    apply PiLp.ext
    intro σ
    change insertedTwoSiteMap (mixedEndpointBase A₀ A₁) (bondInterpolationMatrix D₀ D₁ 1)
        (WithLp.toLp 2 (fun p : Fin (D₀ + D₁) × Fin (D₀ + D₁) =>
          (bondInterpolationMatrix D₀ D₁ 1 * X) p.1 p.2)) σ =
      groundSpaceMap (mixedEndpointInterpolation A₀ A₁ 1) 2 X σ
    have hmat : Matrix.of (fun a b => (bondInterpolationMatrix D₀ D₁ 1 * X) a b) =
        bondInterpolationMatrix D₀ D₁ 1 * X := by ext a b; rfl
    simp only [insertedTwoSiteMap_apply, groundSpaceMap_apply, List.ofFn_succ, List.ofFn_zero,
      Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one,
      mixedEndpointInterpolation, hmat, Matrix.mul_assoc]
  constructor
  · rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff,
      toEuclideanLin_mixedEndpointParentInteraction,
      toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal',
      ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one]
    exact sub_le_sub_left (starProjection_le_of_le hcan_le) 1
  · rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff, toEuclideanLin_toMatrix'_parentInteraction,
      toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal',
      Submodule.starProjection_orthogonal', ContinuousLinearMap.toLinearMap_sub,
      ContinuousLinearMap.toLinearMap_one]
    exact sub_le_sub_left (starProjection_le_of_le hright_le) 1

/-- On every ring of length `N ≥ 2` and every `γ ∈ [0, 1]`, the literal canonical parent
Hamiltonian of `mixedEndpointInterpolation A₀ A₁ γ` has the exact same kernel as the continuous
extended Hamiltonian (namely the line spanned by `mpv (mixedEndpointInterpolation A₀ A₁ γ)`), and
its Hamiltonian lies above the extended Hamiltonian. Source: GLM23, lines 1690–1692. -/
theorem mixedEndpoint_canonical_ker_and_ge_extended [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor (D₀ * D₀) D₀) (A₁ : MPSTensor (D₁ * D₁) D₁)
    (h₀ : Kraus.IsInjective A₀) (h₁ : Kraus.IsInjective A₁)
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian ≤
        (parentRingInteraction (mixedEndpointInterpolation A₀ A₁ γ) 2 N).hamiltonian ∧
      LinearMap.ker (Matrix.toEuclideanLin
          (parentRingInteraction (mixedEndpointInterpolation A₀ A₁ γ) 2 N).hamiltonian) =
        (periodicMpvLineMap (mixedEndpointInterpolation A₀ A₁ γ) N).range := by
  have : NeZero N := ⟨by omega⟩
  by_cases h0 : (γ : ℝ) = 0
  · rw [h0]
    obtain ⟨hLow, hHigh⟩ := mixedEndpointParentInteraction_zero_le_canonical_le_left A₀ A₁
    have hHLow := ManyBody.Interaction.hamiltonian_translationInvariant_mono (N := N) hLow
    have hHHigh := ManyBody.Interaction.hamiltonian_translationInvariant_mono (N := N) hHigh
    obtain ⟨_, hK3⟩ := mixedEndpoint_hamiltonian_translationInvariant_comparison A₀ A₁ hN
    have hker : LinearMap.ker (Matrix.toEuclideanLin
          (parentRingInteraction (mixedEndpointInterpolation A₀ A₁ 0) 2 N).hamiltonian) =
        LinearMap.ker (Matrix.toEuclideanLin
          (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 0)).hamiltonian) := by
      have h1 := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hHLow
      have h2 := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr (hHHigh.trans hK3)
      rw [map_smul] at h2
      exact ((Matrix.isPositive_toEuclideanLin_iff.mpr
        (ManyBody.Interaction.posSemidef_hamiltonian_translationInvariant
          (posSemidef_mixedEndpointParentInteraction A₀ A₁ 0))).ker_eq_of_smul_le_of_le_smul
        (Matrix.isPositive_toEuclideanLin_iff.mpr
          (posSemidef_hamiltonian_parentRingInteraction _ 2 N))
        (a := 1) (b := 1) (c := 3) (by norm_num) (by norm_num) (by norm_num)
        (by simpa only [Complex.ofReal_one, one_smul] using h1)
        (by simpa only [Complex.ofReal_one, Complex.ofReal_ofNat, one_smul] using h2)).symm
    refine ⟨hHLow, hker.trans ?_⟩
    simpa only [h0] using
      mixedEndpoint_periodic_ker_eq_range_periodicMpvLineMap A₀ A₁ h₀ h₁ γ hN
  · by_cases h1 : (γ : ℝ) = 1
    · rw [h1]
      obtain ⟨hLow, hHigh⟩ := mixedEndpointParentInteraction_one_le_canonical_le_right A₀ A₁
      have hHLow := ManyBody.Interaction.hamiltonian_translationInvariant_mono (N := N) hLow
      have hHHigh := ManyBody.Interaction.hamiltonian_translationInvariant_mono (N := N) hHigh
      obtain ⟨_, hK3⟩ := mixedEndpoint_hamiltonian_translationInvariant_one_comparison A₀ A₁ hN
      have hker : LinearMap.ker (Matrix.toEuclideanLin
            (parentRingInteraction (mixedEndpointInterpolation A₀ A₁ 1) 2 N).hamiltonian) =
          LinearMap.ker (Matrix.toEuclideanLin
            (translationInvariant N (mixedEndpointParentInteraction A₀ A₁ 1)).hamiltonian) := by
        have h1' := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hHLow
        have h2' := Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr (hHHigh.trans hK3)
        rw [map_smul] at h2'
        exact ((Matrix.isPositive_toEuclideanLin_iff.mpr
          (ManyBody.Interaction.posSemidef_hamiltonian_translationInvariant
            (posSemidef_mixedEndpointParentInteraction A₀ A₁ 1))).ker_eq_of_smul_le_of_le_smul
          (Matrix.isPositive_toEuclideanLin_iff.mpr
            (posSemidef_hamiltonian_parentRingInteraction _ 2 N))
          (a := 1) (b := 1) (c := 3) (by norm_num) (by norm_num) (by norm_num)
          (by simpa only [Complex.ofReal_one, one_smul] using h1')
          (by simpa only [Complex.ofReal_one, Complex.ofReal_ofNat, one_smul] using h2')).symm
      refine ⟨hHLow, hker.trans ?_⟩
      simpa only [h1] using
        mixedEndpoint_periodic_ker_eq_range_periodicMpvLineMap A₀ A₁ h₀ h₁ γ hN
    · have hγ : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne γ.property.1 (Ne.symm h0), lt_of_le_of_ne γ.property.2 h1⟩
      rw [← mixedEndpoint_hamiltonian_translationInvariant_eq_of_mem_Ioo A₀ A₁ hγ N]
      exact ⟨le_rfl, mixedEndpoint_periodic_ker_eq_range_periodicMpvLineMap A₀ A₁ h₀ h₁ γ hN⟩

end SingleBlockCanonicalEndpoints

section BlockMixedClosedPath

variable {s : ℕ} {D₀ D₁ : Fin s → ℕ}
  (A₀ : ∀ x, MPSTensor (D₀ x * D₀ x) (D₀ x)) (A₁ : ∀ x, MPSTensor (D₁ x * D₁ x) (D₁ x))

/-- The continuous extended two-site parent interaction of the sector-separated block-injective
mixed path: on each diagonal sector `(x, x)` it equals
`mixedEndpointParentInteraction (A₀ x) (A₁ x) γ`, and on every off-diagonal sector `(x, y)`
(`x ≠ y`) it equals the identity penalty.
Source: GLM23, `REsubmission.tex`, lines 1690–1692 and 1726–1777. -/
noncomputable def blockMixedParentInteraction (γ : ℝ) :
    Matrix (Cfg (blockMixedPhysicalDim D₀ D₁) 2) (Cfg (blockMixedPhysicalDim D₀ D₁) 2) ℂ :=
  sectorBlockInteraction (n := fun x => (D₀ x + D₁ x) * (D₀ x + D₁ x))
    fun x => mixedEndpointParentInteraction (A₀ x) (A₁ x) γ

/-- The continuous extended local parent interaction `blockMixedParentInteraction A₀ A₁` is
continuous through both endpoints `γ = 0, 1`. Source: GLM23, lines 1690–1692, 1777. -/
theorem continuous_blockMixedParentInteraction
    [∀ x, NeZero (D₀ x)] [∀ x, NeZero (D₁ x)]
    (h₀ : ∀ x, Kraus.IsInjective (A₀ x)) (h₁ : ∀ x, Kraus.IsInjective (A₁ x)) :
    Continuous (blockMixedParentInteraction A₀ A₁) := by
  have hsum : ∀ (S : Finset (Fin s)),
      Continuous fun γ => ∑ x ∈ S,
        sectorEmbedMatrix (fun y => (D₀ y + D₁ y) * (D₀ y + D₁ y)) x 2 *
          mixedEndpointParentInteraction (A₀ x) (A₁ x) γ *
          (sectorEmbedMatrix (fun y => (D₀ y + D₁ y) * (D₀ y + D₁ y)) x 2)ᴴ := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a S ha ih =>
      simp only [Finset.sum_cons]
      refine ((continuous_const.matrix_mul
        (continuous_mixedEndpointParentInteraction (A₀ a) (A₁ a) (h₀ a) (h₁ a)
          (NeZero.pos (D₀ a)) (NeZero.pos (D₁ a)))).matrix_mul continuous_const).add ih
  unfold blockMixedParentInteraction sectorBlockInteraction
  exact continuous_const.add (hsum Finset.univ)

/-- In the open interval `(0, 1)`, `blockMixedParentInteraction A₀ A₁ γ` equals the canonical
two-site parent interaction of `blockMixedTensor A₀ A₁ γ`.
Source: GLM23, `REsubmission.tex`, lines 1690–1692 and 1777. -/
theorem blockMixedParentInteraction_eq_toMatrix'_parentInteraction {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    blockMixedParentInteraction A₀ A₁ γ =
      LinearMap.toMatrix' (parentInteraction (blockMixedTensor A₀ A₁ γ) 2) := by
  unfold blockMixedParentInteraction blockMixedTensor blockMixedInterpolation
  rw [toMatrix'_parentInteraction_toTensorFromBlocks_sectorTensor
    (n := fun y => (D₀ y + D₁ y) * (D₀ y + D₁ y))
    (D := fun y => D₀ y + D₁ y)
    (fun y => mixedEndpointInterpolation (A₀ y) (A₁ y) γ)]
  congr 1
  funext x
  exact mixedEndpointParentInteraction_eq_toMatrix'_parentInteraction (A₀ x) (A₁ x) hγ

/-- Identification of the supremum of sector-embedded single-block periodic MPV lines with
`range (blockPeriodicMpvMapES (blockMixedInterpolation A₀ A₁ γ) N)`. -/
private theorem iSup_map_range_periodicMpvLineMap_eq_range_blockPeriodicMpvMapES
    (γ : ℝ) {N : ℕ} (_hN : 0 < N) :
    (⨆ x : Fin s,
        (periodicMpvLineMap (mixedEndpointInterpolation (A₀ x) (A₁ x) γ) N).range.map
          (Matrix.toEuclideanLin
            (sectorEmbedMatrix (fun y => (D₀ y + D₁ y) * (D₀ y + D₁ y)) x N))) =
      (blockPeriodicMpvMapES (blockMixedInterpolation A₀ A₁ γ) N).range := by
  let n : Fin s → ℕ := fun y => (D₀ y + D₁ y) * (D₀ y + D₁ y)
  have hembed (x : Fin s) :
      Matrix.toEuclideanLin (sectorEmbedMatrix n x N)
          ((WithLp.linearEquiv 2 ℂ _).symm (mpv (mixedEndpointInterpolation (A₀ x) (A₁ x) γ))) =
        (WithLp.linearEquiv 2 ℂ _).symm (mpv (blockMixedInterpolation A₀ A₁ γ x)) := by
    apply PiLp.ext
    intro σ
    change ∑ ρ, sectorEmbedMatrix n x N σ ρ *
        mpv (mixedEndpointInterpolation (A₀ x) (A₁ x) γ) ρ =
      mpv (blockMixedInterpolation A₀ A₁ γ x) σ
    by_cases hσ : ∃ σ₀, σ = sectorEmbedCfgEmb n x N σ₀
    · rcases hσ with ⟨σ₀, rfl⟩
      rw [Finset.sum_eq_single σ₀]
      · simp only [sectorEmbedMatrix, Matrix.coordinateInclusion, ↓reduceIte, one_mul]
        exact (mpv_sectorTensor_self
          (fun y => mixedEndpointInterpolation (A₀ y) (A₁ y) γ) x σ₀).symm
      · intro ρ _ hρ
        have hne : sectorEmbedCfgEmb n x N σ₀ ≠ sectorEmbedCfgEmb n x N ρ :=
          fun heq => hρ ((sectorEmbedCfgEmb n x N).injective heq).symm
        simp [sectorEmbedMatrix, Matrix.coordinateInclusion, hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hLHS0 : ∑ ρ, sectorEmbedMatrix n x N σ ρ *
          mpv (mixedEndpointInterpolation (A₀ x) (A₁ x) γ) ρ = 0 := by
        refine Finset.sum_eq_zero fun ρ _ => ?_
        have hne : σ ≠ sectorEmbedCfgEmb n x N ρ := fun heq => hσ ⟨ρ, heq⟩
        simp [sectorEmbedMatrix, Matrix.coordinateInclusion, hne]
      rw [hLHS0]
      symm
      have hex : ∃ i : Fin N, (finSigmaFinEquiv.symm (σ i)).1 ≠ x := by
        by_contra hall
        push Not at hall
        apply hσ
        refine ⟨fun i => (hall i) ▸ (finSigmaFinEquiv.symm (σ i)).2, ?_⟩
        funext i
        have hi : (finSigmaFinEquiv.symm (σ i)).1 = x := hall i
        change σ i = finSigmaFinEquiv ⟨x, hi ▸ (finSigmaFinEquiv.symm (σ i)).2⟩
        conv_lhs => rw [← finSigmaFinEquiv.apply_symm_apply (σ i)]
        congr 1
        cases hi
        rfl
      rcases hex with ⟨i, hi⟩
      have hzero_mat : blockMixedInterpolation A₀ A₁ γ x (σ i) = 0 := by
        have hσi : σ i = finSigmaFinEquiv (finSigmaFinEquiv.symm (σ i)) :=
          (finSigmaFinEquiv.apply_symm_apply _).symm
        rw [hσi]
        exact sectorTensor_of_ne (fun y => mixedEndpointInterpolation (A₀ y) (A₁ y) γ) hi _
      have hword0 : Kraus.evalWord (blockMixedInterpolation A₀ A₁ γ x) (List.ofFn σ) = 0 := by
        have hmem : σ i ∈ List.ofFn σ := List.mem_ofFn.mpr ⟨i, rfl⟩
        obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
        rw [hl, Kraus.evalWord_append, Kraus.evalWord_cons, hzero_mat, Matrix.zero_mul,
          Matrix.mul_zero]
      simp [mpv_eq, coeff_eq, hword0]
  have hline (x : Fin s) (c : ℂ) :
      Matrix.toEuclideanLin (sectorEmbedMatrix n x N)
          (periodicMpvLineMap (mixedEndpointInterpolation (A₀ x) (A₁ x) γ) N c) =
        c • (WithLp.linearEquiv 2 ℂ _).symm (mpv (blockMixedInterpolation A₀ A₁ γ x)) := by
    have hdef : periodicMpvLineMap (mixedEndpointInterpolation (A₀ x) (A₁ x) γ) N c =
        c • (WithLp.linearEquiv 2 ℂ _).symm
          (mpv (mixedEndpointInterpolation (A₀ x) (A₁ x) γ)) := rfl
    rw [hdef, map_smul, hembed]
  apply le_antisymm
  · refine iSup_le fun x => ?_
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨WithLp.toLp 2 (Pi.single x c), ?_⟩
    change (blockPeriodicMpvMapES (blockMixedInterpolation A₀ A₁ γ) N)
        (WithLp.toLp 2 (Pi.single x c)) =
      Matrix.toEuclideanLin (sectorEmbedMatrix n x N)
        (periodicMpvLineMap (mixedEndpointInterpolation (A₀ x) (A₁ x) γ) N c)
    rw [hline]
    apply PiLp.ext
    intro σ
    simp [blockPeriodicMpvMapES_apply]
  · rintro _ ⟨c, rfl⟩
    have hv : (blockPeriodicMpvMapES (blockMixedInterpolation A₀ A₁ γ) N : _ →ₗ[ℂ] _) c =
        ∑ x : Fin s, Matrix.toEuclideanLin (sectorEmbedMatrix n x N)
          (periodicMpvLineMap (mixedEndpointInterpolation (A₀ x) (A₁ x) γ) N (c x)) := by
      simp_rw [hline]
      apply PiLp.ext
      intro σ
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp [blockPeriodicMpvMapES_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun x _ => Submodule.mem_iSup_of_mem x ⟨_, ⟨c x, rfl⟩, rfl⟩

/-- Throughout the closed interval `[0, 1]` (including both endpoints `γ = 0, 1`), the periodic
kernel of the continuous extended Hamiltonian `blockMixedParentInteraction A₀ A₁ γ` is spanned by
the block states `|ψ_{A_x(γ)}⟩`, for every ring of length `N ≥ 2`.
Source: GLM23, `REsubmission.tex`, lines 1690–1692 and 1777. -/
theorem ker_hamiltonian_translationInvariant_blockMixedParentInteraction
    [∀ x, NeZero (D₀ x)] [∀ x, NeZero (D₁ x)]
    (h₀ : ∀ x, Kraus.IsInjective (A₀ x)) (h₁ : ∀ x, Kraus.IsInjective (A₁ x))
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin
      (translationInvariant N (blockMixedParentInteraction A₀ A₁ γ)).hamiltonian) =
      (blockPeriodicMpvMapES (blockMixedInterpolation A₀ A₁ γ) N).range := by
  have : NeZero N := ⟨by omega⟩
  rw [blockMixedParentInteraction,
    ker_hamiltonian_translationInvariant_sectorBlockInteraction _
      (fun x => posSemidef_mixedEndpointParentInteraction (A₀ x) (A₁ x) γ) hN]
  have hker (x : Fin s) :=
    mixedEndpoint_periodic_ker_eq_range_periodicMpvLineMap (A₀ x) (A₁ x) (h₀ x) (h₁ x) γ hN
  simp_rw [hker]
  exact iSup_map_range_periodicMpvLineMap_eq_range_blockPeriodicMpvMapES A₀ A₁ γ (by omega)

/-- Throughout the closed interval `[0, 1]` (including both endpoints `γ = 0, 1`), the periodic
kernel of the literal canonical two-site parent Hamiltonian of `blockMixedTensor A₀ A₁ γ` is
spanned by the block states `|ψ_{A_x(γ)}⟩`, for every ring of length `N ≥ 2`.
Source: GLM23, `REsubmission.tex`, lines 1690–1692 and 1777. -/
theorem ker_hamiltonian_parentRingInteraction_blockMixedTensor_unitInterval
    [∀ x, NeZero (D₀ x)] [∀ x, NeZero (D₁ x)]
    (h₀ : ∀ x, Kraus.IsInjective (A₀ x)) (h₁ : ∀ x, Kraus.IsInjective (A₁ x))
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin
      (parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N).hamiltonian) =
      (blockPeriodicMpvMapES (blockMixedInterpolation A₀ A₁ γ) N).range := by
  have : NeZero N := ⟨by omega⟩
  have hblk : blockMixedTensor A₀ A₁ γ =
      toTensorFromBlocks (fun _ => 1)
        (sectorTensor fun y => mixedEndpointInterpolation (A₀ y) (A₁ y) γ) := rfl
  change LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
    (LinearMap.toMatrix' (parentInteraction (blockMixedTensor A₀ A₁ γ) 2))).hamiltonian) = _
  rw [hblk, toMatrix'_parentInteraction_toTensorFromBlocks_sectorTensor,
    ker_hamiltonian_translationInvariant_sectorBlockInteraction _
      (fun x => posSemidef_toMatrix'_parentInteraction _ 2) hN]
  have hker (x : Fin s) :=
    (mixedEndpoint_canonical_ker_and_ge_extended (A₀ x) (A₁ x) (h₀ x) (h₁ x) γ hN).2
  simp_rw [hker]
  exact iSup_map_range_periodicMpvLineMap_eq_range_blockPeriodicMpvMapES A₀ A₁ γ (by omega)

/-- The periodic ground-space projection of the continuous extended block-mixed Hamiltonian is
continuous on the entire closed interval `[0, 1]`, for every ring of length `N ≥ 2`.
Source: GLM23, `REsubmission.tex`, lines 1690–1692 and 1777. -/
theorem continuous_blockMixedParentInteraction_groundSpace_starProjection
    [∀ x, NeZero (D₀ x)] [∀ x, NeZero (D₁ x)]
    (h₀ : ∀ x, Kraus.IsInjective (A₀ x)) (h₁ : ∀ x, Kraus.IsInjective (A₁ x))
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Continuous fun γ : unitInterval =>
      (LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N
          (blockMixedParentInteraction A₀ A₁ γ)).hamiltonian)).starProjection := by
  have : NeZero N := ⟨by omega⟩
  have hker : (fun γ : unitInterval =>
      (LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N
          (blockMixedParentInteraction A₀ A₁ γ)).hamiltonian)).starProjection) =
      fun γ : unitInterval =>
        (blockPeriodicMpvMapES (blockMixedInterpolation A₀ A₁ γ) N).range.starProjection := by
    funext γ
    rw [ker_hamiltonian_translationInvariant_blockMixedParentInteraction A₀ A₁ h₀ h₁ γ hN]
  rw [hker]
  have hT : Continuous fun γ : unitInterval =>
      blockPeriodicMpvMapES (blockMixedInterpolation A₀ A₁ γ) N :=
    (continuous_blockPeriodicMpvMapES_family (fun γ : ℝ => blockMixedInterpolation A₀ A₁ γ)
      (fun x => continuous_blockMixedInterpolation A₀ A₁ x) N).comp continuous_subtype_val
  exact continuous_iff_continuousAt.mpr fun γ =>
    ContinuousLinearMap.continuousAt_range_starProjection_of_injective _
      hT.continuousAt (blockPeriodicMpvMapES_blockMixedInterpolation_injective A₀ A₁ h₀ h₁ γ hN)

/-- The periodic ground-space projection of the literal canonical parent Hamiltonian
`parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N` is continuous on the entire closed interval
`[0, 1]`, for every ring of length `N ≥ 2`.
Source: GLM23, `REsubmission.tex`, lines 1690–1692 and 1777. -/
theorem continuous_blockMixed_parentRingInteraction_groundSpace_starProjection_unitInterval
    [∀ x, NeZero (D₀ x)] [∀ x, NeZero (D₁ x)]
    (h₀ : ∀ x, Kraus.IsInjective (A₀ x)) (h₁ : ∀ x, Kraus.IsInjective (A₁ x))
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Continuous fun γ : unitInterval =>
      (LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N).hamiltonian)).starProjection := by
  have : NeZero N := ⟨by omega⟩
  have heq : (fun γ : unitInterval =>
      (LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N).hamiltonian)).starProjection) =
      fun γ : unitInterval =>
        (LinearMap.ker (Matrix.toEuclideanLin
          (translationInvariant N
            (blockMixedParentInteraction A₀ A₁ γ)).hamiltonian)).starProjection := by
    funext γ
    rw [ker_hamiltonian_parentRingInteraction_blockMixedTensor_unitInterval A₀ A₁ h₀ h₁ γ hN,
      ker_hamiltonian_translationInvariant_blockMixedParentInteraction A₀ A₁ h₀ h₁ γ hN]
  rw [heq]
  exact continuous_blockMixedParentInteraction_groundSpace_starProjection A₀ A₁ h₀ h₁ hN

/-- Identifying the endpoint limits of `tendsto_blockMixed_groundSpace_starProjection`: as `γ → γ₀`
within `(0, 1)` for any `γ₀ ∈ [0, 1]` (in particular `γ₀ ∈ {0, 1}`), the periodic ground
projections of `parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N` converge to the periodic
ground projection of both the literal canonical endpoint Hamiltonian and the continuous extended
endpoint Hamiltonian at `γ₀`. Source: GLM23, `REsubmission.tex`, lines 1690–1692 and 1777. -/
theorem tendsto_blockMixed_groundSpace_starProjection_eq_ker
    [NeZero s] [∀ x, NeZero (D₀ x)] [∀ x, NeZero (D₁ x)]
    (h₀ : ∀ x, Kraus.IsInjective (A₀ x)) (h₁ : ∀ x, Kraus.IsInjective (A₁ x))
    (γ₀ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Tendsto (fun γ : ℝ =>
      (LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N).hamiltonian)).starProjection)
      (𝓝[Set.Ioo 0 1] (γ₀ : ℝ))
      (𝓝 (LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction (blockMixedTensor A₀ A₁ γ₀) 2 N).hamiltonian)).starProjection) ∧
    Tendsto (fun γ : ℝ =>
      (LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N).hamiltonian)).starProjection)
      (𝓝[Set.Ioo 0 1] (γ₀ : ℝ))
      (𝓝 (LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N
          (blockMixedParentInteraction A₀ A₁ γ₀)).hamiltonian)).starProjection) := by
  have : NeZero N := ⟨by omega⟩
  have hlim := tendsto_blockMixed_groundSpace_starProjection A₀ A₁ h₀ h₁ γ₀ hN
  rw [← ker_hamiltonian_parentRingInteraction_blockMixedTensor_unitInterval A₀ A₁ h₀ h₁ γ₀ hN]
    at hlim
  refine ⟨hlim, ?_⟩
  rwa [ker_hamiltonian_parentRingInteraction_blockMixedTensor_unitInterval A₀ A₁ h₀ h₁ γ₀ hN,
    ← ker_hamiltonian_translationInvariant_blockMixedParentInteraction A₀ A₁ h₀ h₁ γ₀ hN] at hlim

/-- Uniform positive spectral gap across the entire closed interval `[0, 1]` and all rings of
length `N ≥ 2` for the continuous extended block-mixed Hamiltonian
`blockMixedParentInteraction A₀ A₁ γ`.
Source: GLM23, `REsubmission.tex`, lines 1690–1692 and 1777. -/
theorem exists_uniform_blockMixedParentInteraction_gap
    [∀ x, NeZero (D₀ x)] [∀ x, NeZero (D₁ x)]
    (h₀ : ∀ x, Kraus.IsInjective (A₀ x)) (h₁ : ∀ x, Kraus.IsInjective (A₁ x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (translationInvariant N (blockMixedParentInteraction A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  have hblocks : ∀ x : Fin s, ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (translationInvariant N
        (mixedEndpointParentInteraction (A₀ x) (A₁ x) γ)).hamiltonian 0 δ := fun x =>
    exists_uniform_isGapped_mixedEndpoint_hamiltonian_translationInvariant_path
      (A₀ x) (A₁ x) (h₀ x) (h₁ x)
  choose δx hδx_pos hδx_gap using hblocks
  let S : Finset ℝ := insert (1 : ℝ) (Finset.univ.image δx)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ : ℝ := S.min' hS
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact one_pos
    · rcases Finset.mem_image.mp hr' with ⟨x, _, rfl⟩
      exact hδx_pos x
  have hδ_le_one : δ ≤ 1 := Finset.min'_le S 1 (Finset.mem_insert_self _ _)
  have hδ_le_x (x : Fin s) : δ ≤ δx x :=
    Finset.min'_le S (δx x)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  refine ⟨δ, hδ_pos, fun γ N hN => ?_⟩
  have : NeZero N := ⟨by omega⟩
  exact forall_hasEigenvalue_hamiltonian_translationInvariant_sectorBlockInteraction _
    (fun x => posSemidef_mixedEndpointParentInteraction (A₀ x) (A₁ x) γ) hN hδ_le_one
    (fun x => ManyBody.forall_hasEigenvalue_mono (hδ_le_x x)
      (ManyBody.isGapped_zero_iff.mp (hδx_gap x γ N hN)).2)

/-- Uniform positive spectral gap across the entire closed interval `[0, 1]` (including both
endpoints `γ = 0, 1`) and all rings of length `N ≥ 2` for the literal canonical two-site parent
Hamiltonian `parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N`.
Source: GLM23, `REsubmission.tex`, lines 1690–1692 and 1777. -/
theorem exists_uniform_blockMixed_hamiltonian_parentRingInteraction_unitInterval_gap
    [∀ x, NeZero (D₀ x)] [∀ x, NeZero (D₁ x)]
    (h₀ : ∀ x, Kraus.IsInjective (A₀ x)) (h₁ : ∀ x, Kraus.IsInjective (A₁ x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨δ, hδ, hgap⟩ := exists_uniform_blockMixedParentInteraction_gap A₀ A₁ h₀ h₁
  refine ⟨δ, hδ, fun γ N hN => ?_⟩
  have : NeZero N := ⟨by omega⟩
  have hle : (translationInvariant N (blockMixedParentInteraction A₀ A₁ γ)).hamiltonian ≤
      (parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N).hamiltonian := by
    have hblk : blockMixedTensor A₀ A₁ γ =
        toTensorFromBlocks (fun _ => 1)
          (sectorTensor fun y => mixedEndpointInterpolation (A₀ y) (A₁ y) γ) := rfl
    change _ ≤ (translationInvariant N
      (LinearMap.toMatrix' (parentInteraction (blockMixedTensor A₀ A₁ γ) 2))).hamiltonian
    rw [hblk, toMatrix'_parentInteraction_toTensorFromBlocks_sectorTensor]
    refine ManyBody.Interaction.hamiltonian_translationInvariant_mono
      (sectorBlockInteraction_mono fun x => ?_)
    by_cases h0 : (γ : ℝ) = 0
    · rw [h0]; exact (mixedEndpointParentInteraction_zero_le_canonical_le_left (A₀ x) (A₁ x)).1
    · by_cases h1 : (γ : ℝ) = 1
      · rw [h1]; exact (mixedEndpointParentInteraction_one_le_canonical_le_right (A₀ x) (A₁ x)).1
      · have hγ : (γ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne γ.property.1 (Ne.symm h0), lt_of_le_of_ne γ.property.2 h1⟩
        rw [mixedEndpointParentInteraction_eq_toMatrix'_parentInteraction (A₀ x) (A₁ x) hγ]
  have hker : LinearMap.ker (Matrix.toEuclideanLin
        (translationInvariant N (blockMixedParentInteraction A₀ A₁ γ)).hamiltonian) =
      LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N).hamiltonian) := by
    rw [ker_hamiltonian_translationInvariant_blockMixedParentInteraction A₀ A₁ h₀ h₁ γ hN,
      ker_hamiltonian_parentRingInteraction_blockMixedTensor_unitInterval A₀ A₁ h₀ h₁ γ hN]
  have hpos := Matrix.isPositive_toEuclideanLin_iff.mpr
    (ManyBody.Interaction.posSemidef_hamiltonian_translationInvariant (N := N)
      (posSemidef_sectorBlockInteraction _
        (fun x => posSemidef_mixedEndpointParentInteraction (A₀ x) (A₁ x) γ)))
  have hord : ((1 : ℝ) : ℂ) • Matrix.toEuclideanLin
        (translationInvariant N (blockMixedParentInteraction A₀ A₁ γ)).hamiltonian ≤
      ((1 : ℝ) : ℂ) • Matrix.toEuclideanLin
        (parentRingInteraction (blockMixedTensor A₀ A₁ γ) 2 N).hamiltonian := by
    simpa only [Complex.ofReal_one, one_smul] using
      Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hle
  simpa only [one_mul, div_one] using
    hpos.forall_hasEigenvalue_of_scaled_comparison (κ := 1) (m := 1) one_pos one_pos
      hord hker (hgap γ N hN)

end BlockMixedClosedPath

end MPSTensor.MPOSymmetry
