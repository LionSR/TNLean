/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointOpenGap
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGroundSpace
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedMPO
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockDiagonalNormalization
public import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BlockIntersectionBoundaryDecomposition
public import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace
public import TNLean.MPS.Tensor.BondReindex
public import TNLean.MPS.Transfer.Spectrum.GaugePhase
public import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
public import TNLean.MPS.ParentHamiltonian.Gap.Comparison.OpenRangeComparison
public import TNLean.MPS.ParentHamiltonian.ProjectorDefect.BlockIntervalDefectDecay
public import TNLean.MPS.ParentHamiltonian.Gap.Filtration.WholeIncrementSpectatorTransport
public import TNLean.MPS.ParentHamiltonian.Gap.Comparison.FiniteRangeKnabeGap

/-!
# Closed-interval uniform periodic gap for arbitrary-alphabet joint mixed paths

This module proves that the periodic Hamiltonian of the arbitrary-alphabet block-injective mixed
path `jointMixedEndpointInterpolation A₀ A₁ γ` admits a single positive spectral gap bound `δ > 0`
uniform over the entire closed parameter interval `γ ∈ [0, 1]` and all rings of length `N ≥ 2`,
for both the continuous extended interaction `jointMixedEndpointParentInteraction A₀ A₁ γ` and the
literal canonical parent Hamiltonian `parentRingInteraction (toTensorFromBlocks (fun _ ↦ 1)
(jointMixedEndpointInterpolation A₀ A₁ γ)) 2 N`, with no physical sector-separation assumption.

Combining this with `JointPolarSupport` and `JointMixedMPO` yields the upgraded headline theorem
`jointPolar_mixedPath_action_fusion_groundSpace_and_uniform_gap` for arbitrary simultaneously
spanning endpoint alphabets after joint polar compression.

**Scope restriction (no MPO-Hamiltonian commutation):** As documented in
`docs/paper-gaps/glm23_block_injective_mixed_path.tex`, commutation of the canonical parent
Hamiltonian with the common operators `jointMixedMPO` requires adjoint closure (failing already
for one block) and is not claimed here.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, `REsubmission.tex`, Section 5,
lines 1584–1586 and 1690–1777; finite-window compactness follows arXiv:1010.3732, Appendix A,
lines 2575–2578.
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction

open scoped Matrix BigOperators Topology ComplexOrder MatrixOrder InnerProductSpace

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

noncomputable section

variable {d₀ d₁ r : ℕ} {D₀ D₁ : Fin r → ℕ}

section ClosedIntervalUniformGap

private theorem exists_strict_jointMixedEndpoint_open_window
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hr : 0 < r) (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (γ : unitInterval) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ η : ℝ, 1 < (m : ℝ) * η ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
          (chainTranslates 2 (m + 1) (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (η : ℂ) ≤ μ := by
  by_cases hend : (γ : ℝ) = 0 ∨ (γ : ℝ) = 1
  · obtain ⟨W, hW, η, hη, hgap⟩ :=
      exists_uniform_jointMixedEndpoint_open_endpoints_gap A₀ A₁ h₀ h₁ hD₀ hD₁
    obtain ⟨n, hn⟩ := exists_lt_nsmul hη (1 : ℝ)
    let m := n + W
    have hm : 2 ≤ m := by dsimp only [m]; omega
    have hnum : 1 < (m : ℝ) * η := by
      have hnm : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by dsimp only [m]; omega : n ≤ m)
      calc
        (1 : ℝ) < n • η := hn
        _ = (n : ℝ) * η := by simp only [nsmul_eq_mul]
        _ ≤ (m : ℝ) * η := mul_le_mul_of_nonneg_right hnm hη.le
    exact ⟨m, hm, η, hnum, hgap γ hend (m + 1) (by dsimp only [m]; omega)⟩
  · have hIoo := mem_Ioo_of_not_endpoint hend
    have : ∀ x, NeZero (D₀ x + D₁ x) := fun x ↦ ⟨by have := hD₀ x; omega⟩
    have hdim : 0 < jointMixedPhysicalDim d₀ d₁ D₀ D₁ := by
      let x₀ : Fin r := ⟨0, hr⟩
      have hcard : 0 < Fintype.card (JointMixedPhysical d₀ d₁ D₀ D₁) :=
        Fintype.card_pos_iff.mpr ⟨.inr (.inl ⟨x₀, ⟨0, hD₀ x₀⟩, ⟨0, hD₁ x₀⟩⟩)⟩
      simpa [jointMixedPhysicalDim] using hcard
    have : Nonempty (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) := ⟨⟨0, hdim⟩⟩
    obtain ⟨m, hm, η, _, hnum, hgap⟩ :=
      exists_strict_window_of_parentChainInteraction_gap _ one_le_two
        (exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
          (fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ) (fun _ ↦ one_ne_zero)
          one_pos (wordTupleSpanTop_jointMixedEndpointInterpolation A₀ A₁ h₀ h₁ hIoo)
          (by decide : 1 + 1 ≤ 2))
    refine ⟨m, hm, η, ?_, ?_⟩
    · simpa only [Nat.cast_ofNat, show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num] using hnum
    · rw [jointMixedEndpoint_hamiltonian_chainTranslates_eq_of_mem_Ioo A₀ A₁ hIoo (m + 1)]
      rw [show m + 2 - 1 = m + 1 by omega] at hgap
      exact hgap

private theorem eventually_jointMixedEndpoint_periodic_long_gap
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hr : 0 < r) (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (γ₀ : unitInterval) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ᶠ γ : unitInterval in 𝓝 γ₀,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
          (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) μ → μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨m, hm, η, hnum, hgap⟩ :=
    exists_strict_jointMixedEndpoint_open_window A₀ A₁ h₀ h₁ hr hD₀ hD₁ γ₀
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hthreshold : 1 / (m : ℝ) < η :=
    (div_lt_iff₀ hmpos).2 (by simpa only [mul_comm] using hnum)
  obtain ⟨η', hη'lower, hη'upper⟩ := exists_between hthreshold
  have hnearReal : ∀ᶠ γ : ℝ in 𝓝 (γ₀ : ℝ),
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
          (chainTranslates 2 (m + 1) (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (η' : ℂ) ≤ μ := by
    refine ManyBody.eventually_forall_hasEigenvalue
      ((ManyBody.Interaction.continuous_hamiltonian_chainTranslates 2 (m + 1)).comp
        (continuous_jointMixedEndpointParentInteraction A₀ A₁ h₀ h₁ hD₀ hD₁)).continuousAt
      (Filter.Eventually.of_forall fun γ ↦
        posSemidef_hamiltonian_chainTranslates
          (posSemidef_jointMixedEndpointParentInteraction A₀ A₁ γ) (m + 1))
      ?_ hgap hη'upper
    simp_rw [ManyBody.groundSpace_zero]
    exact (continuous_ker_hamiltonian_chainTranslates_jointMixedEndpoint_starProjection
      A₀ A₁ h₀ h₁ hD₀ hD₁ (by omega : 2 ≤ m + 1)).continuousAt
  have hnear := (show ContinuousAt (fun γ : unitInterval ↦ (γ : ℝ)) γ₀
    from continuous_subtypeVal.continuousAt).eventually hnearReal
  have hnum' : 1 < (m : ℝ) * η' := by
    simpa only [mul_comm] using (div_lt_iff₀ hmpos).1 hη'lower
  let δK : ℝ := ((m : ℝ) * η' - 1) / ((m : ℝ) - 1)
  have hδK : 0 < δK := by
    apply div_pos (sub_pos.mpr hnum')
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨δE, hδE, hEndpoint⟩ :=
    exists_uniform_jointMixedEndpoint_periodic_endpoints_gap A₀ A₁ h₀ h₁ hD₀ hD₁
  refine ⟨min δK δE, lt_min hδK hδE, 2 * m, ?_⟩
  filter_upwards [hnear] with γ hOpen
  intro N _ hN
  by_cases hend : (γ : ℝ) = 0 ∨ (γ : ℝ) = 1
  · exact ManyBody.forall_hasEigenvalue_mono (min_le_right δK δE)
      (hEndpoint γ hend N (by omega))
  · have hIoo := mem_Ioo_of_not_endpoint hend
    have hOpenCan : ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (parentChainInteraction
          (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ)) 2
          (m + 2 - 1)).hamiltonian) μ → μ = 0 ∨ (η' : ℂ) ≤ μ := by
      rw [show m + 2 - 1 = m + 1 by omega,
        ← jointMixedEndpoint_hamiltonian_chainTranslates_eq_of_mem_Ioo A₀ A₁ hIoo (m + 1)]
      exact hOpen
    have hKnabe :=
      (hamiltonian_parentRingInteraction_gap_of_hamiltonian_parentChainInteraction_gap
        (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ))
        (R := 2) (m := m) (by norm_num) hm
        (by simpa only [Nat.cast_ofNat, show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num] using hnum')
        hOpenCan).2 N hN
    rw [jointMixedEndpoint_hamiltonian_translationInvariant_eq_of_mem_Ioo A₀ A₁ hIoo N]
    refine ManyBody.forall_hasEigenvalue_mono (min_le_left δK δE) ?_
    simpa only [δK, Nat.cast_ofNat, show ((2 : ℝ) - 1) ^ 2 = 1 by norm_num,
      show (m : ℝ) - 2 + 1 = (m : ℝ) - 1 by ring] using hKnabe

/-- **Closed-interval uniform periodic spectral gap without sector separation (extended
interaction).** One positive constant `δ > 0` bounds every nonzero eigenvalue of the periodic
Hamiltonian of `jointMixedEndpointParentInteraction A₀ A₁ γ` uniformly over all `γ ∈ [0, 1]` and
all ring lengths `N ≥ 2`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777; arXiv:1010.3732, Appendix A. -/
theorem exists_uniform_jointMixedEndpointParentInteraction_gap
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (translationInvariant N
          (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  by_cases hr : r = 0
  · subst hr
    refine ⟨1, one_pos, fun γ N hN ↦ ?_⟩
    have : NeZero N := ⟨by omega⟩
    intro μ hμ
    have hlocal : jointMixedEndpointParentInteraction A₀ A₁ γ = 1 := by
      apply Matrix.toEuclideanLin.injective
      rw [toEuclideanLin_jointMixedEndpointParentInteraction, toEuclideanLin_one]
      have hbot : (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁)
          (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨v, rfl⟩
        have hv : v = 0 := by ext ⟨x, _⟩; exact Fin.elim0 x
        rw [hv, map_zero]; exact Submodule.zero_mem _
      rw [hbot, Submodule.starProjection_bot, sub_zero]; rfl
    have hH : (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian =
        (N : ℂ) • (1 : Matrix _ _ ℂ) := by
      rw [hlocal, ManyBody.Interaction.hamiltonian]
      simp only [translationInvariant_term_of_le _ hN, placeAlong_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      exact (Nat.cast_smul_eq_nsmul ℂ N (1 : Matrix _ _ ℂ)).symm
    rw [hH, map_smul, toEuclideanLin_one] at hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have heq : (N : ℂ) • v = μ • v := hv.apply_eq_smul
    have hne : ∃ σ, v σ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv.2 (by ext σ; exact hall σ)
    rcases hne with ⟨σ, hσ⟩
    have hμeq : μ = (N : ℂ) := by
      have hσeq := congrArg (fun w : EuclideanSpace ℂ _ ↦ w σ) heq
      simp only [PiLp.smul_apply, smul_eq_mul] at hσeq
      exact mul_right_cancel₀ hσ hσeq.symm
    right
    rw [hμeq]
    exact_mod_cast (by omega : 1 ≤ N)
  have hcompact : IsCompact (Set.univ : Set unitInterval) := isCompact_univ
  obtain ⟨δ₀, hδ₀, N₀, hlong⟩ := hcompact.exists_uniform_pos_nat_bounds
    (fun δ N₀ γ ↦ ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin (translationInvariant N
        (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) μ → μ = 0 ∨ (δ : ℂ) ≤ μ)
    (fun hle hgap N _ hN ↦ ManyBody.forall_hasEigenvalue_mono hle (hgap N hN))
    (fun hle hgap N _ hN ↦ hgap N (hle.trans hN))
    (fun γ _ ↦ eventually_jointMixedEndpoint_periodic_long_gap A₀ A₁ h₀ h₁ (by omega) hD₀ hD₁ γ)
  obtain ⟨δ, hδ, hgap⟩ := Nat.exists_pos_forall_of_eventually
    (P := fun N δ ↦ ∀ hN : 2 ≤ N, ∀ γ : unitInterval,
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ)
    (fun N η δ hle h hN γ ↦ ManyBody.forall_hasEigenvalue_mono hle (h hN γ))
    (fun N ↦ by
      by_cases hN : 2 ≤ N
      · have : NeZero N := ⟨by omega⟩
        obtain ⟨η, hη, hfixed⟩ := hcompact.exists_uniform_forall_hasEigenvalue
          (((ManyBody.Interaction.continuous_hamiltonian_translationInvariant 2 N).comp
            (continuous_jointMixedEndpointParentInteraction A₀ A₁ h₀ h₁ hD₀ hD₁)).comp
            continuous_subtypeVal)
          (fun γ ↦ posSemidef_hamiltonian_translationInvariant
            (posSemidef_jointMixedEndpointParentInteraction A₀ A₁ γ))
          (by
            simp_rw [ManyBody.groundSpace_zero]
            exact continuous_jointMixedEndpointParentInteraction_groundSpace_starProjection
              A₀ A₁ h₀ h₁ hD₀ hD₁ hN)
        exact ⟨η, hη, fun _ γ ↦ hfixed γ (Set.mem_univ γ)⟩
      · exact ⟨1, one_pos, fun h ↦ (hN h).elim⟩)
    hδ₀ (fun N hN _ γ ↦ by
      have : NeZero N := ⟨by omega⟩
      exact hlong γ (Set.mem_univ γ) N hN)
  exact ⟨δ, hδ, fun γ N hN ↦ hgap N hN γ⟩

/-- **Closed-interval uniform periodic spectral gap without sector separation (literal canonical
parent Hamiltonian).** One positive constant `δ > 0` bounds every nonzero eigenvalue of the literal
canonical parent Hamiltonian `parentRingInteraction (toTensorFromBlocks (fun _ ↦ 1)
(jointMixedEndpointInterpolation A₀ A₁ γ)) 2 N` uniformly over all `γ ∈ [0, 1]` and all `N ≥ 2`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1690–1777. -/
theorem exists_uniform_jointMixed_hamiltonian_parentRingInteraction_unitInterval_gap
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (parentRingInteraction
          (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ))
          2 N).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨δ, hδ, hGap⟩ :=
    exists_uniform_jointMixedEndpointParentInteraction_gap A₀ A₁ h₀ h₁ hD₀ hD₁
  refine ⟨δ, hδ, fun γ N hN ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  have hExt_pos : (Matrix.toEuclideanLin
      (translationInvariant N
        (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_hamiltonian_translationInvariant
        (posSemidef_jointMixedEndpointParentInteraction A₀ A₁ γ))
  have hcomp := jointMixedEndpoint_canonical_ker_and_ge_extended A₀ A₁ h₀ h₁ hD₀ hD₁ γ hN
  have hker : LinearMap.ker (Matrix.toEuclideanLin
      (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian) =
      LinearMap.ker (Matrix.toEuclideanLin
        (parentRingInteraction
          (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ))
          2 N).hamiltonian) :=
    (ker_hamiltonian_translationInvariant_jointMixedEndpointParentInteraction
      A₀ A₁ h₀ h₁ hD₀ hD₁ γ hN).trans hcomp.2.symm
  have hscaled := hExt_pos.forall_hasEigenvalue_of_scaled_comparison one_pos one_pos
    (by simpa only [Complex.ofReal_one, one_smul] using
      Matrix.toEuclideanLin_le_toEuclideanLin_iff.mpr hcomp.1)
    hker (hGap γ N hN)
  simpa only [one_mul, div_one] using hscaled

end ClosedIntervalUniformGap

section JointPolarHeadline

variable {s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
variable {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- **Full arbitrary-alphabet block-injective mixed path after joint polar compression.**
Compressing arbitrary simultaneously spanning endpoint block families `A₀, A₁` and MPO algebras
`O₀, O₁` via `jointPolarPosTensor` and `jointPolarSupportMPO` (without any physical
sector-separation hypothesis) yields a common MPO family `J` on
`JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁` together with:
1. exact block action on every block at every real parameter `γ : ℝ`;
2. exact periodic MPO fusion algebra with the original multiplicities `N`;
3. exact periodic ground space `range (blockPeriodicMpvMapES ...)` across the entire closed
   interval `γ ∈ [0, 1]` and all ring lengths `K ≥ 2`, for both the continuous extended interaction
   and the literal canonical parent Hamiltonian, with continuous ground-space projection on
   `[0, 1]`;
4. one positive spectral gap bound `δ > 0` uniform over the entire closed interval `γ ∈ [0, 1]` and
   all ring lengths `K ≥ 2`, for both the continuous extended interaction and the literal canonical
   parent Hamiltonian.
Source: GLM23, arXiv:2203.12563v3, `REsubmission.tex`, lines 1584–1586 and 1690–1777. -/
theorem jointPolar_mixedPath_action_fusion_groundSpace_and_uniform_gap
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (hL : ∀ a b x y, MPOTensor.actionLMatrix WF₀ VA₀ WA₀ a b x y =
      MPOTensor.actionLMatrix WF₁ VA₁ WA₁ a b x y) :
    let B₀ := jointPolarPosTensor A₀
    let B₁ := jointPolarPosTensor A₁
    let P₀ := fun a ↦ jointPolarSupportMPO A₀ (O₀ a)
    let P₁ := fun a ↦ jointPolarSupportMPO A₁ (O₁ a)
    let J := fun a ↦ jointMixedMPO (P₀ a) (P₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
    (∀ a x (γ : ℝ),
      IsBiorthogonalDecomposition
        (MPOTensor.actTensor (J a) (jointMixedEndpointInterpolation B₀ B₁ γ x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ jointMixedEndpointInterpolation B₀ B₁ γ q.1)
        (fun q ↦ blockMixedMPOAnalysis (VA₀ a x q.1 q.2) (VA₁ a x q.1 q.2))
        (fun q ↦ blockMixedMPOSynthesis (WA₀ a x q.1 q.2) (WA₁ a x q.1 q.2))) ∧
    MPOTensor.IsMPOFusionAlgebra J N ∧
    (∀ (γ : unitInterval) (K : ℕ) (hK : 2 ≤ K), haveI : NeZero K := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin
          (translationInvariant K (jointMixedEndpointParentInteraction B₀ B₁ γ)).hamiltonian) =
        (blockPeriodicMpvMapES (jointMixedEndpointInterpolation B₀ B₁ γ) K).range ∧
      LinearMap.ker (Matrix.toEuclideanLin
          (parentRingInteraction
            (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation B₀ B₁ γ))
            2 K).hamiltonian) =
        (blockPeriodicMpvMapES (jointMixedEndpointInterpolation B₀ B₁ γ) K).range) ∧
    (∀ (K : ℕ) (hK : 2 ≤ K), haveI : NeZero K := ⟨by omega⟩;
      Continuous fun γ : unitInterval ↦
        (LinearMap.ker (Matrix.toEuclideanLin
          (translationInvariant K
            (jointMixedEndpointParentInteraction B₀ B₁ γ)).hamiltonian)).starProjection) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ (γ : unitInterval) (K : ℕ) (hK : 2 ≤ K), haveI : NeZero K := ⟨by omega⟩;
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
          (translationInvariant K (jointMixedEndpointParentInteraction B₀ B₁ γ)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
          (parentRingInteraction
            (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation B₀ B₁ γ))
            2 K).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ)) := by
  dsimp only
  have hSpanB₀ := wordTupleSpanTop_jointPolarPosTensor A₀ hSpan₀
  have hSpanB₁ := wordTupleSpanTop_jointPolarPosTensor A₁ hSpan₁
  have hHead := jointPolar_mixedPath_action_fusion_and_endpoint_gap
    O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
    hF₀ hA₀ hF₁ hA₁ hSpan₀ hSpan₁ hD₀ hD₁ hL
  obtain ⟨δ₁, hδ₁, hGapExt⟩ := exists_uniform_jointMixedEndpointParentInteraction_gap
    (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) hSpanB₀ hSpanB₁ hD₀ hD₁
  obtain ⟨δ₂, hδ₂, hGapCan⟩ :=
    exists_uniform_jointMixed_hamiltonian_parentRingInteraction_unitInterval_gap
      (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) hSpanB₀ hSpanB₁ hD₀ hD₁
  refine ⟨hHead.1, hHead.2.1,
    fun γ K hK ↦
      haveI : NeZero K := ⟨by omega⟩
      ⟨ker_hamiltonian_translationInvariant_jointMixedEndpointParentInteraction
          _ _ hSpanB₀ hSpanB₁ hD₀ hD₁ γ hK,
        ker_hamiltonian_parentRingInteraction_jointMixedTensor_unitInterval
          _ _ hSpanB₀ hSpanB₁ hD₀ hD₁ γ hK⟩,
    fun K hK ↦ continuous_jointMixedEndpointParentInteraction_groundSpace_starProjection
      _ _ hSpanB₀ hSpanB₁ hD₀ hD₁ hK,
    ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun γ K hK ↦
      haveI : NeZero K := ⟨by omega⟩
      ⟨ManyBody.forall_hasEigenvalue_mono (min_le_left _ _) (hGapExt γ K hK),
        ManyBody.forall_hasEigenvalue_mono (min_le_right _ _) (hGapCan γ K hK)⟩⟩⟩

end JointPolarHeadline

end
end MPSTensor.MPOSymmetry
