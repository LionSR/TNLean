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

The canonical parent of this printed path need not commute with the common operators
(`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`); `JointRotatedMixedPathGap` gives the
same gap for the path whose crossing letters are rotated, where it does.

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

end ClosedIntervalUniformGap

section JointPolarHeadline

variable {s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
variable {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

end JointPolarHeadline

end
end MPSTensor.MPOSymmetry
