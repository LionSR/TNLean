/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryActionLMatrix
import TNLean.MPS.Symmetry.GappedPath.GappedInteractionPathComposition
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointBlockSum
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.ActionLMatrixGaugeEquiv
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.EndpointAttachmentCommutation

/-!
# Scoped phase-classification capstone for injective MPO-symmetric MPS

Building on `EndpointAttachmentCommutation` and `ActionLMatrixGaugeEquiv`, this module
concatenates the reversed left canonical-parent attachment, the arbitrary-alphabet mixed
path, and the right canonical-parent attachment into a single continuous, uniformly gapped,
unique-ground-state, MPO-symmetric path on `[0, 1]` between the actual embedded canonical
endpoint parents `H₀, H₁`, and packages the scoped necessity-and-sufficiency phase-classification
capstone for Garre-Rubio, Lootens, and Molnár (`arXiv:2203.12563v3`, Section 5):

1. **Concatenated MPO-symmetric gapped path:** `MPOSymmetricGappedInteractionPath` with
   reversal, concatenation (`Path.trans`), and the concrete three-stage path
   `arbitraryPhysicalMixedCanonicalParentPath` connecting the embedded canonical endpoint
   parents `H₀` and `H₁`.
2. **Differentiable fixed-bond single-block necessity:**
   `exists_singleBlock_actionLMatrix_regauge_of_hasDerivAt` and
   `exists_singleBlock_actionLMatrixGaugeEquiv_of_hasDerivAt` prove that along a connected
   open differentiable path of fixed-bond injective single-block states with span-valued
   analysis derivatives, `actionLMatrix` at any two points satisfy `ActionLMatrixGaugeEquiv`.
3. **Gauge-equivalent scoped sufficiency and combined classification capstones:**
   - `injective_mpo_phase_sufficiency_of_scalarGram`: automatic multiplicity-one
     periodic-adjoint scalar-Gram sufficiency (covering arbitrary non-on-site group MPOs)
     from `ActionLMatrixGaugeEquiv`, with one-site injective common fusing MPOs.
   - `injective_mpo_phase_sufficiency_of_fusion_lMatrix`: arbitrary-multiplicity
     sufficiency from `UnitaryActionLMatrixGaugeEquiv` and unit-channel fusion-cap alignment
     with normal (3-site injective) common fusing MPOs.
   - `injective_mpo_phase_classification_scoped_capstone` and
     `injective_mpo_phase_classification_gaugeEquiv_capstone`: combined scoped sufficiency
     and fixed-bond differentiable necessity sharing the exact `ActionLMatrixGaugeEquiv`
     invariant.

**Scope restriction (adjoint closure, support injectivity, and fixed-bond necessity):**
commutation of the canonical parent interactions with `arbitraryPhysicalMixedMPO` requires
union adjoint closure of the two-site boundary range (refuted without it in
`MixedEndpointAdjointObstruction`), normality uses injectivity of the polar-support-compressed
endpoint operators, and the necessity half covers differentiable fixed-bond paths (with
span-valued analysis derivatives) rather than arbitrary continuous or varying-bond
Hamiltonian paths. See `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex` and
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, `REsubmission.tex`,
Section 5 (`defphase`, lines 1240–1331, 1387–1551, and 1582–1692).
-/

open MPTensor ManyBody
open scoped Matrix MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator

namespace MPSTensor
namespace MPOSymmetry

/-! ### Concatenated MPO-symmetric gapped interaction paths -/

section MPOSymmetricPath

/-- A common-space MPO-symmetric gapped path between two nearest-neighbor interactions,
with unique zero-energy periodic ground state and uniform positive spectral gap across all
parameters `γ ∈ [0, 1]` and all ring lengths `N ≥ 2`.
Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, Section 5, `defphase`,
lines 1240–1259 and 1328–1331. -/
structure MPOSymmetricGappedInteractionPath {ι : Type*} {d : ℕ} {χ : ι → ℕ}
    (O : ∀ a : ι, MPOTensor d (χ a))
    (h₀ h₁ : MPOTensor.ChainOperator d 2) where
  /-- The two-site local interaction along the path. -/
  interaction : ℝ → MPOTensor.ChainOperator d 2
  /-- Initial endpoint interaction. -/
  interaction_zero : interaction 0 = h₀
  /-- Final endpoint interaction. -/
  interaction_one : interaction 1 = h₁
  /-- Every interaction on `[0, 1]` is Hermitian. -/
  hermitian : ∀ γ ∈ Set.Icc (0 : ℝ) 1, (interaction γ).IsHermitian
  /-- Operator-norm bound `‖h(γ)‖ ≤ 1` on `[0, 1]`. -/
  norm_le_one : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ‖interaction γ‖ ≤ 1
  /-- Continuity on `[0, 1]`. -/
  continuous : ContinuousOn interaction (Set.Icc (0 : ℝ) 1)
  /-- Uniform positive spectral gap above zero across `[0, 1]` and all `N ≥ 2`. -/
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N (interaction γ)).hamiltonian 0 δ
  /-- Unique periodic ground state across `[0, 1]` and all `N ≥ 2`. -/
  groundSpace_finrank : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (Interaction.translationInvariant N (interaction γ)).hamiltonian)) = 1
  /-- Every periodic Hamiltonian commutes with every periodic MPO in the symmetry family. -/
  symmetric : ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ a : ι,
    ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (Interaction.translationInvariant N (interaction γ)).hamiltonian
        (MPOTensor.mpo (O a) N)

namespace MPOSymmetricGappedInteractionPath

variable {ι : Type*} {d : ℕ} {χ : ι → ℕ} {O : ∀ a : ι, MPOTensor d (χ a)}
  {h₀ h₁ h₂ : MPOTensor.ChainOperator d 2}

/-- Reversing an MPO-symmetric gapped path exchanges its endpoints and preserves the uniform
gap, unique ground state, and MPO commutation. Source: GLM23, `defphase`. -/
def reverse (P : MPOSymmetricGappedInteractionPath O h₀ h₁) :
    MPOSymmetricGappedInteractionPath O h₁ h₀ where
  interaction γ := P.interaction (1 - γ)
  interaction_zero := by simpa using P.interaction_one
  interaction_one := by simpa using P.interaction_zero
  hermitian γ hγ := P.hermitian _ (Set.Icc.one_sub_mem hγ)
  norm_le_one γ hγ := P.norm_le_one _ (Set.Icc.one_sub_mem hγ)
  continuous := P.continuous.comp (continuous_const.sub continuous_id).continuousOn
    (fun _ hγ => Set.Icc.one_sub_mem hγ)
  gap := by
    obtain ⟨δ, hδ, hgap⟩ := P.gap
    exact ⟨δ, hδ, fun γ hγ => hgap (1 - γ) (Set.Icc.one_sub_mem hγ)⟩
  groundSpace_finrank γ hγ := P.groundSpace_finrank _ (Set.Icc.one_sub_mem hγ)
  symmetric γ hγ := P.symmetric _ (Set.Icc.one_sub_mem hγ)

/-- Underlying topological path on `[0, 1]`. -/
noncomputable def toPath (P : MPOSymmetricGappedInteractionPath O h₀ h₁) : Path h₀ h₁ :=
  Path.ofLine P.continuous P.interaction_zero P.interaction_one

/-- Concatenation of two MPO-symmetric gapped paths preserves continuity, norm bound, uniform
gap (taking the minimum), unique ground state, and periodic MPO symmetry.
Source: GLM23, `defphase`. -/
noncomputable def trans (P : MPOSymmetricGappedInteractionPath O h₀ h₁)
    (Q : MPOSymmetricGappedInteractionPath O h₁ h₂) :
    MPOSymmetricGappedInteractionPath O h₀ h₂ := by
  have hmem (γ : ℝ) :
      (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.toPath.trans Q.toPath).extend γ = P.interaction t) ∨
      (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.toPath.trans Q.toPath).extend γ = Q.interaction t) := by
    have h : (P.toPath.trans Q.toPath).extend γ ∈
        Set.range P.toPath ∪ Set.range Q.toPath := by
      rw [← Path.trans_range, ← Path.extend_range]
      exact Set.mem_range_self γ
    rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inl ⟨t, t.property, ht.symm⟩
    · exact Or.inr ⟨t, t.property, ht.symm⟩
  refine {
    interaction := (P.toPath.trans Q.toPath).extend
    interaction_zero := Path.extend_zero _
    interaction_one := Path.extend_one _
    hermitian := fun γ _ => by
      rcases hmem γ with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · rw [heq]; exact P.hermitian t ht
      · rw [heq]; exact Q.hermitian t ht
    norm_le_one := fun γ _ => by
      rcases hmem γ with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · rw [heq]; exact P.norm_le_one t ht
      · rw [heq]; exact Q.norm_le_one t ht
    continuous := (P.toPath.trans Q.toPath).continuous_extend.continuousOn
    gap := by
      obtain ⟨δ₀, hδ₀, hgap₀⟩ := P.gap
      obtain ⟨δ₁, hδ₁, hgap₁⟩ := Q.gap
      refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun γ _ N hN => ?_⟩
      rcases hmem γ with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · rw [heq]; exact (hgap₀ t ht N hN).mono (min_le_left δ₀ δ₁)
      · rw [heq]; exact (hgap₁ t ht N hN).mono (min_le_right δ₀ δ₁)
    groundSpace_finrank := fun γ _ N hN => by
      rcases hmem γ with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · rw [heq]; exact P.groundSpace_finrank t ht N hN
      · rw [heq]; exact Q.groundSpace_finrank t ht N hN
    symmetric := fun γ _ a N hN => by
      rcases hmem γ with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
      · rw [heq]; exact P.symmetric t ht a N hN
      · rw [heq]; exact Q.symmetric t ht a N hN
  }

end MPOSymmetricGappedInteractionPath

/-- The enlarged mixed local interaction has operator norm at most one at every real parameter.
Source: GLM23, Section 5, lines 1690–1692. -/
theorem arbitraryPhysicalMixedInteraction_norm_le_one {d₀ d₁ D₀ D₁ : ℕ}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁) (γ : ℝ) :
    ‖arbitraryPhysicalMixedInteraction A₀ A₁ γ‖ ≤ 1 := by
  have hle_one : mixedEndpointParentInteraction (polarPosTensor A₀) (polarPosTensor A₁) γ ≤ 1 := by
    rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff]
    have hone : Matrix.toEuclideanLin
        (1 : MPOTensor.ChainOperator ((D₀ + D₁) * (D₀ + D₁)) 2) = 1 := by
      ext v σ; simp
    rw [hone, toEuclideanLin_mixedEndpointParentInteraction]
    change (1 - (1 - (insertedTwoSiteMap
      (mixedEndpointBase (polarPosTensor A₀) (polarPosTensor A₁))
      (bondInterpolationMatrix D₀ D₁ γ)).range.starProjection.toLinearMap)).IsPositive
    rw [sub_sub_cancel]
    exact (Submodule.isSymmetricProjection_starProjection _).isPositive
  have hle : arbitraryPhysicalMixedInteraction A₀ A₁ γ ≤ 1 := by
    have hm := isometricInteractionExtension_mono
      (commonFixedPointInclusion ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁) hle_one
    simpa [arbitraryPhysicalMixedInteraction, isometricInteractionExtension] using hm
  have h1 : ‖(1 : MPOTensor.ChainOperator ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) 2)‖ ≤ 1 := by
    by_cases hne : Nonempty (Cfg ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) 2)
    · have : Nontrivial (MPOTensor.ChainOperator ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) 2) :=
        ⟨1, 0, fun h => by simpa using congrFun (congrFun h hne.some) hne.some⟩
      simp
    · have : Subsingleton (MPOTensor.ChainOperator ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) 2) :=
        ⟨fun _ _ => Matrix.ext fun i _ => (hne ⟨i⟩).elim⟩
      rw [Subsingleton.elim (1 : _) 0, norm_zero]; exact zero_le_one
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
    (arbitraryPhysicalMixedInteraction_posSemidef A₀ A₁ γ).nonneg).trans h1

/-- **The three-stage concatenated MPO-symmetric gapped path between the actual embedded
canonical endpoint parents.** Concatenates `(left attachment)⁻¹ ++ (middle mixed path) ++
(right attachment)` on `[0, 1]`, connecting `arbitraryPhysicalEndpointParentInteraction A₀ A₁ false`
to `arbitraryPhysicalEndpointParentInteraction A₀ A₁ true`, under union adjoint closure of the
two-site boundary ranges of the common MPO family.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, `defphase`, lines 1240–1331 and 1582–1692. -/
noncomputable def arbitraryPhysicalMixedCanonicalParentPath
    {ι : Type*} {d₀ d₁ D₀ D₁ : ℕ} {χ₀ χ₁ m : ι → ℕ}
    [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (T₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (V₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (V₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (W₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (W₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (V₀ a) (W₀ a))
    (h₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (T₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (V₁ a) (W₁ a))
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (MPOTensor.mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a)
            (V₀ a) (V₁ a) (W₀ a) (W₁ a)) X 2)ᴴ =
          MPOTensor.mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b)
            (V₀ b) (V₁ b) (W₀ b) (W₁ b)) Y 2) :
    MPOSymmetricGappedInteractionPath
      (fun a => arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a))
      (arbitraryPhysicalEndpointParentInteraction A₀ A₁ false)
      (arbitraryPhysicalEndpointParentInteraction A₀ A₁ true) := by
  let Omix : ∀ a, MPOTensor ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) (χ₀ a + χ₁ a) :=
    fun a => arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a)
  let mkAttach (right : Bool) :
      MPOSymmetricGappedInteractionPath Omix
        (arbitraryPhysicalMixedInteraction A₀ A₁ (if right then 1 else 0))
        (arbitraryPhysicalEndpointParentInteraction A₀ A₁ right) :=
    { interaction := arbitraryPhysicalEndpointAttachment A₀ A₁ right
      interaction_zero := arbitraryPhysicalEndpointAttachment_zero A₀ A₁ right
      interaction_one := arbitraryPhysicalEndpointAttachment_one A₀ A₁ right
      hermitian := fun t ht =>
        (arbitraryPhysicalEndpointAttachment_posSemidef A₀ A₁ hInj₀ hInj₁ right ht.1).isHermitian
      norm_le_one := fun t ht =>
        arbitraryPhysicalEndpointAttachment_norm_le_one A₀ A₁ hInj₀ hInj₁ right ht
      continuous := (continuous_arbitraryPhysicalEndpointAttachment A₀ A₁ right).continuousOn
      gap := by
        obtain ⟨δ, hδ, -, hgap⟩ :=
          exists_uniform_arbitraryPhysicalEndpointAttachment_gap A₀ A₁ hInj₀ hInj₁
        exact ⟨δ, hδ, fun t ht N hN => hgap right ⟨t, ht⟩ N hN⟩
      groundSpace_finrank := fun t ht N hN =>
        arbitraryPhysicalEndpointAttachment_groundSpace_finrank A₀ A₁ hInj₀ hInj₁ right ht.1 hN
      symmetric := fun t _ a N hN =>
        hamiltonian_arbitraryPhysicalEndpointAttachment_commute_mpo_of_union
          A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ hstar right t hN a }
  let mid : MPOSymmetricGappedInteractionPath Omix
      (arbitraryPhysicalMixedInteraction A₀ A₁ 0)
      (arbitraryPhysicalMixedInteraction A₀ A₁ 1) :=
    { interaction := arbitraryPhysicalMixedInteraction A₀ A₁
      interaction_zero := rfl
      interaction_one := rfl
      hermitian := fun γ _ => (arbitraryPhysicalMixedInteraction_posSemidef A₀ A₁ γ).isHermitian
      norm_le_one := fun γ _ => arbitraryPhysicalMixedInteraction_norm_le_one A₀ A₁ γ
      continuous := (continuous_arbitraryPhysicalMixedInteraction A₀ A₁ hInj₀ hInj₁).continuousOn
      gap := by
        obtain ⟨δ, hδ, -, hgap⟩ :=
          exists_uniform_arbitraryPhysicalMixed_periodic_path_gap A₀ A₁ hInj₀ hInj₁
        exact ⟨δ, hδ, fun γ hγ N hN => hgap ⟨γ, hγ⟩ N hN⟩
      groundSpace_finrank := fun γ hγ N hN =>
        arbitraryPhysicalMixedInteraction_groundSpace_finrank A₀ A₁ hInj₀ hInj₁ ⟨γ, hγ⟩ hN
      symmetric := fun γ hγ a N hN => by
        have : NeZero N := ⟨by omega⟩
        rw [← MPOTensor.mpoWithBoundary_one]
        refine Commute.sum_left _ _ _ fun i _ => ?_
        rw [Interaction.translationInvariant_term_of_le _ hN i]
        exact MPOTensor.placeAlong_ringWindow_commute_mpoWithBoundary _ hN i _
          (arbitraryPhysicalMixedInteraction_commute_mpoWithBoundary_of_union
            A₀ A₁ T₀ T₁ V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ hstar hγ a)
          (Subalgebra.one_mem _) }
  exact ((mkAttach false).reverse.trans mid).trans (mkAttach true)

end MPOSymmetricPath

/-! ### Differentiable fixed-bond single-block necessity and scoped capstone -/

section ScopedPhaseCapstone

open MPOTensor

private theorem singleBlock_to_finOne_decomp {d D χ m : ℕ}
    {O : MPOTensor d χ} {A : MPSTensor d D}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (actTensor O A) (fun _ : Fin m => A) V W) :
    IsBiorthogonalDecomposition (actTensor O A) (fun _ : (_ : Fin 1) × Fin m => A)
      (fun q => V q.2) (fun q => W q.2) where
  retract q := h.retract q.2
  orthogonal q₁ q₂ hq := h.orthogonal q₁.2 q₂.2 fun h2 => hq (by
    cases q₁; cases q₂; exact Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h2))
  letter p := by rw [h.letter p, Fintype.sum_sigma, Fin.sum_univ_one]

/-- **Single-block differentiable fixed-bond necessity packaged as `ActionLMatrixGaugeEquiv`.**
Fix the operator blocks `O`, exact fusion maps `(VF, WF)`, and a positive state bond dimension
`D`. On a connected open parameter set `U`, let `A γ` be injective single-block tensors with
exact action decompositions `(VA γ, WA γ)` whose analysis maps are differentiable at every
`γ ∈ U` with derivative in the span of the action maps there,
`dV^i = ∑_{i'} X(γ)[i, i'] V^{i'}(γ)`. Then for any `γ₀, γ ∈ U`, `actionLMatrix` at `γ` and
`γ₀` satisfy `MPOTensor.ActionLMatrixGaugeEquiv`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5.2, lines 1387–1551. -/
theorem exists_singleBlock_actionLMatrixGaugeEquiv_of_hasDerivAt
    {d r D : ℕ} {χ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b,
      IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (Nf a b c) => O q.1)
        (fun q => VF a b q.1 q.2) (fun q => WF a b q.1 q.2))
    {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {A : ℝ → MPSTensor d D}
    {VA : ℝ → ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
    {WA : ℝ → ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
    (hA : ∀ γ ∈ U, ∀ a,
      IsBiorthogonalDecomposition (actTensor (O a) (A γ))
        (fun _ : Fin (m a) => A γ) (VA γ a) (WA γ a))
    (hInj : ∀ γ ∈ U, Kraus.IsInjective (A γ)) (hD : 0 < D)
    (X : ℝ → ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ)
    (hdV : ∀ γ ∈ U, ∀ a i u v, HasDerivAt (fun γ' => VA γ' a i u v)
      ((∑ i', X γ a i i' • VA γ a i') u v) γ)
    {γ₀ γ : ℝ} (hγ₀ : γ₀ ∈ U) (hγ : γ ∈ U) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 => D) (D₁ := fun _ : Fin 1 => D)
      (M := fun a _ _ => m a)
      WF (fun a _ _ => VA γ a) (fun a _ _ => WA γ a)
      WF (fun a _ _ => VA γ₀ a) (fun a _ _ => WA γ₀ a) :=
  exists_actionLMatrixGaugeEquiv_of_hasDerivAt VF WF hF hUo hUc
    (A := fun t (_ : Fin 1) => A t)
    (VA := fun t a (_ _ : Fin 1) => VA t a)
    (WA := fun t a (_ _ : Fin 1) => WA t a)
    (fun t ht a _ => singleBlock_to_finOne_decomp (hA t ht a))
    (fun t ht _ => hInj t ht)
    (fun _ _ x y hxy => (hxy (Subsingleton.elim x y)).elim)
    (fun _ => hD)
    (fun t a _ _ => X t a)
    (fun t ht a _ _ i u v => hdV t ht a i u v)
    hγ₀ hγ

/-- **Single-block differentiable fixed-bond L-symbol gauge invariance.**
Explicit matrix-gauge form of `exists_singleBlock_actionLMatrixGaugeEquiv_of_hasDerivAt`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5.2, lines 1387–1551. -/
theorem exists_singleBlock_actionLMatrix_regauge_of_hasDerivAt
    {d r D : ℕ} {χ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b,
      IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (Nf a b c) => O q.1)
        (fun q => VF a b q.1 q.2) (fun q => WF a b q.1 q.2))
    {U : Set ℝ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {A : ℝ → MPSTensor d D}
    {VA : ℝ → ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
    {WA : ℝ → ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
    (hA : ∀ γ ∈ U, ∀ a,
      IsBiorthogonalDecomposition (actTensor (O a) (A γ))
        (fun _ : Fin (m a) => A γ) (VA γ a) (WA γ a))
    (hInj : ∀ γ ∈ U, Kraus.IsInjective (A γ)) (hD : 0 < D)
    (X : ℝ → ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ)
    (hdV : ∀ γ ∈ U, ∀ a i u v, HasDerivAt (fun γ' => VA γ' a i u v)
      ((∑ i', X γ a i i' • VA γ a i') u v) γ)
    {γ₀ γ : ℝ} (hγ₀ : γ₀ ∈ U) (hγ : γ ∈ U) :
    ∃ G : ∀ a, GL (Fin (m a)) ℂ,
      ∀ (a b c : Fin r) (i : Fin (m a)) (j : Fin (m b)) (k : Fin (m c)) (μ : Fin (Nf a b c)),
        actionLMatrix (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
            WF (fun a _ _ => VA γ a) (fun a _ _ => WA γ a) a b 0 0 ⟨0, i, j⟩ ⟨c, k, μ⟩ =
          ∑ i', ∑ j', ∑ k',
            (↑(G a) : Matrix (Fin (m a)) (Fin (m a)) ℂ) i i' *
              (↑(G b) : Matrix (Fin (m b)) (Fin (m b)) ℂ) j j' *
              (↑((G c)⁻¹) : Matrix (Fin (m c)) (Fin (m c)) ℂ) k' k *
              actionLMatrix (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
                WF (fun a _ _ => VA γ₀ a) (fun a _ _ => WA γ₀ a)
                a b 0 0 ⟨0, i', j'⟩ ⟨c, k', μ⟩ := by
  obtain ⟨G, hG⟩ := exists_singleBlock_actionLMatrixGaugeEquiv_of_hasDerivAt
    VF WF hF hUo hUc hA hInj hD X hdV hγ₀ hγ
  exact ⟨fun a => G a 0 0, fun a b c i j k μ => hG a b c 0 0 0 i j k μ⟩

private theorem finOne_to_singleBlock_decomp {d D χ m : ℕ}
    {O : MPOTensor d χ} {A : MPSTensor d D}
    {V : Fin 1 → Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin 1 → Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (h : IsBiorthogonalDecomposition (actTensor O A) (fun _ : (_ : Fin 1) × Fin m => A)
      (fun q => V q.1 q.2) (fun q => W q.1 q.2)) :
    IsBiorthogonalDecomposition (actTensor O A) (fun _ : Fin m => A) (V 0) (W 0) where
  retract i := h.retract ⟨0, i⟩
  orthogonal i j hij := h.orthogonal ⟨0, i⟩ ⟨0, j⟩ (fun h' => hij (by simpa using h'))
  letter p := by rw [h.letter p, Fintype.sum_sigma, Fin.sum_univ_one]

private theorem mult_eq_one_of_chi_eq_one {d D χ m : ℕ} [NeZero D]
    {O : MPOTensor d χ} {A : MPSTensor d D}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ}
    {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (hχ : χ = 1) (m_e : Fin m)
    (h : IsBiorthogonalDecomposition (actTensor O A) (fun _ : Fin m => A) V W) :
    m = 1 := by
  let f : (Fin (χ * D) → ℂ) →ₗ[ℂ] (Fin m × Fin D → ℂ) :=
    { toFun := fun v p => (V p.1 *ᵥ v) p.2
      map_add' := fun _ _ => by ext p; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ => by ext p; simp [Matrix.mulVec_smul] }
  have hsurj : Function.Surjective f := fun w => ⟨∑ ν, W ν *ᵥ (fun r => w (ν, r)), by
    ext ⟨μ, r⟩
    change (V μ *ᵥ ∑ ν, W ν *ᵥ (fun s => w (ν, s))) r = w (μ, r)
    rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_eq_single μ]
    · rw [Matrix.mulVec_mulVec, h.retract μ, Matrix.one_mulVec]
    · intro ν _ hν; rw [Matrix.mulVec_mulVec, h.orthogonal μ ν hν.symm, Matrix.zero_mulVec]; rfl
    · intro hm; exact (hm (Finset.mem_univ μ)).elim⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hle
  rw [hχ, one_mul] at hle
  have hm_le : m ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa [one_mul] using hle) (NeZero.pos D)
  have hm_pos : 0 < m := Nat.zero_lt_of_lt m_e.isLt
  omega

private theorem reindex_singleBlock_decomp {d D χ m m' : ℕ}
    {O : MPOTensor d χ} {A : MPSTensor d D}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ} {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (e : Fin m' ≃ Fin m)
    (h : IsBiorthogonalDecomposition (actTensor O A) (fun _ : Fin m => A) V W) :
    IsBiorthogonalDecomposition (actTensor O A) (fun _ : Fin m' => A) (V ∘ e) (W ∘ e) where
  retract i := h.retract (e i)
  orthogonal i j hij := h.orthogonal (e i) (e j) (fun h' => hij (e.injective h'))
  letter p := by rw [h.letter p]; exact (e.sum_comp fun i => W i * A p * V i).symm

private theorem endpoint_groundSpace_eq_span_mpv
    {ι : Type*} {d₀ d₁ D₀ D₁ : ℕ} {χ : ι → ℕ} [NeZero D₀] [NeZero D₁]
    {O : ∀ a : ι, MPOTensor ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) (χ a)}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (P : MPOSymmetricGappedInteractionPath O
      (arbitraryPhysicalEndpointParentInteraction A₀ A₁ false)
      (arbitraryPhysicalEndpointParentInteraction A₀ A₁ true))
    (N : ℕ) (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin
        (Interaction.translationInvariant N (P.interaction 0)).hamiltonian) =
      Submodule.span ℂ {(WithLp.toLp 2
        (mpv (N := N) (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀)))} ∧
    LinearMap.ker (Matrix.toEuclideanLin
        (Interaction.translationInvariant N (P.interaction 1)).hamiltonian) =
      Submodule.span ℂ {(WithLp.toLp 2
        (mpv (N := N) (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁)))} := by
  have : NeZero N := ⟨by omega⟩
  rw [P.interaction_zero, P.interaction_one]
  constructor
  · simpa only [arbitraryPhysicalEndpointAttachment_one, Bool.false_eq_true, ↓reduceIte] using
      arbitraryPhysicalEndpointAttachment_groundSpace_eq_span_mpv
        A₀ A₁ hInj₀ hInj₁ false zero_le_one hN
  · simpa only [arbitraryPhysicalEndpointAttachment_one, ↓reduceIte] using
      arbitraryPhysicalEndpointAttachment_groundSpace_eq_span_mpv
        A₀ A₁ hInj₀ hInj₁ true zero_le_one hN

/-- **Scoped phase-classification sufficiency for scalar-Gram multiplicity-one periodic-adjoint
endpoints from `ActionLMatrixGaugeEquiv` (including arbitrary non-on-site group MPOs).**
Given injective scalar-Gram endpoint states `A₀, A₁`, normal periodic-adjoint fusing MPO
families `O₀, O₁` with injective polar-support compressions, action multiplicity `m a = 1`,
and gauge-equivalent action L-matrices (`ActionLMatrixGaugeEquiv`), there exist regauged exact
action maps `(VA₁', WA₁')` for `A₁` such that the resulting common MPO family `O_mix` is
one-site injective (hence normal), satisfies `IsMPOFusionAlgebra O_mix Nf`, and admits a
continuous, uniformly gapped, unique-ground-state `MPOSymmetricGappedInteractionPath` between
the actual embedded canonical endpoint parents `H₀, H₁`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, `defphase` and lines 593–605, 1582–1692. -/
theorem injective_mpo_phase_sufficiency_of_scalarGram
    {r d₀ d₁ D₀ D₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (hm : ∀ a, m a = 1)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) => O₀ q.1)
      (fun q => VF₀ a b q.1 q.2) (fun q => WF₀ a b q.1 q.2))
    (hA₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (VA₀ a) (WA₀ a))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) => O₁ q.1)
      (fun q => VF₁ a b q.1 q.2) (fun q => WF₁ a b q.1 q.2))
    (hA₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (VA₁ a) (WA₁ a))
    {dual : Fin r → Fin r} (hdual : Function.Involutive dual)
    (hAdj₀ : IsPeriodicAdjointFamily O₀ dual) (hAdj₁ : IsPeriodicAdjointFamily O₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (hInjP₀ : ∀ a, Kraus.IsInjective (polarSupportMPO A₀ (O₀ a)))
    (hInjP₁ : ∀ a, Kraus.IsInjective (polarSupportMPO A₁ (O₁ a)))
    (hL : ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 => D₀) (D₁ := fun _ : Fin 1 => D₁)
      (M := fun a _ _ => m a) WF₀ (fun a _ _ => VA₀ a) (fun a _ _ => WA₀ a)
      WF₁ (fun a _ _ => VA₁ a) (fun a _ _ => WA₁ a)) :
    ∃ (VA₁' : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
      (WA₁' : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ),
      (∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
        (fun _ : Fin (m a) => A₁) (VA₁' a) (WA₁' a)) ∧
      let Omix := fun a =>
        arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a) (VA₀ a) (VA₁' a) (WA₀ a) (WA₁' a)
      (∀ a, Kraus.IsInjective (Omix a)) ∧
      IsMPOFusionAlgebra Omix Nf ∧
      Nonempty (MPOSymmetricGappedInteractionPath Omix
        (arbitraryPhysicalEndpointParentInteraction A₀ A₁ false)
        (arbitraryPhysicalEndpointParentInteraction A₀ A₁ true)) := by
  obtain ⟨VA₁b, WA₁b, hA₁b, hLb⟩ := exists_regauged_actionLMatrix_eq_of_gaugeEquiv
    (O₁ := O₁) (A₁ := fun _ : Fin 1 => A₁) (fun a _ => singleBlock_to_finOne_decomp (hA₁ a)) hL
  let VA₁' := fun a => VA₁b a 0 0
  let WA₁' := fun a => WA₁b a 0 0
  have hA₁' : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (VA₁' a) (WA₁' a) :=
    fun a => finOne_to_singleBlock_decomp (hA₁b a 0)
  have hL' : ∀ a b,
      actionLMatrix WF₀ (fun a (_ _ : Fin 1) => VA₀ a) (fun a _ _ => WA₀ a) a b 0 0 =
        actionLMatrix WF₁ (fun a (_ _ : Fin 1) => VA₁' a) (fun a _ _ => WA₁' a) a b 0 0 := by
    intro a b
    have hEqV : (fun a (_ _ : Fin 1) => VA₁' a) = VA₁b := by
      funext c x y; rw [Fin.eq_zero x, Fin.eq_zero y]
    have hEqW : (fun a (_ _ : Fin 1) => WA₁' a) = WA₁b := by
      funext c x y; rw [Fin.eq_zero x, Fin.eq_zero y]
    rw [hEqV, hEqW]; exact hLb a b 0 0
  refine ⟨VA₁', WA₁', hA₁', fun a => ?_, ?_, ?_⟩
  · let e : Fin 1 ≃ Fin (m a) := finCongr (hm a).symm
    change Kraus.IsInjective (arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a)
      (VA₀ a) (VA₁' a) (WA₀ a) (WA₁' a))
    rw [arbitraryPhysicalMixedMPO, mixedEndpointMPO_eq_reindex_mult e]
    exact isInjective_arbitraryPhysicalMixedMPO_of_multiplicity_one A₀ A₁ (O₀ a) (O₁ a)
      (VA₀ a ∘ e) (VA₁' a ∘ e) (WA₀ a ∘ e) (WA₁' a ∘ e) hInj₀ hInj₁ (hInjP₀ a) (hInjP₁ a)
      (reindex_singleBlock_decomp e (hA₀ a)) (reindex_singleBlock_decomp e (hA₁' a))
  · exact isMPOFusionAlgebra_arbitraryPhysicalMixedMPO
      O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁' WA₁'
      hF₀ hA₀ hF₁ hA₁' hInj₀ hInj₁ (NeZero.pos D₀) (NeZero.pos D₁) hL'
  · exact ⟨arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ O₀ O₁ VA₀ VA₁' WA₀ WA₁'
      hInj₀ hInj₁ hA₀ hA₁'
      (union_adjoint_arbitraryPhysicalMixedMPO_of_scalarGram A₀ A₁ O₀ O₁ VA₀ VA₁' WA₀ WA₁'
        hlam₀ hlam₁ hGram₀ hGram₁ hm hA₀ hA₁' hdual hAdj₀ hAdj₁ hNorm₀ hNorm₁ hDim₀ hDim₁)⟩

/-- Unitary multiplicity regauging preserves the isometric analysis--synthesis relation. -/
private theorem blockMultGauge_unitaryToGL_iso {r D₁ : ℕ} {χ₁ m : Fin r → ℕ} {ρ₁ : Fin r → ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hIso₁ : ∀ a μ r' β l, VA₁ a μ r' (finProdFinEquiv (β, l)) =
      ρ₁ a * star (WA₁ a μ (finProdFinEquiv (β, l)) r'))
    (U : ∀ a (_ _ : Fin 1), Matrix.unitaryGroup (Fin (m a)) ℂ) (a : Fin r) (μ : Fin (m a))
    (r' : Fin D₁) (β : Fin (χ₁ a)) (l : Fin D₁) :
    blockMultGaugeAnalysis (D := fun _ : Fin 1 => D₁) (M := fun a _ _ => m a)
        (fun a x y => unitaryToGL (U a x y)) (fun a _ _ => VA₁ a) a 0 0 μ r'
        (finProdFinEquiv (β, l)) =
      ρ₁ a * star (blockMultGaugeSynthesis (D := fun _ : Fin 1 => D₁) (M := fun a _ _ => m a)
        (fun a x y => unitaryToGL (U a x y)) (fun a _ _ => WA₁ a) a 0 0 μ
        (finProdFinEquiv (β, l)) r') := by
  simp only [blockMultGaugeAnalysis, blockMultGaugeSynthesis,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hIso₁ a ν r' β l, unitaryToGL_val, unitaryToGL_inv_val,
    Matrix.conjTranspose_apply, star_star]
  ring

/-- A diagonal entry of a unitary matrix on a one-point index type is a unimodular scalar. -/
private theorem unitary_diag_mul_star_of_forall_eq {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (i : Fin n) (h : ∀ ν, ν = i) :
    (U : Matrix (Fin n) (Fin n) ℂ) i i * star ((U : Matrix (Fin n) (Fin n) ℂ) i i) = 1 := by
  have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp U.property) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq,
    Fintype.sum_eq_single i fun ν hν => (hν (h ν)).elim] at h1
  simpa [Matrix.conjTranspose_apply] using h1

/-- **Scoped phase-classification sufficiency for arbitrary bond dimensions and arbitrary
multiplicities `m a > 0` from `UnitaryActionLMatrixGaugeEquiv`.**
Under unitary action-multiplicity gauge equivalence (`UnitaryActionLMatrixGaugeEquiv`),
unit-channel fusion-cap / proportional-adjoint alignment, and injective support-compressed
endpoint MPOs, there exist unitarily regauged exact action maps `(VA₁', WA₁')` for `A₁` such
that the common MPO family is normal (3-site injective), satisfies `IsMPOFusionAlgebra O_mix Nf`,
and admits a continuous, uniformly gapped, unique-ground-state
`MPOSymmetricGappedInteractionPath` between the actual embedded canonical endpoint parents.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, `defphase` and lines 517–552, 593–605,
1582–1692. -/
theorem injective_mpo_phase_sufficiency_of_fusion_lMatrix
    {r d₀ d₁ D₀ D₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (hm : ∀ a, 0 < m a)
    (hF₀ : ∀ a b,
      IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
        (fun q : (c : Fin r) × Fin (Nf a b c) => O₀ q.1)
        (fun q => VF₀ a b q.1 q.2) (fun q => WF₀ a b q.1 q.2))
    (hA₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (VA₀ a) (WA₀ a))
    (hF₁ : ∀ a b,
      IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
        (fun q : (c : Fin r) × Fin (Nf a b c) => O₁ q.1)
        (fun q => VF₁ a b q.1 q.2) (fun q => WF₁ a b q.1 q.2))
    (hA₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (VA₁ a) (WA₁ a))
    (hInjP₀ : ∀ a, Kraus.IsInjective (polarSupportMPO A₀ (O₀ a)))
    (hInjP₁ : ∀ a, Kraus.IsInjective (polarSupportMPO A₁ (O₁ a)))
    {dual : Fin r → Fin r} (e : Fin r) (he₀ : χ₀ e = 1) (he₁ : χ₁ e = 1)
    (m_e : Fin (m e)) (k_e : ∀ a, Fin (Nf a (dual a) e))
    (G₀ : ∀ a, Matrix (Fin (χ₀ a)) (Fin (χ₀ (dual a))) ℂ)
    (H₀ : ∀ a, Matrix (Fin (χ₀ (dual a))) (Fin (χ₀ a)) ℂ)
    (G₁ : ∀ a, Matrix (Fin (χ₁ a)) (Fin (χ₁ (dual a))) ℂ)
    (H₁ : ∀ a, Matrix (Fin (χ₁ (dual a))) (Fin (χ₁ a)) ℂ)
    (hGH₀ : ∀ a, G₀ a * H₀ a = 1) (hHG₀ : ∀ a, H₀ a * G₀ a = 1)
    (hGH₁ : ∀ a, G₁ a * H₁ a = 1) (hHG₁ : ∀ a, H₁ a * G₁ a = 1)
    (hT₀ : ∀ a i j,
      physicalAdjointTensor (O₀ a) (i, j) = G₀ a * O₀ (dual a) (i, j) * H₀ a)
    (hT₁ : ∀ a i j,
      physicalAdjointTensor (O₁ a) (i, j) = G₁ a * O₁ (dual a) (i, j) * H₁ a)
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
    (hL : UnitaryActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 => D₀) (D₁ := fun _ : Fin 1 => D₁)
      (M := fun a _ _ => m a)
      WF₀ (fun a _ _ => VA₀ a) (fun a _ _ => WA₀ a)
      WF₁ (fun a _ _ => VA₁ a) (fun a _ _ => WA₁ a)) :
    ∃ (VA₁' : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
      (WA₁' : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ),
      (∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
        (fun _ : Fin (m a) => A₁) (VA₁' a) (WA₁' a)) ∧
      let Omix := fun a =>
        arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a) (VA₀ a) (VA₁' a) (WA₀ a) (WA₁' a)
      (∀ a, Kraus.IsNBlkInjective (Omix a) 3 ∧ Kraus.IsNormal (Omix a)) ∧
      IsMPOFusionAlgebra Omix Nf ∧
      Nonempty (MPOSymmetricGappedInteractionPath Omix
        (arbitraryPhysicalEndpointParentInteraction A₀ A₁ false)
        (arbitraryPhysicalEndpointParentInteraction A₀ A₁ true)) := by
  have hme1 : m e = 1 := mult_eq_one_of_chi_eq_one he₁ m_e (hA₁ e)
  obtain ⟨U, hU⟩ := hL
  let Gg : ∀ a (_ _ : Fin 1), GL (Fin (m a)) ℂ := fun a x y => unitaryToGL (U a x y)
  let VA₁b := blockMultGaugeAnalysis (D := fun _ : Fin 1 => D₁) (M := fun a _ _ => m a) Gg
    (fun a _ _ => VA₁ a)
  let WA₁b := blockMultGaugeSynthesis (D := fun _ : Fin 1 => D₁) (M := fun a _ _ => m a) Gg
    (fun a _ _ => WA₁ a)
  let VA₁' : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ := fun a => VA₁b a 0 0
  let WA₁' : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ := fun a => WA₁b a 0 0
  have hA₁' : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (VA₁' a) (WA₁' a) := fun a =>
    finOne_to_singleBlock_decomp
      (IsBiorthogonalDecomposition.blockMultGauge
        (O := O₁) (A := fun _ : Fin 1 => A₁)
        (fun c _ => singleBlock_to_finOne_decomp (hA₁ c)) Gg a 0)
  have hL' : ∀ a b,
      actionLMatrix WF₀ (fun a (_ _ : Fin 1) => VA₀ a) (fun a _ _ => WA₀ a) a b 0 0 =
        actionLMatrix WF₁ (fun a (_ _ : Fin 1) => VA₁' a) (fun a _ _ => WA₁' a) a b 0 0 := by
    intro a b
    have hEqV : (fun a (_ _ : Fin 1) => VA₁' a) = VA₁b := by
      funext c x y; rw [Fin.eq_zero x, Fin.eq_zero y]
    have hEqW : (fun a (_ _ : Fin 1) => WA₁' a) = WA₁b := by
      funext c x y; rw [Fin.eq_zero x, Fin.eq_zero y]
    rw [hEqV, hEqW]
    ext ⟨z, i, j⟩ ⟨c, k, μ⟩
    refine (hU a b c 0 0 z i j k μ).trans ?_
    refine Eq.trans ?_
      (actionLMatrix_actionRegauge (D := fun _ : Fin 1 => D₁) (M := fun a _ _ => m a)
        WF₁ (fun a _ _ => VA₁ a) (fun a _ _ => WA₁ a) Gg a b c 0 0 z i j k μ).symm
    refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ =>
      Finset.sum_congr rfl fun k' _ => ?_
    rw [unitaryToGL_val, unitaryToGL_val, unitaryToGL_inv_val, Matrix.conjTranspose_apply]
  have hIso₁' : ∀ a μ r' β l,
      VA₁' a μ r' (finProdFinEquiv (β, l)) =
        ρ₁ a * star (WA₁' a μ (finProdFinEquiv (β, l)) r') := blockMultGauge_unitaryToGL_iso hIso₁ U
  let ue : ℂ := (U e 0 0 : Matrix (Fin (m e)) (Fin (m e)) ℂ) m_e m_e
  have huniq_e : ∀ ν : Fin (m e), ν = m_e := fun ν => Fin.ext (by omega)
  have hue_ne : ue ≠ 0 :=
    left_ne_zero_of_mul_eq_one (unitary_diag_mul_star_of_forall_eq (U e 0 0) m_e huniq_e)
  have hWA₁'_e : WA₁' e m_e = star ue • WA₁ e m_e := by
    ext x y
    simp only [WA₁', WA₁b, blockMultGaugeSynthesis, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Fintype.sum_eq_single m_e fun ν hν => (hν (huniq_e ν)).elim, unitaryToGL_inv_val,
      Matrix.conjTranspose_apply]
  refine ⟨VA₁', WA₁', hA₁', fun a => ?_, ?_, ?_⟩
  · have h3 := isNBlkInjective_arbitraryPhysicalMixedMPO_three A₀ A₁ (O₀ a) (O₁ a)
      (VA₀ a) (VA₁' a) (WA₀ a) (WA₁' a) (NeZero.pos D₀) (NeZero.pos D₁) (hm a)
      (hInjP₀ a) (hInjP₁ a) (hA₀ a) (hA₁' a)
    exact ⟨h3, ⟨3, by omega, h3⟩⟩
  · exact isMPOFusionAlgebra_arbitraryPhysicalMixedMPO
      O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁' WA₁'
      hF₀ hA₀ hF₁ hA₁' hInj₀ hInj₁ (NeZero.pos D₀) (NeZero.pos D₁) hL'
  · refine ⟨arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ O₀ O₁ VA₀ VA₁' WA₀ WA₁'
      hInj₀ hInj₁ hA₀ hA₁' fun b X => ⟨dual b, ?_⟩⟩
    refine exists_conjTranspose_mpoWithBoundary_arbitraryPhysicalMixedMPO_of_dual_gauge
      A₀ A₁ O₀ O₁ VA₀ VA₁' WA₀ WA₁' (dual := dual) (fun a => ?_) b X 2
    have hcoeff_ne : star ue * (ρ₁ a * κ₁ a) ≠ 0 :=
      mul_ne_zero (star_ne_zero.mpr hue_ne) (mul_ne_zero (hρ₁ a) (hκ₁ a))
    refine dualEndpointGaugeData_of_scalarGram_of_sliceAdjointM_smul
      (NeZero.pos D₀) (NeZero.pos D₁) hlam₀ hlam₁ hGram₀ hGram₁
      (hA₀ a) (hA₀ (dual a)) (hA₁' a) (hA₁' (dual a))
      (hGH₀ a) (hHG₀ a) (hGH₁ a) (hHG₁ a) (hT₀ a) (hT₁ a)
      (mul_ne_zero (inv_ne_zero hcoeff_ne) (mul_ne_zero (hρ₀ a) (hκ₀ a))) ?_
    ext μ ν
    have hL0 := actionLMatrix_eq_smul_sliceAdjointM WF₀ VA₀ WA₀ a (dual a) e he₀ m_e (k_e a)
      (hIso₀ a) hUnit₀ (hCap₀ a) μ ν
    let WA₁t : ∀ c, Fin (m c) → Matrix (Fin (χ₁ c * D₁)) (Fin D₁) ℂ :=
      fun c => if h : c = e then h ▸ WA₁ e else WA₁' c
    have hL1_scale :
        actionLMatrix (D := fun _ : Fin 1 => D₁) (M := fun c _ _ => m c)
            WF₁ (fun c _ _ => VA₁' c) (fun c _ _ => WA₁' c) a (dual a) 0 0
            ⟨0, μ, ν⟩ ⟨e, m_e, k_e a⟩ =
          star ue * actionLMatrix (D := fun _ : Fin 1 => D₁) (M := fun c _ _ => m c)
            WF₁ (fun c _ _ => VA₁' c) (fun c _ _ => WA₁t c) a (dual a) 0 0
            ⟨0, μ, ν⟩ ⟨e, m_e, k_e a⟩ := by
      have hWt : WA₁t e m_e = WA₁ e m_e := by simp [WA₁t]
      let S : Matrix (Fin D₁) (Fin (χ₁ a * χ₁ (dual a) * D₁)) ℂ :=
        sequentialActionAnalysis (D := fun _ : Fin 1 => D₁) (M := fun c _ _ => m c)
          (fun c _ _ => VA₁' c) a (dual a) 0 ⟨⟨0, ν⟩, 0, μ⟩
      let K : Matrix (Fin (χ₁ a * χ₁ (dual a) * D₁)) (Fin (χ₁ e * D₁)) ℂ :=
        kronId (WF₁ a (dual a) e (k_e a)) D₁
      change (D₁ : ℂ)⁻¹ * Matrix.trace (S * (K * WA₁' e m_e)) =
        star ue * ((D₁ : ℂ)⁻¹ * Matrix.trace (S * (K * WA₁t e m_e)))
      rw [hWA₁'_e, hWt, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      ring
    have hL1_eval :
        actionLMatrix (D := fun _ : Fin 1 => D₁) (M := fun c _ _ => m c)
            WF₁ (fun c _ _ => VA₁' c) (fun c _ _ => WA₁' c) a (dual a) 0 0
            ⟨0, μ, ν⟩ ⟨e, m_e, k_e a⟩ =
          (star ue * (ρ₁ a * κ₁ a)) * sliceAdjointM (H₁ a) (WA₁' a) (VA₁' (dual a)) μ ν := by
      rw [hL1_scale]
      by_cases hae : a = e
      · subst hae
        have hVA_e : ∀ μ' r' β l,
            VA₁' a μ' r' (finProdFinEquiv (β, l)) =
              (ue * ρ₁ a) * star (WA₁t a μ' (finProdFinEquiv (β, l)) r') := by
          intro μ' r' β l
          rw [huniq_e μ', hIso₁' a m_e r' β l, hWA₁'_e]
          simp only [WA₁t, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
          ring
        have h1 := actionLMatrix_eq_smul_sliceAdjointM WF₁ VA₁' WA₁t a (dual a) a he₁ m_e (k_e a)
          hVA_e (by simpa [WA₁t] using hUnit₁) (hCap₁ a) μ ν
        have hM_e : sliceAdjointM (H₁ a) (WA₁' a) (VA₁' (dual a)) μ ν =
            ue * sliceAdjointM (H₁ a) (WA₁t a) (VA₁' (dual a)) μ ν := by
          rw [huniq_e μ]
          simp only [sliceAdjointM, WA₁t, ↓reduceDIte, hWA₁'_e, Matrix.smul_apply, smul_eq_mul,
            star_mul', star_star]
          rw [mul_left_comm]; congr 1; simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, hM_e]; ring
      · have h1 := actionLMatrix_eq_smul_sliceAdjointM WF₁ VA₁' WA₁t a (dual a) e he₁ m_e (k_e a)
          (by simpa [WA₁t, hae] using hIso₁' a) (by simpa [WA₁t] using hUnit₁) (hCap₁ a) μ ν
        rw [h1]
        have hWA_eq : WA₁t a = WA₁' a := by simp [WA₁t, hae]
        rw [hWA_eq]; ring
    have hEq := (congrFun (congrFun (hL' a (dual a)) ⟨0, μ, ν⟩) ⟨e, m_e, k_e a⟩).symm
    rw [hL1_eval, hL0] at hEq
    have hmul := congrArg (fun z => (star ue * (ρ₁ a * κ₁ a))⁻¹ * z) hEq
    rw [← mul_assoc, inv_mul_cancel₀ hcoeff_ne, one_mul] at hmul
    rw [hmul, Matrix.smul_apply, smul_eq_mul]
    ring

/-- **Combined scoped phase-classification capstone for injective MPO-symmetric MPS.**
Collects both directions in their faithful formalized scopes:
1. **Sufficiency:** for two injective endpoint tensors `A₀, A₁` with exact fusing MPO
   actions having equal raw `actionLMatrix`, injective polar-support compressions, positive
   action multiplicities, and union-adjoint-closed two-site boundary ranges of the common
   MPO family `O_mix`, the family `O_mix` is normal (3-site injective), satisfies
   `IsMPOFusionAlgebra O_mix Nf`, and admits a continuous, uniformly gapped,
   unique-ground-state `MPOSymmetricGappedInteractionPath` connecting the actual embedded
   canonical endpoint parents `H₀` and `H₁` (whose periodic ground lines are the embedded
   original MPS vectors).
2. **Necessity (fixed-bond differentiable paths):** along any connected open parameter set
   `U` of injective single-block states of fixed bond dimension whose exact action analysis
   maps are differentiable with span-valued derivatives, `actionLMatrix` at any two points
   of `U` are related by invertible multiplicity gauges `G : ∀ a, GL (Fin (m a)) ℂ`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, Section 5, `defphase` and
lines 1328–1692; see `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex` and
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`. -/
theorem injective_mpo_phase_classification_scoped_capstone
    {r d₀ d₁ D₀ D₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    [NeZero D₀] [NeZero D₁] (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁) (hm : ∀ a, 0 < m a)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) => O₀ q.1)
      (fun q => VF₀ a b q.1 q.2) (fun q => WF₀ a b q.1 q.2))
    (hA₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (VA₀ a) (WA₀ a))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) => O₁ q.1)
      (fun q => VF₁ a b q.1 q.2) (fun q => WF₁ a b q.1 q.2))
    (hA₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (VA₁ a) (WA₁ a))
    (hInjP₀ : ∀ a, Kraus.IsInjective (polarSupportMPO A₀ (O₀ a)))
    (hInjP₁ : ∀ a, Kraus.IsInjective (polarSupportMPO A₁ (O₁ a)))
    (hL : ∀ a b,
      actionLMatrix WF₀ (fun a (_ _ : Fin 1) => VA₀ a) (fun a _ _ => WA₀ a) a b 0 0 =
        actionLMatrix WF₁ (fun a (_ _ : Fin 1) => VA₁ a) (fun a _ _ => WA₁ a) a b 0 0)
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a)
            (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) X 2)ᴴ =
          mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (O₀ b) (O₁ b)
            (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b)) Y 2) :
    let Omix := fun a =>
      arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
    (∀ a, Kraus.IsNBlkInjective (Omix a) 3 ∧ Kraus.IsNormal (Omix a)) ∧
    IsMPOFusionAlgebra Omix Nf ∧
    (∃ P : MPOSymmetricGappedInteractionPath Omix
        (arbitraryPhysicalEndpointParentInteraction A₀ A₁ false)
        (arbitraryPhysicalEndpointParentInteraction A₀ A₁ true),
      ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
        LinearMap.ker (Matrix.toEuclideanLin
            (Interaction.translationInvariant N (P.interaction 0)).hamiltonian) =
          Submodule.span ℂ {(WithLp.toLp 2
            (mpv (N := N) (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀)))} ∧
        LinearMap.ker (Matrix.toEuclideanLin
            (Interaction.translationInvariant N (P.interaction 1)).hamiltonian) =
          Submodule.span ℂ {(WithLp.toLp 2
            (mpv (N := N) (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁)))}) ∧
    (∀ {d D : ℕ} {χ : Fin r → ℕ} {O : ∀ a, MPOTensor d (χ a)}
      {VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
      {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
      (_ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (Nf a b c) => O q.1)
        (fun q => VF a b q.1 q.2) (fun q => WF a b q.1 q.2))
      {U : Set ℝ} (_ : IsOpen U) (_ : IsPreconnected U) {A : ℝ → MPSTensor d D}
      {VA : ℝ → ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
      {WA : ℝ → ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
      (_ : ∀ γ ∈ U, ∀ a, IsBiorthogonalDecomposition (actTensor (O a) (A γ))
        (fun _ : Fin (m a) => A γ) (VA γ a) (WA γ a))
      (_ : ∀ γ ∈ U, Kraus.IsInjective (A γ)) (_ : 0 < D)
      (X : ℝ → ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ)
      (_ : ∀ γ ∈ U, ∀ a i u v, HasDerivAt (fun γ' => VA γ' a i u v)
        ((∑ i', X γ a i i' • VA γ a i') u v) γ)
      {γ₀ γ : ℝ} (_ : γ₀ ∈ U) (_ : γ ∈ U),
      ∃ G : ∀ a, GL (Fin (m a)) ℂ,
        ∀ (a b c : Fin r) (i : Fin (m a)) (j : Fin (m b)) (k : Fin (m c)) (μ : Fin (Nf a b c)),
          actionLMatrix (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
              WF (fun a _ _ => VA γ a) (fun a _ _ => WA γ a) a b 0 0 ⟨0, i, j⟩ ⟨c, k, μ⟩ =
            ∑ i', ∑ j', ∑ k',
              (↑(G a) : Matrix (Fin (m a)) (Fin (m a)) ℂ) i i' *
                (↑(G b) : Matrix (Fin (m b)) (Fin (m b)) ℂ) j j' *
                (↑((G c)⁻¹) : Matrix (Fin (m c)) (Fin (m c)) ℂ) k' k *
                actionLMatrix (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
                  WF (fun a _ _ => VA γ₀ a) (fun a _ _ => WA γ₀ a)
                  a b 0 0 ⟨0, i', j'⟩ ⟨c, k', μ⟩) := by
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · have h3 := isNBlkInjective_arbitraryPhysicalMixedMPO_three A₀ A₁ (O₀ a) (O₁ a)
      (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) (NeZero.pos D₀) (NeZero.pos D₁) (hm a)
      (hInjP₀ a) (hInjP₁ a) (hA₀ a) (hA₁ a)
    exact ⟨h3, ⟨3, by omega, h3⟩⟩
  · exact isMPOFusionAlgebra_arbitraryPhysicalMixedMPO O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
      hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ (NeZero.pos D₀) (NeZero.pos D₁) hL
  · exact ⟨arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁
      hInj₀ hInj₁ hA₀ hA₁ hstar, endpoint_groundSpace_eq_span_mpv A₀ A₁ hInj₀ hInj₁ _⟩
  · intro d D χ O VF WF hF U hUo hUc A VA WA hA hInj hD X hdV γ₀ γ hγ₀ hγ
    exact exists_singleBlock_actionLMatrix_regauge_of_hasDerivAt VF WF hF hUo hUc hA hInj hD X
      hdV hγ₀ hγ

/-- **Gauge-equivalence scoped phase-classification capstone for injective MPO-symmetric MPS.**
Closes the raw-equality vs. gauge-equivalence mismatch between sufficiency and necessity by
stating both directions in terms of the exact same `MPOTensor.ActionLMatrixGaugeEquiv`
equivalence relation:
1. **Sufficiency (multiplicity-one scalar-Gram periodic-adjoint endpoints):** given
   `ActionLMatrixGaugeEquiv` between two injective scalar-Gram endpoints `A₀, A₁`, there exist
   regauged exact action maps `(VA₁', WA₁')` whose common fusing one-site injective MPO family
   `Omix` admits an `MPOSymmetricGappedInteractionPath` connecting the actual embedded canonical
   endpoint parents `H₀` and `H₁` (whose periodic ground lines are the embedded original MPS
   vectors).
2. **Necessity (fixed-bond differentiable paths):** along any connected open differentiable
   fixed-bond path with span-valued analysis derivatives, the action L-matrices at any two
   points satisfy `MPOTensor.ActionLMatrixGaugeEquiv`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, `defphase` and lines 593–605, 1328–1692;
see `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`. -/
theorem injective_mpo_phase_classification_gaugeEquiv_capstone
    {r d₀ d₁ D₀ D₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    [NeZero D₀] [NeZero D₁] (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (hm : ∀ a, m a = 1)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) => O₀ q.1)
      (fun q => VF₀ a b q.1 q.2) (fun q => WF₀ a b q.1 q.2))
    (hA₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₀ a) A₀)
      (fun _ : Fin (m a) => A₀) (VA₀ a) (WA₀ a))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) => O₁ q.1)
      (fun q => VF₁ a b q.1 q.2) (fun q => WF₁ a b q.1 q.2))
    (hA₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
      (fun _ : Fin (m a) => A₁) (VA₁ a) (WA₁ a))
    {dual : Fin r → Fin r} (hdual : Function.Involutive dual)
    (hAdj₀ : IsPeriodicAdjointFamily O₀ dual) (hAdj₁ : IsPeriodicAdjointFamily O₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (hInjP₀ : ∀ a, Kraus.IsInjective (polarSupportMPO A₀ (O₀ a)))
    (hInjP₁ : ∀ a, Kraus.IsInjective (polarSupportMPO A₁ (O₁ a)))
    (hL : ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 => D₀) (D₁ := fun _ : Fin 1 => D₁)
      (M := fun a _ _ => m a) WF₀ (fun a _ _ => VA₀ a) (fun a _ _ => WA₀ a)
      WF₁ (fun a _ _ => VA₁ a) (fun a _ _ => WA₁ a)) :
    (∃ (VA₁' : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
        (WA₁' : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ),
      (∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
        (fun _ : Fin (m a) => A₁) (VA₁' a) (WA₁' a)) ∧
      let Omix := fun a =>
        arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a) (VA₀ a) (VA₁' a) (WA₀ a) (WA₁' a)
      (∀ a, Kraus.IsInjective (Omix a)) ∧ IsMPOFusionAlgebra Omix Nf ∧
      ∃ P : MPOSymmetricGappedInteractionPath Omix
          (arbitraryPhysicalEndpointParentInteraction A₀ A₁ false)
          (arbitraryPhysicalEndpointParentInteraction A₀ A₁ true),
        ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
          LinearMap.ker (Matrix.toEuclideanLin
              (Interaction.translationInvariant N (P.interaction 0)).hamiltonian) =
            Submodule.span ℂ {(WithLp.toLp 2
              (mpv (N := N) (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀)))} ∧
          LinearMap.ker (Matrix.toEuclideanLin
              (Interaction.translationInvariant N (P.interaction 1)).hamiltonian) =
            Submodule.span ℂ {(WithLp.toLp 2
              (mpv (N := N) (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁)))}) ∧
    (∀ {d D : ℕ} {χ : Fin r → ℕ} {O : ∀ a, MPOTensor d (χ a)}
      {VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
      {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
      (_ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
        (fun q : (c : Fin r) × Fin (Nf a b c) => O q.1)
        (fun q => VF a b q.1 q.2) (fun q => WF a b q.1 q.2))
      {U : Set ℝ} (_ : IsOpen U) (_ : IsPreconnected U) {A : ℝ → MPSTensor d D}
      {VA : ℝ → ∀ a, Fin (m a) → Matrix (Fin D) (Fin (χ a * D)) ℂ}
      {WA : ℝ → ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ}
      (_ : ∀ γ ∈ U, ∀ a, IsBiorthogonalDecomposition (actTensor (O a) (A γ))
        (fun _ : Fin (m a) => A γ) (VA γ a) (WA γ a))
      (_ : ∀ γ ∈ U, Kraus.IsInjective (A γ)) (_ : 0 < D)
      (X : ℝ → ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ)
      (_ : ∀ γ ∈ U, ∀ a i u v, HasDerivAt (fun γ' => VA γ' a i u v)
        ((∑ i', X γ a i i' • VA γ a i') u v) γ)
      {γ₀ γ : ℝ} (_ : γ₀ ∈ U) (_ : γ ∈ U),
      ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 => D) (D₁ := fun _ : Fin 1 => D)
        (M := fun a _ _ => m a) WF (fun a _ _ => VA γ a) (fun a _ _ => WA γ a)
        WF (fun a _ _ => VA γ₀ a) (fun a _ _ => WA γ₀ a)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨VA₁', WA₁', hA₁', hInjMix, hFus, ⟨P⟩⟩ :=
      injective_mpo_phase_sufficiency_of_scalarGram A₀ A₁ O₀ O₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
        hInj₀ hInj₁ hlam₀ hlam₁ hGram₀ hGram₁ hm hF₀ hA₀ hF₁ hA₁ hdual hAdj₀ hAdj₁ hNorm₀ hNorm₁
        hDim₀ hDim₁ hInjP₀ hInjP₁ hL
    exact ⟨VA₁', WA₁', hA₁', hInjMix, hFus, P,
      endpoint_groundSpace_eq_span_mpv A₀ A₁ hInj₀ hInj₁ P⟩
  · intro d D χ O VF WF hF U hUo hUc A VA WA hA hInj hD X hdV γ₀ γ hγ₀ hγ
    exact exists_singleBlock_actionLMatrixGaugeEquiv_of_hasDerivAt VF WF hF hUo hUc hA hInj hD X
      hdV hγ₀ hγ

end ScopedPhaseCapstone

end MPOSymmetry
end MPSTensor
