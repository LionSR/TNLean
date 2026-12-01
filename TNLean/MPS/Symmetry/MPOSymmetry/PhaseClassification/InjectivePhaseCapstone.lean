/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Calculus.MatrixFrameDeriv
import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryActionLMatrix
import TNLean.MPS.FundamentalTheorem.Zipper.CompleteZipperFusionBlocked
import TNLean.MPS.Symmetry.GappedPath.GappedInteractionPathComposition
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.EndpointAttachmentCommutation

/-!
# Scoped phase-classification capstone for injective MPO-symmetric MPS

Building on `EndpointAttachmentCommutation`, this module concatenates the reversed left
canonical-parent attachment, the arbitrary-alphabet mixed path, and the right
canonical-parent attachment into a single continuous, uniformly gapped, unique-ground-state,
MPO-symmetric path on `[0, 1]` between the actual embedded canonical endpoint parents
`H₀, H₁`, and packages the scoped necessity-and-sufficiency phase-classification capstone
for Garre-Rubio, Lootens, and Molnár (`arXiv:2203.12563v3`, Section 5):

1. **Concatenated MPO-symmetric gapped path:** `MPOSymmetricGappedInteractionPath` with
   reversal, concatenation (`Path.trans`), and the concrete three-stage path
   `arbitraryPhysicalMixedCanonicalParentPath` connecting the embedded canonical endpoint
   parents `H₀` and `H₁`.
2. **Differentiable fixed-bond single-block necessity:**
   `exists_singleBlock_actionLMatrix_regauge_of_hasDerivAt` proves that along a connected
   open differentiable path of fixed-bond injective single-block states with span-valued
   analysis derivatives, `actionLMatrix` at any two points are related by invertible
   multiplicity gauges `G : ∀ a, GL (Fin (m a)) ℂ`.
3. **Scoped sufficiency and combined classification capstones:**
   - `injective_mpo_phase_sufficiency_of_scalarGram`: automatic multiplicity-one
     periodic-adjoint scalar-Gram sufficiency (covering arbitrary non-on-site group MPOs)
     with one-site injective common fusing MPOs.
   - `injective_mpo_phase_sufficiency_of_fusion_lMatrix`: arbitrary-multiplicity
     sufficiency from unit-channel `actionLMatrix` alignment with normal (3-site injective)
     common fusing MPOs.
   - `injective_mpo_phase_classification_scoped_capstone`: combined scoped sufficiency
     and fixed-bond differentiable necessity.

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
        ⟨1, 0, fun h => by
          have := congrFun (congrFun h hne.some) hne.some
          simp at this⟩
      simp
    · have : Subsingleton (MPOTensor.ChainOperator ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) 2) :=
        ⟨fun X Y => Matrix.ext fun i _ => (hne ⟨i⟩).elim⟩
      rw [Subsingleton.elim (1 : _) 0, norm_zero]
      exact zero_le_one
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

/-- **Single-block differentiable fixed-bond L-symbol gauge invariance.**
Fix the operator blocks `O`, exact fusion maps `(VF, WF)`, and a positive state bond dimension
`D`. On a connected open parameter set `U`, let `A γ` be injective single-block tensors with
exact action decompositions `(VA γ, WA γ)` whose analysis maps are differentiable at every
`γ ∈ U` with derivative in the span of the action maps there,
`dV^i = ∑_{i'} X(γ)[i, i'] V^{i'}(γ)`. Then for any `γ₀, γ ∈ U` there exist invertible
multiplicity gauges `G : ∀ a, GL (Fin (m a)) ℂ` relating `actionLMatrix` at `γ` and `γ₀`.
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
    (hInj : ∀ γ ∈ U, Kraus.IsInjective (A γ))
    (hD : 0 < D)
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
  have hDne : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  choose G hG using fun a => Matrix.exists_eq_sum_smul_of_hasDerivAt hUo hUc
    (V := fun t => VA t a) (X := fun t => X t a) (fun t ht => hdV t ht a)
    (fun t ht => ⟨WA t a, (D : ℂ)⁻¹, fun i k => by
      by_cases hik : i = k
      · subst hik; rw [(hA t ht a).retract i, Matrix.trace_one, Fintype.card_fin]
        simp [hDne]
      · simp [(hA t ht a).orthogonal i k hik, hik]⟩)
    hγ₀ hγ
  refine ⟨G, fun a b c i j k μ => ?_⟩
  let WA' : ∀ a, Fin (m a) → Matrix (Fin (χ a * D)) (Fin D) ℂ :=
    fun a k => ∑ k', (↑((G a)⁻¹) : Matrix (Fin (m a)) (Fin (m a)) ℂ) k' k • WA γ₀ a k'
  have hprod (c₁ : Fin r) (k₁ k₂ : Fin (m c₁)) :
      VA γ c₁ k₁ * WA' c₁ k₂ = if k₁ = k₂ then 1 else 0 := by
    have hGG := congrFun (congrFun (Units.mul_inv (G c₁)) k₁) k₂
    rw [Matrix.mul_apply, Matrix.one_apply] at hGG
    have hmul (x y : Fin (m c₁)) :
        VA γ₀ c₁ x * WA γ₀ c₁ y = if x = y then 1 else 0 := by
      split_ifs with hxy
      · subst hxy; exact (hA γ₀ hγ₀ c₁).retract x
      · exact (hA γ₀ hγ₀ c₁).orthogonal x y hxy
    simp only [hG c₁ k₁, WA', Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      hmul, smul_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_smul]
    simp_rw [mul_comm _ ((↑(G c₁) : Matrix (Fin (m c₁)) (Fin (m c₁)) ℂ) k₁ _)]
    rw [hGG]
    split_ifs <;> simp
  have hA1 (t : ℝ) (ht : t ∈ U) (a : Fin r) (x : Fin 1) :
      IsBiorthogonalDecomposition (actTensor (O a) ((fun _ : Fin 1 => A t) x))
        (fun q : (y : Fin 1) × Fin (m a) => A t)
        (fun q => VA t a q.2) (fun q => WA t a q.2) := by
    refine ⟨fun q => (hA t ht a).retract q.2, fun q₁ q₂ hq => ?_, fun p => ?_⟩
    · refine (hA t ht a).orthogonal q₁.2 q₂.2 fun h => hq ?_
      cases q₁; cases q₂; exact Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h)
    · rw [(hA t ht a).letter p, Fintype.sum_sigma, Fin.sum_univ_one]
  have hSpan : WordTupleSpanTop (fun _ : Fin 1 => A γ) 1 := by
    unfold WordTupleSpanTop
    let e := (LinearEquiv.funUnique (Fin 1) ℂ (Matrix (Fin D) (Fin D) ℂ)).symm
    have hmap : Submodule.map e.toLinearMap (Submodule.span ℂ (Set.range (A γ))) = ⊤ := by
      rw [hInj γ hγ, Submodule.map_top, LinearEquiv.range]
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    have hrange : Set.range (wordTuple (fun _ : Fin 1 => A γ) 1) =
        Set.range (e.toLinearMap ∘ A γ) := by
      ext f
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨w 0, funext fun j => ?_⟩
        simp [wordTuple, Kraus.evalWord, List.ofFn_succ, e]
      · rintro ⟨a, rfl⟩
        refine ⟨fun _ => a, funext fun j => ?_⟩
        simp [wordTuple, Kraus.evalWord, List.ofFn_succ, e]
    rw [hrange]
    exact hmap
  have hAnal := actionLMatrix_analysis VF WF
    (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
    (fun a _ _ => VA γ a) (fun a _ _ => WA γ a)
    hF (hA1 γ hγ) (fun _ => (hInj γ hγ).isNormal) (fun _ => hD) a b 0 one_pos hSpan
  have hSeqEq :
      sequentialActionAnalysis (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
        (fun a _ _ => VA γ a) a b 0 ⟨⟨0, j⟩, 0, i⟩ =
      ∑ q : FusionActionMultiplicity Nf (fun a _ _ => m a) a b 0 0,
        actionLMatrix (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
          WF (fun a _ _ => VA γ a) (fun a _ _ => WA γ a) a b 0 0 ⟨0, i, j⟩ q •
        fusionThenActionAnalysis (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
          VF (fun a _ _ => VA γ a) a b 0 ⟨⟨q.1, q.2.2⟩, 0, q.2.1⟩ := by
    ext u w
    have hu := congrFun (congrFun hAnal ⟨0, ⟨0, i, j⟩, u⟩) w
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one] at hu
    simp only [Matrix.blockDiagonal'_apply_eq, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hu
    erw [Matrix.sum_apply]
    exact hu.symm
  have hFusPair (q : FusionActionMultiplicity Nf (fun a _ _ => m a) a b (0 : Fin 1) (0 : Fin 1)) :
      fusionThenActionAnalysis (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
          VF (fun a _ _ => VA γ a) a b 0 ⟨⟨q.1, q.2.2⟩, 0, q.2.1⟩ *
        fusionThenActionSynthesis (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
          WF (fun a _ _ => WA' a) a b 0 ⟨⟨c, μ⟩, 0, k⟩ =
        if q = ⟨c, k, μ⟩ then 1 else 0 := by
    simp only [fusionThenActionAnalysis, fusionThenActionSynthesis]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (kronId _ _), kronId_mul]
    by_cases hcμ : (⟨q.1, q.2.2⟩ : (c : Fin r) × Fin (Nf a b c)) = ⟨c, μ⟩
    · obtain ⟨c₁, k₁, μ₁⟩ := q
      simp only [Sigma.mk.inj_iff] at hcμ
      obtain ⟨rfl, hμ⟩ := hcμ
      obtain rfl := eq_of_heq hμ
      have hret := (hF a b).retract ⟨c₁, μ₁⟩
      simp only at hret
      rw [hret, kronId_one, Matrix.one_mul, hprod]
      split_ifs with h₁ h₂ h₂
      · rfl
      · dsimp only at h₁; subst h₁; exact absurd rfl h₂
      · exact absurd (by simpa using h₂) h₁
      · rfl
    · have horth := (hF a b).orthogonal ⟨q.1, q.2.2⟩ ⟨c, μ⟩ hcμ
      simp only at horth
      rw [horth, ite_eq_right fun h => hcμ (by
        obtain ⟨c₁, k₁, μ₁⟩ := q
        simp only [Sigma.mk.inj_iff] at h ⊢
        obtain ⟨rfl, h⟩ := h
        simpa using (Prod.ext_iff.1 (eq_of_heq h)).2)]
      simp [kronId]
  have hRHS :
      (D : ℂ)⁻¹ * Matrix.trace
          (sequentialActionAnalysis (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
            (fun a _ _ => VA γ a) a b 0 ⟨⟨0, j⟩, 0, i⟩ *
          fusionThenActionSynthesis (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
            WF (fun a _ _ => WA' a) a b 0 ⟨⟨c, μ⟩, 0, k⟩) =
        actionLMatrix (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
          WF (fun a _ _ => VA γ a) (fun a _ _ => WA γ a) a b 0 0 ⟨0, i, j⟩ ⟨c, k, μ⟩ := by
    rw [hSeqEq, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    rw [Finset.sum_eq_single ⟨c, k, μ⟩]
    · rw [Matrix.smul_mul, hFusPair]
      simp only [↓reduceIte, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      field_simp [hDne]
    · intro q _ hq
      rw [Matrix.smul_mul, hFusPair, ite_eq_right fun h => (hq h).elim,
        smul_zero, Matrix.trace_zero, mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [← hRHS]
  have hSeqExp :
      sequentialActionAnalysis (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
        (fun a _ _ => VA γ a) a b 0 ⟨⟨0, j⟩, 0, i⟩ =
      ∑ i', ∑ j',
        ((↑(G a) : Matrix (Fin (m a)) (Fin (m a)) ℂ) i i' *
          (↑(G b) : Matrix (Fin (m b)) (Fin (m b)) ℂ) j j') •
        sequentialActionAnalysis (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
          (fun a _ _ => VA γ₀ a) a b 0 ⟨⟨0, j'⟩, 0, i'⟩ := by
    simp only [sequentialActionAnalysis, hG a i, hG b j]
    have hid : idKron (χ a) (∑ j', (↑(G b) : Matrix (Fin (m b)) (Fin (m b)) ℂ) j j' •
        VA γ₀ b j') =
        ∑ j', (↑(G b) : Matrix (Fin (m b)) (Fin (m b)) ℂ) j j' •
          idKron (χ a) (VA γ₀ b j') := by
      ext u v
      simp only [idKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hid, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j' _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring
  have hSynExp :
      fusionThenActionSynthesis (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
        WF (fun a _ _ => WA' a) a b 0 ⟨⟨c, μ⟩, 0, k⟩ =
      ∑ k', (↑((G c)⁻¹) : Matrix (Fin (m c)) (Fin (m c)) ℂ) k' k •
        fusionThenActionSynthesis (D := fun _ : Fin 1 => D) (M := fun a _ _ => m a)
          WF (fun a _ _ => WA γ₀ a) a b 0 ⟨⟨c, μ⟩, 0, k'⟩ := by
    simp only [fusionThenActionSynthesis, WA', Matrix.mul_sum, Matrix.mul_smul]
  rw [hSeqExp, hSynExp, Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Matrix.sum_mul, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, actionLMatrix,
    sequentialActionPathEquiv, fusionActionPathEquiv, Equiv.coe_fn_mk]
  ring

/-- **Scoped phase-classification sufficiency for scalar-Gram multiplicity-one periodic-adjoint
endpoints (including arbitrary non-on-site group MPOs).**
Given injective scalar-Gram endpoint states `A₀, A₁`, normal periodic-adjoint fusing MPO
families `O₀, O₁` with injective polar-support compressions, action multiplicity `m a = 1`,
and equal raw `actionLMatrix`, the common MPO family `O_mix` is one-site injective (hence
normal), satisfies `IsMPOFusionAlgebra O_mix Nf` with the original multiplicities, and
admits a continuous, uniformly gapped, unique-ground-state `MPOSymmetricGappedInteractionPath`
between the actual embedded canonical endpoint parents `H₀, H₁`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, `defphase` and lines 1582–1692. -/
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
    {dual : Fin r → Fin r} (hdual : Function.Involutive dual)
    (hAdj₀ : IsPeriodicAdjointFamily O₀ dual) (hAdj₁ : IsPeriodicAdjointFamily O₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (hInjP₀ : ∀ a, Kraus.IsInjective (polarSupportMPO A₀ (O₀ a)))
    (hInjP₁ : ∀ a, Kraus.IsInjective (polarSupportMPO A₁ (O₁ a)))
    (hL : ∀ a b,
      actionLMatrix WF₀ (fun a (_ _ : Fin 1) => VA₀ a) (fun a _ _ => WA₀ a) a b 0 0 =
        actionLMatrix WF₁ (fun a (_ _ : Fin 1) => VA₁ a) (fun a _ _ => WA₁ a) a b 0 0) :
    let Omix := fun a =>
      arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
    (∀ a, Kraus.IsInjective (Omix a)) ∧
    IsMPOFusionAlgebra Omix Nf ∧
    Nonempty (MPOSymmetricGappedInteractionPath Omix
      (arbitraryPhysicalEndpointParentInteraction A₀ A₁ false)
      (arbitraryPhysicalEndpointParentInteraction A₀ A₁ true)) := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · dsimp only
    let e : Fin 1 ≃ Fin (m a) := finCongr (hm a).symm
    have hA₀' : IsBiorthogonalDecomposition (actTensor (O₀ a) A₀)
        (fun _ : Fin 1 => A₀) (fun i => VA₀ a (e i)) (fun i => WA₀ a (e i)) :=
      ⟨fun i => (hA₀ a).retract (e i),
        fun i j hij => (hA₀ a).orthogonal (e i) (e j) (fun h => hij (e.injective h)),
        fun p => by
          rw [(hA₀ a).letter p]
          exact (e.sum_comp fun i => WA₀ a i * A₀ p * VA₀ a i).symm⟩
    have hA₁' : IsBiorthogonalDecomposition (actTensor (O₁ a) A₁)
        (fun _ : Fin 1 => A₁) (fun i => VA₁ a (e i)) (fun i => WA₁ a (e i)) :=
      ⟨fun i => (hA₁ a).retract (e i),
        fun i j hij => (hA₁ a).orthogonal (e i) (e j) (fun h => hij (e.injective h)),
        fun p => by
          rw [(hA₁ a).letter p]
          exact (e.sum_comp fun i => WA₁ a i * A₁ p * VA₁ a i).symm⟩
    have hMPO : arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) =
        arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a)
          (fun i => VA₀ a (e i)) (fun i => VA₁ a (e i))
          (fun i => WA₀ a (e i)) (fun i => WA₁ a (e i)) := by
      unfold arbitraryPhysicalMixedMPO
      congr 1
      funext ⟨i, j⟩
      obtain ⟨⟨r, s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
      obtain ⟨⟨k, l⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective j
      simp only [mixedEndpointMPO_physicalEquiv]
      ext α β
      obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
      obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
      simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rcases r with r | r <;> rcases s with s | s <;> rcases k with k | k <;>
        rcases l with l | l <;> rcases α with α | α <;> rcases β with β | β
      all_goals try rfl
      · exact (e.sum_comp fun μ =>
          WA₀ a μ (finProdFinEquiv (α, k)) r * VA₁ a μ s (finProdFinEquiv (β, l))).symm
      · exact (e.sum_comp fun μ =>
          WA₁ a μ (finProdFinEquiv (α, k)) r * VA₀ a μ s (finProdFinEquiv (β, l))).symm
    rw [hMPO]
    exact isInjective_arbitraryPhysicalMixedMPO_of_multiplicity_one A₀ A₁ (O₀ a) (O₁ a)
      (fun i => VA₀ a (e i)) (fun i => VA₁ a (e i))
      (fun i => WA₀ a (e i)) (fun i => WA₁ a (e i))
      hInj₀ hInj₁ (hInjP₀ a) (hInjP₁ a) hA₀' hA₁'
  · exact isMPOFusionAlgebra_arbitraryPhysicalMixedMPO
      O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
      hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ (NeZero.pos D₀) (NeZero.pos D₁) hL
  · exact ⟨arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁
      hInj₀ hInj₁ hA₀ hA₁
      (union_adjoint_arbitraryPhysicalMixedMPO_of_scalarGram A₀ A₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁
        hlam₀ hlam₁ hGram₀ hGram₁ hm hA₀ hA₁ hdual hAdj₀ hAdj₁ hNorm₀ hNorm₁ hDim₀ hDim₁)⟩

/-- **Scoped phase-classification sufficiency for arbitrary bond dimensions and arbitrary
multiplicities `m a > 0`.** Under the unit-channel `actionLMatrix` fusion-cap /
proportional-adjoint alignment, equal raw `actionLMatrix`, and injective support-compressed
endpoint MPOs, the common MPO family is normal (3-site injective), satisfies
`IsMPOFusionAlgebra O_mix Nf`, and admits a continuous, uniformly gapped, unique-ground-state
`MPOSymmetricGappedInteractionPath` between the actual embedded canonical endpoint parents.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, `defphase` and lines 517–552, 1582–1692. -/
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
    (hL : ∀ a b,
      actionLMatrix WF₀ (fun a (_ _ : Fin 1) => VA₀ a) (fun a _ _ => WA₀ a) a b 0 0 =
        actionLMatrix WF₁ (fun a (_ _ : Fin 1) => VA₁ a) (fun a _ _ => WA₁ a) a b 0 0) :
    let Omix := fun a =>
      arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
    (∀ a, Kraus.IsNBlkInjective (Omix a) 3 ∧ Kraus.IsNormal (Omix a)) ∧
    IsMPOFusionAlgebra Omix Nf ∧
    Nonempty (MPOSymmetricGappedInteractionPath Omix
      (arbitraryPhysicalEndpointParentInteraction A₀ A₁ false)
      (arbitraryPhysicalEndpointParentInteraction A₀ A₁ true)) := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h3 := isNBlkInjective_arbitraryPhysicalMixedMPO_three A₀ A₁ (O₀ a) (O₁ a)
      (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a) (NeZero.pos D₀) (NeZero.pos D₁) (hm a)
      (hInjP₀ a) (hInjP₁ a) (hA₀ a) (hA₁ a)
    exact ⟨h3, ⟨3, by omega, h3⟩⟩
  · exact isMPOFusionAlgebra_arbitraryPhysicalMixedMPO
      O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
      hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ (NeZero.pos D₀) (NeZero.pos D₁) hL
  · refine ⟨arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁
      hInj₀ hInj₁ hA₀ hA₁ fun b X => ⟨dual b, ?_⟩⟩
    exact exists_conjTranspose_mpoWithBoundary_arbitraryPhysicalMixedMPO_of_dual_gauge
      A₀ A₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁ (dual := dual)
      (fun a => dualEndpointGaugeData_of_actionLMatrix
        (NeZero.pos D₀) (NeZero.pos D₁) hlam₀ hlam₁ hGram₀ hGram₁
        WF₀ WF₁ VA₀ WA₀ VA₁ WA₁ a (dual a) e he₀ he₁ m_e (k_e a)
        (hA₀ a) (hA₀ (dual a)) (hA₁ a) (hA₁ (dual a))
        (hGH₀ a) (hHG₀ a) (hGH₁ a) (hHG₁ a) (hT₀ a) (hT₁ a)
        (hρ₀ a) (hκ₀ a) (hρ₁ a) (hκ₁ a) one_ne_zero
        (hIso₀ a) (hIso₁ a) hUnit₀ hUnit₁ (hCap₀ a) (hCap₁ a)
        (fun μ ν => by
          simpa only [one_mul] using
            (congrFun (congrFun (hL a (dual a)) ⟨0, μ, ν⟩) ⟨e, m_e, k_e a⟩).symm))
      b X 2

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
      {U : Set ℝ} (_ : IsOpen U) (_ : IsPreconnected U)
      {A : ℝ → MPSTensor d D}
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
  · exact isMPOFusionAlgebra_arbitraryPhysicalMixedMPO
      O₀ O₁ A₀ A₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁
      hF₀ hA₀ hF₁ hA₁ hInj₀ hInj₁ (NeZero.pos D₀) (NeZero.pos D₁) hL
  · refine ⟨arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁
      hInj₀ hInj₁ hA₀ hA₁ hstar, fun N hN => ?_⟩
    have : NeZero N := ⟨by omega⟩
    rw [MPOSymmetricGappedInteractionPath.interaction_zero,
      MPOSymmetricGappedInteractionPath.interaction_one]
    constructor
    · simpa only [arbitraryPhysicalEndpointAttachment_one, Bool.false_eq_true, ↓reduceIte] using
        arbitraryPhysicalEndpointAttachment_groundSpace_eq_span_mpv A₀ A₁ hInj₀ hInj₁ false
          zero_le_one hN
    · simpa only [arbitraryPhysicalEndpointAttachment_one, ↓reduceIte] using
        arbitraryPhysicalEndpointAttachment_groundSpace_eq_span_mpv A₀ A₁ hInj₀ hInj₁ true
          zero_le_one hN
  · intro d D χ O VF WF hF U hUo hUc A VA WA hA hInj hD X hdV γ₀ γ hγ₀ hγ
    exact exists_singleBlock_actionLMatrix_regauge_of_hasDerivAt VF WF hF hUo hUc hA hInj hD X
      hdV hγ₀ hγ

end ScopedPhaseCapstone

end MPOSymmetry
end MPSTensor
