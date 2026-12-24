/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.EndpointAttachmentCommutation
public import TNLean.MPS.Operator.Boundary.BoundaryCut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Concatenated MPO-symmetric gapped paths between canonical endpoint parents

Building on `EndpointAttachmentCommutation`, this module concatenates the reversed left
canonical-parent attachment, the arbitrary-alphabet mixed path, and the right canonical-parent
attachment into a single continuous, uniformly gapped, unique-ground-state, MPO-symmetric path
on `[0, 1]` between the actual embedded canonical endpoint parents `H₀, H₁`, following
Garre-Rubio, Lootens, and Molnár (`arXiv:2203.12563v3`, Section 5):

* `MPOSymmetricGappedInteractionPath` with reversal, the underlying path (`toPath`), and
  concatenation (`trans`);
* `arbitraryPhysicalMixedInteraction_norm_le_one`: the enlarged mixed local interaction has
  operator norm at most one;
* `arbitraryPhysicalMixedCanonicalParentPath`: the concrete three-stage path connecting the
  embedded canonical endpoint parents `H₀` and `H₁`.

**Scope restriction (adjoint closure):** commutation of the canonical parent interactions with
`arbitraryPhysicalMixedMPO` requires union adjoint closure of the two-site boundary range
(refuted without it in `MixedEndpointAdjointObstruction`). See
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex` and
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, `REsubmission.tex`,
Section 5 (`defphase`, lines 1240–1331 and 1582–1692).
-/

@[expose] public section

open MPTensor ManyBody
open scoped Matrix MatrixOrder ComplexOrder BigOperators Matrix.Norms.L2Operator

namespace MPSTensor
namespace MPOSymmetry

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

/-- Each interaction along a concatenated unique-ground-state MPO-symmetric gapped
path occurs on one of the two original paths. -/
theorem trans_mem (P : MPOSymmetricGappedInteractionPath O h₀ h₁)
    (Q : MPOSymmetricGappedInteractionPath O h₁ h₂) (γ : ℝ) :
    (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.trans Q).interaction γ = P.interaction t) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1, (P.trans Q).interaction γ = Q.interaction t) := by
  have h : (P.toPath.trans Q.toPath).extend γ ∈
      Set.range P.toPath ∪ Set.range Q.toPath := by
    rw [← Path.trans_range, ← Path.extend_range]
    exact Set.mem_range_self γ
  exact h.imp (fun ⟨t, ht⟩ => ⟨t, t.property, ht.symm⟩) (fun ⟨t, ht⟩ => ⟨t, t.property, ht.symm⟩)

/-- Forget the zero-energy normalization and unique-ground-state requirement to
obtain an `MPOSymmetricGappedPath`. -/
def toMPOSymmetricGappedPath (P : MPOSymmetricGappedInteractionPath O h₀ h₁) :
    MPOSymmetricGappedPath O h₀ h₁ where
  interaction := P.interaction
  interaction_zero := P.interaction_zero
  interaction_one := P.interaction_one
  hermitian := P.hermitian
  norm_le_one := P.norm_le_one
  continuous := P.continuous
  gap := let ⟨δ, hδ, h⟩ := P.gap; ⟨δ, hδ, fun γ hγ N hN => ⟨0, h γ hγ N hN⟩⟩
  symmetric := P.symmetric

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

end MPOSymmetry
end MPSTensor
