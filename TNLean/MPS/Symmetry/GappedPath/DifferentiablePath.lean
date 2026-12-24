/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TNLean.MPS.Operator.Interaction.GappedInteractionPath
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.SmoothParentInteraction
public import TNLean.MPS.Symmetry.GappedPath.PolarDeformation
public import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing

/-!
# Continuously differentiable gapped paths of interactions

Two two-site interactions are joined by a differentiable gapped path if there is a continuously
differentiable path between them whose Hamiltonians on the rings of `N ≥ 2` sites have a gap
bounded below uniformly in the parameter and in `N`, and commute with the on-site symmetry.

This is an equivalence relation on the interactions that are themselves gapped and symmetric. Two
differentiable paths are concatenated without a corner at the common point by running each of them
with a smooth parameter that is constant near the ends.

## Main results

* `MPSTensor.JoinedByDifferentiableGappedPath`: the relation.
* `MPSTensor.JoinedByDifferentiableGappedPath.symm`,
  `MPSTensor.JoinedByDifferentiableGappedPath.trans`.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Section II.C.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator
open ManyBody MPTensor Set

namespace MPSTensor

variable {G : Type} [Group G] {d : ℕ} {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
  {h₀ h₁ h₂ : MPOTensor.ChainOperator d 2}

/-- Two two-site interactions are joined by a continuously differentiable path of interactions
whose Hamiltonians on the rings of at least two sites are uniformly gapped and commute with the
on-site symmetry `U`. arXiv:1010.3732, Section II.C, lines 407--453, with a differentiable path. -/
def JoinedByDifferentiableGappedPath (U : G →* Matrix.unitaryGroup (Fin d) ℂ)
    (h₀ h₁ : MPOTensor.ChainOperator d 2) : Prop :=
  ∃ P : SymmetricGappedInteractionPath U h₀ h₁, ContDiffOn ℝ 1 P.interaction (Icc 0 1)

namespace JoinedByDifferentiableGappedPath

/-- The relation is symmetric. -/
theorem symm (h : JoinedByDifferentiableGappedPath U h₀ h₁) :
    JoinedByDifferentiableGappedPath U h₁ h₀ := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P.reverse, hP.comp (contDiff_const.sub contDiff_id).contDiffOn
    fun _ hγ ↦ Icc.one_sub_mem hγ⟩

/-- **The relation is transitive.** Each of the two paths is run with the smooth parameter
`Real.smoothTransition`, which is constant near the common point. -/
theorem trans (h : JoinedByDifferentiableGappedPath U h₀ h₁)
    (h' : JoinedByDifferentiableGappedPath U h₁ h₂) :
    JoinedByDifferentiableGappedPath U h₀ h₂ := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  set σ := Real.smoothTransition
  have hσ (x : ℝ) : σ x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  let f : ℝ → MPOTensor.ChainOperator d 2 :=
    fun γ ↦ P.interaction (σ (2 * γ)) + Q.interaction (σ (2 * γ - 1)) - h₁
  have hf (γ : ℝ) : (∃ t ∈ Icc (0 : ℝ) 1, f γ = P.interaction t) ∨
      ∃ t ∈ Icc (0 : ℝ) 1, f γ = Q.interaction t := by
    rcases le_total (2 * γ) 1 with hγ | hγ
    · refine .inl ⟨_, hσ (2 * γ), ?_⟩
      simp only [f, σ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hγ),
        Q.interaction_zero, add_sub_cancel_right]
    · refine .inr ⟨_, hσ (2 * γ - 1), ?_⟩
      simp only [f, σ, Real.smoothTransition.one_of_one_le hγ, P.interaction_one,
        add_sub_cancel_left]
  have hdiff : ContDiff ℝ 1 f := by
    have hσc : ContDiff ℝ 1 σ := Real.smoothTransition.contDiff (n := 1)
    exact ((contDiffOn_univ.mp (hP.comp (hσc.comp (contDiff_const.mul contDiff_id)).contDiffOn
      fun γ _ ↦ hσ _)).add (contDiffOn_univ.mp (hQ.comp (hσc.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffOn
          fun γ _ ↦ hσ _))).sub contDiff_const
  refine ⟨{
    interaction := f
    interaction_zero := by simp [f, σ, P.interaction_zero, Q.interaction_zero,
      Real.smoothTransition.zero_of_nonpos]
    interaction_one := by norm_num [f, σ, P.interaction_one, Q.interaction_one,
      Real.smoothTransition.one_of_one_le]
    hermitian := fun γ _ ↦ (hf γ).elim (fun ⟨t, ht, h⟩ ↦ h ▸ P.hermitian t ht)
      fun ⟨t, ht, h⟩ ↦ h ▸ Q.hermitian t ht
    norm_le_one := fun γ _ ↦ (hf γ).elim (fun ⟨t, ht, h⟩ ↦ h ▸ P.norm_le_one t ht)
      fun ⟨t, ht, h⟩ ↦ h ▸ Q.norm_le_one t ht
    continuous := hdiff.continuous.continuousOn
    gap := ?_
    symmetric := fun γ _ ↦ (hf γ).elim (fun ⟨t, ht, h⟩ ↦ h ▸ P.symmetric t ht)
      fun ⟨t, ht, h⟩ ↦ h ▸ Q.symmetric t ht }, hdiff.contDiffOn⟩
  obtain ⟨δ₀, hδ₀, hgap₀⟩ := P.gap
  obtain ⟨δ₁, hδ₁, hgap₁⟩ := Q.gap
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun γ _ N hN ↦ ?_⟩
  rcases hf γ with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
  · obtain ⟨E, hE⟩ := hgap₀ t ht N hN
    exact ⟨E, by rw [h]; exact hE.mono (min_le_left _ _)⟩
  · obtain ⟨E, hE⟩ := hgap₁ t ht N hN
    exact ⟨E, by rw [h]; exact hE.mono (min_le_right _ _)⟩

end JoinedByDifferentiableGappedPath

/-- The entries of the polar path of a tensor are affine functions of the parameter. -/
theorem contDiff_polarDeformation_apply {D : ℕ} (A : MPSTensor d D) {n : WithTop ℕ∞} (i : Fin d)
    (a b : Fin D) : ContDiff ℝ n fun γ ↦ polarDeformation A γ i a b := by
  change ContDiff ℝ n fun γ : ℝ ↦
    (Matrix.polarIso (physicalMatrix A) * polarDeformationPos A γ) i (a, b)
  simp only [polarDeformationPos, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply]
  fun_prop

/-- The parent interaction is differentiable along the polar path of an injective tensor, after an
isometric inclusion of the physical space. -/
theorem contDiffOn_parentInteraction_rotatePhysical_polarDeformation {m D : ℕ}
    {A : MPSTensor d D} (hA : Kraus.IsInjective A) (E : Matrix (Fin m) (Fin d) ℂ)
    (hE : Eᴴ * E = 1) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun γ ↦ LinearMap.toMatrix'
      (parentInteraction (rotatePhysical E (polarDeformation A γ)) 2)) (Icc 0 1) := by
  refine contDiffOn_toMatrix'_parentInteraction (fun i a b ↦ ?_) fun γ hγ ↦ ?_
  · simp only [rotatePhysical_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact ContDiffOn.sum fun j _ ↦
      contDiffOn_const.mul (contDiff_polarDeformation_apply A j a b).contDiffOn
  · exact Kraus.isNBlkInjective_of_le zero_lt_one (Kraus.isNBlkInjective_one_of_isInjective
      (isInjective_kraus_isometry _ E hE (isInjective_polarDeformation hA hγ))) one_le_two

end MPSTensor
