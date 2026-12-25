/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.GappedPath.DifferentiablePath
public import QICLean.Algebra.Cohomology.CocycleCohomology
import TNLean.MPS.Symmetry.GappedPath.ExactMPSPhaseGaugeInvariance
import TNLean.MPS.Symmetry.SPTClassification.DifferentiableCommonPhysicalPath
import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalExactPhase
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import TNLean.MPS.Symmetry.QuasiLocalFlow.GappedPath

/-!
# Symmetric gapped phases of matrix product states

Two injective matrix product tensors with on-site symmetries are in the same symmetric gapped phase
if, after blocking and in a common physical space, their parent interactions are joined by a
continuously differentiable path of symmetric two-site interactions whose Hamiltonians on the rings
of `N ≥ 2` sites have a gap bounded below uniformly in the parameter and in `N`. Nothing is asked of
the ground states between the two ends of the path.

The main theorem is that the phases are classified by `H²(G, ℂˣ)`: two tensors are in the same
phase if and only if the factor systems of their virtual representations have the same class.

* If the classes agree, the path of arXiv:1010.3732, Section II.F.2, consists of finitely many
  differentiable pieces, which can be joined to a differentiable path.
* If there is a path, its spectral flow is a quasi-local unitary that carries the first ground state
  to the second and factorizes at the ends of an arc into symmetric factors, so the class is the
  same at the two ends.

The theorems of `TNLean.MPS.Symmetry.SPTClassification.PointwiseExactMPSPhase` classify the paths
that are only continuous, but whose ground states are injective matrix product states of bounded
bond dimension at every parameter.

**Scope restriction (differentiable path):** arXiv:1010.3732, Section II.C.1, lines 413--426, asks
only that the path of interactions be continuous; see
`docs/paper-gaps/spc11_gapped_path_differentiable.tex`.

## Main results

* `MPSTensor.IsSameSymmetricGappedPhase`: the phase relation.
* `MPSTensor.isSameSymmetricGappedPhase_iff_cohomologous`: the classification.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, Sections II.C and II.F.
* Chen, Gu and Wen, arXiv:1008.3745.
* Ogata, arXiv:1810.01045.
-/

@[expose] public section

open scoped Matrix ScalarCohomology
open MPTensor Matrix

namespace MPSTensor

variable {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ}

/-- **The same symmetric gapped phase.** After blocking a common number of sites, and in a common
physical space containing the two on-site representations, up to characters, as orthogonal
subrepresentations, the parent interactions of the two tensors are joined by a continuously
differentiable path of symmetric interactions with a uniform gap on the rings of at least two sites.
arXiv:1010.3732, Section II.C, lines 407--466, with a differentiable path. There is no condition on
the ground states along the path. -/
def IsSameSymmetricGappedPhase (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (U₀ : G →* unitaryGroup (Fin d₀) ℂ) (U₁ : G →* unitaryGroup (Fin d₁) ℂ) : Prop :=
  RelatedInCommonPhysicalSpace (fun _ U B₀ B₁ ↦ JoinedByDifferentiableGappedPath U
    (LinearMap.toMatrix' (parentInteraction B₀ 2))
    (LinearMap.toMatrix' (parentInteraction B₁ 2))) A₀ A₁ U₀ U₁

/-- The relation is symmetric. -/
theorem IsSameSymmetricGappedPhase.symm {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* unitaryGroup (Fin d₀) ℂ} {U₁ : G →* unitaryGroup (Fin d₁) ℂ}
    (h : IsSameSymmetricGappedPhase A₀ A₁ U₀ U₁) : IsSameSymmetricGappedPhase A₁ A₀ U₁ U₀ :=
  h.flip.mono fun _ _ _ _ h ↦ h.symm

variable [NeZero D₀] [NeZero D₁]

/-- **Injective tensors with cohomologous virtual representations are in the same symmetric gapped
phase.** arXiv:1010.3732, Section II.F.2. -/
theorem isSameSymmetricGappedPhase_of_cohomologous {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀) (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (U₀ : G →* unitaryGroup (Fin d₀) ℂ) (U₁ : G →* unitaryGroup (Fin d₁) ℂ)
    (A₀ : MPSTensor d₀ D₀) (hA₀ : Kraus.IsInjective A₀)
    (A₁ : MPSTensor d₁ D₁) (hA₁ : Kraus.IsInjective A₁)
    (hρ₀ : ∀ g i, twistedTensor A₀ ((unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      (ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ))
    (hρ₁ : ∀ g i, twistedTensor A₁ ((unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      (ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ))
    (hCoh : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D₁))) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D₀)))) :
    IsSameSymmetricGappedPhase A₀ A₁ U₀ U₁ :=
  relatedInCommonPhysicalSpace_of_isInjective_cohomologous U₀ U₁
    (fun _ _ _ _ _ _ _ _ hc₀ hc₁ hB₀ hB₁ h ↦ by
      rwa [parentInteraction_matrix_eq_of_smul_gaugeEquiv hc₀ hB₀,
        parentInteraction_matrix_eq_of_smul_gaugeEquiv hc₁ hB₁])
    (fun ρ₀ ρ₁ h₀ h₁ B₀ hB₀ B₁ hB₁ hCov₀ hCov₁ ↦
      joinedByDifferentiableGappedPath_of_unitary_common_factor ρ₀ ρ₁ h₀ h₁ U₀ U₁ B₀ hB₀ B₁ hB₁
        hCov₀ hCov₁)
    ρ₀ ρ₁ A₀ hA₀ A₁ hA₁ hρ₀ hρ₁ hCoh

/-- **The class in `H²(G, ℂˣ)` is an invariant of the symmetric gapped phase.** The ground states
along the path need not be matrix product states. -/
theorem IsSameSymmetricGappedPhase.cohomologousTo {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* unitaryGroup (Fin d₀) ℂ} {U₁ : G →* unitaryGroup (Fin d₁) ℂ}
    (h : IsSameSymmetricGappedPhase A₀ A₁ U₀ U₁)
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁) {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀) (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (hρ₀ : ∀ g i, twistedTensor A₀ ((unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      (ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ))
    (hρ₁ : ∀ g i, twistedTensor A₁ ((unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      (ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ)) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D₁))) =
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D₀))) := by
  obtain ⟨k, hk, m, U, χ₀, χ₁, -, -, E₀, E₁, hE₀, hE₁, -, hCov₀, hCov₁, P, hP⟩ := h
  have hB₀ := isInjective_kraus_isometry _ E₀ hE₀
    ((Kraus.isNBlkInjective_iff_isInjective_block A₀ k).mp
      (Kraus.isNBlkInjective_of_le zero_lt_one (Kraus.isNBlkInjective_one_of_isInjective hA₀) hk))
  have hB₁ := isInjective_kraus_isometry _ E₁ hE₁
    ((Kraus.isNBlkInjective_iff_isInjective_block A₁ k).mp
      (Kraus.isNBlkInjective_of_le zero_lt_one (Kraus.isNBlkInjective_one_of_isInjective hA₁) hk))
  exact (P.cohomologousTo hP (isUniqueGroundLine_parent_of_isInjective hB₀)
    (isUniqueGroundLine_parent_of_isInjective hB₁) hB₀ hB₁ (NeZero.pos D₀) (NeZero.pos D₁) ρ₀ ρ₁
    (fun g ↦ twistedTensor_rotatePhysical_block (hCov₀ g) (hρ₀ g))
    (fun g ↦ twistedTensor_rotatePhysical_block (hCov₁ g) (hρ₁ g))).symm

/-- **Symmetric gapped phases of matrix product states are classified by `H²(G, ℂˣ)`.** Let the
on-site symmetries act on the injective tensors `A₀` and `A₁`, up to characters `χ₀` and `χ₁` of
modulus one, through the projective representations `ρ₀` and `ρ₁` on the bond spaces. The tensors
are in the same symmetric gapped phase if and only if the factor systems of `ρ₀` and `ρ₁` have the
same class. arXiv:1010.3732, Section II.F.2 and Appendix B, lines 2596--2632, for differentiable
paths. -/
theorem isSameSymmetricGappedPhase_iff_cohomologous {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* unitaryGroup (Fin d₀) ℂ} {U₁ : G →* unitaryGroup (Fin d₁) ℂ}
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁) {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀) (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (χ₀ χ₁ : G →* ℂ) (hχ₀ : ∀ g, ‖χ₀ g‖ = 1) (hχ₁ : ∀ g, ‖χ₁ g‖ = 1)
    (hρ₀ : ∀ g i, twistedTensor A₀ ((unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      χ₀ g • ((ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ)))
    (hρ₁ : ∀ g i, twistedTensor A₁ ((unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      χ₁ g • ((ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ))) :
    IsSameSymmetricGappedPhase A₀ A₁ U₀ U₁ ↔
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D₁))) =
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D₀))) := by
  have hρ₀' := twistedTensor_physicalCharacterUntwist_of_eq_smul χ₀ hχ₀ hρ₀
  have hρ₁' := twistedTensor_physicalCharacterUntwist_of_eq_smul χ₁ hχ₁ hρ₁
  refine (RelatedInCommonPhysicalSpace.physicalCharacterUntwist_iff χ₀ χ₁ hχ₀ hχ₁).symm.trans
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact IsSameSymmetricGappedPhase.cohomologousTo h hA₀ hA₁ ρ₀ ρ₁ hρ₀' hρ₁'
  · exact isSameSymmetricGappedPhase_of_cohomologous ρ₀ ρ₁ _ _ A₀ hA₀ A₁ hA₁ hρ₀' hρ₁' h

end MPSTensor
