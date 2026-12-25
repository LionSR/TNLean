/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.GappedPath.DifferentiablePath
public import TNLean.MPS.Symmetry.QuasiLocalFlow.ProductStatePreparation
public import QICLean.Algebra.Cohomology.CocycleCohomology
import TNLean.MPS.Symmetry.GappedPath.ExactMPSPhaseGaugeInvariance
import TNLean.MPS.Symmetry.SPTClassification.DifferentiableCommonPhysicalPath
import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalExactPhase
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import TNLean.MPS.Tensor.Physical.Blocking
import TNLean.MPS.Transfer.Irreducible.PhysicalReindexTransport
import TNLean.MPS.Symmetry.QuasiLocalFlow.GappedPath

/-!
# Symmetric gapped phases of matrix product states

Two normal matrix product tensors with on-site symmetries are in the same symmetric gapped phase if,
after blocking to injective tensors and in a common physical space, their parent interactions are
joined by a continuously differentiable path of symmetric two-site interactions whose Hamiltonians
on the rings of `N ≥ 2` sites have a gap bounded below uniformly in the parameter and in `N`.
Nothing is asked of the ground states between the two ends of the path.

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
* `MPSTensor.not_isSameSymmetricGappedPhase_productTensor`: a tensor of nontrivial class is not in
  the phase of a product state.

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

/-- **The same symmetric gapped phase.** After blocking a common number of sites to injective
tensors, and in a common physical space containing the two on-site representations, up to
characters, as orthogonal subrepresentations, the parent interactions of the two tensors are joined
by a continuously differentiable path of symmetric interactions with a uniform gap on the rings of
at least two sites. arXiv:1010.3732, Section II.A, lines 326--355, for the blocking to the standard
form, and Section II.C, lines 407--466, with a differentiable path. There is no condition on the
ground states along the path. -/
def IsSameSymmetricGappedPhase (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (U₀ : G →* unitaryGroup (Fin d₀) ℂ) (U₁ : G →* unitaryGroup (Fin d₁) ℂ) : Prop :=
  RelatedInCommonPhysicalSpace (fun _ U B₀ B₁ ↦ Kraus.IsInjective B₀ ∧ Kraus.IsInjective B₁ ∧
    JoinedByDifferentiableGappedPath U (LinearMap.toMatrix' (parentInteraction B₀ 2))
      (LinearMap.toMatrix' (parentInteraction B₁ 2))) A₀ A₁ U₀ U₁

/-- The relation is symmetric. -/
theorem IsSameSymmetricGappedPhase.symm {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* unitaryGroup (Fin d₀) ℂ} {U₁ : G →* unitaryGroup (Fin d₁) ℂ}
    (h : IsSameSymmetricGappedPhase A₀ A₁ U₀ U₁) : IsSameSymmetricGappedPhase A₁ A₀ U₁ U₀ :=
  h.flip.mono fun _ _ _ _ ⟨h₀, h₁, h⟩ ↦ ⟨h₁, h₀, h.symm⟩

variable [NeZero D₀] [NeZero D₁]

/-- The case of injective tensors of `isSameSymmetricGappedPhase_of_cohomologous`. -/
private theorem isSameSymmetricGappedPhase_of_isInjective_cohomologous {ω₀ ω₁ : ScalarCocycle G}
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
    (fun _ _ _ _ _ _ _ _ hc₀ hc₁ hB₀ hB₁ ⟨h₀, h₁, h⟩ ↦ by
      refine ⟨isInjective_of_smul_gaugeEquiv hc₀ hB₀ h₀, isInjective_of_smul_gaugeEquiv hc₁ hB₁ h₁,
        ?_⟩
      rwa [parentInteraction_matrix_eq_of_smul_gaugeEquiv hc₀ hB₀,
        parentInteraction_matrix_eq_of_smul_gaugeEquiv hc₁ hB₁])
    (fun ρ₀ ρ₁ h₀ h₁ B₀ hB₀ B₁ hB₁ hCov₀ hCov₁ ↦
      ⟨isInjective_kraus_isometry _ _ (commonPhysicalEmbeddingLeft_isometry d₁ D₁ hB₀) hB₀,
        isInjective_kraus_isometry _ _ (commonPhysicalEmbeddingRight_isometry d₀ D₀ hB₁) hB₁,
        joinedByDifferentiableGappedPath_of_unitary_common_factor ρ₀ ρ₁ h₀ h₁ U₀ U₁ B₀ hB₀ B₁ hB₁
          hCov₀ hCov₁⟩)
    ρ₀ ρ₁ A₀ hA₀ A₁ hA₁ hρ₀ hρ₁ hCoh

/-- **Normal tensors with cohomologous virtual representations are in the same symmetric gapped
phase.** arXiv:1010.3732, Section II.F.2, after blocking to injective tensors. -/
theorem isSameSymmetricGappedPhase_of_cohomologous {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀) (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (U₀ : G →* unitaryGroup (Fin d₀) ℂ) (U₁ : G →* unitaryGroup (Fin d₁) ℂ)
    (A₀ : MPSTensor d₀ D₀) (hA₀ : Kraus.IsNormal A₀)
    (A₁ : MPSTensor d₁ D₁) (hA₁ : Kraus.IsNormal A₁)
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
    IsSameSymmetricGappedPhase A₀ A₁ U₀ U₁ := by
  obtain ⟨S₀, hS₀, hA₀⟩ := hA₀
  obtain ⟨S₁, hS₁, hA₁⟩ := hA₁
  have h₀ := (Kraus.isNBlkInjective_iff_isInjective_block A₀ (S₁ * S₀)).mp
    (MPTensor.isNBlkInjective_mul_of_isNBlkInjective A₀ hS₁ hA₀)
  have h₁ := (Kraus.isNBlkInjective_iff_isInjective_block A₁ (S₁ * S₀)).mp
    (Nat.mul_comm S₀ S₁ ▸ MPTensor.isNBlkInjective_mul_of_isNBlkInjective A₁ hS₀ hA₁)
  exact .of_block (Nat.mul_pos hS₁ hS₀) finFunctionFinEquiv finFunctionFinEquiv
    (isSameSymmetricGappedPhase_of_isInjective_cohomologous ρ₀ ρ₁ _ _ _
      ((isInjective_reindexPhysical_equiv _ _).mpr h₀) _
      ((isInjective_reindexPhysical_equiv _ _).mpr h₁)
      (fun g ↦ twistedTensor_reindexPhysical_block _ (hρ₀ g))
      (fun g ↦ twistedTensor_reindexPhysical_block _ (hρ₁ g)) hCoh)

/-- **The class in `H²(G, ℂˣ)` is an invariant of the symmetric gapped phase.** The ground states
along the path need not be matrix product states. -/
theorem IsSameSymmetricGappedPhase.cohomologousTo {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* unitaryGroup (Fin d₀) ℂ} {U₁ : G →* unitaryGroup (Fin d₁) ℂ}
    (h : IsSameSymmetricGappedPhase A₀ A₁ U₀ U₁)
    {ω₀ ω₁ : ScalarCocycle G}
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
  obtain ⟨k, -, m, U, χ₀, χ₁, -, -, E₀, E₁, -, -, -, hCov₀, hCov₁, hB₀, hB₁, P, hP⟩ := h
  exact (P.cohomologousTo hP
    (isUniqueGroundLine_parent_of_isInjective hB₀).isEventuallyUniqueGroundLine
    (isUniqueGroundLine_parent_of_isInjective hB₁).isEventuallyUniqueGroundLine
    hB₀.isNormal hB₁.isNormal (NeZero.pos D₀) (NeZero.pos D₁) ρ₀ ρ₁
    (fun g ↦ twistedTensor_rotatePhysical_block (hCov₀ g) (hρ₀ g))
    (fun g ↦ twistedTensor_rotatePhysical_block (hCov₁ g) (hρ₁ g))).symm

/-- **Symmetric gapped phases of matrix product states are classified by `H²(G, ℂˣ)`.** Let the
on-site symmetries act on the normal tensors `A₀` and `A₁`, up to characters `χ₀` and `χ₁` of
modulus one, through the projective representations `ρ₀` and `ρ₁` on the bond spaces. The tensors
are in the same symmetric gapped phase if and only if the factor systems of `ρ₀` and `ρ₁` have the
same class. arXiv:1010.3732, Section II.F.2 and Appendix B, lines 2596--2632, for differentiable
paths. -/
theorem isSameSymmetricGappedPhase_iff_cohomologous {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* unitaryGroup (Fin d₀) ℂ} {U₁ : G →* unitaryGroup (Fin d₁) ℂ}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁) {ω₀ ω₁ : ScalarCocycle G}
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
  · exact IsSameSymmetricGappedPhase.cohomologousTo h ρ₀ ρ₁ hρ₀' hρ₁'
  · exact isSameSymmetricGappedPhase_of_cohomologous ρ₀ ρ₁ _ _ A₀ hA₀ A₁ hA₁ hρ₀' hρ₁' h

open groupCohomology ScalarCohomology in
/-- **States of nontrivial class are not in the phase of a product state.** Let the on-site symmetry
act on the normal tensor `A` through a projective representation whose factor system has nonzero
class in `H²(G, ℂˣ)`, and let `v` be a nonzero vector of a site that is multiplied by a character
under the symmetry. Then `A` and the product state of `v` are not in the same symmetric gapped
phase. -/
theorem not_isSameSymmetricGappedPhase_productTensor {A : MPSTensor d₀ D₀}
    {U₀ : G →* unitaryGroup (Fin d₀) ℂ} {U₁ : G →* unitaryGroup (Fin d₁) ℂ}
    (hA : Kraus.IsNormal A) {ω : ScalarCocycle G} (ρ : ProjectiveRepresentation (D := D₀) ω)
    (χ κ : G →* ℂ) (hχ : ∀ g, ‖χ g‖ = 1) (hκ : ∀ g, ‖κ g‖ = 1)
    (hρ : ∀ g i, twistedTensor A ((unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      χ g • ((ρ.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A i *
        (((ρ.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ)))
    (hω : H2π _ (cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ (NeZero.pos D₀))) ≠ 0)
    {v : EuclideanSpace ℂ (Fin d₁)} (hv : v ≠ 0)
    (hvκ : ∀ g, (U₁ g : Matrix (Fin d₁) (Fin d₁) ℂ) *ᵥ v.ofLp = κ g • v.ofLp) :
    ¬ IsSameSymmetricGappedPhase A (productTensor v) U₀ U₁ := fun h ↦
  hω (((isSameSymmetricGappedPhase_iff_cohomologous hA (isInjective_productTensor hv).isNormal ρ
    (trivialProjectiveRepresentation G) χ κ hχ hκ hρ (twistedTensor_productTensor hvκ)).mp
    h).symm.trans ((H2π_eq_zero_iff_isMulCoboundary₂ _).mpr ⟨1, by simp⟩))

end MPSTensor
