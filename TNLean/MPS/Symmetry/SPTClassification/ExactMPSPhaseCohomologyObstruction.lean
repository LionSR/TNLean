/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Cohomology.CocycleCohomology
public import TNLean.MPS.Symmetry.GappedPath.ExactMPSGappedPhase
import TNLean.MPS.Symmetry.SPTClassification.PointwiseExactMPSPhase
import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalExactPhase

/-!
# Cohomology obstruction to an independent exact MPS gapped phase

Forgetting the continuous ambient tensor realization passes from
`IsSameExactMPSGappedPhase` to `IsSamePointwiseExactMPSGappedPhase`, where the
source-faithful converse obstruction identifies the prescribed endpoint
virtual cohomology classes. The path may vary the minimal bond dimension;
no virtual interpolation or spectral estimate is assumed.

Source: arXiv:1010.3732, Sections II.C.1–2 and II.F.2, and Appendix C.

Endpoint symmetries carrying a unit-modulus character, as in Appendix B,
lines 2596–2599, are handled by the endpoint phase gauge of Section II.C.2,
lines 440–453: the phase relation is unchanged when an endpoint physical
action is multiplied by a character, so the character can be removed before
applying the exact-covariance theorem.

One-site injective endpoints of positive bond dimension are the source's
standing convention: every MPS is put in standard form after blocking
(lines 349–356), and Section II.F classifies the symmetry of the blocked
MPS (lines 813–818).

**Scope restriction (continuous tensor realization):** The phase hypothesis
of `IsSameExactMPSGappedPhase.cohomologousTo`, and the converse directions of
`isSameExactMPSGappedPhase_iff_cohomologous` and
`isSameExactMPSGappedPhase_iff_cohomologous_of_character`, include a
continuous tensor realization of the ground lines along the path, which
arXiv:1010.3732 derives from the gap (lines 938–941 and 961–991) rather than
assumes. These theorems are therefore the source classification only for
such paths; see
`docs/paper-gaps/spc11_spt_classification_continuous_realization.tex`.
-/

@[expose] public section

open scoped Matrix BigOperators ScalarCohomology

namespace MPSTensor

/-- The independent physical exact-MPS phase condition forces equality of
the prescribed virtual cohomology classes. The common blocking, physical
character changes, orthogonal physical inclusions, and changing minimal bond
dimension are those already permitted by the phase definition; no virtual
path, clustering, or transfer-gap premise is added. Source: arXiv:1010.3732,
Sections II.C.1–2 and II.F.2 and Appendix C. -/
theorem IsSameExactMPSGappedPhase.cohomologousTo
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ}
    (hPhase : IsSameExactMPSGappedPhase A₀ A₁ U₀ U₁)
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁)
    {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (hρ₀ : ∀ g i, twistedTensor A₀ ((Matrix.unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      (ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ))
    (hρ₁ : ∀ g i, twistedTensor A₁ ((Matrix.unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      (ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ)) :
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D₁))) =
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D₀))) :=
  hPhase.toPointwise.cohomologousTo hA₀ hA₁ ρ₀ ρ₁ hρ₀ hρ₁

/-- On the one-site injective endpoint domain with prescribed exact virtual
covariance, the independent exact physical phase relation is equivalent to
equality of the virtual cohomology classes. Source: arXiv:1010.3732,
Sections II.C.1–2 and II.F.2; the scope is specified in the module docstring. -/
theorem isSameExactMPSGappedPhase_iff_cohomologous
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ}
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁)
    {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (hρ₀ : ∀ g i, twistedTensor A₀ ((Matrix.unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      (ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ))
    (hρ₁ : ∀ g i, twistedTensor A₁ ((Matrix.unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      (ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ)) :
    IsSameExactMPSGappedPhase A₀ A₁ U₀ U₁ ↔
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D₁))) =
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D₀))) := by
  constructor
  · intro hPhase
    exact hPhase.cohomologousTo hA₀ hA₁ ρ₀ ρ₁ hρ₀ hρ₁
  · intro hClass
    exact isSameExactMPSGappedPhase_of_isInjective_cohomologous
      ρ₀ ρ₁ U₀ U₁ A₀ hA₀ A₁ hA₁ hρ₀ hρ₁ hClass

/-- Classification for one-site injective endpoints whose prescribed virtual
actions implement the on-site symmetry up to unit-modulus characters, as in
arXiv:1010.3732, Appendix B, lines 2596–2599. The characters are removed by
the endpoint phase gauge of Section II.C.2, lines 440–453, as in Appendix B,
lines 2618–2632; the scope is specified in the module docstring. -/
theorem isSameExactMPSGappedPhase_iff_cohomologous_of_character
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ}
    {U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ}
    (hA₀ : Kraus.IsInjective A₀) (hA₁ : Kraus.IsInjective A₁)
    {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (χ₀ χ₁ : G →* ℂ) (hχ₀ : ∀ g, ‖χ₀ g‖ = 1) (hχ₁ : ∀ g, ‖χ₁ g‖ = 1)
    (hρ₀ : ∀ g i, twistedTensor A₀ ((Matrix.unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      χ₀ g • ((ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ)))
    (hρ₁ : ∀ g i, twistedTensor A₁ ((Matrix.unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      χ₁ g • ((ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ))) :
    IsSameExactMPSGappedPhase A₀ A₁ U₀ U₁ ↔
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D₁))) =
    groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
      (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D₀))) :=
  (RelatedInCommonPhysicalSpace.physicalCharacterUntwist_iff χ₀ χ₁ hχ₀ hχ₁).symm.trans
    (isSameExactMPSGappedPhase_iff_cohomologous hA₀ hA₁ ρ₀ ρ₁
      (twistedTensor_physicalCharacterUntwist_of_eq_smul χ₀ hχ₀ hρ₀)
      (twistedTensor_physicalCharacterUntwist_of_eq_smul χ₁ hχ₁ hρ₁))

end MPSTensor
