/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.GappedPath.ExactMPSGappedPhase
public import TNLean.MPS.Tensor.Physical.Blocking
public import TNLean.MPS.Symmetry.GappedPath.PolarVirtualCohomology
public import TNLean.MPS.Symmetry.FixedPoint.SPTFixedPoint
public import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalCanonicalGroundPath
public import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalInjectivePath
public import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalPolarGroundPath
public import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalEndpoints
public import TNLean.MPS.Symmetry.GappedPath.ExactMPSPhaseGaugeInvariance

/-!
# Exact MPS phase paths from common physical embeddings

The forward construction joins the polar deformations and the canonical
fixed-point interpolation in a single physical representation. The whole
original physical spaces have orthogonal isometric images.
Source: arXiv:1010.3732, Sections II.C and II.F.2.

**Scope restriction (one-site injective tensors and trivial character):**
The concrete construction concerns the single-block, one-site injective
case with trivial scalar character, as recorded in
`docs/paper-gaps/spc11_uniform_gap_injective_scope.tex` and
`docs/paper-gaps/rmp_spt_fixed_point_trivial_character.tex`.
-/

@[expose] public section

open MPTensor

open scoped Matrix ScalarCohomology

namespace MPSTensor

/-- For a unitary virtual action, inverse conjugation is adjoint
conjugation in the original physical coordinates. Source context:
arXiv:1010.3732, Section II.F.2, lines 886–929. -/
theorem rotatePhysical_covariance_of_unitary_virtual_action
    {G : Type} [Group G] {d D : ℕ} {ω : ScalarCocycle G}
    (ρ : ProjectiveRepresentation (D := D) ω)
    (hUnitary : ∀ g, (ρ.X g : Matrix (Fin D) (Fin D) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (U : G →* Matrix.unitaryGroup (Fin d) ℂ) (A : MPSTensor d D)
    (hρ : ∀ g i, twistedTensor A ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp U) g i =
      (ρ.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((ρ.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) :
    ∀ g, rotatePhysical (U g) A =
      fun i => (sptGauge ρ g : Matrix (Fin D) (Fin D) ℂ) * A i *
        (sptGauge ρ g : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  intro g
  funext i
  change twistedTensor A ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp U) g i = _
  rw [hρ g i, Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup _ (hUnitary g⁻¹)]

/-- An actual virtual implementation of an injective physical symmetry
admits a gauge-equivalent nonzero rescaling with a unitary virtual action
in the same cohomology class. Source: arXiv:1010.3732, Sections II.C and
II.F.2, the preparation preceding the fixed-point interpolation. -/
theorem exists_unitary_covariant_preparation_with_virtual_class
    {G : Type} [Group G] {d D : ℕ} [NeZero D]
    {ωA : ScalarCocycle G}
    (A : MPSTensor d D) (hA : Kraus.IsInjective A)
    (U : G →* Matrix.unitaryGroup (Fin d) ℂ)
    (ρA : ProjectiveRepresentation (D := D) ωA)
    (hρA : ∀ g i, twistedTensor A
      ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp U) g i =
      (ρA.X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A i *
        (((ρA.X (g⁻¹))⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) :
    ∃ (B : MPSTensor d D) (c : ℂ) (ωB : ScalarCocycle G)
      (ρB : ProjectiveRepresentation (D := D) ωB),
      c ≠ 0 ∧ GaugeEquiv (c • A) B ∧ Kraus.IsInjective B ∧
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρB (NeZero.pos D))) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρA (NeZero.pos D))) ∧
      (∀ g, (ρB.X g : Matrix (Fin D) (Fin D) ℂ) ∈ Matrix.unitaryGroup _ ℂ) ∧
      ∀ g, rotatePhysical (U g) B =
        fun i => (sptGauge ρB g : Matrix (Fin D) (Fin D) ℂ) * B i *
          (sptGauge ρB g : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  have hSym : IsOnSiteSymmetric A ((Matrix.unitaryGroup (Fin d) ℂ).subtype.comp U) :=
    fun g => GaugeEquiv.sameMPV ⟨ρA.X (g⁻¹), hρA g⟩
  obtain ⟨B, c, ωB, ρB, hc, hGauge, hB, _, _, hClass, hUnitary, hPolar, _⟩ :=
    exists_prepared_polarGappedInteractionPath_with_virtual_class A hA U hSym ρA hρA
  refine ⟨B, c, ωB, ρB, hc, hGauge, hB, hClass, hUnitary, ?_⟩
  exact rotatePhysical_covariance_of_unitary_virtual_action ρB hUnitary U B
    (fun g i => by simpa using hPolar 1 g i)

/-- Concatenation retains the first family's common ambient bond dimension.
Source context: arXiv:1010.3732, Section II.C. -/
theorem ExactMPSGroundPath.trans_bondDimension
    {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ h₂ : MPOTensor.ChainOperator d 2}
    {P : SymmetricGappedInteractionPath U h₀ h₁}
    {R : SymmetricGappedInteractionPath U h₁ h₂}
    (Q : ExactMPSGroundPath P) (S : ExactMPSGroundPath R)
    (hD : Q.bondDimension = S.bondDimension)
    (hTensor : HEq (Q.tensor 1) (S.tensor 0)) :
    (Q.trans S hD hTensor).bondDimension = Q.bondDimension := by
  rcases Q with ⟨D, hDpos, A, hA, hInjA, hneA, hLineA⟩
  rcases S with ⟨D', hDpos', B, hB, hInjB, hneB, hLineB⟩
  dsimp only at hD hTensor
  subst D'
  rfl

/-- Three exact ground-state families concatenate across literal tensor
junctions, with the first physical path reversed. Source context:
arXiv:1010.3732, Section II.F.2, the polar and fixed-point interpolation. -/
noncomputable def ExactMPSGroundPath.reverseTransTrans
    {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ h₂ h₃ : MPOTensor.ChainOperator d 2}
    {P : SymmetricGappedInteractionPath U h₁ h₀}
    {R : SymmetricGappedInteractionPath U h₁ h₂}
    {S : SymmetricGappedInteractionPath U h₂ h₃}
    (L : ExactMPSGroundPath P) (M : ExactMPSGroundPath R) (T : ExactMPSGroundPath S)
    (hDLM : L.bondDimension = M.bondDimension)
    (hDMT : M.bondDimension = T.bondDimension)
    (hLM : HEq (L.tensor 0) (M.tensor 0)) (hMT : HEq (M.tensor 1) (T.tensor 0)) :
    ExactMPSGroundPath ((P.reverse.trans R).trans S) := by
  have hLM' : HEq (L.reverse.tensor 1) (M.tensor 0) := by
    simpa only [ExactMPSGroundPath.reverse, sub_self] using hLM
  exact (L.reverse.trans M hDLM hLM').trans T
    ((ExactMPSGroundPath.trans_bondDimension L.reverse M hDLM hLM').trans (hDLM.trans hDMT))
    ((ExactMPSGroundPath.trans_tensor_one L.reverse M hDLM hLM').trans hMT)

/-- The initial tensor of the three-stage exact family is the
corresponding original endpoint tensor. Source context:
arXiv:1010.3732, Section II.F.2. -/
theorem ExactMPSGroundPath.reverseTransTrans_tensor_zero
    {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ h₂ h₃ : MPOTensor.ChainOperator d 2}
    {P : SymmetricGappedInteractionPath U h₁ h₀}
    {R : SymmetricGappedInteractionPath U h₁ h₂}
    {S : SymmetricGappedInteractionPath U h₂ h₃}
    (L : ExactMPSGroundPath P) (M : ExactMPSGroundPath R) (T : ExactMPSGroundPath S)
    (hDLM : L.bondDimension = M.bondDimension)
    (hDMT : M.bondDimension = T.bondDimension)
    (hLM : HEq (L.tensor 0) (M.tensor 0)) (hMT : HEq (M.tensor 1) (T.tensor 0)) :
    HEq ((L.reverseTransTrans M T hDLM hDMT hLM hMT).tensor 0)
      (L.tensor 1) := by
  have hLM' : HEq (L.reverse.tensor 1) (M.tensor 0) := by
    simpa only [ExactMPSGroundPath.reverse, sub_self] using hLM
  let LM := L.reverse.trans M hDLM hLM'
  have hD : LM.bondDimension = T.bondDimension :=
    (ExactMPSGroundPath.trans_bondDimension L.reverse M hDLM hLM').trans (hDLM.trans hDMT)
  have hJoin : HEq (LM.tensor 1) (T.tensor 0) :=
    (ExactMPSGroundPath.trans_tensor_one L.reverse M hDLM hLM').trans hMT
  have hReverse : HEq (L.reverse.tensor 0) (L.tensor 1) := by
    simp only [ExactMPSGroundPath.reverse, sub_zero]
    rfl
  exact ((ExactMPSGroundPath.trans_tensor_zero LM T hD hJoin).trans
    (ExactMPSGroundPath.trans_tensor_zero L.reverse M hDLM hLM')).trans hReverse

/-- The final tensor of the three-stage exact family is the
corresponding original endpoint tensor. Source context:
arXiv:1010.3732, Section II.F.2. -/
theorem ExactMPSGroundPath.reverseTransTrans_tensor_one
    {G : Type} [Group G] {d : ℕ}
    {U : G →* Matrix.unitaryGroup (Fin d) ℂ}
    {h₀ h₁ h₂ h₃ : MPOTensor.ChainOperator d 2}
    {P : SymmetricGappedInteractionPath U h₁ h₀}
    {R : SymmetricGappedInteractionPath U h₁ h₂}
    {S : SymmetricGappedInteractionPath U h₂ h₃}
    (L : ExactMPSGroundPath P) (M : ExactMPSGroundPath R) (T : ExactMPSGroundPath S)
    (hDLM : L.bondDimension = M.bondDimension)
    (hDMT : M.bondDimension = T.bondDimension)
    (hLM : HEq (L.tensor 0) (M.tensor 0)) (hMT : HEq (M.tensor 1) (T.tensor 0)) :
    HEq ((L.reverseTransTrans M T hDLM hDMT hLM hMT).tensor 1)
      (T.tensor 1) := by
  have hLM' : HEq (L.reverse.tensor 1) (M.tensor 0) := by
    simpa only [ExactMPSGroundPath.reverse, sub_self] using hLM
  let LM := L.reverse.trans M hDLM hLM'
  have hD : LM.bondDimension = T.bondDimension :=
    (ExactMPSGroundPath.trans_bondDimension L.reverse M hDLM hLM').trans (hDLM.trans hDMT)
  have hJoin : HEq (LM.tensor 1) (T.tensor 0) :=
    (ExactMPSGroundPath.trans_tensor_one L.reverse M hDLM hLM').trans hMT
  exact ExactMPSGroundPath.trans_tensor_one LM T hD hJoin

/-- The reversed left polar family, the canonical fixed-point family,
and the right polar family form an exact ground-state certificate for the
actual common physical interaction path. Their tensor junctions are literal
equalities. Source: arXiv:1010.3732, Sections II.C and II.F.2. -/
noncomputable def commonPhysicalInjectiveExactMPSGroundPath
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {ω : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω)
    (h₀ : ∀ g, (ρ₀.X g : Matrix (Fin D₀) (Fin D₀) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (h₁ : ∀ g, (ρ₁.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ)
    (U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ)
    (A₀ : MPSTensor d₀ D₀) (hA₀ : Kraus.IsInjective A₀)
    (A₁ : MPSTensor d₁ D₁) (hA₁ : Kraus.IsInjective A₁)
    (hCov₀ : ∀ g, rotatePhysical (U₀ g) A₀ =
      fun i => (sptGauge ρ₀ g : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (sptGauge ρ₀ g : Matrix (Fin D₀) (Fin D₀) ℂ)ᴴ)
    (hCov₁ : ∀ g, rotatePhysical (U₁ g) A₁ =
      fun i => (sptGauge ρ₁ g : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (sptGauge ρ₁ g : Matrix (Fin D₁) (Fin D₁) ℂ)ᴴ) :
    ExactMPSGroundPath (commonPhysicalInjectiveGappedPath
      ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₀ hA₀ A₁ hA₁ hCov₀ hCov₁) := by
  let L := commonPhysicalLeftPolarExactMPSGroundPath
    ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₀ hA₀ hCov₀
  let M := commonPhysicalCanonicalFixedPointExactMPSGroundPath
    ρ₀ ρ₁ (NeZero.pos D₀) (NeZero.pos D₁) h₀ h₁ U₀ U₁
  let R := commonPhysicalRightPolarExactMPSGroundPath
    ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₁ hA₁ hCov₁
  have hLM : HEq (L.tensor 0) (M.tensor 0) :=
    heq_of_eq ((commonPhysicalLeftPolarExactMPSGroundPath_tensor_zero
      ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₀ hA₀ hCov₀).trans
        (commonPhysicalCanonicalFixedPointExactMPSGroundPath_tensor_zero
          ρ₀ ρ₁ (NeZero.pos D₀) (NeZero.pos D₁) h₀ h₁ U₀ U₁).symm)
  have hMR : HEq (M.tensor 1) (R.tensor 0) :=
    heq_of_eq ((commonPhysicalCanonicalFixedPointExactMPSGroundPath_tensor_one
      ρ₀ ρ₁ (NeZero.pos D₀) (NeZero.pos D₁) h₀ h₁ U₀ U₁).trans
        (commonPhysicalRightPolarExactMPSGroundPath_tensor_zero
          ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₁ hA₁ hCov₁).symm)
  exact L.reverseTransTrans M R rfl rfl hLM hMR

/-- **Tensors with cohomologous virtual representations are related in a common physical space.**
Let `R` be a relation between two tensors on a common physical space that does not change under
nonzero rescalings and bond gauges. If `R` holds between the inclusions in the common physical space
of arXiv:1010.3732, Section II.F.2, of any two injective tensors whose virtual representations are
unitary and have the same factor system, then the relation in a common physical space holds between
any two injective tensors whose virtual representations are cohomologous.

The virtual representations are made unitary by a gauge, and their factor systems are made equal by
a rephasing. Source: arXiv:1010.3732, Section II.F.2, lines 886–929. -/
theorem relatedInCommonPhysicalSpace_of_isInjective_cohomologous
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {R : ∀ ⦃m : ℕ⦄, (G →* Matrix.unitaryGroup (Fin m) ℂ) →
      MPSTensor m D₀ → MPSTensor m D₁ → Prop}
    (U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ)
    (U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ)
    (hR : ∀ ⦃m : ℕ⦄ (U : G →* Matrix.unitaryGroup (Fin m) ℂ) ⦃A₀ B₀ : MPSTensor m D₀⦄
      ⦃A₁ B₁ : MPSTensor m D₁⦄ ⦃c₀ c₁ : ℂ⦄, c₀ ≠ 0 → c₁ ≠ 0 →
      GaugeEquiv (c₀ • A₀) B₀ → GaugeEquiv (c₁ • A₁) B₁ → R U B₀ B₁ → R U A₀ A₁)
    (hcommon : ∀ {ω : ScalarCocycle G} (ρ₀ : ProjectiveRepresentation (D := D₀) ω)
      (ρ₁ : ProjectiveRepresentation (D := D₁) ω)
      (h₀ : ∀ g, (ρ₀.X g : Matrix (Fin D₀) (Fin D₀) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
      (h₁ : ∀ g, (ρ₁.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
      (A₀ : MPSTensor d₀ D₀) (_ : Kraus.IsInjective A₀)
      (A₁ : MPSTensor d₁ D₁) (_ : Kraus.IsInjective A₁)
      (_ : ∀ g, rotatePhysical (U₀ g) A₀ =
        fun i ↦ (sptGauge ρ₀ g : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
          (sptGauge ρ₀ g : Matrix (Fin D₀) (Fin D₀) ℂ)ᴴ)
      (_ : ∀ g, rotatePhysical (U₁ g) A₁ =
        fun i ↦ (sptGauge ρ₁ g : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
          (sptGauge ρ₁ g : Matrix (Fin D₁) (Fin D₁) ℂ)ᴴ),
      R (commonSptPhysicalAction ρ₀ ρ₁ h₀ h₁ U₀ U₁)
        (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀)
        (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁))
    {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (A₀ : MPSTensor d₀ D₀) (hA₀ : Kraus.IsInjective A₀)
    (A₁ : MPSTensor d₁ D₁) (hA₁ : Kraus.IsInjective A₁)
    (hρ₀ : ∀ g i, twistedTensor A₀
      ((Matrix.unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      (ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ))
    (hρ₁ : ∀ g i, twistedTensor A₁
      ((Matrix.unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      (ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ))
    (hCoh : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D₁))) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D₀)))) :
    RelatedInCommonPhysicalSpace R A₀ A₁ U₀ U₁ := by
  obtain ⟨B₀, c₀, η₀, σ₀, hc₀, hGauge₀, hB₀, hClass₀, hσ₀, hCov₀⟩ :=
    exists_unitary_covariant_preparation_with_virtual_class A₀ hA₀ U₀ ρ₀ hρ₀
  obtain ⟨B₁, c₁, η₁, σ₁, hc₁, hGauge₁, hB₁, hClass₁, hσ₁, hCov₁⟩ :=
    exists_unitary_covariant_preparation_with_virtual_class A₁ hA₁ U₁ ρ₁ hρ₁
  obtain ⟨σ, φ, hσ, hX⟩ := TNLean.MPS.Symmetry.exists_unitary_rephase_of_unitary_cohomologous
    σ₀ σ₁ hσ₀ hσ₁ (hClass₁.trans (hCoh.trans hClass₀.symm))
  have hCovσ := rotatePhysical_covariance_of_circle_rephase σ₁ σ φ hX U₁ B₁ hCov₁
  refine RelatedInCommonPhysicalSpace.of_smul_gaugeEquiv hR ?_ hc₀ hc₁ hGauge₀ hGauge₁
  exact .of_oneSite (commonSptPhysicalAction σ₀ σ hσ₀ hσ U₀ U₁)
    (commonPhysicalEmbeddingLeft d₁ D₁ B₀) (commonPhysicalEmbeddingRight d₀ D₀ B₁)
    (commonPhysicalEmbeddingLeft_isometry d₁ D₁ hB₀)
    (commonPhysicalEmbeddingRight_isometry d₀ D₀ hB₁)
    (commonPhysicalEmbeddingLeft_conjTranspose_mul_right_eq_zero B₀ B₁)
    (fun g ↦ commonPhysicalEmbeddingLeft_intertwiner σ₀ σ hσ₀ hσ U₀ U₁ hB₀ g
      (physicalMatrix_mul_eq_sptKron_of_unitary_covariance B₀ (U₀ g) (sptGauge σ₀ g) (hσ₀ g⁻¹)
        (hCov₀ g)))
    (fun g ↦ commonPhysicalEmbeddingRight_intertwiner σ₀ σ hσ₀ hσ U₀ U₁ hB₁ g
      (physicalMatrix_mul_eq_sptKron_of_unitary_covariance B₁ (U₁ g) (sptGauge σ g) (hσ g⁻¹)
        (hCovσ g)))
    (hcommon σ₀ σ hσ₀ hσ B₀ hB₀ B₁ hB₁ hCov₀ hCovσ)

/-- The exact ground-state family along the common physical path has the lines of the two included
tensors at its ends. Source: arXiv:1010.3732, Section II.F.2. -/
theorem commonPhysicalInjectiveExactMPSGroundPath_samePositiveMpvRay
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {ω : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω)
    (h₀ : ∀ g, (ρ₀.X g : Matrix (Fin D₀) (Fin D₀) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (h₁ : ∀ g, (ρ₁.X g : Matrix (Fin D₁) (Fin D₁) ℂ) ∈ Matrix.unitaryGroup _ ℂ)
    (U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ)
    (U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ)
    (A₀ : MPSTensor d₀ D₀) (hA₀ : Kraus.IsInjective A₀)
    (A₁ : MPSTensor d₁ D₁) (hA₁ : Kraus.IsInjective A₁)
    (hCov₀ : ∀ g, rotatePhysical (U₀ g) A₀ =
      fun i => (sptGauge ρ₀ g : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (sptGauge ρ₀ g : Matrix (Fin D₀) (Fin D₀) ℂ)ᴴ)
    (hCov₁ : ∀ g, rotatePhysical (U₁ g) A₁ =
      fun i => (sptGauge ρ₁ g : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (sptGauge ρ₁ g : Matrix (Fin D₁) (Fin D₁) ℂ)ᴴ) :
    SamePositiveMpvRay ((commonPhysicalInjectiveExactMPSGroundPath
        ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₀ hA₀ A₁ hA₁ hCov₀ hCov₁).tensor 0)
      (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀) ∧
    SamePositiveMpvRay ((commonPhysicalInjectiveExactMPSGroundPath
        ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₀ hA₀ A₁ hA₁ hCov₀ hCov₁).tensor 1)
      (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁) := by
  let L := commonPhysicalLeftPolarExactMPSGroundPath
    ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₀ hA₀ hCov₀
  let M := commonPhysicalCanonicalFixedPointExactMPSGroundPath
    ρ₀ ρ₁ (NeZero.pos D₀) (NeZero.pos D₁) h₀ h₁ U₀ U₁
  let R := commonPhysicalRightPolarExactMPSGroundPath
    ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₁ hA₁ hCov₁
  have hLM : HEq (L.tensor 0) (M.tensor 0) :=
    heq_of_eq ((commonPhysicalLeftPolarExactMPSGroundPath_tensor_zero
      ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₀ hA₀ hCov₀).trans
        (commonPhysicalCanonicalFixedPointExactMPSGroundPath_tensor_zero
          ρ₀ ρ₁ (NeZero.pos D₀) (NeZero.pos D₁) h₀ h₁ U₀ U₁).symm)
  have hMR : HEq (M.tensor 1) (R.tensor 0) :=
    heq_of_eq ((commonPhysicalCanonicalFixedPointExactMPSGroundPath_tensor_one
      ρ₀ ρ₁ (NeZero.pos D₀) (NeZero.pos D₁) h₀ h₁ U₀ U₁).trans
        (commonPhysicalRightPolarExactMPSGroundPath_tensor_zero
          ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₁ hA₁ hCov₁).symm)
  let Q := commonPhysicalInjectiveExactMPSGroundPath
    ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₀ hA₀ A₁ hA₁ hCov₀ hCov₁
  constructor
  · change SamePositiveMpvRay (Q.tensor 0) _
    have hzero : Q.tensor 0 = L.tensor 1 :=
      eq_of_heq (ExactMPSGroundPath.reverseTransTrans_tensor_zero L M R
        rfl rfl hLM hMR)
    rw [hzero]
    exact commonPhysicalLeftPolarExactMPSGroundPath_samePositiveMpvRay_one
      ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₀ hA₀ hCov₀
  · change SamePositiveMpvRay (Q.tensor 1) _
    have hone : Q.tensor 1 = R.tensor 1 :=
      eq_of_heq (ExactMPSGroundPath.reverseTransTrans_tensor_one L M R
        rfl rfl hLM hMR)
    rw [hone]
    exact commonPhysicalRightPolarExactMPSGroundPath_samePositiveMpvRay_one
      ρ₀ ρ₁ h₀ h₁ U₀ U₁ A₁ hA₁ hCov₁

/-- One-site injective tensors with actual virtual implementations in the
same cohomology class belong to the same independent exact MPS gapped phase.
The virtual implementations need not be unitary: preparation, interpolation,
and gauge invariance supply the phase witnesses for the original tensors.
Source: arXiv:1010.3732, Sections II.C and II.F.2. -/
theorem isSameExactMPSGappedPhase_of_isInjective_cohomologous
    {G : Type} [Group G] {d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
    {ω₀ ω₁ : ScalarCocycle G}
    (ρ₀ : ProjectiveRepresentation (D := D₀) ω₀)
    (ρ₁ : ProjectiveRepresentation (D := D₁) ω₁)
    (U₀ : G →* Matrix.unitaryGroup (Fin d₀) ℂ)
    (U₁ : G →* Matrix.unitaryGroup (Fin d₁) ℂ)
    (A₀ : MPSTensor d₀ D₀) (hA₀ : Kraus.IsInjective A₀)
    (A₁ : MPSTensor d₁ D₁) (hA₁ : Kraus.IsInjective A₁)
    (hρ₀ : ∀ g i, twistedTensor A₀
      ((Matrix.unitaryGroup (Fin d₀) ℂ).subtype.comp U₀) g i =
      (ρ₀.X (g⁻¹) : Matrix (Fin D₀) (Fin D₀) ℂ) * A₀ i *
        (((ρ₀.X (g⁻¹))⁻¹ : GL (Fin D₀) ℂ) : Matrix (Fin D₀) (Fin D₀) ℂ))
    (hρ₁ : ∀ g i, twistedTensor A₁
      ((Matrix.unitaryGroup (Fin d₁) ℂ).subtype.comp U₁) g i =
      (ρ₁.X (g⁻¹) : Matrix (Fin D₁) (Fin D₁) ℂ) * A₁ i *
        (((ρ₁.X (g⁻¹))⁻¹ : GL (Fin D₁) ℂ) : Matrix (Fin D₁) (Fin D₁) ℂ))
    (hCoh : groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₁ (NeZero.pos D₁))) =
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep ρ₀ (NeZero.pos D₀)))) :
    IsSameExactMPSGappedPhase A₀ A₁ U₀ U₁ :=
  relatedInCommonPhysicalSpace_of_isInjective_cohomologous U₀ U₁
    (fun _ _ _ _ _ _ _ _ hc₀ hc₁ hB₀ hB₁ h ↦ by
      rw [parentInteraction_matrix_eq_of_smul_gaugeEquiv hc₀ hB₀,
        parentInteraction_matrix_eq_of_smul_gaugeEquiv hc₁ hB₁]
      obtain ⟨P, Q, hQ₀, hQ₁⟩ := h
      exact ⟨P, Q, hQ₀.trans (samePositiveMpvRay_of_smul_gaugeEquiv _ hc₀ hB₀).symm,
        hQ₁.trans (samePositiveMpvRay_of_smul_gaugeEquiv _ hc₁ hB₁).symm⟩)
    (fun ρ₀ ρ₁ h₀ h₁ B₀ hB₀ B₁ hB₁ hCov₀ hCov₁ ↦ ⟨_, _,
      commonPhysicalInjectiveExactMPSGroundPath_samePositiveMpvRay
        ρ₀ ρ₁ h₀ h₁ U₀ U₁ B₀ hB₀ B₁ hB₁ hCov₀ hCov₁⟩)
    ρ₀ ρ₁ A₀ hA₀ A₁ hA₁ hρ₀ hρ₁ hCoh

end MPSTensor
