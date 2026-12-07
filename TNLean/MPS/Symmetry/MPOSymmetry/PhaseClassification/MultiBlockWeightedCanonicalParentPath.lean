/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointEndpointUnitaryGaugeTransport
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointWeightedWeakHopfParent
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockUnconditionalPhaseClassification

/-!
# Weighted three-stage canonical parent path and endpoint gauge pullback on `JointMixedPhysical`

Lifts the weighted weak-Hopf completed parent-Hamiltonian theory of `WeightedJointMixedFusionData`
(`JointWeightedMixedPathGap`, `JointWeightedWeakHopfParent`) to a full fixed-`F` multi-block phase
witness `IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF` together with virtual-bond gauge and
coboundary pullback:

1. **Weighted endpoint embeddings (`multiBlockFusionEndpointEmbedding_weightedJointMixedMPO_left`,
   `multiBlockFusionEndpointEmbedding_weightedJointMixedMPO_right`):** because `jointPhysWeight w`
   equals `1` on the pure-endpoint sectors `00` and `11` and `jointMixedMPO` does not mix physical
   sectors, `weightedJointMixedMPO B w a` acts verbatim identically to `jointMixedMPO` on the
   embedded left and right endpoint blocks `rotatePhysical E_p (A_p ·)`, with verbatim unchanged
   fusion maps `mixedEndpointMPOFusionSynthesis`.
2. **Weighted three-stage canonical parent path (`weightedJointMixedCanonicalParentAttachmentPath`,
   `weightedJointMixedCanonicalParentAttachmentPath_toMultiBlockPointwise`):** combines the
   symmetry-generic left/right linear canonical-parent attachments of
   `MultiBlockMixedCanonicalParentPath` with the middle weighted parent interaction
   `weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁` (which agrees verbatim with
   `jointMixedEndpointParentInteraction W.A₀ W.A₁` at `γ = 0, 1`, has a uniform `[0, 1]` gap, and
   commutes periodically with every individual label `W.weightedMPO a`), then upgrades the path to
   a `MultiBlockFusionPointwiseNormalMPSGroundPath s` via periodic-adjoint unitalization.
3. **Weighted phase-equivalence theorem
   (`exists_multiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_weightedJointMixedFusionData`):**
   packages any `WeightedJointMixedFusionData` with bijective label duality `W.dual` and shared
   `F`-symbols into `IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F`.
4. **Virtual-bond gauge, coboundary pullback, and endpoint normalization
   (`satisfiesFusionSynthesisFMove_virtualBondGauge_coboundaryScale`,
   `IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF.of_virtualBondGauge_coboundaryScale`,
   `fusionGramMatrix_eq_one_of_isometric`, `IsBlockScalarPhysicalGram.reindexBlocks`,
   `exists_actionMultiplicity_pos_of_blockScalarGram`, `exists_unitNormalized_blockAction`):**
   pulls back fixed-`F` phase witnesses across endpoint virtual-bond conjugation and coboundary
   fusion rescaling while keeping the ambient path and original `F`-symbols verbatim unchanged,
   and derives automatic action-multiplicity positivity and unit-label normalization from
   block-scalar physical Gram and identity unit-channel hypotheses.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§2–3, §5 (`defphase`, lines 1240–1331,
1690–1777) and Appendix B (lines 2463–2466).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder MatrixOrder

namespace MPSTensor.MPOSymmetry

section WeightedCanonicalParentPath

open scoped Matrix.Norms.L2Operator

/-- Operator-norm bound `‖weightedJointMixedEndpointParentInteraction w A₀ A₁ γ‖ ≤ 1` for all
real `γ : ℝ`. Source: GLM23, `arXiv:2203.12563v3`, §5. -/
theorem weightedJointMixedEndpointParentInteraction_norm_le_one {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}
    (w : Fin s → ℝ) (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x))
    (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)) (γ : ℝ) :
    ‖weightedJointMixedEndpointParentInteraction w A₀ A₁ γ‖ ≤ 1 := by
  have hle : weightedJointMixedEndpointParentInteraction w A₀ A₁ γ ≤ 1 := by
    rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff]
    have hone : Matrix.toEuclideanLin
        (1 : MPOTensor.ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) = 1 := by
      ext v σ; simp
    rw [hone, toEuclideanLin_weightedJointMixedEndpointParentInteraction]
    change (1 - (1 - (blockInsertedBoundaryMap (weightedJointMixedEndpointBase w A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ)
      2).range.starProjection.toLinearMap)).IsPositive
    rw [sub_sub_cancel]
    exact (Submodule.isSymmetricProjection_starProjection _).isPositive
  have h1 : ‖(1 : MPOTensor.ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)‖ ≤ 1 := by
    by_cases hne : Nonempty (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
    · have : Nontrivial (MPOTensor.ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) :=
        ⟨1, 0, fun h ↦ by simpa using congrFun (congrFun h hne.some) hne.some⟩
      simp
    · have : Subsingleton (MPOTensor.ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) :=
        ⟨fun _ _ ↦ Matrix.ext fun i _ ↦ (hne ⟨i⟩).elim⟩
      rw [Subsingleton.elim (1 : _) 0, norm_zero]; exact zero_le_one
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
    (posSemidef_weightedJointMixedEndpointParentInteraction w A₀ A₁ γ).nonneg).trans h1

private theorem actTensor_weightedJointMixedMPO_left_eq {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ) (a : Fin r) (x : Fin s) :
    actTensor (weightedJointMixedMPO B w a)
        (rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (B.A₀ x)) =
      actTensor (jointMixedMPO (B.O₀ a) (B.O₁ a) (B.VA₀ a) (B.VA₁ a) (B.WA₀ a) (B.WA₁ a))
        (rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (B.A₀ x)) := by
  funext p; obtain ⟨p, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
  ext u v
  obtain ⟨⟨α, i⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨β, j⟩, rfl⟩ := finProdFinEquiv.surjective v
  obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
  obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
  rw [actTensor_apply_finProdFinEquiv, actTensor_apply_finProdFinEquiv]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective q
  simp only [weightedJointMixedMPO, jointWeightScale,
    rotatePhysical_jointMixedPhysicalEmbeddingLeft_eq, jointMixedEndpointLeftTensor,
    jointMixedMPO_equivFin, Matrix.smul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    smul_eq_mul]
  rcases p with p₀ | p₀ | p₀ | p₀ <;> rcases q with q₀ | q₀ | q₀ | q₀ <;>
    simp [jointMixedMPOLetter, jointPhysWeight]

private theorem actTensor_weightedJointMixedMPO_right_eq {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ) (a : Fin r) (x : Fin s) :
    actTensor (weightedJointMixedMPO B w a)
        (rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (B.A₁ x)) =
      actTensor (jointMixedMPO (B.O₀ a) (B.O₁ a) (B.VA₀ a) (B.VA₁ a) (B.WA₀ a) (B.WA₁ a))
        (rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (B.A₁ x)) := by
  funext p; obtain ⟨p, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
  ext u v
  obtain ⟨⟨α, i⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨β, j⟩, rfl⟩ := finProdFinEquiv.surjective v
  obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
  obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
  rw [actTensor_apply_finProdFinEquiv, actTensor_apply_finProdFinEquiv]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective q
  simp only [weightedJointMixedMPO, jointWeightScale,
    rotatePhysical_jointMixedPhysicalEmbeddingRight_eq_swap, jointMixedEndpointLeftTensor,
    jointMixedEndpointPhysicalSwap, jointMixedPhysicalSwap, Equiv.trans_apply,
    jointMixedMPO_equivFin, Matrix.smul_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    smul_eq_mul]
  rcases p with p₀ | p₀ | p₀ | p₀ <;> rcases q with q₀ | q₀ | q₀ | q₀ <;>
    simp [jointMixedMPOLetter, jointPhysWeight]

/-- Left `MultiBlockFusionEndpointEmbedding` of `(B.A₀, B.O₀, B.WF₀)` directly into
`weightedJointMixedMPO B w`. Because `jointPhysWeight w` equals `1` on the `00` sector and sectors
do not mix, the action and fusion restrictions agree verbatim with `jointMixedMPO`.
Source: GLM23, `arXiv:2203.12563v3`, §5, lines 1708–1726. -/
def multiBlockFusionEndpointEmbedding_weightedJointMixedMPO_left {r s d₀ d₁ : ℕ}
    {D₀ D₁ : Fin s → ℕ} (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ) :
    MultiBlockFusionEndpointEmbedding B.A₀ B.O₀ B.WF₀
      (weightedJointMixedMPO B w)
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (B.WF₀ a b c μ) (B.WF₁ a b c μ))
      (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) :=
  let emb := multiBlockFusionEndpointEmbedding_jointMixedMPO_left B.A₀ B.O₀ B.O₁
    B.WF₀ B.WF₁ B.VA₀ B.VA₁ B.WA₀ B.WA₁
  { isometry := emb.isometry
    proj := emb.proj
    incl := emb.incl
    retract := emb.retract
    act_restrict := fun a x p ↦ by
      rw [actTensor_weightedJointMixedMPO_left_eq B w a x]
      exact emb.act_restrict a x p
    fusion_restrict := emb.fusion_restrict }

/-- Right `MultiBlockFusionEndpointEmbedding` of `(B.A₁, B.O₁, B.WF₁)` directly into
`weightedJointMixedMPO B w`. Because `jointPhysWeight w` equals `1` on the `11` sector and sectors
do not mix, the action and fusion restrictions agree verbatim with `jointMixedMPO`.
Source: GLM23, `arXiv:2203.12563v3`, §5, lines 1708–1726. -/
def multiBlockFusionEndpointEmbedding_weightedJointMixedMPO_right {r s d₀ d₁ : ℕ}
    {D₀ D₁ : Fin s → ℕ} (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) (w : Fin s → ℝ) :
    MultiBlockFusionEndpointEmbedding B.A₁ B.O₁ B.WF₁
      (weightedJointMixedMPO B w)
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (B.WF₀ a b c μ) (B.WF₁ a b c μ))
      (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) :=
  let emb := multiBlockFusionEndpointEmbedding_jointMixedMPO_right B.A₁ B.O₀ B.O₁
    B.WF₀ B.WF₁ B.VA₀ B.VA₁ B.WA₀ B.WA₁
  { isometry := emb.isometry
    proj := emb.proj
    incl := emb.incl
    retract := emb.retract
    act_restrict := fun a x p ↦ by
      rw [actTensor_weightedJointMixedMPO_right_eq B w a x]
      exact emb.act_restrict a x p
    fusion_restrict := emb.fusion_restrict }

/-- **Weighted three-stage `FusionMPOSymmetricGappedPath` joining literal embedded canonical
two-site parents on `JointMixedPhysical`:** glues the reversed left canonical-parent attachment,
the weighted middle path `weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁`, and the
right canonical-parent attachment, commuting periodically with every label `W.weightedMPO a`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331, 1690–1777) and Appendix B. -/
def weightedJointMixedCanonicalParentAttachmentPath {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ}
    (hs : 0 < s) (W : WeightedJointMixedFusionData r s d₀ d₁ D₀ D₁) :
    FusionMPOSymmetricGappedPath W.weightedMPO
      (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁) (W.A₀ x))) 2))
      (LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (μ := fun _ ↦ 1)
        (fun x ↦ rotatePhysical (jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁) (W.A₁ x))) 2)) := by
  have hstar : ∀ a (X : Matrix (Fin (W.χ₀ a + W.χ₁ a)) (Fin (W.χ₀ a + W.χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (W.χ₀ b + W.χ₁ b)) (Fin (W.χ₀ b + W.χ₁ b)) ℂ,
        (mpoWithBoundary (W.weightedMPO a) X 2)ᴴ = mpoWithBoundary (W.weightedMPO b) Y 2 :=
    fun a X ↦ ⟨W.dual a, _, conjTranspose_mpoWithBoundary_weightedJointMixedMPO_of_gauge
      W.toJointMixedFusionBase W.hw a (W.dualGauge a) X 2⟩
  have hStageL := jointMixedEndpointAttachmentLeftPath W.weightedMPO hs W.A₀ W.A₁
    W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁
    (fun a _ hN ↦ by
      have h0 := W.hamiltonian_completedParent_commute_label (Set.left_mem_Icc.mpr zero_le_one) hN a
      rwa [W.completedParent_zero] at h0)
    (fun a _ hN ↦ by
      obtain ⟨VL, WL, hActL, -⟩ := (multiBlockFusionEndpointEmbedding_weightedJointMixedMPO_left
        W.toJointMixedFusionBase W.w).exists_exact_action_lMatrix_eq W.hA₀
      exact hamiltonian_parentInteraction_toTensorFromBlocks_commute_mpo_of_biorthogonal
        W.weightedMPO hstar _ VL WL hActL a hN)
  have hStageM : FusionMPOSymmetricGappedPath W.weightedMPO
      (jointMixedEndpointParentInteraction W.A₀ W.A₁ 0)
      (jointMixedEndpointParentInteraction W.A₀ W.A₁ 1) :=
    { interaction := weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁
      interaction_zero := weightedJointMixedEndpointParentInteraction_zero W.A₀ W.A₁ W.hw
      interaction_one := weightedJointMixedEndpointParentInteraction_one W.A₀ W.A₁ W.hw
      hermitian := fun γ _ ↦
        (posSemidef_weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ).isHermitian
      norm_le_one := fun γ _ ↦
        weightedJointMixedEndpointParentInteraction_norm_le_one W.w W.A₀ W.A₁ γ
      continuous := (continuous_weightedJointMixedEndpointParentInteraction W.A₀ W.A₁ W.hw
        W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁).continuousOn
      gap := by
        obtain ⟨δM, hδM, hGapM⟩ := W.exists_uniform_completedParent_gap
        refine ⟨δM, hδM, fun γ hγ N hN ↦ ⟨0, ?_⟩⟩
        have : NeZero N := ⟨by omega⟩
        have h := hGapM ⟨γ, hγ⟩ N hN
        rwa [W.completedParent_eq hγ] at h
      symmetric := fun γ hγ a N hN ↦ by
        have h := W.hamiltonian_completedParent_commute_label hγ hN a
        rwa [W.completedParent_eq hγ] at h }
  have hStageR := jointMixedEndpointAttachmentRightPath W.weightedMPO hs W.A₀ W.A₁
    W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁
    (fun a _ hN ↦ by
      have h1 := W.hamiltonian_completedParent_commute_label
        (Set.right_mem_Icc.mpr zero_le_one) hN a
      rwa [W.completedParent_one] at h1)
    (fun a _ hN ↦ by
      obtain ⟨VR, WR, hActR, -⟩ := (multiBlockFusionEndpointEmbedding_weightedJointMixedMPO_right
        W.toJointMixedFusionBase W.w).exists_exact_action_lMatrix_eq W.hA₁
      exact hamiltonian_parentInteraction_toTensorFromBlocks_commute_mpo_of_biorthogonal
        W.weightedMPO hstar _ VR WR hActR a hN)
  exact hStageL.reverse.trans (hStageM.trans hStageR)

/-- **Pointwise unital-normal multi-block realization of
`weightedJointMixedCanonicalParentAttachmentPath`:** assuming `Function.Bijective W.dual`, realizes
the weighted three-stage canonical parent path as a
`MultiBlockFusionPointwiseNormalMPSGroundPath s` of bond-dimension bound
`max 1 (Finset.univ.sup fun x ↦ D₀ x + D₁ x)`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331, 1690–1777) and Appendix B. -/
def weightedJointMixedCanonicalParentAttachmentPath_toMultiBlockPointwise {r s d₀ d₁ : ℕ}
    {D₀ D₁ : Fin s → ℕ} (hs : 0 < s) (W : WeightedJointMixedFusionData r s d₀ d₁ D₀ D₁)
    (hdual : Function.Bijective W.dual) :
    MultiBlockFusionPointwiseNormalMPSGroundPath s
      (weightedJointMixedCanonicalParentAttachmentPath hs W) := by
  have hAdjJ : ∀ a (N : ℕ), 2 ≤ N → (mpo (W.weightedMPO a) N)ᴴ = mpo (W.weightedMPO (W.dual a)) N :=
    fun a N _ ↦ by
      have h1 := conjTranspose_mpoWithBoundary_weightedJointMixedMPO_of_gauge
        W.toJointMixedFusionBase W.hw a (W.dualGauge a) 1 N
      have hHG : mixedEndpointBondGauge (W.dualGauge a).H₀ (W.dualGauge a).H₁ (W.dualGauge a).c⁻¹ *
            mixedEndpointBondGauge (W.dualGauge a).G₀ (W.dualGauge a).G₁ (W.dualGauge a).c = 1 := by
        simpa only [inv_inv] using mixedEndpointBondGauge_mul (W.dualGauge a).H₀ (W.dualGauge a).H₁
          (W.dualGauge a).G₀ (W.dualGauge a).G₁ (inv_ne_zero (W.dualGauge a).hc)
          (W.dualGauge a).hHG₀ (W.dualGauge a).hHG₁
      have h1map : (1 : Matrix (Fin (W.χ₀ a + W.χ₁ a)) (Fin (W.χ₀ a + W.χ₁ a)) ℂ).map
          (starRingEnd ℂ) = 1 := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      simpa only [WeightedJointMixedFusionData.weightedMPO, mpoWithBoundary_one, h1map,
        Matrix.mul_one, hHG] using h1
  have hDualM : ∀ a x y, 0 < W.M a x y → 0 < W.M (W.dual a) y x := fun a x y hm ↦ by
    rwa [dual_mult_eq_of_transpose_mul_smul_one W.dual hdual
      (fun b u v ↦ (W.dualGauge b).M₀ u v) (fun b u v ↦ (W.dualGauge b).N₁ u v)
      (fun b u v ↦ ((W.w v / W.w u : ℝ) : ℂ) * ((W.dualGauge b).c)⁻¹)
      (fun b u v ↦ mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (div_pos (W.hw v) (W.hw u)).ne')
        (inv_ne_zero (W.dualGauge b).hc))
      (fun b u v ↦ (W.dualGauge b).hMN₀₁ u v) a y x]
  refine jointMixedThreeStageAttachmentPath_toMultiBlockPointwise hs _ W.A₀ W.A₁ W.hSpan₀ W.hSpan₁
    W.hD₀ W.hD₁ W.dual hAdjJ hDualM
    (let ⟨VL, WL, hL, _⟩ := (multiBlockFusionEndpointEmbedding_weightedJointMixedMPO_left
      W.toJointMixedFusionBase W.w).exists_exact_action_lMatrix_eq W.hA₀; ⟨VL, WL, hL⟩)
    (let ⟨VR, WR, hR, _⟩ := (multiBlockFusionEndpointEmbedding_weightedJointMixedMPO_right
      W.toJointMixedFusionBase W.w).exists_exact_action_lMatrix_eq W.hA₁; ⟨VR, WR, hR⟩)
    fun γ _ ↦ ?_
  unfold weightedJointMixedCanonicalParentAttachmentPath
  dsimp only
  rcases FusionMPOSymmetricGappedPath.trans_mem _ _ γ with ⟨t, ht, heq⟩ | ⟨u, _, heq⟩
  · exact Or.inl ⟨1 - t, Set.Icc.one_sub_mem ht, heq⟩
  · rw [heq]
    rcases FusionMPOSymmetricGappedPath.trans_mem _ _ u with ⟨t, ht, heq'⟩ | ⟨t, ht, heq'⟩
    · rw [heq']
      by_cases ht0 : t = 0
      · subst ht0
        exact Or.inl ⟨0, Set.left_mem_Icc.mpr zero_le_one, by
          dsimp only
          rw [weightedJointMixedEndpointParentInteraction_zero W.A₀ W.A₁ W.hw]
          simp [jointMixedEndpointAttachment]⟩
      · by_cases ht1 : t = 1
        · subst ht1
          exact Or.inr (Or.inl ⟨0, Set.left_mem_Icc.mpr zero_le_one, by
            dsimp only
            rw [weightedJointMixedEndpointParentInteraction_one W.A₀ W.A₁ W.hw]
            simp [jointMixedEndpointAttachment]⟩)
        · have hIoo : t ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
          refine Or.inr (Or.inr ⟨weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ t,
            fun a x y μ ↦ blockMixedMPOAnalysis (W.VA₀ a x y μ) (W.VA₁ a x y μ),
            fun a x y μ ↦ blockMixedMPOSynthesis (W.WA₀ a x y μ) (W.WA₁ a x y μ),
            wordTupleSpanTop_weightedJointMixedEndpointInterpolation W.A₀ W.A₁ W.hw
              W.hSpan₀ W.hSpan₁ hIoo,
            isMultiBlockGroundSpace_of_posSemidef_ker hs
              (posSemidef_weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ t)
              (fun N hN ↦
                ker_hamiltonian_translationInvariant_weightedJointMixedEndpointParentInteraction
                  W.A₀ W.A₁ W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁ ⟨t, ht⟩ hN)
              (fun N hN ↦ by
                have : NeZero N := ⟨by omega⟩
                rw [ker_hamiltonian_translationInvariant_weightedJointMixedEndpointParentInteraction
                  W.A₀ W.A₁ W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁ ⟨t, ht⟩ hN,
                  LinearMap.finrank_range_of_inj
                    (blockPeriodicMpvMapES_weightedJointMixedEndpointInterpolation_injective
                      W.A₀ W.A₁ W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁ ⟨t, ht⟩ (by omega)),
                  finrank_euclideanSpace_fin]),
            fun a x ↦ isBiorthogonalDecomposition_weightedJointMixedMPO_action
              W.toJointMixedFusionBase W.hw a x t⟩)
    · exact Or.inr (Or.inl ⟨t, ht, heq'⟩)

/-- **Weighted phase-equivalence theorem from `WeightedJointMixedFusionData`:** any
`WeightedJointMixedFusionData W` with `0 < s`, bijective label duality `W.dual`, and shared
`F`-symbols `F : FusionFSymbols W.N` yields
`IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F W.A₀ W.A₁ W.O₀ W.O₁ W.WF₀ W.WF₁` directly
via `W.weightedMPO` and `weightedJointMixedCanonicalParentAttachmentPath`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331, 1690–1777) and Appendix B. -/
theorem exists_multiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_weightedJointMixedFusionData
    {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} (hs : 0 < s)
    (W : WeightedJointMixedFusionData r s d₀ d₁ D₀ D₁)
    (hdual : Function.Bijective W.dual) {F : FusionFSymbols W.N}
    (hFmove₀ : SatisfiesFusionSynthesisFMove W.WF₀ F)
    (hFmove₁ : SatisfiesFusionSynthesisFMove W.WF₁ F) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F W.A₀ W.A₁ W.O₀ W.O₁ W.WF₀ W.WF₁ :=
  ⟨jointMixedPhysicalDim d₀ d₁ D₀ D₁, fun a ↦ W.χ₀ a + W.χ₁ a,
    fun a ↦ Nat.add_pos_left (W.hDim₀ a) (W.χ₁ a),
    W.weightedMPO,
    fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (W.VF₀ a b c μ) (W.VF₁ a b c μ),
    fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (W.WF₀ a b c μ) (W.WF₁ a b c μ),
    fun a b ↦ W.weightedMPO_fusion a b,
    satisfiesFusionSynthesisFMove_mixedEndpointMPOFusionSynthesis hFmove₀ hFmove₁,
    jointMixedPhysicalEmbeddingLeft d₀ d₁ D₀ D₁,
    jointMixedPhysicalEmbeddingRight d₀ d₁ D₀ D₁,
    ⟨multiBlockFusionEndpointEmbedding_weightedJointMixedMPO_left W.toJointMixedFusionBase W.w⟩,
    ⟨multiBlockFusionEndpointEmbedding_weightedJointMixedMPO_right W.toJointMixedFusionBase W.w⟩,
    weightedJointMixedCanonicalParentAttachmentPath hs W,
    ⟨weightedJointMixedCanonicalParentAttachmentPath_toMultiBlockPointwise hs W hdual⟩⟩

end WeightedCanonicalParentPath

section GaugeAndCoboundaryPullback

private theorem stackedBondMap_one_one {m n : ℕ} :
    stackedBondMap (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext p q; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
  by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂ <;>
    simp [stackedBondMap, Matrix.one_apply, h1, h2]

private theorem stackedBondMap_apply_fp {D₁ E₁ D₂ E₂ : ℕ} (A : Matrix (Fin D₁) (Fin E₁) ℂ)
    (B : Matrix (Fin D₂) (Fin E₂) ℂ) (u₁ : Fin D₁) (u₂ : Fin D₂) (v₁ : Fin E₁) (v₂ : Fin E₂) :
    stackedBondMap A B (finProdFinEquiv (u₁, u₂)) (finProdFinEquiv (v₁, v₂)) =
      A u₁ v₁ * B u₂ v₂ := by
  simp [stackedBondMap]

/-- Virtual-bond conjugation combined with coboundary rescaling `(β a * β b * (β c)⁻¹) • WF'`
preserves `SatisfiesFusionSynthesisFMove WF F` for the original `F`-symbols verbatim.
Source: GLM23, `arXiv:2203.12563v3`, §§2–3. -/
theorem satisfiesFusionSynthesisFMove_virtualBondGauge_coboundaryScale {r : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf}
    {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hFmove : SatisfiesFusionSynthesisFMove WF F)
    (X : ∀ a, GL (Fin (χ a)) ℂ) (β : Fin r → ℂ) (hβ : ∀ a, β a ≠ 0) :
    SatisfiesFusionSynthesisFMove
      (fun a b c μ ↦ (β a * β b * (β c)⁻¹) • virtualBondGaugeFusionSynthesis X WF a b c μ) F := by
  have hVG : SatisfiesFusionSynthesisFMove (virtualBondGaugeFusionSynthesis X WF) F := by
    intro a b c e f μ ν xa xb xc z
    let L (g : ∀ a' b' c', Fin (Nf a' b' c') → Matrix (Fin (χ a' * χ b')) (Fin (χ c')) ℂ) :=
      stackedBondMap (1 : Matrix (Fin (χ a)) (Fin (χ a)) ℂ) (g b c f μ) * g a f e ν
    let R (g : ∀ a' b' c', Fin (Nf a' b' c') → Matrix (Fin (χ a' * χ b')) (Fin (χ c')) ℂ)
        (v : Fin r) (η : Fin (Nf a b v)) (χ' : Fin (Nf v c e)) :=
      stackedBondMap (g a b v η) (1 : Matrix (Fin (χ c)) (Fin (χ c)) ℂ) * g v c e χ'
    have hvgEq (a' b' c' μ') :
        virtualBondGaugeFusionSynthesis X WF a' b' c' μ' =
          stackedBondMap (X a')⁻¹.val (X b')⁻¹.val * WF a' b' c' μ' * (X c').val := rfl
    have hL_eq : L (virtualBondGaugeFusionSynthesis X WF) =
        stackedBondMap (X a)⁻¹.val (stackedBondMap (X b)⁻¹.val (X c)⁻¹.val) * L WF * (X e).val := by
      let Ia : Matrix (Fin (χ a)) (Fin (χ a)) ℂ := 1
      let If : Matrix (Fin (χ f)) (Fin (χ f)) ℂ := 1
      let Ibc : Matrix (Fin (χ b * χ c)) (Fin (χ b * χ c)) ℂ := 1
      have h1 : stackedBondMap Ia (stackedBondMap (X b)⁻¹.val (X c)⁻¹.val * WF b c f μ *
            (X f).val) =
          stackedBondMap Ia (stackedBondMap (X b)⁻¹.val (X c)⁻¹.val) * stackedBondMap Ia
            (WF b c f μ) * stackedBondMap Ia (X f).val := by
        rw [stackedBondMap_mul, stackedBondMap_mul, Matrix.mul_one, Matrix.mul_one]
      have h2 : stackedBondMap Ia (X f).val * stackedBondMap (X a)⁻¹.val (X f)⁻¹.val =
          stackedBondMap (X a)⁻¹.val If := by rw [stackedBondMap_mul, Matrix.one_mul, (X f).mul_inv]
      have h3 : stackedBondMap Ia (WF b c f μ) * stackedBondMap (X a)⁻¹.val If =
          stackedBondMap (X a)⁻¹.val Ibc * stackedBondMap Ia (WF b c f μ) := by
        rw [stackedBondMap_mul, stackedBondMap_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one,
          Matrix.one_mul]
      have h4 : stackedBondMap Ia (stackedBondMap (X b)⁻¹.val (X c)⁻¹.val) *
            stackedBondMap (X a)⁻¹.val Ibc =
          stackedBondMap (X a)⁻¹.val (stackedBondMap (X b)⁻¹.val (X c)⁻¹.val) := by
        rw [stackedBondMap_mul, Matrix.one_mul, Matrix.mul_one]
      simp only [L, hvgEq]; rw [h1]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (stackedBondMap Ia (X f).val), h2,
        ← Matrix.mul_assoc (stackedBondMap Ia (WF b c f μ)), h3,
        ← Matrix.mul_assoc (stackedBondMap Ia (stackedBondMap (X b)⁻¹.val (X c)⁻¹.val)),
        ← Matrix.mul_assoc (stackedBondMap Ia (stackedBondMap (X b)⁻¹.val (X c)⁻¹.val)), h4]
      simp only [Matrix.mul_assoc]; rfl
    have hR_eq (v : Fin r) (η : Fin (Nf a b v)) (χ' : Fin (Nf v c e)) :
        R (virtualBondGaugeFusionSynthesis X WF) v η χ' =
          stackedBondMap (stackedBondMap (X a)⁻¹.val (X b)⁻¹.val) (X c)⁻¹.val *
            R WF v η χ' * (X e).val := by
      let Ic : Matrix (Fin (χ c)) (Fin (χ c)) ℂ := 1
      let Iv : Matrix (Fin (χ v)) (Fin (χ v)) ℂ := 1
      let Iab : Matrix (Fin (χ a * χ b)) (Fin (χ a * χ b)) ℂ := 1
      have h1 : stackedBondMap (stackedBondMap (X a)⁻¹.val (X b)⁻¹.val * WF a b v η * (X v).val)
            Ic =
          stackedBondMap (stackedBondMap (X a)⁻¹.val (X b)⁻¹.val) Ic * stackedBondMap (WF a b v η)
            Ic * stackedBondMap (X v).val Ic := by
        rw [stackedBondMap_mul, stackedBondMap_mul, Matrix.mul_one, Matrix.mul_one]
      have h2 : stackedBondMap (X v).val Ic * stackedBondMap (X v)⁻¹.val (X c)⁻¹.val =
          stackedBondMap Iv (X c)⁻¹.val := by rw [stackedBondMap_mul, (X v).mul_inv, Matrix.one_mul]
      have h3 : stackedBondMap (WF a b v η) Ic * stackedBondMap Iv (X c)⁻¹.val =
          stackedBondMap Iab (X c)⁻¹.val * stackedBondMap (WF a b v η) Ic := by
        rw [stackedBondMap_mul, stackedBondMap_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
          Matrix.mul_one]
      have h4 : stackedBondMap (stackedBondMap (X a)⁻¹.val (X b)⁻¹.val) Ic *
            stackedBondMap Iab (X c)⁻¹.val =
          stackedBondMap (stackedBondMap (X a)⁻¹.val (X b)⁻¹.val) (X c)⁻¹.val := by
        rw [stackedBondMap_mul, Matrix.mul_one, Matrix.one_mul]
      simp only [R, hvgEq]; rw [h1]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (stackedBondMap (X v).val Ic), h2,
        ← Matrix.mul_assoc (stackedBondMap (WF a b v η) Ic), h3,
        ← Matrix.mul_assoc (stackedBondMap (stackedBondMap (X a)⁻¹.val (X b)⁻¹.val) Ic),
        ← Matrix.mul_assoc (stackedBondMap (stackedBondMap (X a)⁻¹.val (X b)⁻¹.val) Ic), h4]
      simp only [Matrix.mul_assoc]; rfl
    have hL_ent (g) (u : Fin (χ a)) (v : Fin (χ b)) (w : Fin (χ c)) (z' : Fin (χ e)) :
        L g (finProdFinEquiv (u, finProdFinEquiv (v, w))) z' =
          ∑ y : Fin (χ f), g b c f μ (finProdFinEquiv (v, w)) y *
            g a f e ν (finProdFinEquiv (u, y)) z' := by
      simp only [L]
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
        Finset.sum_eq_single u (fun u' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [stackedBondMap_apply_fp, Ne.symm hne]) (by simp)]
      simp [stackedBondMap_apply_fp]
    have hR_ent (g) (v' : Fin r) (η : Fin (Nf a b v')) (χ' : Fin (Nf v' c e))
        (u : Fin (χ a)) (v : Fin (χ b)) (w : Fin (χ c)) (z' : Fin (χ e)) :
        R g v' η χ' (finProdFinEquiv (finProdFinEquiv (u, v), w)) z' =
          ∑ y : Fin (χ v'), g a b v' η (finProdFinEquiv (u, v)) y *
            g v' c e χ' (finProdFinEquiv (y, w)) z' := by
      simp only [R]
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_eq_single w (fun w' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [stackedBondMap_apply_fp, Ne.symm hne]) (by simp)]
      simp [stackedBondMap_apply_fp]
    have hExp (M : Matrix (Fin (χ a * (χ b * χ c))) (Fin (χ e)) ℂ) :
        (stackedBondMap (X a)⁻¹.val (stackedBondMap (X b)⁻¹.val (X c)⁻¹.val) * M * (X e).val)
          (finProdFinEquiv (xa, finProdFinEquiv (xb, xc))) z =
        ∑ z' : Fin (χ e), ∑ xa' : Fin (χ a), ∑ xb' : Fin (χ b), ∑ xc' : Fin (χ c),
          ((X a)⁻¹.val xa xa' * (X b)⁻¹.val xb xb' * (X c)⁻¹.val xc xc') *
            M (finProdFinEquiv (xa', finProdFinEquiv (xb', xc'))) z' * (X e).val z' z := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun z' _ ↦ ?_
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xa' _ ↦ ?_
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xb' _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun xc' _ ↦ ?_
      simp only [stackedBondMap_apply_fp]; ring
    have hExpR (M : Matrix (Fin (χ a * χ b * χ c)) (Fin (χ e)) ℂ) :
        (stackedBondMap (stackedBondMap (X a)⁻¹.val (X b)⁻¹.val) (X c)⁻¹.val * M * (X e).val)
          (finProdFinEquiv (finProdFinEquiv (xa, xb), xc)) z =
        ∑ z' : Fin (χ e), ∑ xa' : Fin (χ a), ∑ xb' : Fin (χ b), ∑ xc' : Fin (χ c),
          ((X a)⁻¹.val xa xa' * (X b)⁻¹.val xb xb' * (X c)⁻¹.val xc xc') *
            M (finProdFinEquiv (finProdFinEquiv (xa', xb'), xc')) z' * (X e).val z' z := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun z' _ ↦ ?_
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
        ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun xa' _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun xb' _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun xc' _ ↦ ?_
      simp only [stackedBondMap_apply_fp]
    rw [← hL_ent, hL_eq, hExp]
    simp_rw [← hR_ent, hR_eq, hExpR, Finset.sum_mul]
    have hFsum (g : (v : Fin r) → Fin (Nf a b v) → Fin (Nf v c e) →
        Fin (χ e) → Fin (χ a) → Fin (χ b) → Fin (χ c) → ℂ) :
        (∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
          ∑ z', ∑ xa', ∑ xb', ∑ xc', g v η χ' z' xa' xb' xc') =
        ∑ z', ∑ xa', ∑ xb', ∑ xc', ∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
          g v η χ' z' xa' xb' xc' := by
      let Q := (v : Fin r) × Fin (Nf a b v) × Fin (Nf v c e)
      have hq (k : Q → ℂ) :
          (∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e), k ⟨v, η, χ'⟩) =
            ∑ q : Q, k q := by
        rw [Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun v _ ↦
          (Fintype.sum_prod_type (fun p : Fin (Nf a b v) × Fin (Nf v c e) ↦ k ⟨v, p⟩)).symm
      rw [hq (fun q ↦ ∑ z', ∑ xa', ∑ xb', ∑ xc', g q.1 q.2.1 q.2.2 z' xa' xb' xc')]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xa' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xb' _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun xc' _ ↦ (hq _).symm
    rw [hFsum (fun v η χ' z' xa' xb' xc' ↦
      (((X a)⁻¹.val xa xa' * (X b)⁻¹.val xb xb' * (X c)⁻¹.val xc xc') *
        R WF v η χ' (finProdFinEquiv (finProdFinEquiv (xa', xb'), xc')) z' * (X e).val z' z) *
        F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩)]
    refine Finset.sum_congr rfl fun z' _ ↦ Finset.sum_congr rfl fun xa' _ ↦
      Finset.sum_congr rfl fun xb' _ ↦ Finset.sum_congr rfl fun xc' _ ↦ ?_
    have hpt := hFmove a b c e f μ ν xa' xb' xc' z'
    rw [← hL_ent] at hpt; simp_rw [← hR_ent] at hpt
    rw [← hpt, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun χ' _ ↦ by ring
  intro a b c e f μ ν xa xb xc z
  have h1 := congrArg ((β a * β b * β c * (β e)⁻¹) * ·) (hVG a b c e f μ ν xa xb xc z)
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum] at h1 ⊢
  refine (Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun η _ ↦
    Finset.sum_congr rfl fun χ' _ ↦ ?_).trans (h1.trans (Finset.sum_congr rfl fun y _ ↦ ?_))
  · rw [Finset.sum_mul, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hsc : (β a * β b * (β v)⁻¹) * (β v * β c * (β e)⁻¹) = β a * β b * β c * (β e)⁻¹ := by
      field_simp [hβ v]
    rw [← hsc]; ring
  · have hsc : (β b * β c * (β f)⁻¹) * (β a * β f * (β e)⁻¹) = β a * β b * β c * (β e)⁻¹ := by
      field_simp [hβ f]
    rw [← hsc]; ring

private def multiBlockFusionEndpointEmbedding_of_virtualBondGauge_coboundaryScale
    {r s d₀ d : ℕ} {D₀ : Fin s → ℕ} {χ₀ χ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {E : Matrix (Fin d) (Fin d₀) ℂ} (X : ∀ a, GL (Fin (χ₀ a)) ℂ)
    (β : Fin r → ℂ) (hβ : ∀ a, β a ≠ 0)
    (emb : MultiBlockFusionEndpointEmbedding A₀ (fun a ↦ virtualBondGaugeMPO (X a) (O₀ a))
      (fun a b c μ ↦ (β a * β b * (β c)⁻¹) • virtualBondGaugeFusionSynthesis X WF₀ a b c μ)
      O WF E) :
    MultiBlockFusionEndpointEmbedding A₀ O₀ WF₀ O WF E where
  isometry := emb.isometry
  proj a := (β a)⁻¹ • ((X a).val * emb.proj a)
  incl a := β a • (emb.incl a * (X a)⁻¹.val)
  retract a := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (hβ a), one_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (emb.proj a), emb.retract a, Matrix.one_mul,
      (X a).mul_inv]
  act_restrict a x i := by
    have hact (j : Fin d₀) :
        actTensor (virtualBondGaugeMPO (X a) (O₀ a)) (A₀ x) j =
          kronId (X a)⁻¹.val (D₀ x) * actTensor (O₀ a) (A₀ x) j * kronId (X a).val (D₀ x) := by
      ext u v; obtain ⟨⟨α, k⟩, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨⟨γ, l⟩, rfl⟩ := finProdFinEquiv.surjective v
      symm
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [kronId, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply,
        Matrix.one_apply]
      rw [Finset.sum_congr rfl fun y₁ _ ↦
        Finset.sum_eq_single l (fun l' _ hne ↦ by simp [hne]) (by simp)]
      simp only [↓reduceIte, mul_one, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
        Fintype.sum_prod_type, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Equiv.symm_apply_apply, Matrix.one_apply]
      rw [Finset.sum_congr rfl fun y₁ _ ↦ congrArg (· * (X a).val y₁ γ) (Finset.sum_congr rfl
        fun x₁ _ ↦ Finset.sum_eq_single k (fun k' _ hne ↦ by simp [Ne.symm hne]) (by simp))]
      simp only [↓reduceIte, mul_one, actTensor_apply_finProdFinEquiv, virtualBondGaugeMPO,
        Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      calc (∑ y₁ : Fin (χ₀ a), ∑ x₁ : Fin (χ₀ a), ∑ m : Fin d₀,
              (X a)⁻¹.val α x₁ * (O₀ a (j, m) x₁ y₁ * A₀ x m k l) * (X a).val y₁ γ)
          = ∑ y₁ : Fin (χ₀ a), ∑ m : Fin d₀, ∑ x₁ : Fin (χ₀ a),
              (X a)⁻¹.val α x₁ * (O₀ a (j, m) x₁ y₁ * A₀ x m k l) * (X a).val y₁ γ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : Fin d₀, ∑ y₁ : Fin (χ₀ a), ∑ x₁ : Fin (χ₀ a),
              (X a)⁻¹.val α x₁ * (O₀ a (j, m) x₁ y₁ * A₀ x m k l) * (X a).val y₁ γ :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrot : rotatePhysical E (actTensor (virtualBondGaugeMPO (X a) (O₀ a)) (A₀ x)) i =
        kronId (X a)⁻¹.val (D₀ x) * rotatePhysical E (actTensor (O₀ a) (A₀ x)) i *
          kronId (X a).val (D₀ x) := by
      simp only [rotatePhysical_apply, hact, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul]
    have hki (c : ℂ) {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
        kronId (c • M) (D₀ x) = c • kronId M (D₀ x) := by
      ext u v; simp [kronId, mul_assoc]
    have hkm {m n p : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (N : Matrix (Fin n) (Fin p) ℂ) :
        kronId (M * N) (D₀ x) = kronId M (D₀ x) * kronId N (D₀ x) := by
      ext u v; obtain ⟨⟨α, k⟩, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨⟨γ, l⟩, rfl⟩ := finProdFinEquiv.surjective v
      rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [kronId, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.symm_apply_apply,
        Matrix.one_apply, Matrix.mul_apply]
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte, mul_one]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [Ne.symm hne]) (by simp)]; simp
      · simp only [hkl, ↓reduceIte, mul_zero]
        exact (Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun k' _ ↦ by
          by_cases h1 : k = k'; · subst h1; simp [hkl]
          · simp [h1]).symm
    rw [emb.act_restrict a x i, hrot, hki, hki, hkm, hkm, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (hβ a), one_smul]
    simp only [Matrix.mul_assoc]
  fusion_restrict a b c μ := by
    have hst : stackedBondMap ((β a)⁻¹ • ((X a).val * emb.proj a))
          ((β b)⁻¹ • ((X b).val * emb.proj b)) =
        ((β a)⁻¹ * (β b)⁻¹) • (stackedBondMap (X a).val (X b).val *
          stackedBondMap (emb.proj a) (emb.proj b)) := by
      rw [stackedBondMap_mul]
      ext u v; obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective u
      obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective v
      simp only [Matrix.smul_apply, stackedBondMap_apply_fp, smul_eq_mul]; ring
    have hvgEq : virtualBondGaugeFusionSynthesis X WF₀ a b c μ =
        stackedBondMap (X a)⁻¹.val (X b)⁻¹.val * WF₀ a b c μ * (X c).val := rfl
    have hmid : stackedBondMap (X a).val (X b).val * stackedBondMap (emb.proj a) (emb.proj b) *
          (WF a b c μ * (emb.incl c * (X c)⁻¹.val)) =
        stackedBondMap (X a).val (X b).val *
          (stackedBondMap (emb.proj a) (emb.proj b) * WF a b c μ * emb.incl c) * (X c)⁻¹.val := by
      simp only [Matrix.mul_assoc]
    rw [hst, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
      hmid, emb.fusion_restrict a b c μ, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      show (β a)⁻¹ * (β b)⁻¹ * β c * (β a * β b * (β c)⁻¹) = 1 by
        field_simp [hβ a, hβ b, hβ c], one_smul, hvgEq,
      ← Matrix.mul_assoc (stackedBondMap (X a).val (X b).val),
      ← Matrix.mul_assoc (stackedBondMap (X a).val (X b).val), stackedBondMap_mul,
      (X a).mul_inv, (X b).mul_inv, stackedBondMap_one_one, Matrix.one_mul, Matrix.mul_assoc,
      (X c).mul_inv, Matrix.mul_one]

/-- Pulling back `IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF` across endpoint virtual-bond
conjugations `X₀, X₁` and coboundary fusion rescalings `β₀, β₁` leaves the ambient path unchanged.
Source: GLM23, `arXiv:2203.12563v3`, §5. -/
theorem IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF.of_virtualBondGauge_coboundaryScale
    {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {F : FusionFSymbols Nf}
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    (X₀ : ∀ a, GL (Fin (χ₀ a)) ℂ) (X₁ : ∀ a, GL (Fin (χ₁ a)) ℂ)
    (β₀ β₁ : Fin r → ℂ) (hβ₀ : ∀ a, β₀ a ≠ 0) (hβ₁ : ∀ a, β₁ a ≠ 0)
    (h : IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁
      (fun a ↦ virtualBondGaugeMPO (X₀ a) (O₀ a)) (fun a ↦ virtualBondGaugeMPO (X₁ a) (O₁ a))
      (fun a b c μ ↦ (β₀ a * β₀ b * (β₀ c)⁻¹) • virtualBondGaugeFusionSynthesis X₀ WF₀ a b c μ)
      (fun a b c μ ↦ (β₁ a * β₁ b * (β₁ c)⁻¹) • virtualBondGaugeFusionSynthesis X₁ WF₁ a b c μ)) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ := by
  rcases h with ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, hQ⟩
  exact ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁,
    ⟨multiBlockFusionEndpointEmbedding_of_virtualBondGauge_coboundaryScale X₀ β₀ hβ₀ emb₀⟩,
    ⟨multiBlockFusionEndpointEmbedding_of_virtualBondGauge_coboundaryScale X₁ β₁ hβ₁ emb₁⟩,
    P, hQ⟩

/-- Isometric fusion maps (`VF = WFᴴ`) automatically have identity fusion Gram matrix
`fusionGramMatrix WF a b c = 1`. Source: GLM23, `arXiv:2203.12563v3`, §5. -/
theorem fusionGramMatrix_eq_one_of_isometric {d r : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    (hχ : ∀ a, 0 < χ a)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (hIso : ∀ a b c μ, VF a b c μ = (WF a b c μ)ᴴ) (a b c : Fin r) :
    fusionGramMatrix WF a b c = 1 := by
  ext μ ν
  rw [fusionGramMatrix, Matrix.one_apply, ← hIso a b c μ]
  by_cases hμν : μ = ν
  · subst hμν
    rw [(hF a b).retract ⟨c, μ⟩, Matrix.trace_one, Fintype.card_fin,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hχ c).ne')]; simp
  · rw [(hF a b).orthogonal ⟨c, μ⟩ ⟨c, ν⟩ (by simp [hμν]), Matrix.trace_zero, mul_zero]; simp [hμν]

/-- Block reindexing `σ : Equiv.Perm (Fin s)` preserves `IsBlockScalarPhysicalGram`.
Source: GLM23, `arXiv:2203.12563v3`, §5. -/
theorem IsBlockScalarPhysicalGram.reindexBlocks {d s : ℕ} {D : Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ)
    (σ : Equiv.Perm (Fin s)) :
    IsBlockScalarPhysicalGram (fun x ↦ A (σ x)) (fun x ↦ γ (σ x)) :=
  ⟨fun x ↦ hGram.1 (σ x), fun x y a b u v ↦ by
    by_cases hxy : x = y
    · subst hxy; simpa using hGram.2 (σ x) (σ x) a b u v
    · have hne : σ x ≠ σ y := fun h ↦ hxy (σ.injective h)
      simpa [hxy, hne] using hGram.2 (σ x) (σ y) a b u v⟩

/-- Positive-dimension column-unitary exact action under `IsBlockScalarPhysicalGram` and `0 < s`
automatically has a positive multiplicity `0 < M a x y` for every label `a : Fin r`.
Source: GLM23, `arXiv:2203.12563v3`, §5. -/
theorem exists_actionMultiplicity_pos_of_blockScalarGram {d r s : ℕ} {D : Fin s → ℕ} {χ : Fin r → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} (hs : 0 < s) (hD : ∀ x, 0 < D x) (hχ : ∀ a, 0 < χ a)
    {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ)
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2)) (a : Fin r) :
    ∃ x y, 0 < M a x y := by
  let x₀ : Fin s := ⟨0, hs⟩
  have hcomp := (actionGram_and_complete_of_blockScalarGram hD hGram (hO_col a) (hA a)).2.2.2.2.2 x₀
  by_contra hnone; push Not at hnone
  have hzero : (∑ y : Fin s, ∑ μ : Fin (M a x₀ y), WA a x₀ y μ * VA a x₀ y μ) = 0 :=
    Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun μ _ ↦
      absurd μ.isLt (by have := hnone x₀ y; omega)
  have h01 := hzero.symm.trans hcomp
  have hp : 0 < χ a * D x₀ := Nat.mul_pos (hχ a) (hD x₀)
  simpa using congrFun (congrFun h01 ⟨0, hp⟩) ⟨0, hp⟩

/-- **Automatic unit-channel multiplicity and action normalization:** for any one-site spanning
multi-block family `A` and exact action of `O` with `χ e = 1` and `O e (i, j) = δ_{ij} 1`, the
unit-channel multiplicity table satisfies `M e x y = if x = y then 1 else 0` and there exists an
action-multiplicity gauge `G` putting `(VA e, WA e)` in canonical identity form while preserving
`actionLMatrix` up to gauge equivalence. Source: GLM23, `arXiv:2203.12563v3`, §5. -/
theorem exists_unitNormalized_blockAction {d r s : ℕ} {D : Fin s → ℕ} {χ : Fin r → ℕ}
    {M : Fin r → Fin s → Fin s → ℕ} (hD : ∀ x, 0 < D x)
    {A : ∀ x : Fin s, MPSTensor d (D x)} (hSpan : WordTupleSpanTop A 1)
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {e : Fin r} (hχ_unit : χ e = 1)
    (hO_unit : ∀ i j : Fin d, O e (i, j) = if i = j then 1 else 0)
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2)) :
    (∀ x y : Fin s, M e x y = if x = y then 1 else 0) ∧
    ∃ G : ∀ a x y, GL (Fin (M a x y)) ℂ,
      (∀ x μ r' k α, blockMultGaugeAnalysis G VA e x x μ r' (finProdFinEquiv (α, k)) =
        if r' = k then 1 else 0) ∧
      (∀ x μ α k r', blockMultGaugeSynthesis G WA e x x μ (finProdFinEquiv (α, k)) r' =
        if k = r' then 1 else 0) := by
  let Ie (x : Fin s) : Matrix (Fin (D x)) (Fin (χ e * D x)) ℂ :=
    fun r' p ↦ if r' = (finProdFinEquiv.symm p).2 then 1 else 0
  let Je (x : Fin s) : Matrix (Fin (χ e * D x)) (Fin (D x)) ℂ :=
    fun p r' ↦ if (finProdFinEquiv.symm p).2 = r' then 1 else 0
  have hα0 : ∀ α : Fin (χ e), α = ⟨0, by omega⟩ := fun α ↦ Fin.ext (by omega)
  have hIJ (x : Fin s) : Ie x * Je x = 1 := by
    ext r' k; rw [Matrix.mul_apply, Matrix.one_apply, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (χ e))
        (fun α _ hne ↦ absurd (hα0 α) hne) (by simp)]; simp [Ie, Je]
  have hJI (x : Fin s) : Je x * Ie x = 1 := by
    ext p q; obtain ⟨⟨α, k⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨β, l⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp [Je, Ie, show α = β from (hα0 α).trans (hα0 β).symm]
  have hActUnit (x : Fin s) (i : Fin d) : actTensor (O e) (A x) i = Je x * A x i * Ie x := by
    ext p q; obtain ⟨⟨α, k⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨β, l⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [actTensor_apply_finProdFinEquiv, Finset.sum_eq_single i
      (fun j _ hij ↦ by simp [hO_unit i j, hij.symm]) (by simp), Matrix.mul_apply,
      Finset.sum_eq_single l (fun m _ hml ↦ by simp [Ie, hml]) (by simp),
      Matrix.mul_apply, Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Je, hmk.symm]) (by simp)]
    simp [hO_unit i i, show α = β from (hα0 α).trans (hα0 β).symm, Je, Ie]
  have hInter (x y : Fin s) (μ : Fin (M e x y)) (i : Fin d) :
      A y i * (VA e x y μ * Je x) = (VA e x y μ * Je x) * A x i := by
    have hmul := congrArg (VA e x y μ * ·) ((hA e x).letter i)
    rw [hActUnit x i, Matrix.mul_sum, Finset.sum_eq_single (⟨y, μ⟩ : (z : Fin s) × Fin (M e x z))
      (fun q _ hq ↦ by
        simp only [← Matrix.mul_assoc, (hA e x).orthogonal ⟨y, μ⟩ q hq.symm, Matrix.zero_mul])
      (by simp)] at hmul
    simp only [← Matrix.mul_assoc, (hA e x).retract ⟨y, μ⟩, Matrix.one_mul] at hmul
    simpa only [Matrix.mul_assoc, hIJ x, Matrix.mul_one] using (congrArg (· * Je x) hmul).symm
  have hOff (x y : Fin s) (hyx : y ≠ x) : M e x y = 0 := by
    by_contra hne; let μ : Fin (M e x y) := ⟨0, Nat.pos_of_ne_zero hne⟩
    have hV0 : VA e x y μ = 0 := by
      simpa only [Matrix.mul_assoc, hJI x, Matrix.mul_one, Matrix.zero_mul] using
        congrArg (· * Ie x) (rectangularIntertwiner_eq_zero_of_wordTupleSpanTop hSpan y x hyx _
          (hInter x y μ))
    have h10 : (1 : Matrix (Fin (D y)) (Fin (D y)) ℂ) = 0 := by
      rw [← (hA e x).retract ⟨y, μ⟩, hV0, Matrix.zero_mul]
    simpa using congrFun (congrFun h10 ⟨0, hD y⟩) ⟨0, hD y⟩
  have hDiagPos (x : Fin s) : 0 < M e x x := by
    by_contra h0
    have hM0 (y : Fin s) : M e x y = 0 := by
      by_cases hyx : y = x
      · subst hyx; exact Nat.eq_zero_of_not_pos h0
      · exact hOff x y hyx
    have hA0 (i : Fin d) : A x i = 0 := by
      have hl := (hA e x).letter i
      have hsum0 : (∑ q : (y : Fin s) × Fin (M e x y),
          WA e x q.1 q.2 * A q.1 i * VA e x q.1 q.2) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ absurd q.2.isLt (by have := hM0 q.1; omega)
      rw [hActUnit x i, hsum0] at hl
      simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (Ie x) (Je x), hIJ x, Matrix.one_mul,
        Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] using
        congrArg (fun Z ↦ Ie x * Z * Je x) hl
    have h10 : (1 : Matrix (Fin (D x)) (Fin (D x)) ℂ) = 0 := (Submodule.mem_bot ℂ).mp
      (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; simp [hA0 i])
        ((hSpan.isInjective_one x) ▸ Submodule.mem_top))
    simpa using congrFun (congrFun h10 ⟨0, hD x⟩) ⟨0, hD x⟩
  have hM_unit : ∀ x y : Fin s, M e x y = if x = y then 1 else 0 := fun x y ↦ by
    have h := multiBlock_unit_mult_eq_one_and_offdiag_zero hD hχ_unit (fun z ↦ ⟨0, hDiagPos z⟩)
      (hA e) x
    by_cases hxy : x = y
    · subst hxy; simpa using h.1
    · simpa [hxy] using h.2 y (Ne.symm hxy)
  have hScalar (x : Fin s) (μ : Fin (M e x x)) :
      ∃ z : ℂ, z ≠ 0 ∧ VA e x x μ = z • Ie x ∧ WA e x x μ = z⁻¹ • Je x := by
    let S : Matrix (Fin (D x)) (Fin (D x)) ℂ := VA e x x μ * Je x
    have hCommAll (Z : Matrix (Fin (D x)) (Fin (D x)) ℂ) : Z * S = S * Z := by
      have hZ : Z ∈ Submodule.span ℂ (Set.range (A x)) :=
        (hSpan.isInjective_one x) ▸ Submodule.mem_top
      induction hZ using Submodule.span_induction with
      | mem _ hi => obtain ⟨i, rfl⟩ := hi; exact hInter x x μ i
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [Matrix.add_mul, Matrix.mul_add, h₁, h₂]
      | smul c _ _ h₁ => rw [Matrix.smul_mul, Matrix.mul_smul, h₁]
    let u₀ : Fin (D x) := ⟨0, hD x⟩; let z : ℂ := S u₀ u₀
    have hSz : S = z • 1 := Matrix.ext fun u v ↦ by
      by_cases huv : u = v
      · subst huv
        have h1 := congrFun (congrFun (hCommAll (Matrix.single u₀ u (1 : ℂ))) u₀) u
        rw [Matrix.mul_apply, Matrix.mul_apply,
          Finset.sum_eq_single u (fun k _ hne ↦ by simp [Ne.symm hne]) (by simp),
          Finset.sum_eq_single u₀ (fun k _ hne ↦ by simp [Ne.symm hne]) (by simp)] at h1
        simpa [z] using h1
      · have h3 := congrFun (congrFun (hCommAll (Matrix.single u u (1 : ℂ))) u) v
        rw [Matrix.mul_apply, Matrix.mul_apply,
          Finset.sum_eq_single u (fun k _ hne ↦ by simp [Ne.symm hne]) (by simp),
          Finset.sum_eq_zero fun k _ ↦ by simp [huv]] at h3
        simpa [huv] using h3
    have hVeq : VA e x x μ = z • Ie x := by
      simpa only [S, Matrix.mul_assoc, hJI x, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul] using
        congrArg (· * Ie x) hSz
    have hmul : z • (Ie x * WA e x x μ) = 1 := by
      have h1 := (hA e x).retract ⟨x, μ⟩; rwa [hVeq, Matrix.smul_mul] at h1
    have hz : z ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hmul; simpa using congrFun (congrFun hmul u₀) u₀
    have hIW : Ie x * WA e x x μ = z⁻¹ • 1 := by
      have h1 := congrArg (z⁻¹ • ·) hmul; rwa [smul_smul, inv_mul_cancel₀ hz, one_smul] at h1
    exact ⟨z, hz, hVeq, by
      simpa only [← Matrix.mul_assoc, hJI x, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] using
        congrArg (Je x * ·) hIW⟩
  choose z hz hVz hWz using fun x ↦ hScalar x ⟨0, hDiagPos x⟩
  let G : ∀ a x y, GL (Fin (M a x y)) ℂ := fun a x y ↦ if a = e then
      Units.mk ((z x)⁻¹ • 1) (z x • 1) (by simp [smul_smul, mul_inv_cancel₀ (hz x)])
        (by simp [smul_smul, inv_mul_cancel₀ (hz x)]) else 1
  refine ⟨hM_unit, G, fun x μ r' k α ↦ ?_, fun x μ α k r' ↦ ?_⟩
  · have hμ : μ = ⟨0, hDiagPos x⟩ := Fin.ext (by have := hM_unit x x; simp at this; omega)
    subst hμ; rw [show blockMultGaugeAnalysis G VA e x x ⟨0, hDiagPos x⟩ =
      (z x)⁻¹ • VA e x x ⟨0, hDiagPos x⟩ by simp [blockMultGaugeAnalysis, G, Matrix.one_apply],
      hVz x, smul_smul, inv_mul_cancel₀ (hz x), one_smul]; simp [Ie]
  · have hμ : μ = ⟨0, hDiagPos x⟩ := Fin.ext (by have := hM_unit x x; simp at this; omega)
    subst hμ; rw [show blockMultGaugeSynthesis G WA e x x ⟨0, hDiagPos x⟩ =
      z x • WA e x x ⟨0, hDiagPos x⟩ by simp [blockMultGaugeSynthesis, G, Matrix.one_apply],
      hWz x, smul_smul, mul_inv_cancel₀ (hz x), one_smul]; simp [Je]

end GaugeAndCoboundaryPullback

end MPSTensor.MPOSymmetry
