/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwisePhaseInvariance
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockFusionEndpointEmbedding
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MPOSymmetricGappedPath
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.GroupMPOEndpointEmbedding
public import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import TNLean.MPS.FundamentalTheorem.InjectivePhase
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.InjectivePhaseClassification

/-!
# General fusion-category pointwise exact-MPS phase classification and embeddings

Packages varying-bond, non-differentiable, non-continuous-tensor pointwise-normal exact-MPS
phase invariance (`FusionPointwisePhaseInvariance`) together with fusion-compatible isometric
endpoint embeddings (`MultiBlockFusionEndpointEmbedding` at `s = 1`) and the arbitrary-alphabet
three-stage canonical parent path (`arbitraryPhysicalMixedCanonicalParentPath`) for general finite
fusion-category MPO symmetries with arbitrary fusion multiplicities `Nf a b c : ℕ` and arbitrary
single-block action multiplicities `m a : ℕ`:

1. **General fusion endpoint embeddings:** single-block embeddings are instances of
   `MultiBlockFusionEndpointEmbedding` at `s = 1`.
   `MultiBlockFusionEndpointEmbedding.exists_exact_singleBlock_action_lMatrix_eq` transports exact
   biorthogonal action decompositions and preserves `singleBlockActionLMatrix` verbatim (with no
   injectivity needed). `fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_left` and
   `fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_right` construct the left and right
   embeddings into `arbitraryPhysicalMixedMPO`.
2. **Constructive pointwise-normal fusion ground path:**
   `arbitraryPhysicalMixedCanonicalParentPath_toFusionPointwise` upgrades the three-stage canonical
   parent path of `arbitraryPhysicalMixedCanonicalParentPath` (for arbitrary `Nf` and arbitrary `m`
   under union adjoint closure) to a `FusionPointwiseNormalMPSGroundPath` of bond bound
   `D₀ + D₁`.
3. **Fixed-`F` pointwise exact-MPS phase equivalence:**
   `IsSameFusionMPOPointwiseExactMPSPhaseWithF` relates two fusion-symmetric endpoints through a
   common ambient fusing MPO family satisfying the `F`-move, single-block
   `MultiBlockFusionEndpointEmbedding`s, and a `FusionPointwiseNormalMPSGroundPath` between the
   embedded canonical two-site parents.
   `isSameFusionMPOPointwiseExactMPSPhaseWithF_of_scalarGram` constructs it from
   `ActionLMatrixGaugeEquiv` for multiplicity one. The converse, for every fusion ring, is
   `IsSameFusionMPOPointwiseExactMPSPhaseWithF.actionLMatrixGaugeEquiv_of_isFusionRing` in
   `FusionHopfCointegral`.

**Scope restriction (interior exact MPS ground lines and scalar physical Gram):** The phase
relation asks for pointwise bounded-bond normal MPS ground lines with exact single-block action
decompositions along `[0, 1]`. Sufficiency assumes multiplicity one, scalar physical Gram, and
periodic-adjoint normal endpoint MPOs. Non-scalar physical Gram and beyond-MPS gapped paths remain
open; see `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331,
1551–1692); Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, §II.F.2.
-/

@[expose] public section

noncomputable section

open ManyBody MPOTensor MPSTensor MPTensor
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace MPSTensor.MPOSymmetry

/-! ### Fusion-compatible isometric embeddings for general fusion symmetries -/

/-- **Single-block transport of exact action decompositions and `singleBlockActionLMatrix` along a
`MultiBlockFusionEndpointEmbedding`:** any exact biorthogonal single-block action decomposition of
`O₀` on `A₀` induces one of `O` on `rotatePhysical E A₀` with the exact same
`singleBlockActionLMatrix` verbatim.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase` and lines 1632–1685). -/
theorem MultiBlockFusionEndpointEmbedding.exists_exact_singleBlock_action_lMatrix_eq
    {r d₀ D₀ d : ℕ} {χ₀ χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {A₀ : MPSTensor d₀ D₀} {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {E : Matrix (Fin d) (Fin d₀) ℂ}
    (emb : MultiBlockFusionEndpointEmbedding (fun _ : Fin 1 ↦ A₀) O₀ WF₀ O WF E)
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a)) :
    ∃ (VA' : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ a * D₀)) ℂ)
      (WA' : ∀ a, Fin (m a) → Matrix (Fin (χ a * D₀)) (Fin D₀) ℂ),
      (∀ a, IsBiorthogonalDecomposition (actTensor (O a) (rotatePhysical E A₀))
        (fun _ : Fin (m a) ↦ rotatePhysical E A₀) (VA' a) (WA' a)) ∧
      singleBlockActionLMatrix WF VA' WA' = singleBlockActionLMatrix WF₀ VA₀ WA₀ := by
  have hAct0 : ∀ a (_ : Fin 1), IsBiorthogonalDecomposition (actTensor (O₀ a) A₀)
      (fun _ : (y : Fin 1) × Fin (m a) ↦ A₀)
      (fun q ↦ VA₀ a q.snd) (fun q ↦ WA₀ a q.snd) := fun a _ ↦
    ⟨fun q ↦ (hAct₀ a).retract q.snd,
     fun q₁ q₂ hq ↦ (hAct₀ a).orthogonal q₁.snd q₂.snd fun h2 ↦ hq (by
       cases q₁; cases q₂; exact Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h2)),
     fun p ↦ by rw [(hAct₀ a).letter p, Fintype.sum_sigma, Fin.sum_univ_one]⟩
  obtain ⟨VA', WA', hAct', hL'⟩ := emb.exists_exact_action_lMatrix_eq
    (M := fun a _ _ ↦ m a) (VA₀ := fun a _ _ ↦ VA₀ a) (WA₀ := fun a _ _ ↦ WA₀ a) hAct0
  refine ⟨fun a ↦ VA' a 0 0, fun a ↦ WA' a 0 0, fun a ↦
    ⟨fun i ↦ (hAct' a 0).retract ⟨0, i⟩,
     fun i j hij ↦ (hAct' a 0).orthogonal ⟨0, i⟩ ⟨0, j⟩ fun h ↦ hij (by simpa using h),
     fun p ↦ by rw [(hAct' a 0).letter p, Fintype.sum_sigma, Fin.sum_univ_one]⟩, ?_⟩
  funext a b
  have hVA : (fun c (_ _ : Fin 1) ↦ VA' c 0 0) = VA' :=
    funext fun _ ↦ funext fun x ↦ funext fun y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y]
  have hWA : (fun c (_ _ : Fin 1) ↦ WA' c 0 0) = WA' :=
    funext fun _ ↦ funext fun x ↦ funext fun y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y]
  simp only [singleBlockActionLMatrix, hVA, hWA]
  exact congrFun (congrFun (congrFun (congrFun hL' a) b) 0) 0

/-! ### Left and right fusion embeddings into `arbitraryPhysicalMixedMPO` -/

section MixedFusionEmbeddings

variable {r d₀ d₁ D₀ D₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
  (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
  (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
  (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
  (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
  (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)

/-- Left single-block `MultiBlockFusionEndpointEmbedding` of `(A₀, O₀, WF₀)` into
`arbitraryPhysicalMixedMPO` for arbitrary fusion multiplicities `Nf` and action multiplicities `m`.
Source: GLM23, `arXiv:2203.12563v3`, §5, lines 1600–1685. -/
def fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_left (hInj₀ : Kraus.IsInjective A₀)
    (hA₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a)) :
    MultiBlockFusionEndpointEmbedding (fun _ : Fin 1 ↦ A₀) O₀ WF₀
      (fun a ↦ arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a)
        (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ))
      (commonPhysicalEmbeddingLeft d₁ D₁ A₀) where
  isometry := commonPhysicalEmbeddingLeft_isometry d₁ D₁ hInj₀
  proj a := (Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀ a) (χ₁ a)))ᴴ
  incl a := Matrix.coordinateInclusion (Fin.castAddEmb (n := χ₀ a) (χ₁ a))
  retract _ := Matrix.coordinateInclusion_isometry _
  act_restrict a _ i := changeBasis_act_restrict
    (commonFixedPointInclusion_isometry ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)
    (rotatePhysical_mixedEndpointLeftTensor_polarPosTensor d₁ D₁ hInj₀)
    (mixedEndpointMPO_act_left (isBiorthogonalDecomposition_polarSupportMPO (hA₀ a)))
    (hA₀ a).letter i
  fusion_restrict _ _ _ _ := mb_mixedFusionSynthesis_restrict_left _ _

/-- Right single-block `MultiBlockFusionEndpointEmbedding` of `(A₁, O₁, WF₁)` into
`arbitraryPhysicalMixedMPO` for arbitrary fusion multiplicities `Nf` and action multiplicities `m`.
Source: GLM23, `arXiv:2203.12563v3`, §5, lines 1600–1685. -/
def fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_right (hInj₁ : Kraus.IsInjective A₁)
    (hA₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a)) :
    MultiBlockFusionEndpointEmbedding (fun _ : Fin 1 ↦ A₁) O₁ WF₁
      (fun a ↦ arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a)
        (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ))
      (commonPhysicalEmbeddingRight d₀ D₀ A₁) where
  isometry := commonPhysicalEmbeddingRight_isometry d₀ D₀ hInj₁
  proj a := (Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁ a) (χ₀ a)))ᴴ
  incl a := Matrix.coordinateInclusion (Fin.natAddEmb (m := χ₁ a) (χ₀ a))
  retract _ := Matrix.coordinateInclusion_isometry _
  act_restrict a _ i := changeBasis_act_restrict
    (commonFixedPointInclusion_isometry ((D₀ + D₁) * (D₀ + D₁)) d₀ d₁)
    (rotatePhysical_mixedEndpointRightTensor_polarPosTensor d₀ D₀ hInj₁)
    (mixedEndpointMPO_act_right (isBiorthogonalDecomposition_polarSupportMPO (hA₁ a)))
    (hA₁ a).letter i
  fusion_restrict _ _ _ _ := mb_mixedFusionSynthesis_restrict_right _ _

end MixedFusionEmbeddings

/-! ### Constructive pointwise-normal exact-MPS ground path for general fusion symmetries -/

/-- **The three-stage canonical parent path furnishes a `FusionPointwiseNormalMPSGroundPath`**
for arbitrary finite fusion categories and arbitrary action multiplicities `m : Fin r → ℕ`, with
uniform bond-dimension bound `D₀ + D₁`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331 and 1582–1692). -/
def arbitraryPhysicalMixedCanonicalParentPath_toFusionPointwise
    {r d₀ d₁ D₀ D₁ : ℕ} {χ₀ χ₁ m : Fin r → ℕ} [NeZero D₀] [NeZero D₁]
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (T₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (T₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (V₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (V₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (W₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (W₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (h₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (T₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (V₀ a) (W₀ a))
    (h₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (T₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (V₁ a) (W₁ a))
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a)
            (W₀ a) (W₁ a)) X 2)ᴴ =
          mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (T₀ b) (T₁ b)
            (V₀ b) (V₁ b) (W₀ b) (W₁ b)) Y 2) :
    FusionPointwiseNormalMPSGroundPath
      ((arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ T₀ T₁
        V₀ V₁ W₀ W₁ hInj₀ hInj₁ h₀ h₁ hstar).toMPOSymmetricGappedPath) where
  bondDimension := D₀ + D₁
  bondDimension_pos := Nat.add_pos_left (NeZero.pos D₀) D₁
  normal_ground_line γ _ := by
    have hInjL : Kraus.IsInjective
        (rotatePhysical (commonPhysicalEmbeddingLeft d₁ D₁ A₀) A₀) :=
      isInjective_kraus_isometry A₀ _
        (commonPhysicalEmbeddingLeft_isometry d₁ D₁ hInj₀) hInj₀
    have hInjR : Kraus.IsInjective
        (rotatePhysical (commonPhysicalEmbeddingRight d₀ D₀ A₁) A₁) :=
      isInjective_kraus_isometry A₁ _
        (commonPhysicalEmbeddingRight_isometry d₀ D₀ hInj₁) hInj₁
    let WFz₀ : ∀ a b c, Fin 0 → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ :=
      fun _ _ _ μ ↦ μ.elim0
    let WFz₁ : ∀ a b c, Fin 0 → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ :=
      fun _ _ _ μ ↦ μ.elim0
    obtain ⟨VL, WL, hActL, -⟩ :=
      (fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_left A₀ A₁ T₀ T₁ WFz₀ WFz₁
        V₀ V₁ W₀ W₁ hInj₀ h₀).exists_exact_singleBlock_action_lMatrix_eq h₀
    obtain ⟨VR, WR, hActR, -⟩ :=
      (fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_right A₀ A₁ T₀ T₁ WFz₀ WFz₁
        V₀ V₁ W₀ W₁ hInj₁ h₁).exists_exact_singleBlock_action_lMatrix_eq h₁
    let Omix := fun a ↦
      arbitraryPhysicalMixedMPO A₀ A₁ (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a)
    have hAttach : ∀ (right : Bool) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
        ∃ D, 0 < D ∧ D ≤ D₀ + D₁ ∧
          ∃ (A : MPSTensor ((((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁) D)
            (m' : Fin r → ℕ)
            (VA : ∀ a, Fin (m' a) → Matrix (Fin D) (Fin ((χ₀ a + χ₁ a) * D)) ℂ)
            (WA : ∀ a, Fin (m' a) → Matrix (Fin ((χ₀ a + χ₁ a) * D)) (Fin D) ℂ),
            Kraus.IsNormal A ∧
            IsUniqueGroundLine (arbitraryPhysicalEndpointAttachment A₀ A₁ right t) A ∧
            (∀ a, IsBiorthogonalDecomposition (actTensor (Omix a) A)
              (fun _ : Fin (m' a) ↦ A) (VA a) (WA a)) := fun right t ht ↦ by
      cases right
      · exact ⟨D₀, NeZero.pos D₀, Nat.le_add_right D₀ D₁, _, m, VL, WL, hInjL.isNormal,
          IsUniqueGroundLine.of_posSemidef
            (arbitraryPhysicalEndpointAttachment_posSemidef A₀ A₁ hInj₀ hInj₁ false ht.1) _
            (fun N hN ↦ by
              simpa only [Bool.false_eq_true, ↓reduceIte] using
                arbitraryPhysicalEndpointAttachment_groundSpace_eq_span_mpv
                  A₀ A₁ hInj₀ hInj₁ false ht.1 hN)
            (fun N hN ↦ arbitraryPhysicalEndpointAttachment_groundSpace_finrank
              A₀ A₁ hInj₀ hInj₁ false ht.1 hN),
          hActL⟩
      · exact ⟨D₁, NeZero.pos D₁, Nat.le_add_left D₁ D₀, _, m, VR, WR, hInjR.isNormal,
          IsUniqueGroundLine.of_posSemidef
            (arbitraryPhysicalEndpointAttachment_posSemidef A₀ A₁ hInj₀ hInj₁ true ht.1) _
            (fun N hN ↦ by
              simpa only [↓reduceIte] using
                arbitraryPhysicalEndpointAttachment_groundSpace_eq_span_mpv
                  A₀ A₁ hInj₀ hInj₁ true ht.1 hN)
            (fun N hN ↦ arbitraryPhysicalEndpointAttachment_groundSpace_finrank
              A₀ A₁ hInj₀ hInj₁ true ht.1 hN),
          hActR⟩
    dsimp only [MPOSymmetricGappedInteractionPath.toMPOSymmetricGappedPath,
      arbitraryPhysicalMixedCanonicalParentPath]
    rcases MPOSymmetricGappedInteractionPath.trans_mem _ _ γ with ⟨u, _, heq⟩ | ⟨t, ht, heq⟩
    · rw [heq]; rcases MPOSymmetricGappedInteractionPath.trans_mem _ _ u with
        ⟨t, ht, heq'⟩ | ⟨t, ht, heq'⟩
      · rw [heq']; exact hAttach false (Set.Icc.one_sub_mem ht)
      · rw [heq']
        by_cases ht0 : t = 0
        · subst ht0; simpa only [arbitraryPhysicalEndpointAttachment_zero, Bool.false_eq_true,
            ↓reduceIte] using hAttach false (Set.left_mem_Icc.mpr zero_le_one)
        · by_cases ht1 : t = 1
          · subst ht1; simpa only [arbitraryPhysicalEndpointAttachment_zero, ↓reduceIte]
              using hAttach true (Set.left_mem_Icc.mpr zero_le_one)
          · exact ⟨D₀ + D₁, Nat.add_pos_left (NeZero.pos D₀) D₁, le_rfl,
              arbitraryPhysicalMixedInterpolation A₀ A₁ t, m,
              fun a μ ↦ mixedEndpointMPOAnalysis (V₀ a μ) (V₁ a μ),
              fun a μ ↦ mixedEndpointMPOSynthesis (W₀ a μ) (W₁ a μ),
              (isInjective_arbitraryPhysicalMixedInterpolation A₀ A₁ hInj₀ hInj₁
                ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩).isNormal,
              IsUniqueGroundLine.of_posSemidef
                (arbitraryPhysicalMixedInteraction_posSemidef A₀ A₁ t) _
                (fun N hN ↦ arbitraryPhysicalMixedInteraction_groundSpace_eq_span_mpv
                  A₀ A₁ hInj₀ hInj₁ ⟨t, ht⟩ hN)
                (fun N hN ↦ arbitraryPhysicalMixedInteraction_groundSpace_finrank
                  A₀ A₁ hInj₀ hInj₁ ⟨t, ht⟩ hN),
              fun a ↦ isBiorthogonalDecomposition_arbitraryPhysicalMixedInterpolation A₀ A₁
                (T₀ a) (T₁ a) (V₀ a) (V₁ a) (W₀ a) (W₁ a) (h₀ a) (h₁ a) t⟩
    · rw [heq]; exact hAttach true ht

/-! ### Fixed-`F` pointwise exact-MPS phase equivalence and sufficiency -/

/-- **Pointwise exact-MPS phase equivalence for general fusion-category MPO symmetries with fixed
`F`-symbols:** `(A₀, O₀, WF₀)` and `(A₁, O₁, WF₁)` lie in the same phase when there exist a common
physical space `d`, positive bond dimensions `χ : Fin r → ℕ`, a common fusing MPO family
`(O, VF, WF)` whose synthesis maps satisfy the `F`-move for `F`, isometric single-block
`MultiBlockFusionEndpointEmbedding`s realizing both endpoints, a continuous uniformly gapped
`O`-symmetric nearest-neighbour interaction path `P` between the embedded canonical two-site
parents, and a `FusionPointwiseNormalMPSGroundPath P`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331); SPC11, §II.F.2. -/
def IsSameFusionMPOPointwiseExactMPSPhaseWithF {r d₀ d₁ D₀ D₁ : ℕ}
    {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    (F : FusionFSymbols Nf)
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a))
    (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ) :
    Prop :=
  ∃ (d : ℕ) (χ : Fin r → ℕ) (_ : ∀ a, 0 < χ a) (O : ∀ a : Fin r, MPOTensor d (χ a))
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ),
    (∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2)) ∧
    SatisfiesFusionSynthesisFMove WF F ∧
    ∃ (E₀ : Matrix (Fin d) (Fin d₀) ℂ) (E₁ : Matrix (Fin d) (Fin d₁) ℂ),
      Nonempty (MultiBlockFusionEndpointEmbedding (fun _ : Fin 1 ↦ A₀) O₀ WF₀ O WF E₀) ∧
      Nonempty (MultiBlockFusionEndpointEmbedding (fun _ : Fin 1 ↦ A₁) O₁ WF₁ O WF E₁) ∧
      ∃ P : MPOSymmetricGappedPath O
          (LinearMap.toMatrix' (parentInteraction (rotatePhysical E₀ A₀) 2))
          (LinearMap.toMatrix' (parentInteraction (rotatePhysical E₁ A₁) 2)),
        Nonempty (FusionPointwiseNormalMPSGroundPath P)

/-- For any one-site injective tensor `B`, the canonical two-site parent interaction has unique
periodic ground line spanned by `mpv B` for all `N ≥ 2`.
Source: SPC11, `arXiv:1010.3732`, §II.F.2; GLM23, `arXiv:2203.12563v3`, §5. -/
theorem isUniqueGroundLine_parent_of_isInjective {d D : ℕ} [NeZero D]
    {B : MPSTensor d D} (hB : Kraus.IsInjective B) :
    IsUniqueGroundLine (LinearMap.toMatrix' (parentInteraction B 2)) B :=
  IsUniqueGroundLine.of_posSemidef (posSemidef_toMatrix'_parentInteraction B 2) B
    (fun _ hN ↦ hamiltonian_translationInvariant_parent_groundSpace_eq_span_mpv B hB hN)
    (fun N hN ↦ by
      have : NeZero N := ⟨by omega⟩
      rw [hamiltonian_translationInvariant_parent_groundSpace_eq_span_mpv B hB hN]
      refine finrank_span_singleton fun hz ↦ ?_
      obtain ⟨σ, hσ⟩ := exists_mpv_ne_zero_of_isInjective hB (by omega : 0 < N)
      exact hσ (congrFun (congrArg WithLp.ofLp hz) σ))

/-- **Sufficiency from `ActionLMatrixGaugeEquiv` (multiplicity one, scalar physical Gram):** two
one-site injective scalar-Gram endpoints with multiplicity-one periodic-adjoint normal MPOs and
gauge-equivalent action `L`-matrices lie in the same phase for `F` whenever both endpoint fusion
synthesis families satisfy `SatisfiesFusionSynthesisFMove _ F`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 593–605 and 1582–1692). -/
theorem isSameFusionMPOPointwiseExactMPSPhaseWithF_of_scalarGram
    {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {m : Fin r → ℕ}
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a))
    (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hA₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ : Fin (m a) ↦ A₀)
        (VA₀ a) (WA₀ a))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
        (VA₁ a) (WA₁ a))
    (hFmove₀ : SatisfiesFusionSynthesisFMove WF₀ F)
    (hFmove₁ : SatisfiesFusionSynthesisFMove WF₁ F)
    {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (hm : ∀ a, m a = 1)
    {dual : Fin r → Fin r} (hdual : Function.Involutive dual)
    (hAdj₀ : IsPeriodicAdjointFamily O₀ dual) (hAdj₁ : IsPeriodicAdjointFamily O₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (hL : ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a)) :
    IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ := by
  obtain ⟨VA₁', WA₁', hA₁', hL'⟩ := exists_regauged_singleBlock_actionLMatrix_eq hA₁ hL
  have hstar := union_adjoint_arbitraryPhysicalMixedMPO_of_scalarGram A₀ A₁ O₀ O₁
    VA₀ VA₁' WA₀ WA₁' hlam₀ hlam₁ hGram₀ hGram₁ hm hA₀ hA₁' hdual
    hAdj₀ hAdj₁ hNorm₀ hNorm₁ hDim₀ hDim₁
  exact ⟨(((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁, fun a ↦ χ₀ a + χ₁ a,
    fun a ↦ Nat.add_pos_left (hDim₀ a) (χ₁ a),
    fun a ↦ arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a)
      (VA₀ a) (VA₁' a) (WA₀ a) (WA₁' a),
    fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ),
    fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ),
    fun a b ↦ isBiorthogonalDecomposition_arbitraryPhysicalMixedMPO O₀ O₁ A₀ A₁
      VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁' WA₁' hF₀ hA₀ hF₁ hA₁' hInj₀ hInj₁
      (NeZero.pos D₀) (NeZero.pos D₁) a b (hL' a b),
    satisfiesFusionSynthesisFMove_mixedEndpointMPOFusionSynthesis hFmove₀ hFmove₁,
    commonPhysicalEmbeddingLeft d₁ D₁ A₀, commonPhysicalEmbeddingRight d₀ D₀ A₁,
    ⟨fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_left A₀ A₁ O₀ O₁
      WF₀ WF₁ VA₀ VA₁' WA₀ WA₁' hInj₀ hA₀⟩,
    ⟨fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_right A₀ A₁ O₀ O₁
      WF₀ WF₁ VA₀ VA₁' WA₀ WA₁' hInj₁ hA₁'⟩,
    (arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ O₀ O₁ VA₀ VA₁' WA₀ WA₁'
      hInj₀ hInj₁ hA₀ hA₁' hstar).toMPOSymmetricGappedPath,
    ⟨arbitraryPhysicalMixedCanonicalParentPath_toFusionPointwise A₀ A₁ O₀ O₁
      VA₀ VA₁' WA₀ WA₁' hInj₀ hInj₁ hA₀ hA₁' hstar⟩⟩

end MPSTensor.MPOSymmetry
