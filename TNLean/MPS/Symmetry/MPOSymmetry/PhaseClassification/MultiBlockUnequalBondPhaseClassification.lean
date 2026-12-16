/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfRepS3
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockWeightedCanonicalParentPath

/-!
# Unequal-bond bidirectional multi-block fixed-`F` phase classification and `Rep(S₃)` corollary

Completes the unequal-bond weighted fixed-`F` multi-block phase classification for arbitrary fusion
rings `IsFusionRing Nf e dual`, arbitrary block counts `s ≥ 1`, and arbitrary unequal block bond
dimensions `D₀, D₁ : Fin s → ℕ`, removing every equal-bond and raw-unitarity restriction of
`MultiBlockUnconditionalPhaseClassification` (`hDimEq₀`, `hDimEq₁`, joint scalar physical Gram,
raw MPO unitarity, isometric action intertwiners, explicit dual-channel gauges, `hPer`, `hCap`,
`hU`, `hM_pos`, `hM_unit`, and `hVA_unit`/`hWA_unit`):

1. **Automatic Haar cointegral without unitary `L`
   (`hasMultiBlockHaarCointegral_of_fusionMultGauge`,
   `hasMultiBlockHaarCointegral_of_virtualGauge_unitary_blockScalarGram`):** proves invariance of
   `HasMultiBlockHaarCointegral` under arbitrary invertible fusion-multiplicity gauges and derives
   it automatically for every virtual-bond-unitarizable endpoint with `IsBlockScalarPhysicalGram`.
2. **Unequal-bond bidirectional fixed-`F` phase classification:** proves sufficiency and the exact
   bidirectional equivalence between `IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF` and
   `ActionLMatrixPermGaugeEquiv` across arbitrary unequal bond dimensions `D₀, D₁`, together with
   the isometric-fusion specialization carrying zero fusion-Gram assumption.
3. **Concrete unequal-bond `Rep(S₃)` regular-module fixed-`F` phase corollary
   (`isFusionRing_repS3Mult`, `repS3RegularFSymbols`, `satisfiesFusionSynthesisFMove_repS3CG`,
   `repS3Regular_not_equalBond`, `repS3Regular_isSamePhase_iff_actionLMatrixPermGaugeEquiv`):**
   classifies unequal-bond `Rep(S₃)` regular-module phases (`D = (1, 2, 1)`), strictly outside the
   equal-bond theorem.

**Scope restriction (pointwise exact-MPS interior paths, block-scalar physical Gram,
virtual-bond-unitarizable endpoint MPOs, and fixed `F`-symbols):** Relative to GLM23 §5, the
unequal-bond bidirectional phase classification and `Rep(S₃)` corollary in this module apply to
fixed-`F` phase equivalence along pointwise bounded-bond exact-MPS interior ground spaces, for
endpoint MPS families with block-scalar physical Gram matrices (`IsBlockScalarPhysicalGram`),
virtual-bond-unitarizable normal pairwise-distinct endpoint MPOs with identity unit channels, and
coboundary-proportional gauge-transported fusion Gram matrices (automatic when the transported
fusion maps are isometric). Non-scalar physical Gram matrices and beyond-MPS gapped Hamiltonian
necessity without pointwise bounded-bond exact-MPS ground lines remain open. Documented in
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 & 5 (`defphase`, lines 517–605,
1240–1331, 1551–1777) and Appendix B (lines 2463–2466).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor MPSTensor
open scoped BigOperators Matrix

namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

section AutomaticHaarCointegral

/-- **Fusion-multiplicity gauge invariance of `HasMultiBlockHaarCointegral`:** because
`multiBlockExtFusDiag Nf X b c x` acts as the identity on the fusion multiplicity index `μ`, any
invertible fusion-multiplicity gauge `Fg` leaves `multiBlockExtCoprod` invariant and pulls back
`HasMultiBlockHaarCointegral` from `fusionMultGaugeSynthesis Fg WF` to `WF`.
Source: GLM23, `arXiv:2203.12563v3`, §3. -/
theorem hasMultiBlockHaarCointegral_of_fusionMultGauge {r s : ℕ} {D : Fin s → ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (Fg : ∀ a b c, GL (Fin (Nf a b c)) ℂ)
    (hHaar : HasMultiBlockHaarCointegral (actionLMatrix (fusionMultGaugeSynthesis Fg WF) VA WA)) :
    HasMultiBlockHaarCointegral (actionLMatrix WF VA WA) := by
  let L := actionLMatrix WF VA WA
  let L' := actionLMatrix (fusionMultGaugeSynthesis Fg WF) VA WA
  let T (a b : Fin r) (x y : Fin s) :
      Matrix (FusionActionMultiplicity Nf M a b x y) (FusionActionMultiplicity Nf M a b x y) ℂ :=
    fun p q ↦ if hc : p.1 = q.1 then
      if p.2.1 = hc ▸ q.2.1 then (Fg a b p.1)⁻¹.val p.2.2 (hc ▸ q.2.2) else 0 else 0
  let Ti (a b : Fin r) (x y : Fin s) :
      Matrix (FusionActionMultiplicity Nf M a b x y) (FusionActionMultiplicity Nf M a b x y) ℂ :=
    fun p q ↦ if hc : p.1 = q.1 then
      if p.2.1 = hc ▸ q.2.1 then (Fg a b p.1).val p.2.2 (hc ▸ q.2.2) else 0 else 0
  have hTTi (a b x y) : T a b x y *ₘ Ti a b x y = 1 := by
    ext ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma]
    by_cases hc : c₁ = c₂
    · subst hc
      rw [Finset.sum_eq_single c₁ (fun c _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [T, Ne.symm hne]) (by simp), Fintype.sum_prod_type]
      by_cases hk : k₁ = k₂
      · subst hk
        rw [Finset.sum_eq_single k₁ (fun k _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [T, Ne.symm hne]) (by simp)]
        simpa [T, Ti, Matrix.mul_apply, Matrix.one_apply] using
          congrFun (congrFun (Fg a b c₁).inv_mul μ₁) μ₂
      · rw [Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          by_cases h1 : k₁ = k; · subst h1; simp [Ti, hk]
          · simp [T, h1]]
        simp [hk]
    · rw [Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        by_cases h1 : c₁ = c; · subst h1; simp [Ti, hc]
        · simp [T, h1]]
      simp [hc]
  have hL'eq (a b x y) : L' a b x y = L a b x y *ₘ T a b x y := by
    ext ⟨z, i, j⟩ ⟨c, k, μ⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma,
      Finset.sum_eq_single c (fun c' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [T, hne]) (by simp),
      Fintype.sum_prod_type, Finset.sum_eq_single k
        (fun k' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [T, hne]) (by simp)]
    simpa [L, L', T, mul_comm] using
      actionLMatrix_fusionRegauge WF VA WA Fg a b c x y z i j k μ
  obtain ⟨htr1, K', hL'K', hK'L', hCop'⟩ := hHaar
  let K : MultiBlockLSymbolInv Nf M := fun a b x y ↦ T a b x y *ₘ K' a b x y
  have hLK (a b x y) : L a b x y *ₘ K a b x y = 1 := by
    change L a b x y *ₘ (T a b x y *ₘ K' a b x y) = 1
    rw [← Matrix.mul_assoc, ← hL'eq a b x y]; exact hL'K' a b x y
  have hKL (a b x y) : K a b x y *ₘ L a b x y = 1 := by
    have hLTi : L a b x y = L' a b x y *ₘ Ti a b x y := by
      rw [hL'eq a b x y, Matrix.mul_assoc, hTTi a b x y, Matrix.mul_one]
    change (T a b x y *ₘ K' a b x y) *ₘ L a b x y = 1
    rw [hLTi, Matrix.mul_assoc, ← Matrix.mul_assoc (K' a b x y), hK'L' a b x y, Matrix.one_mul,
      hTTi a b x y]
  refine ⟨htr1, K, hLK, hKL, fun X ↦ ?_⟩
  have hCopEq : multiBlockExtCoprod L K X = multiBlockExtCoprod L' K' X := by
    let extT (b c : Fin r) (x : Fin s) :
        Matrix (MultiBlockExtFusIdx Nf M b c x) (MultiBlockExtFusIdx Nf M b c x) ℂ :=
      fun p q ↦ if hz : p.1 = q.1 then T b c x p.1 p.2 (hz ▸ q.2) else 0
    funext b c x
    have hEL : multiBlockExtL L' b c x = multiBlockExtL L b c x *ₘ extT b c x := by
      ext ⟨z₁, p₁⟩ ⟨z₂, q₂⟩; rw [Matrix.mul_apply, Fintype.sum_sigma]
      by_cases hz : z₁ = z₂
      · subst hz
        rw [Finset.sum_eq_single z₁ (fun z _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [multiBlockExtL, Ne.symm hne]) (by simp)]
        simpa [multiBlockExtL, extT, Matrix.mul_apply] using
          congrFun (congrFun (hL'eq b c x z₁) p₁) q₂
      · rw [Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          by_cases h1 : z₁ = z; · subst h1; simp [extT, hz]
          · simp [multiBlockExtL, h1]]
        simp [multiBlockExtL, hz]
    have hEK : multiBlockExtK K b c x = extT b c x *ₘ multiBlockExtK K' b c x := by
      ext ⟨z₁, p₁⟩ ⟨z₂, q₂⟩; rw [Matrix.mul_apply, Fintype.sum_sigma]
      by_cases hz : z₁ = z₂
      · subst hz
        rw [Finset.sum_eq_single z₁ (fun z _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [extT, Ne.symm hne]) (by simp)]
        simp [multiBlockExtK, extT, K, Matrix.mul_apply]
      · rw [Finset.sum_eq_zero fun z _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          by_cases h1 : z₁ = z; · subst h1; simp [multiBlockExtK, hz]
          · simp [extT, h1]]
        simp [multiBlockExtK, hz]
    have hComm : multiBlockExtFusDiag Nf X b c x *ₘ extT b c x =
        extT b c x *ₘ multiBlockExtFusDiag Nf X b c x := by
      ext ⟨z₁, c₁, k₁, μ₁⟩ ⟨z₂, c₂, k₂, μ₂⟩
      rw [Matrix.mul_apply, Matrix.mul_apply]
      by_cases hc : c₁ = c₂
      · subst hc
        rw [Finset.sum_eq_single (⟨z₂, c₁, k₂, μ₁⟩ : MultiBlockExtFusIdx Nf M b c x)
            (fun ⟨z, f, k, μ⟩ _ hne ↦ by
              by_cases hzz : z = z₂
              · subst hzz; by_cases hfc : f = c₁
                · subst hfc; by_cases hkk : k = k₂
                  · subst hkk; have hμ : μ₁ ≠ μ := fun h ↦ hne (by subst h; rfl)
                    simp [multiBlockExtFusDiag, hμ]
                  · simp [extT, T, hkk]
                · simp [multiBlockExtFusDiag, Ne.symm hfc]
              · simp [extT, hzz]) (by simp),
          Finset.sum_eq_single (⟨z₁, c₁, k₁, μ₂⟩ : MultiBlockExtFusIdx Nf M b c x)
            (fun ⟨z, f, k, μ⟩ _ hne ↦ by
              by_cases hzz : z₁ = z
              · subst hzz; by_cases hfc : c₁ = f
                · subst hfc; by_cases hkk : k₁ = k
                  · subst hkk; have hμ : μ ≠ μ₂ := fun h ↦ hne (by subst h; rfl)
                    simp [multiBlockExtFusDiag, hμ]
                  · simp [extT, T, hkk]
                · simp [extT, T, hfc]
              · simp [extT, hzz]) (by simp)]
        simp [multiBlockExtFusDiag, extT, T, mul_comm]
      · rw [Finset.sum_eq_zero fun ⟨z, f, k, μ⟩ _ ↦ by
            by_cases h1 : c₁ = f
            · subst h1; by_cases hzz : z = z₂
              · subst hzz; simp [extT, T, hc]
              · simp [extT, hzz]
            · simp [multiBlockExtFusDiag, h1],
          Finset.sum_eq_zero fun ⟨z, f, k, μ⟩ _ ↦ by
            by_cases h1 : c₁ = f
            · subst h1; simp [multiBlockExtFusDiag, hc]
            · by_cases hzz : z₁ = z
              · subst hzz; simp [extT, T, h1]
              · simp [extT, hzz]]
    simp only [multiBlockExtCoprod, hEK, hEL, Matrix.mul_assoc, ← Matrix.mul_assoc
      (multiBlockExtFusDiag Nf X b c x), hComm]
  rw [hCopEq]; exact hCop' X

/-- **Automatic Haar cointegral for any virtual-bond-unitarizable endpoint with
`IsBlockScalarPhysicalGram`:** derives `HasMultiBlockHaarCointegral (actionLMatrix WF VA WA)`
without assuming unitary `L`, isometric fusion, isometric action, or periodic-adjoint data.
Source: GLM23, `arXiv:2203.12563v3`, §§3 & 5. -/
theorem hasMultiBlockHaarCointegral_of_virtualGauge_unitary_blockScalarGram
    {d r s : ℕ} {D : Fin s → ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    {e : Fin r} {dual : Fin r → Fin r} (hs : 0 < s) (hD : ∀ x, 0 < D x) (hχ : ∀ a, 0 < χ a)
    (hN : MPOTensor.IsFusionRing Nf e dual)
    {A : ∀ x : Fin s, MPSTensor d (D x)} {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ)
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hNorm : ∀ a, Kraus.IsNormal (O a)) (hDistinct : BlocksNotGaugePhaseEquiv O)
    (hχ_unit : χ e = 1) (hO_unit : ∀ i j : Fin d, O e (i, j) = if i = j then 1 else 0)
    {VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (hA : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (X : ∀ a, GL (Fin (χ a)) ℂ)
    (hO_col : ∀ a i j,
      ∑ k, (virtualBondGaugeMPO (X a) (O a) (k, i))ᴴ * virtualBondGaugeMPO (X a) (O a) (k, j) =
        if i = j then 1 else 0) :
    HasMultiBlockHaarCointegral (actionLMatrix WF VA WA) := by
  have hd : 0 < d := hGram.alphabet_pos ⟨0, hs⟩ (hD ⟨0, hs⟩)
  let O' := fun a ↦ virtualBondGaugeMPO (X a) (O a)
  let VFt := virtualBondGaugeFusionAnalysis X VF
  let WFt := virtualBondGaugeFusionSynthesis X WF
  let VAt := virtualBondGaugeActionAnalysis X VA
  let WAt := virtualBondGaugeActionSynthesis X WA
  have hNorm' : ∀ a, Kraus.IsNormal (O' a) := fun a ↦ isNormal_virtualBondGaugeMPO (X a) (hNorm a)
  have hDistinct' : BlocksNotGaugePhaseEquiv O' :=
    blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct X
  have hO'_unit : ∀ i j : Fin d, O' e (i, j) = if i = j then 1 else 0 := fun i j ↦ by
    simp only [O', virtualBondGaugeMPO, hO_unit i j]; split_ifs <;> simp
  have hFt := isBiorthogonalDecomposition_virtualBondGaugeFusion hF X
  have hAt := isBiorthogonalDecomposition_virtualBondGaugeAction hA X
  obtain ⟨hM_unit, Gu, hVAu_unit, hWAu_unit⟩ :=
    exists_unitNormalized_blockAction hD hGram.wordTupleSpanTop_one hχ_unit hO'_unit hAt
  let VAu := blockMultGaugeAnalysis Gu VAt
  let WAu := blockMultGaugeSynthesis Gu WAt
  have hAu : ∀ a x, IsBiorthogonalDecomposition (actTensor (O' a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VAu a x q.1 q.2) (fun q ↦ WAu a x q.1 q.2) :=
    fun a x ↦ IsBiorthogonalDecomposition.blockMultGauge hAt Gu a x
  let Fg := fusionWhiteningGauge hd hχ hNorm' hDistinct' hO_col hFt
  obtain ⟨hFw, hIsoFw⟩ := orthonormalizeFusion hd hχ hNorm' hDistinct' hO_col hFt
  obtain ⟨hAw, hIsoAw, -, -, hEqAw⟩ :=
    orthonormalizeBlockAction hD hGram hO_col (orthonormalizeFusionWF hd hχ hNorm' hDistinct' hO_col
      hFt) hAu hχ_unit hM_unit hVAu_unit hWAu_unit
  have hHaarCore {VF' : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
      {WF' : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
      {VA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
      {WA' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
      (hF' : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O' a) (O' b))
        (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O' q.1)
        (fun q ↦ VF' a b q.1 q.2) (fun q ↦ WF' a b q.1 q.2))
      (hA' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O' a) (A x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
        (fun q ↦ VA' a x q.1 q.2) (fun q ↦ WA' a x q.1 q.2))
      (hIsoF' : ∀ a b c μ, VF' a b c μ = (WF' a b c μ)ᴴ)
      (hIsoA' : ∀ a x y μ, VA' a x y μ = (WA' a x y μ)ᴴ) :
      HasMultiBlockHaarCointegral (actionLMatrix WF' VA' WA') :=
    hasMultiBlockHaarCointegral_of_isUnitary hN hM_unit
      (actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_isNormal_mpo VF' WF' hF' hA'
        (fun y ↦ hGram.isNormal y) hD hNorm' hχ hDistinct' one_pos hGram.wordTupleSpanTop_one).2
      (isUnitaryMultiBlockLSymbol_actionLMatrix_of_isometric hF' hA'
        (fun y ↦ hGram.isNormal y) hD one_pos hGram.wordTupleSpanTop_one hIsoF' hIsoA')
  have hHaarGauge
      {WF' : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
      {VA₁ VA₂ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
      {WA₁ WA₂ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
      (hEq : ActionLMatrixGaugeEquiv WF' VA₁ WA₁ WF' VA₂ WA₂)
      (hH : HasMultiBlockHaarCointegral (actionLMatrix WF' VA₁ WA₁)) :
      HasMultiBlockHaarCointegral (actionLMatrix WF' VA₂ WA₂) := by
    obtain ⟨G', hG'⟩ := hEq.symm
    have hReg : actionLMatrix WF' VA₂ WA₂ =
        regaugeMultiBlockLSymbols G' (actionLMatrix WF' VA₁ WA₁) :=
      funext fun a ↦ funext fun b ↦ funext fun x ↦ funext fun y ↦
        Matrix.ext fun ⟨z, i, j⟩ ⟨c, k, μ⟩ ↦ hG' a b c x y z i j k μ
    rw [hReg]; exact hasMultiBlockHaarCointegral_regauge G' hH
  have hHaarAu := hHaarGauge hEqAw (hHaarCore hFw hAw hIsoFw hIsoAw)
  have hHaarTu : HasMultiBlockHaarCointegral (actionLMatrix WFt VAu WAu) :=
    hasMultiBlockHaarCointegral_of_fusionMultGauge (WF := WFt) Fg hHaarAu
  have hHaarT : HasMultiBlockHaarCointegral (actionLMatrix WFt VAt WAt) :=
    hHaarGauge ⟨Gu, fun a b c x y z i j k μ ↦
      actionLMatrix_actionRegauge WFt VAt WAt Gu a b c x y z i j k μ⟩ hHaarTu
  have hL_eq : actionLMatrix WFt VAt WAt = actionLMatrix WF VA WA :=
    funext fun a ↦ funext fun b ↦ funext fun x ↦ funext fun y ↦
      actionLMatrix_virtualBondGauge WF VA WA X a b x y
  rwa [hL_eq] at hHaarT

end AutomaticHaarCointegral

section UnequalBondPhaseClassification

/-- Rescaling each analysis map by `t⁻¹` and each synthesis map by `t` preserves a biorthogonal
decomposition. -/
private theorem isBiorthogonalDecomposition_inv_smul_smul {ι : Type*} [Fintype ι] {α : Type*}
    {D : ℕ} {δ : ι → ℕ} {B : MPTensor α (Fin D)} {A : ∀ c : ι, MPTensor α (Fin (δ c))}
    {V : ∀ c : ι, Matrix (Fin (δ c)) (Fin D) ℂ} {W : ∀ c : ι, Matrix (Fin D) (Fin (δ c)) ℂ}
    (h : IsBiorthogonalDecomposition B A V W) (t : ι → ℂ) (ht : ∀ c, t c ≠ 0) :
    IsBiorthogonalDecomposition B A (fun c ↦ (t c)⁻¹ • V c) (fun c ↦ t c • W c) where
  retract c := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (ht c), one_smul,
      h.retract]
  orthogonal c b hcb := by
    rw [Matrix.smul_mul, Matrix.mul_smul, h.orthogonal c b hcb, smul_zero, smul_zero]
  letter i := by
    rw [h.letter i]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (ht c),
      one_smul]

/-- On a one-dimensional unit bond, the diagonal unit fusion Gram entry is the squared modulus of
the single matrix entry. -/
private theorem fusionGramMatrix_unit_eq {r : ℕ} {χ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {e : Fin r} (hχu : χ e = 1)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (μ : Fin (Nf e e e)) (p : Fin (χ e * χ e)) (q : Fin (χ e)) :
    fusionGramMatrix WF e e e μ μ = star (WF e e e μ p q) * WF e e e μ p q := by
  have hsq : χ e * χ e = 1 := by rw [hχu]
  rw [fusionGramMatrix, show (χ e : ℂ) = 1 from by exact_mod_cast hχu, inv_one, one_mul,
    Matrix.trace, Finset.sum_eq_single q
      (fun q' _ hq ↦ absurd (Fin.ext (by omega : q'.val = q.val)) hq) (by simp),
    Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single p
      (fun p' _ hp ↦ absurd (Fin.ext (by omega : p'.val = p.val)) hp) (by simp),
    Matrix.conjTranspose_apply]

/-- A synthesis map with one row and a left inverse has a nonzero entry. -/
private theorem entry_ne_zero_of_mul_eq_one {m n : ℕ} (hm : m = 1)
    {V : Matrix (Fin n) (Fin m) ℂ} {W : Matrix (Fin m) (Fin n) ℂ} (h : V * W = 1)
    (p : Fin m) (q : Fin n) : W p q ≠ 0 := by
  have hret := congrFun (congrFun h q) q
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single p
    (fun p' _ hp ↦ absurd (Fin.ext (by omega : p'.val = p.val)) hp) (by simp)] at hret
  exact right_ne_zero_of_mul_eq_one hret

/-- If the unit fusion Grams of two one-dimensional unit bonds differ by `k²`, the unit entries
`λ₀ ≠ 0` and `λ₁` satisfy `λ₁ ≠ 0` and `|k λ₀ λ₁⁻¹| = 1`. -/
private theorem unit_entry_rescale_of_fusionGram {r : ℕ} {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {e : Fin r} (h₀ : χ₀ e = 1) (h₁ : χ₁ e = 1)
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    (μ : Fin (Nf e e e)) (p₀ : Fin (χ₀ e * χ₀ e)) (q₀ : Fin (χ₀ e))
    (p₁ : Fin (χ₁ e * χ₁ e)) (q₁ : Fin (χ₁ e)) {k : ℝ} (hk : 0 < k)
    (hG : fusionGramMatrix WF₁ e e e = (((k * k / k) ^ 2 : ℝ) : ℂ) • fusionGramMatrix WF₀ e e e)
    (hne : WF₀ e e e μ p₀ q₀ ≠ 0) :
    WF₁ e e e μ p₁ q₁ ≠ 0 ∧ star ((k : ℂ) * WF₀ e e e μ p₀ q₀ * (WF₁ e e e μ p₁ q₁)⁻¹) *
      ((k : ℂ) * WF₀ e e e μ p₀ q₀ * (WF₁ e e e μ p₁ q₁)⁻¹) = 1 := by
  set l₀ := WF₀ e e e μ p₀ q₀
  set l₁ := WF₁ e e e μ p₁ q₁
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hsq : star l₁ * l₁ = ((k : ℂ) * (k : ℂ)) * (star l₀ * l₀) := by
    have h1 := congrFun (congrFun hG μ) μ
    rw [fusionGramMatrix_unit_eq h₁ WF₁ μ p₁ q₁, Matrix.smul_apply,
      fusionGramMatrix_unit_eq h₀ WF₀ μ p₀ q₀, smul_eq_mul] at h1
    simpa only [mul_div_cancel_right₀ _ hk.ne', sq, Complex.ofReal_mul] using h1
  have hl₁ : l₁ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hsq
    exact mul_ne_zero (mul_ne_zero hk' hk') (mul_ne_zero (star_ne_zero.mpr hne) hne) hsq.symm
  refine ⟨hl₁, ?_⟩
  have hcalc : star ((k : ℂ) * l₀ * l₁⁻¹) * ((k : ℂ) * l₀ * l₁⁻¹) =
      ((k : ℂ) * (k : ℂ) * (star l₀ * l₀)) * (star l₁ * l₁)⁻¹ := by
    simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, mul_inv]; ring
  rw [hcalc, ← hsq, mul_inv_cancel₀ (mul_ne_zero (star_ne_zero.mpr hl₁) hl₁)]

/-- For a unimodular `z`, the coboundary `β a β b β c⁻¹` with `β a = z κ_a⁻¹` has squared modulus
`(κ_a κ_b / κ_c)⁻²`. -/
private theorem star_mul_self_coboundary {z : ℂ} (hz : star z * z = 1) {ka kb kc : ℝ}
    (ha : 0 < ka) (hb : 0 < kb) (hc : 0 < kc) :
    star (z * (ka : ℂ)⁻¹ * (z * (kb : ℂ)⁻¹) * (z * (kc : ℂ)⁻¹)⁻¹) *
        (z * (ka : ℂ)⁻¹ * (z * (kb : ℂ)⁻¹) * (z * (kc : ℂ)⁻¹)⁻¹) =
      ((((ka * kb / kc) ^ 2 : ℝ) : ℂ))⁻¹ := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hz; exact zero_ne_one hz
  have hval : z * (ka : ℂ)⁻¹ * (z * (kb : ℂ)⁻¹) * (z * (kc : ℂ)⁻¹)⁻¹ =
      z * ((kc : ℂ) / ((ka : ℂ) * (kb : ℂ))) := by
    simp only [mul_inv, inv_inv]
    field_simp [hz_ne, Complex.ofReal_ne_zero.mpr ha.ne', Complex.ofReal_ne_zero.mpr hb.ne',
      Complex.ofReal_ne_zero.mpr hc.ne']
  rw [hval, star_mul', mul_mul_mul_comm, hz, one_mul]
  simp only [Complex.star_def, map_div₀, map_mul, Complex.conj_ofReal, sq, Complex.ofReal_mul,
    Complex.ofReal_div]
  field_simp [Complex.ofReal_ne_zero.mpr ha.ne', Complex.ofReal_ne_zero.mpr hb.ne',
    Complex.ofReal_ne_zero.mpr hc.ne']

/-- Rescaling fusion synthesis maps by `s` with `|s|² = t⁻¹` cancels a fusion Gram ratio `t`. -/
private theorem fusionGramMatrix_smul_eq {r : ℕ} {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    (s : Fin r → Fin r → Fin r → ℂ) {a b c : Fin r} {t : ℂ} (ht : t ≠ 0)
    (hG : fusionGramMatrix WF₁ a b c = t • fusionGramMatrix WF₀ a b c)
    (hs : star (s a b c) * s a b c = t⁻¹) :
    fusionGramMatrix (fun a b c μ ↦ s a b c • WF₁ a b c μ) a b c =
      fusionGramMatrix WF₀ a b c := by
  ext μ ν
  have h1 := congrFun (congrFun hG μ) ν
  simp only [fusionGramMatrix, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  rw [show (χ₁ c : ℂ)⁻¹ * (s a b c * (star (s a b c) * Matrix.trace ((WF₁ a b c μ)ᴴ *
        WF₁ a b c ν))) = (star (s a b c) * s a b c) * fusionGramMatrix WF₁ a b c μ ν by
      simp only [fusionGramMatrix]; ring,
    hs, h1, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  rfl

/-- Rescaling the fusion synthesis maps by a coboundary `β a β b β c⁻¹` is an action-multiplicity
gauge equivalence of action L-matrices. -/
private theorem actionLMatrixGaugeEquiv_coboundaryScale {r s : ℕ} {χ : Fin r → ℕ}
    {D : Fin s → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (β : Fin r → ℂ) (hβ : ∀ a, β a ≠ 0) :
    ActionLMatrixGaugeEquiv WF VA WA (fun a b c μ ↦ (β a * β b * (β c)⁻¹) • WF a b c μ) VA WA := by
  let Gβ : ∀ a x y, GL (Fin (M a x y)) ℂ := fun a _ _ ↦
    Units.mk ((β a)⁻¹ • 1) (β a • 1)
      (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (hβ a), one_smul,
        Matrix.one_mul])
      (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (hβ a), one_smul,
        Matrix.one_mul])
  refine ⟨Gβ, fun a b c x y z i j k μ ↦ ?_⟩
  have hsc : actionLMatrix (fun a b c μ ↦ (β a * β b * (β c)⁻¹) • WF a b c μ) VA WA a b x y
        ⟨z, i, j⟩ ⟨c, k, μ⟩ =
      (β a * β b * (β c)⁻¹) * actionLMatrix WF VA WA a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ := by
    change (D y : ℂ)⁻¹ * Matrix.trace (sequentialActionAnalysis VA a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ *
        (kronId ((β a * β b * (β c)⁻¹) • WF a b c μ) (D x) * WA c x y k)) =
      (β a * β b * (β c)⁻¹) * ((D y : ℂ)⁻¹ * Matrix.trace (sequentialActionAnalysis VA a b x
        ⟨⟨z, j⟩, ⟨y, i⟩⟩ * (kronId (WF a b c μ) (D x) * WA c x y k)))
    rw [kronId, kronId, Matrix.smul_kronecker, Matrix.submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  rw [Finset.sum_eq_single i (fun i' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [Gβ, Ne.symm hne]) (by simp),
    Finset.sum_eq_single j (fun j' _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [Gβ, Ne.symm hne]) (by simp),
    Finset.sum_eq_single k (fun k' _ hne ↦ by simp [Gβ, hne]) (by simp)]
  simp only [Gβ, Units.val_mk, Units.inv_mk, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, hsc]
  field_simp [hβ a, hβ b, hβ c]

/-- Fusion-multiplicity regauging both sides by gauges with equal inverses preserves
action-multiplicity gauge equivalence. -/
private theorem actionLMatrixGaugeEquiv_fusionMultGauge {r s : ℕ} {χ₀ χ₁ : Fin r → ℕ}
    {D₀ D₁ : Fin s → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (F₀ F₁ : ∀ a b c, GL (Fin (Nf a b c)) ℂ)
    (hF : ∀ a b c, (F₁ a b c)⁻¹.val = (F₀ a b c)⁻¹.val)
    (h : ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁) :
    ActionLMatrixGaugeEquiv (fusionMultGaugeSynthesis F₀ WF₀) VA₀ WA₀
      (fusionMultGaugeSynthesis F₁ WF₁) VA₁ WA₁ := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, fun a b c x y z i j k μ ↦ ?_⟩
  rw [actionLMatrix_fusionRegauge]
  simp_rw [actionLMatrix_fusionRegauge, hG a b c x y z i j k, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [show (F₀ a b c)⁻¹.val ν μ = (F₁ a b c)⁻¹.val ν μ from
    congrFun (congrFun (hF a b c).symm ν) μ]; ring

/-- Contracting the regauged action L-matrix with a gauge `F` whose inverse agrees with the
regauging one recovers the original action L-matrix entry. -/
private theorem sum_actionLMatrix_fusionMultGauge_mul {r s : ℕ} {χ : Fin r → ℕ}
    {D : Fin s → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
    (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
    (Fg F : ∀ a b c, GL (Fin (Nf a b c)) ℂ) (a b c : Fin r)
    (hFg : (Fg a b c)⁻¹.val = (F a b c)⁻¹.val) (x y z : Fin s) (i : Fin (M a z y))
    (j : Fin (M b x z)) (k : Fin (M c x y)) (ρ : Fin (Nf a b c)) :
    ∑ μ : Fin (Nf a b c), actionLMatrix (fusionMultGaugeSynthesis Fg WF) VA WA a b x y
        ⟨z, i, j⟩ ⟨c, k, μ⟩ * (F a b c).val μ ρ =
      actionLMatrix WF VA WA a b x y ⟨z, i, j⟩ ⟨c, k, ρ⟩ := by
  simp_rw [actionLMatrix_fusionRegauge, hFg, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm (ν : Fin (Nf a b c)) :
      (∑ μ, (F a b c)⁻¹.val ν μ * actionLMatrix WF VA WA a b x y ⟨z, i, j⟩ ⟨c, k, ν⟩ *
        (F a b c).val μ ρ) =
      (if ν = ρ then 1 else 0) * actionLMatrix WF VA WA a b x y ⟨z, i, j⟩ ⟨c, k, ν⟩ := by
    have h1 : (∑ μ, (F a b c)⁻¹.val ν μ * (F a b c).val μ ρ) = if ν = ρ then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using
        congrFun (congrFun (F a b c).inv_mul ν) ρ
    rw [← h1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_eq_single ρ (fun ν _ hne ↦ by simp [hne]) (by simp)]; simp

private theorem exists_coboundaryScale_fusionGram_eq {r d₀ d₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {e : Fin r}
    {O₀' : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁' : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {VF₀t : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ}
    {WF₀t : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VF₁t : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ}
    {WF₁t : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    (hNe : Nf e e e = 1) (hχ₀_unit : χ₀ e = 1) (hχ₁_unit : χ₁ e = 1)
    (hF₀t : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀' a) (O₀' b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₀' q.1)
      (fun q ↦ VF₀t a b q.1 q.2) (fun q ↦ WF₀t a b q.1 q.2))
    (hF₁t : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁' a) (O₁' b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁' q.1)
      (fun q ↦ VF₁t a b q.1 q.2) (fun q ↦ WF₁t a b q.1 q.2))
    {κ : Fin r → ℝ} (hκ : ∀ a, 0 < κ a)
    (hGramF : ∀ a b c, fusionGramMatrix WF₁t a b c =
      (((κ a * κ b / κ c) ^ 2 : ℝ) : ℂ) • fusionGramMatrix WF₀t a b c) :
    ∃ β : Fin r → ℂ, (∀ a, β a ≠ 0) ∧
      (∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁' a) (O₁' b))
        (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁' q.1)
        (fun q ↦ (β a * β b * (β q.1)⁻¹)⁻¹ • VF₁t a b q.1 q.2)
        (fun q ↦ (β a * β b * (β q.1)⁻¹) • WF₁t a b q.1 q.2)) ∧
      (∀ a b c, fusionGramMatrix (fun a b c μ ↦ (β a * β b * (β c)⁻¹) • WF₁t a b c μ) a b c =
        fusionGramMatrix WF₀t a b c) ∧
      (∀ (μ : Fin (Nf e e e)) (p₀' : Fin (χ₀ e * χ₀ e)) (q₀' : Fin (χ₀ e))
        (p₁' : Fin (χ₁ e * χ₁ e)) (q₁' : Fin (χ₁ e)),
        WF₀t e e e μ p₀' q₀' =
          ((β e * β e * (β e)⁻¹) • WF₁t e e e μ) p₁' q₁') := by
  let μ₀ : Fin (Nf e e e) := ⟨0, by omega⟩
  have hχ₀_sq : χ₀ e * χ₀ e = 1 := by rw [hχ₀_unit]
  have hχ₁_sq : χ₁ e * χ₁ e = 1 := by rw [hχ₁_unit]
  let p₀ : Fin (χ₀ e * χ₀ e) := ⟨0, by omega⟩; let q₀ : Fin (χ₀ e) := ⟨0, by omega⟩
  let p₁ : Fin (χ₁ e * χ₁ e) := ⟨0, by omega⟩; let q₁ : Fin (χ₁ e) := ⟨0, by omega⟩
  let lam₀ : ℂ := WF₀t e e e μ₀ p₀ q₀; let lam₁ : ℂ := WF₁t e e e μ₀ p₁ q₁
  have hlam₀_ne : lam₀ ≠ 0 :=
    entry_ne_zero_of_mul_eq_one hχ₀_sq ((hF₀t e e).retract ⟨e, μ₀⟩) p₀ q₀
  let z : ℂ := (κ e : ℂ) * lam₀ * lam₁⁻¹
  obtain ⟨hlam₁_ne, hz_unit⟩ : lam₁ ≠ 0 ∧ star z * z = 1 :=
    unit_entry_rescale_of_fusionGram hχ₀_unit hχ₁_unit μ₀ p₀ q₀ p₁ q₁ (hκ e) (hGramF e e e)
      hlam₀_ne
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hz_unit; exact zero_ne_one hz_unit
  let β : Fin r → ℂ := fun a ↦ z * (κ a : ℂ)⁻¹
  have hβ : ∀ a, β a ≠ 0 := fun a ↦
    mul_ne_zero hz_ne (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hκ a).ne'))
  let cβ (a b c : Fin r) : ℂ := β a * β b * (β c)⁻¹
  have hcβ_ne (a b c) : cβ a b c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hβ a) (hβ b)) (inv_ne_zero (hβ c))
  refine ⟨β, hβ, fun a b ↦ isBiorthogonalDecomposition_inv_smul_smul (hF₁t a b)
      (fun q ↦ cβ a b q.1) fun q ↦ hcβ_ne a b q.1,
    fun a b c ↦ fusionGramMatrix_smul_eq cβ (Complex.ofReal_ne_zero.mpr
      (pow_pos (div_pos (mul_pos (hκ a) (hκ b)) (hκ c)) 2).ne') (hGramF a b c)
      (star_mul_self_coboundary hz_unit (hκ a) (hκ b) (hκ c)),
    fun μ p₀' q₀' p₁' q₁' ↦ ?_⟩
  have hμ : μ = μ₀ := Fin.ext (by omega)
  have hp₀ : p₀' = p₀ := Fin.ext (by omega); have hq₀ : q₀' = q₀ := Fin.ext (by omega)
  have hp₁ : p₁' = p₁ := Fin.ext (by omega); have hq₁ : q₁' = q₁ := Fin.ext (by omega)
  subst hμ hp₀ hq₀ hp₁ hq₁
  simp only [β, z, Matrix.smul_apply, smul_eq_mul]
  have hke : (κ e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hκ e).ne'
  change lam₀ = _ * lam₁
  field_simp [hke, hlam₀_ne, hlam₁_ne]

variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} {χ₀ χ₁ : Fin r → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf}
  {M₀ M₁ : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}
  (hs : 0 < s) (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
  (hχ₀ : ∀ a, 0 < χ₀ a) (hχ₁ : ∀ a, 0 < χ₁ a)
  (hN : MPOTensor.IsFusionRing Nf e dual)
  (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
  {γ₀ γ₁ : Fin s → ℝ}
  (hGram₀ : IsBlockScalarPhysicalGram A₀ γ₀) (hGram₁ : IsBlockScalarPhysicalGram A₁ γ₁)
  (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
  (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
  (hDistinct₀ : BlocksNotGaugePhaseEquiv O₀) (hDistinct₁ : BlocksNotGaugePhaseEquiv O₁)
  (hχ₀_unit : χ₀ e = 1) (hχ₁_unit : χ₁ e = 1)
  (hO₀_unit : ∀ i j : Fin d₀, O₀ e (i, j) = if i = j then 1 else 0)
  (hO₁_unit : ∀ i j : Fin d₁, O₁ e (i, j) = if i = j then 1 else 0)
  (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
  (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
  (WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
  (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
  (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
  (WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
  (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₀ q.1)
    (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
  (hA₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
    (fun q : (y : Fin s) × Fin (M₀ a x y) ↦ A₀ q.1)
    (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
  (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁ q.1)
    (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
  (hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
    (fun q : (y : Fin s) × Fin (M₁ a x y) ↦ A₁ q.1)
    (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
  (hFmove₀ : SatisfiesFusionSynthesisFMove WF₀ F)
  (hFmove₁ : SatisfiesFusionSynthesisFMove WF₁ F)

include hs hD₀ hD₁ hχ₀ hχ₁ hN hGram₀ hGram₁ hNorm₀ hNorm₁ hDistinct₀ hDistinct₁
  hχ₀_unit hχ₁_unit hO₀_unit hO₁_unit hF₀ hA₀ hF₁ hA₁ hFmove₀ hFmove₁

/-- **Unequal-bond weighted fixed-`F` multi-block phase sufficiency:** for any fusion ring
`IsFusionRing Nf e dual`, any `s ≥ 1`, and arbitrary unequal block dimensions `D₀, D₁ : Fin s → ℕ`,
block-scalar physical Grams, virtual-bond-unitarizable normal distinct endpoint MPOs with identity
unit channel, shared `F`-symbols, and coboundary-aligned transported fusion Gram,
`ActionLMatrixPermGaugeEquiv` implies `IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F`.
Source: GLM23, `arXiv:2203.12563v3`, §§3 & 5 (`defphase`, lines 517–605, 1240–1331, 1551–1777)
and Appendix B. -/
theorem isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_blockScalarGram
    (X₀ : ∀ a, GL (Fin (χ₀ a)) ℂ) (X₁ : ∀ a, GL (Fin (χ₁ a)) ℂ)
    (hO₀_col : ∀ a i j,
      ∑ k, (virtualBondGaugeMPO (X₀ a) (O₀ a) (k, i))ᴴ * virtualBondGaugeMPO (X₀ a) (O₀ a) (k, j) =
        if i = j then 1 else 0)
    (hO₁_col : ∀ a i j,
      ∑ k, (virtualBondGaugeMPO (X₁ a) (O₁ a) (k, i))ᴴ * virtualBondGaugeMPO (X₁ a) (O₁ a) (k, j) =
        if i = j then 1 else 0)
    {κ : Fin r → ℝ} (hκ : ∀ a, 0 < κ a)
    (hGramF : ∀ a b c, fusionGramMatrix (virtualBondGaugeFusionSynthesis X₁ WF₁) a b c =
      (((κ a * κ b / κ c) ^ 2 : ℝ) : ℂ) •
        fusionGramMatrix (virtualBondGaugeFusionSynthesis X₀ WF₀) a b c)
    (hPermEq : ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ := by
  obtain ⟨σ, rfl, hEq⟩ := hPermEq
  simp only [cast_eq] at hEq
  let A₁σ := fun x ↦ A₁ (σ x); let D₁σ := fun x ↦ D₁ (σ x); let M := permuteMultiplicity σ M₁
  let VA₁σ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁σ y)) (Fin (χ₁ a * D₁σ x)) ℂ :=
    fun a x y ↦ VA₁ a (σ x) (σ y)
  let WA₁σ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁σ x)) (Fin (D₁σ y)) ℂ :=
    fun a x y ↦ WA₁ a (σ x) (σ y)
  have hD₁σ : ∀ x, 0 < D₁σ x := fun x ↦ hD₁ (σ x)
  have hGram₁σ : IsBlockScalarPhysicalGram A₁σ (fun x ↦ γ₁ (σ x)) := hGram₁.reindexBlocks σ
  have hA₁σ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁σ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁σ q.1)
      (fun q ↦ VA₁σ a x q.1 q.2) (fun q ↦ WA₁σ a x q.1 q.2) :=
    fun a x ↦ isBiorthogonalDecomposition_reindexBlocks σ (hA₁ a) x
  have hd₀ : 0 < d₀ := hGram₀.alphabet_pos ⟨0, hs⟩ (hD₀ ⟨0, hs⟩)
  have hd₁ : 0 < d₁ := hGram₁σ.alphabet_pos ⟨0, hs⟩ (hD₁σ ⟨0, hs⟩)
  let O₀' := fun a ↦ virtualBondGaugeMPO (X₀ a) (O₀ a)
  let O₁' := fun a ↦ virtualBondGaugeMPO (X₁ a) (O₁ a)
  let VF₀t := virtualBondGaugeFusionAnalysis X₀ VF₀
  let WF₀t := virtualBondGaugeFusionSynthesis X₀ WF₀
  let VA₀t := virtualBondGaugeActionAnalysis X₀ VA₀
  let WA₀t := virtualBondGaugeActionSynthesis X₀ WA₀
  let VF₁t := virtualBondGaugeFusionAnalysis X₁ VF₁
  let WF₁t := virtualBondGaugeFusionSynthesis X₁ WF₁
  let VA₁t := virtualBondGaugeActionAnalysis X₁ VA₁σ
  let WA₁t := virtualBondGaugeActionSynthesis X₁ WA₁σ
  have hNorm₀' : ∀ a, Kraus.IsNormal (O₀' a) :=
    fun a ↦ isNormal_virtualBondGaugeMPO (X₀ a) (hNorm₀ a)
  have hNorm₁' : ∀ a, Kraus.IsNormal (O₁' a) :=
    fun a ↦ isNormal_virtualBondGaugeMPO (X₁ a) (hNorm₁ a)
  have hDist₀' : BlocksNotGaugePhaseEquiv O₀' :=
    blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₀ X₀
  have hDist₁' : BlocksNotGaugePhaseEquiv O₁' :=
    blocksNotGaugePhaseEquiv_virtualBondGaugeMPO hDistinct₁ X₁
  have hO₀'_unit : ∀ i j : Fin d₀, O₀' e (i, j) = if i = j then 1 else 0 := fun i j ↦ by
    simp only [O₀', virtualBondGaugeMPO, hO₀_unit i j]; split_ifs <;> simp
  have hO₁'_unit : ∀ i j : Fin d₁, O₁' e (i, j) = if i = j then 1 else 0 := fun i j ↦ by
    simp only [O₁', virtualBondGaugeMPO, hO₁_unit i j]; split_ifs <;> simp
  have hO₀'_row : ∀ a i j, ∑ k, O₀' a (i, k) * (O₀' a (j, k))ᴴ = if i = j then 1 else 0 :=
    fun a ↦ (rowUnitary_iff_colUnitary (O := O₀' a)).mpr (hO₀_col a)
  have hO₁'_row : ∀ a i j, ∑ k, O₁' a (i, k) * (O₁' a (j, k))ᴴ = if i = j then 1 else 0 :=
    fun a ↦ (rowUnitary_iff_colUnitary (O := O₁' a)).mpr (hO₁_col a)
  have hF₀t := isBiorthogonalDecomposition_virtualBondGaugeFusion hF₀ X₀
  have hF₁t := isBiorthogonalDecomposition_virtualBondGaugeFusion hF₁ X₁
  have hA₀t := isBiorthogonalDecomposition_virtualBondGaugeAction hA₀ X₀
  have hA₁t := isBiorthogonalDecomposition_virtualBondGaugeAction hA₁σ X₁
  have hM_pos : ∀ a, ∃ x y, 0 < M a x y :=
    exists_actionMultiplicity_pos_of_blockScalarGram hs hD₀ hχ₀ hGram₀ hO₀_col hA₀t
  obtain ⟨hM_unit, Gu₀, hVA₀u_unit, hWA₀u_unit⟩ :=
    exists_unitNormalized_blockAction hD₀ hGram₀.wordTupleSpanTop_one hχ₀_unit hO₀'_unit hA₀t
  obtain ⟨_, Gu₁, hVA₁u_unit, hWA₁u_unit⟩ :=
    exists_unitNormalized_blockAction hD₁σ hGram₁σ.wordTupleSpanTop_one hχ₁_unit hO₁'_unit hA₁t
  let VA₀u := blockMultGaugeAnalysis Gu₀ VA₀t
  let WA₀u := blockMultGaugeSynthesis Gu₀ WA₀t
  let VA₁u := blockMultGaugeAnalysis Gu₁ VA₁t
  let WA₁u := blockMultGaugeSynthesis Gu₁ WA₁t
  have hA₀u : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀' a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀u a x q.1 q.2) (fun q ↦ WA₀u a x q.1 q.2) :=
    fun a x ↦ IsBiorthogonalDecomposition.blockMultGauge hA₀t Gu₀ a x
  have hA₁u : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁' a) (A₁σ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁σ q.1)
      (fun q ↦ VA₁u a x q.1 q.2) (fun q ↦ WA₁u a x q.1 q.2) :=
    fun a x ↦ IsBiorthogonalDecomposition.blockMultGauge hA₁t Gu₁ a x
  -- Coboundary-rescale `WF₁t` so its fusion Gram and `(e, e, e)` entry match `WF₀t` verbatim.
  obtain ⟨β, hβ, hF₁c_raw, hGramEq, hWFc_unit_eq⟩ :=
    exists_coboundaryScale_fusionGram_eq (hN.unit_left e) hχ₀_unit hχ₁_unit hF₀t hF₁t hκ hGramF
  let VF₁c := fun a b c μ ↦ (β a * β b * (β c)⁻¹)⁻¹ • VF₁t a b c μ
  let WF₁c := fun a b c μ ↦ (β a * β b * (β c)⁻¹) • WF₁t a b c μ
  have hF₁c : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁' a) (O₁' b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁' q.1)
      (fun q ↦ VF₁c a b q.1 q.2) (fun q ↦ WF₁c a b q.1 q.2) := hF₁c_raw
  -- Whiten both fusion families with the exact same whitening gauge `F₀ = F₁`.
  let F₀ := fusionWhiteningGauge hd₀ hχ₀ hNorm₀' hDist₀' hO₀_col hF₀t
  let F₁ := fusionWhiteningGauge hd₁ hχ₁ hNorm₁' hDist₁' hO₁_col hF₁c
  let VF₀w := orthonormalizeFusionVF hd₀ hχ₀ hNorm₀' hDist₀' hO₀_col hF₀t
  let WF₀w := orthonormalizeFusionWF hd₀ hχ₀ hNorm₀' hDist₀' hO₀_col hF₀t
  let VF₁w := orthonormalizeFusionVF hd₁ hχ₁ hNorm₁' hDist₁' hO₁_col hF₁c
  let WF₁w := orthonormalizeFusionWF hd₁ hχ₁ hNorm₁' hDist₁' hO₁_col hF₁c
  have hF_inv_eq (a b c : Fin r) : (F₁ a b c)⁻¹.val = (F₀ a b c)⁻¹.val := by
    have h1 : (F₁ a b c)⁻¹.val = (((1 : ℝ)⁻¹ : ℝ) : ℂ) • (F₀ a b c)⁻¹.val :=
      supportWhitening_smul_sq
        ((fusionGram_and_inversion_of_unitary hd₀ hχ₀ hNorm₀' hDist₀' hO₀_col hF₀t).1 a b c)
        ((fusionGram_and_inversion_of_unitary hd₁ hχ₁ hNorm₁' hDist₁' hO₁_col hF₁c).1 a b c)
        one_pos (by rw [hGramEq a b c, one_pow, Complex.ofReal_one, one_smul])
    simpa only [inv_one, Complex.ofReal_one, one_smul] using h1
  have hWFw_unit_eq (μ : Fin (Nf e e e)) (p₀' : Fin (χ₀ e * χ₀ e)) (q₀' : Fin (χ₀ e))
      (p₁' : Fin (χ₁ e * χ₁ e)) (q₁' : Fin (χ₁ e)) :
      WF₀w e e e μ p₀' q₀' = WF₁w e e e μ p₁' q₁' := by
    simp only [WF₀w, WF₁w, orthonormalizeFusionWF, fusionMultGaugeSynthesis, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun ν _ ↦
      congrArg₂ (· * ·) (congrFun (congrFun (hF_inv_eq e e e).symm ν) μ)
        (hWFc_unit_eq ν p₀' q₀' p₁' q₁')
  have hEq_tc : ActionLMatrixGaugeEquiv WF₀t VA₀u WA₀u WF₁c VA₁u WA₁u := by
    have hEq_t : ActionLMatrixGaugeEquiv WF₀t VA₀t WA₀t WF₁t VA₁t WA₁t := by
      simpa only [WF₀t, VA₀t, WA₀t, WF₁t, VA₁t, WA₁t, ActionLMatrixGaugeEquiv,
        actionLMatrix_virtualBondGauge] using hEq
    have hEq_c : ActionLMatrixGaugeEquiv WF₁t VA₁t WA₁t WF₁c VA₁t WA₁t :=
      actionLMatrixGaugeEquiv_coboundaryScale WF₁t VA₁t WA₁t β hβ
    exact ActionLMatrixGaugeEquiv.trans
      ⟨Gu₀, fun a b c x y z i j k μ ↦
        actionLMatrix_actionRegauge WF₀t VA₀t WA₀t Gu₀ a b c x y z i j k μ⟩
      ((hEq_t.trans hEq_c).trans (ActionLMatrixGaugeEquiv.symm
        ⟨Gu₁, fun a b c x y z i j k μ ↦
          actionLMatrix_actionRegauge WF₁c VA₁t WA₁t Gu₁ a b c x y z i j k μ⟩))
  have hEq_w : ActionLMatrixGaugeEquiv WF₀w VA₀u WA₀u WF₁w VA₁u WA₁u :=
    actionLMatrixGaugeEquiv_fusionMultGauge F₀ F₁ hF_inv_eq hEq_tc
  obtain ⟨hF₀w, hIsoF₀w⟩ := orthonormalizeFusion hd₀ hχ₀ hNorm₀' hDist₀' hO₀_col hF₀t
  obtain ⟨hF₁w, hIsoF₁w⟩ := orthonormalizeFusion hd₁ hχ₁ hNorm₁' hDist₁' hO₁_col hF₁c
  have hk_e : ∀ a : Fin r, Fin (Nf a (dual a) e) := fun a ↦ ⟨0, by rw [hN.apply_unit]; simp⟩
  have hPer₀' : MPOTensor.IsPeriodicAdjointFamily O₀' dual :=
    (exists_unitaryBondGauge_of_fusionRing_unitary hN.dual_dual hNorm₀' hO₀_col hχ₀_unit hO₀'_unit
      hF₀t hk_e).2
  have hPer₁' : MPOTensor.IsPeriodicAdjointFamily O₁' dual :=
    (exists_unitaryBondGauge_of_fusionRing_unitary hN.dual_dual hNorm₁' hO₁_col hχ₁_unit hO₁'_unit
      hF₁c hk_e).2
  obtain ⟨VA₀', WA₀', VA₁', WA₁', hA₀', hA₁', hL_w, hVA₀'_unit, hWA₀'_unit, hVA₁'_unit, hWA₁'_unit,
      -, -, -, -, Frec, -⟩ :=
    exists_weightedBNSWeakHopf_of_actionLMatrixGaugeEquiv hD₀ hD₁σ hχ₀ hNorm₀' hNorm₁' hDist₀'
      hM_pos hN hχ₀_unit hχ₁_unit hO₀'_unit hO₁'_unit hM_unit VF₀w WF₀w VF₁w WF₁w VA₀u WA₀u VA₁u
      WA₁u hVA₀u_unit hWA₀u_unit hVA₁u_unit hWA₁u_unit hWFw_unit_eq hF₀w hF₁w hA₀u hA₁u
      hO₀'_row hO₀_col hO₁'_row hO₁_col hIsoF₀w hIsoF₁w hGram₀ hGram₁σ hPer₀' hPer₁' hEq_w
  -- Un-whiten `W_w` back to `(VF₀t, WF₀t, VF₁c, WF₁c)` with identical `jointMPO`/`dualGauge`.
  have hL_orig : ∀ a b x y,
      actionLMatrix WF₀t VA₀' WA₀' a b x y = actionLMatrix WF₁c VA₁' WA₁' a b x y := by
    intro a b x y; ext ⟨z, i, j⟩ ⟨c, k, ρ⟩
    refine (sum_actionLMatrix_fusionMultGauge_mul WF₀t VA₀' WA₀' F₀ F₀ a b c rfl x y z i j k
      ρ).symm.trans (Eq.trans (Finset.sum_congr rfl fun μ _ ↦ ?_)
        (sum_actionLMatrix_fusionMultGauge_mul WF₁c VA₁' WA₁' F₁ F₀ a b c (hF_inv_eq a b c)
          x y z i j k ρ))
    exact congrArg (· * (F₀ a b c).val μ ρ) (congrFun (congrFun (hL_w a b x y) _) _)
  let Ww := JointMixedFusionData.ofWeightedFrobeniusReciprocity Frec
  let Worig : JointMixedFusionData r s d₀ d₁ D₀ D₁σ :=
    { Ww with
      VF₀ := VF₀t, WF₀ := WF₀t, VF₁ := VF₁c, WF₁ := WF₁c,
      hF₀ := hF₀t, hF₁ := hF₁c, hL := hL_orig }
  have hFmove₀t : SatisfiesFusionSynthesisFMove WF₀t F := by
    simpa only [one_mul, inv_one, one_smul] using
      satisfiesFusionSynthesisFMove_virtualBondGauge_coboundaryScale hFmove₀ X₀ (fun _ ↦ 1)
        (fun _ ↦ one_ne_zero)
  have hPhase' : IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁σ O₀' O₁' WF₀t WF₁c :=
    exists_multiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_weightedJointMixedFusionData hs Worig
      (Function.Involutive.bijective hN.dual_dual) hFmove₀t
      (satisfiesFusionSynthesisFMove_virtualBondGauge_coboundaryScale hFmove₁ X₁ β hβ)
  have hPhaseσ : IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁σ O₀ O₁ WF₀ WF₁ :=
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF.of_virtualBondGauge_coboundaryScale
      X₀ X₁ (fun _ ↦ 1) β (fun _ ↦ one_ne_zero) hβ (by simpa only [one_mul, inv_one, one_smul] using
        hPhase')
  exact IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF.of_reindex_right σ hPhaseσ

/-- **Complete unequal-bond bidirectional fixed-`F` multi-block phase classification:**
for any fusion ring `IsFusionRing Nf e dual`, any `s ≥ 1`, and arbitrary unequal block dimensions
`D₀, D₁ : Fin s → ℕ`, two endpoints with `IsBlockScalarPhysicalGram`, virtual-bond-unitarizable
normal pairwise-distinct MPOs with identity unit channel, shared `F`-symbols, and coboundary-aligned
transported fusion Gram lie in the same fixed-`F` phase if and only if their action `L`-matrices
are block-permutation-plus-`GL` gauge equivalent.
Source: GLM23, `arXiv:2203.12563v3`, §§3 & 5 (`defphase`, lines 517–605, 1240–1331, 1551–1777). -/
theorem isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_permGauge_of_blockScalarGram
    (X₀ : ∀ a, GL (Fin (χ₀ a)) ℂ) (X₁ : ∀ a, GL (Fin (χ₁ a)) ℂ)
    (hO₀_col : ∀ a i j,
      ∑ k, (virtualBondGaugeMPO (X₀ a) (O₀ a) (k, i))ᴴ * virtualBondGaugeMPO (X₀ a) (O₀ a) (k, j) =
        if i = j then 1 else 0)
    (hO₁_col : ∀ a i j,
      ∑ k, (virtualBondGaugeMPO (X₁ a) (O₁ a) (k, i))ᴴ * virtualBondGaugeMPO (X₁ a) (O₁ a) (k, j) =
        if i = j then 1 else 0)
    {κ : Fin r → ℝ} (hκ : ∀ a, 0 < κ a)
    (hGramF : ∀ a b c, fusionGramMatrix (virtualBondGaugeFusionSynthesis X₁ WF₁) a b c =
      (((κ a * κ b / κ c) ^ 2 : ℝ) : ℂ) •
        fusionGramMatrix (virtualBondGaugeFusionSynthesis X₀ WF₀) a b c) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ ↔
      ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ :=
  ⟨fun hPhase ↦ hPhase.actionLMatrixPermGaugeEquiv_of_hasMultiBlockHaarCointegral hs hD₀ hD₁
      hGram₀.wordTupleSpanTop_one hGram₁.wordTupleSpanTop_one hA₀ hA₁
      (hasMultiBlockHaarCointegral_of_virtualGauge_unitary_blockScalarGram hs hD₀ hχ₀ hN hGram₀
        hNorm₀ hDistinct₀ hχ₀_unit hO₀_unit hF₀ hA₀ X₀ hO₀_col),
   isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_of_blockScalarGram hs hD₀ hD₁ hχ₀ hχ₁ hN
      A₀ A₁ hGram₀ hGram₁ O₀ O₁ hNorm₀ hNorm₁ hDistinct₀ hDistinct₁ hχ₀_unit hχ₁_unit hO₀_unit
      hO₁_unit VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hF₀ hA₀ hF₁ hA₁ hFmove₀ hFmove₁ X₀ X₁ hO₀_col
      hO₁_col hκ hGramF⟩

/-- **Isometric-fusion specialization with zero fusion-Gram assumption:** for arbitrary unequal
block dimensions `D₀, D₁ : Fin s → ℕ`, virtual-bond-unitarizable normal distinct endpoint MPOs
whose gauge-transported fusion maps are isometric (`VF₀^t = (WF₀^t)ᴴ`, `VF₁^t = (WF₁^t)ᴴ`), and
`IsBlockScalarPhysicalGram`, fixed-`F` phase equivalence holds if and only if
`ActionLMatrixPermGaugeEquiv` holds.
Source: GLM23, `arXiv:2203.12563v3`, §§3 & 5. -/
theorem isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_permGauge_of_isometricFusion
    (X₀ : ∀ a, GL (Fin (χ₀ a)) ℂ) (X₁ : ∀ a, GL (Fin (χ₁ a)) ℂ)
    (hO₀_col : ∀ a i j,
      ∑ k, (virtualBondGaugeMPO (X₀ a) (O₀ a) (k, i))ᴴ * virtualBondGaugeMPO (X₀ a) (O₀ a) (k, j) =
        if i = j then 1 else 0)
    (hO₁_col : ∀ a i j,
      ∑ k, (virtualBondGaugeMPO (X₁ a) (O₁ a) (k, i))ᴴ * virtualBondGaugeMPO (X₁ a) (O₁ a) (k, j) =
        if i = j then 1 else 0)
    (hIsoF₀ : ∀ a b c μ, virtualBondGaugeFusionAnalysis X₀ VF₀ a b c μ =
      (virtualBondGaugeFusionSynthesis X₀ WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, virtualBondGaugeFusionAnalysis X₁ VF₁ a b c μ =
      (virtualBondGaugeFusionSynthesis X₁ WF₁ a b c μ)ᴴ) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ ↔
      ActionLMatrixPermGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ :=
  isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_permGauge_of_blockScalarGram
    hs hD₀ hD₁ hχ₀ hχ₁ hN A₀ A₁ hGram₀ hGram₁ O₀ O₁ hNorm₀ hNorm₁ hDistinct₀ hDistinct₁
    hχ₀_unit hχ₁_unit hO₀_unit hO₁_unit VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hF₀ hA₀ hF₁ hA₁
    hFmove₀ hFmove₁ X₀ X₁ hO₀_col hO₁_col (κ := fun _ ↦ 1) (fun _ ↦ one_pos)
    (fun a b c ↦ by
      simp [fusionGramMatrix_eq_one_of_isometric hχ₀
          (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₀ X₀) hIsoF₀,
        fusionGramMatrix_eq_one_of_isometric hχ₁
          (isBiorthogonalDecomposition_virtualBondGaugeFusion hF₁ X₁) hIsoF₁])

end UnequalBondPhaseClassification

section RepS3RegularPhaseCorollary

/-- The `Rep(S₃)` fusion table `repS3Mult` is a fusion ring with unit `0` and trivial duality
`id`. Source: GLM23, `arXiv:2203.12563v3`, §5. -/
theorem isFusionRing_repS3Mult : MPOTensor.IsFusionRing repS3Mult 0 id where
  assoc a b c f := by fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases f <;> decide
  isFusionUnit a b := by fin_cases a <;> fin_cases b <;> decide
  dual_dual _ := rfl
  apply_unit a b := by fin_cases a <;> fin_cases b <;> decide
  dual_anti a b c := by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Canonical `F`-symbols of the `Rep(S₃)` regular-module MPO representation `(repS3MPO, repS3CG)`.
Source: GLM23, `arXiv:2203.12563v3`, §§2 & 5. -/
def repS3RegularFSymbols : FusionFSymbols repS3Mult :=
  fusionFMatrix (fun a b c μ ↦ (repS3CG a b c μ)ᴴ) repS3CG

/-- `repS3CG` satisfies the fusion-synthesis `F`-move for `repS3RegularFSymbols`.
Source: GLM23, `arXiv:2203.12563v3`, §§2 & 5. -/
theorem satisfiesFusionSynthesisFMove_repS3CG :
    SatisfiesFusionSynthesisFMove repS3CG repS3RegularFSymbols :=
  satisfiesFusionSynthesisFMove_of_isNormal_separated repS3RegularFusionBase.hNorm₀
    repS3RegularFusionBase.hDim₀ repS3RegularFusionBase.hDistinct₀ _ _
    repS3RegularFusionBase.hF₀

/-- **Sharp separation from the equal-bond theorem:** the `Rep(S₃)` regular module
(`repS3Dim = (1, 2, 1)`) violates the equal-bond condition `hDimEq` because the `2`-dimensional
representation `1` maps the `1`-dimensional block `0` to the `2`-dimensional block `1`.
Source: GLM23, `arXiv:2203.12563v3`, §5. -/
theorem repS3Regular_not_equalBond :
    ¬ (∀ a x y, 0 < repS3Mult a x y → repS3Dim y = repS3Dim x) := by
  intro h; have h21 : (2 : ℕ) = 1 := h 1 0 1 (by decide); omega

/-- **Concrete unequal-bond `Rep(S₃)` regular-module fixed-`F` phase classification:**
the `Rep(S₃)` regular-module endpoint `(repS3Irrep, repS3MPO, repS3CG)` (`D = (1, 2, 1)`, strictly
outside the equal-bond theorem by `repS3Regular_not_equalBond`) lies in the same fixed-`F` phase as
any other `Rep(S₃)`-symmetric 3-block endpoint `(A₁, O₁, WF₁)` with arbitrary unequal bond
dimensions `D₁ : Fin 3 → ℕ`, `IsBlockScalarPhysicalGram`, column-unitary normal distinct `O₁`,
isometric fusion maps `VF₁ = WF₁ᴴ`, and `SatisfiesFusionSynthesisFMove WF₁ repS3RegularFSymbols` if
and only if their action `L`-matrices are block-permutation-plus-`GL` gauge equivalent.
Source: GLM23, `arXiv:2203.12563v3`, §5 and Appendix B. -/
theorem repS3Regular_isSamePhase_iff_actionLMatrixPermGaugeEquiv
    {d₁ : ℕ} {D₁ : Fin 3 → ℕ} {χ₁ : Fin 3 → ℕ} {M₁ : Fin 3 → Fin 3 → Fin 3 → ℕ}
    (hD₁ : ∀ x, 0 < D₁ x) (hχ₁ : ∀ a, 0 < χ₁ a)
    (A₁ : ∀ x : Fin 3, MPSTensor d₁ (D₁ x)) {γ₁ : Fin 3 → ℝ}
    (hGram₁ : IsBlockScalarPhysicalGram A₁ γ₁)
    (O₁ : ∀ a : Fin 3, MPOTensor d₁ (χ₁ a))
    (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a)) (hDistinct₁ : BlocksNotGaugePhaseEquiv O₁)
    (hχ₁_unit : χ₁ 0 = 1) (hO₁_unit : ∀ i j : Fin d₁, O₁ 0 (i, j) = if i = j then 1 else 0)
    (VF₁ : ∀ a b c, Fin (repS3Mult a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (repS3Mult a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin 3) × Fin (repS3Mult a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin 3) × Fin (M₁ a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hFmove₁ : SatisfiesFusionSynthesisFMove WF₁ repS3RegularFSymbols)
    (hO₁_col : ∀ a i j, ∑ k, (O₁ a (k, i))ᴴ * O₁ a (k, j) = if i = j then 1 else 0)
    (hIsoF₁ : ∀ a b c μ, VF₁ a b c μ = (WF₁ a b c μ)ᴴ) :
    IsSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF repS3RegularFSymbols
        repS3Irrep A₁ repS3MPO O₁ repS3CG WF₁ ↔
      ActionLMatrixPermGaugeEquiv repS3CG (fun a x y μ ↦ (repS3CG a x y μ)ᴴ) repS3CG
        WF₁ VA₁ WA₁ := by
  have hχ₀ : ∀ a, 0 < repS3Dim a := repS3RegularFusionBase.hDim₀
  have hO₀_col : ∀ a i j, ∑ k, (repS3MPO a (k, i))ᴴ * repS3MPO a (k, j) =
      if i = j then 1 else 0 := repS3RegularFrobeniusReciprocity.hO₀_col
  exact isSameMultiBlockFusionMPOPointwiseExactMPSPhaseWithF_iff_permGauge_of_isometricFusion
    (by decide : 0 < 3) repS3RegularFusionBase.hD₀ hD₁ hχ₀ hχ₁
    isFusionRing_repS3Mult repS3Irrep A₁ repS3Irrep_isBlockScalarPhysicalGram hGram₁ repS3MPO O₁
    repS3RegularFusionBase.hNorm₀ hNorm₁ repS3RegularFusionBase.hDistinct₀ hDistinct₁
    repS3RegularFusionBase.hχ₀_unit hχ₁_unit repS3RegularFusionBase.hO₀_unit hO₁_unit
    (fun a b c μ ↦ (repS3CG a b c μ)ᴴ) repS3CG (fun a x y μ ↦ (repS3CG a x y μ)ᴴ) repS3CG
    VF₁ WF₁ VA₁ WA₁ repS3RegularFusionBase.hF₀ repS3RegularFusionBase.hA₀ hF₁ hA₁
    satisfiesFusionSynthesisFMove_repS3CG hFmove₁ (fun _ ↦ 1) (fun _ ↦ 1)
    (fun a i j ↦ by
      have h : ∀ p, virtualBondGaugeMPO (1 : GL (Fin (repS3Dim a)) ℂ) (repS3MPO a) p =
          repS3MPO a p := fun p ↦ by simp [virtualBondGaugeMPO]
      simpa only [h] using hO₀_col a i j)
    (fun a i j ↦ by
      have h : ∀ p, virtualBondGaugeMPO (1 : GL (Fin (χ₁ a)) ℂ) (O₁ a) p = O₁ a p :=
        fun p ↦ by simp [virtualBondGaugeMPO]
      simpa only [h] using hO₁_col a i j)
    (fun a b c μ ↦ by
      change (1 : Matrix (Fin (repS3Dim c)) (Fin (repS3Dim c)) ℂ) * (repS3CG a b c μ)ᴴ *
          stackedBondMap (1 : Matrix (Fin (repS3Dim a)) (Fin (repS3Dim a)) ℂ)
            (1 : Matrix (Fin (repS3Dim b)) (Fin (repS3Dim b)) ℂ) =
        (stackedBondMap (1 : Matrix (Fin (repS3Dim a)) (Fin (repS3Dim a)) ℂ)
            (1 : Matrix (Fin (repS3Dim b)) (Fin (repS3Dim b)) ℂ) * repS3CG a b c μ *
          (1 : Matrix (Fin (repS3Dim c)) (Fin (repS3Dim c)) ℂ))ᴴ
      rw [stackedBondMap_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one])
    (fun a b c μ ↦ by
      change (1 : Matrix (Fin (χ₁ c)) (Fin (χ₁ c)) ℂ) * VF₁ a b c μ *
          stackedBondMap (1 : Matrix (Fin (χ₁ a)) (Fin (χ₁ a)) ℂ)
            (1 : Matrix (Fin (χ₁ b)) (Fin (χ₁ b)) ℂ) =
        (stackedBondMap (1 : Matrix (Fin (χ₁ a)) (Fin (χ₁ a)) ℂ)
            (1 : Matrix (Fin (χ₁ b)) (Fin (χ₁ b)) ℂ) * WF₁ a b c μ *
          (1 : Matrix (Fin (χ₁ c)) (Fin (χ₁ c)) ℂ))ᴴ
      rw [stackedBondMap_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
        hIsoF₁ a b c μ])

end RepS3RegularPhaseCorollary

end MPSTensor.MPOSymmetry
