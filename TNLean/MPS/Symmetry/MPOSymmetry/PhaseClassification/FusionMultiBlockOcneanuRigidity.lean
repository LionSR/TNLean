/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.UnitInterval
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockHaarCointegral

/-!
# Multi-block fusion-category local Ocneanu rigidity on the Haar coupled-pentagon locus

Proves infinitesimal and local Ocneanu rigidity, orbit clopenness, and path invariance for
multi-block solutions of `MultiBlockCoupledPentagon F`: exponential gauge orbit, Fréchet
derivatives, 4-line contracting homotopy (`ker dP = range dΦ`), local orbit openness via IFT,
orbit clopenness in `MultiBlockCoupledPentagonLocus F`, regauged-subsequence / continuous-path
invariance, and unitary endpoint gauge upgrade.
Source: GLM23, `arXiv:2203.12563v3`, §3 (lines 517–605) & §5; ENO05, Thm. 2.28.

**Scope restriction (multi-block Haar-cointegral locus):** The local rigidity, orbit
clopenness, and path-invariance theorems in this module require membership in
`MultiBlockHaarCoupledPentagonLocus` (covering all unitary and unitarizable multi-block
solutions); off-Haar solutions with nonvanishing canonical global dimension
(`HasNonzeroMultiBlockGlobalDim`) are established in `FusionMultiBlockCanonicalRigidity.lean`,
leaving only degenerate vanishing-dimension (`λ_t(L) = 0`) solutions open. Documented in
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section
open Filter Topology MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker
namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

private theorem sum_single_rig {α : Type*} [Fintype α] (a : α) (f : α → ℂ)
    (h : ∀ b, b ≠ a → f b = 0) : (∑ b, f b) = f a :=
  Finset.sum_eq_single a (fun b _ hb ↦ h b hb) (by simp)
private theorem sum2_comm_rig {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) : (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ x, ∑ y, f x y z :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
private theorem hasStrictFDerivAt_congr_deriv_mb {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {f' g' : E →L[ℂ] F} {x : E}
    (h : HasStrictFDerivAt f f' x) (hfg : f = g) (hd : ∀ v, f' v = g' v) :
    HasStrictFDerivAt g g' x := by
  subst hfg; rwa [show f' = g' from ContinuousLinearMap.ext hd] at h
section AbstractIFT
private theorem exists_open_nhds_subset_range_of_ker_eq_range
    {A E B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    [FiniteDimensional ℂ A] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [FiniteDimensional ℂ B]
    {Φ : A → E} {P : E → B} {dΦ : A →L[ℂ] E} {dP : E →L[ℂ] B}
    (hPΦ : ∀ a : A, P (Φ a) = 0) (hΦ : HasStrictFDerivAt Φ dΦ 0) (hP : HasStrictFDerivAt P dP (Φ 0))
    (hker : LinearMap.ker dP.toLinearMap = LinearMap.range dΦ.toLinearMap) :
    ∃ U : Set E, IsOpen U ∧ Φ 0 ∈ U ∧ ∀ y ∈ U, P y = 0 → ∃ a : A, Φ a = y := by
  obtain ⟨A₀, hA₀⟩ := Submodule.exists_isCompl (LinearMap.ker dΦ.toLinearMap)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.ker dP.toLinearMap)
  obtain ⟨B₁, hB₁⟩ := Submodule.exists_isCompl (LinearMap.range dP.toLinearMap)
  let π : B →L[ℂ] LinearMap.range dP.toLinearMap :=
    LinearMap.toContinuousLinearMap (Submodule.projectionOnto _ _ hB₁)
  have hΘ_inj : Function.Injective (fun p : A₀ × W ↦ dΦ p.1.val + p.2.val) := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨w₂, hw₂⟩⟩ h
    have hsub : dΦ (a₁ - a₂) + (w₁ - w₂) = 0 :=
      (by rw [map_sub]; abel : dΦ (a₁ - a₂) + (w₁ - w₂) = (dΦ a₁ + w₁) - (dΦ a₂ + w₂)).trans
        (sub_eq_zero.mpr h)
    have hw_eq : w₁ - w₂ = 0 := Submodule.disjoint_def.mp hW.disjoint _
      (by rw [hker]; exact ⟨-(a₁ - a₂), by
        change dΦ (-(a₁ - a₂)) = w₁ - w₂; rw [map_neg]; exact neg_eq_of_add_eq_zero_right hsub⟩)
      (W.sub_mem hw₁ hw₂)
    have ha_eq : a₁ - a₂ = 0 := Submodule.disjoint_def.mp hA₀.disjoint _
      (by change dΦ (a₁ - a₂) = 0; rw [hw_eq, add_zero] at hsub; exact hsub) (A₀.sub_mem ha₁ ha₂)
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp ha_eq)) (Subtype.ext (sub_eq_zero.mp hw_eq))
  have hΘ_surj : Function.Surjective (fun p : A₀ × W ↦ dΦ p.1.val + p.2.val) := fun v ↦ by
    obtain ⟨k, hk, w, hw, rfl⟩ := Submodule.mem_sup.mp (hW.sup_eq_top.symm ▸ Submodule.mem_top :
      v ∈ LinearMap.ker dP.toLinearMap ⊔ W)
    obtain ⟨x, hx⟩ := hker ▸ hk
    obtain ⟨x₀, hx₀, a, ha, rfl⟩ := Submodule.mem_sup.mp (hA₀.sup_eq_top.symm ▸ Submodule.mem_top :
      x ∈ LinearMap.ker dΦ.toLinearMap ⊔ A₀)
    exact ⟨(⟨a, ha⟩, ⟨w, hw⟩), by
      change dΦ a + w = k + w
      rw [show dΦ a = k by rw [← zero_add (dΦ a), ← show dΦ x₀ = 0 from hx₀, ← map_add]; exact hx]⟩
  let eΘ : (A₀ × W) ≃L[ℂ] E := (LinearEquiv.ofBijective
    { toFun := fun p ↦ dΦ p.1.val + p.2.val
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, RingHom.id_apply,
          smul_add] } ⟨hΘ_inj, hΘ_surj⟩).toContinuousLinearEquiv
  let eR : (A₀ × W) ≃L[ℂ] (A₀ × LinearMap.range dP.toLinearMap) := (LinearEquiv.prodCongr
    (LinearEquiv.refl ℂ A₀) (LinearEquiv.ofBijective
      { toFun := fun w ↦ ⟨dP w.val, w.val, rfl⟩
        map_add' := fun w₁ w₂ ↦ Subtype.ext (map_add dP w₁.val w₂.val)
        map_smul' := fun c w ↦ Subtype.ext (map_smul dP c w.val) }
      ⟨fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h ↦ Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp
          hW.disjoint _ (by change dP (w₁ - w₂) = 0; rw [map_sub]
                            exact sub_eq_zero.mpr (congrArg Subtype.val h)) (W.sub_mem hw₁ hw₂))),
       fun y ↦ by
         rcases y with ⟨_, x, rfl⟩
         obtain ⟨k, hk, w, hw, heq⟩ := Submodule.mem_sup.mp
           (hW.sup_eq_top.symm ▸ Submodule.mem_top : x ∈ LinearMap.ker dP.toLinearMap ⊔ W)
         exact ⟨⟨w, hw⟩, Subtype.ext (by
           change dP w = dP x; rw [← heq, map_add, show dP k = 0 from hk, zero_add])⟩⟩)
    ).toContinuousLinearEquiv
  let Θ : A₀ × W → E := fun p ↦ Φ p.1.val + p.2.val
  let R : A₀ × W → A₀ × LinearMap.range dP.toLinearMap := fun p ↦ (p.1, π (P (Θ p)))
  have hΘ_deriv : HasStrictFDerivAt Θ (eΘ : (A₀ × W) →L[ℂ] E) (0, 0) :=
    hasStrictFDerivAt_congr_deriv_mb ((hΦ.comp (0, 0) (A₀.subtypeL.comp
      (ContinuousLinearMap.fst ℂ A₀ W)).hasStrictFDerivAt).add
      (W.subtypeL.comp (ContinuousLinearMap.snd ℂ A₀ W)).hasStrictFDerivAt) rfl fun _ ↦ rfl
  have hR_deriv : HasStrictFDerivAt R
      (eR : (A₀ × W) →L[ℂ] (A₀ × LinearMap.range dP.toLinearMap)) (0, 0) := by
    have hP0 : HasStrictFDerivAt P dP (Θ (0, 0)) := by rwa [show Θ (0, 0) = Φ 0 by simp [Θ]]
    refine hasStrictFDerivAt_congr_deriv_mb
      ((ContinuousLinearMap.fst ℂ A₀ W).hasStrictFDerivAt.prodMk
        ((π.hasStrictFDerivAt.comp (Θ (0, 0)) hP0).comp (0, 0) hΘ_deriv)) rfl fun ⟨a, w⟩ ↦
      Prod.ext rfl (Subtype.ext (by
        change (π (dP (dΦ a.val + w.val)) : B) = dP w.val
        have hda : dΦ a.val ∈ LinearMap.ker dP.toLinearMap := hker ▸ ⟨a.val, rfl⟩
        rw [map_add, show dP (dΦ a.val) = 0 from hda, zero_add]
        exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hB₁ ⟨dP w.val, w.val,
                                    rfl⟩)))
  let fΘ := hΘ_deriv.toOpenPartialHomeomorph Θ; let fR := hR_deriv.toOpenPartialHomeomorph R
  have hnhds : fΘ.source ∩ fR.source ∈ 𝓝 ((0 : A₀), (0 : W)) :=
    (fΘ.open_source.inter fR.open_source).mem_nhds
      ⟨hΘ_deriv.mem_toOpenPartialHomeomorph_source, hR_deriv.mem_toOpenPartialHomeomorph_source⟩
  rw [nhds_prod_eq] at hnhds
  obtain ⟨tA, htA, tW, htW, hsub⟩ := Filter.mem_prod_iff.mp hnhds
  obtain ⟨VA, hVAtA, hVA_open, h0VA⟩ := mem_nhds_iff.mp htA
  obtain ⟨VW, hVWtW, hVW_open, h0VW⟩ := mem_nhds_iff.mp htW
  have hbox : VA ×ˢ VW ⊆ fΘ.source ∩ fR.source := (Set.prod_mono hVAtA hVWtW).trans hsub
  refine ⟨fΘ '' (VA ×ˢ VW), fΘ.isOpen_image_of_subset_source (hVA_open.prod hVW_open)
    (hbox.trans Set.inter_subset_left), ⟨(0, 0), ⟨h0VA, h0VW⟩, by simp [fΘ, Θ]⟩, ?_⟩
  rintro y ⟨⟨a, w⟩, ⟨ha, hw⟩, rfl⟩ hPy
  have hReq : fR (a, w) = fR (a, (0 : W)) :=
    (Prod.ext rfl (by change π (P (fΘ (a, w))) = 0; rw [hPy, map_zero]) : R (a, w) = (a, 0)).trans
      (Prod.ext rfl (by change π (P (Φ a.val + 0)) = 0; rw [add_zero, hPΦ a.val, map_zero]) :
        R (a, (0 : W)) = (a, 0)).symm
  have h0in : (a, (0 : W)) ∈ VA ×ˢ VW := ⟨ha, h0VW⟩
  have hw0 : w = 0 := congrArg Prod.snd (fR.injOn (hbox ⟨ha, hw⟩).2 (hbox h0in).2 hReq)
  exact ⟨a.val, by change Φ a.val = Θ (a, w); simp [Θ, hw0]⟩
end AbstractIFT

private local instance instFintypeMBTripleSeq {r s : ℕ} (M : Fin r → Fin s → Fin s → ℕ)
    (a b c : Fin r) (x y : Fin s) : Fintype (MultiBlockTripleSeqIdx M a b c x y) :=
  @Sigma.instFintype _ _ (fun _ ↦ @Sigma.instFintype _ _ (fun _ ↦ inferInstance) inferInstance)
    inferInstance
private local instance instFintypeMBLeftTree {r s : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ)
    (M : Fin r → Fin s → Fin s → ℕ) (a b c : Fin r) (x y : Fin s) :
    Fintype (MultiBlockLeftTree Nf M a b c x y) :=
  @Sigma.instFintype _ _ (fun _ ↦ @instFintypeProd _ _ _ inferInstance) inferInstance
private local instance instFintypeMBRightTree {r s : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ)
    (M : Fin r → Fin s → Fin s → ℕ) (a b c : Fin r) (x y : Fin s) :
    Fintype (MultiBlockRightTree Nf M a b c x y) :=
  @Sigma.instFintype _ _ (fun _ ↦ @instFintypeProd _ _ _ inferInstance) inferInstance

section AlgebraicContractingHomotopy
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
/-- Codomain space of the multi-block coupled-pentagon residual map `P`. -/
abbrev MultiBlockPentagonSpace (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ) :=
  ∀ idx : Fin r × Fin r × Fin r × Fin s × Fin s,
    Matrix (MultiBlockTripleSeqIdx M idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2)
      (MultiBlockRightTree Nf M idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2) ℂ
/-- Multi-block coupled-pentagon residual `LeftCompose * FBlock - RightCompose`. -/
def multiBlockCoupledPentagonResidual (F : FusionFSymbols Nf) (L : MultiBlockLSymbols Nf M) :
    MultiBlockPentagonSpace Nf M := fun ⟨a, b, c, x, y⟩ ↦
  multiBlockLeftCompose L a b c x y *ₘ multiBlockFBlock F a b c x y -
    multiBlockRightCompose L a b c x y
theorem multiBlockCoupledPentagonResidual_eq_zero_iff (F : FusionFSymbols Nf)
    (L : MultiBlockLSymbols Nf M) :
    multiBlockCoupledPentagonResidual F L = 0 ↔ MultiBlockCoupledPentagon F L := by
  rw [multiBlockCoupledPentagon_iff_leftCompose_mul_fBlock]
  exact ⟨fun h a b c x y ↦ sub_eq_zero.mp (congrFun h (a, b, c, x, y)),
    fun h ↦ by funext ⟨a, b, c, x, y⟩; exact sub_eq_zero.mpr (h a b c x y)⟩
private def mbOrbitDerivLM (L : MultiBlockLSymbols Nf M) :
    MultiBlockBlockAlg M →ₗ[ℂ] MultiBlockLSymbols Nf M :=
  { toFun := fun g a b x y ↦
      (multiBlockSeqGauge g 1 a b x y + multiBlockSeqGauge 1 g a b x y) *ₘ L a b x y -
        L a b x y *ₘ multiBlockFusDiag Nf g a b x y
    map_add' := fun g₁ g₂ ↦ funext fun a ↦ funext fun b ↦ funext fun x ↦ funext fun y ↦ by
      have h1 : multiBlockSeqGauge (g₁ + g₂) 1 a b x y = multiBlockSeqGauge g₁ 1 a b x y +
          multiBlockSeqGauge g₂ 1 a b x y := Matrix.ext fun _ _ ↦ by
        simp only [multiBlockSeqGauge, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      have h2 : multiBlockSeqGauge 1 (g₁ + g₂) a b x y = multiBlockSeqGauge 1 g₁ a b x y +
          multiBlockSeqGauge 1 g₂ a b x y := Matrix.ext fun _ _ ↦ by
        simp only [multiBlockSeqGauge, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      have h3 : multiBlockFusDiag Nf (g₁ + g₂) a b x y = multiBlockFusDiag Nf g₁ a b x y +
          multiBlockFusDiag Nf g₂ a b x y := Matrix.ext fun _ _ ↦ by
        simp only [multiBlockFusDiag, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
      rw [h1, h2, h3]; simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add]; abel
    map_smul' := fun c g ↦ funext fun a ↦ funext fun b ↦ funext fun x ↦ funext fun y ↦ by
      have h1 : multiBlockSeqGauge (c • g) 1 a b x y = c • multiBlockSeqGauge g 1 a b x y :=
        Matrix.ext fun _ _ ↦ by
          simp only [multiBlockSeqGauge, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
      have h2 : multiBlockSeqGauge 1 (c • g) a b x y = c • multiBlockSeqGauge 1 g a b x y :=
        Matrix.ext fun _ _ ↦ by
          simp only [multiBlockSeqGauge, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
      have h3 : multiBlockFusDiag Nf (c • g) a b x y = c • multiBlockFusDiag Nf g a b x y :=
        Matrix.ext fun _ _ ↦ by
          simp only [multiBlockFusDiag, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
          split_ifs <;> ring
      rw [h1, h2, h3]
      simp only [Pi.smul_apply, RingHom.id_apply, ← smul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_sub] }
private def mbPentDerivFun (F : FusionFSymbols Nf) (L δL : MultiBlockLSymbols Nf M) :
    MultiBlockPentagonSpace Nf M := fun ⟨a, b, c, x, y⟩ p q ↦
  (∑ v : Fin r, ∑ n : Fin (M v p.2.1 y), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c q.1),
    (δL a b p.2.1 y ⟨p.1, p.2.2.1, p.2.2.2.1⟩ ⟨v, n, η⟩ *
        L v c x y ⟨p.2.1, n, p.2.2.2.2⟩ ⟨q.1, q.2.1, χ'⟩ +
      L a b p.2.1 y ⟨p.1, p.2.2.1, p.2.2.2.1⟩ ⟨v, n, η⟩ *
        δL v c x y ⟨p.2.1, n, p.2.2.2.2⟩ ⟨q.1, q.2.1, χ'⟩) *
      F a b c q.1 ⟨v, η, χ'⟩ q.2.2) -
  ∑ l : Fin (M q.2.2.1 x p.1),
    (δL b c x p.1 ⟨p.2.1, p.2.2.2.1, p.2.2.2.2⟩ ⟨q.2.2.1, l, q.2.2.2.1⟩ *
        L a q.2.2.1 x y ⟨p.1, p.2.2.1, l⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩ +
      L b c x p.1 ⟨p.2.1, p.2.2.2.1, p.2.2.2.2⟩ ⟨q.2.2.1, l, q.2.2.2.1⟩ *
        δL a q.2.2.1 x y ⟨p.1, p.2.2.1, l⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩)
private def mbPentDerivLM (F : FusionFSymbols Nf) (L : MultiBlockLSymbols Nf M) :
    MultiBlockLSymbols Nf M →ₗ[ℂ] MultiBlockPentagonSpace Nf M :=
  { toFun := mbPentDerivFun F L
    map_add' := fun δ₁ δ₂ ↦ by
      funext ⟨a, b, c, x, y⟩; ext p q
      simp only [mbPentDerivFun, Pi.add_apply, Matrix.add_apply, add_mul, mul_add,
        Finset.sum_add_distrib]
      ring
    map_smul' := fun c₀ δ ↦ by
      funext ⟨a, b, c, x, y⟩; ext p q
      simp only [mbPentDerivFun, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
        mul_sub, Finset.mul_sum]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring) }
private theorem leftCompose_mul_fBlock_of_sum_mb (F : FusionFSymbols Nf) (a b c : Fin r)
    (x y : Fin s) (P Q : MultiBlockLSymbols Nf M)
    (A : Matrix (MultiBlockTripleSeqIdx M a b c x y) (MultiBlockLeftTree Nf M a b c x y) ℂ)
    (hA : ∀ p q, A p q = ∑ n : Fin (M q.2.2.1 p.2.1 y),
      P a b p.2.1 y ⟨p.1, p.2.2.1, p.2.2.2.1⟩ ⟨q.2.2.1, n, q.2.2.2.1⟩ *
        Q q.2.2.1 c x y ⟨p.2.1, n, p.2.2.2.2⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩)
    (p : MultiBlockTripleSeqIdx M a b c x y) (q : MultiBlockRightTree Nf M a b c x y) :
    (A *ₘ multiBlockFBlock F a b c x y) p q =
      ∑ v : Fin r, ∑ n : Fin (M v p.2.1 y), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c q.1),
        P a b p.2.1 y ⟨p.1, p.2.2.1, p.2.2.2.1⟩ ⟨v, n, η⟩ *
          Q v c x y ⟨p.2.1, n, p.2.2.2.2⟩ ⟨q.1, q.2.1, χ'⟩ *
          F a b c q.1 ⟨v, η, χ'⟩ q.2.2 := by
  simp only [Matrix.mul_apply, multiBlockFBlock, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [sum_single_rig q.1 _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [h, ↓reduceDIte, mul_zero]]
  simp only [↓reduceDIte]
  rw [sum_single_rig q.2.1 _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp only [h, ↓reduceIte, mul_zero]]
  simp only [↓reduceIte]
  refine Finset.sum_congr rfl fun v _ ↦ (Finset.sum_congr rfl fun η _ ↦
    Finset.sum_congr rfl fun χ' _ ↦ by rw [hA, Finset.sum_mul]).trans (sum2_comm_rig _)
/-- Left-two-leg embedding `P ↦ P ⊗ 1` from `MultiBlockExtPairAlg M` into
`MultiBlockExtTripleAlg M`. -/
def multiBlockTripleLeftEmbed (P : MultiBlockExtPairAlg M) : MultiBlockExtTripleAlg M :=
  fun a b c x ⟨y₁, z₁, w₁, i₁, j₁, k₁⟩ ⟨y₂, z₂, w₂, i₂, j₂, k₂⟩ ↦
    if hw : w₁ = w₂ then
      if cast (congrArg (fun u ↦ Fin (M c x u)) hw) k₁ = k₂ then
        P a b w₁ ⟨y₁, ⟨z₁, i₁, j₁⟩⟩
          ⟨y₂, ⟨z₂, i₂, cast (congrArg (fun u ↦ Fin (M b u z₂)) hw.symm) j₂⟩⟩
      else 0 else 0
/-- Right-two-leg embedding `P ↦ 1 ⊗ P` from `MultiBlockExtPairAlg M` into
`MultiBlockExtTripleAlg M`. -/
def multiBlockTripleRightEmbed (P : MultiBlockExtPairAlg M) : MultiBlockExtTripleAlg M :=
  fun a b c x ⟨y₁, z₁, w₁, i₁, j₁, k₁⟩ ⟨y₂, z₂, w₂, i₂, j₂, k₂⟩ ↦
    if hy : y₁ = y₂ then if hz : z₁ = z₂ then
      if cast (congrArg (fun u ↦ Fin (M a u y₂)) hz)
          (cast (congrArg (fun u ↦ Fin (M a z₁ u)) hy) i₁) = i₂ then
        P b c x ⟨z₁, ⟨w₁, j₁, k₁⟩⟩ ⟨z₂, ⟨w₂, j₂, k₂⟩⟩
      else 0 else 0 else 0
private def tripleBlockY (T : MultiBlockExtTripleAlg M) (a b c : Fin r) (x y : Fin s) :
    Matrix (MultiBlockTripleSeqIdx M a b c x y) (MultiBlockTripleSeqIdx M a b c x y) ℂ :=
  fun p q ↦ T a b c x ⟨y, p⟩ ⟨y, q⟩
private theorem sum_contract_kl_mb {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (a b : Fin r) (x y : Fin s)
    (v₀ : Fin r) (η₀ : Fin (Nf a b v₀))
    (A : (v : Fin r) → Fin (Nf a b v) → Fin (M v x y) → ℂ) (B : Fin (M v₀ x y) → ℂ) :
    (∑ z : Fin s, ∑ i : Fin (M a z y), ∑ j : Fin (M b x z),
      (∑ v, ∑ η, ∑ n', A v η n' * K a b x y ⟨v, n', η⟩ ⟨z, i, j⟩) *
      (∑ n₂ : Fin (M v₀ x y), L a b x y ⟨z, i, j⟩ ⟨v₀, n₂, η₀⟩ * B n₂)) =
    ∑ n' : Fin (M v₀ x y), A v₀ η₀ n' * B n' := by
  let AR : Matrix (Fin 1) (FusionActionMultiplicity Nf M a b x y) ℂ := fun _ q ↦ A q.1 q.2.2 q.2.1
  let BC : Matrix (FusionActionMultiplicity Nf M a b x y) (Fin 1) ℂ := fun q _ ↦
    if hv : q.1 = v₀ then if q.2.2 = hv ▸ η₀ then B (hv ▸ q.2.1) else 0 else 0
  have hmat0 : (AR *ₘ K a b x y) *ₘ (L a b x y *ₘ BC) = AR *ₘ BC := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K a b x y), hKL, Matrix.one_mul]
  have hLHS : ((AR *ₘ K a b x y) *ₘ (L a b x y *ₘ BC)) 0 0 =
      ∑ z, ∑ i, ∑ j, (∑ v, ∑ η, ∑ n', A v η n' * K a b x y ⟨v, n', η⟩ ⟨z, i, j⟩) *
        (∑ n₂, L a b x y ⟨z, i, j⟩ ⟨v₀, n₂, η₀⟩ * B n₂) := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ congrArg₂ (· * ·)
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm) ?_
    rw [sum_single_rig v₀ _ fun _ hv ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp only [BC, hv, ↓reduceDIte, mul_zero]]; simp only [BC, ↓reduceDIte]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [sum_single_rig η₀ _ fun _ hη ↦ by simp only [hη, ↓reduceIte, mul_zero]]
      simp only [↓reduceIte]
  have hRHS : (AR *ₘ BC) 0 0 = ∑ n', A v₀ η₀ n' * B n' := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [sum_single_rig v₀ _ fun _ hv ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp only [BC, hv, ↓reduceDIte, mul_zero]]; simp only [BC, ↓reduceDIte]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [sum_single_rig η₀ _ fun _ hη ↦ by simp only [hη, ↓reduceIte, mul_zero]]
      simp only [AR, ↓reduceIte]
  exact hLHS.symm.trans ((congrFun (congrFun hmat0 0) 0).trans hRHS)
private theorem coupledPentagonDeriv_eq_cocycle_mul_rightCompose_mb {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (hPent : MultiBlockCoupledPentagon F L)
    (δL : MultiBlockLSymbols Nf M) (a b c : Fin r) (x y : Fin s) :
    let Ψ : MultiBlockExtPairAlg M := fun d e u p q ↦
      if hy : p.1 = q.1 then (δL d e u p.1 *ₘ K d e u p.1) p.2 (hy ▸ q.2) else 0
    mbPentDerivFun F L δL (a, b, c, x, y) =
      tripleBlockY (multiBlockTripleLeftEmbed Ψ + multiBlockExtCoprodLeft L K Ψ -
        multiBlockTripleRightEmbed Ψ - multiBlockExtCoprodRight L K Ψ) a b c x y *ₘ
          multiBlockRightCompose L a b c x y := by
  intro Ψ
  have hΨL : ∀ d e u v, (δL d e u v *ₘ K d e u v) *ₘ L d e u v = δL d e u v := fun d e u v ↦ by
    rw [Matrix.mul_assoc, hKL, Matrix.mul_one]
  have hPentMat := (multiBlockCoupledPentagon_iff_leftCompose_mul_fBlock F L).mp hPent a b c x y
  have hL1 : ∀ p q, (tripleBlockY (multiBlockTripleLeftEmbed Ψ) a b c x y *ₘ
        multiBlockLeftCompose L a b c x y) p q =
      ∑ n : Fin (M q.2.2.1 p.2.1 y),
        δL a b p.2.1 y ⟨p.1, p.2.2.1, p.2.2.2.1⟩ ⟨q.2.2.1, n, q.2.2.2.1⟩ *
          L q.2.2.1 c x y ⟨p.2.1, n, p.2.2.2.2⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩ := by
    rintro ⟨z₀, w₀, i₀, j₀, k₀⟩ ⟨e₀, l₀, ⟨v₀, η₀, χ₀⟩⟩
    simp only [Matrix.mul_apply, tripleBlockY, multiBlockTripleLeftEmbed, multiBlockLeftCompose,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext z₁
      rw [sum_single_rig w₀ _ fun _ hw ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp only [Ne.symm hw, ↓reduceDIte, zero_mul]]
      simp only [↓reduceDIte]
      arg 2; ext i₁; arg 2; ext j₁
      rw [sum_single_rig k₀ _ fun _ hk ↦ by simp only [cast_eq, Ne.symm hk, ↓reduceIte, zero_mul]]
      simp only [cast_eq, ↓reduceIte, Ψ, ↓reduceDIte, Finset.mul_sum]
    refine ((Finset.sum_congr rfl fun _ _ ↦ sum2_comm_rig _).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun n _ ↦ ?_)
    conv_rhs => rw [← hΨL a b w₀ y]
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_mul,
      mul_assoc]
  have hL2 : ∀ p q, (tripleBlockY (multiBlockExtCoprodLeft L K Ψ) a b c x y *ₘ
        multiBlockLeftCompose L a b c x y) p q =
      ∑ n : Fin (M q.2.2.1 p.2.1 y),
        L a b p.2.1 y ⟨p.1, p.2.2.1, p.2.2.2.1⟩ ⟨q.2.2.1, n, q.2.2.2.1⟩ *
          δL q.2.2.1 c x y ⟨p.2.1, n, p.2.2.2.2⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩ := by
    rintro ⟨z₀, w₀, i₀, j₀, k₀⟩ ⟨e₀, l₀, ⟨v₀, η₀, χ₀⟩⟩
    simp only [Matrix.mul_apply, tripleBlockY, multiBlockExtCoprodLeft, multiBlockLeftCompose,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext w₁
      rw [Finset.sum_congr rfl fun _ _ ↦ sum2_comm_rig _, Finset.sum_comm]
      arg 2; ext k₁
      conv =>
        arg 2; ext z₁; arg 2; ext i₁; arg 2; ext j₁; arg 1; arg 2; ext v; arg 2; ext η
        rw [Finset.sum_comm]
        arg 2; ext n'
        simp only [Ψ, ↓reduceDIte, ← Finset.sum_mul]
      rw [sum_contract_kl_mb hKL a b w₁ y v₀ η₀]
    simp_rw [Finset.sum_mul]
    refine ((Finset.sum_congr rfl fun _ _ ↦ (sum2_comm_rig _).trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun n _ ↦ ?_)
    conv_rhs =>
      rw [← hΨL v₀ c x y, Matrix.mul_apply]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  ext ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩
  have hFmul : ∀ (A : Matrix (MultiBlockTripleSeqIdx M a b c x y)
        (MultiBlockTripleSeqIdx M a b c x y) ℂ),
      A *ₘ multiBlockRightCompose L a b c x y =
        (A *ₘ multiBlockLeftCompose L a b c x y) *ₘ multiBlockFBlock F a b c x y := fun _ ↦ by
    rw [← hPentMat, ← Matrix.mul_assoc]
  have hT1 := (congrFun (congrFun (hFmul (tripleBlockY (multiBlockTripleLeftEmbed Ψ) a b c x y))
      ⟨z, w, i, j, k⟩) ⟨e, l', ⟨f, μ, ν⟩⟩).trans
    (leftCompose_mul_fBlock_of_sum_mb F a b c x y δL L _ hL1 ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩)
  have hT2 := (congrFun (congrFun (hFmul (tripleBlockY (multiBlockExtCoprodLeft L K Ψ) a b c x y))
      ⟨z, w, i, j, k⟩) ⟨e, l', ⟨f, μ, ν⟩⟩).trans
    (leftCompose_mul_fBlock_of_sum_mb F a b c x y L δL _ hL2 ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩)
  have hT3 : (tripleBlockY (multiBlockTripleRightEmbed Ψ) a b c x y *ₘ
        multiBlockRightCompose L a b c x y)
        ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩ =
      ∑ l : Fin (M f x z), δL b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ * L a f x y ⟨z, i, l⟩ ⟨e, l', ν⟩ := by
    simp only [Matrix.mul_apply, tripleBlockY, multiBlockTripleRightEmbed, multiBlockRightCompose,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [sum_single_rig z _ fun _ hz ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [↓reduceDIte, Ne.symm hz, zero_mul]]
    simp only [↓reduceDIte, cast_eq]
    conv_lhs =>
      arg 2; ext w₁
      rw [sum_single_rig i _ fun _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [Ne.symm hi, ↓reduceIte, zero_mul]]
      simp only [↓reduceIte, Ψ, ↓reduceDIte, Finset.mul_sum]
    refine ((Finset.sum_congr rfl fun _ _ ↦ sum2_comm_rig _).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun l _ ↦ ?_)
    conv_rhs => rw [← hΨL b c x z]
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.sum_mul,
      mul_assoc]
  have hT4 : (tripleBlockY (multiBlockExtCoprodRight L K Ψ) a b c x y *ₘ
        multiBlockRightCompose L a b c x y) ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩ =
      ∑ l : Fin (M f x z), L b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ * δL a f x y ⟨z, i, l⟩ ⟨e, l', ν⟩ := by
    simp only [Matrix.mul_apply, tripleBlockY, multiBlockExtCoprodRight, multiBlockRightCompose,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext z₁
      rw [Finset.sum_comm]
      arg 2; ext i₁
      conv =>
        arg 2; ext w₁; arg 2; ext j₁; arg 2; ext k₁; arg 1; arg 2; ext f₁; arg 2; ext μ₁
        rw [Finset.sum_comm]
        arg 2; ext l₁
        simp only [Ψ, ↓reduceDIte, ← Finset.sum_mul]
      rw [sum_contract_kl_mb hKL b c x z₁ f μ]
    simp_rw [Finset.sum_mul]
    refine ((Finset.sum_congr rfl fun _ _ ↦ sum2_comm_rig _).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun l _ ↦ ?_)
    conv_rhs =>
      rw [← hΨL a f x y, Matrix.mul_apply]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only at hT1 hT2
  change mbPentDerivFun F L δL (a, b, c, x, y) ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩ =
    ((tripleBlockY (multiBlockTripleLeftEmbed Ψ) a b c x y +
        tripleBlockY (multiBlockExtCoprodLeft L K Ψ) a b c x y -
        tripleBlockY (multiBlockTripleRightEmbed Ψ) a b c x y -
        tripleBlockY (multiBlockExtCoprodRight L K Ψ) a b c x y) *ₘ
      multiBlockRightCompose L a b c x y) ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩
  rw [mbPentDerivFun]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply, hT1, hT2, hT3, hT4,
    add_mul, Finset.sum_add_distrib]
  ring
private theorem multiBlockExtCocycle_of_mbPentDerivFun_eq_zero {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) {δL : MultiBlockLSymbols Nf M}
    (hker : mbPentDerivFun F L δL = 0) :
    let Ψ : MultiBlockExtPairAlg M := fun d e u p q ↦
      if hy : p.1 = q.1 then (δL d e u p.1 *ₘ K d e u p.1) p.2 (hy ▸ q.2) else 0
    multiBlockTripleLeftEmbed Ψ + multiBlockExtCoprodLeft L K Ψ =
      multiBlockTripleRightEmbed Ψ + multiBlockExtCoprodRight L K Ψ := by
  intro Ψ; funext a b c x; ext ⟨y, p₀⟩ ⟨y', q₀⟩
  by_cases hy : y = y'
  · subst hy
    have h0 : mbPentDerivFun F L δL (a, b, c, x, y) = 0 := congrFun hker (a, b, c, x, y)
    rw [coupledPentagonDeriv_eq_cocycle_mul_rightCompose_mb hKL hPent δL a b c x y] at h0
    have hmul := congrArg (fun A ↦ A *ₘ multiBlockRightComposeInv K a b c x y) h0
    rw [Matrix.zero_mul, Matrix.mul_assoc, multiBlockRightCompose_mul_inv hLK,
      Matrix.mul_one] at hmul
    have hent := congrFun (congrFun hmul p₀) q₀
    simp only [tripleBlockY, Pi.sub_apply, Pi.add_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.zero_apply] at hent
    exact sub_eq_zero.mp ((sub_add_eq_sub_sub ..).trans hent)
  · rcases p₀ with ⟨z₁, w₁, i₁, j₁, k₁⟩; rcases q₀ with ⟨z₂, w₂, i₂, j₂, k₂⟩
    simp only [Pi.add_apply, Matrix.add_apply, multiBlockTripleLeftEmbed, multiBlockExtCoprodLeft,
      multiBlockTripleRightEmbed, multiBlockExtCoprodRight, Ψ, hy, ↓reduceDIte, mul_zero, zero_mul,
      Finset.sum_const_zero, ite_self, add_zero]; split_ifs <;> rfl
end AlgebraicContractingHomotopy

section RigidityCalculus
open scoped Matrix.Norms.Frobenius
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
/-- Global exponential gauge transformation `X ↦ (exp X_{a,x,y})` in `∏ GL(M_{a,x}^y, ℂ)`. -/
def multiBlockExpGL (X : MultiBlockBlockAlg M) :
    ∀ (a : Fin r) (x y : Fin s), GL (Fin (M a x y)) ℂ := fun a x y ↦
  { val := NormedSpace.exp (X a x y), inv := NormedSpace.exp (-X a x y)
    val_inv := (NormedSpace.exp_add_of_commute (x := X a x y) (y := -X a x y)
      (Commute.neg_right rfl)).symm.trans (by rw [add_neg_cancel, NormedSpace.exp_zero])
    inv_val := (NormedSpace.exp_add_of_commute (x := -X a x y) (y := X a x y)
      (Commute.neg_left rfl)).symm.trans (by rw [neg_add_cancel, NormedSpace.exp_zero]) }
/-- Exponential gauge orbit map `Φ_L(X) = regaugeMultiBlockLSymbols (multiBlockExpGL X) L`. -/
def multiBlockOrbitMap (L : MultiBlockLSymbols Nf M) (X : MultiBlockBlockAlg M) :
    MultiBlockLSymbols Nf M := regaugeMultiBlockLSymbols (multiBlockExpGL X) L
theorem multiBlockOrbitMap_zero (L : MultiBlockLSymbols Nf M) : multiBlockOrbitMap L 0 = L := by
  funext a b x y; rw [multiBlockOrbitMap, regaugeMultiBlockLSymbols_eq_gauge_mul_diag,
    show (fun c u v ↦ (multiBlockExpGL (0 : MultiBlockBlockAlg M) c u v).val) = 1 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [multiBlockExpGL],
    show (fun c u v ↦ ((multiBlockExpGL (0 : MultiBlockBlockAlg M) c u v)⁻¹).val) = 1 from
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp [multiBlockExpGL],
    multiBlockSeqGauge_one, multiBlockFusDiag_one, Matrix.one_mul, Matrix.mul_one]
private abbrev NCLM_MB (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] := E →L[ℂ] F
private def toCLM_MB {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E →ₗ[ℂ] F) : NCLM_MB E F :=
  f.toContinuousLinearMap
private def evalMBBlockCLM (d : Fin r) (x y : Fin s) (u v : Fin (M d x y)) :
    NCLM_MB (MultiBlockBlockAlg M) ℂ :=
  toCLM_MB { toFun := fun g ↦ g d x y u v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private theorem evalMBBlockCLM_apply (d : Fin r) (x y : Fin s) (u v : Fin (M d x y))
    (g : MultiBlockBlockAlg M) : evalMBBlockCLM d x y u v g = g d x y u v := rfl
private def evalMBLSymCLM (a b : Fin r) (x y : Fin s) (p : SequentialActionMultiplicity M a b x y)
    (q : FusionActionMultiplicity Nf M a b x y) : NCLM_MB (MultiBlockLSymbols Nf M) ℂ :=
  toCLM_MB
    { toFun := fun δL ↦ δL a b x y p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private theorem evalMBLSymCLM_apply (a b : Fin r) (x y : Fin s)
    (p : SequentialActionMultiplicity M a b x y) (q : FusionActionMultiplicity Nf M a b x y)
    (δL : MultiBlockLSymbols Nf M) : evalMBLSymCLM a b x y p q δL = δL a b x y p q := rfl
/-- Infinitesimal multi-block gauge orbit derivative
`dΦ_L(g)_{a,b,x,y} = (seqGauge g 1 + seqGauge 1 g) L - L fusDiag(g)`. -/
def multiBlockOrbitDeriv (L : MultiBlockLSymbols Nf M) :
    MultiBlockBlockAlg M →L[ℂ] MultiBlockLSymbols Nf M := toCLM_MB (mbOrbitDerivLM L)
/-- Linearization `dP_L` of the multi-block coupled-pentagon residual map at `L`. -/
def multiBlockCoupledPentagonDeriv (F : FusionFSymbols Nf) (L : MultiBlockLSymbols Nf M) :
    MultiBlockLSymbols Nf M →L[ℂ] MultiBlockPentagonSpace Nf M := toCLM_MB (mbPentDerivLM F L)
private theorem hasStrictFDerivAt_univ_sum_mb {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι]
    {f : ι → E → ℂ} {f' : ι → E →L[ℂ] ℂ} {x : E}
    (hf : ∀ i : ι, HasStrictFDerivAt (f i) (f' i) x) :
    HasStrictFDerivAt (fun y ↦ ∑ i : ι, f i y) (∑ i : ι, f' i) x := by
  classical
  have hgen : ∀ t : Finset ι, HasStrictFDerivAt (fun y ↦ ∑ i ∈ t, f i y) (∑ i ∈ t, f' i) x :=
    Finset.induction (by simpa using hasStrictFDerivAt_const (0 : ℂ) x)
      fun i t hi ih ↦ by simp only [Finset.sum_insert hi]; exact (hf i).add ih
  exact hgen Finset.univ
private theorem hasStrictFDerivAt_trilin_sum3_mb {E ι₁ ι₂ ι₃ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    {f : ι₁ → E → ℂ} {f' : ι₁ → E →L[ℂ] ℂ} {g : ι₂ → E → ℂ} {g' : ι₂ → E →L[ℂ] ℂ}
    {h : ι₃ → E → ℂ} {h' : ι₃ → E →L[ℂ] ℂ} {x : E}
    (hf : ∀ i, HasStrictFDerivAt (f i) (f' i) x) (hg : ∀ j, HasStrictFDerivAt (g j) (g' j) x)
    (hh : ∀ k, HasStrictFDerivAt (h k) (h' k) x) (c : ι₁ → ι₂ → ι₃ → ℂ) :
    HasStrictFDerivAt (fun y ↦ ∑ i, ∑ j, ∑ k, f i y * g j y * h k y * c i j k)
      (∑ i, ∑ j, ∑ k, c i j k • ((f i x * g j x) • h' k +
        h k x • (f i x • g' j + g j x • f' i))) x :=
  hasStrictFDerivAt_univ_sum_mb fun i ↦ hasStrictFDerivAt_univ_sum_mb fun j ↦
    hasStrictFDerivAt_univ_sum_mb fun k ↦ (((hf i).mul (hg j)).mul (hh k)).mul_const (c i j k)
private theorem hasStrictFDerivAt_bilin_diff4_mb {E ι₁ κ : Type*} {ι₂ ι₃ ι₄ : ι₁ → Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype ι₁] [Fintype κ]
    [∀ a, Fintype (ι₂ a)] [∀ a, Fintype (ι₃ a)] [∀ a, Fintype (ι₄ a)]
    (f : ∀ a, ι₂ a → ι₃ a → E →L[ℂ] ℂ) (g : ∀ a, ι₂ a → ι₄ a → E →L[ℂ] ℂ)
    (w : ∀ a, ι₃ a → ι₄ a → ℂ) (u v : κ → E →L[ℂ] ℂ) (x : E) :
    HasStrictFDerivAt
      (fun y ↦ (∑ a, ∑ b, ∑ c, ∑ d, f a b c y * g a b d y * w a c d) - ∑ l, u l y * v l y)
      ((∑ a, ∑ b, ∑ c, ∑ d, w a c d • (f a b c x • g a b d + g a b d x • f a b c)) -
        ∑ l, (u l x • v l + v l x • u l)) x :=
  (hasStrictFDerivAt_univ_sum_mb fun a ↦ hasStrictFDerivAt_univ_sum_mb fun b ↦
    hasStrictFDerivAt_univ_sum_mb fun c ↦ hasStrictFDerivAt_univ_sum_mb fun d ↦
      ((f a b c).hasStrictFDerivAt.mul (g a b d).hasStrictFDerivAt).mul_const (w a c d)).sub
    (hasStrictFDerivAt_univ_sum_mb fun l ↦ (u l).hasStrictFDerivAt.mul (v l).hasStrictFDerivAt)
private theorem hasStrictFDerivAt_of_equiv_fun_mb {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [Finite ι]
    (e : F ≃ₗ[ℂ] (ι → ℂ)) {f : E → F} {f' : E →L[ℂ] F} {x₀ : E}
    (h : ∀ i : ι, HasStrictFDerivAt (fun y ↦ e (f y) i)
      (toCLM_MB { toFun := fun v ↦ e (f' v) i, map_add' := fun _ _ ↦ by simp,
                  map_smul' := fun _ _ ↦ by simp }) x₀) :
    HasStrictFDerivAt f f' x₀ := by
  let _ := Fintype.ofFinite ι
  let eC : F ≃L[ℂ] (ι → ℂ) := e.toContinuousLinearEquiv
  exact hasStrictFDerivAt_congr_deriv_mb (eC.symm.hasStrictFDerivAt.comp x₀
    (hasStrictFDerivAt_pi' (Φ' := (eC : F →L[ℂ] (ι → ℂ)).comp f').mpr fun i ↦
      hasStrictFDerivAt_congr_deriv_mb (h i) rfl fun _ ↦ rfl))
    (funext fun y ↦ e.symm_apply_apply (f y)) fun v ↦ e.symm_apply_apply (f' v)
/-- Strict Fréchet differentiability of `multiBlockOrbitMap L` at `0`. -/
theorem hasStrictFDerivAt_multiBlockOrbitMap (L : MultiBlockLSymbols Nf M) :
    HasStrictFDerivAt (multiBlockOrbitMap L) (multiBlockOrbitDeriv L) 0 := by
  have hExp : ∀ (d : Fin r) (u v : Fin s) (p q : Fin (M d u v)),
      HasStrictFDerivAt (fun X : MultiBlockBlockAlg M ↦ (NormedSpace.exp (X d u v)) p q)
        (evalMBBlockCLM d u v p q) 0 := fun d u v p q ↦ by
    let ev : NCLM_MB (Matrix (Fin (M d u v)) (Fin (M d u v)) ℂ) ℂ :=
      toCLM_MB { toFun := fun A ↦ A p q, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let pr : NCLM_MB (MultiBlockBlockAlg M) (Matrix (Fin (M d u v)) (Fin (M d u v)) ℂ) :=
      toCLM_MB { toFun := fun X ↦ X d u v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact hasStrictFDerivAt_congr_deriv_mb ((ev.hasStrictFDerivAt.comp 0
      (hasStrictFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Matrix (Fin (M d u v)) (Fin (M d u v)) ℂ))).comp 0
      pr.hasStrictFDerivAt) rfl fun _ ↦ rfl
  have hExpNeg : ∀ (d : Fin r) (u v : Fin s) (p q : Fin (M d u v)),
      HasStrictFDerivAt (fun X : MultiBlockBlockAlg M ↦ (NormedSpace.exp (-X d u v)) p q)
        (-evalMBBlockCLM d u v p q) 0 := fun d u v p q ↦ by
    let negId : NCLM_MB (MultiBlockBlockAlg M) (MultiBlockBlockAlg M) := -ContinuousLinearMap.id ℂ _
    exact hasStrictFDerivAt_congr_deriv_mb
      (((map_zero negId) ▸ hExp d u v p q).comp 0 negId.hasStrictFDerivAt)
      rfl fun g ↦ map_neg (evalMBBlockCLM d u v p q) g
  have hexp0 : ∀ d u v (p q : Fin (M d u v)),
      (NormedSpace.exp ((0 : MultiBlockBlockAlg M) d u v)) p q = (1 : Matrix _ _ ℂ) p q :=
    fun d u v p q ↦ congrFun (congrFun (NormedSpace.exp_zero
      (𝔸 := Matrix (Fin (M d u v)) (Fin (M d u v)) ℂ)) p) q
  have hexpN0 : ∀ d u v (p q : Fin (M d u v)),
      (NormedSpace.exp (-(0 : MultiBlockBlockAlg M) d u v)) p q = (1 : Matrix _ _ ℂ) p q :=
    fun d u v p q ↦ by simp only [Pi.zero_apply, neg_zero]; exact hexp0 d u v p q
  let eL : MultiBlockLSymbols Nf M ≃ₗ[ℂ]
      ((idx : (a : Fin r) × (b : Fin r) × (x : Fin s) × (y : Fin s) ×
        SequentialActionMultiplicity M a b x y × FusionActionMultiplicity Nf M a b x y) → ℂ) :=
    { toFun := fun A ⟨a, b, x, y, p, q⟩ ↦ A a b x y p q
      invFun := fun g a b x y p q ↦ g ⟨a, b, x, y, p, q⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine hasStrictFDerivAt_of_equiv_fun_mb eL fun ⟨a, b, x, y, ⟨z, i, j⟩, ⟨c, k, μ⟩⟩ ↦ ?_
  have hsum := hasStrictFDerivAt_trilin_sum3_mb (hExp a z y i) (hExp b x z j)
    (fun k' ↦ hExpNeg c x y k' k) (fun i' j' k' ↦ L a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩)
  refine hasStrictFDerivAt_congr_deriv_mb hsum rfl fun g ↦ ?_
  simp only [sum_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, hexp0, hexpN0,
    evalMBBlockCLM_apply]
  change _ = ((multiBlockSeqGauge g 1 a b x y + multiBlockSeqGauge 1 g a b x y) *ₘ L a b x y -
      L a b x y *ₘ multiBlockFusDiag Nf g a b x y) ⟨z, i, j⟩ ⟨c, k, μ⟩
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, multiBlockSeqGauge,
    multiBlockFusDiag, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [sum_single_rig z _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp only [Ne.symm h, ↓reduceDIte, zero_add, zero_mul],
    sum_single_rig c _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp only [h, ↓reduceDIte, mul_zero]]
  simp only [↓reduceDIte]
  rw [show (∑ k', ∑ μ₁, L a b x y ⟨z, i, j⟩ ⟨c, k', μ₁⟩ * if μ₁ = μ then g c x y k' k else 0) =
      ∑ k', L a b x y ⟨z, i, j⟩ ⟨c, k', μ⟩ * g c x y k' k from
    Finset.sum_congr rfl fun _ _ ↦ by
      rw [sum_single_rig μ _ fun _ h ↦ by simp only [h, ↓reduceIte, mul_zero]]
      simp only [↓reduceIte]]
  simp_rw [show ∀ (i' : Fin (M a z y)) (j' : Fin (M b x z)) (k' : Fin (M c x y)),
      L a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩ *
        ((1 : Matrix _ _ ℂ) i i' * (1 : Matrix _ _ ℂ) j j' * -g c x y k' k +
          (1 : Matrix _ _ ℂ) k' k * ((1 : Matrix _ _ ℂ) i i' * g b x z j j' +
            (1 : Matrix _ _ ℂ) j j' * g a z y i i')) =
      (g a z y i i' * (1 : Matrix _ _ ℂ) j j' + (1 : Matrix _ _ ℂ) i i' * g b x z j j') *
          (1 : Matrix _ _ ℂ) k' k * L a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩ -
        (1 : Matrix _ _ ℂ) i i' * (1 : Matrix _ _ ℂ) j j' *
          (L a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩ * g c x y k' k) from fun _ _ _ ↦ by ring,
    Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_) ?_
  · rw [sum_single_rig k _ fun _ h ↦ by simp only [Matrix.one_apply_ne h, mul_zero, zero_mul]]
    simp only [Matrix.one_apply_eq, mul_one, Pi.one_apply]
  · rw [sum_single_rig i _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [Matrix.one_apply_ne (Ne.symm h), zero_mul],
      sum_single_rig j _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [Matrix.one_apply_ne (Ne.symm h), mul_zero, zero_mul]]
    simp only [Matrix.one_apply_eq, one_mul]
/-- Strict Fréchet differentiability of `multiBlockCoupledPentagonResidual F` at `L`. -/
theorem hasStrictFDerivAt_multiBlockCoupledPentagonResidual (F : FusionFSymbols Nf)
    (L : MultiBlockLSymbols Nf M) :
    HasStrictFDerivAt (multiBlockCoupledPentagonResidual F)
      (multiBlockCoupledPentagonDeriv F L) L := by
  let eP : MultiBlockPentagonSpace Nf M ≃ₗ[ℂ]
      ((idx : (t : Fin r × Fin r × Fin r × Fin s × Fin s) ×
        MultiBlockTripleSeqIdx M t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 ×
        MultiBlockRightTree Nf M t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) → ℂ) :=
    { toFun := fun A ⟨t, p, q⟩ ↦ A t p q, invFun := fun g t p q ↦ g ⟨t, p, q⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine hasStrictFDerivAt_of_equiv_fun_mb eP fun ⟨⟨a, b, c, x, y⟩, p, q⟩ ↦ ?_
  have hD := hasStrictFDerivAt_bilin_diff4_mb
    (fun v n η ↦ evalMBLSymCLM a b p.2.1 y ⟨p.1, p.2.2.1, p.2.2.2.1⟩ ⟨v, n, η⟩)
    (fun v n χ' ↦ evalMBLSymCLM v c x y ⟨p.2.1, n, p.2.2.2.2⟩ ⟨q.1, q.2.1, χ'⟩)
    (fun v η χ' ↦ F a b c q.1 ⟨v, η, χ'⟩ q.2.2)
    (fun l ↦ evalMBLSymCLM b c x p.1 ⟨p.2.1, p.2.2.2.1, p.2.2.2.2⟩ ⟨q.2.2.1, l, q.2.2.2.1⟩)
    (fun l ↦ evalMBLSymCLM a q.2.2.1 x y ⟨p.1, p.2.2.1, l⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩) L
  refine hasStrictFDerivAt_congr_deriv_mb hD (funext fun L' ↦ by
    have hL := leftCompose_mul_fBlock_of_sum_mb F a b c x y L' L'
      (multiBlockLeftCompose L' a b c x y) (fun _ _ ↦ rfl) p q
    change _ = multiBlockCoupledPentagonResidual F L' (a, b, c, x, y) p q
    simp only [evalMBLSymCLM_apply, multiBlockCoupledPentagonResidual, Matrix.sub_apply, hL,
      multiBlockRightCompose]) fun δL ↦ ?_
  simp only [sub_apply, sum_apply, add_apply, smul_apply, smul_eq_mul, evalMBLSymCLM_apply]
  change _ = mbPentDerivFun F L δL (a, b, c, x, y) p q
  rw [mbPentDerivFun]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    (Finset.sum_congr rfl fun _ _ ↦ by ring)
/-- Entrywise action of `multiBlockOrbitDeriv L` on `g : MultiBlockBlockAlg M`. -/
theorem multiBlockOrbitDeriv_apply (L : MultiBlockLSymbols Nf M) (g : MultiBlockBlockAlg M)
    (a b : Fin r) (x y : Fin s) :
    multiBlockOrbitDeriv L g a b x y =
      (multiBlockSeqGauge g 1 a b x y + multiBlockSeqGauge 1 g a b x y) *ₘ L a b x y -
        L a b x y *ₘ multiBlockFusDiag Nf g a b x y := rfl
/-- Linearized multi-block coupled-pentagon `2`-cocycle equation in `MultiBlockExtTripleAlg M`
for any tangent vector `δL ∈ ker (dP_L)` at an invertible solution `L` with inverse `K`. -/
theorem multiBlockExtCocycle_of_coupledPentagonDeriv_eq_zero {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) {δL : MultiBlockLSymbols Nf M}
    (hker : multiBlockCoupledPentagonDeriv F L δL = 0) :
    let Ψ : MultiBlockExtPairAlg M := fun d e u p q ↦
      if hy : p.1 = q.1 then (δL d e u p.1 *ₘ K d e u p.1) p.2 (hy ▸ q.2) else 0
    multiBlockTripleLeftEmbed Ψ + multiBlockExtCoprodLeft L K Ψ =
      multiBlockTripleRightEmbed Ψ + multiBlockExtCoprodRight L K Ψ :=
  multiBlockExtCocycle_of_mbPentDerivFun_eq_zero hLK hKL hPent hker
/-- Gauge orbit tangents always lie in the linearized coupled-pentagon kernel. -/
theorem range_multiBlockOrbitDeriv_le_ker_coupledPentagonDeriv {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} (hL : L ∈ MultiBlockCoupledPentagonLocus F) :
    LinearMap.range (multiBlockOrbitDeriv L).toLinearMap ≤
      LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap := by
  rintro _ ⟨g, rfl⟩
  change multiBlockCoupledPentagonDeriv F L (multiBlockOrbitDeriv L g) = 0
  have hcomp : ∀ X : MultiBlockBlockAlg M,
      multiBlockCoupledPentagonResidual F (multiBlockOrbitMap L X) = 0 := fun X ↦
    (multiBlockCoupledPentagonResidual_eq_zero_iff F _).mpr
      (multiBlockCoupledPentagon_regauge_invariant F (multiBlockExpGL X) L hL).2
  have hd := (show HasStrictFDerivAt (multiBlockCoupledPentagonResidual F)
      (multiBlockCoupledPentagonDeriv F L) (multiBlockOrbitMap L 0) by
    rw [multiBlockOrbitMap_zero]; exact hasStrictFDerivAt_multiBlockCoupledPentagonResidual F L
  ).comp 0 (hasStrictFDerivAt_multiBlockOrbitMap L)
  have hd0 : HasStrictFDerivAt
      (fun X ↦ multiBlockCoupledPentagonResidual F (multiBlockOrbitMap L X))
      (0 : MultiBlockBlockAlg M →L[ℂ] MultiBlockPentagonSpace Nf M) 0 := by
    simpa only [hcomp] using
      hasStrictFDerivAt_const (0 : MultiBlockPentagonSpace Nf M) (0 : MultiBlockBlockAlg M)
  exact congrArg (fun f ↦ f g) (hd.hasFDerivAt.unique hd0.hasFDerivAt)
/-- **Unified matrix-weighted contracting homotopy:** for any normalized matrix cointegral weight
`W : MultiBlockBlockAlg M` satisfying `λ_t^W(1) = 1` and
`P_R^W(Δ^{ext}_{L,K}(X)) = multiBlockDiagScalar (z ↦ λ_z^W(X))`, `ker (dP_L) = range (dΦ_L)`. -/
theorem ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_matCointegral
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (W : MultiBlockBlockAlg M)
    (hW1 : ∀ t : Fin s, multiBlockMatBlockTrace W t 1 = 1)
    (hWcop : ∀ X : MultiBlockExtAlg M,
      multiBlockMatPartialTraceRight W (multiBlockExtCoprod L K X) =
        multiBlockDiagScalar (fun z ↦ multiBlockMatBlockTrace W z X)) :
    LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap =
      LinearMap.range (multiBlockOrbitDeriv L).toLinearMap := by
  refine le_antisymm ?_ (range_multiBlockOrbitDeriv_le_ker_coupledPentagonDeriv
    ⟨fun a b x y ↦ ⟨K a b x y, hLK a b x y, hKL a b x y⟩, hPent⟩)
  intro δL hker
  let Ψ : MultiBlockExtPairAlg M := fun d e u p q ↦
    if hy : p.1 = q.1 then (δL d e u p.1 *ₘ K d e u p.1) p.2 (hy ▸ q.2) else 0
  have hcoc := multiBlockExtCocycle_of_coupledPentagonDeriv_eq_zero hLK hKL hPent hker
  let gExt : MultiBlockExtAlg M := multiBlockMatPartialTraceRight W Ψ
  let g : MultiBlockBlockAlg M := fun a x y i i' ↦ gExt a x ⟨y, i⟩ ⟨y, i'⟩
  have hgExt : gExt = multiBlockExtEmbed g := funext fun a ↦ funext fun x ↦ by
    ext ⟨y, i⟩ ⟨y', i'⟩; rcases eq_or_ne y y' with rfl | hy
    · simp only [multiBlockExtEmbed, g, ↓reduceDIte]
    · simp only [multiBlockExtEmbed, gExt, multiBlockMatPartialTraceRight, Ψ, hy, ↓reduceDIte,
        Finset.sum_const_zero, mul_zero]
  have hpt := congrArg (multiBlockMatTriplePartialTraceRight W) hcoc
  have hlin : ∀ A B : MultiBlockExtTripleAlg M, multiBlockMatTriplePartialTraceRight W (A + B) =
      multiBlockMatTriplePartialTraceRight W A + multiBlockMatTriplePartialTraceRight W B :=
    fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Matrix.ext fun _ _ ↦ by
      simp only [multiBlockMatTriplePartialTraceRight, Pi.add_apply, Matrix.add_apply,
        Finset.sum_add_distrib, mul_add]
  have hT1 : multiBlockMatTriplePartialTraceRight W (multiBlockTripleLeftEmbed Ψ) = Ψ := by
    funext a b x; ext ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩
    have hnorm : (∑ c, ∑ w, ∑ k : Fin (M c w x), W c w x k k) = 1 := by
      have h1 := hW1 x; simp only [multiBlockMatBlockTrace, Pi.one_apply, Matrix.one_apply] at h1
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun k₁ _ ↦ ?_).symm.trans h1
      rw [sum_single_rig k₁ _ fun k₂ hk ↦ by simp [Ne.symm hk]]; simp
    simp only [multiBlockMatTriplePartialTraceRight, multiBlockTripleLeftEmbed, ↓reduceDIte,
      cast_eq]
    trans (∑ c, ∑ w, ∑ k₁ : Fin (M c w x),
      W c w x k₁ k₁ * Ψ a b x ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun k₁ _ ↦ by
          rw [sum_single_rig k₁ _ fun k₂ hk ↦ by simp [Ne.symm hk]]; simp
    · simp_rw [← Finset.sum_mul, hnorm, one_mul]
  have hT2 : multiBlockMatTriplePartialTraceRight W (multiBlockExtCoprodLeft L K Ψ) =
      multiBlockExtCoprod L K (multiBlockExtEmbed g) := by
    rw [multiBlockMatTriplePartialTraceRight_coprodLeft, ← hgExt]
  have hT3 : multiBlockMatTriplePartialTraceRight W (multiBlockTripleRightEmbed Ψ) =
      multiBlockExtSeqGauge 1 g := by
    funext a b x; ext ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩
    by_cases hy : y = y'
    · subst hy; by_cases hz : z = z'
      · subst hz; by_cases hi : i = i'
        · subst hi; simp [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
            multiBlockExtSeqGauge, multiBlockSeqGauge, g, gExt, multiBlockMatPartialTraceRight]
        · simp [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
            multiBlockExtSeqGauge, multiBlockSeqGauge, hi]
      · simp [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
          multiBlockExtSeqGauge, multiBlockSeqGauge, hz]
    · simp [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
        multiBlockExtSeqGauge, hy]
  have hT4 : multiBlockMatTriplePartialTraceRight W (multiBlockExtCoprodRight L K Ψ) =
      multiBlockExtSeqGauge g 1 := by
    funext a b x; ext ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩
    let X : MultiBlockExtAlg M := fun f w p q ↦ if hp : p.1 = z then
      if hq : q.1 = z' then Ψ a f w ⟨y, ⟨z, i, hp ▸ p.2⟩⟩ ⟨y', ⟨z', i', hq ▸ q.2⟩⟩ else 0 else 0
    rw [show multiBlockMatTriplePartialTraceRight W (multiBlockExtCoprodRight L K Ψ)
          a b x ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩ =
        multiBlockMatPartialTraceRight W (multiBlockExtCoprod L K X) b x ⟨z, j⟩ ⟨z', j'⟩ from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ congrArg _ (by
          rw [multiBlockExtCoprod_apply]; simp only [multiBlockExtCoprodRight, X, ↓reduceDIte]),
      hWcop X]
    rcases eq_or_ne z z' with rfl | hz
    · rcases eq_or_ne j j' with rfl | hj
      · rcases eq_or_ne y y' with rfl | hy
        · simp only [multiBlockDiagScalar, multiBlockMatBlockTrace, multiBlockExtSeqGauge,
            multiBlockSeqGauge, X, g, gExt, multiBlockMatPartialTraceRight, ↓reduceDIte,
            ↓reduceIte, Pi.one_apply, Matrix.one_apply_eq, mul_one]
        · simp only [multiBlockDiagScalar, multiBlockMatBlockTrace, multiBlockExtSeqGauge, X, Ψ, hy,
            ↓reduceDIte, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      · rcases eq_or_ne y y' with rfl | hy
        · simp [multiBlockDiagScalar, multiBlockExtSeqGauge, multiBlockSeqGauge, hj]
        · simp [multiBlockDiagScalar, multiBlockExtSeqGauge, hj, hy]
    · rcases eq_or_ne y y' with rfl | hy
      · simp [multiBlockDiagScalar, multiBlockExtSeqGauge, multiBlockSeqGauge, hz]
      · simp [multiBlockDiagScalar, multiBlockExtSeqGauge, hz, hy]
  rw [hlin, hlin, hT1, hT2, hT3, hT4] at hpt
  refine ⟨g, funext fun a ↦ funext fun b ↦ funext fun x ↦ funext fun y ↦ ?_⟩
  have hΨeq : δL a b x y *ₘ K a b x y = multiBlockSeqGauge g 1 a b x y +
      multiBlockSeqGauge 1 g a b x y -
      L a b x y *ₘ multiBlockFusDiag Nf g a b x y *ₘ K a b x y := by
    ext p q
    have h1 := congrFun (congrFun (congrFun (congrFun (congrFun hpt a) b) x) ⟨y, p⟩) ⟨y, q⟩
    simp only [Pi.add_apply, Matrix.add_apply] at h1
    simp only [multiBlockExtCoprod_embed, Ψ, multiBlockExtSeqGauge, ↓reduceDIte] at h1
    simp only [Matrix.sub_apply, Matrix.add_apply]; linear_combination h1
  calc multiBlockOrbitDeriv L g a b x y
      = (multiBlockSeqGauge g 1 a b x y + multiBlockSeqGauge 1 g a b x y -
          L a b x y *ₘ multiBlockFusDiag Nf g a b x y *ₘ K a b x y) *ₘ L a b x y := by
        rw [multiBlockOrbitDeriv_apply, Matrix.sub_mul, Matrix.mul_assoc, hKL, Matrix.mul_one]
    _ = (δL a b x y *ₘ K a b x y) *ₘ L a b x y := by rw [← hΨeq]
    _ = δL a b x y := by rw [Matrix.mul_assoc, hKL, Matrix.mul_one]
/-- **Weighted Haar contracting homotopy:** at `L ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F`,
`ker (dP_L) = range (dΦ_L)`. -/
theorem ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_weightedHaar
    {w : Fin r → Fin s → Fin s → ℝ} {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F) :
    LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap =
      LinearMap.range (multiBlockOrbitDeriv L).toLinearMap := by
  obtain ⟨htr1, K, hLK, hKL, hHaar⟩ := hL.2
  exact ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_matCointegral
    hLK hKL hL.1.2 (scalarBlockWeight w)
    (fun t ↦ by rw [multiBlockMatBlockTrace_scalarBlockWeight]; exact htr1 t)
    (fun X ↦ by
      simp_rw [multiBlockMatPartialTraceRight_scalarBlockWeight,
        multiBlockMatBlockTrace_scalarBlockWeight]
      exact hHaar X)
/-- **4-line multi-block contracting homotopy:** at `L ∈ MultiBlockHaarCoupledPentagonLocus F`,
the coupled-pentagon tangent space `ker (dP_L)` equals `range (dΦ_L)`. -/
theorem ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} (hL : L ∈ MultiBlockHaarCoupledPentagonLocus F) :
    LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap =
      LinearMap.range (multiBlockOrbitDeriv L).toLinearMap :=
  ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_weightedHaar hL
/-- **Abstract strict-IFT local orbit openness:** whenever `ker (dP_L) = range (dΦ_L)` at
`L ∈ MultiBlockCoupledPentagonLocus F`, `L` admits an open neighbourhood whose coupled-pentagon
solutions all lie in the `GL`-orbit of `L`. -/
theorem exists_open_nhds_multiBlockGaugeEquiv_of_ker_eq_range {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} (hL : L ∈ MultiBlockCoupledPentagonLocus F)
    (hker : LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap =
      LinearMap.range (multiBlockOrbitDeriv L).toLinearMap) :
    ∃ U : Set (MultiBlockLSymbols Nf M), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, MultiBlockCoupledPentagon F L' → MultiBlockLSymbolGaugeEquiv L' L := by
  have hPΦ : ∀ X : MultiBlockBlockAlg M,
      multiBlockCoupledPentagonResidual F (multiBlockOrbitMap L X) = 0 := fun X ↦
    (multiBlockCoupledPentagonResidual_eq_zero_iff F _).mpr
      (multiBlockCoupledPentagon_regauge_invariant F (multiBlockExpGL X) L hL).2
  have hP : HasStrictFDerivAt (multiBlockCoupledPentagonResidual F)
      (multiBlockCoupledPentagonDeriv F L) (multiBlockOrbitMap L 0) := by
    rw [multiBlockOrbitMap_zero]; exact hasStrictFDerivAt_multiBlockCoupledPentagonResidual F L
  obtain ⟨U, hUopen, hLU, hUsub⟩ := exists_open_nhds_subset_range_of_ker_eq_range
    hPΦ (hasStrictFDerivAt_multiBlockOrbitMap L) hP hker
  exact ⟨U, hUopen, multiBlockOrbitMap_zero L ▸ hLU, fun L' hL'U hPent' ↦
    let ⟨X, hX⟩ := hUsub L' hL'U ((multiBlockCoupledPentagonResidual_eq_zero_iff F L').mpr hPent')
    ⟨multiBlockExpGL X, hX.symm⟩⟩
end RigidityCalculus

section LocalRigidityTheorems
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- Weighted multi-block local Ocneanu rigidity at
`L ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F`. -/
theorem exists_open_nhds_multiBlockGaugeEquiv_of_mem_weightedHaarCoupledPentagon
    {w : Fin r → Fin s → Fin s → ℝ} {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F) :
    ∃ U : Set (MultiBlockLSymbols Nf M), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, MultiBlockCoupledPentagon F L' → MultiBlockLSymbolGaugeEquiv L' L :=
  exists_open_nhds_multiBlockGaugeEquiv_of_ker_eq_range hL.1
    (ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_weightedHaar hL)
/-- Orbit clopenness in `MultiBlockCoupledPentagonLocus F` for weighted Haar solutions. -/
theorem closure_orbit_inter_multiBlockCoupledPentagon_eq_of_mem_weightedHaar
    {w : Fin r → Fin s → Fin s → ℝ} {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M}
    (hL₀ : L₀ ∈ MultiBlockWeightedHaarCoupledPentagonLocus w F) :
    closure { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } ∩
      MultiBlockCoupledPentagonLocus F =
      { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } := by
  let O : Set (MultiBlockLSymbols Nf M) := { L | MultiBlockLSymbolGaugeEquiv L L₀ }
  have hO_sub : O ⊆ MultiBlockWeightedHaarCoupledPentagonLocus w F := by
    rintro L ⟨G, rfl⟩; exact multiBlockWeightedHaarCoupledPentagon_regauge_invariant w F G hL₀
  refine Set.Subset.antisymm ?_ fun L hLO ↦ ⟨subset_closure hLO, (hO_sub hLO).1⟩
  rintro L ⟨hCl, hPentL⟩
  obtain ⟨U, hUopen, hLU, hUsub⟩ :=
    exists_open_nhds_multiBlockGaugeEquiv_of_mem_weightedHaarCoupledPentagon
      (closure_weightedHaarCoupledPentagonLocus_inter_coupledPentagon M w F
        ⟨closure_mono hO_sub hCl, hPentL⟩)
  obtain ⟨L', hL'U, hL'O⟩ := mem_closure_iff.mp hCl U hUopen hLU
  exact (hUsub L' hL'U (hO_sub hL'O).1.2).symm.trans hL'O
/-- Multi-block local Ocneanu rigidity at `L ∈ MultiBlockHaarCoupledPentagonLocus F`. -/
theorem exists_open_nhds_multiBlockGaugeEquiv_of_mem_haarCoupledPentagon
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockHaarCoupledPentagonLocus F) :
    ∃ U : Set (MultiBlockLSymbols Nf M), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, MultiBlockCoupledPentagon F L' → MultiBlockLSymbolGaugeEquiv L' L :=
  exists_open_nhds_multiBlockGaugeEquiv_of_mem_weightedHaarCoupledPentagon hL
/-- Local Ocneanu rigidity on `MultiBlockHaarCoupledPentagonLocus F`. -/
theorem locallyRigidMultiBlockLSymbols_haarCoupledPentagonLocus
    (M : Fin r → Fin s → Fin s → ℕ) (F : FusionFSymbols Nf) :
    LocallyRigidMultiBlockLSymbols (MultiBlockHaarCoupledPentagonLocus (M := M) F) :=
  ⟨fun G _ hL ↦ multiBlockHaarCoupledPentagon_regauge_invariant F G hL, fun _ hL ↦
    let ⟨U, hUopen, hLU, hUsub⟩ :=
      exists_open_nhds_multiBlockGaugeEquiv_of_mem_haarCoupledPentagon hL
    ⟨U, hUopen, hLU, fun L' ⟨hL'S, hL'U⟩ ↦ hUsub L' hL'U hL'S.1.2⟩⟩
/-- Orbit clopenness in `MultiBlockCoupledPentagonLocus F` for Haar-cointegral solutions. -/
theorem closure_orbit_inter_multiBlockCoupledPentagon_eq_of_mem_haar
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M}
    (hL₀ : L₀ ∈ MultiBlockHaarCoupledPentagonLocus F) :
    closure { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } ∩
      MultiBlockCoupledPentagonLocus F =
      { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } :=
  closure_orbit_inter_multiBlockCoupledPentagon_eq_of_mem_weightedHaar hL₀
/-- Regauged-subsequence path gauge invariance in `MultiBlockCoupledPentagonLocus F`. -/
theorem multiBlockLSymbolGaugeEquiv_endpoints_of_regauged_subsequence_path
    {F : FusionFSymbols Nf} (γ : unitInterval → MultiBlockLSymbols Nf M)
    (hMem : ∀ t : unitInterval, γ t ∈ MultiBlockCoupledPentagonLocus F)
    (hHaar₀ : γ 0 ∈ MultiBlockHaarCoupledPentagonLocus F)
    (hSeq : ∀ (t₀ : unitInterval) (x : ℕ → unitInterval), Tendsto x atTop (𝓝 t₀) →
      ∃ (ρ : ℕ → ℕ) (G : ℕ → ∀ a u v, GL (Fin (M a u v)) ℂ), StrictMono ρ ∧
        Tendsto (fun n ↦ regaugeMultiBlockLSymbols (G n) (γ (x (ρ n)))) atTop (𝓝 (γ t₀))) :
    MultiBlockLSymbolGaugeEquiv (γ 1) (γ 0) := by
  let C : Set unitInterval := { t | MultiBlockLSymbolGaugeEquiv (γ t) (γ 0) }
  have hCopen : IsOpen C := isOpen_iff_mem_nhds.mpr fun t₀ ⟨G₀, hG₀⟩ ↦ by
    obtain ⟨U, hUopen, hγU, hUsub⟩ :=
      exists_open_nhds_multiBlockGaugeEquiv_of_mem_haarCoupledPentagon
        (hG₀ ▸ multiBlockHaarCoupledPentagon_regauge_invariant F G₀ hHaar₀)
    by_contra hNot
    obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNot)
    obtain ⟨ρ, G, _, hTend⟩ := hSeq t₀ x hx
    obtain ⟨n, hn⟩ := (hTend.eventually (hUopen.mem_nhds hγU)).exists
    have hEq := hUsub _ hn
      (multiBlockCoupledPentagon_regauge_invariant F (G n) _ (hMem (x (ρ n)))).2
    exact hBad (ρ n) ((MultiBlockLSymbolGaugeEquiv.symm ⟨G n, rfl⟩).trans (hEq.trans ⟨G₀, hG₀⟩))
  have hCclosed : IsClosed C := isSeqClosed_iff_isClosed.mp fun x t₀ hxC hx ↦ by
    obtain ⟨ρ, G, _, hTend⟩ := hSeq t₀ x hx
    exact (closure_orbit_inter_multiBlockCoupledPentagon_eq_of_mem_haar hHaar₀).subset
      ⟨mem_closure_of_tendsto hTend (Eventually.of_forall fun n ↦
        MultiBlockLSymbolGaugeEquiv.trans ⟨G n, rfl⟩ (hxC (ρ n))), hMem t₀⟩
  have hUniv := IsClopen.eq_univ ⟨hCclosed, hCopen⟩ ⟨0, MultiBlockLSymbolGaugeEquiv.refl _⟩
  exact (show (1 : unitInterval) ∈ C from hUniv.symm ▸ trivial)
/-- Continuous-path gauge invariance in `MultiBlockCoupledPentagonLocus F`. -/
theorem multiBlockLSymbolGaugeEquiv_endpoints_of_continuous_path
    {F : FusionFSymbols Nf} (γ : unitInterval → MultiBlockLSymbols Nf M)
    (hCont : Continuous γ) (hMem : ∀ t : unitInterval, γ t ∈ MultiBlockCoupledPentagonLocus F)
    (hHaar₀ : γ 0 ∈ MultiBlockHaarCoupledPentagonLocus F) :
    MultiBlockLSymbolGaugeEquiv (γ 1) (γ 0) :=
  multiBlockLSymbolGaugeEquiv_endpoints_of_regauged_subsequence_path γ hMem hHaar₀ fun _ _ hx ↦
    ⟨id, fun _ _ _ _ ↦ 1, strictMono_id,
      (hCont.continuousAt.tendsto.comp hx).congr fun _ ↦ (regaugeMultiBlockLSymbols_one _).symm⟩
/-- Unitary endpoint gauge invariance along a regauged-subsequence path with unitary ends. -/
theorem unitaryMultiBlockLSymbolGaugeEquiv_endpoints_of_regauged_subsequence_path_of_isUnitary
    {F : FusionFSymbols Nf} (γ : unitInterval → MultiBlockLSymbols Nf M)
    (hMem : ∀ t : unitInterval, γ t ∈ MultiBlockCoupledPentagonLocus F)
    (hHaar₀ : HasMultiBlockHaarCointegral (γ 0))
    (hU₀ : IsUnitaryMultiBlockLSymbol (γ 0)) (hU₁ : IsUnitaryMultiBlockLSymbol (γ 1))
    (hSeq : ∀ (t₀ : unitInterval) (x : ℕ → unitInterval), Tendsto x atTop (𝓝 t₀) →
      ∃ (ρ : ℕ → ℕ) (G : ℕ → ∀ a u v, GL (Fin (M a u v)) ℂ), StrictMono ρ ∧
        Tendsto (fun n ↦ regaugeMultiBlockLSymbols (G n) (γ (x (ρ n)))) atTop (𝓝 (γ t₀))) :
    UnitaryMultiBlockLSymbolGaugeEquiv (γ 1) (γ 0) :=
  (unitaryMultiBlockLSymbolGaugeEquiv_iff_multiBlockLSymbolGaugeEquiv_of_isUnitary
    hU₀ hU₁ hHaar₀).mpr (multiBlockLSymbolGaugeEquiv_endpoints_of_regauged_subsequence_path γ hMem
      ⟨hMem 0, hHaar₀⟩ hSeq)
/-- Unitary endpoint gauge invariance along a continuous path with unitary ends. -/
theorem unitaryMultiBlockLSymbolGaugeEquiv_endpoints_of_continuous_path_of_isUnitary
    {F : FusionFSymbols Nf} (γ : unitInterval → MultiBlockLSymbols Nf M)
    (hCont : Continuous γ) (hMem : ∀ t : unitInterval, γ t ∈ MultiBlockCoupledPentagonLocus F)
    (hHaar₀ : HasMultiBlockHaarCointegral (γ 0))
    (hU₀ : IsUnitaryMultiBlockLSymbol (γ 0)) (hU₁ : IsUnitaryMultiBlockLSymbol (γ 1)) :
    UnitaryMultiBlockLSymbolGaugeEquiv (γ 1) (γ 0) :=
  (unitaryMultiBlockLSymbolGaugeEquiv_iff_multiBlockLSymbolGaugeEquiv_of_isUnitary
    hU₀ hU₁ hHaar₀).mpr
    (multiBlockLSymbolGaugeEquiv_endpoints_of_continuous_path γ hCont hMem ⟨hMem 0, hHaar₀⟩)
/-- `MPOTensor.UnitaryActionLMatrixGaugeEquiv` endpoint invariance along a continuous path. -/
theorem unitaryActionLMatrixGaugeEquiv_endpoints_of_continuous_path_of_isUnitary
    {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    {F : FusionFSymbols Nf} (γ : unitInterval → MultiBlockLSymbols Nf M)
    (hCont : Continuous γ) (hMem : ∀ t : unitInterval, γ t ∈ MultiBlockCoupledPentagonLocus F)
    (hγ₀ : γ 0 = actionLMatrix WF₀ VA₀ WA₀) (hγ₁ : γ 1 = actionLMatrix WF₁ VA₁ WA₁)
    (hHaar₀ : HasMultiBlockHaarCointegral (actionLMatrix WF₀ VA₀ WA₀))
    (hU₀ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₀ VA₀ WA₀))
    (hU₁ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₁ VA₁ WA₁)) :
    UnitaryActionLMatrixGaugeEquiv WF₁ VA₁ WA₁ WF₀ VA₀ WA₀ :=
  (unitaryMultiBlockLSymbolGaugeEquiv_iff_unitaryActionLMatrixGaugeEquiv ..).mp (hγ₀ ▸ hγ₁ ▸
    unitaryMultiBlockLSymbolGaugeEquiv_endpoints_of_continuous_path_of_isUnitary
      γ hCont hMem (hγ₀ ▸ hHaar₀) (hγ₀ ▸ hU₀) (hγ₁ ▸ hU₁))
end LocalRigidityTheorems
end MPSTensor.MPOSymmetry
