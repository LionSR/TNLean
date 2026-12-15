/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionHopfDualCointegral

/-!
# Unconditional Haar cointegral and local Ocneanu rigidity on every fusion ring

Eliminates the unitarizability and `HasHaarCointegral` restrictions of
`FusionSingleBlockOcneanuRigidity` and `FusionUnconditionalPhaseClassification` for every fusion
ring `MPOTensor.IsFusionRing Nf e dual`, arbitrary action multiplicities `m : Fin r → ℕ`,
arbitrary fusion `F`-symbols `F : FusionFSymbols Nf` (no unitarity or normalization), and arbitrary
`L ∈ SingleBlockCoupledPentagonLocus (m := m) F` (no unitarity or unitarizability):

1. `SingleBlockHopfData.hasHaarCointegral_of_pos`: from unimodularity `λ = ρ`
   (`FusionHopfDualCointegral`), obtains `S⁴ = id`, constructs `P_R` and `T_R = S² ∘ P_R`, and
   uses the Larson–Radford trace identity `Tr(T_R) = D_m⁻¹ λ(1) ∈ ℤ` to force
   `g_a = (γ_a m_a) • 1` and `HasHaarCointegral L`.
2. `hasHaarCointegral_of_isFusionRing`, locus equality, unconditional local Ocneanu rigidity,
   orbit clopenness, varying-bond phase invariance, fixed-`F` necessity, and an explicit
   non-unitarizable `ℤ₂` witness `exists_nonUnitarizable_hasHaarCointegral_z2`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 & 5; Larson–Radford 1988,
*Amer. J. Math.* 110, §§2–3; `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open TNLean.MPS.MPOPointwiseGroundPathClass (IsUniqueGroundLine)
open scoped BigOperators Matrix Kronecker

namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

/-- On any fusion ring, an invertible single-block `L`-symbol forces `m = 0` or `∀ a, 0 < m a`. -/
theorem eq_zero_or_forall_pos_of_isFusionRing {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) {L : SingleBlockLSymbols Nf m}
    (hInv : IsInvertibleSingleBlockLSymbol L) : (∀ a, m a = 0) ∨ (∀ a, 0 < m a) := by
  by_cases h0 : ∃ a, m a = 0
  · left; obtain ⟨a₀, ha₀⟩ := h0; intro c; obtain ⟨b, hb⟩ := hN.exists_pos_mul a₀ c
    have hsum := card_fusionAction_eq_mul_of_isInvertible hInv a₀ b; rw [ha₀, zero_mul] at hsum
    have hle : m c * Nf a₀ b c ≤ 0 := hsum ▸ Finset.single_le_sum
      (f := fun d ↦ m d * Nf a₀ b d) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
    exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle)).resolve_right hb.ne'
  · right; push Not at h0; exact fun a ↦ Nat.pos_of_ne_zero (h0 a)

private theorem singleBlockTrace_end_eq_sum' {r : ℕ} {m : Fin r → ℕ}
    (T : Module.End ℂ (SingleBlockBlockAlg m)) :
    LinearMap.trace ℂ (SingleBlockBlockAlg m) T =
      ∑ p : SingleBlockIdx m, singleBlockDual p (T (singleBlockUnit p)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (singleBlockBlockBasis m), Matrix.trace]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, singleBlockBlockBasis_apply]; rfl

private def singleBlockTraceStateLM {r : ℕ} (m : Fin r → ℕ) :
    SingleBlockBlockAlg m →ₗ[ℂ] ℂ where
  toFun := singleBlockBlockTraceState
  map_add' _ _ := by
    simp [singleBlockBlockTraceState, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [singleBlockBlockTraceState, Pi.smul_apply, Matrix.trace_smul, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private def singleBlockPartialTraceRightCoprodLM {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (L : SingleBlockLSymbols Nf m) (K : SingleBlockLSymbolInv Nf m) :
    Module.End ℂ (SingleBlockBlockAlg m) where
  toFun X := singleBlockPartialTraceRight (singleBlockCoprod L K X)
  map_add' X Y := funext fun a ↦ Matrix.ext fun i i' ↦ by
    have hadd := congrFun (congrFun ((singleBlockCoprodLM L K).map_add X Y) a)
    simp only [singleBlockPartialTraceRight, Pi.add_apply, Matrix.add_apply,
      singleBlockCoprodLM, LinearMap.coe_mk, AddHom.coe_mk] at hadd ⊢
    simp_rw [hadd, Matrix.add_apply, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    rw [mul_add]
  map_smul' α X := funext fun a ↦ Matrix.ext fun i i' ↦ by
    have hsm := congrFun (congrFun ((singleBlockCoprodLM L K).map_smul α X) a)
    simp only [singleBlockPartialTraceRight, Pi.smul_apply, Matrix.smul_apply,
      singleBlockCoprodLM, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      smul_eq_mul] at hsm ⊢
    simp_rw [hsm, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Larson–Radford trace collapse -/

namespace SingleBlockHopfData

variable {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
  {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}

private theorem gMat_sq_and_antipode_pow_four (hd : SingleBlockHopfData Nf m e dual F L K) :
    (∀ a, hd.gMat a * hd.gMat a = (hd.γ a * (hd.γ (dual a))⁻¹) • 1) ∧
    (∀ X, hd.antipodeLM (hd.antipodeLM (hd.antipodeLM (hd.antipodeLM X))) = X) := by
  have hgSq : ∀ a, hd.gMat a * hd.gMat a = (hd.γ a * (hd.γ (dual a))⁻¹) • 1 := fun a ↦ by
    have h := congrFun (congrArg hd.thetaL hd.leftCoint_eq_rightCoint) a
    rw [hd.thetaL_leftCoint, hd.thetaL_rightCoint a] at h
    have h' := congrArg ((hd.γ a * (hd.γ (dual a))⁻¹) • ·) h.symm
    have hc : hd.γ a * (hd.γ (dual a))⁻¹ * (hd.γ (dual a) * (hd.γ a)⁻¹) = 1 := by
      field_simp [hd.hγ a, hd.hγ (dual a)]
    simpa [smul_smul, hc] using h'
  refine ⟨hgSq, fun X ↦ funext fun a ↦ ?_⟩
  rw [hd.antipode_sq, hd.antipode_sq]
  have hgiSq : hd.gMatInv a * hd.gMatInv a = ((hd.γ a)⁻¹ * hd.γ (dual a)) • 1 := by
    have h1 : (hd.gMat a * hd.gMat a) * (hd.gMatInv a * hd.gMatInv a) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (hd.gMat a) (hd.gMatInv a),
        hd.gMat_mul_gMatInv, Matrix.one_mul, hd.gMat_mul_gMatInv]
    rw [hgSq a, Matrix.smul_mul, Matrix.one_mul] at h1
    have h2 := congrArg (((hd.γ a)⁻¹ * hd.γ (dual a)) • ·) h1
    have hc : (hd.γ a)⁻¹ * hd.γ (dual a) * (hd.γ a * (hd.γ (dual a))⁻¹) = 1 := by
      field_simp [hd.hγ a, hd.hγ (dual a)]
    simpa [smul_smul, hc] using h2
  have hc : (hd.γ a)⁻¹ * hd.γ (dual a) * (hd.γ a * (hd.γ (dual a))⁻¹) = 1 := by
    field_simp [hd.hγ a, hd.hγ (dual a)]
  calc hd.gMat a * (hd.gMat a * X a * hd.gMatInv a) * hd.gMatInv a
      = (hd.gMat a * hd.gMat a) * X a * (hd.gMatInv a * hd.gMatInv a) := by
        simp only [Matrix.mul_assoc]
    _ = X a := by
        rw [hgSq a, hgiSq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hc,
          one_smul, Matrix.one_mul, Matrix.mul_one]

private theorem partialTraceRightCoprod_coord (hd : SingleBlockHopfData Nf m e dual F L K)
    (X : SingleBlockBlockAlg m) (p : SingleBlockIdx m) :
    singleBlockDual p (singleBlockPartialTraceRightCoprodLM L K X) =
      ∑ q, hd.coprodCoeff X p q * singleBlockTraceStateLM m (singleBlockUnit q) := by
  rcases p with ⟨a, i, i'⟩
  change singleBlockPartialTraceRight (singleBlockCoprod L K X) a i i' =
    ∑ q, hd.coprodCoeff X ⟨a, i, i'⟩ q * singleBlockBlockTraceState (singleBlockUnit q)
  have hunit_tr : ∀ (b : Fin r) (j j' : Fin (m b)),
      singleBlockBlockTraceState (singleBlockUnit ⟨b, j, j'⟩) =
        (singleBlockDimSq m : ℂ)⁻¹ * (if j = j' then (m b : ℂ) else 0) := fun b j j' ↦ by
    simp only [singleBlockBlockTraceState]; congr 1
    rw [Finset.sum_eq_single b (fun c _ hc ↦ by
      have : singleBlockUnit ⟨b, j, j'⟩ c = 0 := by
        ext u v; simp [singleBlockUnit_apply_eq_ite, Ne.symm hc]
      simp [this]) (by simp)]
    simp only [Matrix.trace, Matrix.diag_apply, singleBlockUnit_apply_eq_ite, Sigma.mk.inj_iff,
      heq_eq_eq, true_and, Prod.mk.injEq]
    by_cases hjj : j = j'
    · subst hjj; simp [Finset.sum_ite_eq]
    · simp [hjj, Ne.symm hjj]
  rw [Fintype.sum_sigma]; simp only [singleBlockPartialTraceRight, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [hunit_tr]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j (fun j' _ hjj' ↦ by simp [Ne.symm hjj']) (by simp)]
  simp [coprodCoeff]; ring

private theorem trace_eq_int_of_comm_invol_proj {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} [Finite ι] (b : Module.Basis ι ℂ V)
    (P S2 : Module.End ℂ V) (hP : P ∘ₗ P = P) (hS2 : S2 ∘ₗ S2 = LinearMap.id)
    (hcomm : P ∘ₗ S2 = S2 ∘ₗ P) :
    ∃ k : ℤ, LinearMap.trace ℂ V (S2 ∘ₗ P) = (k : ℂ) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let T : Module.End ℂ V := S2 ∘ₗ P
  have hPT : P ∘ₗ T = T := by
    rw [show P ∘ₗ (S2 ∘ₗ P) = (P ∘ₗ S2) ∘ₗ P from (LinearMap.comp_assoc _ _ _).symm,
      hcomm, LinearMap.comp_assoc, hP]
  have hTP : T ∘ₗ P = T := by rw [LinearMap.comp_assoc, hP]
  have hT : T ∘ₗ T = P := by
    calc (S2 ∘ₗ P) ∘ₗ (S2 ∘ₗ P) = S2 ∘ₗ ((P ∘ₗ S2) ∘ₗ P) := by
          simp only [LinearMap.comp_assoc]
      _ = S2 ∘ₗ ((S2 ∘ₗ P) ∘ₗ P) := by rw [hcomm]
      _ = (S2 ∘ₗ S2) ∘ₗ (P ∘ₗ P) := by simp only [LinearMap.comp_assoc]
      _ = P := by rw [hS2, hP, LinearMap.id_comp]
  let Ep : Module.End ℂ V := (2 : ℂ)⁻¹ • (P + T)
  let Em : Module.End ℂ V := (2 : ℂ)⁻¹ • (P - T)
  have hEp2 : Ep ∘ₗ Ep = Ep := by
    simp only [Ep, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.add_comp,
      LinearMap.comp_add, hP, hPT, hTP, hT]
    ext v; simp only [LinearMap.smul_apply, LinearMap.add_apply]; module
  have hEm2 : Em ∘ₗ Em = Em := by
    simp only [Em, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.sub_comp,
      LinearMap.comp_sub, hP, hPT, hTP, hT]
    ext v; simp only [LinearMap.smul_apply, LinearMap.sub_apply]; module
  have htr_id : ∀ E : Module.End ℂ V, E ∘ₗ E = E →
      ∃ n : ℕ, LinearMap.trace ℂ V E = (n : ℂ) := fun E hE ↦ by
    let M := LinearMap.toMatrix b b E
    have hM2 : M * M = M := by rw [← LinearMap.toMatrix_comp, hE]
    exact ⟨_, (LinearMap.trace_eq_matrix_trace ℂ b E).trans
      (trace_eq_finrank_range_of_mul_self hM2)⟩
  obtain ⟨kp, hkp⟩ := htr_id Ep hEp2; obtain ⟨km, hkm⟩ := htr_id Em hEm2
  have hsub : T = Ep - Em := by
    ext v; simp only [Ep, Em, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply]
    module
  exact ⟨(kp : ℤ) - (km : ℤ), by
    change LinearMap.trace ℂ V T = _
    rw [hsub, map_sub, hkp, hkm, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]⟩

private theorem trace_S2_comp_PR_eq_int (hd : SingleBlockHopfData Nf m e dual F L K)
    (hS4 : ∀ X, hd.antipodeLM (hd.antipodeLM (hd.antipodeLM (hd.antipodeLM X))) = X) :
    ∃ k : ℤ, LinearMap.trace ℂ (SingleBlockBlockAlg m)
      ((hd.antipodeLM.comp hd.antipodeLM).comp (singleBlockPartialTraceRightCoprodLM L K)) =
      (k : ℂ) := by
  let τLM := singleBlockTraceStateLM m
  let PR := singleBlockPartialTraceRightCoprodLM L K
  let S2 : Module.End ℂ (SingleBlockBlockAlg m) := hd.antipodeLM.comp hd.antipodeLM
  have hτS2 : ∀ X, τLM (S2 X) = τLM X := fun X ↦ by
    change singleBlockBlockTraceState (hd.antipodeLM (hd.antipodeLM X)) =
      singleBlockBlockTraceState X
    simp only [singleBlockBlockTraceState]; congr 1
    refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
    rw [hd.antipode_sq X a, Matrix.trace_mul_cycle, hd.gMatInv_mul_gMat, Matrix.one_mul]
  have hPR2 : PR.comp PR = PR := LinearMap.ext fun X ↦ by
    change singleBlockPartialTraceRight (singleBlockCoprod L K
      (singleBlockPartialTraceRight (singleBlockCoprod L K X))) =
      singleBlockPartialTraceRight (singleBlockCoprod L K X)
    rw [← singleBlockTriplePartialTraceRight_coprodLeft,
      singleBlockCoprod_coassoc hd.hLK hd.hKL hd.hPent X,
      singleBlockPartialTraceRight_triplePartialTraceRight_coprodRight
        hd.hN.frobenius_left hd.hdual_m hd.hLK hd.hKL]
  have hPR_S2 : PR.comp S2 = S2.comp PR := LinearMap.ext fun X ↦ funext fun a ↦
    Matrix.ext fun i i' ↦ by
      let p : SingleBlockIdx m := ⟨a, i, i'⟩
      have h1 : ∀ Y (f : SingleBlockBlockAlg m →ₗ[ℂ] ℂ),
          f (PR Y) = hd.convDual f τLM Y := fun Y f ↦ by
        rw [singleBlockLinearMap_apply_eq_sum f (PR Y)]
        dsimp only [PR]; simp_rw [hd.partialTraceRightCoprod_coord]
        simp only [convDual, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      change singleBlockDualCoordLM p (PR (hd.antipodeLM (hd.antipodeLM X))) =
        (singleBlockDualCoordLM p).comp S2 (PR X)
      rw [h1, h1, hd.convDual_antipode_sq,
        show τLM.comp (hd.antipodeLM.comp hd.antipodeLM) = τLM from LinearMap.ext hτS2]
  exact trace_eq_int_of_comm_invol_proj (singleBlockBlockBasis m) PR S2 hPR2
    (LinearMap.ext hS4) hPR_S2

private theorem trace_S2_comp_PR_eq_leftCoint_one (hd : SingleBlockHopfData Nf m e dual F L K) :
    LinearMap.trace ℂ (SingleBlockBlockAlg m)
      ((hd.antipodeLM.comp hd.antipodeLM).comp (singleBlockPartialTraceRightCoprodLM L K)) =
      (singleBlockDimSq m : ℂ)⁻¹ * hd.leftCoint 1 := by
  let τLM := singleBlockTraceStateLM m
  let PR := singleBlockPartialTraceRightCoprodLM L K
  let S2 : Module.End ℂ (SingleBlockBlockAlg m) := hd.antipodeLM.comp hd.antipodeLM
  let TR : Module.End ℂ (SingleBlockBlockAlg m) := S2.comp PR
  have hstep1 : LinearMap.trace ℂ (SingleBlockBlockAlg m) TR =
      ∑ s, τLM (singleBlockUnit s) * ∑ t, hd.coprodCoeff (S2 (singleBlockUnit t)) t s := by
    rw [singleBlockTrace_end_eq_sum']
    have h1 : ∀ p, singleBlockDual p (TR (singleBlockUnit p)) =
        ∑ t, ∑ s, hd.coprodCoeff (singleBlockUnit p) t s * τLM (singleBlockUnit s) *
          singleBlockDual p (S2 (singleBlockUnit t)) := fun p ↦ by
      change singleBlockDual p (S2 (PR (singleBlockUnit p))) = _
      rw [singleBlockLinearMap_apply_eq_sum S2 (PR (singleBlockUnit p))]
      simp only [singleBlockDual, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [show PR (singleBlockUnit p) t.1 t.2.1 t.2.2 =
        ∑ s, hd.coprodCoeff (singleBlockUnit p) t s * τLM (singleBlockUnit s) from
        hd.partialTraceRightCoprod_coord (singleBlockUnit p) t, Finset.sum_mul]
    simp_rw [h1]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hd.coprodCoeff_eq_sum (S2 (singleBlockUnit t)) t s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hstep2 : ∀ s, (∑ t, hd.coprodCoeff (S2 (singleBlockUnit t)) t s) =
      hd.leftCoint 1 * singleBlockDual s (singleBlockIntegral e m) := fun s ↦ by
    have hA : (∑ t, hd.coprodCoeff (S2 (singleBlockUnit t)) t s) =
        ∑ u, ∑ v, hd.coprodCoeff (S2 (singleBlockUnit v)) u v *
          singleBlockDual s (hd.antipodeLM (singleBlockUnit u)) := by
      have hco : ∀ t, hd.coprodCoeff (S2 (singleBlockUnit t)) t s =
          ∑ u, ∑ v, hd.coprodCoeff (hd.antipodeLM (singleBlockUnit t)) u v *
            singleBlockDual t (hd.antipodeLM (singleBlockUnit v)) *
            singleBlockDual s (hd.antipodeLM (singleBlockUnit u)) := fun t ↦ by
        have h := congrFun (congrFun (congrFun (congrFun
          (hd.coprod_antipode (hd.antipodeLM (singleBlockUnit t))) t.1) s.1)
          ⟨0, t.2.1, s.2.1⟩) ⟨0, t.2.2, s.2.2⟩
        simpa [coprodCoeff, Finset.sum_apply, Matrix.sum_apply, singleBlockSeqKron,
          singleBlockDual, S2, mul_assoc] using h
      simp_rw [hco]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun v _ ↦ ?_)
      have hlin : hd.coprodCoeff (S2 (singleBlockUnit v)) u v =
          ∑ t, singleBlockDual t (hd.antipodeLM (singleBlockUnit v)) *
            hd.coprodCoeff (hd.antipodeLM (singleBlockUnit t)) u v := by
        have h := congrFun (congrFun (congrFun (congrFun
          (singleBlockLinearMap_apply_eq_sum ((singleBlockCoprodLM L K).comp hd.antipodeLM)
            (hd.antipodeLM (singleBlockUnit v))) u.1) v.1)
          ⟨0, u.2.1, v.2.1⟩) ⟨0, u.2.2, v.2.2⟩
        simpa [coprodCoeff, singleBlockCoprodLM, S2, Finset.sum_apply, Matrix.sum_apply] using h
      rw [hlin, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hB : (∑ u, ∑ v, hd.coprodCoeff (S2 (singleBlockUnit v)) u v *
          singleBlockDual s (hd.antipodeLM (singleBlockUnit u))) =
        ∑ u, ∑ w, hd.coprodCoeff (singleBlockIntegral e m) u w *
          singleBlockDual s (hd.antipodeLM (singleBlockUnit u)) *
          hd.leftCoint (∑ v, ∑ q, hd.coprodCoeff (singleBlockUnit w) v q •
            (hd.antipodeLM (singleBlockUnit v) * singleBlockUnit q)) := by
      have hS2exp : ∀ u v, hd.coprodCoeff (S2 (singleBlockUnit v)) u v =
          ∑ p, ∑ q, hd.coprodCoeff (singleBlockIntegral e m) p q *
            hd.leftCoint (hd.antipodeLM (singleBlockUnit v) * singleBlockUnit q) *
            hd.coprodCoeff (singleBlockUnit p) u v := fun u v ↦ by
        rw [hd.coprodCoeff_eq_sum (S2 (singleBlockUnit v)) u v]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [show singleBlockDual p (S2 (singleBlockUnit v)) =
          ∑ q, hd.coprodCoeff (singleBlockIntegral e m) p q *
            hd.leftCoint (hd.antipodeLM (singleBlockUnit v) * singleBlockUnit q) from
          (hd.thetaL_leftCoint_mul (hd.antipodeLM (singleBlockUnit v)) p).symm, Finset.sum_mul]
      simp_rw [hS2exp]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp only [Finset.sum_mul, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      have hswap : ∀ q v, (∑ p, hd.coprodCoeff (singleBlockIntegral e m) p q *
            hd.leftCoint (hd.antipodeLM (singleBlockUnit v) * singleBlockUnit q) *
            hd.coprodCoeff (singleBlockUnit p) u v *
            singleBlockDual s (hd.antipodeLM (singleBlockUnit u))) =
          ∑ w, hd.coprodCoeff (singleBlockIntegral e m) u w *
            singleBlockDual s (hd.antipodeLM (singleBlockUnit u)) *
            (hd.coprodCoeff (singleBlockUnit w) v q *
              hd.leftCoint (hd.antipodeLM (singleBlockUnit v) * singleBlockUnit q)) :=
          fun q v ↦ by
        have hc := hd.coprodCoeff_coassoc (singleBlockIntegral e m) u v q
        calc _ = (∑ p, hd.coprodCoeff (singleBlockIntegral e m) p q *
              hd.coprodCoeff (singleBlockUnit p) u v) *
              (hd.leftCoint (hd.antipodeLM (singleBlockUnit v) * singleBlockUnit q) *
                singleBlockDual s (hd.antipodeLM (singleBlockUnit u))) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = (∑ w, hd.coprodCoeff (singleBlockIntegral e m) u w *
              hd.coprodCoeff (singleBlockUnit w) v q) *
              (hd.leftCoint (hd.antipodeLM (singleBlockUnit v) * singleBlockUnit q) *
                singleBlockDual s (hd.antipodeLM (singleBlockUnit u))) := by rw [hc]
          _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h3 : (∑ v, ∑ p, ∑ q, hd.coprodCoeff (singleBlockIntegral e m) p q *
            hd.leftCoint (hd.antipodeLM (singleBlockUnit v) * singleBlockUnit q) *
            hd.coprodCoeff (singleBlockUnit p) u v *
            singleBlockDual s (hd.antipodeLM (singleBlockUnit u))) =
          ∑ v, ∑ q, ∑ w, hd.coprodCoeff (singleBlockIntegral e m) u w *
            singleBlockDual s (hd.antipodeLM (singleBlockUnit u)) *
            (hd.coprodCoeff (singleBlockUnit w) v q *
              hd.leftCoint (hd.antipodeLM (singleBlockUnit v) * singleBlockUnit q)) :=
        Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun q _ ↦ hswap q v)
      rw [h3, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    rw [hA, hB]; simp_rw [hd.antipode_left_axiom, map_smul, smul_eq_mul]
    calc _ = hd.leftCoint 1 * ∑ u,
          (∑ w, hd.coprodCoeff (singleBlockIntegral e m) u w *
            singleBlockCounit e hd.hm (singleBlockUnit w)) *
            singleBlockDual s (hd.antipodeLM (singleBlockUnit u)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = hd.leftCoint 1 * ∑ u, singleBlockDual u (singleBlockIntegral e m) *
            singleBlockDual s (hd.antipodeLM (singleBlockUnit u)) := by
          congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [hd.coprodCoeff_counit_right]
      _ = hd.leftCoint 1 * singleBlockDual s (singleBlockIntegral e m) := by
          congr 1
          have h := singleBlockLinearMap_apply_eq_sum
            ((singleBlockDualCoordLM s).comp hd.antipodeLM) (singleBlockIntegral e m)
          simpa [hd.antipode_integral] using h.symm
  rw [hstep1]; simp_rw [hstep2]
  have hsumΛ : (∑ s, τLM (singleBlockUnit s) *
      (hd.leftCoint 1 * singleBlockDual s (singleBlockIntegral e m))) =
      τLM (singleBlockIntegral e m) * hd.leftCoint 1 := by
    rw [singleBlockLinearMap_apply_eq_sum τLM (singleBlockIntegral e m), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring
  rw [hsumΛ]; congr 1
  change singleBlockBlockTraceState (singleBlockIntegral e m) = _
  simp only [singleBlockBlockTraceState, singleBlockIntegral]
  rw [Finset.sum_eq_single e (fun c _ hc ↦ by simp [hc]) (by simp)]; simp [hd.hme]

/-- **Unconditional Haar cointegral for every positive-multiplicity fusion-ring solution**
(Larson–Radford 1988 trace collapse): `SingleBlockHopfData` yields `HasHaarCointegral L`. -/
theorem hasHaarCointegral_of_pos (hd : SingleBlockHopfData Nf m e dual F L K) :
    HasHaarCointegral L := by
  obtain ⟨hgSq, hS4⟩ := hd.gMat_sq_and_antipode_pow_four
  choose β hβ0 hβ2 using fun a ↦ exists_pow_eq_of_ne_zero
    (mul_ne_zero (inv_ne_zero (hd.hγ a)) (hd.hγ (dual a))) (by omega : 0 < 2)
  let J : ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ := fun a ↦ β a • hd.gMat a
  have hJ2 : ∀ a, J a * J a = 1 := fun a ↦ by
    dsimp only [J]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, hβ2 a, hgSq a, smul_smul]
    have hc : (hd.γ a)⁻¹ * hd.γ (dual a) * (hd.γ a * (hd.γ (dual a))⁻¹) = 1 := by
      field_simp [hd.hγ a, hd.hγ (dual a)]
    rw [hc, one_smul]
  let qM : ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ := fun a ↦ (2 : ℂ)⁻¹ • (1 + J a)
  have hqM2 : ∀ a, qM a * qM a = qM a := fun a ↦ by
    simp only [qM, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, hJ2 a]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  let pa : Fin r → ℕ := fun a ↦ Module.finrank ℂ (LinearMap.range (Matrix.toLin' (qM a)))
  have hpa_le : ∀ a, pa a ≤ m a := fun a ↦
    (Submodule.finrank_le _).trans_eq (by simp)
  let da : Fin r → ℤ := fun a ↦ 2 * (pa a : ℤ) - (m a : ℤ)
  have hJtr : ∀ a, (J a).trace = (da a : ℂ) := fun a ↦ by
    have hqtr : (qM a).trace = (pa a : ℂ) := trace_eq_finrank_range_of_mul_self (hqM2 a)
    have hJq : J a = (2 : ℂ) • qM a - 1 := by ext i j; simp [qM]
    rw [hJq, Matrix.trace_sub, Matrix.trace_smul, hqtr, Matrix.trace_one, Fintype.card_fin]
    simp [da]
  have hγ_da : ∀ a, (hd.γ a)⁻¹ * (hd.γ (dual a))⁻¹ = ((da a) ^ 2 : ℂ) := fun a ↦ by
    rw [← hJtr a]; simp only [J, Matrix.trace_smul, smul_eq_mul, hd.trace_gMat, mul_pow, hβ2 a]
    field_simp [hd.hγ a, hd.hγ (dual a)]
  have hlam1_int : hd.leftCoint 1 = ((∑ a : Fin r, (da a) ^ 2 : ℤ) : ℂ) := by
    simp only [leftCoint, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, Matrix.mul_one,
      hd.trace_gMat, hγ_da, Int.cast_sum, Int.cast_pow]
  obtain ⟨k, hk⟩ := hd.trace_S2_comp_PR_eq_int hS4
  have hTR_tr_LR := hd.trace_S2_comp_PR_eq_leftCoint_one
  have hDpos : 0 < singleBlockDimSq m := singleBlockDimSq_pos (hd.hm e)
  have hDne : (singleBlockDimSq m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hdiv : (singleBlockDimSq m : ℤ) * k = ∑ a : Fin r, (da a) ^ 2 := by
    have hc : (((singleBlockDimSq m : ℤ) * k : ℤ) : ℂ) =
        ((∑ a : Fin r, (da a) ^ 2 : ℤ) : ℂ) := by
      push_cast; rw [← hk, hTR_tr_LR, ← mul_assoc, mul_inv_cancel₀ hDne, one_mul, hlam1_int]
      push_cast; rfl
    exact Int.cast_injective hc
  have hda_le : ∀ a : Fin r, (da a) ^ 2 ≤ (m a : ℤ) ^ 2 := fun a ↦ by
    have := hpa_le a; nlinarith [show da a = 2 * (pa a : ℤ) - (m a : ℤ) from rfl]
  have hsum_le : ∑ a : Fin r, (da a) ^ 2 ≤ (singleBlockDimSq m : ℤ) := by
    simpa [singleBlockDimSq, pow_two] using Finset.sum_le_sum fun a _ ↦ hda_le a
  have hsum_pos : 1 ≤ ∑ a : Fin r, (da a) ^ 2 := by
    have he1 : (da e) ^ 2 = 1 := by
      have := hpa_le e; have hme := hd.hme
      have : pa e = 0 ∨ pa e = 1 := by omega
      rcases this with h | h <;> simp [da, h, hme]
    rw [← he1]; exact Finset.single_le_sum (fun a _ ↦ sq_nonneg _) (Finset.mem_univ e)
  have hk1 : k = 1 := by
    nlinarith [show (0 : ℤ) < (singleBlockDimSq m : ℤ) by exact_mod_cast hDpos]
  have hda_eq : ∀ a : Fin r, (da a) ^ 2 = (m a : ℤ) ^ 2 := fun a ↦
    (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun b _ ↦ hda_le b)).mp
      (by simpa [singleBlockDimSq, pow_two, hk1] using hdiv.symm) a (Finset.mem_univ a)
  have hg_scalar : ∀ a : Fin r, (hd.γ a)⁻¹ • hd.gMat a = (m a : ℂ) • 1 := fun a ↦ by
    have hpa0m : pa a = 0 ∨ pa a = m a := by
      have h1 := hda_eq a; have h2 := hpa_le a
      have h3 : (2 * (pa a : ℤ) - (m a : ℤ)) ^ 2 = (m a : ℤ) ^ 2 := h1
      have h4 : (pa a : ℤ) * ((pa a : ℤ) - (m a : ℤ)) = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h | h <;> omega
    have hJsc : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ J a = σ • 1 := by
      rcases hpa0m with h0 | hm_eq
      · have hq0 : qM a = 0 := Matrix.ext fun i j ↦ by
          have hbot := Submodule.finrank_eq_zero.mp h0
          have hmem : qM a *ᵥ Pi.single j (1 : ℂ) ∈ LinearMap.range (Matrix.toLin' (qM a)) :=
            ⟨Pi.single j 1, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmem i
        exact ⟨-1, Or.inr rfl, by
          ext i j; have := congrFun (congrFun hq0 i) j
          simp [qM] at this ⊢; linear_combination 2 * this⟩
      · have hq1 : qM a = 1 := Matrix.ext fun i j ↦ by
          have htop : LinearMap.range (Matrix.toLin' (qM a)) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by simpa [pa, Module.finrank_pi] using hm_eq)
          obtain ⟨v, hv⟩ :
              Pi.single j (1 : ℂ) ∈ LinearMap.range (Matrix.toLin' (qM a)) := by
            rw [htop]; trivial
          have hfix : qM a *ᵥ Pi.single j (1 : ℂ) = Pi.single j (1 : ℂ) := by
            rw [← hv, Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hqM2 a]
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using
            congrFun hfix i
        exact ⟨1, Or.inl rfl, by
          ext i j; have := congrFun (congrFun hq1 i) j
          simp [qM] at this ⊢; linear_combination 2 * this⟩
    obtain ⟨σ, hσ, hJσ⟩ := hJsc
    have htr : β a * (hd.γ (dual a))⁻¹ = σ * (m a : ℂ) := by
      have := congrArg Matrix.trace hJσ
      simpa [J, Matrix.trace_smul, hd.trace_gMat, Matrix.trace_one] using this
    have hg1 : hd.gMat a = ((β a)⁻¹ * σ) • 1 := by
      have := congrArg ((β a)⁻¹ • ·) hJσ
      simpa [J, smul_smul, inv_mul_cancel₀ (hβ0 a)] using this
    rw [hg1, smul_smul]; congr 1
    have hγinv : (hd.γ a)⁻¹ = (β a) ^ 2 * (hd.γ (dual a))⁻¹ := by
      rw [hβ2 a]; field_simp [hd.hγ a, hd.hγ (dual a)]
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    calc (hd.γ a)⁻¹ * ((β a)⁻¹ * σ) = (β a * (hd.γ (dual a))⁻¹) * σ := by
          rw [hγinv]; field_simp [hβ0 a]
      _ = (m a : ℂ) := by rw [htr]; linear_combination (m a : ℂ) * hσ2
  have hlam_eq_τ : hd.leftCoint = (singleBlockDimSq m : ℂ) • singleBlockTraceStateLM m :=
    LinearMap.ext fun X ↦ by
      change (∑ a, (hd.γ a)⁻¹ * (hd.gMat a * X a).trace) =
        (singleBlockDimSq m : ℂ) * singleBlockBlockTraceState X
      simp only [singleBlockBlockTraceState]
      rw [← mul_assoc, mul_inv_cancel₀ hDne, one_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.smul_mul, hg_scalar a, Matrix.smul_mul,
        Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  refine ⟨K, hd.hLK, hd.hKL, fun X ↦ funext fun a ↦ Matrix.ext fun i i' ↦ ?_⟩
  have h1 := congrArg (fun u : SingleBlockBlockAlg m →ₗ[ℂ] ℂ ↦ u X)
    (hd.leftCoint_isLeft (singleBlockDualCoordLM ⟨a, i, i'⟩))
  have hL : hd.convDual (singleBlockDualCoordLM ⟨a, i, i'⟩) hd.leftCoint X =
      (singleBlockDimSq m : ℂ) *
        singleBlockPartialTraceRight (singleBlockCoprod L K X) a i i' := by
    rw [show singleBlockPartialTraceRight (singleBlockCoprod L K X) a i i' =
      singleBlockDual ⟨a, i, i'⟩ (singleBlockPartialTraceRightCoprodLM L K X) from rfl,
      hd.partialTraceRightCoprod_coord, Finset.mul_sum]
    simp only [convDual, LinearMap.coe_mk, AddHom.coe_mk, singleBlockDualCoordLM_apply,
      singleBlockDual_singleBlockUnit, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, hlam_eq_τ,
      LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL, hlam_eq_τ] at h1
  change (singleBlockDimSq m : ℂ) *
      singleBlockPartialTraceRight (singleBlockCoprod L K X) a i i' =
      (1 : SingleBlockBlockAlg m) a i i' *
        ((singleBlockDimSq m : ℂ) * singleBlockBlockTraceState X) at h1
  have h2 : (singleBlockDimSq m : ℂ) *
      singleBlockPartialTraceRight (singleBlockCoprod L K X) a i i' =
      (singleBlockDimSq m : ℂ) *
        ((singleBlockBlockTraceState X • 1 : SingleBlockBlockAlg m) a i i') := by
    rw [h1]; simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact mul_left_cancel₀ hDne h2

end SingleBlockHopfData

/-! ### Unconditional fusion-ring Haar cointegral, local Ocneanu rigidity, and phase invariance -/

section UnconditionalFusionRigidity

/-- **Unconditional Haar cointegral for every fusion ring:** for any fusion ring
`MPOTensor.IsFusionRing Nf e dual`, arbitrary action multiplicities `m : Fin r → ℕ`, arbitrary
fusion `F`-symbols `F : FusionFSymbols Nf` (no unitarity or normalization), and any invertible
coupled-pentagon solution `L ∈ SingleBlockCoupledPentagonLocus (m := m) F` (no unitarity or
unitarizability), `HasHaarCointegral L` holds unconditionally. -/
theorem hasHaarCointegral_of_isFusionRing {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    (hL : L ∈ SingleBlockCoupledPentagonLocus (m := m) F) : HasHaarCointegral L := by
  rcases hL with ⟨hInv, hPent⟩
  rcases eq_zero_or_forall_pos_of_isFusionRing hN hInv with hm0 | hm
  · choose K hLK hKL using hInv
    exact ⟨K, hLK, hKL, fun _ ↦ funext fun a ↦ Matrix.ext fun i ↦ (hm0 a ▸ i).elim0⟩
  · have ⟨hme, hdual_m⟩ := eq_one_and_dual_eq_of_isFusionRing_pos hN hm hInv
    choose K hLK hKL using hInv
    choose Ci hCCi hCiC using exists_singleBlockPairC_inv hN hm hme hdual_m hLK hKL hPent
    choose γ hγ hCB' using exists_singleBlockZigzag_gamma hN hm hme hLK hKL hPent Ci hCCi
    exact SingleBlockHopfData.hasHaarCointegral_of_pos
      ⟨hN, hm, hme, hdual_m, hLK, hKL, hPent, Ci, hCCi, hCiC, γ, hγ, hCB'⟩

/-- On any fusion ring, `HaarCoupledPentagonLocus F` coincides with the entire
`SingleBlockCoupledPentagonLocus F`. -/
theorem haarCoupledPentagonLocus_eq_coupledPentagonLocus_of_isFusionRing {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} (m : Fin r → ℕ)
    {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) (F : FusionFSymbols Nf) :
    HaarCoupledPentagonLocus (m := m) F = SingleBlockCoupledPentagonLocus (m := m) F :=
  Set.Subset.antisymm (fun _ hL ↦ hL.1) fun _ hL ↦
    ⟨hL, hasHaarCointegral_of_isFusionRing hN hL⟩

/-- **Unconditional local orbit openness on `SingleBlockCoupledPentagonLocus F`** for every fusion
ring, arbitrary `m`, and arbitrary `F`. -/
theorem exists_open_nhds_gaugeEquiv_of_mem_coupledPentagon_of_isFusionRing {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    (hL : L ∈ SingleBlockCoupledPentagonLocus (m := m) F) :
    ∃ U : Set (SingleBlockLSymbols Nf m), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, SingleBlockCoupledPentagon F L' → SingleBlockLSymbolGaugeEquiv L' L :=
  exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon
    ⟨hL, hasHaarCointegral_of_isFusionRing hN hL⟩

/-- **Unconditional local Ocneanu rigidity on the entire `SingleBlockCoupledPentagonLocus F`** for
every fusion ring, arbitrary `m`, and arbitrary `F`. -/
theorem locallyRigidSingleBlockLSymbols_coupledPentagonLocus_of_isFusionRing {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} (m : Fin r → ℕ)
    {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) (F : FusionFSymbols Nf) :
    LocallyRigidSingleBlockLSymbols (SingleBlockCoupledPentagonLocus (m := m) F) := by
  rw [← haarCoupledPentagonLocus_eq_coupledPentagonLocus_of_isFusionRing m hN F]
  exact locallyRigidSingleBlockLSymbols_haarCoupledPentagonLocus m F

/-- **Unconditional orbit closedness inside `SingleBlockCoupledPentagonLocus F`** for every fusion
ring, arbitrary `m`, and arbitrary `F`. -/
theorem closure_orbit_inter_coupledPentagon_eq_of_isFusionRing {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) {F : FusionFSymbols Nf}
    {L₀ : SingleBlockLSymbols Nf m}
    (hL₀ : L₀ ∈ SingleBlockCoupledPentagonLocus (m := m) F) :
    closure { L : SingleBlockLSymbols Nf m | SingleBlockLSymbolGaugeEquiv L L₀ } ∩
      SingleBlockCoupledPentagonLocus F =
      { L : SingleBlockLSymbols Nf m | SingleBlockLSymbolGaugeEquiv L L₀ } :=
  closure_orbit_inter_coupledPentagon_eq_of_mem_haar
    ⟨hL₀, hasHaarCointegral_of_isFusionRing hN hL₀⟩

namespace FusionPointwiseNormalMPSGroundPath

/-- **Unconditional varying-bond phase invariance on any fusion ring:** no Haar-cointegral,
unitarizability, or local-rigidity hypothesis is needed on either endpoint. -/
theorem singleBlockLSymbolGaugeEquiv_endpoints_of_isFusionRing
    {r d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ : Fin r → ℕ} (hχ : ∀ a, 0 < χ a)
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual)
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P)
    {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁}
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hEnd₀ : IsUniqueGroundLine h₀ A₀) (hEnd₁ : IsUniqueGroundLine h₁ A₁)
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ a * D₁)) (Fin D₁) ℂ}
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O a) A₀) (fun _ ↦ A₀) (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O a) A₁) (fun _ ↦ A₁) (VA₁ a) (WA₁ a))
    {F : FusionFSymbols Nf}
    (hSub : RealizedSingleBlockLSymbols O WF m ⊆ SingleBlockCoupledPentagonLocus F) :
    SingleBlockLSymbolGaugeEquiv
      (singleBlockActionLMatrix WF VA₀ WA₀) (singleBlockActionLMatrix WF VA₁ WA₁) :=
  Q.singleBlockLSymbolGaugeEquiv_endpoints_of_locallyRigid hχ VF WF hF hA₀ hA₁ hEnd₀ hEnd₁
    hAct₀ hAct₁ hSub
    (locallyRigidSingleBlockLSymbols_coupledPentagonLocus_of_isFusionRing m hN F)

/-- **Unconditional embedded varying-bond phase invariance on any fusion ring (fixed `F`).** -/
theorem actionLMatrixGaugeEquiv_embedded_endpoints_of_isFusionRing
    {r d₀ d₁ D₀ D₁ d : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ χ : Fin r → ℕ}
    (hχ : ∀ a, 0 < χ a) {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {E₀ : Matrix (Fin d) (Fin d₀) ℂ} {E₁ : Matrix (Fin d) (Fin d₁) ℂ}
    (emb₀ : MultiBlockFusionEndpointEmbedding (fun _ : Fin 1 ↦ A₀) O₀ WF₀ O WF E₀)
    (emb₁ : MultiBlockFusionEndpointEmbedding (fun _ : Fin 1 ↦ A₁) O₁ WF₁ O WF E₁)
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P)
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hEnd₀ : IsUniqueGroundLine h₀ (rotatePhysical E₀ A₀))
    (hEnd₁ : IsUniqueGroundLine h₁ (rotatePhysical E₁ A₁))
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ ↦ A₀) (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ ↦ A₁) (VA₁ a) (WA₁ a))
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_locallyRigid hχ VF WF hF emb₀ emb₁ hA₀
    hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁
    (realizedSingleBlockLSymbols_subset_coupledPentagon VF WF hF hFmove)
    (locallyRigidSingleBlockLSymbols_coupledPentagonLocus_of_isFusionRing m hN F)

/-- **Unconditional embedded varying-bond phase invariance on any fusion ring for normal pairwise
gauge-phase-inequivalent ambient MPOs** (automatic `F`-symbols, no Haar/unitarizability
hypothesis). -/
theorem actionLMatrixGaugeEquiv_embedded_endpoints_of_isNormal_isFusionRing
    {r d₀ d₁ D₀ D₁ d : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ χ : Fin r → ℕ}
    (hχ : ∀ a, 0 < χ a) {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {E₀ : Matrix (Fin d) (Fin d₀) ℂ} {E₁ : Matrix (Fin d) (Fin d₁) ℂ}
    (emb₀ : MultiBlockFusionEndpointEmbedding (fun _ : Fin 1 ↦ A₀) O₀ WF₀ O WF E₀)
    (emb₁ : MultiBlockFusionEndpointEmbedding (fun _ : Fin 1 ↦ A₁) O₁ WF₁ O WF E₁)
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P)
    (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hEnd₀ : IsUniqueGroundLine h₀ (rotatePhysical E₀ A₀))
    (hEnd₁ : IsUniqueGroundLine h₁ (rotatePhysical E₁ A₁))
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ ↦ A₀) (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ ↦ A₁) (VA₁ a) (WA₁ a))
    (hO : ∀ a, Kraus.IsNormal (O a)) (hneO : MPSTensor.BlocksNotGaugePhaseEquiv O) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_isFusionRing hχ hN VF WF hF emb₀ emb₁ hA₀
    hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁
    (satisfiesFusionSynthesisFMove_of_isNormal_separated hO hχ hneO VF WF hF)

end FusionPointwiseNormalMPSGroundPath

/-- **Unconditional fixed-`F` phase necessity on any fusion ring** (drops both positivity `hm` and
`HasHaarCointegral`/`IsUnitarizableSingleBlockLSymbol`). -/
theorem IsSameFusionMPOPointwiseExactMPSPhaseWithF.actionLMatrixGaugeEquiv_of_isFusionRing
    {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) {F : FusionFSymbols Nf} {m : Fin r → ℕ}
    {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (hAct₀ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ ↦ A₀) (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a,
      IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ ↦ A₁) (VA₁ a) (WA₁ a))
    (hPhase : IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) := by
  rcases hPhase with
    ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_singleBlock_action_lMatrix_eq hAct₀
  have hmem₀ :
      singleBlockActionLMatrix WF₀ VA₀ WA₀ ∈ SingleBlockCoupledPentagonLocus F := by
    rw [← hL₀']
    exact realizedSingleBlockLSymbols_subset_coupledPentagon VF WF hF hFmove
      ⟨D₀, NeZero.pos D₀, rotatePhysical E₀ A₀, VA₀', WA₀',
        (isInjective_kraus_isometry A₀ E₀ emb₀.isometry hInj₀).isNormal, hAct₀', rfl⟩
  exact IsSameFusionMPOPointwiseExactMPSPhaseWithF.actionLMatrixGaugeEquiv_of_hasHaarCointegral
    hInj₀ hInj₁ hAct₀ hAct₁ (hasHaarCointegral_of_isFusionRing hN hmem₀)
    ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩

/-- **Non-unitarizable `ℤ₂` witness:** on the `ℤ₂` fusion ring with `m = 1`, there exist
`F`-symbols and a coupled-pentagon solution `L ∈ SingleBlockCoupledPentagonLocus F` which is NOT
unitarizable (`¬ IsUnitarizableSingleBlockLSymbol L`) yet carries `HasHaarCointegral L`. -/
theorem exists_nonUnitarizable_hasHaarCointegral_z2 :
    let Nf : Fin 2 → Fin 2 → Fin 2 → ℕ := fun a b c ↦ if a + b = c then 1 else 0
    let m : Fin 2 → ℕ := fun _ ↦ 1
    ∃ (F : FusionFSymbols Nf) (L : SingleBlockLSymbols Nf m),
      L ∈ SingleBlockCoupledPentagonLocus (m := m) F ∧
      ¬ IsUnitarizableSingleBlockLSymbol L ∧ HasHaarCointegral L := by
  intro Nf m
  have hN : MPOTensor.IsFusionRing Nf (0 : Fin 2) id :=
    { assoc := fun a b c f ↦ by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases f <;> simp [Nf]
      isFusionUnit := fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [Nf]
      dual_dual := fun _ ↦ rfl
      apply_unit := fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [Nf]
      dual_anti := fun a b c ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [Nf] }
  let val : Fin 2 → Fin 2 → ℂ := fun a b ↦ if a = 1 ∧ b = 0 then 2 else 1
  have hval0 : ∀ a b, val a b ≠ 0 := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> norm_num [val]
  let L : SingleBlockLSymbols Nf m := fun a b _ _ ↦ val a b
  let F : FusionFSymbols Nf := fun a b c _ _ _ ↦
    (val b c * val a (b + c)) * (val a b * val (a + b) c)⁻¹
  have hInv : IsInvertibleSingleBlockLSymbol L := fun a b ↦ by
    let K : Matrix (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
        (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) ℂ :=
      fun _ _ ↦ (val a b)⁻¹
    refine ⟨K, Matrix.ext fun ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩ ↦ ?_,
      Matrix.ext fun ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩ ↦ ?_⟩
    · obtain rfl := Fin.eq_zero z₁; obtain rfl := Fin.eq_zero z₂
      obtain rfl := Fin.eq_zero i₁; obtain rfl := Fin.eq_zero i₂
      obtain rfl := Fin.eq_zero j₁; obtain rfl := Fin.eq_zero j₂
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_sigma]
      rw [Finset.sum_eq_single (a + b) (fun c _ hc ↦ by
        simp only [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun μ _ ↦
          absurd μ.isLt (by simp [Nf, hc.symm])) (by simp)]
      simp [Nf, m, L, K, mul_inv_cancel₀ (hval0 a b)]
    · obtain rfl := Fin.eq_zero k₁; obtain rfl := Fin.eq_zero k₂
      have hc1 : a + b = c₁ := by by_contra h; exact absurd μ₁.isLt (by simp [Nf, h])
      have hc2 : a + b = c₂ := by by_contra h; exact absurd μ₂.isLt (by simp [Nf, h])
      subst hc1; subst hc2
      have hμ : μ₁ = μ₂ := Fin.ext (by
        have h1 := μ₁.isLt; have h2 := μ₂.isLt; simp [Nf] at h1 h2; omega)
      subst hμ
      rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_sigma]
      simp [m, L, K, inv_mul_cancel₀ (hval0 a b)]
  have hPent : SingleBlockCoupledPentagon F L := fun a b c d f i j k l' μ ν ↦ by
    have hf : b + c = f := by by_contra h; exact absurd μ.isLt (by simp [Nf, h])
    have hd : a + f = d := by by_contra h; exact absurd ν.isLt (by simp [Nf, h])
    subst hf; subst hd
    rw [Finset.sum_eq_single (a + b) (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun η _ ↦ absurd η.isLt (by simp [Nf, hv.symm])) (by simp)]
    have h1 : Nf a b (a + b) = 1 := by simp [Nf]
    have h2 : Nf (a + b) c (a + (b + c)) = 1 := by simp [Nf, add_assoc]
    have hLsum : (∑ n : Fin (m (a + b)), ∑ η : Fin (Nf a b (a + b)),
        ∑ χ : Fin (Nf (a + b) c (a + (b + c))), L a b ⟨0, i, j⟩ ⟨a + b, n, η⟩ *
          L (a + b) c ⟨0, n, k⟩ ⟨a + (b + c), l', χ⟩ *
          F a b c (a + (b + c)) ⟨a + b, η, χ⟩ ⟨b + c, μ, ν⟩) =
        val a b * val (a + b) c * ((val b c * val a (b + c)) * (val a b * val (a + b) c)⁻¹) := by
      simp [h1, h2, m, L, F]
    rw [hLsum, mul_comm (val b c * val a (b + c)), ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero (hval0 a b) (hval0 (a + b) c)), one_mul]
    simp [m, L]
  have hmem : L ∈ SingleBlockCoupledPentagonLocus (m := m) F := ⟨hInv, hPent⟩
  refine ⟨F, L, hmem, ?_, hasHaarCointegral_of_isFusionRing hN hmem⟩
  rintro ⟨L₀, hU₀, G, hreg⟩
  have hnorm_unit : ∀ a b (p : SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
      (q : FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0),
      ‖L₀ a b p q‖ = 1 := fun a b p q ↦ by
    have h := congrFun (congrFun (hU₀ a b).2 p) p
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_sigma] at h
    have hq : q.1 = a + b := by
      by_contra hne; exact absurd q.2.2.isLt (by simp [Nf, Ne.symm hne])
    rw [Finset.sum_eq_single (a + b) (fun c _ hc ↦ by
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun μ _ ↦
        absurd μ.isLt (by simp [Nf, hc.symm])) (by simp)] at h
    simp only [Fintype.sum_prod_type] at h
    have huniq : ∀ x : Fin (m (a + b)), x = ⟨0, by simp [m]⟩ := fun x ↦ Fin.ext (by
      have := x.isLt; dsimp [m] at this ⊢; omega)
    have hμ : ∀ μ : Fin (Nf a b (a + b)), μ = ⟨0, by simp [Nf]⟩ := fun μ ↦ Fin.ext (by
      have := μ.isLt; simp [Nf] at this; omega)
    have hqe : q = ⟨a + b, ⟨0, by simp [m]⟩, ⟨0, by simp [Nf]⟩⟩ := by
      rcases q with ⟨c, x, μ⟩; dsimp at hq; subst hq
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (huniq x) (hμ μ)))
    rw [hqe]
    rw [Finset.sum_eq_single ⟨0, by simp [m]⟩ (fun x _ hx ↦ (hx (huniq x)).elim) (by simp),
      Finset.sum_eq_single ⟨0, by simp [Nf]⟩ (fun μ _ hμ' ↦ (hμ' (hμ μ)).elim)
        (by simp)] at h
    rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at h
    let q0 : FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0 :=
      ⟨a + b, ⟨0, by simp [m]⟩, ⟨0, by simp [Nf]⟩⟩
    have hr : ‖L₀ a b p q0‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [norm_nonneg (L₀ a b p q0)]
  have heval : ∀ (a b c : Fin 2) (hc : a + b = c), val a b =
      (G a).val 0 0 * (G b).val 0 0 * ((G c)⁻¹).val 0 0 *
        L₀ a b ⟨0, 0, 0⟩ ⟨c, 0, ⟨0, by simp [Nf, hc]⟩⟩ := fun a b c hc ↦ by
    have h := congrFun (congrFun (congrFun (congrFun hreg a) b) ⟨0, 0, 0⟩)
      ⟨c, 0, ⟨0, by simp [Nf, hc]⟩⟩
    simpa [L, regaugeSingleBlockLSymbols, m, Fin.sum_univ_one] using h
  have hG1 : (G 1).val 0 0 * ((G 1)⁻¹).val 0 0 = 1 := by
    simpa [Matrix.mul_apply, m] using congrFun (congrFun (Units.mul_inv (G 1)) 0) 0
  have h01 : ‖(G 0).val 0 0‖ = 1 := by
    have h := congrArg norm (heval 0 1 1 rfl)
    let u01 := L₀ 0 1 ⟨0, 0, 0⟩ ⟨1, 0, ⟨0, by simp [Nf]⟩⟩
    have hmul : (G 0).val 0 0 * (G 1).val 0 0 * ((G 1)⁻¹).val 0 0 * u01 =
        (G 0).val 0 0 * u01 := by linear_combination (G 0).val 0 0 * u01 * hG1
    rw [hmul, norm_mul, hnorm_unit, mul_one] at h; simpa [val] using h.symm
  have h10 : ‖(G 0).val 0 0‖ = 2 := by
    have h := congrArg norm (heval 1 0 1 rfl)
    let u10 := L₀ 1 0 ⟨0, 0, 0⟩ ⟨1, 0, ⟨0, by simp [Nf]⟩⟩
    have hmul : (G 1).val 0 0 * (G 0).val 0 0 * ((G 1)⁻¹).val 0 0 * u10 =
        (G 0).val 0 0 * u10 := by linear_combination (G 0).val 0 0 * u10 * hG1
    rw [hmul, norm_mul, hnorm_unit, mul_one] at h; simpa [val] using h.symm
  linarith

end UnconditionalFusionRigidity

end MPSTensor.MPOSymmetry
