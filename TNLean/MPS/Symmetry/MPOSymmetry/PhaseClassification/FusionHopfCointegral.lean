/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionSingleBlockWeakHopf
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwisePhaseClassification
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionUnconditionalPhaseClassification
import Mathlib.RingTheory.PiTensorProduct
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockGlobalDimPos
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockWeakHopfAntipodeAxioms
import TNLean.MPS.Tensor.Physical.PhysicalIndexMixing
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Unconditional Haar cointegral and local Ocneanu rigidity on every fusion ring

Eliminates the unitarizability and `HasHaarCointegral` restrictions of
`FusionHaarCointegral` and `FusionUnconditionalPhaseClassification` for every fusion
ring `MPOTensor.IsFusionRing Nf e dual`, arbitrary action multiplicities `m : Fin r → ℕ`,
arbitrary fusion `F`-symbols `F : FusionFSymbols Nf` (no unitarity or normalization), and arbitrary
`L ∈ SingleBlockCoupledPentagonLocus (m := m) F` (no unitarity or unitarizability) via the `s = 1`
specialization of `MultiBlockWeakHopfData` (`FusionSingleBlockWeakHopf`):

1. `MultiBlockWeakHopfData.hasSingleBlockHaarCointegral_of_pos`: combines unimodularity,
   `S⁴ = id`, and the Larson–Radford trace identity `Tr(S² ∘ P_R) = D_m⁻¹ ρ^R_{0,0}(1) ∈ ℤ` to
   force `γ_a⁻¹ G_{a,0,0} = m_a • 1` and `HasHaarCointegral L`.
2. `hasHaarCointegral_of_isFusionRing`, locus equality, unconditional local Ocneanu rigidity,
   orbit clopenness, varying-bond phase invariance, fixed-`F` necessity, and an explicit
   non-unitarizable `ℤ₂` witness `exists_nonUnitarizable_hasHaarCointegral_z2`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 & 5; Larson–Radford 1988,
*Amer. J. Math.* 110, §§2–3; Etingof–Nikshych–Ostrik 2005, Thm. 2.3;
`docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.
-/

@[expose] public section

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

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

private theorem mbTrace_end_eq_sum {r : ℕ} {m : Fin r → ℕ}
    (T : Module.End ℂ (MultiBlockWeakHopfAlg (singleMBMult m))) :
    LinearMap.trace ℂ (MultiBlockWeakHopfAlg (singleMBMult m)) T =
      ∑ p : MultiBlockWeakHopfBasisIdx (singleMBMult m),
        mbWeakHopfDual p (T (mbWeakHopfUnit p)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (mbSingleWeakHopfBasis m), Matrix.trace]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, mbSingleWeakHopfBasis_apply]; rfl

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

/-! ### Larson–Radford trace collapse via `MultiBlockWeakHopfData` at `s = 1` -/

namespace MultiBlockWeakHopfData

variable {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  {e : Fin r} {dual : Fin r → Fin r} {F : FusionFSymbols Nf}
  {L : SingleBlockLSymbols Nf m} {K : MultiBlockLSymbolInv Nf (singleMBMult m)}

private def singleAntipodeLM
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K) :
    Module.End ℂ (MultiBlockWeakHopfAlg (singleMBMult m)) where
  toFun := hd.antipode
  map_add' := hd.antipode_add
  map_smul' α X := hd.antipode_smul α X

private def singlePRLM
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K) :
    Module.End ℂ (MultiBlockWeakHopfAlg (singleMBMult m)) where
  toFun X := fun a p₁ p₂ ↦
    ∑ q, hd.coprodCoeff X ⟨a, p₁, p₂⟩ q * mbSingleTraceStateLM m (mbWeakHopfUnit q)
  map_add' X Y := funext fun a ↦ Matrix.ext fun p₁ p₂ ↦ by
    change (∑ q, hd.coprodCoeff (X + Y) ⟨a, p₁, p₂⟩ q * mbSingleTraceStateLM m (mbWeakHopfUnit q)) =
      (∑ q, hd.coprodCoeff X ⟨a, p₁, p₂⟩ q * mbSingleTraceStateLM m (mbWeakHopfUnit q)) +
        ∑ q, hd.coprodCoeff Y ⟨a, p₁, p₂⟩ q * mbSingleTraceStateLM m (mbWeakHopfUnit q)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hadd : hd.coprodCoeff (X + Y) ⟨a, p₁, p₂⟩ q =
        hd.coprodCoeff X ⟨a, p₁, p₂⟩ q + hd.coprodCoeff Y ⟨a, p₁, p₂⟩ q := by
      simp [coprodCoeff, hd.coprod_add]
    rw [hadd, add_mul]
  map_smul' α X := funext fun a ↦ Matrix.ext fun p₁ p₂ ↦ by
    change (∑ q, hd.coprodCoeff (α • X) ⟨a, p₁, p₂⟩ q * mbSingleTraceStateLM m (mbWeakHopfUnit q)) =
      α * ∑ q, hd.coprodCoeff X ⟨a, p₁, p₂⟩ q * mbSingleTraceStateLM m (mbWeakHopfUnit q)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsm : hd.coprodCoeff (α • X) ⟨a, p₁, p₂⟩ q = α * hd.coprodCoeff X ⟨a, p₁, p₂⟩ q := by
      simp [coprodCoeff, hd.coprod_smul]
    rw [hsm]; ring

private theorem singlePRLM_dualConv
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K)
    (f : MultiBlockWeakHopfAlg (singleMBMult m) →ₗ[ℂ] ℂ)
    (X : MultiBlockWeakHopfAlg (singleMBMult m)) :
    f (hd.singlePRLM X) = hd.dualConv f (mbSingleTraceStateLM m) X := by
  rw [mbSingleLinear_apply_eq_sum f (hd.singlePRLM X)]
  dsimp only [dualConv]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change (∑ q, hd.coprodCoeff X p q * mbSingleTraceStateLM m (mbWeakHopfUnit q)) *
      f (mbWeakHopfUnit p) = _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem trace_S2_comp_PR_eq_int_single
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K)
    (hS4 : ∀ X, hd.antipode (hd.antipode (hd.antipode (hd.antipode X))) = X) :
    ∃ k : ℤ, LinearMap.trace ℂ (MultiBlockWeakHopfAlg (singleMBMult m))
      ((hd.singleAntipodeLM.comp hd.singleAntipodeLM).comp hd.singlePRLM) = (k : ℂ) := by
  let τ := mbSingleTraceStateLM m
  let PR := hd.singlePRLM
  let S2 := hd.singleAntipodeLM.comp hd.singleAntipodeLM
  have hm : ∀ a, 0 < m a := fun a ↦ by
    obtain ⟨_, hz⟩ := exists_multiBlockMult_pos_of_isFusionRing hd.hN hd.hMe hd.mem_locus.1 a 0
    exact hz
  have hdual_m : ∀ a, m (dual a) = m a :=
    (eq_one_and_dual_eq_of_isFusionRing_pos hd.hN hm (fun a b ↦ hd.mem_locus.1 a b 0 0)).2
  have hDpos : 0 < singleBlockDimSq m := singleBlockDimSq_pos (hm e)
  have hτ_coprod : ∀ X, hd.dualConv τ τ X = τ X := fun X ↦ by
    have hL : hd.dualConv τ τ X =
        weightedPairBlockTrace (singleBlockWeight m) 0
          (multiBlockExtCoprod (toMultiBlockLSymbols L) K (mbSingleToExtAlg X)) := by
      dsimp only [dualConv, τ]
      simp_rw [mbSingleTraceState_unit]
      rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type]
      simp only [weightedPairBlockTrace, Fin.sum_univ_one, singleBlockWeight,
        Complex.ofReal_natCast, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_inv_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hdiag1 : ∀ p₁ : MultiBlockWeakHopfIdx (singleMBMult m) a,
          (∑ p₂ : MultiBlockWeakHopfIdx (singleMBMult m) a,
            ∑ q : MultiBlockWeakHopfBasisIdx (singleMBMult m),
              hd.coprodCoeff X ⟨a, p₁, p₂⟩ q *
                ((singleBlockDimSq m : ℂ)⁻¹ * if p₁ = p₂ then (m a : ℂ) else 0) *
                ((singleBlockDimSq m : ℂ)⁻¹ * if q.2.1 = q.2.2 then (m q.1 : ℂ) else 0)) =
          ∑ b : Fin r, ∑ q₁ : MultiBlockWeakHopfIdx (singleMBMult m) b,
            hd.coprod X a b (p₁, q₁) (p₁, q₁) *
              ((singleBlockDimSq m : ℂ)⁻¹ * (m a : ℂ)) *
              ((singleBlockDimSq m : ℂ)⁻¹ * (m b : ℂ)) := fun p₁ ↦ by
        rw [Finset.sum_eq_single p₁ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Ne.symm h]) (by simp)]
        simp only [↓reduceIte]
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
        rw [Finset.sum_eq_single q₁ (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
        simp [coprodCoeff]
      simp_rw [hdiag1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Fintype.sum_sigma, Fin.sum_univ_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hd.coprod_eq_multiBlockExtCoprod]; ring
    rw [hL]
    exact weightedPairBlockTrace_coprod
      (singleBlockWeight_coprod_hyp hDpos hd.hN.frobenius_left hdual_m
        (fun a b ↦ hd.mem_locus.1 a b 0 0)) hd.hKL 0 (mbSingleToExtAlg X)
  have hτS2 : ∀ X, τ (S2 X) = τ X := fun X ↦ by
    change weightedBlockTrace (singleBlockWeight m) 0
        (mbSingleToExtAlg (hd.antipode (hd.antipode X))) =
      weightedBlockTrace (singleBlockWeight m) 0 (mbSingleToExtAlg X)
    simp only [weightedBlockTrace, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
    let Xa : Matrix (Fin (m a)) (Fin (m a)) ℂ := fun i j ↦ X a ⟨0, 0, i⟩ ⟨0, 0, j⟩
    have hblk : (fun i j ↦ mbSingleToExtAlg (hd.antipode (hd.antipode X)) a 0 ⟨0, i⟩ ⟨0, j⟩) =
        hd.pivotalMat a 0 0 * Xa * hd.pivotalMatInv a 0 0 := by
      ext i j
      simp [mbSingleToExtAlg, hd.antipode_sq, pivotalElem, pivotalElemInv, Matrix.mul_apply,
        Fintype.sum_sigma]
      rfl
    have htr := (congrArg Matrix.trace hblk).trans
      (by rw [Matrix.trace_mul_cycle, hd.pivotalMatInv_mul, Matrix.one_mul])
    simpa only [Matrix.trace, Matrix.diag, Xa, mbSingleToExtAlg] using htr
  have hPR2 : PR.comp PR = PR := LinearMap.ext fun X ↦ funext fun a ↦ Matrix.ext fun p₁ p₂ ↦ by
    let δ : MultiBlockWeakHopfAlg (singleMBMult m) →ₗ[ℂ] ℂ :=
      { toFun := mbWeakHopfDual ⟨a, p₁, p₂⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    change δ (PR (PR X)) = δ (PR X)
    have h1 : ∀ Y, δ (PR Y) = hd.dualConv δ τ Y := hd.singlePRLM_dualConv δ
    have hlin : ∀ Y, hd.dualConv δ τ Y =
        ∑ p, mbWeakHopfDual p Y * hd.dualConv δ τ (mbWeakHopfUnit p) := fun Y ↦ by
      simpa [h1, smul_eq_mul] using mbSingleLinear_apply_eq_sum (δ.comp PR) Y
    have hstep : hd.dualConv δ τ (PR X) = hd.dualConv (hd.dualConv δ τ) τ X := by
      rw [hlin (PR X)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (∑ q, hd.coprodCoeff X p q * τ (mbWeakHopfUnit q)) *
        hd.dualConv δ τ (mbWeakHopfUnit p) =
        ∑ q, hd.coprodCoeff X p q * hd.dualConv δ τ (mbWeakHopfUnit p) * τ (mbWeakHopfUnit q)
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, hstep, hd.dualConv_assoc,
      show hd.dualConv τ τ = τ from funext hτ_coprod, h1]
  have hPR_S2 : PR.comp S2 = S2.comp PR := LinearMap.ext fun X ↦ funext fun a ↦
    Matrix.ext fun p₁ p₂ ↦ by
      let δ : MultiBlockWeakHopfAlg (singleMBMult m) →ₗ[ℂ] ℂ :=
        { toFun := mbWeakHopfDual ⟨a, p₁, p₂⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      change δ (PR (S2 X)) = (δ.comp S2) (PR X)
      rw [hd.singlePRLM_dualConv δ, hd.singlePRLM_dualConv (δ.comp S2)]
      have hδlin : ∀ Y, δ Y = ∑ p, mbWeakHopfDual p Y * δ (mbWeakHopfUnit p) :=
        fun Y ↦ by simpa [smul_eq_mul] using mbSingleLinear_apply_eq_sum δ Y
      have hτlin : ∀ Y, τ Y = ∑ p, mbWeakHopfDual p Y * τ (mbWeakHopfUnit p) :=
        fun Y ↦ by simpa [smul_eq_mul] using mbSingleLinear_apply_eq_sum τ Y
      have hδSlin : ∀ Y, δ (hd.antipode Y) =
          ∑ p, mbWeakHopfDual p Y * δ (hd.antipode (mbWeakHopfUnit p)) :=
        fun Y ↦ by
          have h := mbSingleLinear_apply_eq_sum (δ.comp hd.singleAntipodeLM) Y
          simp only [LinearMap.comp_apply, smul_eq_mul] at h
          exact h
      have hτSlin : ∀ Y, τ (hd.antipode Y) =
          ∑ p, mbWeakHopfDual p Y * τ (hd.antipode (mbWeakHopfUnit p)) :=
        fun Y ↦ by
          have h := mbSingleLinear_apply_eq_sum (τ.comp hd.singleAntipodeLM) Y
          simp only [LinearMap.comp_apply, smul_eq_mul] at h
          exact h
      change hd.dualConv δ τ (hd.antipode (hd.antipode X)) =
        hd.dualConv (fun Y ↦ δ (S2 Y)) τ X
      rw [hd.dualConv_comp_antipode hδlin hτlin, hd.dualConv_comp_antipode hτSlin hδSlin]
      simp only [show (fun Y ↦ τ (hd.antipode (hd.antipode Y))) = τ from funext hτS2]; rfl
  exact trace_eq_int_of_comm_invol_proj (mbSingleWeakHopfBasis m) PR S2 hPR2 (LinearMap.ext hS4)
    hPR_S2

private def singleRightCointLM
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K) :
    MultiBlockWeakHopfAlg (singleMBMult m) →ₗ[ℂ] ℂ where
  toFun := hd.rightCoint 0 0
  map_add' _ _ := by simp [rightCoint, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [rightCoint, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem sum_coprodCoeff_antipode_sq_single
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K)
    (s : MultiBlockWeakHopfBasisIdx (singleMBMult m)) :
    (∑ t, hd.coprodCoeff ((hd.singleAntipodeLM.comp hd.singleAntipodeLM) (mbWeakHopfUnit t)) t s) =
      hd.rightCoint 0 0 1 * mbWeakHopfDual s hd.weakHopfIntegral := by
  let S2 := hd.singleAntipodeLM.comp hd.singleAntipodeLM
  let ρR := hd.singleRightCointLM
  have hA : (∑ t, hd.coprodCoeff (S2 (mbWeakHopfUnit t)) t s) =
      ∑ u, ∑ v, hd.coprodCoeff (S2 (mbWeakHopfUnit v)) u v *
        mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u)) := by
    have hco : ∀ t, hd.coprodCoeff (S2 (mbWeakHopfUnit t)) t s =
        ∑ u, ∑ v, hd.coprodCoeff (hd.antipode (mbWeakHopfUnit t)) u v *
          mbWeakHopfDual t (hd.antipode (mbWeakHopfUnit v)) *
          mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u)) := fun t ↦ by
      have h := congrFun (congrFun
        (hd.coprod_antipode (hd.antipode (mbWeakHopfUnit t)) t.1 s.1)
        (t.2.1, s.2.1)) (t.2.2, s.2.2)
      simpa [coprodCoeff, antipodeSwapCoprod, Matrix.sum_apply, Matrix.smul_apply,
        mbWeakHopfKron, mbWeakHopfDual, S2, singleAntipodeLM, mul_assoc] using h
    simp_rw [hco]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun v _ ↦ ?_)
    have hlin : hd.coprodCoeff (S2 (mbWeakHopfUnit v)) u v =
        ∑ t, mbWeakHopfDual t (hd.antipode (mbWeakHopfUnit v)) *
          hd.coprodCoeff (hd.antipode (mbWeakHopfUnit t)) u v := by
      let g : MultiBlockWeakHopfAlg (singleMBMult m) →ₗ[ℂ] ℂ :=
        { toFun := fun Z ↦ hd.coprodCoeff (hd.antipode Z) u v
          map_add' := fun X Y ↦ by simp [coprodCoeff, hd.antipode_add, hd.coprod_add]
          map_smul' := fun α X ↦ by simp [coprodCoeff, hd.antipode_smul, hd.coprod_smul] }
      have h := mbSingleLinear_apply_eq_sum g (hd.antipode (mbWeakHopfUnit v))
      simp only [smul_eq_mul] at h
      exact h
    rw [hlin, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB : (∑ u, ∑ v, hd.coprodCoeff (S2 (mbWeakHopfUnit v)) u v *
        mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u))) =
      ∑ u, ∑ w, hd.coprodCoeff hd.weakHopfIntegral u w *
        mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u)) *
        ρR (∑ v, ∑ q, hd.coprodCoeff (mbWeakHopfUnit w) v q •
          (hd.antipode (mbWeakHopfUnit v) * mbWeakHopfUnit q)) := by
    have hS2exp : ∀ u v, hd.coprodCoeff (S2 (mbWeakHopfUnit v)) u v =
        ∑ p, ∑ q, hd.coprodCoeff hd.weakHopfIntegral p q *
          ρR (hd.antipode (mbWeakHopfUnit v) * mbWeakHopfUnit q) *
          hd.coprodCoeff (mbWeakHopfUnit p) u v := fun u v ↦ by
      rw [hd.coprodCoeff_eq_sum (S2 (mbWeakHopfUnit v)) u v]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [show mbWeakHopfDual p (S2 (mbWeakHopfUnit v)) =
        ∑ q, hd.coprodCoeff hd.weakHopfIntegral p q *
          ρR (hd.antipode (mbWeakHopfUnit v) * mbWeakHopfUnit q) from
        (hd.thetaR_rightCoint_mul_single (hd.antipode (mbWeakHopfUnit v)) p).symm,
        Finset.sum_mul]
    simp_rw [hS2exp]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Finset.sum_mul, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    have hswap : ∀ q v, (∑ p, hd.coprodCoeff hd.weakHopfIntegral p q *
          ρR (hd.antipode (mbWeakHopfUnit v) * mbWeakHopfUnit q) *
          hd.coprodCoeff (mbWeakHopfUnit p) u v *
          mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u))) =
        ∑ w, hd.coprodCoeff hd.weakHopfIntegral u w *
          mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u)) *
          (hd.coprodCoeff (mbWeakHopfUnit w) v q *
            ρR (hd.antipode (mbWeakHopfUnit v) * mbWeakHopfUnit q)) :=
        fun q v ↦ by
      have hc := hd.coprodCoeff_coassoc hd.weakHopfIntegral u v q
      calc _ = (∑ p, hd.coprodCoeff hd.weakHopfIntegral p q *
            hd.coprodCoeff (mbWeakHopfUnit p) u v) *
            (ρR (hd.antipode (mbWeakHopfUnit v) * mbWeakHopfUnit q) *
              mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u))) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ w, hd.coprodCoeff hd.weakHopfIntegral u w *
            hd.coprodCoeff (mbWeakHopfUnit w) v q) *
            (ρR (hd.antipode (mbWeakHopfUnit v) * mbWeakHopfUnit q) *
              mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u))) := by rw [hc]
        _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ v, ∑ p, ∑ q, hd.coprodCoeff hd.weakHopfIntegral p q *
          ρR (hd.antipode (mbWeakHopfUnit v) * mbWeakHopfUnit q) *
          hd.coprodCoeff (mbWeakHopfUnit p) u v *
          mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u))) =
        ∑ v, ∑ q, ∑ w, hd.coprodCoeff hd.weakHopfIntegral u w *
          mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u)) *
          (hd.coprodCoeff (mbWeakHopfUnit w) v q *
            ρR (hd.antipode (mbWeakHopfUnit v) * mbWeakHopfUnit q)) :=
      Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm.trans
        (Finset.sum_congr rfl fun q _ ↦ hswap q v)
    rw [h3, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  have hrc_eps : ∀ w, ρR (hd.counitRight (mbWeakHopfUnit w)) =
      hd.counitRightCoeff 0 (mbWeakHopfUnit w) * hd.rightCoint 0 0 1 := fun w ↦ by
    have h1 : hd.counitRight (mbWeakHopfUnit w) =
        hd.counitRightCoeff 0 (mbWeakHopfUnit w) •
          (1 : MultiBlockWeakHopfAlg (singleMBMult m)) := by
      simp only [counitRight, Fin.sum_univ_one, mbSingleSrcProj_eq_one]
    rw [h1, map_smul, smul_eq_mul]; rfl
  have hcounit_r : ∀ u, (∑ w, hd.coprodCoeff hd.weakHopfIntegral u w *
        hd.counitRightCoeff 0 (mbWeakHopfUnit w)) =
      mbWeakHopfDual u hd.weakHopfIntegral := fun u ↦ by
    let we : MultiBlockWeakHopfBasisIdx (singleMBMult m) :=
      ⟨e, ⟨0, 0, ⟨0, by rw [hd.hMe]; simp⟩⟩, ⟨0, 0, ⟨0, by rw [hd.hMe]; simp⟩⟩⟩
    rw [Finset.sum_eq_single we (fun w _ hw ↦ by
      simp [counitRightCoeff, mbWeakHopfUnit_apply, we, hw]) (by simp)]
    simp only [counitRightCoeff, Fin.sum_univ_one, mul_inv_cancel₀ (hd.hlam 0),
      mbWeakHopfUnit_apply, we, ↓reduceIte, mul_one, coprodCoeff]
    have h := hd.coprod_counit_right hd.weakHopfIntegral u.1 u.2.1 u.2.2 0 0
      ⟨0, by rw [hd.hMe]; simp⟩ ⟨0, by rw [hd.hMe]; simp⟩
    rw [Fin.eq_zero u.2.1.1, Fin.eq_zero u.2.2.1] at h
    simpa [mul_inv_cancel₀ (hd.hlam 0), mbWeakHopfDual] using h
  rw [hA, hB]; simp_rw [hd.antipode_left_axiom, hrc_eps]
  calc _ = hd.rightCoint 0 0 1 * ∑ u,
        (∑ w, hd.coprodCoeff hd.weakHopfIntegral u w *
          hd.counitRightCoeff 0 (mbWeakHopfUnit w)) *
          mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = hd.rightCoint 0 0 1 * ∑ u, mbWeakHopfDual u hd.weakHopfIntegral *
          mbWeakHopfDual s (hd.antipode (mbWeakHopfUnit u)) := by
        congr 1; exact Finset.sum_congr rfl fun u _ ↦ by rw [hcounit_r u]
    _ = hd.rightCoint 0 0 1 * mbWeakHopfDual s hd.weakHopfIntegral := by
        congr 1
        let f : MultiBlockWeakHopfAlg (singleMBMult m) →ₗ[ℂ] ℂ :=
          { toFun := fun Z ↦ mbWeakHopfDual s (hd.antipode Z)
            map_add' := fun X Y ↦ by simp [mbWeakHopfDual, hd.antipode_add]
            map_smul' := fun α X ↦ by simp [mbWeakHopfDual, hd.antipode_smul] }
        have h := mbSingleLinear_apply_eq_sum f hd.weakHopfIntegral
        simp only [smul_eq_mul] at h
        exact h.symm.trans (congrArg (mbWeakHopfDual s) hd.antipode_weakHopfIntegral_single)

private theorem trace_S2_comp_PR_eq_rightCoint_one_single
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K) :
    LinearMap.trace ℂ (MultiBlockWeakHopfAlg (singleMBMult m))
      ((hd.singleAntipodeLM.comp hd.singleAntipodeLM).comp hd.singlePRLM) =
      (singleBlockDimSq m : ℂ)⁻¹ * hd.rightCoint 0 0 1 := by
  let τ := mbSingleTraceStateLM m
  let PR := hd.singlePRLM
  let S2 := hd.singleAntipodeLM.comp hd.singleAntipodeLM
  let TR := S2.comp PR
  have hstep1 : LinearMap.trace ℂ (MultiBlockWeakHopfAlg (singleMBMult m)) TR =
      ∑ s, τ (mbWeakHopfUnit s) * ∑ t, hd.coprodCoeff (S2 (mbWeakHopfUnit t)) t s := by
    rw [mbTrace_end_eq_sum]
    have h1 : ∀ p, mbWeakHopfDual p (TR (mbWeakHopfUnit p)) =
        ∑ t, ∑ s, hd.coprodCoeff (mbWeakHopfUnit p) t s * τ (mbWeakHopfUnit s) *
          mbWeakHopfDual p (S2 (mbWeakHopfUnit t)) := fun p ↦ by
      change mbWeakHopfDual p (S2 (PR (mbWeakHopfUnit p))) = _
      rw [mbSingleLinear_apply_eq_sum S2 (PR (mbWeakHopfUnit p))]
      simp only [mbWeakHopfDual, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply,
        Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change (∑ s, hd.coprodCoeff (mbWeakHopfUnit p) t s * τ (mbWeakHopfUnit s)) * _ = _
      rw [Finset.sum_mul]
    simp_rw [h1]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hd.coprodCoeff_eq_sum (S2 (mbWeakHopfUnit t)) t s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hstep1]; dsimp only [S2]; simp_rw [hd.sum_coprodCoeff_antipode_sq_single]
  have hsumΛ : (∑ s, τ (mbWeakHopfUnit s) *
      (hd.rightCoint 0 0 1 * mbWeakHopfDual s hd.weakHopfIntegral)) =
      τ hd.weakHopfIntegral * hd.rightCoint 0 0 1 := by
    rw [mbSingleLinear_apply_eq_sum τ hd.weakHopfIntegral, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring
  rw [hsumΛ]; congr 1
  change weightedBlockTrace (singleBlockWeight m) 0 (mbSingleToExtAlg hd.weakHopfIntegral) = _
  simp only [weightedBlockTrace, Fin.sum_univ_one, singleBlockWeight, Complex.ofReal_div,
    Complex.ofReal_natCast]
  rw [Finset.sum_eq_single e (fun c _ hc ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ by
    simp [mbSingleToExtAlg, weakHopfIntegral, hc])) (by simp)]
  have hme : m e = 1 := by simpa [singleMBMult] using hd.hMe 0 0
  simp [mbSingleToExtAlg, weakHopfIntegral, hme, mul_inv_cancel₀ (hd.hlam 0)]

/-- **Unconditional Haar cointegral for every positive-multiplicity fusion-ring solution**
(Larson–Radford 1988 trace collapse on `MultiBlockWeakHopfData` at `s = 1`): `hd` yields
`HasHaarCointegral L`. -/
theorem hasSingleBlockHaarCointegral_of_pos
    (hd : MultiBlockWeakHopfData Nf (singleMBMult m) e dual F (fun a b _ _ ↦ L a b) K) :
    HasHaarCointegral L := by
  have hme : m e = 1 := by simpa [singleMBMult] using hd.hMe 0 0
  obtain ⟨hgSq, hS4⟩ := hd.pivotalMat_sq_and_antipode_pow_four_single
  have hβ_ex : ∀ a : Fin r, ∃ β : ℂ, β ≠ 0 ∧ β ^ 2 = (hd.γ a)⁻¹ * hd.γ (dual a) := fun a ↦ by
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ((hd.γ a)⁻¹ * hd.γ (dual a))
      (by norm_num : 0 < 2)
    refine ⟨β, fun h0 ↦ ?_, hβ⟩
    rw [h0, zero_pow (by norm_num)] at hβ
    exact mul_ne_zero (inv_ne_zero (hd.hγ a)) (hd.hγ (dual a)) hβ.symm
  choose β hβ0 hβ2 using hβ_ex
  let J : ∀ a, Matrix (Fin (m a)) (Fin (m a)) ℂ := fun a ↦ β a • hd.pivotalMat a 0 0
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
  let pa : Fin r → ℕ := fun a ↦ Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin (qM a)))
  have hpa_le : ∀ a, pa a ≤ m a := fun a ↦
    (Submodule.finrank_le _).trans_eq (by simp)
  let da : Fin r → ℤ := fun a ↦ 2 * (pa a : ℤ) - (m a : ℤ)
  have htrG : ∀ a, (hd.pivotalMat a 0 0).trace = (hd.γ (dual a))⁻¹ := fun a ↦ by
    simpa [Fin.sum_univ_one] using hd.sum_trace_pivotalMat a 0
  have hJtr : ∀ a, (J a).trace = (da a : ℂ) := fun a ↦ by
    have hqtr : (qM a).trace = (pa a : ℂ) := trace_eq_finrank_range_of_mul_self (hqM2 a)
    have hJq : J a = (2 : ℂ) • qM a - 1 := by ext i j; simp [qM]
    rw [hJq, Matrix.trace_sub, Matrix.trace_smul, hqtr, Matrix.trace_one, Fintype.card_fin]
    simp [da]
  have hγ_da : ∀ a, (hd.γ a)⁻¹ * (hd.γ (dual a))⁻¹ = ((da a) ^ 2 : ℂ) := fun a ↦ by
    rw [← hJtr a]; simp only [J, Matrix.trace_smul, smul_eq_mul, htrG, mul_pow, hβ2 a]
    field_simp [hd.hγ a, hd.hγ (dual a)]
  have hR1_int : hd.rightCoint 0 0 1 = ((∑ a : Fin r, (da a) ^ 2 : ℤ) : ℂ) := by
    rw [hd.rightCoint_one_eq_globalDim_single, hd.canonicalMultiBlockGlobalDim_eq_sum_gamma 0]
    simp only [hγ_da, Int.cast_sum, Int.cast_pow]
  obtain ⟨k, hk⟩ := hd.trace_S2_comp_PR_eq_int_single hS4
  have hTR_tr_LR := hd.trace_S2_comp_PR_eq_rightCoint_one_single
  have hDpos : 0 < singleBlockDimSq m := singleBlockDimSq_pos (by omega : 0 < m e)
  have hDne : (singleBlockDimSq m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  have hdiv : (singleBlockDimSq m : ℤ) * k = ∑ a : Fin r, (da a) ^ 2 := by
    have hc : (((singleBlockDimSq m : ℤ) * k : ℤ) : ℂ) =
        ((∑ a : Fin r, (da a) ^ 2 : ℤ) : ℂ) := by
      push_cast; rw [← hk, hTR_tr_LR, ← mul_assoc, mul_inv_cancel₀ hDne, one_mul, hR1_int]
      push_cast; rfl
    exact Int.cast_injective hc
  have hda_le : ∀ a : Fin r, (da a) ^ 2 ≤ (m a : ℤ) ^ 2 := fun a ↦ by
    have := hpa_le a; nlinarith [show da a = 2 * (pa a : ℤ) - (m a : ℤ) from rfl]
  have hsum_le : ∑ a : Fin r, (da a) ^ 2 ≤ (singleBlockDimSq m : ℤ) := by
    simpa [singleBlockDimSq, pow_two] using Finset.sum_le_sum fun a _ ↦ hda_le a
  have hsum_pos : 1 ≤ ∑ a : Fin r, (da a) ^ 2 := by
    have he1 : (da e) ^ 2 = 1 := by
      have := hpa_le e
      have : pa e = 0 ∨ pa e = 1 := by omega
      rcases this with h | h <;> simp [da, h, hme]
    rw [← he1]; exact Finset.single_le_sum (fun a _ ↦ sq_nonneg _) (Finset.mem_univ e)
  have hk1 : k = 1 := by
    nlinarith [show (0 : ℤ) < (singleBlockDimSq m : ℤ) by exact_mod_cast hDpos]
  have hda_eq : ∀ a : Fin r, (da a) ^ 2 = (m a : ℤ) ^ 2 := fun a ↦
    (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun b _ ↦ hda_le b)).mp
      (by simpa [singleBlockDimSq, pow_two, hk1] using hdiv.symm) a (Finset.mem_univ a)
  have hg_scalar : ∀ a : Fin r, (hd.γ a)⁻¹ • hd.pivotalMat a 0 0 = (m a : ℂ) • 1 := fun a ↦ by
    have hpa0m : pa a = 0 ∨ pa a = m a := by
      have h1 := hda_eq a; have h2 := hpa_le a
      have h3 : (2 * (pa a : ℤ) - (m a : ℤ)) ^ 2 = (m a : ℤ) ^ 2 := h1
      have h4 : (pa a : ℤ) * ((pa a : ℤ) - (m a : ℤ)) = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h | h <;> omega
    have hJsc : ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧ J a = σ • 1 := by
      rcases hpa0m with h0 | hm_eq
      · have hq0 : qM a = 0 := Matrix.ext fun i j ↦ by
          have hbot := Submodule.finrank_eq_zero.mp h0
          have hmem : qM a *ᵥ Pi.single j (1 : ℂ) ∈ LinearMap.range (Matrix.mulVecLin (qM a)) :=
            ⟨Pi.single j 1, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmem i
        exact ⟨-1, Or.inr rfl, by
          ext i j; have := congrFun (congrFun hq0 i) j
          simp [qM] at this ⊢; linear_combination 2 * this⟩
      · have hq1 : qM a = 1 := Matrix.ext fun i j ↦ by
          have htop : LinearMap.range (Matrix.mulVecLin (qM a)) = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by simpa [pa, Module.finrank_pi] using hm_eq)
          obtain ⟨v, hv⟩ :
              Pi.single j (1 : ℂ) ∈ LinearMap.range (Matrix.mulVecLin (qM a)) := by
            rw [htop]; trivial
          have hfix : qM a *ᵥ Pi.single j (1 : ℂ) = Pi.single j (1 : ℂ) := by
            rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hqM2 a]
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using
            congrFun hfix i
        exact ⟨1, Or.inl rfl, by
          ext i j; have := congrFun (congrFun hq1 i) j
          simp [qM] at this ⊢; linear_combination 2 * this⟩
    obtain ⟨σ, hσ, hJσ⟩ := hJsc
    have htr : β a * (hd.γ (dual a))⁻¹ = σ * (m a : ℂ) := by
      have := congrArg Matrix.trace hJσ
      simpa [J, Matrix.trace_smul, htrG, Matrix.trace_one] using this
    have hg1 : hd.pivotalMat a 0 0 = ((β a)⁻¹ * σ) • 1 := by
      have := congrArg ((β a)⁻¹ • ·) hJσ
      simpa [J, smul_smul, inv_mul_cancel₀ (hβ0 a)] using this
    rw [hg1, smul_smul]; congr 1
    have hγinv : (hd.γ a)⁻¹ = (β a) ^ 2 * (hd.γ (dual a))⁻¹ := by
      rw [hβ2 a]; field_simp [hd.hγ a, hd.hγ (dual a)]
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    calc (hd.γ a)⁻¹ * ((β a)⁻¹ * σ) = (β a * (hd.γ (dual a))⁻¹) * σ := by
          rw [hγinv]; field_simp [hβ0 a]
      _ = (m a : ℂ) := by rw [htr]; linear_combination (m a : ℂ) * hσ2
  have hrc_eq_τ : ∀ X : MultiBlockWeakHopfAlg (singleMBMult m),
      hd.rightCoint 0 0 X = (singleBlockDimSq m : ℂ) * mbSingleTraceStateLM m X := fun X ↦ by
    change (∑ a, ∑ k₁, ∑ k₂,
        canonicalMultiBlockCointegralWeight hd.hN hd.hMe (fun a b _ _ ↦ L a b) a 0 0 k₂ k₁ *
          X a ⟨0, 0, k₁⟩ ⟨0, 0, k₂⟩) =
      (singleBlockDimSq m : ℂ) *
        weightedBlockTrace (singleBlockWeight m) 0 (mbSingleToExtAlg X)
    simp only [weightedBlockTrace, Fin.sum_univ_one, singleBlockWeight, Complex.ofReal_div,
      Complex.ofReal_natCast]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hDne]
    simp_rw [hd.canonicalMultiBlockCointegralWeight_eq_pivotalMat, hg_scalar a,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_eq_single k₁ (fun _ _ h ↦ by simp [h]) (by simp)]
    simp only [↓reduceIte, mbSingleToExtAlg]
  refine ⟨K, fun a b ↦ hd.hLK a b 0 0, fun a b ↦ hd.hKL a b 0 0,
    fun X ↦ funext fun a ↦ funext fun t ↦ Matrix.ext fun ⟨z₁, i⟩ ⟨z₂, i'⟩ ↦ ?_⟩
  obtain rfl := Fin.eq_zero t; obtain rfl := Fin.eq_zero z₁; obtain rfl := Fin.eq_zero z₂
  let Xmb : MultiBlockWeakHopfAlg (singleMBMult m) := fun c p₁ p₂ ↦ X c 0 ⟨0, p₁.2.2⟩ ⟨0, p₂.2.2⟩
  have hXmb : mbSingleToExtAlg Xmb = X :=
    funext fun c ↦ funext fun u ↦ Matrix.ext fun ⟨v₁, l₁⟩ ⟨v₂, l₂⟩ ↦ by
      obtain rfl := Fin.eq_zero u; obtain rfl := Fin.eq_zero v₁; obtain rfl := Fin.eq_zero v₂; rfl
  let p : MultiBlockWeakHopfBasisIdx (singleMBMult m) := ⟨a, ⟨0, 0, i⟩, ⟨0, 0, i'⟩⟩
  have h1 := hd.dualConv_rightCoint (mbSingleDual_linear p) 0 0 Xmb
  simp only [Fin.sum_univ_one, mbSingleBlockProj_eq_one, hrc_eq_τ] at h1
  have hL : hd.dualConv (mbWeakHopfDual p) (hd.rightCoint 0 0) Xmb =
      (singleBlockDimSq m : ℂ) *
        weightedPartialTraceRight (singleBlockWeight m)
          (multiBlockExtCoprod (toMultiBlockLSymbols L) K X) a 0 ⟨0, i⟩ ⟨0, i'⟩ := by
    dsimp only [dualConv]
    rw [Finset.sum_eq_single p (fun u _ hu ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [mbWeakHopfDual, mbWeakHopfUnit_apply, hu]) (by simp)]
    simp only [mbWeakHopfDual, mbWeakHopfUnit_apply, ↓reduceIte, mul_one, hrc_eq_τ,
      mbSingleTraceState_unit, weightedPartialTraceRight, Fin.sum_univ_one, singleBlockWeight,
      Complex.ofReal_div, Complex.ofReal_natCast]
    rw [Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hDne]
    simp only [Fintype.sum_prod_type, Fintype.sum_sigma, Fin.sum_univ_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [Ne.symm hj']) (by simp)]
    simp only [↓reduceIte, coprodCoeff, p, hd.coprod_eq_multiBlockExtCoprod, hXmb]
    have hDc : (singleBlockDimSq m : ℂ) * (singleBlockDimSq m : ℂ)⁻¹ = 1 :=
      mul_inv_cancel₀ hDne
    linear_combination multiBlockExtCoprod (toMultiBlockLSymbols L) K X a b 0
      ⟨0, ⟨0, i, j⟩⟩ ⟨0, ⟨0, i', j⟩⟩ * (m b : ℂ) * hDc
  rw [hL] at h1
  have h2 : (singleBlockDimSq m : ℂ) *
      weightedPartialTraceRight (singleBlockWeight m)
        (multiBlockExtCoprod (toMultiBlockLSymbols L) K X) a 0 ⟨0, i⟩ ⟨0, i'⟩ =
      (singleBlockDimSq m : ℂ) *
        multiBlockDiagScalar (M := singleMBMult m)
          (fun z ↦ weightedBlockTrace (singleBlockWeight m) z X) a 0 ⟨0, i⟩ ⟨0, i'⟩ := by
    rw [h1]
    have h1p : mbWeakHopfDual p 1 = if i = i' then (1 : ℂ) else 0 := by
      simp [p, mbWeakHopfDual, Matrix.one_apply]
    rw [h1p]
    change (if i = i' then (1 : ℂ) else 0) *
        ((singleBlockDimSq m : ℂ) *
          weightedBlockTrace (singleBlockWeight m) 0 (mbSingleToExtAlg Xmb)) =
      (singleBlockDimSq m : ℂ) *
        (if i = i' then weightedBlockTrace (singleBlockWeight m) 0 X else 0)
    rw [hXmb]; split_ifs <;> ring
  exact mul_left_cancel₀ hDne h2

end MultiBlockWeakHopfData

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
    exact ⟨fun a b _ _ ↦ K a b, hLK, hKL, fun _ ↦ funext fun b ↦ funext fun _ ↦
      Matrix.ext fun ⟨_, i⟩ _ ↦ absurd i.isLt (by simp [hm0 b])⟩
  · have ⟨hme, _⟩ := eq_one_and_dual_eq_of_isFusionRing_pos hN hm hInv
    have hMe : ∀ x y : Fin 1, singleMBMult m e x y = if x = y then 1 else 0 := fun x y ↦ by
      rw [Fin.eq_zero x, Fin.eq_zero y]; simpa [singleMBMult] using hme
    have hL_mb : (fun a b (_ _ : Fin 1) ↦ L a b) ∈
        MultiBlockCoupledPentagonLocus (M := singleMBMult m) F :=
      ⟨fun a b _ _ ↦ hInv a b, fun a b c d f x y z w i j k l' μ ν ↦ by
        obtain rfl := Fin.eq_zero x; obtain rfl := Fin.eq_zero y
        obtain rfl := Fin.eq_zero z; obtain rfl := Fin.eq_zero w
        exact hPent a b c d f i j k l' μ ν⟩
    obtain ⟨_, ⟨hd⟩⟩ := exists_multiBlockWeakHopfData hN hMe (0 : Fin 1) hL_mb
    exact hd.hasSingleBlockHaarCointegral_of_pos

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
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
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
  Q.singleBlockLSymbolGaugeEquiv_endpoints_of_hasHaarCointegral hχ VF WF hF hA₀ hA₁ hEnd₀ hEnd₁
    hAct₀ hAct₁ hSub (hasHaarCointegral_of_isFusionRing hN
      (hSub ⟨D₀, NeZero.pos D₀, A₀, VA₀, WA₀, hA₀, hAct₀, rfl⟩))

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
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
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
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) := by
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_singleBlock_action_lMatrix_eq hAct₀
  have hL₀ := realizedSingleBlockLSymbols_subset_coupledPentagon VF WF hF hFmove
    ⟨D₀, NeZero.pos D₀, rotatePhysical E₀ A₀, VA₀', WA₀',
      isNormal_rotatePhysical_isometry emb₀.isometry hA₀, hAct₀', rfl⟩
  exact Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_hasHaarCointegral hχ VF WF hF emb₀ emb₁
    hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁ hFmove (hasHaarCointegral_of_isFusionRing hN (hL₀' ▸ hL₀))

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
  rcases hPhase with ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  exact Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_isFusionRing hχ hN VF WF hF emb₀ emb₁
    hInj₀.isNormal hInj₁.isNormal
    (isUniqueGroundLine_parent_of_isInjective (isInjective_kraus_isometry _ _ emb₀.isometry hInj₀))
    (isUniqueGroundLine_parent_of_isInjective (isInjective_kraus_isometry _ _ emb₁.isometry hInj₁))
    hAct₀ hAct₁ hFmove

/-- **Fixed-`F` phase classification for scalar-Gram endpoints of action multiplicity one on any
fusion ring** (including the twisted group categories `Vec_G^ω`): two one-site injective
scalar-Gram endpoints with periodic-adjoint normal MPOs lie in the same pointwise exact-MPS phase
if and only if their action `L`-matrices are gauge-equivalent.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 593–605 and 1240–1692). -/
theorem isSameFusionMPOPointwiseExactMPSPhaseWithF_iff_scalarGram_of_isFusionRing
    {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {m : Fin r → ℕ}
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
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
    (hAdj₀ : IsPeriodicAdjointFamily O₀ dual) (hAdj₁ : IsPeriodicAdjointFamily O₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a) :
    IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ ↔
      ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
        (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
        WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  ⟨fun h ↦ h.actionLMatrixGaugeEquiv_of_isFusionRing hN hInj₀ hInj₁ hA₀ hA₁,
   fun hL ↦ isSameFusionMPOPointwiseExactMPSPhaseWithF_of_scalarGram A₀ A₁ O₀ O₁
     VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hInj₀ hInj₁ hF₀ hA₀ hF₁ hA₁
     hFmove₀ hFmove₁ hlam₀ hlam₁ hGram₀ hGram₁ hm hN.dual_dual hAdj₀ hAdj₁
     hNorm₀ hNorm₁ hDim₀ hDim₁ hL⟩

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
    { assoc := by dsimp only [Nf]; decide
      isFusionUnit := by dsimp only [Nf, IsFusionUnit]; decide
      dual_dual := fun _ ↦ rfl
      apply_unit := by dsimp only [Nf]; decide
      dual_anti := by dsimp only [Nf]; decide }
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
