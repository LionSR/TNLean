/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockHaarCointegral

/-!
# Algebraic linearization of the multi-block coupled pentagon equation

Defines the multi-block coupled-pentagon residual map `multiBlockCoupledPentagonResidual`,
the linearizations `multiBlockOrbitDerivLM` and `multiBlockPentDerivLM`, the extended
triple-algebra embeddings `multiBlockTripleLeftEmbed` and `multiBlockTripleRightEmbed`, and
the algebraic 2-cocycle reduction (`multiBlockExtCocycle_of_pentDeriv_eq_zero`) feeding
local Ocneanu rigidity in `FusionMultiBlockOcneanuRigidity.lean`.
Source: GLM23, `arXiv:2203.12563v3`, §3 (lines 517–605) & §5; ENO05, Thm. 2.28.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section
open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker
namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

private theorem sum_single_deriv {α : Type*} [Fintype α] (a : α) (f : α → ℂ)
    (h : ∀ b, b ≠ a → f b = 0) : (∑ b, f b) = f a :=
  Finset.sum_eq_single a (fun b _ hb ↦ h b hb) (by simp)
private theorem sum2_comm_deriv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) : (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ x, ∑ y, f x y z :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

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
/-- Algebraic linear map underlying `multiBlockOrbitDeriv L`. -/
def multiBlockOrbitDerivLM (L : MultiBlockLSymbols Nf M) :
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
/-- Entrywise formula for the linearized multi-block coupled-pentagon derivative. -/
def multiBlockPentDerivFun (F : FusionFSymbols Nf) (L δL : MultiBlockLSymbols Nf M) :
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
/-- Algebraic linear map underlying `multiBlockCoupledPentagonDeriv F L`. -/
def multiBlockPentDerivLM (F : FusionFSymbols Nf) (L : MultiBlockLSymbols Nf M) :
    MultiBlockLSymbols Nf M →ₗ[ℂ] MultiBlockPentagonSpace Nf M :=
  { toFun := multiBlockPentDerivFun F L
    map_add' := fun δ₁ δ₂ ↦ by
      funext ⟨a, b, c, x, y⟩; ext p q
      simp only [multiBlockPentDerivFun, Pi.add_apply, Matrix.add_apply, add_mul, mul_add,
        Finset.sum_add_distrib]
      ring
    map_smul' := fun c₀ δ ↦ by
      funext ⟨a, b, c, x, y⟩; ext p q
      simp only [multiBlockPentDerivFun, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply,
        smul_eq_mul, mul_sub, Finset.mul_sum]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring) }
/-- Entrywise expansion of `(A *ₘ multiBlockFBlock F a b c x y) p q` when `A` is a bilinear
composition of two `MultiBlockLSymbols`. -/
theorem multiBlockLeftCompose_mul_fBlock_of_sum (F : FusionFSymbols Nf) (a b c : Fin r)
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
  rw [sum_single_deriv q.1 _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [h, ↓reduceDIte, mul_zero]]
  simp only [↓reduceDIte]
  rw [sum_single_deriv q.2.1 _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp only [h, ↓reduceIte, mul_zero]]
  simp only [↓reduceIte]
  refine Finset.sum_congr rfl fun v _ ↦ (Finset.sum_congr rfl fun η _ ↦
    Finset.sum_congr rfl fun χ' _ ↦ by rw [hA, Finset.sum_mul]).trans (sum2_comm_deriv _)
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
    rw [sum_single_deriv v₀ _ fun _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp only [BC, hv, ↓reduceDIte, mul_zero]]
    simp only [BC, ↓reduceDIte]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [sum_single_deriv η₀ _ fun _ hη ↦ by simp only [hη, ↓reduceIte, mul_zero]]
      simp only [↓reduceIte]
  have hRHS : (AR *ₘ BC) 0 0 = ∑ n', A v₀ η₀ n' * B n' := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [sum_single_deriv v₀ _ fun _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp only [BC, hv, ↓reduceDIte, mul_zero]]
    simp only [BC, ↓reduceDIte]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [sum_single_deriv η₀ _ fun _ hη ↦ by simp only [hη, ↓reduceIte, mul_zero]]
      simp only [AR, ↓reduceIte]
  exact hLHS.symm.trans ((congrFun (congrFun hmat0 0) 0).trans hRHS)
private theorem coupledPentagonDeriv_eq_cocycle_mul_rightCompose_mb {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (hPent : MultiBlockCoupledPentagon F L)
    (δL : MultiBlockLSymbols Nf M) (a b c : Fin r) (x y : Fin s) :
    let Ψ : MultiBlockExtPairAlg M := fun d e u p q ↦
      if hy : p.1 = q.1 then (δL d e u p.1 *ₘ K d e u p.1) p.2 (hy ▸ q.2) else 0
    multiBlockPentDerivFun F L δL (a, b, c, x, y) =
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
      rw [sum_single_deriv w₀ _ fun _ hw ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp only [Ne.symm hw, ↓reduceDIte, zero_mul]]
      simp only [↓reduceDIte]
      arg 2; ext i₁; arg 2; ext j₁
      rw [sum_single_deriv k₀ _ fun _ hk ↦ by simp only [cast_eq, Ne.symm hk, ↓reduceIte, zero_mul]]
      simp only [cast_eq, ↓reduceIte, Ψ, ↓reduceDIte, Finset.mul_sum]
    refine ((Finset.sum_congr rfl fun _ _ ↦ sum2_comm_deriv _).trans Finset.sum_comm).trans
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
      rw [Finset.sum_congr rfl fun _ _ ↦ sum2_comm_deriv _, Finset.sum_comm]
      arg 2; ext k₁
      conv =>
        arg 2; ext z₁; arg 2; ext i₁; arg 2; ext j₁; arg 1; arg 2; ext v; arg 2; ext η
        rw [Finset.sum_comm]
        arg 2; ext n'
        simp only [Ψ, ↓reduceDIte, ← Finset.sum_mul]
      rw [sum_contract_kl_mb hKL a b w₁ y v₀ η₀]
    simp_rw [Finset.sum_mul]
    refine ((Finset.sum_congr rfl fun _ _ ↦ (sum2_comm_deriv _).trans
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
    (multiBlockLeftCompose_mul_fBlock_of_sum F a b c x y δL L _ hL1
      ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩)
  have hT2 := (congrFun (congrFun (hFmul (tripleBlockY (multiBlockExtCoprodLeft L K Ψ) a b c x y))
      ⟨z, w, i, j, k⟩) ⟨e, l', ⟨f, μ, ν⟩⟩).trans
    (multiBlockLeftCompose_mul_fBlock_of_sum F a b c x y L δL _ hL2
      ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩)
  have hT3 : (tripleBlockY (multiBlockTripleRightEmbed Ψ) a b c x y *ₘ
        multiBlockRightCompose L a b c x y)
        ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩ =
      ∑ l : Fin (M f x z), δL b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ * L a f x y ⟨z, i, l⟩ ⟨e, l', ν⟩ := by
    simp only [Matrix.mul_apply, tripleBlockY, multiBlockTripleRightEmbed, multiBlockRightCompose,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [sum_single_deriv z _ fun _ hz ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [↓reduceDIte, Ne.symm hz, zero_mul]]
    simp only [↓reduceDIte, cast_eq]
    conv_lhs =>
      arg 2; ext w₁
      rw [sum_single_deriv i _ fun _ hi ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp only [Ne.symm hi, ↓reduceIte, zero_mul]]
      simp only [↓reduceIte, Ψ, ↓reduceDIte, Finset.mul_sum]
    refine ((Finset.sum_congr rfl fun _ _ ↦ sum2_comm_deriv _).trans Finset.sum_comm).trans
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
    refine ((Finset.sum_congr rfl fun _ _ ↦ sum2_comm_deriv _).trans Finset.sum_comm).trans
      (Finset.sum_congr rfl fun l _ ↦ ?_)
    conv_rhs =>
      rw [← hΨL a f x y, Matrix.mul_apply]
      simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only at hT1 hT2
  change multiBlockPentDerivFun F L δL (a, b, c, x, y) ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩ =
    ((tripleBlockY (multiBlockTripleLeftEmbed Ψ) a b c x y +
        tripleBlockY (multiBlockExtCoprodLeft L K Ψ) a b c x y -
        tripleBlockY (multiBlockTripleRightEmbed Ψ) a b c x y -
        tripleBlockY (multiBlockExtCoprodRight L K Ψ) a b c x y) *ₘ
      multiBlockRightCompose L a b c x y) ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩
  rw [multiBlockPentDerivFun]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.sub_apply, Matrix.add_apply, hT1, hT2, hT3, hT4,
    add_mul, Finset.sum_add_distrib]
  ring
/-- Algebraic 2-cocycle identity in `MultiBlockExtTripleAlg M` for any `δL` annihilated by
`multiBlockPentDerivFun F L`. -/
theorem multiBlockExtCocycle_of_pentDeriv_eq_zero {F : FusionFSymbols Nf}
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) {δL : MultiBlockLSymbols Nf M}
    (hker : multiBlockPentDerivFun F L δL = 0) :
    let Ψ : MultiBlockExtPairAlg M := fun d e u p q ↦
      if hy : p.1 = q.1 then (δL d e u p.1 *ₘ K d e u p.1) p.2 (hy ▸ q.2) else 0
    multiBlockTripleLeftEmbed Ψ + multiBlockExtCoprodLeft L K Ψ =
      multiBlockTripleRightEmbed Ψ + multiBlockExtCoprodRight L K Ψ := by
  intro Ψ; funext a b c x; ext ⟨y, p₀⟩ ⟨y', q₀⟩
  by_cases hy : y = y'
  · subst hy
    have h0 : multiBlockPentDerivFun F L δL (a, b, c, x, y) = 0 := congrFun hker (a, b, c, x, y)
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

end MPSTensor.MPOSymmetry
