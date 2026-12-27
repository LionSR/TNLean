/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockCoproduct
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockHaarCointegral
import Mathlib.RingTheory.PiTensorProduct
import TNLean.Tactic.MatrixReciprocalSmul
import QICLean.Algebra.Combinatorics.FinSumPermutation

/-!
# Algebraic linearization of the multi-block coupled pentagon equation

Defines the multi-block coupled-pentagon residual map `multiBlockCoupledPentagonResidual`,
the linearizations `multiBlockOrbitDerivLM` and `multiBlockPentDerivLM`, the extended
triple-algebra embeddings `multiBlockTripleLeftEmbed` and `multiBlockTripleRightEmbed`, and
the algebraic 2-cocycle reduction (`multiBlockExtCocycle_of_pentDeriv_eq_zero`) feeding
local Ocneanu rigidity in `FusionMultiBlockOcneanuRigidity.lean`.
Source: GLM23, `arXiv:2203.12563v3`, §3 (lines 517–605) & §5; ENO05, Thm. 2.28.
-/

@[expose] public section

noncomputable section
open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker
namespace MPSTensor.MPOSymmetry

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
  rw [Fintype.sum_eq_single q.1 fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp only [h, ↓reduceDIte, mul_zero]]
  simp only [↓reduceDIte]
  rw [Fintype.sum_eq_single q.2.1 fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp only [h, ↓reduceIte, mul_zero]]
  simp only [↓reduceIte]
  refine Finset.sum_congr rfl fun v _ ↦ (Finset.sum_congr rfl fun η _ ↦
    Finset.sum_congr rfl fun χ' _ ↦ by rw [hA, Finset.sum_mul]).trans Finset.sum_comm_cycle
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
/-- A row `T` supported on the range of `f`, where it is `R`, against a composition `A B`: the
contraction `R A = D` replaces the first factor of the composition. -/
private theorem sum_mul_compose_of_range {Q W N : Type*} [Fintype Q] [Fintype W] [Fintype N]
    {f : W → Q} (hf : Function.Injective f) {T C : Q → ℂ} {R : W → ℂ} {A : W → N → ℂ}
    {B D : N → ℂ} (h0 : ∀ q ∉ Set.range f, T q = 0) (hT : ∀ w, T (f w) = R w)
    (hC : ∀ w, C (f w) = ∑ n, A w n * B n) (hD : ∀ n, ∑ w, R w * A w n = D n) :
    ∑ q, T q * C q = ∑ n, D n * B n := by
  rw [← Fintype.sum_of_injective f hf (fun w ↦ R w * ∑ n, A w n * B n) _
    (fun q hq ↦ by rw [h0 q hq, zero_mul]) fun w ↦ by rw [hT, hC]]
  simp_rw [← hD, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
/-- A row of the form `X G K` against a composition `L B`, where `K` is the inverse of `L`, summed
over the inner index `u` of `L`. -/
private theorem sum_coprod_mul_compose_inner {U Λ : Type*} {H N : Λ → Type*} [Fintype U]
    [Fintype Λ] [DecidableEq Λ] [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)]
    [∀ v, Fintype (N v)] [∀ v, DecidableEq (N v)] {K : Matrix ((v : Λ) × (N v × H v)) U ℂ}
    {L : Matrix U ((v : Λ) × (N v × H v)) ℂ} (hKL : K *ₘ L = 1)
    (A : ∀ v, H v → N v → ℂ) (v₀ : Λ) (η₀ : H v₀) (B : N v₀ → ℂ) :
    ∑ u, (∑ v, ∑ η, ∑ n, A v η n * K ⟨v, n, η⟩ u) * (∑ n, L u ⟨v₀, n, η₀⟩ * B n) =
      ∑ n, A v₀ η₀ n * B n := by
  let c : N v₀ → (v : Λ) × (N v × H v) := fun n ↦ ⟨v₀, n, η₀⟩
  have hc : K *ₘ L.submatrix id c = (1 : Matrix _ _ ℂ).submatrix id c :=
    congrArg (fun X : Matrix _ _ ℂ ↦ X.submatrix id c) hKL
  let R : (v : Λ) × (N v × H v) → ℂ := fun w ↦ A w.1 w.2.2 w.2.1
  have hR (n : N v₀) : (R ᵥ* (1 : Matrix _ _ ℂ).submatrix id c) n = A v₀ η₀ n :=
    congrFun (Matrix.vecMul_one R) (c n)
  have h : (R ᵥ* K) ⬝ᵥ (L.submatrix id c *ᵥ B) = ∑ n, A v₀ η₀ n * B n := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hc]
    exact Finset.sum_congr rfl fun n _ ↦ congrArg (· * B n) (hR n)
  refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ congrArg (· * _) ?_) h
  refine Eq.trans ?_ (Fintype.sum_sigma _).symm
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm.trans
    (Fintype.sum_prod_type fun q : N v × H v ↦ A v q.2 q.1 * K ⟨v, q⟩ u).symm
/-- The same row, when the index of `T` splits into `t` and the inner index `u`: the contraction of
`G` with `B` over the remaining indices replaces the second factor of the composition. -/
private theorem sum_coprod_mul_compose {Q τ Λ : Type*} {U : τ → Type*} {H N₀ : Λ → Type*}
    {N : τ → Λ → Type*} [Fintype Q] [Fintype τ] [∀ t, Fintype (U t)] [Fintype Λ] [DecidableEq Λ]
    [∀ v, Fintype (H v)] [∀ v, DecidableEq (H v)] [∀ v, Fintype (N₀ v)]
    [∀ t v, Fintype (N t v)] [∀ t v, DecidableEq (N t v)] (e : (t : τ) × U t ≃ Q)
    {K : ∀ t, Matrix ((v : Λ) × (N t v × H v)) (U t) ℂ}
    {L : ∀ t, Matrix (U t) ((v : Λ) × (N t v × H v)) ℂ} (hKL : ∀ t, K t *ₘ L t = 1)
    (X : ∀ v, H v → N₀ v → ℂ) (G : ∀ v, N₀ v → ∀ t, N t v → ℂ) (v₀ : Λ) (η₀ : H v₀)
    (B : ∀ t, N t v₀ → ℂ) {T C : Q → ℂ} {D : N₀ v₀ → ℂ}
    (hT : ∀ t u, T (e ⟨t, u⟩) = ∑ v, ∑ η, ∑ n, ∑ n', X v η n * G v n t n' * K t ⟨v, n', η⟩ u)
    (hC : ∀ t u, C (e ⟨t, u⟩) = ∑ n, L t u ⟨v₀, n, η₀⟩ * B t n)
    (hD : ∀ n, ∑ t, ∑ n', G v₀ n t n' * B t n' = D n) :
    ∑ q, T q * C q = ∑ n, X v₀ η₀ n * D n := by
  have hinner (t : τ) : ∑ u, T (e ⟨t, u⟩) * C (e ⟨t, u⟩) =
      ∑ n, ∑ n', X v₀ η₀ n * (G v₀ n t n' * B t n') := by
    have hT' (u : U t) : T (e ⟨t, u⟩) =
        ∑ v, ∑ η, ∑ n', (∑ n, X v η n * G v n t n') * K t ⟨v, n', η⟩ u := by
      rw [hT]
      refine Finset.sum_congr₂ fun v _ η _ ↦ ?_
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    simp_rw [hT', hC]
    rw [sum_coprod_mul_compose_inner (hKL t) (fun v η n' ↦ ∑ n, X v η n * G v n t n') v₀ η₀ (B t),
      Finset.sum_comm]
    simp only [Finset.sum_mul, mul_assoc]
  rw [← e.sum_comp, Fintype.sum_sigma]
  simp_rw [hinner, ← hD, Finset.mul_sum]
  exact Finset.sum_comm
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
  have hΨ (d e : Fin r) (u v : Fin s) (p q : SequentialActionMultiplicity M d e u v) :
      Ψ d e u ⟨v, p⟩ ⟨v, q⟩ = (δL d e u v *ₘ K d e u v) p q := dite_eq_left rfl
  have hL1 : ∀ p q, (tripleBlockY (multiBlockTripleLeftEmbed Ψ) a b c x y *ₘ
        multiBlockLeftCompose L a b c x y) p q =
      ∑ n : Fin (M q.2.2.1 p.2.1 y),
        δL a b p.2.1 y ⟨p.1, p.2.2.1, p.2.2.2.1⟩ ⟨q.2.2.1, n, q.2.2.2.1⟩ *
          L q.2.2.1 c x y ⟨p.2.1, n, p.2.2.2.2⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩ := by
    rintro ⟨z₀, w₀, i₀, j₀, k₀⟩ ⟨e₀, l₀, ⟨v₀, η₀, χ₀⟩⟩
    refine sum_mul_compose_of_range (f := fun u : SequentialActionMultiplicity M a b w₀ y ↦
        (⟨u.1, w₀, u.2.1, u.2.2, k₀⟩ : MultiBlockTripleSeqIdx M a b c x y))
      (R := (δL a b w₀ y *ₘ K a b w₀ y) ⟨z₀, i₀, j₀⟩)
      (A := fun u n ↦ L a b w₀ y u ⟨v₀, n, η₀⟩) (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl) ?_
      (fun u ↦ (dite_eq_left rfl).trans ((ite_eq_left rfl).trans (hΨ a b w₀ y _ _))) (fun _ ↦ rfl)
      fun n ↦ congrFun (congrFun (hΨL a b w₀ y) _) _
    rintro ⟨z, w, i, j, k⟩ hq
    by_cases hw : w₀ = w
    · subst hw
      exact (dite_eq_left rfl).trans (ite_eq_right fun hk ↦ hq ⟨⟨z, i, j⟩, by cases hk; rfl⟩)
    · exact dite_eq_right hw
  have hL2 : ∀ p q, (tripleBlockY (multiBlockExtCoprodLeft L K Ψ) a b c x y *ₘ
        multiBlockLeftCompose L a b c x y) p q =
      ∑ n : Fin (M q.2.2.1 p.2.1 y),
        L a b p.2.1 y ⟨p.1, p.2.2.1, p.2.2.2.1⟩ ⟨q.2.2.1, n, q.2.2.2.1⟩ *
          δL q.2.2.1 c x y ⟨p.2.1, n, p.2.2.2.2⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩ := by
    rintro ⟨z₀, w₀, i₀, j₀, k₀⟩ ⟨e₀, l₀, ⟨v₀, η₀, χ₀⟩⟩
    let e : (t : (w : Fin s) × Fin (M c x w)) × SequentialActionMultiplicity M a b t.1 y ≃
        MultiBlockTripleSeqIdx M a b c x y :=
      { toFun := fun t ↦ ⟨t.2.1, t.1.1, t.2.2.1, t.2.2.2, t.1.2⟩
        invFun := fun q ↦ ⟨⟨q.2.1, q.2.2.2.2⟩, ⟨q.1, q.2.2.1, q.2.2.2.1⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    refine sum_coprod_mul_compose e (fun t ↦ hKL a b t.1 y)
      (fun v η n ↦ L a b w₀ y ⟨z₀, i₀, j₀⟩ ⟨v, n, η⟩)
      (fun v n t n' ↦ Ψ v c x ⟨y, ⟨w₀, n, k₀⟩⟩ ⟨y, ⟨t.1, n', t.2⟩⟩) v₀ η₀
      (fun t n' ↦ L v₀ c x y ⟨t.1, n', t.2⟩ ⟨e₀, l₀, χ₀⟩) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun n ↦ ?_
    refine Eq.trans ?_ (congrFun (congrFun (hΨL v₀ c x y) ⟨w₀, n, k₀⟩) ⟨e₀, l₀, χ₀⟩)
    rw [Matrix.mul_apply]
    simp only [hΨ, Fintype.sum_sigma, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]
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
    refine sum_mul_compose_of_range (f := fun u : SequentialActionMultiplicity M b c x z ↦
        (⟨z, u.1, i, u.2.1, u.2.2⟩ : MultiBlockTripleSeqIdx M a b c x y))
      (R := (δL b c x z *ₘ K b c x z) ⟨w, j, k⟩)
      (A := fun u n ↦ L b c x z u ⟨f, n, μ⟩) (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl) ?_
      (fun u ↦ (dite_eq_left rfl).trans
        ((dite_eq_left rfl).trans ((ite_eq_left rfl).trans (hΨ b c x z _ _))))
      (fun _ ↦ rfl) fun n ↦ congrFun (congrFun (hΨL b c x z) _) _
    rintro ⟨z', w', i', j', k'⟩ hq
    refine (dite_eq_left rfl).trans ?_
    by_cases hz : z = z'
    · subst hz
      exact (dite_eq_left rfl).trans (ite_eq_right fun hi ↦ hq ⟨⟨w', j', k'⟩, by cases hi; rfl⟩)
    · exact dite_eq_right hz
  have hT4 : (tripleBlockY (multiBlockExtCoprodRight L K Ψ) a b c x y *ₘ
        multiBlockRightCompose L a b c x y) ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩ =
      ∑ l : Fin (M f x z), L b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ * δL a f x y ⟨z, i, l⟩ ⟨e, l', ν⟩ := by
    let e' : (t : (z₁ : Fin s) × Fin (M a z₁ y)) × SequentialActionMultiplicity M b c x t.1 ≃
        MultiBlockTripleSeqIdx M a b c x y :=
      { toFun := fun t ↦ ⟨t.1.1, t.2.1, t.1.2, t.2.2.1, t.2.2.2⟩
        invFun := fun q ↦ ⟨⟨q.1, q.2.2.1⟩, ⟨q.2.1, q.2.2.2.1, q.2.2.2.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    refine sum_coprod_mul_compose e' (fun t ↦ hKL b c x t.1)
      (fun f₁ μ₁ n ↦ L b c x z ⟨w, j, k⟩ ⟨f₁, n, μ₁⟩)
      (fun f₁ n t n' ↦ Ψ a f₁ x ⟨y, ⟨z, i, n⟩⟩ ⟨y, ⟨t.1, t.2, n'⟩⟩) f μ
      (fun t n' ↦ L a f x y ⟨t.1, t.2, n'⟩ ⟨e, l', ν⟩) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun n ↦ ?_
    refine Eq.trans ?_ (congrFun (congrFun (hΨL a f x y) ⟨z, i, n⟩) ⟨e, l', ν⟩)
    rw [Matrix.mul_apply]
    simp only [hΨ, Fintype.sum_sigma, Fintype.sum_prod_type]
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
