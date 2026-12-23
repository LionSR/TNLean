/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockCoupledPentagon

/-!
# Extended module-endomorphism coproduct and automatic counit for multi-block `L`-symbols

Constructs the Hopf-free extended module-endomorphism algebra `MultiBlockExtAlg M` and coproduct
`multiBlockExtCoprod L K` for invertible solutions `L ∈ MultiBlockCoupledPentagonLocus F`:
1. `MultiBlockExtAlg M`: block-coupled endomorphisms indexed by `(z : Fin s) × Fin (M f x z)`.
2. `multiBlockCoupledPentagon_iff_leftCompose_mul_fBlock` and `multiBlockExtCoprod_coassoc`:
   matrix coupled pentagon `LeftCompose * FBlock = RightCompose` and `F`-free coassociativity.
3. `multiBlockExtCoprod_counit_left`: automatic left counit at the fusion unit `e` when
   `IsFusionUnit Nf e` and `M e x y = if x = y then 1 else 0`, without normalizing `F` or `L`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`coupledpent`, lines 517–605);
Etingof–Nikshych–Ostrik 2005, Thm. 2.28.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

section CoproductDefs

variable {r s : ℕ}

/-- The multi-block gauge Lie algebra `∏_{a,x,y} M_{M_{a,x}^y}(ℂ)`. -/
abbrev MultiBlockBlockAlg (M : Fin r → Fin s → Fin s → ℕ) :=
  ∀ (a : Fin r) (x y : Fin s), Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ

/-- Final-block-coupled index `(z, l)` for `MultiBlockExtAlg M` at MPO `f` and block `x`. -/
abbrev MultiBlockExtIdx (M : Fin r → Fin s → Fin s → ℕ) (f : Fin r) (x : Fin s) :=
  (z : Fin s) × Fin (M f x z)

/-- Extended module-endomorphism algebra `∏_{f,x} End(⨁_z ℂ^{M_{f,x}^z})`. -/
abbrev MultiBlockExtAlg (M : Fin r → Fin s → Fin s → ℕ) :=
  ∀ (f : Fin r) (x : Fin s), Matrix (MultiBlockExtIdx M f x) (MultiBlockExtIdx M f x) ℂ

/-- Final-block-coupled sequential index `(z, (t, j, k))` for two-step action from `x`. -/
abbrev MultiBlockExtSeqIdx (M : Fin r → Fin s → Fin s → ℕ) (b c : Fin r) (x : Fin s) :=
  (z : Fin s) × SequentialActionMultiplicity M b c x z

/-- Final-block-coupled fusion index `(z, (f, l, μ))` for fused action from `x`. -/
abbrev MultiBlockExtFusIdx (Nf : Fin r → Fin r → Fin r → ℕ)
    (M : Fin r → Fin s → Fin s → ℕ) (b c : Fin r) (x : Fin s) :=
  (z : Fin s) × FusionActionMultiplicity Nf M b c x z

/-- Extended two-leg operator algebra on `MultiBlockExtSeqIdx M b c x`. -/
abbrev MultiBlockExtPairAlg (M : Fin r → Fin s → Fin s → ℕ) :=
  ∀ (b c : Fin r) (x : Fin s),
    Matrix (MultiBlockExtSeqIdx M b c x) (MultiBlockExtSeqIdx M b c x) ℂ

/-- Triple sequential action index `(z, w, (i, j, k))` for `x -c-> w -b-> z -a-> y`. -/
abbrev MultiBlockTripleSeqIdx (M : Fin r → Fin s → Fin s → ℕ) (a b c : Fin r) (x y : Fin s) :=
  (z : Fin s) × (w : Fin s) × (Fin (M a z y) × Fin (M b w z) × Fin (M c x w))

/-- Final-block-coupled triple sequential index `(y, (z, w, (i, j, k)))`. -/
abbrev MultiBlockExtTripleIdx (M : Fin r → Fin s → Fin s → ℕ) (a b c : Fin r) (x : Fin s) :=
  (y : Fin s) × MultiBlockTripleSeqIdx M a b c x y

/-- Extended three-leg operator algebra on `MultiBlockExtTripleIdx M a b c x`. -/
abbrev MultiBlockExtTripleAlg (M : Fin r → Fin s → Fin s → ℕ) :=
  ∀ (a b c : Fin r) (x : Fin s),
    Matrix (MultiBlockExtTripleIdx M a b c x) (MultiBlockExtTripleIdx M a b c x) ℂ

/-- Left-associated triple fusion-action index `(e, l', (v, η, χ'))` from block `x` to `y`. -/
abbrev MultiBlockLeftTree (Nf : Fin r → Fin r → Fin r → ℕ)
    (M : Fin r → Fin s → Fin s → ℕ) (a b c : Fin r) (x y : Fin s) :=
  (e : Fin r) × (Fin (M e x y) × FusionLeftMultiplicity Nf a b c e)

/-- Right-associated triple fusion-action index `(e, l', (f, μ, ν))` from block `x` to `y`. -/
abbrev MultiBlockRightTree (Nf : Fin r → Fin r → Fin r → ℕ)
    (M : Fin r → Fin s → Fin s → ℕ) (a b c : Fin r) (x y : Fin s) :=
  (e : Fin r) × (Fin (M e x y) × FusionRightMultiplicity Nf a b c e)

/-- Two-sided inverse matrix family matching `MultiBlockLSymbols Nf M`. -/
abbrev MultiBlockLSymbolInv (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ) :=
  ∀ (a b : Fin r) (x y : Fin s),
    Matrix (FusionActionMultiplicity Nf M a b x y) (SequentialActionMultiplicity M a b x y) ℂ

variable {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

/-- Block-diagonal embedding of `MultiBlockBlockAlg M` into `MultiBlockExtAlg M`. -/
def multiBlockExtEmbed (g : MultiBlockBlockAlg M) : MultiBlockExtAlg M :=
  fun f x p q ↦ if hz : p.1 = q.1 then g f x p.1 p.2 (hz ▸ q.2) else 0

/-- Block-diagonal fusion action `⊕_{c, μ} g_{c, x, y}` on `FusionActionMultiplicity`. -/
def multiBlockFusDiag (Nf : Fin r → Fin r → Fin r → ℕ) (g : MultiBlockBlockAlg M)
    (a b : Fin r) (x y : Fin s) :
    Matrix (FusionActionMultiplicity Nf M a b x y) (FusionActionMultiplicity Nf M a b x y) ℂ :=
  fun p q ↦ if hc : p.1 = q.1 then
    if p.2.2 = hc ▸ q.2.2 then g p.1 x y p.2.1 (hc ▸ q.2.1) else 0 else 0

/-- Block-diagonal sequential product `⊕_z (X_{a,z,y} ⊗ Y_{b,x,z})`. -/
def multiBlockSeqGauge (X Y : MultiBlockBlockAlg M) (a b : Fin r) (x y : Fin s) :
    Matrix (SequentialActionMultiplicity M a b x y) (SequentialActionMultiplicity M a b x y) ℂ :=
  fun p q ↦ if hz : p.1 = q.1 then
    X a p.1 y p.2.1 (hz ▸ q.2.1) * Y b x p.1 p.2.2 (hz ▸ q.2.2) else 0

/-- Final-block-diagonal lifting of `multiBlockSeqGauge` into `MultiBlockExtPairAlg M`. -/
def multiBlockExtSeqGauge (X Y : MultiBlockBlockAlg M) : MultiBlockExtPairAlg M :=
  fun b c x p q ↦ if hz : p.1 = q.1 then multiBlockSeqGauge X Y b c x p.1 p.2 (hz ▸ q.2) else 0

/-- Final-block-diagonal assembly of `L b c x z` across all final blocks `z : Fin s`. -/
def multiBlockExtL (L : MultiBlockLSymbols Nf M) (b c : Fin r) (x : Fin s) :
    Matrix (MultiBlockExtSeqIdx M b c x) (MultiBlockExtFusIdx Nf M b c x) ℂ :=
  fun p q ↦ if hz : p.1 = q.1 then L b c x p.1 p.2 (hz ▸ q.2) else 0

/-- Final-block-diagonal assembly of `K b c x z` across all final blocks `z : Fin s`. -/
def multiBlockExtK (K : MultiBlockLSymbolInv Nf M) (b c : Fin r) (x : Fin s) :
    Matrix (MultiBlockExtFusIdx Nf M b c x) (MultiBlockExtSeqIdx M b c x) ℂ :=
  fun p q ↦ if hz : p.1 = q.1 then K b c x p.1 p.2 (hz ▸ q.2) else 0

/-- Extended fusion-diagonal action of `X : MultiBlockExtAlg M` on `MultiBlockExtFusIdx`. -/
def multiBlockExtFusDiag (Nf : Fin r → Fin r → Fin r → ℕ) (X : MultiBlockExtAlg M)
    (b c : Fin r) (x : Fin s) :
    Matrix (MultiBlockExtFusIdx Nf M b c x) (MultiBlockExtFusIdx Nf M b c x) ℂ :=
  fun p q ↦ if hc : p.2.1 = q.2.1 then
    if p.2.2.2 = hc ▸ q.2.2.2 then X p.2.1 x ⟨p.1, p.2.2.1⟩ ⟨q.1, hc ▸ q.2.2.1⟩ else 0 else 0

/-- Left-leg embedding `X ↦ X ⊗ 1` from `MultiBlockExtAlg M` into `MultiBlockExtPairAlg M`. -/
def multiBlockExtLeftEmbed (X : MultiBlockExtAlg M) : MultiBlockExtPairAlg M :=
  fun b _ _ p q ↦ if ht : p.2.1 = q.2.1 then
    if p.2.2.2 = ht ▸ q.2.2.2 then X b p.2.1 ⟨p.1, p.2.2.1⟩ ⟨q.1, ht ▸ q.2.2.1⟩ else 0 else 0

/-- Extended module-endomorphism coproduct `Δ^{ext}_{L,K}(X) = L^{ext} * D^{ext}_N(X) * K^{ext}`. -/
def multiBlockExtCoprod (L : MultiBlockLSymbols Nf M) (K : MultiBlockLSymbolInv Nf M)
    (X : MultiBlockExtAlg M) : MultiBlockExtPairAlg M :=
  fun b c x ↦ multiBlockExtL L b c x *ₘ multiBlockExtFusDiag Nf X b c x *ₘ multiBlockExtK K b c x

/-- Left-leg extended coproduct `(Δ^{ext}_{L,K} ⊗ id)(P)` in `MultiBlockExtTripleAlg M`. -/
def multiBlockExtCoprodLeft (L : MultiBlockLSymbols Nf M) (K : MultiBlockLSymbolInv Nf M)
    (P : MultiBlockExtPairAlg M) : MultiBlockExtTripleAlg M :=
  fun a b c x p q ↦ ∑ v : Fin r, ∑ η : Fin (Nf a b v),
    ∑ n : Fin (M v p.2.2.1 p.1), ∑ n' : Fin (M v q.2.2.1 q.1),
      L a b p.2.2.1 p.1 ⟨p.2.1, p.2.2.2.1, p.2.2.2.2.1⟩ ⟨v, n, η⟩ *
        P v c x ⟨p.1, ⟨p.2.2.1, n, p.2.2.2.2.2⟩⟩ ⟨q.1, ⟨q.2.2.1, n', q.2.2.2.2.2⟩⟩ *
        K a b q.2.2.1 q.1 ⟨v, n', η⟩ ⟨q.2.1, q.2.2.2.1, q.2.2.2.2.1⟩

/-- Right-leg extended coproduct `(id ⊗ Δ^{ext}_{L,K})(P)` in `MultiBlockExtTripleAlg M`. -/
def multiBlockExtCoprodRight (L : MultiBlockLSymbols Nf M) (K : MultiBlockLSymbolInv Nf M)
    (P : MultiBlockExtPairAlg M) : MultiBlockExtTripleAlg M :=
  fun a b c x p q ↦ ∑ f : Fin r, ∑ μ : Fin (Nf b c f),
    ∑ l : Fin (M f x p.2.1), ∑ l' : Fin (M f x q.2.1),
      L b c x p.2.1 ⟨p.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩ ⟨f, l, μ⟩ *
        P a f x ⟨p.1, ⟨p.2.1, p.2.2.2.1, l⟩⟩ ⟨q.1, ⟨q.2.1, q.2.2.2.1, l'⟩⟩ *
        K b c x q.2.1 ⟨f, l', μ⟩ ⟨q.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2⟩

/-- Left-associated triple `L`-composition matrix from block `x` to `y`. -/
def multiBlockLeftCompose (L : MultiBlockLSymbols Nf M) (a b c : Fin r) (x y : Fin s) :
    Matrix (MultiBlockTripleSeqIdx M a b c x y) (MultiBlockLeftTree Nf M a b c x y) ℂ :=
  fun p q ↦ ∑ n : Fin (M q.2.2.1 p.2.1 y),
    L a b p.2.1 y ⟨p.1, p.2.2.1, p.2.2.2.1⟩ ⟨q.2.2.1, n, q.2.2.2.1⟩ *
      L q.2.2.1 c x y ⟨p.2.1, n, p.2.2.2.2⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩

/-- Inverse of `multiBlockLeftCompose L a b c x y` built from `K`. -/
def multiBlockLeftComposeInv (K : MultiBlockLSymbolInv Nf M) (a b c : Fin r) (x y : Fin s) :
    Matrix (MultiBlockLeftTree Nf M a b c x y) (MultiBlockTripleSeqIdx M a b c x y) ℂ :=
  fun q p ↦ ∑ n : Fin (M q.2.2.1 p.2.1 y),
    K q.2.2.1 c x y ⟨q.1, q.2.1, q.2.2.2.2⟩ ⟨p.2.1, n, p.2.2.2.2⟩ *
      K a b p.2.1 y ⟨q.2.2.1, n, q.2.2.2.1⟩ ⟨p.1, p.2.2.1, p.2.2.2.1⟩

/-- Right-associated triple `L`-composition matrix from block `x` to `y`. -/
def multiBlockRightCompose (L : MultiBlockLSymbols Nf M) (a b c : Fin r) (x y : Fin s) :
    Matrix (MultiBlockTripleSeqIdx M a b c x y) (MultiBlockRightTree Nf M a b c x y) ℂ :=
  fun p q ↦ ∑ l : Fin (M q.2.2.1 x p.1),
    L b c x p.1 ⟨p.2.1, p.2.2.2.1, p.2.2.2.2⟩ ⟨q.2.2.1, l, q.2.2.2.1⟩ *
      L a q.2.2.1 x y ⟨p.1, p.2.2.1, l⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩

/-- Inverse of `multiBlockRightCompose L a b c x y` built from `K`. -/
def multiBlockRightComposeInv (K : MultiBlockLSymbolInv Nf M) (a b c : Fin r) (x y : Fin s) :
    Matrix (MultiBlockRightTree Nf M a b c x y) (MultiBlockTripleSeqIdx M a b c x y) ℂ :=
  fun q p ↦ ∑ l : Fin (M q.2.2.1 x p.1),
    K a q.2.2.1 x y ⟨q.1, q.2.1, q.2.2.2.2⟩ ⟨p.1, p.2.2.1, l⟩ *
      K b c x p.1 ⟨q.2.2.1, l, q.2.2.2.1⟩ ⟨p.2.1, p.2.2.2.1, p.2.2.2.2⟩

/-- Block-diagonal fusion `F`-matrix `⊕_e (I_{M_{e,x}^y} ⊗ F^{a,b,c}_e)`. -/
def multiBlockFBlock (F : FusionFSymbols Nf) (a b c : Fin r) (x y : Fin s) :
    Matrix (MultiBlockLeftTree Nf M a b c x y) (MultiBlockRightTree Nf M a b c x y) ℂ :=
  fun p q ↦ if he : p.1 = q.1 then
    if p.2.1 = he ▸ q.2.1 then F a b c p.1 p.2.2 (he ▸ q.2.2) else 0 else 0

end CoproductDefs

/-! ### Algebraic identities, coassociativity, and automatic left counit -/

section CoproductAlgebra

private def sigmaBlockDiag {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (A : ∀ i, Matrix (α i) (β i) ℂ) : Matrix ((i : ι) × α i) ((i : ι) × β i) ℂ :=
  fun p q ↦ if h : p.1 = q.1 then A p.1 p.2 (h ▸ q.2) else 0

private theorem sigmaBlockDiag_one {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, DecidableEq (α i)] : sigmaBlockDiag (fun i ↦ (1 : Matrix (α i) (α i) ℂ)) = 1 := by
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩; simp only [sigmaBlockDiag, Matrix.one_apply]
  by_cases hi : i₁ = i₂
  · subst hi; simp
  · simp [hi]

private theorem sigmaBlockDiag_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β γ : ι → Type*} [∀ i, Fintype (β i)]
    (A : ∀ i, Matrix (α i) (β i) ℂ) (B : ∀ i, Matrix (β i) (γ i) ℂ) :
    sigmaBlockDiag A *ₘ sigmaBlockDiag B = sigmaBlockDiag (fun i ↦ A i *ₘ B i) := by
  ext ⟨i₁, a₁⟩ ⟨i₂, c₂⟩; rw [Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i₁ (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [sigmaBlockDiag, Ne.symm hj]) (by simp)]
  by_cases hi : i₁ = i₂
  · subst hi; simp [sigmaBlockDiag, Matrix.mul_apply]
  · simp [sigmaBlockDiag, hi]

private theorem sigmaBlockDiag_conjTranspose {ι : Type*} [DecidableEq ι] {α β : ι → Type*}
    (A : ∀ i, Matrix (α i) (β i) ℂ) :
    (sigmaBlockDiag A)ᴴ = sigmaBlockDiag (fun i ↦ (A i)ᴴ) := by
  ext ⟨i₁, b₁⟩ ⟨i₂, a₂⟩; simp only [sigmaBlockDiag, Matrix.conjTranspose_apply]
  by_cases hi : i₁ = i₂
  · subst hi; simp
  · simp [hi, Ne.symm hi]

private def fiberDiagMat {ι κ : Type*} [DecidableEq κ] {α : ι → κ → Type*}
    {β : κ → Type*} [∀ c, DecidableEq (β c)]
    (A : ∀ c : κ, Matrix ((z : ι) × α z c) ((z : ι) × α z c) ℂ) :
    Matrix ((z : ι) × (c : κ) × (α z c × β c)) ((z : ι) × (c : κ) × (α z c × β c)) ℂ :=
  fun p q ↦ if hc : p.2.1 = q.2.1 then
    if p.2.2.2 = hc ▸ q.2.2.2 then A p.2.1 ⟨p.1, p.2.2.1⟩ ⟨q.1, hc ▸ q.2.2.1⟩ else 0 else 0

private theorem fiberDiagMat_one {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {α : ι → κ → Type*} {β : κ → Type*} [∀ z c, DecidableEq (α z c)] [∀ c, DecidableEq (β c)] :
    fiberDiagMat (α := α) (β := β) (fun _ ↦ 1) = 1 := by
  ext ⟨z₁, ⟨c₁, a₁, b₁⟩⟩ ⟨z₂, ⟨c₂, a₂, b₂⟩⟩; simp only [fiberDiagMat, Matrix.one_apply]
  by_cases hz : z₁ = z₂ <;> by_cases hc : c₁ = c₂
  · subst hz hc; by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  · subst hz; simp [hc]
  · subst hc; by_cases hb : b₁ = b₂ <;> simp [hz, hb]
  · simp [hz, hc]

/-! A product with a block-diagonal matrix only involves the entries of one block. -/

private theorem sigmaBlockDiag_mul_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ i, Fintype (β i)] (A : ∀ i, Matrix (α i) (β i) ℂ)
    (N : Matrix ((i : ι) × β i) κ ℂ) (i : ι) (a : α i) (q : κ) :
    (sigmaBlockDiag A *ₘ N) ⟨i, a⟩ q = ∑ b, A i a b * N ⟨i, b⟩ q := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine (Fintype.sum_eq_single i fun j hj ↦ Finset.sum_eq_zero fun _ _ ↦
    mul_eq_zero_of_left (dite_eq_right (Ne.symm hj)) _).trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg (· * _) (dite_eq_left rfl)

private theorem mul_sigmaBlockDiag_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ i, Fintype (α i)] (N : Matrix κ ((i : ι) × α i) ℂ)
    (A : ∀ i, Matrix (α i) (β i) ℂ) (p : κ) (i : ι) (b : β i) :
    (N *ₘ sigmaBlockDiag A) p ⟨i, b⟩ = ∑ a, N p ⟨i, a⟩ * A i a b := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine (Fintype.sum_eq_single i fun j hj ↦ Finset.sum_eq_zero fun _ _ ↦
    mul_eq_zero_of_right _ (dite_eq_right hj)).trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (dite_eq_left rfl)

private theorem fiberDiagMat_mul_apply {ι κ δ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {α : ι → κ → Type*} {β : κ → Type*}
    [∀ z c, Fintype (α z c)] [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    (A : ∀ c : κ, Matrix ((z : ι) × α z c) ((z : ι) × α z c) ℂ)
    (N : Matrix ((z : ι) × (c : κ) × (α z c × β c)) δ ℂ)
    (z : ι) (c : κ) (a : α z c) (b : β c) (q : δ) :
    (fiberDiagMat (β := β) A *ₘ N) ⟨z, ⟨c, a, b⟩⟩ q =
      ∑ z', ∑ a', A c ⟨z, a⟩ ⟨z', a'⟩ * N ⟨z', ⟨c, a', b⟩⟩ q := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine (Fintype.sum_eq_single c fun c' hc ↦ Finset.sum_eq_zero fun _ _ ↦
    mul_eq_zero_of_left (dite_eq_right (Ne.symm hc)) _).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ ↦ (Fintype.sum_eq_single b fun b' hb ↦
    mul_eq_zero_of_left ((dite_eq_left rfl).trans (ite_eq_right (Ne.symm hb))) _).trans ?_
  exact congrArg (· * _) ((dite_eq_left rfl).trans (ite_eq_left rfl))

private theorem mul_fiberDiagMat_apply {ι κ δ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {α : ι → κ → Type*} {β : κ → Type*}
    [∀ z c, Fintype (α z c)] [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    (N : Matrix δ ((z : ι) × (c : κ) × (α z c × β c)) ℂ)
    (A : ∀ c : κ, Matrix ((z : ι) × α z c) ((z : ι) × α z c) ℂ)
    (p : δ) (z : ι) (c : κ) (a : α z c) (b : β c) :
    (N *ₘ fiberDiagMat (β := β) A) p ⟨z, ⟨c, a, b⟩⟩ =
      ∑ z', ∑ a', N p ⟨z', ⟨c, a', b⟩⟩ * A c ⟨z', a'⟩ ⟨z, a⟩ := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun z' _ ↦ ?_
  rw [Fintype.sum_sigma]
  refine (Fintype.sum_eq_single c fun c' hc ↦ Finset.sum_eq_zero fun _ _ ↦
    mul_eq_zero_of_right _ (dite_eq_right hc)).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ ↦ (Fintype.sum_eq_single b fun b' hb ↦
    mul_eq_zero_of_right _ ((dite_eq_left rfl).trans (ite_eq_right hb))).trans ?_
  exact congrArg _ ((dite_eq_left rfl).trans (ite_eq_left rfl))

private theorem fiberDiagMat_mul {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {α : ι → κ → Type*} {β : κ → Type*}
    [∀ z c, Fintype (α z c)] [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)]
    (A B : ∀ c : κ, Matrix ((z : ι) × α z c) ((z : ι) × α z c) ℂ) :
    fiberDiagMat (β := β) (fun c ↦ A c *ₘ B c) =
      fiberDiagMat (β := β) A *ₘ fiberDiagMat (β := β) B := by
  ext ⟨z₁, ⟨c₁, a₁, b₁⟩⟩ ⟨z₂, ⟨c₂, a₂, b₂⟩⟩
  rw [fiberDiagMat_mul_apply]
  by_cases hc : c₁ = c₂
  · subst hc; by_cases hb : b₁ = b₂
    · subst hb; simp only [fiberDiagMat, ↓reduceDIte, ↓reduceIte, Matrix.mul_apply,
        Fintype.sum_sigma]
    · simp only [fiberDiagMat, ↓reduceDIte, hb, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  · simp only [fiberDiagMat, hc, ↓reduceDIte, mul_zero, Finset.sum_const_zero]

private theorem fiberDiagMat_conjTranspose {ι κ : Type*} [DecidableEq κ]
    {α : ι → κ → Type*} {β : κ → Type*} [∀ c, DecidableEq (β c)]
    (A : ∀ c : κ, Matrix ((z : ι) × α z c) ((z : ι) × α z c) ℂ) :
    fiberDiagMat (β := β) (fun c ↦ (A c)ᴴ) = (fiberDiagMat (β := β) A)ᴴ := by
  ext ⟨z₁, ⟨c₁, a₁, b₁⟩⟩ ⟨z₂, ⟨c₂, a₂, b₂⟩⟩; simp only [fiberDiagMat, Matrix.conjTranspose_apply]
  by_cases hc : c₁ = c₂
  · subst hc; by_cases hb : b₁ = b₂ <;> simp [hb, eq_comm]
  · simp [hc, Ne.symm hc]

private theorem sum2_comm_mbc {α γ : Type*} {β : α → Type*} [Fintype α]
    [∀ a, Fintype (β a)] [Fintype γ] (f : (a : α) → β a → γ → ℂ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ x, ∑ y, f x y z :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private theorem sum3_comm_mbc {α δ : Type*} {β : α → Type*} {γ : (a : α) → β a → Type*}
    [Fintype α] [∀ a, Fintype (β a)] [∀ a b, Fintype (γ a b)] [Fintype δ]
    (f : (a : α) → (b : β a) → γ a b → δ → ℂ) :
    (∑ x, ∑ y, ∑ z, ∑ w, f x y z w) = ∑ w, ∑ x, ∑ y, ∑ z, f x y z w :=
  (Finset.sum_congr rfl fun _ _ ↦ sum2_comm_mbc _).trans Finset.sum_comm

variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

private local instance instFintypeMBLeftTree (a b c : Fin r) (x y : Fin s) :
    Fintype (MultiBlockLeftTree Nf M a b c x y) :=
  @Sigma.instFintype _ _ (fun _ ↦ @instFintypeProd _ _ _ inferInstance) inferInstance

private local instance instFintypeMBRightTree (a b c : Fin r) (x y : Fin s) :
    Fintype (MultiBlockRightTree Nf M a b c x y) :=
  @Sigma.instFintype _ _ (fun _ ↦ @instFintypeProd _ _ _ inferInstance) inferInstance

/-- Invertibility of `L` enforces the NIM-rep matrix identity
`∑_c M_{c,x}^y N_{a,b}^c = ∑_z M_{a,z}^y M_{b,x}^z`. -/
theorem card_multiBlockFusionAction_eq_seq_of_isInvertible {L : MultiBlockLSymbols Nf M}
    (hInv : IsInvertibleMultiBlockLSymbol L) (a b : Fin r) (x y : Fin s) :
    (∑ c : Fin r, M c x y * Nf a b c) = ∑ z : Fin s, M a z y * M b x z := by
  obtain ⟨K, hLK, hKL⟩ := hInv a b x y
  have hcard : Fintype.card (FusionActionMultiplicity Nf M a b x y) =
      Fintype.card (SequentialActionMultiplicity M a b x y) := by
    simpa only [Module.finrank_fintype_fun_eq_card] using (LinearEquiv.ofLinearMap
      (Matrix.toLin' (L a b x y)) (Matrix.toLin' K)
      (by rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, hLK,
        Matrix.mulVecLin_one])
      (by rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, hKL,
        Matrix.mulVecLin_one])).finrank_eq
  simpa only [FusionActionMultiplicity, SequentialActionMultiplicity, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin] using hcard

theorem multiBlockExtEmbed_one : multiBlockExtEmbed (1 : MultiBlockBlockAlg M) = 1 :=
  funext fun _ ↦ funext fun _ ↦ sigmaBlockDiag_one

theorem multiBlockExtEmbed_mul (g₁ g₂ : MultiBlockBlockAlg M) :
    multiBlockExtEmbed (g₁ * g₂) = multiBlockExtEmbed g₁ * multiBlockExtEmbed g₂ :=
  funext fun f ↦ funext fun x ↦ (sigmaBlockDiag_mul (g₁ f x) (g₂ f x)).symm

theorem multiBlockExtEmbed_conjTranspose (g : MultiBlockBlockAlg M) (f : Fin r) (x : Fin s) :
    multiBlockExtEmbed (fun a u v ↦ (g a u v)ᴴ) f x = (multiBlockExtEmbed g f x)ᴴ :=
  (sigmaBlockDiag_conjTranspose (g f x)).symm

private theorem multiBlockFusDiag_eq_kron (Nf : Fin r → Fin r → Fin r → ℕ)
    (g : MultiBlockBlockAlg M) (a b : Fin r) (x y : Fin s) :
    multiBlockFusDiag Nf g a b x y = sigmaBlockDiag (fun c : Fin r ↦
      Matrix.kroneckerMap (· * ·) (g c x y)
        (1 : Matrix (Fin (Nf a b c)) (Fin (Nf a b c)) ℂ)) := by
  ext ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
  simp only [multiBlockFusDiag, sigmaBlockDiag, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hc : c₁ = c₂
  · subst hc; by_cases hμ : μ₁ = μ₂ <;> simp [hμ]
  · simp [hc]

private theorem multiBlockSeqGauge_eq_kron (X Y : MultiBlockBlockAlg M)
    (a b : Fin r) (x y : Fin s) :
    multiBlockSeqGauge X Y a b x y = sigmaBlockDiag (fun z : Fin s ↦
      Matrix.kroneckerMap (· * ·) (X a z y) (Y b x z)) := by
  ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
  simp only [multiBlockSeqGauge, sigmaBlockDiag, Matrix.kroneckerMap_apply]
  by_cases hz : z₁ = z₂
  · subst hz; simp
  · simp [hz]

theorem multiBlockFusDiag_one (Nf : Fin r → Fin r → Fin r → ℕ) (a b : Fin r) (x y : Fin s) :
    multiBlockFusDiag Nf (1 : MultiBlockBlockAlg M) a b x y = 1 := by
  rw [multiBlockFusDiag_eq_kron]; simp only [Pi.one_apply, Matrix.one_kronecker_one]
  exact sigmaBlockDiag_one

theorem multiBlockFusDiag_mul (Nf : Fin r → Fin r → Fin r → ℕ)
    (g₁ g₂ : MultiBlockBlockAlg M) (a b : Fin r) (x y : Fin s) :
    multiBlockFusDiag Nf (g₁ * g₂) a b x y =
      multiBlockFusDiag Nf g₁ a b x y * multiBlockFusDiag Nf g₂ a b x y := by
  simp only [multiBlockFusDiag_eq_kron, sigmaBlockDiag_mul]
  exact congrArg sigmaBlockDiag (funext fun c ↦ by
    change Matrix.kroneckerMap (· * ·) (g₁ c x y * g₂ c x y) (1 : Matrix _ _ ℂ) = _
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one])

theorem multiBlockFusDiag_conjTranspose (Nf : Fin r → Fin r → Fin r → ℕ)
    (g : MultiBlockBlockAlg M) (a b : Fin r) (x y : Fin s) :
    (multiBlockFusDiag Nf g a b x y)ᴴ = multiBlockFusDiag Nf (fun d u v ↦ (g d u v)ᴴ) a b x y := by
  simp only [multiBlockFusDiag_eq_kron, sigmaBlockDiag_conjTranspose]
  exact congrArg sigmaBlockDiag (funext fun _ ↦ by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one])

theorem multiBlockSeqGauge_one (a b : Fin r) (x y : Fin s) :
    multiBlockSeqGauge (1 : MultiBlockBlockAlg M) (1 : MultiBlockBlockAlg M) a b x y = 1 := by
  rw [multiBlockSeqGauge_eq_kron]; simp only [Pi.one_apply, Matrix.one_kronecker_one]
  exact sigmaBlockDiag_one

theorem multiBlockSeqGauge_mul (X₁ Y₁ X₂ Y₂ : MultiBlockBlockAlg M) (a b : Fin r) (x y : Fin s) :
    multiBlockSeqGauge X₁ Y₁ a b x y * multiBlockSeqGauge X₂ Y₂ a b x y =
      multiBlockSeqGauge (X₁ * X₂) (Y₁ * Y₂) a b x y := by
  simp only [multiBlockSeqGauge_eq_kron, sigmaBlockDiag_mul]
  exact congrArg sigmaBlockDiag (funext fun _ ↦ (Matrix.mul_kronecker_mul _ _ _ _).symm)

theorem multiBlockSeqGauge_conjTranspose (X Y : MultiBlockBlockAlg M) (a b : Fin r) (x y : Fin s) :
    (multiBlockSeqGauge X Y a b x y)ᴴ =
      multiBlockSeqGauge (fun c u v ↦ (X c u v)ᴴ) (fun c u v ↦ (Y c u v)ᴴ) a b x y := by
  simp only [multiBlockSeqGauge_eq_kron, sigmaBlockDiag_conjTranspose]
  exact congrArg sigmaBlockDiag (funext fun _ ↦ Matrix.conjTranspose_kronecker _ _)

theorem multiBlockExtSeqGauge_one (b c : Fin r) (x : Fin s) :
    multiBlockExtSeqGauge (1 : MultiBlockBlockAlg M) (1 : MultiBlockBlockAlg M) b c x = 1 := by
  change sigmaBlockDiag (fun z ↦ multiBlockSeqGauge (1 : MultiBlockBlockAlg M) 1 b c x z) = 1
  simp only [multiBlockSeqGauge_one]; exact sigmaBlockDiag_one

theorem multiBlockExtSeqGauge_mul (X₁ Y₁ X₂ Y₂ : MultiBlockBlockAlg M) (b c : Fin r) (x : Fin s) :
    multiBlockExtSeqGauge X₁ Y₁ b c x * multiBlockExtSeqGauge X₂ Y₂ b c x =
      multiBlockExtSeqGauge (X₁ * X₂) (Y₁ * Y₂) b c x := by
  change sigmaBlockDiag (fun z ↦ multiBlockSeqGauge X₁ Y₁ b c x z) *ₘ
      sigmaBlockDiag (fun z ↦ multiBlockSeqGauge X₂ Y₂ b c x z) = _
  rw [sigmaBlockDiag_mul]; simp only [multiBlockSeqGauge_mul]; rfl

theorem multiBlockExtL_mul_extK {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1) (b c : Fin r) (x : Fin s) :
    multiBlockExtL L b c x *ₘ multiBlockExtK K b c x = 1 :=
  (sigmaBlockDiag_mul (L b c x) (K b c x)).trans (by simp only [hLK]; exact sigmaBlockDiag_one)

theorem multiBlockExtK_mul_extL {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (b c : Fin r) (x : Fin s) :
    multiBlockExtK K b c x *ₘ multiBlockExtL L b c x = 1 :=
  (sigmaBlockDiag_mul (K b c x) (L b c x)).trans (by simp only [hKL]; exact sigmaBlockDiag_one)

theorem multiBlockExtL_conjTranspose (L : MultiBlockLSymbols Nf M) (b c : Fin r) (x : Fin s) :
    (multiBlockExtL L b c x)ᴴ = multiBlockExtK (fun a d u v ↦ (L a d u v)ᴴ) b c x :=
  sigmaBlockDiag_conjTranspose (L b c x)

theorem multiBlockExtFusDiag_one (Nf : Fin r → Fin r → Fin r → ℕ) (b c : Fin r) (x : Fin s) :
    multiBlockExtFusDiag Nf (1 : MultiBlockExtAlg M) b c x = 1 :=
  fiberDiagMat_one (α := fun z f ↦ Fin (M f x z)) (β := fun f ↦ Fin (Nf b c f))

theorem multiBlockExtFusDiag_mul (Nf : Fin r → Fin r → Fin r → ℕ)
    (X Y : MultiBlockExtAlg M) (b c : Fin r) (x : Fin s) :
    multiBlockExtFusDiag Nf (X * Y) b c x =
      multiBlockExtFusDiag Nf X b c x * multiBlockExtFusDiag Nf Y b c x :=
  fiberDiagMat_mul (α := fun z f ↦ Fin (M f x z)) (β := fun f ↦ Fin (Nf b c f))
    (fun f ↦ X f x) (fun f ↦ Y f x)

theorem multiBlockExtFusDiag_conjTranspose (Nf : Fin r → Fin r → Fin r → ℕ)
    (X : MultiBlockExtAlg M) (b c : Fin r) (x : Fin s) :
    multiBlockExtFusDiag Nf (fun f u ↦ (X f u)ᴴ) b c x = (multiBlockExtFusDiag Nf X b c x)ᴴ :=
  fiberDiagMat_conjTranspose (α := fun z f ↦ Fin (M f x z))
    (β := fun f ↦ Fin (Nf b c f)) (fun f ↦ X f x)

theorem multiBlockExtLeftEmbed_one (b c : Fin r) (x : Fin s) :
    multiBlockExtLeftEmbed (1 : MultiBlockExtAlg M) b c x = 1 :=
  fiberDiagMat_one (α := fun z t ↦ Fin (M b t z)) (β := fun t ↦ Fin (M c x t))

theorem multiBlockExtLeftEmbed_mul (X Y : MultiBlockExtAlg M) (b c : Fin r) (x : Fin s) :
    multiBlockExtLeftEmbed (X * Y) b c x =
      multiBlockExtLeftEmbed X b c x * multiBlockExtLeftEmbed Y b c x :=
  fiberDiagMat_mul (α := fun z t ↦ Fin (M b t z)) (β := fun t ↦ Fin (M c x t))
    (fun t ↦ X b t) (fun t ↦ Y b t)

theorem multiBlockExtLeftEmbed_conjTranspose (X : MultiBlockExtAlg M) (b c : Fin r) (x : Fin s) :
    multiBlockExtLeftEmbed (fun f u ↦ (X f u)ᴴ) b c x = (multiBlockExtLeftEmbed X b c x)ᴴ :=
  fiberDiagMat_conjTranspose (α := fun z t ↦ Fin (M b t z))
    (β := fun t ↦ Fin (M c x t)) (fun t ↦ X b t)

private theorem sigmaBlockDiag_mul_fiberDiag_mul_sigmaBlockDiag {α : Fin s → Type*}
    {β : Fin r → Type*} [∀ e, Fintype (β e)] [∀ e, DecidableEq (β e)] {x : Fin s}
    (A : ∀ y, Matrix (α y) ((e : Fin r) × (Fin (M e x y) × β e)) ℂ)
    (B : ∀ y, Matrix ((e : Fin r) × (Fin (M e x y) × β e)) (α y) ℂ)
    (X : MultiBlockExtAlg M) (y y' : Fin s) (p : α y) (q : α y') :
    ((sigmaBlockDiag A *ₘ
        fiberDiagMat (α := fun u e ↦ Fin (M e x u)) (β := β) (fun e ↦ X e x)) *ₘ
        sigmaBlockDiag B) ⟨y, p⟩ ⟨y', q⟩ =
      ∑ e : Fin r, ∑ τ : β e, ∑ l₁ : Fin (M e x y), ∑ l₂ : Fin (M e x y'),
        A y p ⟨e, l₁, τ⟩ * X e x ⟨y, l₁⟩ ⟨y', l₂⟩ * B y' ⟨e, l₂, τ⟩ q := by
  rw [mul_sigmaBlockDiag_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  rw [mul_fiberDiagMat_apply, Finset.sum_mul]
  refine (Fintype.sum_eq_single y fun z hz ↦ mul_eq_zero_of_left (Finset.sum_eq_zero fun _ _ ↦
    mul_eq_zero_of_left (dite_eq_right (Ne.symm hz)) _) _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ congrArg (· * _ * _) (dite_eq_left rfl)

theorem multiBlockExtCoprod_apply (L : MultiBlockLSymbols Nf M) (K : MultiBlockLSymbolInv Nf M)
    (X : MultiBlockExtAlg M) (b c : Fin r) (x z z' : Fin s)
    (p : SequentialActionMultiplicity M b c x z) (q : SequentialActionMultiplicity M b c x z') :
    multiBlockExtCoprod L K X b c x ⟨z, p⟩ ⟨z', q⟩ =
      ∑ f : Fin r, ∑ μ : Fin (Nf b c f), ∑ l₁ : Fin (M f x z), ∑ l₂ : Fin (M f x z'),
        L b c x z p ⟨f, l₁, μ⟩ * X f x ⟨z, l₁⟩ ⟨z', l₂⟩ * K b c x z' ⟨f, l₂, μ⟩ q :=
  sigmaBlockDiag_mul_fiberDiag_mul_sigmaBlockDiag (L b c x) (K b c x) X z z' p q

theorem multiBlockExtCoprod_one {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1) (b c : Fin r) (x : Fin s) :
    multiBlockExtCoprod L K 1 b c x = 1 := by
  simp only [multiBlockExtCoprod, multiBlockExtFusDiag_one, Matrix.mul_one,
    multiBlockExtL_mul_extK hLK]

theorem multiBlockExtCoprod_mul {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (X Y : MultiBlockExtAlg M)
    (b c : Fin r) (x : Fin s) :
    multiBlockExtCoprod L K (X * Y) b c x =
      multiBlockExtCoprod L K X b c x * multiBlockExtCoprod L K Y b c x := by
  simp only [multiBlockExtCoprod, multiBlockExtFusDiag_mul]
  conv_lhs =>
    rw [← Matrix.one_mul (multiBlockExtFusDiag Nf Y b c x), ← multiBlockExtK_mul_extL hKL]
  simp only [Matrix.mul_assoc]

theorem multiBlockExtCoprod_conjTranspose (L : MultiBlockLSymbols Nf M) (X : MultiBlockExtAlg M)
    (b c : Fin r) (x : Fin s) :
    multiBlockExtCoprod L (fun a d u v ↦ (L a d u v)ᴴ) (fun f u ↦ (X f u)ᴴ) b c x =
      (multiBlockExtCoprod L (fun a d u v ↦ (L a d u v)ᴴ) X b c x)ᴴ := by
  simp only [multiBlockExtCoprod, ← multiBlockExtL_conjTranspose,
    multiBlockExtFusDiag_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private theorem mul_multiBlockFBlock_apply {κ : Type*} (F : FusionFSymbols Nf) (a b c : Fin r)
    (x y : Fin s) (N : Matrix κ (MultiBlockLeftTree Nf M a b c x y) ℂ) (p : κ) (e : Fin r)
    (l : Fin (M e x y)) (t : FusionRightMultiplicity Nf a b c e) :
    (N *ₘ multiBlockFBlock F a b c x y) p ⟨e, l, t⟩ =
      ∑ q, N p ⟨e, l, q⟩ * F a b c e q t := by
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  refine (Fintype.sum_eq_single e fun e' he ↦ Finset.sum_eq_zero fun _ _ ↦
    mul_eq_zero_of_right _ (dite_eq_right he)).trans ?_
  rw [Fintype.sum_prod_type]
  refine (Fintype.sum_eq_single l fun l' hl ↦ Finset.sum_eq_zero fun _ _ ↦
    mul_eq_zero_of_right _ ((dite_eq_left rfl).trans (ite_eq_right hl))).trans ?_
  exact Finset.sum_congr rfl fun _ _ ↦
    congrArg _ ((dite_eq_left rfl).trans (ite_eq_left rfl))

/-- The entry `b (A' A) b'` of a product of matrices, for `A' = a'` and `A = a`. -/
private theorem sum_sum_mul_sum_mbc {P N N' : Type*} [Fintype P] [Fintype N] [Fintype N']
    (b : N → ℂ) (a' : N → P → ℂ) (a : P → N' → ℂ) (b' : N' → ℂ) :
    (∑ p, (∑ n, b n * a' n p) * ∑ n', a p n' * b' n') =
      ∑ n, ∑ n', b n * b' n' * ∑ p, a' n p * a p n' := by
  simp only [Finset.sum_mul_sum]; simp only [Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun n _ ↦
    Finset.sum_comm.trans (Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_))
  ring

/-- Matrix reformulation of `MultiBlockCoupledPentagon F L`. -/
theorem multiBlockCoupledPentagon_iff_leftCompose_mul_fBlock (F : FusionFSymbols Nf)
    (L : MultiBlockLSymbols Nf M) :
    MultiBlockCoupledPentagon F L ↔
      ∀ (a b c : Fin r) (x y : Fin s),
        multiBlockLeftCompose L a b c x y *ₘ multiBlockFBlock F a b c x y =
          multiBlockRightCompose L a b c x y := by
  have hE : ∀ (a b c e f : Fin r) (x y z w : Fin s) (i : Fin (M a z y)) (j : Fin (M b w z))
      (k : Fin (M c x w)) (l' : Fin (M e x y)) (μ : Fin (Nf b c f)) (ν : Fin (Nf a f e)),
      (multiBlockLeftCompose L a b c x y *ₘ multiBlockFBlock F a b c x y)
        ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩ =
        ∑ v : Fin r, ∑ n : Fin (M v w y), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
          L a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ * L v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩ *
            F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := by
    intro a b c e f x y z w i j k l' μ ν
    rw [mul_multiBlockFBlock_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_mul _ _ _).trans (sum2_comm_mbc fun η χ' n ↦
        L a b w y ⟨z, i, j⟩ ⟨v, n, η⟩ * L v c x y ⟨w, n, k⟩ ⟨e, l', χ'⟩ *
          F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩)
  constructor
  · intro hPent a b c x y; ext ⟨z, w, i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩
    rw [hE]; exact hPent a b c e f x y z w i j k l' μ ν
  · intro hMat a b c e f x y z w i j k l' μ ν
    have h := congrFun (congrFun (hMat a b c x y) ⟨z, w, i, j, k⟩) ⟨e, l', ⟨f, μ, ν⟩⟩
    rwa [hE] at h

theorem multiBlockLeftCompose_inv_mul {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (a b c : Fin r) (x y : Fin s) :
    multiBlockLeftComposeInv K a b c x y *ₘ multiBlockLeftCompose L a b c x y = 1 := by
  ext ⟨e, l', ⟨v, η, χ'⟩⟩ ⟨e', l'', ⟨v', η', χ''⟩⟩
  have hentry : (multiBlockLeftComposeInv K a b c x y *ₘ multiBlockLeftCompose L a b c x y)
        ⟨e, l', ⟨v, η, χ'⟩⟩ ⟨e', l'', ⟨v', η', χ''⟩⟩ =
      ∑ w, ∑ k, ∑ n, ∑ n', K v c x y ⟨e, l', χ'⟩ ⟨w, n, k⟩ *
        L v' c x y ⟨w, n', k⟩ ⟨e', l'', χ''⟩ *
        (1 : Matrix (FusionActionMultiplicity Nf M a b w y)
          (FusionActionMultiplicity Nf M a b w y) ℂ) ⟨v, n, η⟩ ⟨v', n', η'⟩ := by
    rw [Matrix.mul_apply]; simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun w _ ↦
      (sum3_comm_mbc _).trans (Finset.sum_congr rfl fun k _ ↦ ?_))
    refine Eq.trans ?_ ((sum_sum_mul_sum_mbc (fun n ↦ K v c x y ⟨e, l', χ'⟩ ⟨w, n, k⟩)
      (fun n p ↦ K a b w y ⟨v, n, η⟩ p) (fun p n' ↦ L a b w y p ⟨v', n', η'⟩)
      (fun n' ↦ L v' c x y ⟨w, n', k⟩ ⟨e', l'', χ''⟩)).trans ?_)
    · rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [Fintype.sum_prod_type]; rfl
    · exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦
        congrArg _ (congrFun (congrFun (hKL a b w y) ⟨v, n, η⟩) ⟨v', n', η'⟩)
  rw [hentry]
  by_cases hvη : v = v' ∧ η ≍ η'
  · obtain ⟨rfl, hη⟩ := hvη; obtain rfl := eq_of_heq hη
    have hKL' := congrFun (congrFun (hKL v c x y) ⟨e, l', χ'⟩) ⟨e', l'', χ''⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma] at hKL'
    refine Eq.trans (Finset.sum_congr rfl fun w _ ↦ ?_) (hKL'.trans ?_)
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      refine (Fintype.sum_eq_single n fun n' hn ↦ mul_eq_zero_of_right _
        (Matrix.one_apply_ne fun h ↦ hn (by cases h; rfl))).trans ?_
      rw [Matrix.one_apply_eq, mul_one]
    · rw [Matrix.one_apply, Matrix.one_apply]
      exact if_congr ⟨fun h ↦ by cases h; rfl, fun h ↦ by cases h; rfl⟩ rfl rfl
  · rw [Matrix.one_apply_ne fun h ↦ hvη (by cases h; exact ⟨rfl, HEq.rfl⟩)]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _
        (Matrix.one_apply_ne fun h ↦ hvη (by cases h; exact ⟨rfl, HEq.rfl⟩))

theorem multiBlockRightCompose_mul_inv {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1) (a b c : Fin r) (x y : Fin s) :
    multiBlockRightCompose L a b c x y *ₘ multiBlockRightComposeInv K a b c x y = 1 := by
  ext ⟨z, w, i, j, k⟩ ⟨z', w', i', j', k'⟩
  have hentry : (multiBlockRightCompose L a b c x y *ₘ multiBlockRightComposeInv K a b c x y)
        ⟨z, w, i, j, k⟩ ⟨z', w', i', j', k'⟩ =
      ∑ f, ∑ μ, ∑ l, ∑ l₂, L b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩ *
        K b c x z' ⟨f, l₂, μ⟩ ⟨w', j', k'⟩ *
        (1 : Matrix (SequentialActionMultiplicity M a f x y)
          (SequentialActionMultiplicity M a f x y) ℂ) ⟨z, i, l⟩ ⟨z', i', l₂⟩ := by
    rw [Matrix.mul_apply]; simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine (sum2_comm_mbc _).trans (Finset.sum_congr rfl fun f _ ↦
      (sum2_comm_mbc _).trans (Finset.sum_congr rfl fun μ _ ↦ ?_))
    refine Eq.trans ?_ ((sum_sum_mul_sum_mbc (fun l ↦ L b c x z ⟨w, j, k⟩ ⟨f, l, μ⟩)
      (fun l p ↦ L a f x y ⟨z, i, l⟩ p) (fun p l₂ ↦ K a f x y p ⟨z', i', l₂⟩)
      (fun l₂ ↦ K b c x z' ⟨f, l₂, μ⟩ ⟨w', j', k'⟩)).trans ?_)
    · rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun e _ ↦ by rw [Fintype.sum_prod_type]; rfl
    · exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l₂ _ ↦
        congrArg _ (congrFun (congrFun (hLK a f x y) ⟨z, i, l⟩) ⟨z', i', l₂⟩)
  rw [hentry]
  by_cases hzi : z = z' ∧ i ≍ i'
  · obtain ⟨rfl, hi⟩ := hzi; obtain rfl := eq_of_heq hi
    have hLK' := congrFun (congrFun (hLK b c x z) ⟨w, j, k⟩) ⟨w', j', k'⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma] at hLK'
    refine Eq.trans (Finset.sum_congr rfl fun f _ ↦ ?_) (hLK'.trans ?_)
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
      refine (Fintype.sum_eq_single l fun l₂ hl ↦ mul_eq_zero_of_right _
        (Matrix.one_apply_ne fun h ↦ hl (by cases h; rfl))).trans ?_
      rw [Matrix.one_apply_eq, mul_one]
    · rw [Matrix.one_apply, Matrix.one_apply]
      exact if_congr ⟨fun h ↦ by cases h; rfl, fun h ↦ by cases h; rfl⟩ rfl rfl
  · rw [Matrix.one_apply_ne fun h ↦ hzi (by cases h; exact ⟨rfl, HEq.rfl⟩)]
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _
        (Matrix.one_apply_ne fun h ↦ hzi (by cases h; exact ⟨rfl, HEq.rfl⟩))

private theorem extLeftTreeDiag_mul_extFBlock (F : FusionFSymbols Nf) (X : MultiBlockExtAlg M)
    (a b c : Fin r) (x : Fin s) :
    fiberDiagMat (α := fun y e ↦ Fin (M e x y))
        (β := fun e ↦ FusionLeftMultiplicity Nf a b c e) (fun e ↦ X e x) *ₘ
      sigmaBlockDiag (multiBlockFBlock (M := M) F a b c x) =
      sigmaBlockDiag (multiBlockFBlock (M := M) F a b c x) *ₘ
        fiberDiagMat (α := fun y e ↦ Fin (M e x y))
          (β := fun e ↦ FusionRightMultiplicity Nf a b c e) (fun e ↦ X e x) := by
  ext ⟨y₁, ⟨e₁, l₁, qL⟩⟩ ⟨y₂, ⟨e₂, l₂, qR⟩⟩
  rw [fiberDiagMat_mul_apply, mul_fiberDiagMat_apply,
    Fintype.sum_eq_single y₂ fun z hz ↦ Finset.sum_eq_zero fun _ _ ↦
      mul_eq_zero_of_right _ (dite_eq_right hz),
    Fintype.sum_eq_single y₁ fun z hz ↦ Finset.sum_eq_zero fun _ _ ↦
      mul_eq_zero_of_left (dite_eq_right (Ne.symm hz)) _]
  simp only [sigmaBlockDiag, ↓reduceDIte, multiBlockFBlock]
  by_cases he : e₁ = e₂
  · subst he; simp only [↓reduceDIte]
    rw [Fintype.sum_eq_single l₂ fun _ hl ↦ mul_eq_zero_of_right _ (ite_eq_right hl),
      Fintype.sum_eq_single l₁ fun _ hl ↦ mul_eq_zero_of_left (ite_eq_right (Ne.symm hl)) _,
      ite_eq_left rfl, ite_eq_left rfl, mul_comm]
  · simp only [he, ↓reduceDIte, mul_zero, zero_mul, Finset.sum_const_zero]

private theorem multiBlockExtCoprodLeft_comp_eq (L : MultiBlockLSymbols Nf M)
    (K : MultiBlockLSymbolInv Nf M) (X : MultiBlockExtAlg M) (a b c : Fin r) (x : Fin s) :
    multiBlockExtCoprodLeft L K (multiBlockExtCoprod L K X) a b c x =
      (sigmaBlockDiag (multiBlockLeftCompose L a b c x) *ₘ
        fiberDiagMat (α := fun y e ↦ Fin (M e x y))
          (β := fun e ↦ FusionLeftMultiplicity Nf a b c e) (fun e ↦ X e x)) *ₘ
        sigmaBlockDiag (multiBlockLeftComposeInv K a b c x) := by
  ext ⟨y, ⟨z, w, i, j, k⟩⟩ ⟨y', ⟨z', w', i', j', k'⟩⟩
  rw [sigmaBlockDiag_mul_fiberDiag_mul_sigmaBlockDiag]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, multiBlockExtCoprodLeft,
    multiBlockExtCoprod_apply, Finset.mul_sum, Finset.sum_mul]
  refine Eq.trans ?_ (sum2_comm_mbc _)
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  repeat (rw [sum2_comm_mbc]; refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp only [multiBlockLeftCompose, multiBlockLeftComposeInv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem multiBlockExtCoprodRight_comp_eq (L : MultiBlockLSymbols Nf M)
    (K : MultiBlockLSymbolInv Nf M) (X : MultiBlockExtAlg M) (a b c : Fin r) (x : Fin s) :
    multiBlockExtCoprodRight L K (multiBlockExtCoprod L K X) a b c x =
      (sigmaBlockDiag (multiBlockRightCompose L a b c x) *ₘ
        fiberDiagMat (α := fun y e ↦ Fin (M e x y))
          (β := fun e ↦ FusionRightMultiplicity Nf a b c e) (fun e ↦ X e x)) *ₘ
        sigmaBlockDiag (multiBlockRightComposeInv K a b c x) := by
  ext ⟨y, ⟨z, w, i, j, k⟩⟩ ⟨y', ⟨z', w', i', j', k'⟩⟩
  rw [sigmaBlockDiag_mul_fiberDiag_mul_sigmaBlockDiag]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, multiBlockExtCoprodRight,
    multiBlockExtCoprod_apply, Finset.mul_sum, Finset.sum_mul]
  refine Eq.trans ?_ (sum2_comm_mbc _)
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  repeat (rw [sum2_comm_mbc]; refine Finset.sum_congr rfl fun _ _ ↦ ?_)
  simp only [multiBlockRightCompose, multiBlockRightComposeInv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Coassociativity of `multiBlockExtCoprod`:**
`(Δ^{ext}_{L,K} ⊗ id) ∘ Δ^{ext}_{L,K} = (id ⊗ Δ^{ext}_{L,K}) ∘ Δ^{ext}_{L,K}` for every invertible
`L` solving `MultiBlockCoupledPentagon F`. -/
theorem multiBlockExtCoprod_coassoc {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (X : MultiBlockExtAlg M) :
    multiBlockExtCoprodLeft L K (multiBlockExtCoprod L K X) =
      multiBlockExtCoprodRight L K (multiBlockExtCoprod L K X) := by
  have hPentMat := (multiBlockCoupledPentagon_iff_leftCompose_mul_fBlock F L).mp hPent
  funext a b c x; rw [multiBlockExtCoprodLeft_comp_eq, multiBlockExtCoprodRight_comp_eq]
  let LC := sigmaBlockDiag (multiBlockLeftCompose L a b c x)
  let LCI := sigmaBlockDiag (multiBlockLeftComposeInv K a b c x)
  let RC := sigmaBlockDiag (multiBlockRightCompose L a b c x)
  let RCI := sigmaBlockDiag (multiBlockRightComposeInv K a b c x)
  let FB := sigmaBlockDiag (multiBlockFBlock (M := M) F a b c x)
  let LD := fiberDiagMat (α := fun y e ↦ Fin (M e x y))
    (β := fun e ↦ FusionLeftMultiplicity Nf a b c e) (fun e ↦ X e x)
  let RD := fiberDiagMat (α := fun y e ↦ Fin (M e x y))
    (β := fun e ↦ FusionRightMultiplicity Nf a b c e) (fun e ↦ X e x)
  have hP : LC *ₘ FB = RC := (sigmaBlockDiag_mul _ _).trans
    (congrArg sigmaBlockDiag (funext (hPentMat a b c x)))
  have hLCI : LCI *ₘ LC = 1 := (sigmaBlockDiag_mul _ _).trans
    (by simp only [multiBlockLeftCompose_inv_mul hKL]; exact sigmaBlockDiag_one)
  have hRCI : RC *ₘ RCI = 1 := (sigmaBlockDiag_mul _ _).trans
    (by simp only [multiBlockRightCompose_mul_inv hLK]; exact sigmaBlockDiag_one)
  have h1 : (LC *ₘ LD) *ₘ LCI *ₘ RC = RC *ₘ RD := by
    rw [← hP, Matrix.mul_assoc (LC *ₘ LD), ← Matrix.mul_assoc LCI, hLCI, Matrix.one_mul,
      Matrix.mul_assoc, extLeftTreeDiag_mul_extFBlock F X a b c x, ← Matrix.mul_assoc]
  rw [← Matrix.mul_one ((LC *ₘ LD) *ₘ LCI), ← hRCI, ← Matrix.mul_assoc, h1]

/-- **Automatic left counit at the fusion unit `e`:** for any fusion unit `e` satisfying
`M e x y = if x = y then 1 else 0` and any invertible `L` solving `MultiBlockCoupledPentagon F`,
evaluating at `(e, e, c)` yields `lam : Fin s → ℂ` (`∀ z, lam z ≠ 0`) such that
`Δ^{ext}_{L,K}(X)_{e,c,x;(z,z,ie,k),(z',z',ie',k')} = lam z * (lam z')⁻¹ * X_{c,x;(z,k),(z',k')}`.
-/
theorem multiBlockExtCoprod_counit_left {e : Fin r}
    (hunit : IsFusionUnit Nf e) (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) :
    ∃ lam : Fin s → ℂ, (∀ z : Fin s, lam z ≠ 0) ∧
      ∀ (X : MultiBlockExtAlg M) (c : Fin r) (x z z' : Fin s)
        (ie : Fin (M e z z)) (ie' : Fin (M e z' z'))
        (k : Fin (M c x z)) (k' : Fin (M c x z')),
        multiBlockExtCoprod L K X e c x ⟨z, ⟨z, ie, k⟩⟩ ⟨z', ⟨z', ie', k'⟩⟩ =
          lam z * (lam z')⁻¹ * X c x ⟨z, k⟩ ⟨z', k'⟩ := by
  let ie0 : ∀ z : Fin s, Fin (M e z z) := fun z ↦ ⟨0, by rw [hMe]; simp⟩
  have hie : ∀ (z : Fin s) (u : Fin (M e z z)), u = ie0 z := fun z u ↦
    Fin.ext (by have := u.isLt; have h1 : M e z z = 1 := (by simp [hMe]); omega)
  have hMe0 : ∀ (t z : Fin s), Fin (M e t z) → t = z := fun t z u ↦ by
    by_contra hne; have h0 : M e t z = 0 := (by rw [hMe]; simp [hne]); have := u.isLt; omega
  let μee : Fin (Nf e e e) := ⟨0, by rw [(hunit e e).1]; simp⟩
  have hμu : ∀ (c v : Fin r), Fin (Nf e c v) → v = c := fun c v μ ↦ by
    by_contra hne; have h0 : Nf e c v = 0 := (by rw [(hunit c v).1]; simp [hne])
    have := μ.isLt; omega
  have hμ0 : ∀ (c : Fin r) (μ : Fin (Nf e c c)), μ = ⟨0, by rw [(hunit c c).1]; simp⟩ :=
    fun c μ ↦ Fin.ext (by have := μ.isLt; have : Nf e c c = 1 := (by simp [(hunit c c).1]); omega)
  let lam : Fin s → ℂ := fun z ↦ L e e z z ⟨z, ie0 z, ie0 z⟩ ⟨e, ie0 z, μee⟩
  have hlam_ne : ∀ z : Fin s, lam z ≠ 0 := fun z ↦ by
    have h := congrFun (congrFun (hLK e e z z) ⟨z, ie0 z, ie0 z⟩) ⟨z, ie0 z, ie0 z⟩
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_sigma, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single e (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun μ _ ↦ (hv (hμu e v μ)).elim) (by simp),
      Finset.sum_eq_single (ie0 z) (fun u _ hu ↦ (hu (hie z u)).elim) (by simp),
      Finset.sum_eq_single μee (fun μ _ hμ ↦ (hμ (hμ0 e μ)).elim) (by simp)] at h
    exact left_ne_zero_of_mul_eq_one h
  refine ⟨lam, hlam_ne, fun X c x z z' ie ie' k k' ↦ ?_⟩
  obtain rfl : ie = ie0 z := hie z ie; obtain rfl : ie' = ie0 z' := hie z' ie'
  let μec : Fin (Nf e c c) := ⟨0, by rw [(hunit c c).1]; simp⟩
  let cF : ℂ := F e e c c ⟨e, μee, μec⟩ ⟨c, μec, μec⟩
  let EL : ∀ w, Matrix (Fin (M c x w)) (Fin (M c x w)) ℂ :=
    fun w p q ↦ L e c x w ⟨w, ie0 w, p⟩ ⟨c, q, μec⟩
  let KL : ∀ w, Matrix (Fin (M c x w)) (Fin (M c x w)) ℂ :=
    fun w p q ↦ K e c x w ⟨c, p, μec⟩ ⟨w, ie0 w, q⟩
  have hEL_KL : ∀ w, EL w = (lam w * cF) • (1 : Matrix _ _ ℂ) ∧ EL w * KL w = 1 := fun w ↦ by
    have h1 : EL w * KL w = 1 := by
      ext p q; have h := congrFun (congrFun (hLK e c x w) ⟨w, ie0 w, p⟩) ⟨w, ie0 w, q⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] at h
      rw [Finset.sum_eq_single c (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun μ _ ↦ (hv (hμu c v μ)).elim) (by simp)] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine Eq.trans ?_ (by simpa [Sigma.mk.inj_iff, Prod.mk.injEq] using h)
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_eq_single μec (fun μ _ hμ ↦ (hμ (hμ0 c μ)).elim) (by simp)]
    have h2 : KL w * EL w = 1 := by
      ext p q; have h := congrFun (congrFun (hKL e c x w) ⟨c, p, μec⟩) ⟨c, q, μec⟩
      simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] at h
      rw [Finset.sum_eq_single w (fun t _ ht ↦ Finset.sum_eq_zero fun u _ ↦
        (ht (hMe0 t w u)).elim) (by simp),
        Finset.sum_eq_single (ie0 w) (fun u _ hu ↦ (hu (hie w u)).elim) (by simp)] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [KL, EL, Sigma.mk.inj_iff, Prod.mk.injEq] using h
    have hSq : EL w * EL w = (lam w * cF) • EL w := by
      ext p q; have hP := hPent e e c c c x w w w (ie0 w) (ie0 w) p q μec μec
      rw [Finset.sum_eq_single e (fun v _ hv ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun η _ ↦ (hv (hμu e v η)).elim) (by simp),
        Finset.sum_eq_single (ie0 w) (fun u _ hu ↦ (hu (hie w u)).elim) (by simp),
        Finset.sum_eq_single μee (fun η _ hη ↦ (hη (hμ0 e η)).elim) (by simp),
        Finset.sum_eq_single μec (fun χ' _ hχ' ↦ (hχ' (hμ0 c χ')).elim) (by simp)] at hP
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]; dsimp only [EL, lam, cF]
      rw [← hP]; ring
    exact ⟨by rw [← Matrix.one_mul (EL w), ← h2, Matrix.mul_assoc, hSq, Matrix.mul_smul, h2], h1⟩
  obtain ⟨hELz, hEKz⟩ := hEL_KL z; obtain ⟨hELz', hEKz'⟩ := hEL_KL z'
  have hcF_ne : cF ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrFun hEKz k) k
    rw [hELz, h0, mul_zero, zero_smul, Matrix.zero_mul] at h1; simp at h1
  have hKLz' : KL z' = (lam z' * cF)⁻¹ • (1 : Matrix _ _ ℂ) := by
    have hmul : (lam z' * cF) • KL z' = 1 := by
      simpa only [hELz', Matrix.smul_mul, Matrix.one_mul] using hEKz'
    rw [← one_smul ℂ (KL z'), ← inv_mul_cancel₀ (mul_ne_zero (hlam_ne z') hcF_ne), mul_smul, hmul]
  rw [multiBlockExtCoprod_apply, Finset.sum_eq_single c (fun f _ hf ↦ Finset.sum_eq_zero fun μ _ ↦
      (hf (hμu c f μ)).elim) (by simp),
    Finset.sum_eq_single μec (fun μ _ hμ ↦ (hμ (hμ0 c μ)).elim) (by simp)]
  have hLval : ∀ l₁, L e c x z ⟨z, ie0 z, k⟩ ⟨c, l₁, μec⟩ = if k = l₁ then lam z * cF else 0 :=
    fun l₁ ↦ by simpa [EL, Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun hELz k) l₁
  have hKval : ∀ l₂, K e c x z' ⟨c, l₂, μec⟩ ⟨z', ie0 z', k'⟩ =
      if l₂ = k' then (lam z' * cF)⁻¹ else 0 := fun l₂ ↦ by
    simpa [KL, Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun hKLz' l₂) k'
  simp_rw [hLval, hKval]
  rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [Ne.symm h]) (by simp),
    Finset.sum_eq_single k' (fun _ _ h ↦ by simp [h]) (by simp)]
  simp only [↓reduceIte, mul_inv]
  rw [show lam z * cF * X c x ⟨z, k⟩ ⟨z', k'⟩ * ((lam z')⁻¹ * cF⁻¹) =
    lam z * (lam z')⁻¹ * (cF * cF⁻¹) * X c x ⟨z, k⟩ ⟨z', k'⟩ by ring,
    mul_inv_cancel₀ hcF_ne, mul_one]

/-- Matrix factorization of `regaugeMultiBlockLSymbols G L`. -/
theorem regaugeMultiBlockLSymbols_eq_gauge_mul_diag (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    (L : MultiBlockLSymbols Nf M) (a b : Fin r) (x y : Fin s) :
    regaugeMultiBlockLSymbols G L a b x y =
      multiBlockSeqGauge (fun d u v ↦ (G d u v).val) (fun d u v ↦ (G d u v).val) a b x y *ₘ
        L a b x y *ₘ multiBlockFusDiag Nf (fun d u v ↦ ((G d u v)⁻¹).val) a b x y := by
  ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  rw [multiBlockSeqGauge_eq_kron, multiBlockFusDiag_eq_kron, mul_sigmaBlockDiag_apply,
    Fintype.sum_prod_type, regaugeMultiBlockLSymbols]
  refine (sum2_comm_mbc _).trans (Finset.sum_congr rfl fun k' _ ↦ ?_)
  refine Eq.trans ?_ (Fintype.sum_eq_single μ fun μ' h ↦ mul_eq_zero_of_right _
    (mul_eq_zero_of_right _ (Matrix.one_apply_ne h))).symm
  rw [sigmaBlockDiag_mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq]; ring

private theorem multiBlockExtFusDiag_embed_eq (g : MultiBlockBlockAlg M) (b c : Fin r) (x : Fin s) :
    multiBlockExtFusDiag Nf (multiBlockExtEmbed g) b c x =
      sigmaBlockDiag (fun z ↦ multiBlockFusDiag Nf g b c x z) := by
  ext ⟨z₁, ⟨f₁, l₁, μ₁⟩⟩ ⟨z₂, ⟨f₂, l₂, μ₂⟩⟩
  simp only [multiBlockExtFusDiag, multiBlockExtEmbed, sigmaBlockDiag, multiBlockFusDiag]
  by_cases hz : z₁ = z₂ <;> by_cases hf : f₁ = f₂
  · subst hz hf; by_cases hμ : μ₁ = μ₂ <;> simp [hμ]
  · subst hz; simp [hf]
  · subst hf; by_cases hμ : μ₁ = μ₂ <;> simp [hz, hμ]
  · simp [hz, hf]

/-- Extended matrix factorization of `multiBlockExtL (regaugeMultiBlockLSymbols G L)`. -/
theorem multiBlockExtL_regauge (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (L : MultiBlockLSymbols Nf M)
    (b c : Fin r) (x : Fin s) :
    multiBlockExtL (regaugeMultiBlockLSymbols G L) b c x =
      multiBlockExtSeqGauge (fun d u v ↦ (G d u v).val) (fun d u v ↦ (G d u v).val) b c x *ₘ
        multiBlockExtL L b c x *ₘ
        multiBlockExtFusDiag Nf (multiBlockExtEmbed (fun d u v ↦ ((G d u v)⁻¹).val)) b c x := by
  rw [multiBlockExtFusDiag_embed_eq, show multiBlockExtL (regaugeMultiBlockLSymbols G L) b c x =
    sigmaBlockDiag (fun z ↦ multiBlockSeqGauge _ _ b c x z *ₘ L b c x z *ₘ
      multiBlockFusDiag Nf _ b c x z) from
      congrArg sigmaBlockDiag (funext (regaugeMultiBlockLSymbols_eq_gauge_mul_diag G L b c x))]
  simp only [← sigmaBlockDiag_mul]; rfl

/-- Blockwise form of `multiBlockExtCoprod` on block-diagonal elements `multiBlockExtEmbed g`. -/
theorem multiBlockExtCoprod_embed (L : MultiBlockLSymbols Nf M) (K : MultiBlockLSymbolInv Nf M)
    (g : MultiBlockBlockAlg M) (b c : Fin r) (x : Fin s) :
    multiBlockExtCoprod L K (multiBlockExtEmbed g) b c x =
      fun p q ↦ if hz : p.1 = q.1 then
        (L b c x p.1 *ₘ multiBlockFusDiag Nf g b c x p.1 *ₘ K b c x p.1) p.2 (hz ▸ q.2) else 0 := by
  unfold multiBlockExtCoprod; rw [multiBlockExtFusDiag_embed_eq]
  change sigmaBlockDiag (L b c x) *ₘ sigmaBlockDiag (fun z ↦ multiBlockFusDiag Nf g b c x z) *ₘ
    sigmaBlockDiag (K b c x) =
      sigmaBlockDiag (fun z ↦ L b c x z *ₘ multiBlockFusDiag Nf g b c x z *ₘ K b c x z)
  rw [sigmaBlockDiag_mul, sigmaBlockDiag_mul]

/-- Extended matrix factorization of the regauged inverse `K' = diag(G) * K * gauge(G⁻¹)`. -/
theorem multiBlockExtK_regauge (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    (K : MultiBlockLSymbolInv Nf M) (b c : Fin r) (x : Fin s) :
    multiBlockExtK (fun a d u v ↦
        multiBlockFusDiag Nf (fun e p q ↦ (G e p q).val) a d u v *ₘ K a d u v *ₘ
          multiBlockSeqGauge (fun e p q ↦ ((G e p q)⁻¹).val)
            (fun e p q ↦ ((G e p q)⁻¹).val) a d u v) b c x =
      multiBlockExtFusDiag Nf (multiBlockExtEmbed (fun e p q ↦ (G e p q).val)) b c x *ₘ
        multiBlockExtK K b c x *ₘ
        multiBlockExtSeqGauge (fun e p q ↦ ((G e p q)⁻¹).val)
          (fun e p q ↦ ((G e p q)⁻¹).val) b c x := by
  rw [multiBlockExtFusDiag_embed_eq]
  change sigmaBlockDiag (fun z ↦ multiBlockFusDiag Nf _ b c x z *ₘ K b c x z *ₘ
      multiBlockSeqGauge _ _ b c x z) =
    sigmaBlockDiag (fun z ↦ multiBlockFusDiag Nf _ b c x z) *ₘ sigmaBlockDiag (K b c x) *ₘ
      sigmaBlockDiag (fun z ↦ multiBlockSeqGauge _ _ b c x z)
  rw [sigmaBlockDiag_mul, sigmaBlockDiag_mul]

end CoproductAlgebra

end MPSTensor.MPOSymmetry
