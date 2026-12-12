/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.SingleBlockCoupledPentagon

/-!
# Bialgebra coproduct and automatic counit for single-block `L`-symbols

Constructs the Hopf-free bialgebra coproduct `Δ_L : A → A ⊗ A` on the single-block multiplicity
algebra `A = ∏_a M_{m_a}(ℂ)` for invertible solutions `L ∈ SingleBlockCoupledPentagonLocus F`
of the single-block coupled pentagon equation with arbitrary fusion multiplicities `Nf a b c : ℕ`
and arbitrary single-block action multiplicities `m a : ℕ`:

1. **Matrix coupled pentagon:** `singleBlockCoupledPentagon_iff_leftCompose_mul_fBlock` rewrites
   `SingleBlockCoupledPentagon F L` as `singleBlockLeftCompose L a b c * singleBlockFBlock F a b c
   = singleBlockRightCompose L a b c`, with explicit left/right inverses
   `singleBlockLeftCompose_inv_mul` and `singleBlockRightCompose_mul_inv`.
2. **Coassociativity:** `singleBlockCoprod_coassoc` proves `(Δ_L ⊗ id) ∘ Δ_L = (id ⊗ Δ_L) ∘ Δ_L`
   from `SingleBlockCoupledPentagon F L` and invertibility (cancelling `F` automatically).
3. **Automatic left and right counits:** `singleBlockCoprod_counit_left` and
   `singleBlockCoprod_counit_right` prove `(ε ⊗ id) ∘ Δ_L = id` and `(id ⊗ ε) ∘ Δ_L = id`
   (for `ε(X) = X e 0 0`) whenever `IsFusionUnit Nf e` and `m e = 1`, with no normalization
   assumptions on `F` or `L`.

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

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

section CoproductDefs

/-- The single-block multiplicity matrix algebra `∏_a M_{m_a}(ℂ)`. -/
abbrev SingleBlockBlockAlg {r : ℕ} (m : Fin r → ℕ) :=
  ∀ a : Fin r, Matrix (Fin (m a)) (Fin (m a)) ℂ

/-- Tensor square `A ⊗ A` on sequential two-operator multiplicity spaces. -/
abbrev SingleBlockPairAlg {r : ℕ} (m : Fin r → ℕ) :=
  ∀ a b : Fin r,
    Matrix (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
      (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) ℂ

/-- Tensor cube `A ⊗ A ⊗ A` on triple sequential multiplicity spaces. -/
abbrev SingleBlockTripleAlg {r : ℕ} (m : Fin r → ℕ) :=
  ∀ a b c : Fin r,
    Matrix (Fin (m a) × Fin (m b) × Fin (m c)) (Fin (m a) × Fin (m b) × Fin (m c)) ℂ

/-- Left-associated triple fusion-action index type `(e, l', (v, η, χ'))`. -/
abbrev SingleBlockLeftTree {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) (m : Fin r → ℕ)
    (a b c : Fin r) :=
  (e : Fin r) × (Fin (m e) × FusionLeftMultiplicity Nf a b c e)

/-- Right-associated triple fusion-action index type `(e, l', (f, μ, ν))`. -/
abbrev SingleBlockRightTree {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) (m : Fin r → ℕ)
    (a b c : Fin r) :=
  (e : Fin r) × (Fin (m e) × FusionRightMultiplicity Nf a b c e)

/-- Two-sided inverse matrix family matching `SingleBlockLSymbols Nf m`. -/
abbrev SingleBlockLSymbolInv {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) (m : Fin r → ℕ) :=
  ∀ a b : Fin r,
    Matrix (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
      (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) ℂ

/-- Block-diagonal embedding `X ↦ ⊕_{c, μ} X_c` on the fusion-action multiplicity space. -/
def singleBlockFusDiag {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) {m : Fin r → ℕ}
    (X : SingleBlockBlockAlg m) (a b : Fin r) :
    Matrix (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0)
      (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) ℂ :=
  fun p q ↦ if hc : p.1 = q.1 then
    if p.2.2 = hc ▸ q.2.2 then X p.1 p.2.1 (hc ▸ q.2.1) else 0 else 0

/-- Elementary tensor product `X ⊗ Y` in `SingleBlockPairAlg m`. -/
def singleBlockSeqKron {r : ℕ} {m : Fin r → ℕ} (X Y : SingleBlockBlockAlg m) :
    SingleBlockPairAlg m :=
  fun a b p q ↦ X a p.2.1 q.2.1 * Y b p.2.2 q.2.2

/-- Coproduct `Δ_L(X)_{a,b} = L^{a,b} * (⊕_{c,μ} X_c) * K^{a,b}` with inverse `K`. -/
def singleBlockCoprod {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) (K : SingleBlockLSymbolInv Nf m)
    (X : SingleBlockBlockAlg m) : SingleBlockPairAlg m :=
  fun a b ↦ L a b *ₘ singleBlockFusDiag Nf X a b *ₘ K a b

/-- Left-leg coproduct `(Δ_L ⊗ id)(M)` in `SingleBlockTripleAlg m`. -/
def singleBlockCoprodLeft {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) (K : SingleBlockLSymbolInv Nf m)
    (M : SingleBlockPairAlg m) : SingleBlockTripleAlg m :=
  fun a b c p q ↦
    ∑ v : Fin r, ∑ η : Fin (Nf a b v), ∑ n : Fin (m v), ∑ n' : Fin (m v),
      L a b ⟨0, p.1, p.2.1⟩ ⟨v, n, η⟩ * M v c ⟨0, n, p.2.2⟩ ⟨0, n', q.2.2⟩ *
        K a b ⟨v, n', η⟩ ⟨0, q.1, q.2.1⟩

/-- Right-leg coproduct `(id ⊗ Δ_L)(M)` in `SingleBlockTripleAlg m`. -/
def singleBlockCoprodRight {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) (K : SingleBlockLSymbolInv Nf m)
    (M : SingleBlockPairAlg m) : SingleBlockTripleAlg m :=
  fun a b c p q ↦
    ∑ f : Fin r, ∑ μ : Fin (Nf b c f), ∑ l : Fin (m f), ∑ l' : Fin (m f),
      L b c ⟨0, p.2.1, p.2.2⟩ ⟨f, l, μ⟩ * M a f ⟨0, p.1, l⟩ ⟨0, q.1, l'⟩ *
        K b c ⟨f, l', μ⟩ ⟨0, q.2.1, q.2.2⟩

/-- Left-associated triple `L`-composition matrix `(L^{a,b} ⊗ I) ∘ (⊕ L^{v,c})`. -/
def singleBlockLeftCompose {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) (a b c : Fin r) :
    Matrix (Fin (m a) × Fin (m b) × Fin (m c)) (SingleBlockLeftTree Nf m a b c) ℂ :=
  fun p q ↦ ∑ n : Fin (m q.2.2.1),
    L a b ⟨0, p.1, p.2.1⟩ ⟨q.2.2.1, n, q.2.2.2.1⟩ *
      L q.2.2.1 c ⟨0, n, p.2.2⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩

/-- Inverse of `singleBlockLeftCompose L a b c` built from `K`. -/
def singleBlockLeftComposeInv {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (K : SingleBlockLSymbolInv Nf m) (a b c : Fin r) :
    Matrix (SingleBlockLeftTree Nf m a b c) (Fin (m a) × Fin (m b) × Fin (m c)) ℂ :=
  fun q p ↦ ∑ n : Fin (m q.2.2.1),
    K q.2.2.1 c ⟨q.1, q.2.1, q.2.2.2.2⟩ ⟨0, n, p.2.2⟩ *
      K a b ⟨q.2.2.1, n, q.2.2.2.1⟩ ⟨0, p.1, p.2.1⟩

/-- Right-associated triple `L`-composition matrix `(I ⊗ L^{b,c}) ∘ (⊕ L^{a,f})`. -/
def singleBlockRightCompose {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) (a b c : Fin r) :
    Matrix (Fin (m a) × Fin (m b) × Fin (m c)) (SingleBlockRightTree Nf m a b c) ℂ :=
  fun p q ↦ ∑ l : Fin (m q.2.2.1),
    L b c ⟨0, p.2.1, p.2.2⟩ ⟨q.2.2.1, l, q.2.2.2.1⟩ *
      L a q.2.2.1 ⟨0, p.1, l⟩ ⟨q.1, q.2.1, q.2.2.2.2⟩

/-- Inverse of `singleBlockRightCompose L a b c` built from `K`. -/
def singleBlockRightComposeInv {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (K : SingleBlockLSymbolInv Nf m) (a b c : Fin r) :
    Matrix (SingleBlockRightTree Nf m a b c) (Fin (m a) × Fin (m b) × Fin (m c)) ℂ :=
  fun q p ↦ ∑ l : Fin (m q.2.2.1),
    K a q.2.2.1 ⟨q.1, q.2.1, q.2.2.2.2⟩ ⟨0, p.1, l⟩ *
      K b c ⟨q.2.2.1, l, q.2.2.2.1⟩ ⟨0, p.2.1, p.2.2⟩

/-- Block-diagonal fusion `F`-matrix `⊕_e (I_{m_e} ⊗ F^{a,b,c}_e)` between left and right trees. -/
def singleBlockFBlock {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (F : FusionFSymbols Nf) (a b c : Fin r) :
    Matrix (SingleBlockLeftTree Nf m a b c) (SingleBlockRightTree Nf m a b c) ℂ :=
  fun p q ↦ if he : p.1 = q.1 then
    if p.2.1 = he ▸ q.2.1 then F a b c p.1 p.2.2 (he ▸ q.2.2) else 0 else 0

end CoproductDefs

/-! ### Algebraic properties, coassociativity, and automatic counit -/

section CoproductAlgebra

private local instance instFintypeLeftTree {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ)
    (m : Fin r → ℕ) (a b c : Fin r) : Fintype (SingleBlockLeftTree Nf m a b c) :=
  @Sigma.instFintype _ _ (fun _ ↦ @instFintypeProd _ _ _ inferInstance) inferInstance

private local instance instFintypeRightTree {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ)
    (m : Fin r → ℕ) (a b c : Fin r) : Fintype (SingleBlockRightTree Nf m a b c) :=
  @Sigma.instFintype _ _ (fun _ ↦ @instFintypeProd _ _ _ inferInstance) inferInstance

private theorem sum2_comm' {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℂ) : (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ x, ∑ y, f x y z :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- Invertibility of `L` forces `∑_c m_c N_{ab}^c = m_a m_b`. -/
theorem card_fusionAction_eq_mul_of_isInvertible {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} {L : SingleBlockLSymbols Nf m}
    (hInv : IsInvertibleSingleBlockLSymbol L) (a b : Fin r) :
    (∑ c : Fin r, m c * Nf a b c) = m a * m b := by
  obtain ⟨M, hLM, hML⟩ := hInv a b
  let e : (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0 → ℂ) ≃ₗ[ℂ]
      (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0 → ℂ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' (L a b)) (Matrix.toLin' M)
      (by rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, hLM,
        Matrix.mulVecLin_one])
      (by rw [Matrix.toLin'_apply', Matrix.toLin'_apply', ← Matrix.mulVecLin_mul, hML,
        Matrix.mulVecLin_one])
  have hcard :
      Fintype.card (FusionActionMultiplicity Nf (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) =
        Fintype.card (SequentialActionMultiplicity (fun c (_ _ : Fin 1) ↦ m c) a b 0 0) := by
    simpa only [Module.finrank_fintype_fun_eq_card] using e.finrank_eq
  simpa only [FusionActionMultiplicity, SequentialActionMultiplicity, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    one_mul] using hcard

theorem singleBlockFusDiag_one {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) {m : Fin r → ℕ}
    (a b : Fin r) : singleBlockFusDiag Nf (1 : SingleBlockBlockAlg m) a b = 1 := by
  ext ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
  simp only [singleBlockFusDiag, Pi.one_apply, Matrix.one_apply]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
    by_cases hk : k₁ = k₂ <;> by_cases hμ : μ₁ = μ₂ <;> simp [hk, hμ]
  · simp [hc]

theorem singleBlockFusDiag_mul {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) {m : Fin r → ℕ}
    (X Y : SingleBlockBlockAlg m) (a b : Fin r) :
    singleBlockFusDiag Nf (X * Y) a b =
      singleBlockFusDiag Nf X a b * singleBlockFusDiag Nf Y a b := by
  ext ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
  simp only [Matrix.mul_apply, singleBlockFusDiag, Pi.mul_apply, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c₁]
  · simp only [↓reduceDIte]
    by_cases h12 : c₁ = c₂
    · subst h12; simp only [↓reduceDIte]
      have hμ : ∀ x : Fin (m c₁), (∑ μ : Fin (Nf a b c₁),
          (if μ₁ = μ then X c₁ k₁ x else 0) * (if μ = μ₂ then Y c₁ x k₂ else 0)) =
          if μ₁ = μ₂ then X c₁ k₁ x * Y c₁ x k₂ else 0 := fun x ↦ by
        rw [Finset.sum_eq_single μ₁]
        · by_cases h : μ₁ = μ₂ <;> simp [h]
        · intro μ _ hμ1; simp [hμ1.symm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [hμ]
      by_cases h : μ₁ = μ₂
      · subst h; simp
      · simp [h]
    · simp [h12]
  · intro c _ hc; simp [hc.symm]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem singleBlockFusDiag_conjTranspose {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) {m : Fin r → ℕ}
    (X : SingleBlockBlockAlg m) (a b : Fin r) :
    singleBlockFusDiag Nf (fun c ↦ (X c)ᴴ) a b = (singleBlockFusDiag Nf X a b)ᴴ := by
  ext ⟨c₁, k₁, μ₁⟩ ⟨c₂, k₂, μ₂⟩
  simp only [singleBlockFusDiag, Matrix.conjTranspose_apply]
  by_cases hc : c₁ = c₂
  · subst hc; by_cases hμ : μ₁ = μ₂ <;> simp [hμ, eq_comm]
  · simp [hc, Ne.symm hc]

theorem singleBlockSeqKron_one {r : ℕ} {m : Fin r → ℕ} (a b : Fin r) :
    singleBlockSeqKron (1 : SingleBlockBlockAlg m) (1 : SingleBlockBlockAlg m) a b = 1 := by
  ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
  obtain rfl : z₁ = 0 := Fin.eq_zero z₁; obtain rfl : z₂ = 0 := Fin.eq_zero z₂
  simp only [singleBlockSeqKron, Pi.one_apply, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq,
    true_and, Prod.mk.injEq]
  by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]

theorem singleBlockSeqKron_mul {r : ℕ} {m : Fin r → ℕ}
    (X₁ Y₁ X₂ Y₂ : SingleBlockBlockAlg m) (a b : Fin r) :
    singleBlockSeqKron X₁ Y₁ a b * singleBlockSeqKron X₂ Y₂ a b =
      singleBlockSeqKron (X₁ * X₂) (Y₁ * Y₂) a b := by
  ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
  obtain rfl : z₁ = 0 := Fin.eq_zero z₁; obtain rfl : z₂ = 0 := Fin.eq_zero z₂
  simp only [Matrix.mul_apply, singleBlockSeqKron, Pi.mul_apply, Fintype.sum_sigma,
    Fin.sum_univ_one, Fintype.sum_prod_type]
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem singleBlockSeqKron_conjTranspose {r : ℕ} {m : Fin r → ℕ}
    (X Y : SingleBlockBlockAlg m) (a b : Fin r) :
    (singleBlockSeqKron X Y a b)ᴴ =
      singleBlockSeqKron (fun c ↦ (X c)ᴴ) (fun c ↦ (Y c)ᴴ) a b := by
  ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩; simp [singleBlockSeqKron, Matrix.conjTranspose_apply]

theorem singleBlockCoprod_apply {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (L : SingleBlockLSymbols Nf m) (K : SingleBlockLSymbolInv Nf m) (X : SingleBlockBlockAlg m)
    (a b : Fin r) (i i' : Fin (m a)) (j j' : Fin (m b)) :
    singleBlockCoprod L K X a b ⟨0, i, j⟩ ⟨0, i', j'⟩ =
      ∑ c : Fin r, ∑ μ : Fin (Nf a b c), ∑ k₁ : Fin (m c), ∑ k₂ : Fin (m c),
        L a b ⟨0, i, j⟩ ⟨c, k₁, μ⟩ * X c k₁ k₂ * K a b ⟨c, k₂, μ⟩ ⟨0, i', j'⟩ := by
  simp only [singleBlockCoprod, Matrix.mul_apply, singleBlockFusDiag, Fintype.sum_sigma,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hinner : ∀ k₂ : Fin (m c),
      (∑ c₁, ∑ k₁, ∑ μ₁, L a b ⟨0, i, j⟩ ⟨c₁, k₁, μ₁⟩ *
        if hc : c₁ = c then if μ₁ = hc ▸ μ then X c₁ k₁ (hc ▸ k₂) else 0 else 0) =
      ∑ k₁, L a b ⟨0, i, j⟩ ⟨c, k₁, μ⟩ * X c k₁ k₂ := fun k₂ ↦ by
    rw [Finset.sum_eq_single c]
    · simp only [↓reduceDIte]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_eq_single μ]
      · simp
      · intro μ₁ _ hμ₁; simp [hμ₁]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro c₁ _ hc₁; simp [hc₁]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hinner, Finset.sum_mul]; exact Finset.sum_comm

private theorem sum2_comm_dep {α γ : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    [Fintype γ] (f : (a : α) → β a → γ → ℂ) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ z, ∑ x, ∑ y, f x y z :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private theorem sum3_comm_dep {α δ : Type*} {β : α → Type*} {γ : (a : α) → β a → Type*}
    [Fintype α] [∀ a, Fintype (β a)] [∀ a b, Fintype (γ a b)] [Fintype δ]
    (f : (a : α) → (b : β a) → γ a b → δ → ℂ) :
    (∑ x, ∑ y, ∑ z, ∑ w, f x y z w) = ∑ w, ∑ x, ∑ y, ∑ z, f x y z w :=
  (Finset.sum_congr rfl fun _ _ ↦ sum2_comm_dep _).trans Finset.sum_comm

/-- Matrix reformulation of `SingleBlockCoupledPentagon F L`. -/
theorem singleBlockCoupledPentagon_iff_leftCompose_mul_fBlock {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (F : FusionFSymbols Nf) (L : SingleBlockLSymbols Nf m) :
    SingleBlockCoupledPentagon F L ↔
      ∀ a b c : Fin r,
        singleBlockLeftCompose L a b c *ₘ singleBlockFBlock F a b c =
          singleBlockRightCompose L a b c := by
  have hE : ∀ (a b c e f : Fin r) (i : Fin (m a)) (j : Fin (m b)) (k : Fin (m c))
      (l' : Fin (m e)) (μ : Fin (Nf b c f)) (ν : Fin (Nf a f e)),
      (singleBlockLeftCompose L a b c *ₘ singleBlockFBlock F a b c)
        (i, j, k) ⟨e, l', ⟨f, μ, ν⟩⟩ =
        ∑ v : Fin r, ∑ n : Fin (m v), ∑ η : Fin (Nf a b v), ∑ χ' : Fin (Nf v c e),
          L a b ⟨0, i, j⟩ ⟨v, n, η⟩ * L v c ⟨0, n, k⟩ ⟨e, l', χ'⟩ *
            F a b c e ⟨v, η, χ'⟩ ⟨f, μ, ν⟩ := fun a b c e f i j k l' μ ν ↦ by
    simp only [Matrix.mul_apply, singleBlockLeftCompose, singleBlockFBlock,
      Fintype.sum_sigma, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single e]
    · simp only [↓reduceDIte]; rw [Finset.sum_eq_single l']
      · simp only [↓reduceIte, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ sum2_comm' _
      · intro l₁ _ hl₁; simp [hl₁]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro e₁ _ he₁; simp [he₁]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  constructor
  · intro hPent a b c; ext ⟨i, j, k⟩ ⟨e, l', ⟨f, μ, ν⟩⟩
    rw [hE]; exact hPent a b c e f i j k l' μ ν
  · intro hMat a b c e f i j k l' μ ν
    have h := congrFun (congrFun (hMat a b c) (i, j, k)) ⟨e, l', ⟨f, μ, ν⟩⟩
    rwa [hE] at h

theorem singleBlockLeftCompose_inv_mul {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hKL : ∀ a b, K a b * L a b = 1) (a b c : Fin r) :
    singleBlockLeftComposeInv K a b c *ₘ singleBlockLeftCompose L a b c = 1 := by
  ext ⟨e, l', ⟨v, η, χ'⟩⟩ ⟨e', l'', ⟨v', η', χ''⟩⟩
  have hKL' : ∀ (x y : Fin r)
      (p q : FusionActionMultiplicity Nf (fun d (_ _ : Fin 1) ↦ m d) x y 0 0),
      (∑ i : Fin (m x), ∑ j : Fin (m y), K x y p ⟨0, i, j⟩ * L x y ⟨0, i, j⟩ q) =
        if p = q then 1 else 0 := fun x y p q ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fin.sum_univ_one,
      Fintype.sum_prod_type] using congrFun (congrFun (hKL x y) p) q
  simp only [Matrix.mul_apply, singleBlockLeftComposeInv, singleBlockLeftCompose,
    Fintype.sum_prod_type]
  calc ∑ i, ∑ j, ∑ k, (∑ n, K v c ⟨e, l', χ'⟩ ⟨0, n, k⟩ * K a b ⟨v, n, η⟩ ⟨0, i, j⟩) *
          (∑ n', L a b ⟨0, i, j⟩ ⟨v', n', η'⟩ * L v' c ⟨0, n', k⟩ ⟨e', l'', χ''⟩)
      = ∑ k, ∑ n, ∑ n', K v c ⟨e, l', χ'⟩ ⟨0, n, k⟩ * L v' c ⟨0, n', k⟩ ⟨e', l'', χ''⟩ *
          (∑ i, ∑ j, K a b ⟨v, n, η⟩ ⟨0, i, j⟩ * L a b ⟨0, i, j⟩ ⟨v', n', η'⟩) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [sum2_comm']; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hre : ∀ i j n n', K v c ⟨e, l', χ'⟩ ⟨0, n, k⟩ * K a b ⟨v, n, η⟩ ⟨0, i, j⟩ *
            (L a b ⟨0, i, j⟩ ⟨v', n', η'⟩ * L v' c ⟨0, n', k⟩ ⟨e', l'', χ''⟩) =
            K v c ⟨e, l', χ'⟩ ⟨0, n, k⟩ * L v' c ⟨0, n', k⟩ ⟨e', l'', χ''⟩ *
              (K a b ⟨v, n, η⟩ ⟨0, i, j⟩ * L a b ⟨0, i, j⟩ ⟨v', n', η'⟩) := fun _ _ _ _ ↦ by ring
        simp_rw [hre]; rw [sum2_comm']; refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [sum2_comm']
    _ = (1 : Matrix (SingleBlockLeftTree Nf m a b c) (SingleBlockLeftTree Nf m a b c) ℂ)
          ⟨e, l', ⟨v, η, χ'⟩⟩ ⟨e', l'', ⟨v', η', χ''⟩⟩ := by
        simp_rw [hKL', Matrix.one_apply]
        by_cases hv : v = v'
        · subst hv; by_cases hη : η = η'
          · subst hη
            have hstep : ∀ (k : Fin (m c)) (n : Fin (m v)),
                (∑ n' : Fin (m v), K v c ⟨e, l', χ'⟩ ⟨0, n, k⟩ * L v c ⟨0, n', k⟩ ⟨e', l'', χ''⟩ *
                  if (⟨v, n, η⟩ : FusionActionMultiplicity Nf (fun d (_ _ : Fin 1) ↦ m d) a b 0 0) =
                    ⟨v, n', η⟩ then 1 else 0) =
                K v c ⟨e, l', χ'⟩ ⟨0, n, k⟩ * L v c ⟨0, n, k⟩ ⟨e', l'', χ''⟩ := fun k n ↦ by
              rw [Finset.sum_eq_single n]
              · simp
              · intro n' _ hn'; simp [Ne.symm hn']
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            simp_rw [hstep]; rw [Finset.sum_comm, hKL' v c]
            by_cases he : e = e'
            · subst he; by_cases hl : l' = l'' <;> by_cases hχ : χ' = χ'' <;> simp [hl, hχ]
            · simp [he]
          · simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, hη, and_false,
              ↓reduceIte, mul_zero, Finset.sum_const_zero]
            split_ifs with h
            · cases h; exact (hη rfl).elim
            · rfl
        · simp only [Sigma.mk.inj_iff, hv, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
          split_ifs with h
          · cases h; exact (hv rfl).elim
          · rfl

theorem singleBlockRightCompose_mul_inv {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hLK : ∀ a b, L a b * K a b = 1) (a b c : Fin r) :
    singleBlockRightCompose L a b c *ₘ singleBlockRightComposeInv K a b c = 1 := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  have hLK' : ∀ (x y : Fin r)
      (p q : SequentialActionMultiplicity (fun d (_ _ : Fin 1) ↦ m d) x y 0 0),
      (∑ t : Fin r, ∑ u : Fin (m t), ∑ α : Fin (Nf x y t),
        L x y p ⟨t, u, α⟩ * K x y ⟨t, u, α⟩ q) = if p = q then 1 else 0 := fun x y p q ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] using
      congrFun (congrFun (hLK x y) p) q
  simp only [Matrix.mul_apply, singleBlockRightCompose, singleBlockRightComposeInv,
    Fintype.sum_sigma, Fintype.sum_prod_type]
  calc ∑ e, ∑ l', ∑ f, ∑ μ, ∑ ν,
        (∑ l, L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * L a f ⟨0, i, l⟩ ⟨e, l', ν⟩) *
        (∑ l₂, K a f ⟨e, l', ν⟩ ⟨0, i', l₂⟩ * K b c ⟨f, l₂, μ⟩ ⟨0, j', k'⟩)
      = ∑ f, ∑ l, ∑ μ, ∑ l₂, L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * K b c ⟨f, l₂, μ⟩ ⟨0, j', k'⟩ *
          (∑ e, ∑ l', ∑ ν, L a f ⟨0, i, l⟩ ⟨e, l', ν⟩ * K a f ⟨e, l', ν⟩ ⟨0, i', l₂⟩) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [sum2_comm_dep]; refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [sum2_comm_dep]; refine (Finset.sum_congr rfl fun μ _ ↦ ?_).trans Finset.sum_comm
        have hre : ∀ e l' ν l l₂,
            L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * L a f ⟨0, i, l⟩ ⟨e, l', ν⟩ *
              (K a f ⟨e, l', ν⟩ ⟨0, i', l₂⟩ * K b c ⟨f, l₂, μ⟩ ⟨0, j', k'⟩) =
            L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * K b c ⟨f, l₂, μ⟩ ⟨0, j', k'⟩ *
              (L a f ⟨0, i, l⟩ ⟨e, l', ν⟩ * K a f ⟨e, l', ν⟩ ⟨0, i', l₂⟩) := fun _ _ _ _ _ ↦ by ring
        simp_rw [hre]
        rw [sum3_comm_dep]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [sum3_comm_dep]
    _ = (1 : Matrix (Fin (m a) × Fin (m b) × Fin (m c)) (Fin (m a) × Fin (m b) × Fin (m c)) ℂ)
          (i, j, k) (i', j', k') := by
        simp only [hLK', Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
        have hinner : ∀ (f : Fin r) (l : Fin (m f)) (μ : Fin (Nf b c f)),
            (∑ l₂ : Fin (m f), L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * K b c ⟨f, l₂, μ⟩ ⟨0, j', k'⟩ *
              if i = i' ∧ l = l₂ then 1 else 0) =
            L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ * K b c ⟨f, l, μ⟩ ⟨0, j', k'⟩ * if i = i' then 1 else 0 :=
          fun f l μ ↦ by
            rw [Finset.sum_eq_single l]
            · by_cases hi : i = i' <;> simp [hi]
            · intro l₂ _ hl₂; simp [Ne.symm hl₂]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp only [hinner, ← Finset.sum_mul, hLK' b c, Matrix.one_apply, Sigma.mk.inj_iff,
          heq_eq_eq, true_and, Prod.mk.injEq]
        by_cases hi : i = i'
        · subst hi; by_cases hj : j = j'
          · subst hj; by_cases hk : k = k' <;> simp [hk]
          · simp [hj]
        · simp [hi]

private def leftTreeDiag {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) {m : Fin r → ℕ}
    (X : SingleBlockBlockAlg m) (a b c : Fin r) :
    Matrix (SingleBlockLeftTree Nf m a b c) (SingleBlockLeftTree Nf m a b c) ℂ :=
  fun p q ↦ if he : p.1 = q.1 then
    if p.2.2 = he ▸ q.2.2 then X p.1 p.2.1 (he ▸ q.2.1) else 0 else 0

private def rightTreeDiag {r : ℕ} (Nf : Fin r → Fin r → Fin r → ℕ) {m : Fin r → ℕ}
    (X : SingleBlockBlockAlg m) (a b c : Fin r) :
    Matrix (SingleBlockRightTree Nf m a b c) (SingleBlockRightTree Nf m a b c) ℂ :=
  fun p q ↦ if he : p.1 = q.1 then
    if p.2.2 = he ▸ q.2.2 then X p.1 p.2.1 (he ▸ q.2.1) else 0 else 0

private theorem leftTreeDiag_mul_fBlock {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (F : FusionFSymbols Nf) (X : SingleBlockBlockAlg m) (a b c : Fin r) :
    leftTreeDiag Nf X a b c *ₘ singleBlockFBlock F a b c =
      singleBlockFBlock F a b c *ₘ rightTreeDiag Nf X a b c := by
  ext ⟨e₁, l₁, qL⟩ ⟨e₂, l₂, qR⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, leftTreeDiag, rightTreeDiag, singleBlockFBlock]
  rw [Finset.sum_eq_single e₁]
  · simp only [↓reduceDIte]
    rw [Finset.sum_eq_single e₁]
    · simp only [↓reduceDIte]
      by_cases he : e₁ = e₂
      · subst he; simp only [↓reduceDIte]
        rw [Finset.sum_eq_single l₂, Finset.sum_eq_single l₁,
          Finset.sum_eq_single qL, Finset.sum_eq_single qR]
        · simp [mul_comm]
        · intro q' _ hq'; simp [hq']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro q' _ hq'; simp [Ne.symm hq']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro l' _ hl'; simp [Ne.symm hl']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro l' _ hl'; simp [hl']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · simp [he]
    · intro e' _ he'; simp [Ne.symm he']
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro e' _ he'; simp [Ne.symm he']
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem singleBlockCoprodLeft_comp_eq {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (L : SingleBlockLSymbols Nf m) (K : SingleBlockLSymbolInv Nf m)
    (X : SingleBlockBlockAlg m) (a b c : Fin r) :
    singleBlockCoprodLeft L K (singleBlockCoprod L K X) a b c =
      (singleBlockLeftCompose L a b c *ₘ leftTreeDiag Nf X a b c) *ₘ
        singleBlockLeftComposeInv K a b c := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  have h1 : ∀ (e : Fin r) (l₂ : Fin (m e)) (q : FusionLeftMultiplicity Nf a b c e),
      (singleBlockLeftCompose L a b c *ₘ leftTreeDiag Nf X a b c) (i, j, k) ⟨e, l₂, q⟩ =
        ∑ l₁ : Fin (m e), singleBlockLeftCompose L a b c (i, j, k) ⟨e, l₁, q⟩ * X e l₁ l₂ := by
    intro e l₂ q
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single e]
    · simp only [Fintype.sum_prod_type, leftTreeDiag, ↓reduceDIte]
      refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [Finset.sum_eq_single q]
      · simp
      · intro q₁ _ hq₁; simp [hq₁]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro e₁ _ he₁; simp [leftTreeDiag, he₁]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hR : ((singleBlockLeftCompose L a b c *ₘ leftTreeDiag Nf X a b c) *ₘ
        singleBlockLeftComposeInv K a b c) (i, j, k) (i', j', k') =
      ∑ e, ∑ v, ∑ η, ∑ χ', ∑ l₁, ∑ l₂,
        singleBlockLeftCompose L a b c (i, j, k) ⟨e, l₁, ⟨v, η, χ'⟩⟩ * X e l₁ l₂ *
          singleBlockLeftComposeInv K a b c ⟨e, l₂, ⟨v, η, χ'⟩⟩ (i', j', k') := by
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Fintype.sum_prod_type, h1, Finset.sum_mul, Fintype.sum_sigma]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun χ' _ ↦ Finset.sum_comm
  rw [hR]
  have hfact : ∀ (v : Fin r) (η : Fin (Nf a b v)) (e : Fin r) (χ' : Fin (Nf v c e))
      (l₁ l₂ : Fin (m e)),
      (∑ n : Fin (m v), ∑ n' : Fin (m v),
        L a b ⟨0, i, j⟩ ⟨v, n, η⟩ *
          (L v c ⟨0, n, k⟩ ⟨e, l₁, χ'⟩ * X e l₁ l₂ * K v c ⟨e, l₂, χ'⟩ ⟨0, n', k'⟩) *
          K a b ⟨v, n', η⟩ ⟨0, i', j'⟩) =
      singleBlockLeftCompose L a b c (i, j, k) ⟨e, l₁, ⟨v, η, χ'⟩⟩ * X e l₁ l₂ *
        singleBlockLeftComposeInv K a b c ⟨e, l₂, ⟨v, η, χ'⟩⟩ (i', j', k') := by
    intro v η e χ' l₁ l₂
    simp only [singleBlockLeftCompose, singleBlockLeftComposeInv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun n' _ ↦ by ring
  simp only [singleBlockCoprodLeft, singleBlockCoprod_apply, Finset.mul_sum, Finset.sum_mul]
  refine Eq.trans ?_ (sum2_comm_dep _)
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
  rw [sum2_comm']; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [sum2_comm']; refine Finset.sum_congr rfl fun χ' _ ↦ ?_
  rw [sum2_comm']; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [sum2_comm']; exact Finset.sum_congr rfl fun l₂ _ ↦ hfact v η e χ' l₁ l₂

private theorem singleBlockCoprodRight_comp_eq {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (L : SingleBlockLSymbols Nf m) (K : SingleBlockLSymbolInv Nf m)
    (X : SingleBlockBlockAlg m) (a b c : Fin r) :
    singleBlockCoprodRight L K (singleBlockCoprod L K X) a b c =
      (singleBlockRightCompose L a b c *ₘ rightTreeDiag Nf X a b c) *ₘ
        singleBlockRightComposeInv K a b c := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  have h1 : ∀ (e : Fin r) (l₂ : Fin (m e)) (q : FusionRightMultiplicity Nf a b c e),
      (singleBlockRightCompose L a b c *ₘ rightTreeDiag Nf X a b c) (i, j, k) ⟨e, l₂, q⟩ =
        ∑ l₁ : Fin (m e), singleBlockRightCompose L a b c (i, j, k) ⟨e, l₁, q⟩ * X e l₁ l₂ := by
    intro e l₂ q
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single e]
    · simp only [Fintype.sum_prod_type, rightTreeDiag, ↓reduceDIte]
      refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
      rw [Finset.sum_eq_single q]
      · simp
      · intro q₁ _ hq₁; simp [hq₁]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro e₁ _ he₁; simp [rightTreeDiag, he₁]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hR : ((singleBlockRightCompose L a b c *ₘ rightTreeDiag Nf X a b c) *ₘ
        singleBlockRightComposeInv K a b c) (i, j, k) (i', j', k') =
      ∑ e, ∑ f, ∑ μ, ∑ ν, ∑ l₁, ∑ l₂,
        singleBlockRightCompose L a b c (i, j, k) ⟨e, l₁, ⟨f, μ, ν⟩⟩ * X e l₁ l₂ *
          singleBlockRightComposeInv K a b c ⟨e, l₂, ⟨f, μ, ν⟩⟩ (i', j', k') := by
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Fintype.sum_prod_type, h1, Finset.sum_mul, Fintype.sum_sigma]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_comm
  rw [hR]
  have hfact : ∀ (f : Fin r) (μ : Fin (Nf b c f)) (e : Fin r) (ν : Fin (Nf a f e))
      (l₁ l₂ : Fin (m e)),
      (∑ l : Fin (m f), ∑ l' : Fin (m f),
        L b c ⟨0, j, k⟩ ⟨f, l, μ⟩ *
          (L a f ⟨0, i, l⟩ ⟨e, l₁, ν⟩ * X e l₁ l₂ * K a f ⟨e, l₂, ν⟩ ⟨0, i', l'⟩) *
          K b c ⟨f, l', μ⟩ ⟨0, j', k'⟩) =
      singleBlockRightCompose L a b c (i, j, k) ⟨e, l₁, ⟨f, μ, ν⟩⟩ * X e l₁ l₂ *
        singleBlockRightComposeInv K a b c ⟨e, l₂, ⟨f, μ, ν⟩⟩ (i', j', k') := by
    intro f μ e ν l₁ l₂
    simp only [singleBlockRightCompose, singleBlockRightComposeInv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ by ring
  simp only [singleBlockCoprodRight, singleBlockCoprod_apply, Finset.mul_sum, Finset.sum_mul]
  refine Eq.trans ?_ (sum2_comm_dep _)
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [sum2_comm']; refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [sum2_comm']; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [sum2_comm']; refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [sum2_comm']; exact Finset.sum_congr rfl fun l₂ _ ↦ hfact f μ e ν l₁ l₂

/-- **Coassociativity of `Δ_L`:** `(Δ_L ⊗ id) ∘ Δ_L = (id ⊗ Δ_L) ∘ Δ_L` for every invertible `L`
solving `SingleBlockCoupledPentagon F`. -/
theorem singleBlockCoprod_coassoc {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hLK : ∀ a b, L a b * K a b = 1) (hKL : ∀ a b, K a b * L a b = 1)
    (hPent : SingleBlockCoupledPentagon F L) (X : SingleBlockBlockAlg m) :
    singleBlockCoprodLeft L K (singleBlockCoprod L K X) =
      singleBlockCoprodRight L K (singleBlockCoprod L K X) := by
  have hPentMat := (singleBlockCoupledPentagon_iff_leftCompose_mul_fBlock F L).mp hPent
  funext a b c
  rw [singleBlockCoprodLeft_comp_eq, singleBlockCoprodRight_comp_eq]
  let LC := singleBlockLeftCompose L a b c
  let LCI := singleBlockLeftComposeInv K a b c
  let RC := singleBlockRightCompose L a b c
  let RCI := singleBlockRightComposeInv K a b c
  let FB := singleBlockFBlock (m := m) F a b c
  let LD := leftTreeDiag Nf X a b c
  let RD := rightTreeDiag Nf X a b c
  have h1 : (LC *ₘ LD) *ₘ LCI *ₘ RC = RC *ₘ RD := by
    have hP : LC *ₘ FB = RC := hPentMat a b c
    have hLCI : LCI *ₘ LC = 1 := singleBlockLeftCompose_inv_mul hKL a b c
    have hComm : LD *ₘ FB = FB *ₘ RD := leftTreeDiag_mul_fBlock F X a b c
    calc (LC *ₘ LD) *ₘ LCI *ₘ RC
        = (LC *ₘ LD) *ₘ LCI *ₘ (LC *ₘ FB) := by rw [hP]
      _ = (LC *ₘ LD) *ₘ ((LCI *ₘ LC) *ₘ FB) := by simp only [Matrix.mul_assoc]
      _ = LC *ₘ (LD *ₘ FB) := by rw [hLCI, Matrix.one_mul, Matrix.mul_assoc]
      _ = (LC *ₘ FB) *ₘ RD := by rw [hComm, Matrix.mul_assoc]
      _ = RC *ₘ RD := by rw [hP]
  have hRCI : RC *ₘ RCI = 1 := singleBlockRightCompose_mul_inv hLK a b c
  calc (LC *ₘ LD) *ₘ LCI
      = (LC *ₘ LD) *ₘ LCI *ₘ (RC *ₘ RCI) := by rw [hRCI, Matrix.mul_one]
    _ = ((LC *ₘ LD) *ₘ LCI *ₘ RC) *ₘ RCI := by simp only [Matrix.mul_assoc]
    _ = (RC *ₘ RD) *ₘ RCI := by rw [h1]

/-- **Automatic left counit `(ε ⊗ id) ∘ Δ_L = id`:** for any fusion unit `e` (`m e = 1`) and
invertible `L` solving `SingleBlockCoupledPentagon F`, evaluating at `(e, e, c)` forces
`L^{e,c} = α_c • 1`, yielding `(ε ⊗ id) ∘ Δ_L = id` with no normalization assumptions on `F` or
`L`. -/
theorem singleBlockCoprod_counit_left {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {e : Fin r} (hunit : IsFusionUnit Nf e) (hme : m e = 1) (ie : Fin (m e))
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hLK : ∀ a b, L a b * K a b = 1) (hKL : ∀ a b, K a b * L a b = 1)
    (hPent : SingleBlockCoupledPentagon F L) (X : SingleBlockBlockAlg m)
    (c : Fin r) (k k' : Fin (m c)) :
    singleBlockCoprod L K X e c ⟨0, ie, k⟩ ⟨0, ie, k'⟩ = X c k k' := by
  have hie : ∀ x : Fin (m e), x = ie := fun x ↦ Fin.ext (by have := x.isLt; have := ie.isLt; omega)
  let μee : Fin (Nf e e e) := ⟨0, by rw [(hunit e e).1]; simp⟩
  let μec : Fin (Nf e c c) := ⟨0, by rw [(hunit c c).1]; simp⟩
  have hμu : ∀ (x v : Fin r) (μ : Fin (Nf e x v)), v = x := fun x v μ ↦ by
    by_contra hne
    have h0 : Nf e x v = 0 := by rw [(hunit x v).1]; simp [hne]
    have := μ.isLt; omega
  have hμ0 : ∀ (x : Fin r) (μ : Fin (Nf e x x)), μ = ⟨0, by rw [(hunit x x).1]; simp⟩ :=
    fun x μ ↦ Fin.ext (by
      have h1 : Nf e x x = 1 := by simp [(hunit x x).1]
      have := μ.isLt; omega)
  let EL : Matrix (Fin (m c)) (Fin (m c)) ℂ := fun p q ↦ L e c ⟨0, ie, p⟩ ⟨c, q, μec⟩
  let KL : Matrix (Fin (m c)) (Fin (m c)) ℂ := fun p q ↦ K e c ⟨c, p, μec⟩ ⟨0, ie, q⟩
  have hELKL : EL * KL = 1 := by
    ext p q
    have h := congrFun (congrFun (hLK e c) ⟨0, ie, p⟩) ⟨0, ie, q⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single c] at h
    · rw [Matrix.mul_apply, Matrix.one_apply]
      refine Eq.trans ?_ (by simpa [Sigma.mk.inj_iff, Prod.mk.injEq] using h)
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single μec]
      · intro μ _ hμ; exact (hμ (hμ0 c μ)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro v _ hv; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun μ _ ↦
        (hv (hμu c v μ)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hKLEL : KL * EL = 1 := by
    ext p q
    have h := congrFun (congrFun (hKL e c) ⟨c, p, μec⟩) ⟨c, q, μec⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fin.sum_univ_one,
      Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single ie] at h
    · rw [Matrix.mul_apply, Matrix.one_apply]
      simpa [KL, EL, Sigma.mk.inj_iff, Prod.mk.injEq] using h
    · intro x _ hx; exact (hx (hie x)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  let α : ℂ := L e e ⟨0, ie, ie⟩ ⟨e, ie, μee⟩ * F e e c c ⟨e, μee, μec⟩ ⟨c, μec, μec⟩
  have hSq : EL * EL = α • EL := by
    ext p q; have hP := hPent e e c c c ie ie p q μec μec
    rw [Finset.sum_eq_single e] at hP
    · rw [Finset.sum_eq_single ie] at hP
      · rw [Finset.sum_eq_single μee] at hP
        · rw [Finset.sum_eq_single μec] at hP
          · rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
            dsimp only [EL, α]; rw [← hP]; ring
          · intro χ' _ hχ'; exact (hχ' (hμ0 c χ')).elim
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro η _ hη; exact (hη (hμ0 e η)).elim
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro n _ hn; exact (hn (hie n)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro v _ hv; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun η _ ↦
        (hv (hμu e v η)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hEL : EL = α • 1 := by
    calc EL = KL * (EL * EL) := by rw [← Matrix.mul_assoc, hKLEL, Matrix.one_mul]
      _ = α • 1 := by rw [hSq, Matrix.mul_smul, hKLEL]
  have hcop : singleBlockCoprod L K X e c ⟨0, ie, k⟩ ⟨0, ie, k'⟩ = (EL * X c * KL) k k' := by
    rw [singleBlockCoprod_apply, Finset.sum_eq_single c]
    · rw [Finset.sum_eq_single μec]
      · rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
      · intro μ _ hμ; exact (hμ (hμ0 c μ)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro v _ hv; exact Finset.sum_eq_zero fun μ _ ↦ (hv (hμu c v μ)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hcop]
  have hconj : EL * X c * KL = X c := by
    calc EL * X c * KL = (α • (1 : Matrix _ _ ℂ)) * X c * KL := by rw [hEL]
      _ = X c * ((α • (1 : Matrix _ _ ℂ)) * KL) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
      _ = X c := by rw [← hEL, hELKL, Matrix.mul_one]
  exact congrFun (congrFun hconj k) k'

/-- **Automatic right counit `(id ⊗ ε) ∘ Δ_L = id`:** for any fusion unit `e` (`m e = 1`) and
invertible `L` solving `SingleBlockCoupledPentagon F`, evaluating at `(a, e, e)` forces
`L^{a,e} = β_a • 1`, yielding `(id ⊗ ε) ∘ Δ_L = id` with no normalization assumptions on `F` or
`L`. -/
theorem singleBlockCoprod_counit_right {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {e : Fin r} (hunit : IsFusionUnit Nf e) (hme : m e = 1) (ie : Fin (m e))
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m} {K : SingleBlockLSymbolInv Nf m}
    (hLK : ∀ a b, L a b * K a b = 1) (hKL : ∀ a b, K a b * L a b = 1)
    (hPent : SingleBlockCoupledPentagon F L) (X : SingleBlockBlockAlg m)
    (a : Fin r) (i i' : Fin (m a)) :
    singleBlockCoprod L K X a e ⟨0, i, ie⟩ ⟨0, i', ie⟩ = X a i i' := by
  have hie : ∀ x : Fin (m e), x = ie := fun x ↦ Fin.ext (by have := x.isLt; have := ie.isLt; omega)
  let μee : Fin (Nf e e e) := ⟨0, by rw [(hunit e e).2]; simp⟩
  let μae : Fin (Nf a e a) := ⟨0, by rw [(hunit a a).2]; simp⟩
  have hμu : ∀ (x v : Fin r) (μ : Fin (Nf x e v)), v = x := fun x v μ ↦ by
    by_contra hne
    have h0 : Nf x e v = 0 := by rw [(hunit x v).2]; simp [hne]
    have := μ.isLt; omega
  have hμ0 : ∀ (x : Fin r) (μ : Fin (Nf x e x)), μ = ⟨0, by rw [(hunit x x).2]; simp⟩ :=
    fun x μ ↦ Fin.ext (by
      have h1 : Nf x e x = 1 := by simp [(hunit x x).2]
      have := μ.isLt; omega)
  let ER : Matrix (Fin (m a)) (Fin (m a)) ℂ := fun p q ↦ L a e ⟨0, p, ie⟩ ⟨a, q, μae⟩
  let KR : Matrix (Fin (m a)) (Fin (m a)) ℂ := fun p q ↦ K a e ⟨a, p, μae⟩ ⟨0, q, ie⟩
  have hERKR : ER * KR = 1 := by
    ext p q
    have h := congrFun (congrFun (hLK a e) ⟨0, p, ie⟩) ⟨0, q, ie⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single a] at h
    · rw [Matrix.mul_apply, Matrix.one_apply]
      refine Eq.trans ?_ (by simpa [Sigma.mk.inj_iff, Prod.mk.injEq] using h)
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_eq_single μae]
      · intro μ _ hμ; exact (hμ (hμ0 a μ)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro v _ hv; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun μ _ ↦
        (hv (hμu a v μ)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hKRER : KR * ER = 1 := by
    ext p q
    have h := congrFun (congrFun (hKL a e) ⟨a, p, μae⟩) ⟨a, q, μae⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fin.sum_univ_one,
      Fintype.sum_prod_type] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine Eq.trans ?_ (by simpa [Sigma.mk.inj_iff, Prod.mk.injEq] using h)
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_eq_single ie]
    · intro x _ hx; exact (hx (hie x)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  let cF : ℂ := F a e e a ⟨a, μae, μae⟩ ⟨e, μee, μae⟩
  let cL : ℂ := L e e ⟨0, ie, ie⟩ ⟨e, ie, μee⟩
  have hcL_ne : cL ≠ 0 := by
    have h := congrFun (congrFun (hLK e e) ⟨0, ie, ie⟩) ⟨0, ie, ie⟩
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_sigma, Fintype.sum_prod_type] at h
    rw [Finset.sum_eq_single e] at h
    · rw [Finset.sum_eq_single ie] at h
      · rw [Finset.sum_eq_single μee] at h
        · exact left_ne_zero_of_mul_eq_one h
        · intro μ _ hμ; exact (hμ (hμ0 e μ)).elim
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx; exact (hx (hie x)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro v _ hv; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun μ _ ↦
        (hv (hμu e v μ)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hSq : cF • (ER * ER) = cL • ER := by
    ext p q; have hP := hPent a e e a e p ie ie q μee μae
    rw [Finset.sum_eq_single a] at hP
    · rw [Finset.sum_eq_single ie] at hP
      · have hL : (∑ n : Fin (m a), ∑ η : Fin (Nf a e a), ∑ χ' : Fin (Nf a e a),
              L a e ⟨0, p, ie⟩ ⟨a, n, η⟩ * L a e ⟨0, n, ie⟩ ⟨a, q, χ'⟩ *
                F a e e a ⟨a, η, χ'⟩ ⟨e, μee, μae⟩) =
            (cF • (ER * ER)) p q := by
          rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_eq_single μae]
          · rw [Finset.sum_eq_single μae]
            · dsimp only [ER, cF]; ring
            · intro χ' _ hχ'; exact (hχ' (hμ0 a χ')).elim
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro η _ hη; exact (hη (hμ0 a η)).elim
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        exact hL.symm.trans hP
      · intro x _ hx; exact (hx (hie x)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro v _ hv; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun η _ ↦
        (hv (hμu a v η)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hcFER : cF • ER = cL • 1 := by
    calc cF • ER = KR * (cF • (ER * ER)) := by
          rw [Matrix.mul_smul, ← Matrix.mul_assoc, hKRER, Matrix.one_mul]
      _ = cL • 1 := by rw [hSq, Matrix.mul_smul, hKRER]
  have hcF_ne : cF ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hcFER
    have h1 := congrFun (congrFun hcFER i) i; simp at h1; exact hcL_ne h1.symm
  have hER : ER = (cF⁻¹ * cL) • 1 := by
    calc ER = cF⁻¹ • (cF • ER) := by rw [smul_smul, inv_mul_cancel₀ hcF_ne, one_smul]
      _ = (cF⁻¹ * cL) • 1 := by rw [hcFER, smul_smul]
  have hcop : singleBlockCoprod L K X a e ⟨0, i, ie⟩ ⟨0, i', ie⟩ = (ER * X a * KR) i i' := by
    rw [singleBlockCoprod_apply, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single μae]
      · rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
      · intro μ _ hμ; exact (hμ (hμ0 a μ)).elim
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro v _ hv; exact Finset.sum_eq_zero fun μ _ ↦ (hv (hμu a v μ)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hcop]
  have hconj : ER * X a * KR = X a := by
    calc ER * X a * KR = ((cF⁻¹ * cL) • (1 : Matrix _ _ ℂ)) * X a * KR := by rw [hER]
      _ = X a * (((cF⁻¹ * cL) • (1 : Matrix _ _ ℂ)) * KR) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
      _ = X a := by rw [← hER, hERKR, Matrix.mul_one]
  exact congrFun (congrFun hconj i) i'

/-- Matrix factorization of `regaugeSingleBlockLSymbols G L`. -/
theorem regaugeSingleBlockLSymbols_eq_kron_mul_diag {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) (L : SingleBlockLSymbols Nf m)
    (a b : Fin r) :
    regaugeSingleBlockLSymbols G L a b =
      singleBlockSeqKron (fun c ↦ (G c).val) (fun c ↦ (G c).val) a b *ₘ
        L a b *ₘ singleBlockFusDiag Nf (fun c ↦ ((G c)⁻¹).val) a b := by
  ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  obtain rfl : z = 0 := Fin.eq_zero z
  simp only [regaugeSingleBlockLSymbols, Matrix.mul_apply, singleBlockSeqKron, singleBlockFusDiag,
    Fintype.sum_sigma, Fintype.sum_prod_type, Fin.sum_univ_one]
  rw [Finset.sum_eq_single c]
  · simp only [↓reduceDIte]
    have hμ : ∀ k' : Fin (m c),
        (∑ μ' : Fin (Nf a b c),
          (∑ i' : Fin (m a), ∑ j' : Fin (m b),
            (G a).val i i' * (G b).val j j' * L a b ⟨0, i', j'⟩ ⟨c, k', μ'⟩) *
            if μ' = μ then ((G c)⁻¹).val k' k else 0) =
        ∑ i' : Fin (m a), ∑ j' : Fin (m b),
          (G a).val i i' * (G b).val j j' * L a b ⟨0, i', j'⟩ ⟨c, k', μ⟩ *
            ((G c)⁻¹).val k' k := fun k' ↦ by
      rw [Finset.sum_eq_single μ]
      · simp only [↓reduceIte, Finset.sum_mul]
      · intro μ' _ hμ'; simp [hμ']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hμ]
    exact (sum2_comm' _).trans (Finset.sum_congr rfl fun k' _ ↦
      Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ by ring)
  · intro c₁ _ hc₁; simp [hc₁]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

end CoproductAlgebra

end MPSTensor.MPOSymmetry
