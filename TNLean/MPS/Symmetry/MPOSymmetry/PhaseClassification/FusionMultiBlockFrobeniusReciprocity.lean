/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockHaarCointegral

/-!
# Automatic multi-block Frobenius reciprocity and pairing-block invertibility

Establishes automatic multi-block Frobenius reciprocity (`M (dual b) x w = M b w x`), pairing-block
invertibility, and the canonical Gram/cointegral weight definitions on the entire coupled-pentagon
locus `MultiBlockCoupledPentagonLocus F` of any fusion ring — with no unitarity, positivity, or
Haar-cointegral assumption:

1. `multiBlockIntegral`, `multiBlockDualCast`, `multiBlockPairC`, `multiBlockPairB`,
   `canonicalMultiBlockInv`, `canonicalMultiBlockGram`, `canonicalMultiBlockCointegralWeight`,
   `canonicalMultiBlockGlobalDim`, and matrix-weighted partial/block traces
   `multiBlockMatPartialTraceRight`, `multiBlockMatTriplePartialTraceRight`,
   `multiBlockMatBlockTrace`.
2. `canonicalMultiBlockInv_eq` and `multiBlockExtCoprod_integral_apply`: rank-one factorization of
   `Δ^{ext}_{L,K}(Λ)` into `C_{a,x,t}` and `B_{a,x,t'}`.
3. `isTransposeDual_of_mem_multiBlockCoupledPentagonLocus`, `exists_multiBlockPairC_inv`, and
   `exists_multiBlockPairB_inv`: coassociativity of `Δ^{ext}_{L,K}(Λ)` combined with the positive
   NIM-rep eigenvector `d_a * v_w` forces full rank on every pairing block `C_{a,x,z}` and
   `B_{a,x,z}`, proving `M (dual b) x w = M b w x` and two-sided invertibility of both blocks.
4. `canonicalMultiBlockGram_dual`, `canonicalMultiBlockGram_mul_cointegralWeight`,
   `canonicalMultiBlockCointegralWeight_mul_gram`, `canonicalMultiBlockGram_det_ne_zero`, and
   `canonicalMultiBlockCointegralWeight_dual_transpose`: invertibility of the transposed pairing
   Gram matrix `(B_{c*,x,t} * C_{c*,x,t})ᵀ` across the entire coupled-pentagon locus.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`coupledpent`, lines 517–605);
Etingof–Nikshych–Ostrik 2005, Thm. 2.28.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section
open MPOTensor
open scoped BigOperators Matrix
namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

section MultiBlockPairingDefs
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}

/-- Central unit-channel integral `Λ` in `MultiBlockExtAlg M`, supported as `1` at `f = e`. -/
def multiBlockIntegral (e : Fin r) (M : Fin r → Fin s → Fin s → ℕ) : MultiBlockExtAlg M :=
  fun f _ ↦ if f = e then 1 else 0

/-- Index cast `Fin (M c x t) ≃ Fin (M (dual (dual c)) x t)` induced by `dual (dual c) = c`. -/
def multiBlockDualCast (hN : IsFusionRing Nf e dual) (c : Fin r) (x t : Fin s) :
    Fin (M c x t) ≃ Fin (M (dual (dual c)) x t) :=
  finCongr (congrArg (fun d ↦ M d x t) (hN.dual_dual c).symm)

/-- Left pairing block `C_{a,x,z}(i, j) = L^{a,a*}_{x,x}((z, i, j), (e, 0, μ_a))`. -/
def multiBlockPairC (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (L : MultiBlockLSymbols Nf M) (a : Fin r) (x z : Fin s) :
    Matrix (Fin (M a z x)) (Fin (M (dual a) x z)) ℂ :=
  fun i j ↦ L a (dual a) x x ⟨z, i, j⟩
    ⟨e, ⟨0, by rw [hMe]; simp⟩, ⟨0, by rw [hN.apply_unit]; simp⟩⟩

/-- Right pairing block `B_{a,x,z}(j, i) = K^{a,a*}_{x,x}((e, 0, μ_a), (z, i, j))`. -/
def multiBlockPairB (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (K : MultiBlockLSymbolInv Nf M) (a : Fin r) (x z : Fin s) :
    Matrix (Fin (M (dual a) x z)) (Fin (M a z x)) ℂ :=
  fun j i ↦ K a (dual a) x x
    ⟨e, ⟨0, by rw [hMe]; simp⟩, ⟨0, by rw [hN.apply_unit]; simp⟩⟩ ⟨z, i, j⟩

/-- Canonical total inverse map `L ↦ K` on `MultiBlockLSymbols Nf M`, agreeing with the unique
two-sided inverse whenever `IsInvertibleMultiBlockLSymbol L`. -/
def canonicalMultiBlockInv (L : MultiBlockLSymbols Nf M) : MultiBlockLSymbolInv Nf M :=
  fun a b x y ↦ if hcard : Fintype.card (FusionActionMultiplicity Nf M a b x y) =
      Fintype.card (SequentialActionMultiplicity M a b x y) then
    let eqv := Fintype.equivOfCardEq hcard
    fun p q ↦ (Matrix.of fun r₁ r₂ ↦ L a b x y r₁ (eqv.symm r₂))⁻¹ (eqv p) q
  else 0

/-- Transposed pairing Gram block `(B_{c*,x,t}(L) * C_{c*,x,t}(L))ᵀ` transported to
`Fin (M c x t)`. The transpose is essential for negative Frobenius–Schur indicators. -/
def canonicalMultiBlockGram (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (L : MultiBlockLSymbols Nf M) (c : Fin r) (x t : Fin s) :
    Matrix (Fin (M c x t)) (Fin (M c x t)) ℂ :=
  fun j₁ j₂ ↦ (multiBlockPairB hN hMe (canonicalMultiBlockInv L) (dual c) x t *ₘ
      multiBlockPairC hN hMe L (dual c) x t)
    (multiBlockDualCast hN c x t j₂) (multiBlockDualCast hN c x t j₁)

/-- Canonical `GL`-covariant unnormalized matrix cointegral weight
`\widetilde U_{c,x,t}(L) = ((B_{c*,x,t}(L) * C_{c*,x,t}(L))ᵀ)⁻¹`. -/
def canonicalMultiBlockCointegralWeight (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (L : MultiBlockLSymbols Nf M) : MultiBlockBlockAlg M :=
  fun c x t ↦ (canonicalMultiBlockGram hN hMe L c x t)⁻¹

/-- Canonical `GL`-invariant block global dimension
`λ_t(L) = ∑_{c, x} Tr(\widetilde U_{c,x,t}(L))`. -/
def canonicalMultiBlockGlobalDim (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (L : MultiBlockLSymbols Nf M) (t : Fin s) : ℂ :=
  ∑ c : Fin r, ∑ x : Fin s, (canonicalMultiBlockCointegralWeight hN hMe L c x t).trace

/-- Matrix-weighted right partial trace `P_R^U` from `MultiBlockExtPairAlg M` to
`MultiBlockExtAlg M`. -/
def multiBlockMatPartialTraceRight (U : MultiBlockBlockAlg M) (P : MultiBlockExtPairAlg M) :
    MultiBlockExtAlg M :=
  fun b t p q ↦ ∑ c, ∑ x, ∑ k₁ : Fin (M c x t), ∑ k₂ : Fin (M c x t),
    U c x t k₂ k₁ * P b c x ⟨p.1, ⟨t, p.2, k₁⟩⟩ ⟨q.1, ⟨t, q.2, k₂⟩⟩

/-- Matrix-weighted third-leg partial trace `P_R^{(3),U}` from `MultiBlockExtTripleAlg M` to
`MultiBlockExtPairAlg M`. -/
def multiBlockMatTriplePartialTraceRight (U : MultiBlockBlockAlg M)
    (T : MultiBlockExtTripleAlg M) : MultiBlockExtPairAlg M :=
  fun a b x p q ↦ ∑ c, ∑ w, ∑ k₁ : Fin (M c w x), ∑ k₂ : Fin (M c w x),
    U c w x k₂ k₁ * T a b c w ⟨p.1, ⟨p.2.1, x, p.2.2.1, p.2.2.2, k₁⟩⟩
      ⟨q.1, ⟨q.2.1, x, q.2.2.1, q.2.2.2, k₂⟩⟩

/-- Matrix-weighted block trace `λ_z^U(X) = ∑_{f,x} Tr(U_{f,x,z} X_{f,x;z,z})`. -/
def multiBlockMatBlockTrace (U : MultiBlockBlockAlg M) (z : Fin s)
    (X : MultiBlockExtAlg M) : ℂ :=
  ∑ f, ∑ x, ∑ l₁ : Fin (M f x z), ∑ l₂ : Fin (M f x z),
    U f x z l₂ l₁ * X f x ⟨z, l₁⟩ ⟨z, l₂⟩
end MultiBlockPairingDefs

section FrobeniusAndPairingInvertibility
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}

private theorem sum_single_fr {α : Type*} [Fintype α] (a : α) (f : α → ℂ)
    (h : ∀ b, b ≠ a → f b = 0) : (∑ b, f b) = f a :=
  Finset.sum_eq_single a (fun b _ hb ↦ h b hb) (by simp)

private theorem sum_pull_dep3_fr {κ α : Type*} {β γ : α → Type*}
    [Fintype κ] [Fintype α] [∀ a, Fintype (β a)] [∀ a, Fintype (γ a)]
    (f : κ → (a : α) → β a → γ a → ℂ) :
    (∑ k, ∑ a, ∑ b, ∑ c, f k a b c) = ∑ a, ∑ b, ∑ c, ∑ k, f k a b c :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))

private theorem finrank_sigma_pi_fr {α : Type*} [Fintype α] (k : α → ℕ)
    (W : α → Type*) [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
    [∀ a, FiniteDimensional ℂ (W a)] :
    Module.finrank ℂ ((p : (a : α) × Fin (k a)) → W p.1) =
      ∑ a, k a * Module.finrank ℂ (W a) := by
  rw [Module.finrank_pi_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact (Finset.sum_const (Module.finrank ℂ (W a))).trans (by simp)

/-- Whenever `L` has two-sided inverse `K`, `canonicalMultiBlockInv L = K`. -/
theorem canonicalMultiBlockInv_eq {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) :
    canonicalMultiBlockInv L = K := by
  have hInv : IsInvertibleMultiBlockLSymbol L :=
    fun a b x y ↦ ⟨K a b x y, hLK a b x y, hKL a b x y⟩
  funext a b x y
  have hcard : Fintype.card (FusionActionMultiplicity Nf M a b x y) =
      Fintype.card (SequentialActionMultiplicity M a b x y) := by
    simpa only [FusionActionMultiplicity, SequentialActionMultiplicity, Fintype.card_sigma,
      Fintype.card_prod, Fintype.card_fin] using
      card_multiBlockFusionAction_eq_seq_of_isInvertible hInv a b x y
  let eqv := Fintype.equivOfCardEq hcard
  let A : Matrix (SequentialActionMultiplicity M a b x y) _ ℂ :=
    Matrix.of fun r₁ r₂ ↦ L a b x y r₁ (eqv.symm r₂)
  let B : Matrix (SequentialActionMultiplicity M a b x y) _ ℂ :=
    fun r₁ r₂ ↦ K a b x y (eqv.symm r₁) r₂
  have hAinv : A⁻¹ = B := Matrix.inv_eq_right_inv
    ((Matrix.ext fun p q ↦ eqv.symm.sum_comp (fun u ↦ L a b x y p u * K a b x y u q) :
      A * B = L a b x y *ₘ K a b x y).trans (hLK a b x y))
  ext p q; simp only [canonicalMultiBlockInv, hcard, ↓reduceDIte]
  change A⁻¹ (eqv p) q = K a b x y p q; rw [hAinv]; simp [B]

/-- Explicit rank-one factorization of `multiBlockExtCoprod L K (multiBlockIntegral e M)`. -/
theorem multiBlockExtCoprod_integral_apply (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (L : MultiBlockLSymbols Nf M) (K : MultiBlockLSymbolInv Nf M)
    (a b : Fin r) (x z z' t t' : Fin s)
    (i : Fin (M a t z)) (j : Fin (M b x t))
    (i' : Fin (M a t' z')) (j' : Fin (M b x t')) :
    multiBlockExtCoprod L K (multiBlockIntegral e M) a b x
        ⟨z, ⟨t, i, j⟩⟩ ⟨z', ⟨t', i', j'⟩⟩ =
      if hbd : b = dual a then if hz : z = x then if hz' : z' = x then
        multiBlockPairC hN hMe L a x t (hz ▸ i) (hbd ▸ j) *
          multiBlockPairB hN hMe K a x t' (hbd ▸ j') (hz' ▸ i')
      else 0 else 0 else 0 := by
  have hie : ∀ (u : Fin s) (l : Fin (M e u u)), l = ⟨0, by rw [hMe]; simp⟩ := fun u l ↦
    Fin.ext (by have := l.isLt; have h1 : M e u u = 1 := (by simp [hMe]); omega)
  have hMe0 : ∀ (u v : Fin s), Fin (M e u v) → u = v := fun u v l ↦ by
    by_contra hne
    have h0 : M e u v = 0 := (by rw [hMe]; simp [hne]); have := l.isLt; omega
  rw [multiBlockExtCoprod_apply,
    sum_single_fr e _ fun f hf ↦ by simp [multiBlockIntegral, hf]]
  rcases eq_or_ne b (dual a) with rfl | hbd
  · simp only [↓reduceDIte]
    have hμ0 : ∀ μ : Fin (Nf a (dual a) e), μ = ⟨0, by rw [hN.apply_unit]; simp⟩ := fun μ ↦
      Fin.ext (by
        have := μ.isLt; have h1 : Nf a (dual a) e = 1 := (by simp [hN.apply_unit]); omega)
    rw [sum_single_fr (⟨0, by rw [hN.apply_unit]; simp⟩ : Fin (Nf a (dual a) e)) _
      fun μ hμ ↦ absurd (hμ0 μ) hμ]
    by_cases hz : z = x
    · subst z; simp only [↓reduceDIte]
      by_cases hz' : z' = x
      · subst z'; simp only [↓reduceDIte]
        rw [sum_single_fr (⟨0, by rw [hMe]; simp⟩ : Fin (M e x x)) _
              fun l hl ↦ absurd (hie x l) hl,
          sum_single_fr (⟨0, by rw [hMe]; simp⟩ : Fin (M e x x)) _
              fun l hl ↦ absurd (hie x l) hl]
        simp [multiBlockIntegral, multiBlockPairC, multiBlockPairB]
      · simp only [hz', ↓reduceDIte]
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun l₂ _ ↦
          absurd (hMe0 x z' l₂).symm hz'
    · simp only [hz, ↓reduceDIte]
      exact Finset.sum_eq_zero fun l₁ _ ↦ absurd (hMe0 x z l₁).symm hz
  · simp only [hbd, ↓reduceDIte]
    have h0 : Nf a b e = 0 := by rw [hN.apply_unit]; simp [hbd]
    exact Finset.sum_eq_zero fun μ _ ↦ absurd μ.isLt (by omega)

private theorem sum_pairB_mul_pairC (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1) (a : Fin r) (x : Fin s) :
    (∑ z : Fin s, ∑ i : Fin (M a z x), ∑ j : Fin (M (dual a) x z),
      multiBlockPairB hN hMe K a x z j i * multiBlockPairC hN hMe L a x z i j) = 1 := by
  simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
    multiBlockPairB, multiBlockPairC] using congrFun (congrFun (hKL a (dual a) x x)
      ⟨e, ⟨0, by rw [hMe]; simp⟩, ⟨0, by rw [hN.apply_unit]; simp⟩⟩)
      ⟨e, ⟨0, by rw [hMe]; simp⟩, ⟨0, by rw [hN.apply_unit]; simp⟩⟩

private theorem coassoc_integral_entry (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (a b d : Fin r) (x w₁ w₂ z₁ z₂ : Fin s)
    (i₁ : Fin (M a z₁ x)) (j₁ : Fin (M b w₁ z₁)) (k₁ : Fin (M (dual d) x w₁))
    (i₂ : Fin (M a z₂ x)) (j₂ : Fin (M b w₂ z₂)) (k₂ : Fin (M (dual d) x w₂)) :
    (∑ η' : Fin (Nf a b d),
      (∑ n, L a b w₁ x ⟨z₁, i₁, j₁⟩ ⟨d, n, η'⟩ * multiBlockPairC hN hMe L d x w₁ n k₁) *
      (∑ n', multiBlockPairB hN hMe K d x w₂ k₂ n' *
        K a b w₂ x ⟨d, n', η'⟩ ⟨z₂, i₂, j₂⟩)) =
    ∑ μ : Fin (Nf b (dual d) (dual a)), ∑ l : Fin (M (dual a) x z₁),
      ∑ l' : Fin (M (dual a) x z₂),
      multiBlockPairC hN hMe L a x z₁ i₁ l * multiBlockPairB hN hMe K a x z₂ l' i₂ *
        L b (dual d) x z₁ ⟨w₁, j₁, k₁⟩ ⟨dual a, l, μ⟩ *
        K b (dual d) x z₂ ⟨dual a, l', μ⟩ ⟨w₂, j₂, k₂⟩ := by
  calc _ = multiBlockExtCoprodLeft L K (multiBlockExtCoprod L K (multiBlockIntegral e M))
          a b (dual d) x ⟨x, z₁, w₁, i₁, j₁, k₁⟩ ⟨x, z₂, w₂, i₂, j₂, k₂⟩ := by
        rw [multiBlockExtCoprodLeft, sum_single_fr d _ fun v hv ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            rw [multiBlockExtCoprod_integral_apply hN hMe L K]
            simp [hN.dual_injective.eq_iff, Ne.symm hv]]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp only [↓reduceDIte]; ring
    _ = multiBlockExtCoprodRight L K (multiBlockExtCoprod L K (multiBlockIntegral e M))
          a b (dual d) x ⟨x, z₁, w₁, i₁, j₁, k₁⟩ ⟨x, z₂, w₂, i₂, j₂, k₂⟩ :=
        congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
          (multiBlockExtCoprod_coassoc hLK hKL hPent (multiBlockIntegral e M)) a) b)
          (dual d)) x) ⟨x, z₁, w₁, i₁, j₁, k₁⟩) ⟨x, z₂, w₂, i₂, j₂, k₂⟩
    _ = _ := by
        rw [multiBlockExtCoprodRight, sum_single_fr (dual a) _ fun f hf ↦
          Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
            Finset.sum_eq_zero fun _ _ ↦ by
              rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp [hf]]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp only [↓reduceDIte]; ring

private theorem rank_eq_of_le_mul_sum (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} (hInv : IsInvertibleMultiBlockLSymbol L)
    (rk : Fin r → Fin s → Fin s → ℕ) (hle : ∀ d w x, rk d w x ≤ M d w x)
    (hre : ∀ x, rk e x x = 1)
    (hineq : ∀ a b w x, ∑ d, Nf a b d * rk d w x ≤ ∑ z, rk a z x * M b w z) :
    ∀ b w x, rk b w x = M b w x := by
  have hsum_dc : ∀ b d, (∑ a, perronFrobeniusDim Nf a * (Nf a b d : ℝ)) =
      perronFrobeniusDim Nf b * perronFrobeniusDim Nf d := fun b d ↦ by
    have hch := (hN.isFusionCharacter_perronFrobeniusDim.2 d (dual b)).symm
    rw [hN.perronFrobeniusDim_dual] at hch
    calc ∑ a, perronFrobeniusDim Nf a * (Nf a b d : ℝ)
        = ∑ a, (Nf d (dual b) a : ℝ) * perronFrobeniusDim Nf a :=
          Finset.sum_congr rfl fun a _ ↦ by rw [hN.frobenius_right a b d, mul_comm]
      _ = perronFrobeniusDim Nf b * perronFrobeniusDim Nf d := by rw [hch]; ring
  have hEq : ∀ a b w x, ∑ d, Nf a b d * rk d w x = ∑ z, rk a z x * M b w z := fun a b w x ↦ by
    let wt : Fin r × Fin s → ℝ :=
      fun p ↦ perronFrobeniusDim Nf p.1 * multiBlockNimVec Nf M p.2
    let fL : Fin r × Fin s → ℝ := fun p ↦ wt p * ∑ d, (Nf p.1 b d : ℝ) * (rk d p.2 x : ℝ)
    let fR : Fin r × Fin s → ℝ := fun p ↦ wt p * ∑ z, (rk p.1 z x : ℝ) * (M b p.2 z : ℝ)
    have hwt_pos : ∀ p, 0 < wt p := fun p ↦
      mul_pos (hN.perronFrobeniusDim_pos p.1) (multiBlockNimVec_pos hN hMe p.2)
    have hsumL : (∑ p : Fin r × Fin s, fL p) = perronFrobeniusDim Nf b *
        ∑ d, ∑ w', perronFrobeniusDim Nf d * multiBlockNimVec Nf M w' * (rk d w' x : ℝ) := by
      rw [Fintype.sum_prod_type]; simp_rw [fL, wt, Finset.mul_sum]
      calc _ = ∑ d, ∑ w', (∑ a', perronFrobeniusDim Nf a' * (Nf a' b d : ℝ)) *
              multiBlockNimVec Nf M w' * (rk d w' x : ℝ) := by
            rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
              (Finset.sum_congr rfl fun _ _ ↦ by
                conv_rhs => rw [Finset.sum_mul, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        _ = _ := by
            simp_rw [hsum_dc]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsumR : (∑ p : Fin r × Fin s, fR p) = perronFrobeniusDim Nf b *
        ∑ a', ∑ z, perronFrobeniusDim Nf a' * multiBlockNimVec Nf M z * (rk a' z x : ℝ) := by
      rw [Fintype.sum_prod_type]; simp_rw [fR, wt, Finset.mul_sum]
      calc _ = ∑ a', ∑ z, perronFrobeniusDim Nf a' *
              (∑ w', (M b w' z : ℝ) * multiBlockNimVec Nf M w') * (rk a' z x : ℝ) := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
              (Finset.sum_congr rfl fun _ _ ↦ by
                conv_rhs => rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        _ = _ := by
            simp_rw [multiBlockNimVec_eigenvector hN hInv b]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpt := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun p _ ↦
      mul_le_mul_of_nonneg_left (by exact_mod_cast hineq p.1 b p.2 x) (hwt_pos p).le).mp
      (hsumL.trans hsumR.symm) (a, w) (Finset.mem_univ _)
    exact Nat.cast_injective (R := ℝ)
      (by simpa [Nat.cast_sum, Nat.cast_mul] using mul_left_cancel₀ (hwt_pos (a, w)).ne' hpt)
  intro b w x; have h := hEq e b w x
  rw [Finset.sum_eq_single b (fun d _ hd ↦ by simp [(hN.isFusionUnit b d).1, hd]) (by simp),
    hN.unit_left b, one_mul, Finset.sum_eq_single x (fun z _ hz ↦ by
      have h0 : M e z x = 0 := by simp [hMe, hz]
      have hle0 := hle e z x; rw [h0] at hle0; rw [Nat.le_zero.mp hle0, zero_mul]) (by simp),
    hre x, one_mul] at h
  exact h

private theorem coassoc_integral_right_cancel (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (a b d : Fin r) (x w w₂ z : Fin s)
    (i : Fin (M a z x)) (j : Fin (M b w z)) (k₀ : Fin (M (dual d) x w))
    (η : Fin (Nf a b d)) (n₀ : Fin (M d w₂ x)) (k₂ : Fin (M (dual d) x w₂)) :
    (∑ l : Fin (M (dual a) x z), multiBlockPairC hN hMe L a x z i l *
      ∑ z₂, ∑ i₂, ∑ j₂, ∑ μ : Fin (Nf b (dual d) (dual a)), ∑ l' : Fin (M (dual a) x z₂),
        multiBlockPairB hN hMe K a x z₂ l' i₂ *
          L b (dual d) x z ⟨w, j, k₀⟩ ⟨dual a, l, μ⟩ *
          K b (dual d) x z₂ ⟨dual a, l', μ⟩ ⟨w₂, j₂, k₂⟩ *
          L a b w₂ x ⟨z₂, i₂, j₂⟩ ⟨d, n₀, η⟩) =
    (∑ n, L a b w x ⟨z, i, j⟩ ⟨d, n, η⟩ * multiBlockPairC hN hMe L d x w n k₀) *
      multiBlockPairB hN hMe K d x w₂ k₂ n₀ := by
  let LC : Fin (Nf a b d) → ℂ :=
    fun η' ↦ ∑ n, L a b w x ⟨z, i, j⟩ ⟨d, n, η'⟩ * multiBlockPairC hN hMe L d x w n k₀
  have hKL' : ∀ η' n', (∑ z₂, ∑ i₂, ∑ j₂, K a b w₂ x ⟨d, n', η'⟩ ⟨z₂, i₂, j₂⟩ *
      L a b w₂ x ⟨z₂, i₂, j₂⟩ ⟨d, n₀, η⟩) = if n' = n₀ ∧ η' = η then 1 else 0 := fun η' n' ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] using
      congrFun (congrFun (hKL a b w₂ x) ⟨d, n', η'⟩) ⟨d, n₀, η⟩
  calc _ = ∑ z₂, ∑ i₂, ∑ j₂, (∑ μ, ∑ l, ∑ l',
          multiBlockPairC hN hMe L a x z i l * multiBlockPairB hN hMe K a x z₂ l' i₂ *
            L b (dual d) x z ⟨w, j, k₀⟩ ⟨dual a, l, μ⟩ *
            K b (dual d) x z₂ ⟨dual a, l', μ⟩ ⟨w₂, j₂, k₂⟩) *
          L a b w₂ x ⟨z₂, i₂, j₂⟩ ⟨d, n₀, η⟩ := by
        simp_rw [Finset.mul_sum]; rw [sum_pull_dep3_fr]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ ?_
        simp only [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ η', ∑ n', (LC η' * multiBlockPairB hN hMe K d x w₂ k₂ n') *
          (∑ z₂, ∑ i₂, ∑ j₂, K a b w₂ x ⟨d, n', η'⟩ ⟨z₂, i₂, j₂⟩ *
            L a b w₂ x ⟨z₂, i₂, j₂⟩ ⟨d, n₀, η⟩) := by
        simp_rw [← coassoc_integral_entry hN hMe hLK hKL hPent a b d x w w₂ z _ i j k₀]
        change ∑ z₂, ∑ i₂, ∑ j₂, (∑ η', LC η' * ∑ n', multiBlockPairB hN hMe K d x w₂ k₂ n' *
            K a b w₂ x ⟨d, n', η'⟩ ⟨z₂, i₂, j₂⟩) * L a b w₂ x ⟨z₂, i₂, j₂⟩ ⟨d, n₀, η⟩ = _
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [(sum_pull_dep3_fr _).symm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [Finset.sum_mul]
        rw [(sum_pull_dep3_fr _).symm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        simp_rw [hKL']
        rw [sum_single_fr η _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h],
          sum_single_fr n₀ _ fun _ h ↦ by simp [h]]; simp [LC]

private theorem coassoc_integral_left_cancel (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (a b d : Fin r) (x w z₂ : Fin s)
    (η : Fin (Nf a b d)) (n₀ : Fin (M d w x)) (k₁ k₂ : Fin (M (dual d) x w))
    (i₂ : Fin (M a z₂ x)) (j₂ : Fin (M b w z₂)) :
    multiBlockPairC hN hMe L d x w n₀ k₁ *
        (∑ n', multiBlockPairB hN hMe K d x w k₂ n' * K a b w x ⟨d, n', η⟩ ⟨z₂, i₂, j₂⟩) =
      ∑ z₁, ∑ i₁, ∑ j₁, K a b w x ⟨d, n₀, η⟩ ⟨z₁, i₁, j₁⟩ *
        ∑ μ : Fin (Nf b (dual d) (dual a)), ∑ l : Fin (M (dual a) x z₁),
          ∑ l' : Fin (M (dual a) x z₂),
          multiBlockPairC hN hMe L a x z₁ i₁ l * multiBlockPairB hN hMe K a x z₂ l' i₂ *
            L b (dual d) x z₁ ⟨w, j₁, k₁⟩ ⟨dual a, l, μ⟩ *
            K b (dual d) x z₂ ⟨dual a, l', μ⟩ ⟨w, j₂, k₂⟩ := by
  let BK : Fin (Nf a b d) → ℂ :=
    fun η' ↦ ∑ n', multiBlockPairB hN hMe K d x w k₂ n' * K a b w x ⟨d, n', η'⟩ ⟨z₂, i₂, j₂⟩
  have hKL' : ∀ η' n, (∑ z₁, ∑ i₁, ∑ j₁, K a b w x ⟨d, n₀, η⟩ ⟨z₁, i₁, j₁⟩ *
      L a b w x ⟨z₁, i₁, j₁⟩ ⟨d, n, η'⟩) = if n₀ = n ∧ η = η' then 1 else 0 := fun η' n ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] using
      congrFun (congrFun (hKL a b w x) ⟨d, n₀, η⟩) ⟨d, n, η'⟩
  calc _ = ∑ η', ∑ n, (multiBlockPairC hN hMe L d x w n k₁ * BK η') *
          (∑ z₁, ∑ i₁, ∑ j₁, K a b w x ⟨d, n₀, η⟩ ⟨z₁, i₁, j₁⟩ *
            L a b w x ⟨z₁, i₁, j₁⟩ ⟨d, n, η'⟩) := by
        simp_rw [hKL']
        conv_rhs =>
          rw [sum_single_fr η _ fun _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm],
            sum_single_fr n₀ _ fun _ h ↦ by simp [h.symm]]
        simp [BK]
    _ = ∑ z₁, ∑ i₁, ∑ j₁, K a b w x ⟨d, n₀, η⟩ ⟨z₁, i₁, j₁⟩ *
          (∑ η', (∑ n, L a b w x ⟨z₁, i₁, j₁⟩ ⟨d, n, η'⟩ *
            multiBlockPairC hN hMe L d x w n k₁) * BK η') := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_congr rfl fun _ _ ↦ sum_pull_dep3_fr _, sum_pull_dep3_fr]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by
        simp_rw [BK, coassoc_integral_entry hN hMe hLK hKL hPent a b d x w w _ z₂ _ _ k₁ i₂ j₂ k₂]

private theorem pairC_rank_eq (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) :
    ∀ b w x, Module.finrank ℂ (LinearMap.range (Matrix.toLin' (multiBlockPairC hN hMe L b x w))) =
      M b w x := by
  let W : ∀ d w x, Submodule ℂ (Fin (M d w x) → ℂ) :=
    fun d w x ↦ LinearMap.range (Matrix.toLin' (multiBlockPairC hN hMe L d x w))
  refine rank_eq_of_le_mul_sum hN hMe (fun a b u v ↦ ⟨K a b u v, hLK a b u v, hKL a b u v⟩)
    (fun d w x ↦ Module.finrank ℂ (W d w x))
    (fun d w x ↦ by simpa [Module.finrank_pi] using Submodule.finrank_le (W d w x)) (fun x ↦ ?_)
    fun a b w x ↦ ?_
  · have hCne : multiBlockPairC hN hMe L e x x ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have h1 : (∑ z, ∑ i : Fin (M e z x), ∑ j : Fin (M (dual e) x z),
          multiBlockPairB hN hMe K e x z j i * multiBlockPairC hN hMe L e x z i j) = 0 := by
        rw [sum_single_fr x _ fun z hz ↦ Finset.sum_eq_zero fun i _ ↦ by
          have : M e z x = 0 := (by simp [hMe, hz]); exact absurd i.isLt (by omega)]; simp [h0]
      exact h1.symm.trans (sum_pairB_mul_pairC hN hMe hKL e x)
    have hneW : W e x x ≠ ⊥ := fun hbot ↦ hCne (Matrix.ext fun i j ↦ by
      have hmem : multiBlockPairC hN hMe L e x x *ᵥ Pi.single j (1 : ℂ) ∈ W e x x :=
        ⟨Pi.single j 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hmem i)
    have hpos : 0 < Module.finrank ℂ (W e x x) :=
      Nat.pos_of_ne_zero fun h0 ↦ hneW (Submodule.finrank_eq_zero.mp h0)
    have hle : Module.finrank ℂ (W e x x) ≤ 1 := by
      simpa [Module.finrank_pi, hMe] using Submodule.finrank_le (W e x x)
    omega
  · let ιDom : ((p : (d : Fin r) × Fin (Nf a b d)) → W p.1 w x) →ₗ[ℂ]
        (FusionActionMultiplicity Nf M a b w x → ℂ) :=
      { toFun := fun f q ↦ (f ⟨q.1, q.2.2⟩).val q.2.1
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let ιCod : ((q : (z : Fin s) × Fin (M b w z)) → W a q.1 x) →ₗ[ℂ]
        (SequentialActionMultiplicity M a b w x → ℂ) :=
      { toFun := fun g p ↦ (g ⟨p.1, p.2.2⟩).val p.2.1
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hDomInj : Function.Injective ((Matrix.toLin' (L a b w x)).comp ιDom) := fun _ _ h ↦ by
      have h1 := congrArg (Matrix.toLin' (K a b w x)) h
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
        Matrix.mulVec_mulVec, hKL a b w x, Matrix.one_mulVec] at h1
      exact funext fun ⟨d, η⟩ ↦ Subtype.ext <| funext fun n ↦ congrFun h1 ⟨d, n, η⟩
    have hle : LinearMap.range ((Matrix.toLin' (L a b w x)).comp ιDom) ≤ LinearMap.range ιCod := by
      rintro _ ⟨f, rfl⟩
      refine ⟨fun ⟨z, j⟩ ↦ ⟨fun i ↦ (Matrix.toLin' (L a b w x) (ιDom f)) ⟨z, i, j⟩, ?_⟩, rfl⟩
      have heq : (fun i ↦ (Matrix.toLin' (L a b w x) (ιDom f)) ⟨z, i, j⟩) =
          ∑ d, ∑ η, fun i ↦ ∑ n, L a b w x ⟨z, i, j⟩ ⟨d, n, η⟩ * (f ⟨d, η⟩).val n := by
        ext i; simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                          Fintype.sum_sigma,
          Fintype.sum_prod_type, Finset.sum_apply, ιDom, LinearMap.coe_mk, AddHom.coe_mk]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [heq]; refine Submodule.sum_mem _ fun d _ ↦ Submodule.sum_mem _ fun η _ ↦ ?_
      obtain ⟨v, hv⟩ := (f ⟨d, η⟩).property
      have hvec : (fun i ↦ ∑ n, L a b w x ⟨z, i, j⟩ ⟨d, n, η⟩ * (f ⟨d, η⟩).val n) =
          ∑ k₀ : Fin (M (dual d) x w), v k₀ • (fun i ↦
            ∑ n, L a b w x ⟨z, i, j⟩ ⟨d, n, η⟩ * multiBlockPairC hN hMe L d x w n k₀) := by
        ext i; rw [← hv]; simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec,
                                     dotProduct,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hvec]; refine Submodule.sum_mem _ fun k₀ _ ↦ Submodule.smul_mem _ _ ?_
      refine ⟨fun l ↦ ∑ w₂, ∑ n₀ : Fin (M d w₂ x), ∑ k₂ : Fin (M (dual d) x w₂),
          multiBlockPairC hN hMe L d x w₂ n₀ k₂ *
            ∑ z₂, ∑ i₂, ∑ j₂, ∑ μ : Fin (Nf b (dual d) (dual a)), ∑ l' : Fin (M (dual a) x z₂),
              multiBlockPairB hN hMe K a x z₂ l' i₂ *
                L b (dual d) x z ⟨w, j, k₀⟩ ⟨dual a, l, μ⟩ *
                K b (dual d) x z₂ ⟨dual a, l', μ⟩ ⟨w₂, j₂, k₂⟩ *
                L a b w₂ x ⟨z₂, i₂, j₂⟩ ⟨d, n₀, η⟩,
        funext fun i ↦ ?_⟩
      simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      calc _ = ∑ w₂, ∑ n₀, ∑ k₂, multiBlockPairC hN hMe L d x w₂ n₀ k₂ *
              (∑ l, multiBlockPairC hN hMe L a x z i l *
                ∑ z₂, ∑ i₂, ∑ j₂, ∑ μ, ∑ l', multiBlockPairB hN hMe K a x z₂ l' i₂ *
                  L b (dual d) x z ⟨w, j, k₀⟩ ⟨dual a, l, μ⟩ *
                  K b (dual d) x z₂ ⟨dual a, l', μ⟩ ⟨w₂, j₂, k₂⟩ *
                  L a b w₂ x ⟨z₂, i₂, j₂⟩ ⟨d, n₀, η⟩) := by
            conv_lhs =>
              arg 2; ext l; rw [Finset.mul_sum]
              arg 2; ext w₂; rw [Finset.mul_sum]
              arg 2; ext n₀; rw [Finset.mul_sum]
            rw [sum_pull_dep3_fr]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
        _ = (∑ n, L a b w x ⟨z, i, j⟩ ⟨d, n, η⟩ * multiBlockPairC hN hMe L d x w n k₀) *
              (∑ w₂, ∑ n₀, ∑ k₂, multiBlockPairB hN hMe K d x w₂ k₂ n₀ *
                multiBlockPairC hN hMe L d x w₂ n₀ k₂) := by
            simp_rw [coassoc_integral_right_cancel hN hMe hLK hKL hPent a b d x w _ z i j k₀ η]
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [sum_pairB_mul_pairC hN hMe hKL d x, mul_one]
    have h1 := finrank_sigma_pi_fr (fun d ↦ Nf a b d) (fun d ↦ W d w x)
    have h2 : Module.finrank ℂ ((q : (z : Fin s) × Fin (M b w z)) → W a q.1 x) =
        ∑ z, Module.finrank ℂ (W a z x) * M b w z := by
      rw [finrank_sigma_pi_fr (fun z ↦ M b w z) (fun z ↦ W a z x)]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [← h1, ← h2]
    exact (LinearMap.finrank_range_of_inj hDomInj).symm.le.trans
      ((Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le ιCod))

/-- **Automatic multi-block Frobenius reciprocity:** every invertible solution `L` of
`MultiBlockCoupledPentagon F` on a fusion ring with `M e x y = δ_{x,y}` enforces transpose duality
`M (dual b) x w = M b w x` without assuming unitarity, positivity, or indecomposability. -/
theorem isTransposeDual_of_mem_multiBlockCoupledPentagonLocus (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (b : Fin r) (x w : Fin s) :
    M (dual b) x w = M b w x := by
  choose K hLK hKL using hL.1
  have hle : ∀ c u v, M c v u ≤ M (dual c) u v := fun c u v ↦ by
    rw [← pairC_rank_eq hN hMe hLK hKL hL.2 c v u]
    simpa [Module.finrank_pi] using
      LinearMap.finrank_range_le (Matrix.toLin' (multiBlockPairC hN hMe L c u v))
  exact le_antisymm (by simpa [hN.dual_dual] using hle (dual b) w x) (hle b x w)

/-- **Automatic invertibility of every left pairing block `C_{a,x,z}`** for every
`L ∈ MultiBlockCoupledPentagonLocus F`. -/
theorem exists_multiBlockPairC_inv (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (a : Fin r) (x z : Fin s) :
    ∃ Ci : Matrix (Fin (M (dual a) x z)) (Fin (M a z x)) ℂ,
      multiBlockPairC hN hMe L a x z *ₘ Ci = 1 ∧ Ci *ₘ multiBlockPairC hN hMe L a x z = 1 := by
  choose K hLK hKL using hL.1
  have hsurj : Function.Surjective (Matrix.toLin' (multiBlockPairC hN hMe L a x z)) :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
      (by simpa [Module.finrank_pi] using pairC_rank_eq hN hMe hLK hKL hL.2 a z x))
  let eC := LinearEquiv.ofBijective (Matrix.toLin' (multiBlockPairC hN hMe L a x z))
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [isTransposeDual_of_mem_multiBlockCoupledPentagonLocus hN hMe hL a x z])).mpr hsurj,
      hsurj⟩
  exact ⟨LinearMap.toMatrix' eC.symm.toLinearMap,
    Matrix.toLin'.injective (by simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul,
                                           Matrix.mulVecLin_one,
                                  LinearMap.mulVecLin_toMatrix']
                                exact LinearMap.ext eC.apply_symm_apply),
    Matrix.toLin'.injective (by simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul,
                                           Matrix.mulVecLin_one,
                                  LinearMap.mulVecLin_toMatrix']
                                exact LinearMap.ext eC.symm_apply_apply)⟩

/-- **Automatic invertibility of every right pairing block `B_{a,x,z}`** for every
`L ∈ MultiBlockCoupledPentagonLocus F` with two-sided inverse `K`. -/
theorem exists_multiBlockPairB_inv (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (a : Fin r) (x z : Fin s) :
    ∃ Bi : Matrix (Fin (M a z x)) (Fin (M (dual a) x z)) ℂ,
      multiBlockPairB hN hMe K a x z *ₘ Bi = 1 ∧ Bi *ₘ multiBlockPairB hN hMe K a x z = 1 := by
  have hL : L ∈ MultiBlockCoupledPentagonLocus F :=
    ⟨fun c d u v ↦ ⟨K c d u v, hLK c d u v, hKL c d u v⟩, hPent⟩
  let Wk : ∀ d w x, Submodule ℂ (Fin (M d w x) → ℂ) :=
    fun d w x ↦ LinearMap.ker (Matrix.toLin' (multiBlockPairB hN hMe K d x w))
  have hker_le : ∀ d w x, Module.finrank ℂ (Wk d w x) ≤ M d w x := fun d w x ↦ by
    simpa [Module.finrank_pi] using Submodule.finrank_le (Wk d w x)
  have hker_zero : ∀ b w x, Module.finrank ℂ (Wk b w x) = 0 := by
    have hsub : ∀ b w x, M b w x - Module.finrank ℂ (Wk b w x) = M b w x :=
      rank_eq_of_le_mul_sum hN hMe hL.1 (fun d w x ↦ M d w x - Module.finrank ℂ (Wk d w x))
        (fun d w x ↦ Nat.sub_le _ _) (fun x ↦ ?_) fun a b w x ↦ ?_
    · intro b w x; have h := hsub b w x; have := hker_le b w x; omega
    · have hbot : Wk e x x = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv ↦ funext fun i ↦ by
        have hBne : ∃ j : Fin (M (dual e) x x), multiBlockPairB hN hMe K e x x j i ≠ 0 := by
          by_contra hall; push Not at hall
          have h0 : (∑ z, ∑ i' : Fin (M e z x), ∑ j : Fin (M (dual e) x z),
              multiBlockPairB hN hMe K e x z j i' * multiBlockPairC hN hMe L e x z i' j) = 0 := by
            rw [sum_single_fr x _ fun z hz ↦ Finset.sum_eq_zero fun i' _ ↦ by
              have : M e z x = 0 := (by simp [hMe, hz]); exact absurd i'.isLt (by omega)]
            refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
            have hii' : i' = i := Fin.ext (by
              have := i.isLt; have := i'.isLt; have h1 : M e x x = 1 := (by simp [hMe]); omega)
            rw [hii', hall j, zero_mul]
          exact zero_ne_one (h0.symm.trans (sum_pairB_mul_pairC hN hMe hKL e x))
        obtain ⟨j, hBne⟩ := hBne
        have h0 := congrFun (LinearMap.mem_ker.mp hv) j
        simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                   Pi.zero_apply] at h0
        rw [sum_single_fr i _ fun i' hi' ↦ absurd (Fin.ext (by
          have := i.isLt; have := i'.isLt; have h1 : M e x x = 1 := (by simp [hMe]); omega)) hi']
          at h0
        exact (mul_eq_zero.mp h0).resolve_left hBne
      rw [hbot, finrank_bot]; simp [hMe]
    · let ιDom : ((q : (z : Fin s) × Fin (M b w z)) → Wk a q.1 x) →ₗ[ℂ]
          (SequentialActionMultiplicity M a b w x → ℂ) :=
        { toFun := fun f p ↦ (f ⟨p.1, p.2.2⟩).val p.2.1
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let ιCod : ((p : (d : Fin r) × Fin (Nf a b d)) → Wk p.1 w x) →ₗ[ℂ]
          (FusionActionMultiplicity Nf M a b w x → ℂ) :=
        { toFun := fun g q ↦ (g ⟨q.1, q.2.2⟩).val q.2.1
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hDomInj : Function.Injective ((Matrix.toLin' (K a b w x)).comp ιDom) := fun _ _ h ↦ by
        have h1 := congrArg (Matrix.toLin' (L a b w x)) h
        simp only [LinearMap.comp_apply, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
          Matrix.mulVec_mulVec, hLK a b w x, Matrix.one_mulVec] at h1
        exact funext fun ⟨z, j⟩ ↦ Subtype.ext <| funext fun i ↦ congrFun h1 ⟨z, i, j⟩
      have hle : LinearMap.range ((Matrix.toLin' (K a b w x)).comp ιDom) ≤
          LinearMap.range ιCod := by
        rintro _ ⟨f, rfl⟩
        refine ⟨fun ⟨d, η⟩ ↦ ⟨fun n' ↦ (Matrix.toLin' (K a b w x) (ιDom f)) ⟨d, n', η⟩, ?_⟩, rfl⟩
        rw [LinearMap.mem_ker]; ext k₂
        simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                   Pi.zero_apply,
          Fintype.sum_sigma, Fintype.sum_prod_type, ιDom, LinearMap.coe_mk, AddHom.coe_mk]
        rcases Nat.eq_zero_or_pos (M d w x) with h0 | hpos
        · exact Finset.sum_eq_zero fun n' _ ↦ absurd n'.isLt (by omega)
        · let n₀ : Fin (M d w x) := ⟨0, hpos⟩
          obtain ⟨Ci, hCCi, _⟩ := exists_multiBlockPairC_inv hN hMe hL d x w
          have hC1 : (∑ k₁, Ci k₁ n₀ * multiBlockPairC hN hMe L d x w n₀ k₁) = 1 := by
            simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using
              congrFun (congrFun hCCi n₀) n₀
          have hstep : ∀ z₂ j₂, (∑ i₂, (f ⟨z₂, j₂⟩).val i₂ *
              ∑ n', multiBlockPairB hN hMe K d x w k₂ n' * K a b w x ⟨d, n', η⟩ ⟨z₂, i₂, j₂⟩) =
              0 := fun z₂ j₂ ↦ by
            calc _ = ∑ k₁, Ci k₁ n₀ * ∑ i₂, (f ⟨z₂, j₂⟩).val i₂ *
                  (multiBlockPairC hN hMe L d x w n₀ k₁ *
                    ∑ n', multiBlockPairB hN hMe K d x w k₂ n' *
                      K a b w x ⟨d, n', η⟩ ⟨z₂, i₂, j₂⟩) := by
                  have hfac : ∀ k₁, (∑ i₂, (f ⟨z₂, j₂⟩).val i₂ *
                      (multiBlockPairC hN hMe L d x w n₀ k₁ *
                        ∑ n', multiBlockPairB hN hMe K d x w k₂ n' *
                          K a b w x ⟨d, n', η⟩ ⟨z₂, i₂, j₂⟩)) =
                      multiBlockPairC hN hMe L d x w n₀ k₁ * ∑ i₂, (f ⟨z₂, j₂⟩).val i₂ *
                        ∑ n', multiBlockPairB hN hMe K d x w k₂ n' *
                          K a b w x ⟨d, n', η⟩ ⟨z₂, i₂, j₂⟩ := fun k₁ ↦ by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
                  simp_rw [hfac, ← mul_assoc, ← Finset.sum_mul, hC1, one_mul]
              _ = 0 := by
                  simp_rw [coassoc_integral_left_cancel hN hMe hLK hKL hPent a b d x w z₂ η n₀ _
                    k₂ _ j₂]
                  refine Finset.sum_eq_zero fun k₁ _ ↦ mul_eq_zero_of_right _ ?_
                  simp_rw [Finset.mul_sum]
                  rw [sum_pull_dep3_fr]; refine Finset.sum_eq_zero fun z₁ _ ↦
                    Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun j₁ _ ↦ ?_
                  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun μ _ ↦ ?_
                  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l _ ↦ ?_
                  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun l' _ ↦ ?_
                  have hker := congrFun (LinearMap.mem_ker.mp (f ⟨z₂, j₂⟩).property) l'
                  simp only [Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVec,
                             dotProduct, Pi.zero_apply] at hker
                  calc _ = (K a b w x ⟨d, n₀, η⟩ ⟨z₁, i₁, j₁⟩ *
                        multiBlockPairC hN hMe L a x z₁ i₁ l *
                        L b (dual d) x z₁ ⟨w, j₁, k₁⟩ ⟨dual a, l, μ⟩ *
                        K b (dual d) x z₂ ⟨dual a, l', μ⟩ ⟨w, j₂, k₂⟩) *
                        ∑ i₂, multiBlockPairB hN hMe K a x z₂ l' i₂ * (f ⟨z₂, j₂⟩).val i₂ := by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
                    _ = 0 := by rw [hker, mul_zero]
          calc _ = ∑ z₂, ∑ j₂, ∑ i₂, (f ⟨z₂, j₂⟩).val i₂ *
                ∑ n', multiBlockPairB hN hMe K d x w k₂ n' *
                  K a b w x ⟨d, n', η⟩ ⟨z₂, i₂, j₂⟩ := by
                simp_rw [Finset.mul_sum]; rw [sum_pull_dep3_fr]
                refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = 0 := Finset.sum_eq_zero fun z₂ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ hstep z₂ j₂
      have hk_ineq : ∑ z, Module.finrank ℂ (Wk a z x) * M b w z ≤
          ∑ d, Nf a b d * Module.finrank ℂ (Wk d w x) := by
        have h1 : Module.finrank ℂ ((q : (z : Fin s) × Fin (M b w z)) → Wk a q.1 x) =
            ∑ z, Module.finrank ℂ (Wk a z x) * M b w z := by
          rw [finrank_sigma_pi_fr (fun z ↦ M b w z) (fun z ↦ Wk a z x)]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [← h1, ← finrank_sigma_pi_fr (fun d ↦ Nf a b d) (fun d ↦ Wk d w x)]
        exact (LinearMap.finrank_range_of_inj hDomInj).symm.le.trans
          ((Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le ιCod))
      have hcard : ∑ d, Nf a b d * M d w x = ∑ z, M a z x * M b w z :=
        (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans
          (card_multiBlockFusionAction_eq_seq_of_isInvertible hL.1 a b w x)
      have hLsum : ∑ d, Nf a b d * (M d w x - Module.finrank ℂ (Wk d w x)) +
          ∑ d, Nf a b d * Module.finrank ℂ (Wk d w x) = ∑ d, Nf a b d * M d w x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun d _ ↦ by
          rw [← Nat.mul_add, Nat.sub_add_cancel (hker_le d w x)]
      have hRsum : ∑ z, (M a z x - Module.finrank ℂ (Wk a z x)) * M b w z +
          ∑ z, Module.finrank ℂ (Wk a z x) * M b w z = ∑ z, M a z x * M b w z := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ ↦ by
          rw [← Nat.add_mul, Nat.sub_add_cancel (hker_le a z x)]
      omega
  have hinj : Function.Injective (Matrix.toLin' (multiBlockPairB hN hMe K a x z)) :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (hker_zero a z x))
  let eB := LinearEquiv.ofBijective (Matrix.toLin' (multiBlockPairB hN hMe K a x z))
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [(isTransposeDual_of_mem_multiBlockCoupledPentagonLocus hN hMe hL a x z).symm])).mp hinj⟩
  exact ⟨LinearMap.toMatrix' eB.symm.toLinearMap,
    Matrix.toLin'.injective (by simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul,
                                           Matrix.mulVecLin_one,
                                  LinearMap.mulVecLin_toMatrix']
                                exact LinearMap.ext eB.apply_symm_apply),
    Matrix.toLin'.injective (by simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul,
                                           Matrix.mulVecLin_one,
                                  LinearMap.mulVecLin_toMatrix']
                                exact LinearMap.ext eB.symm_apply_apply)⟩

/-- Evaluation of `canonicalMultiBlockGram` at `dual a` eliminates `multiBlockDualCast`. -/
theorem canonicalMultiBlockGram_dual (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (L : MultiBlockLSymbols Nf M) (a : Fin r) (x t : Fin s) :
    canonicalMultiBlockGram hN hMe L (dual a) x t =
      (multiBlockPairB hN hMe (canonicalMultiBlockInv L) a x t *ₘ
        multiBlockPairC hN hMe L a x t)ᵀ := by
  ext j₁ j₂; simp only [canonicalMultiBlockGram, Matrix.transpose_apply, Matrix.mul_apply]
  have haux : ∀ (a' : Fin r) (ha : a' = a) (j₁' j₂' : Fin (M (dual a') x t)),
      (∑ i : Fin (M a' t x),
        multiBlockPairB hN hMe (canonicalMultiBlockInv L) a' x t j₂' i *
          multiBlockPairC hN hMe L a' x t i j₁') =
      ∑ i : Fin (M a t x),
        multiBlockPairB hN hMe (canonicalMultiBlockInv L) a x t
          (finCongr (congrArg (fun d ↦ M (dual d) x t) ha) j₂') i *
        multiBlockPairC hN hMe L a x t i
          (finCongr (congrArg (fun d ↦ M (dual d) x t) ha) j₁') := by
    rintro _ rfl _ _; rfl
  exact (haux (dual (dual a)) (hN.dual_dual a) _ _).trans (by simp [multiBlockDualCast])

private theorem canonicalMultiBlockGram_invertible (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (c : Fin r) (x t : Fin s) :
    ∃ Ginv, canonicalMultiBlockGram hN hMe L c x t * Ginv = 1 ∧
      Ginv * canonicalMultiBlockGram hN hMe L c x t = 1 := by
  have haux : ∀ c' (_ : c' = c),
      (∃ Ginv, canonicalMultiBlockGram hN hMe L c' x t * Ginv = 1 ∧
        Ginv * canonicalMultiBlockGram hN hMe L c' x t = 1) →
      ∃ Ginv, canonicalMultiBlockGram hN hMe L c x t * Ginv = 1 ∧
        Ginv * canonicalMultiBlockGram hN hMe L c x t = 1 := by rintro _ rfl h; exact h
  refine haux (dual (dual c)) (hN.dual_dual c) ?_
  choose K hLK hKL using hL.1
  have hK : canonicalMultiBlockInv L = K := canonicalMultiBlockInv_eq hLK hKL
  obtain ⟨Ci, hCCi, hCiC⟩ := exists_multiBlockPairC_inv hN hMe hL (dual c) x t
  obtain ⟨Bi, hBBi, hBiB⟩ := exists_multiBlockPairB_inv hN hMe hLK hKL hL.2 (dual c) x t
  exact ⟨(Ci *ₘ Bi)ᵀ,
    by rw [canonicalMultiBlockGram_dual, hK, ← Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Bi, hBiB, Matrix.one_mul, hCiC, Matrix.transpose_one],
    by rw [canonicalMultiBlockGram_dual, hK, ← Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (multiBlockPairC hN hMe L (dual c) x t), hCCi, Matrix.one_mul, hBBi,
      Matrix.transpose_one]⟩

/-- Right inverse identity `canonicalMultiBlockGram * canonicalMultiBlockCointegralWeight = 1`. -/
theorem canonicalMultiBlockGram_mul_cointegralWeight (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (c : Fin r) (x t : Fin s) :
    canonicalMultiBlockGram hN hMe L c x t *
      canonicalMultiBlockCointegralWeight hN hMe L c x t = 1 := by
  obtain ⟨Ginv, h1, _⟩ := canonicalMultiBlockGram_invertible hN hMe hL c x t
  dsimp only [canonicalMultiBlockCointegralWeight]; rwa [Matrix.inv_eq_right_inv h1]

/-- Left inverse identity `canonicalMultiBlockCointegralWeight * canonicalMultiBlockGram = 1`. -/
theorem canonicalMultiBlockCointegralWeight_mul_gram (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (c : Fin r) (x t : Fin s) :
    canonicalMultiBlockCointegralWeight hN hMe L c x t *
      canonicalMultiBlockGram hN hMe L c x t = 1 := by
  obtain ⟨Ginv, h1, h2⟩ := canonicalMultiBlockGram_invertible hN hMe hL c x t
  dsimp only [canonicalMultiBlockCointegralWeight]; rwa [Matrix.inv_eq_right_inv h1]

/-- Nonvanishing determinant of `canonicalMultiBlockGram` on `MultiBlockCoupledPentagonLocus F`. -/
theorem canonicalMultiBlockGram_det_ne_zero (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (c : Fin r) (x t : Fin s) :
    (canonicalMultiBlockGram hN hMe L c x t).det ≠ 0 := fun h0 ↦ by
  have h1 := congrArg Matrix.det (canonicalMultiBlockGram_mul_cointegralWeight hN hMe hL c x t)
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; exact zero_ne_one h1

/-- Transpose factorization `(\widetilde U_{a*,x,t}(L))ᵀ = C_{a,x,t}⁻¹ * B_{a,x,t}⁻¹`. -/
theorem canonicalMultiBlockCointegralWeight_dual_transpose (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (a : Fin r) (x t : Fin s)
    {Ci : Matrix (Fin (M (dual a) x t)) (Fin (M a t x)) ℂ}
    {Bi : Matrix (Fin (M a t x)) (Fin (M (dual a) x t)) ℂ}
    (hCCi : multiBlockPairC hN hMe L a x t *ₘ Ci = 1)
    (hBBi : multiBlockPairB hN hMe K a x t *ₘ Bi = 1) :
    (canonicalMultiBlockCointegralWeight hN hMe L (dual a) x t)ᵀ = Ci *ₘ Bi := by
  have hL : L ∈ MultiBlockCoupledPentagonLocus F :=
    ⟨fun c d u v ↦ ⟨K c d u v, hLK c d u v, hKL c d u v⟩, hPent⟩
  have h1 := congrArg Matrix.transpose
    (canonicalMultiBlockGram_mul_cointegralWeight hN hMe hL (dual a) x t)
  rw [Matrix.transpose_mul, canonicalMultiBlockGram_dual, canonicalMultiBlockInv_eq hLK hKL,
    Matrix.transpose_transpose, Matrix.transpose_one] at h1
  have h2 := congrArg (fun A ↦ (A *ₘ Ci) *ₘ Bi) h1
  simp only [Matrix.one_mul, Matrix.mul_assoc] at h2
  rw [← Matrix.mul_assoc (multiBlockPairC hN hMe L a x t) Ci, hCCi, Matrix.one_mul,
    hBBi, Matrix.mul_one] at h2
  exact h2
end FrobeniusAndPairingInvertibility
end MPSTensor.MPOSymmetry
