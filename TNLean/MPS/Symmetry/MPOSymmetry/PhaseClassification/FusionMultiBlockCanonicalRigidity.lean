/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockFrobeniusCointegral
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockPointwisePhaseInvariance

/-!
# Off-Haar multi-block local Ocneanu rigidity, orbit clopenness, and phase invariance

Upgrades multi-block local Ocneanu rigidity, `GL`-orbit clopenness, and varying-bond
pointwise-normal phase invariance from `HasMultiBlockHaarCointegral` to the sharp algebraic
condition `HasNonzeroMultiBlockGlobalDim` (`∀ t, λ_t(L) ≠ 0`), covering non-unitary and
off-Haar coupled-pentagon solutions:

1. `HasNonzeroMultiBlockGlobalDim`, `MultiBlockNonzeroDimCoupledPentagonLocus`, and
   `normalizedMultiBlockCointegralWeight` (`W_{c,x,t}(L) = λ_t(L)⁻¹ • \widetilde U_{c,x,t}(L)`),
   with exact covariance under `GL`-regauging and block permutations.
2. `multiBlockMatPartialTraceRight_coprod_normalized` and
   `ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_nonzeroDim`: the normalized
   matrix-weighted contracting homotopy proving `ker dP_L = range dΦ_L` without any positivity,
   unitarity, Haar, or connectedness assumption.
3. `exists_open_nhds_multiBlockGaugeEquiv_of_nonzeroDim`,
   `locallyRigidMultiBlockLSymbols_nonzeroDimCoupledPentagonLocus`,
   `closure_orbit_inter_multiBlockCoupledPentagon_eq_of_nonzeroDim`, and
   `isClopen_multiBlockGaugeOrbit_of_nonzeroDim`: local orbit openness and full orbit clopenness
   in `MultiBlockCoupledPentagonLocus F`, together with automatic inclusion of all unitary and
   unitarizable fusion-ring solutions (`hasNonzeroMultiBlockGlobalDim_of_isUnitary`,
   `hasNonzeroMultiBlockGlobalDim_of_isUnitarizable`).
4. `multiBlockLSymbolPermGaugeEquiv_endpoints_of_permuted_regauged_subsequence_path_of_nonzeroDim`
   and `actionLMatrixPermGaugeEquiv_endpoints_of_nonzeroDim`: unconditional varying-bond fixed-`F`
   phase invariance from a single nonzero-global-dimension endpoint.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 & 5 (lines 517–605, 1240–1331,
1551–1650); Etingof–Nikshych–Ostrik 2005, Thm. 2.28.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section
open Filter Topology MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix
namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

/-! ### Nonzero canonical global dimension and invariance under gauge/block permutations -/

section NonzeroDimDefs
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}

/-- Nonvanishing canonical block global dimension: `λ_t(L) ≠ 0` for every MPS block `t : Fin s`.
Strictly generalizes `HasMultiBlockHaarCointegral` and unitarizability to non-unitary fusion
categories such as Yang–Lee Fibonacci. -/
def HasNonzeroMultiBlockGlobalDim (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (L : MultiBlockLSymbols Nf M) : Prop :=
  ∀ t : Fin s, canonicalMultiBlockGlobalDim hN hMe L t ≠ 0

/-- Subset of `MultiBlockCoupledPentagonLocus F` where `HasNonzeroMultiBlockGlobalDim` holds. -/
def MultiBlockNonzeroDimCoupledPentagonLocus (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (F : FusionFSymbols Nf) : Set (MultiBlockLSymbols Nf M) :=
  { L | L ∈ MultiBlockCoupledPentagonLocus F ∧ HasNonzeroMultiBlockGlobalDim hN hMe L }

/-- Normalized canonical matrix cointegral weight
`W_{c,x,t}(L) = (λ_t(L))⁻¹ • \widetilde U_{c,x,t}(L)`. -/
def normalizedMultiBlockCointegralWeight (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (L : MultiBlockLSymbols Nf M) : MultiBlockBlockAlg M :=
  fun c x t ↦ (canonicalMultiBlockGlobalDim hN hMe L t)⁻¹ •
    canonicalMultiBlockCointegralWeight hN hMe L c x t

/-- Identity-channel multiplicities are preserved under block permutation. -/
theorem permuteMultiplicity_unit (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    (σ : Equiv.Perm (Fin s)) (x y : Fin s) :
    permuteMultiplicity σ M e x y = if x = y then 1 else 0 := by
  simp [permuteMultiplicity, hMe, σ.injective.eq_iff]

/-- Exact block-permutation covariance of `canonicalMultiBlockCointegralWeight`. -/
theorem canonicalMultiBlockCointegralWeight_permute (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} (hInv : IsInvertibleMultiBlockLSymbol L)
    (σ : Equiv.Perm (Fin s)) (c : Fin r) (x t : Fin s) :
    canonicalMultiBlockCointegralWeight hN (permuteMultiplicity_unit hMe σ)
        (permuteMultiBlockLSymbols σ L) c x t =
      canonicalMultiBlockCointegralWeight hN hMe L c (σ x) (σ t) := by
  choose K hLK hKL using hInv
  let K' : MultiBlockLSymbolInv Nf (permuteMultiplicity σ M) :=
    fun a b u v p q ↦ K a b (σ u) (σ v) p ⟨σ q.1, q.2.1, q.2.2⟩
  have hLK' : ∀ a b u v, permuteMultiBlockLSymbols σ L a b u v *ₘ K' a b u v = 1 := by
    intro a b u v; ext ⟨z₁, i₁, j₁⟩ ⟨z₂, i₂, j₂⟩
    have h1 := congrFun (congrFun (hLK a b (σ u) (σ v)) ⟨σ z₁, i₁, j₁⟩) ⟨σ z₂, i₂, j₂⟩
    simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sigma, Fintype.sum_prod_type] at h1 ⊢
    dsimp only [permuteMultiBlockLSymbols, K']
    refine h1.trans ?_
    rcases eq_or_ne z₁ z₂ with rfl | hz
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
    · have h1' : (⟨σ z₁, i₁, j₁⟩ : SequentialActionMultiplicity M a b (σ u) (σ v)) ≠
          ⟨σ z₂, i₂, j₂⟩ := fun h ↦ hz (σ.injective (Sigma.mk.inj_iff.mp h).1)
      have h2' : (⟨z₁, i₁, j₁⟩ :
          SequentialActionMultiplicity (permuteMultiplicity σ M) a b u v) ≠ ⟨z₂, i₂, j₂⟩ :=
        fun h ↦ hz (Sigma.mk.inj_iff.mp h).1
      simp [h1', h2']
  have hKL' : ∀ a b u v, K' a b u v *ₘ permuteMultiBlockLSymbols σ L a b u v = 1 := by
    intro a b u v; ext p q
    have h1 := congrFun (congrFun (hKL a b (σ u) (σ v)) p) q
    rw [Matrix.mul_apply, Fintype.sum_sigma] at h1 ⊢
    simp only [Fintype.sum_prod_type] at h1 ⊢
    dsimp only [K', permuteMultiBlockLSymbols]
    exact (Equiv.sum_comp σ fun z ↦ ∑ i : Fin (M a z (σ v)), ∑ j : Fin (M b (σ u) z),
      K a b (σ u) (σ v) p ⟨z, i, j⟩ * L a b (σ u) (σ v) ⟨z, i, j⟩ q).trans h1
  have hGram : canonicalMultiBlockGram hN (permuteMultiplicity_unit hMe σ)
      (permuteMultiBlockLSymbols σ L) c x t =
      canonicalMultiBlockGram hN hMe L c (σ x) (σ t) := by
    ext j₁ j₂
    simp only [canonicalMultiBlockGram, canonicalMultiBlockInv_eq hLK hKL,
      canonicalMultiBlockInv_eq hLK' hKL', Matrix.mul_apply, multiBlockPairB, multiBlockPairC,
      permuteMultiBlockLSymbols, K', multiBlockDualCast]
  simp only [canonicalMultiBlockCointegralWeight, hGram]

/-- Exact block-permutation covariance of `canonicalMultiBlockGlobalDim`. -/
theorem canonicalMultiBlockGlobalDim_permute (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} (hInv : IsInvertibleMultiBlockLSymbol L)
    (σ : Equiv.Perm (Fin s)) (t : Fin s) :
    canonicalMultiBlockGlobalDim hN (permuteMultiplicity_unit hMe σ)
        (permuteMultiBlockLSymbols σ L) t =
      canonicalMultiBlockGlobalDim hN hMe L (σ t) :=
  Finset.sum_congr rfl fun c _ ↦
    (Finset.sum_congr rfl fun x _ ↦ by
      rw [canonicalMultiBlockCointegralWeight_permute hN hMe hInv σ c x t]).trans
      (Equiv.sum_comp σ fun x ↦ (canonicalMultiBlockCointegralWeight hN hMe L c x (σ t)).trace)

/-- `HasNonzeroMultiBlockGlobalDim` is invariant under `GL`-regauging on
`MultiBlockCoupledPentagonLocus F`. -/
theorem hasNonzeroMultiBlockGlobalDim_regauge (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    (hDim : HasNonzeroMultiBlockGlobalDim hN hMe L) :
    HasNonzeroMultiBlockGlobalDim hN hMe (regaugeMultiBlockLSymbols G L) := fun t ↦ by
  rw [canonicalMultiBlockGlobalDim_regauge hN hMe hL G t]; exact hDim t

/-- `HasNonzeroMultiBlockGlobalDim` is invariant under block permutation on invertible `L`. -/
theorem hasNonzeroMultiBlockGlobalDim_permute (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} (hInv : IsInvertibleMultiBlockLSymbol L)
    (σ : Equiv.Perm (Fin s)) (hDim : HasNonzeroMultiBlockGlobalDim hN hMe L) :
    HasNonzeroMultiBlockGlobalDim hN (permuteMultiplicity_unit hMe σ)
      (permuteMultiBlockLSymbols σ L) := fun t ↦ by
  rw [canonicalMultiBlockGlobalDim_permute hN hMe hInv σ t]; exact hDim (σ t)

/-- `MultiBlockNonzeroDimCoupledPentagonLocus` is `GL`-invariant. -/
theorem multiBlockNonzeroDimCoupledPentagon_regauge_invariant (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0) (F : FusionFSymbols Nf)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F) :
    regaugeMultiBlockLSymbols G L ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F :=
  ⟨multiBlockCoupledPentagon_regauge_invariant F G L hL.1,
   hasNonzeroMultiBlockGlobalDim_regauge hN hMe hL.1 G hL.2⟩

/-- `HasNonzeroMultiBlockGlobalDim` transfers across `MultiBlockLSymbolPermGaugeEquiv` on
`MultiBlockCoupledPentagonLocus F`. -/
theorem hasNonzeroMultiBlockGlobalDim_of_permGaugeEquiv (hN : IsFusionRing Nf e dual)
    {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    (hMe₁ : ∀ x y : Fin s, M₁ e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M₀} {L₁ : MultiBlockLSymbols Nf M₁}
    (hL₁ : L₁ ∈ MultiBlockCoupledPentagonLocus F) (hEq : MultiBlockLSymbolPermGaugeEquiv L₀ L₁)
    (hDim₁ : HasNonzeroMultiBlockGlobalDim hN hMe₁ L₁) :
    ∃ hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0,
      HasNonzeroMultiBlockGlobalDim hN hMe₀ L₀ := by
  obtain ⟨σ, rfl, G, hG⟩ := hEq
  dsimp only at hG; rw [hG]
  refine ⟨permuteMultiplicity_unit hMe₁ σ,
    hasNonzeroMultiBlockGlobalDim_regauge hN (permuteMultiplicity_unit hMe₁ σ)
      ⟨isInvertibleMultiBlockLSymbol_permute σ hL₁.1, multiBlockCoupledPentagon_permute σ hL₁.2⟩ G
      (hasNonzeroMultiBlockGlobalDim_permute hN hMe₁ hL₁.1 σ hDim₁)⟩
end NonzeroDimDefs

/-! ### Normalized matrix cointegral and contracting homotopy -/

section NormalizedContractingHomotopy
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}

/-- Unit normalization of the normalized matrix cointegral weight: `λ_t^{W(L)}(1) = 1`. -/
theorem multiBlockMatBlockTrace_normalized_one (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {L : MultiBlockLSymbols Nf M} (hDim : HasNonzeroMultiBlockGlobalDim hN hMe L) (t : Fin s) :
    multiBlockMatBlockTrace (normalizedMultiBlockCointegralWeight hN hMe L) t 1 = 1 := by
  have htr : multiBlockMatBlockTrace (normalizedMultiBlockCointegralWeight hN hMe L) t 1 =
      (canonicalMultiBlockGlobalDim hN hMe L t)⁻¹ * canonicalMultiBlockGlobalDim hN hMe L t := by
    simp only [multiBlockMatBlockTrace, normalizedMultiBlockCointegralWeight,
      canonicalMultiBlockGlobalDim, Matrix.smul_apply, smul_eq_mul, Pi.one_apply, Matrix.one_apply,
      Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [Finset.sum_eq_single l₁ (fun l₂ _ hl ↦ by simp [Ne.symm hl]) (by simp)]; simp
  rw [htr, inv_mul_cancel₀ (hDim t)]

/-- **Normalized canonical matrix cointegral identity:** for every
`L ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F` with inverse `K` (no connectedness,
positivity, or Haar assumption),
`P_R^{W(L)}(Δ^{ext}_{L,K}(X)) = multiBlockDiagScalar (z ↦ λ_z^{W(L)}(X))`. -/
theorem multiBlockMatPartialTraceRight_coprod_normalized (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (X : MultiBlockExtAlg M) :
    multiBlockMatPartialTraceRight (normalizedMultiBlockCointegralWeight hN hMe L)
        (multiBlockExtCoprod L K X) =
      multiBlockDiagScalar (fun z ↦
        multiBlockMatBlockTrace (normalizedMultiBlockCointegralWeight hN hMe L) z X) := by
  have hL : L ∈ MultiBlockCoupledPentagonLocus F :=
    ⟨fun a b u v ↦ ⟨K a b u v, hLK a b u v, hKL a b u v⟩, hPent⟩
  funext b t; ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  have hscaleL : multiBlockMatPartialTraceRight (normalizedMultiBlockCointegralWeight hN hMe L)
        (multiBlockExtCoprod L K X) b t ⟨z₁, j₁⟩ ⟨z₂, j₂⟩ =
      (canonicalMultiBlockGlobalDim hN hMe L t)⁻¹ *
        multiBlockMatPartialTraceRight (canonicalMultiBlockCointegralWeight hN hMe L)
          (multiBlockExtCoprod L K X) b t ⟨z₁, j₁⟩ ⟨z₂, j₂⟩ := by
    simp only [multiBlockMatPartialTraceRight, normalizedMultiBlockCointegralWeight,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hscaleL, multiBlockMatPartialTraceRight_coprod_canonical hN hMe hLK hKL hPent X]
  simp only [multiBlockDiagScalar]
  rcases eq_or_ne z₁ z₂ with rfl | hz
  · simp only [↓reduceDIte]
    rcases eq_or_ne j₁ j₂ with rfl | hj
    · simp only [↓reduceIte]
      have hpos : 0 < M b t z₁ := Nat.pos_of_ne_zero (Fin.pos j₁).ne'
      rw [canonicalMultiBlockGlobalDim_eq_of_pos hN hMe hL hpos]
      simp only [multiBlockMatBlockTrace, normalizedMultiBlockCointegralWeight, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_assoc]
    · simp [hj]
  · simp [hz]

/-- **Off-Haar matrix-weighted contracting homotopy:** for every fusion ring with
`M e x y = δ_{x,y}` and every `L ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F`, the
linearized coupled-pentagon tangent space `ker (dP_L)` equals the infinitesimal gauge orbit
`range (dΦ_L)`. -/
theorem ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_nonzeroDim
    (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F) :
    LinearMap.ker (multiBlockCoupledPentagonDeriv F L).toLinearMap =
      LinearMap.range (multiBlockOrbitDeriv L).toLinearMap := by
  refine le_antisymm ?_ (range_multiBlockOrbitDeriv_le_ker_coupledPentagonDeriv hL.1)
  intro δL hker
  choose K hLK hKL using hL.1.1
  let W := normalizedMultiBlockCointegralWeight hN hMe L
  let Ψ : MultiBlockExtPairAlg M := fun d f u p q ↦
    if hy : p.1 = q.1 then (δL d f u p.1 *ₘ K d f u p.1) p.2 (hy ▸ q.2) else 0
  have hcoc : multiBlockTripleLeftEmbed Ψ + multiBlockExtCoprodLeft L K Ψ =
      multiBlockTripleRightEmbed Ψ + multiBlockExtCoprodRight L K Ψ :=
    multiBlockExtCocycle_of_coupledPentagonDeriv_eq_zero hLK hKL hL.1.2 hker
  let gExt : MultiBlockExtAlg M := multiBlockMatPartialTraceRight W Ψ
  let g : MultiBlockBlockAlg M := fun a x y i i' ↦ gExt a x ⟨y, i⟩ ⟨y, i'⟩
  have hgExt : gExt = multiBlockExtEmbed g := funext fun a ↦ funext fun x ↦ by
    ext ⟨y, i⟩ ⟨y', i'⟩; rcases eq_or_ne y y' with rfl | hy
    · simp only [multiBlockExtEmbed, g, ↓reduceDIte]
    · simp only [multiBlockExtEmbed, gExt, multiBlockMatPartialTraceRight, Ψ, hy, ↓reduceDIte,
        Finset.sum_const_zero, mul_zero]
  have hpt := congrArg (multiBlockMatTriplePartialTraceRight W) hcoc
  have hlin : ∀ A B : MultiBlockExtTripleAlg M,
      multiBlockMatTriplePartialTraceRight W (A + B) =
        multiBlockMatTriplePartialTraceRight W A + multiBlockMatTriplePartialTraceRight W B :=
    fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by
      ext p q; simp only [multiBlockMatTriplePartialTraceRight, Pi.add_apply, Matrix.add_apply,
        Finset.sum_add_distrib, mul_add]
  have hT1 : multiBlockMatTriplePartialTraceRight W (multiBlockTripleLeftEmbed Ψ) = Ψ := by
    funext a b x; ext ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩
    have hnorm : (∑ c, ∑ w, ∑ k : Fin (M c w x), W c w x k k) = 1 := by
      have h1 := multiBlockMatBlockTrace_normalized_one hN hMe hL.2 x
      simp only [multiBlockMatBlockTrace, Pi.one_apply, Matrix.one_apply] at h1
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun k₁ _ ↦ ?_).symm.trans h1
      rw [Finset.sum_eq_single k₁ (fun k₂ _ hk ↦ by simp [Ne.symm hk]) (by simp)]; simp [W]
    simp only [multiBlockMatTriplePartialTraceRight, multiBlockTripleLeftEmbed, ↓reduceDIte,
      cast_eq]
    calc _ = (∑ c, ∑ w, ∑ k : Fin (M c w x), W c w x k k) *
            Ψ a b x ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩ := by
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.sum_eq_single k₁ (fun k₂ _ hk ↦ by simp [Ne.symm hk]) (by simp)]; simp
      _ = _ := by rw [hnorm, one_mul]
  have hT2 : multiBlockMatTriplePartialTraceRight W (multiBlockExtCoprodLeft L K Ψ) =
      multiBlockExtCoprod L K (multiBlockExtEmbed g) := by
    rw [multiBlockMatTriplePartialTraceRight_coprodLeft, ← hgExt]
  have hT3 : multiBlockMatTriplePartialTraceRight W (multiBlockTripleRightEmbed Ψ) =
      multiBlockExtSeqGauge 1 g := by
    funext a b x; ext ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩
    rcases eq_or_ne y y' with rfl | hy
    · rcases eq_or_ne z z' with rfl | hz
      · rcases eq_or_ne i i' with rfl | hi
        · simp only [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
            multiBlockExtSeqGauge, multiBlockSeqGauge, g, gExt, multiBlockMatPartialTraceRight,
            ↓reduceDIte, cast_eq, ↓reduceIte, Pi.one_apply, Matrix.one_apply_eq, one_mul]
        · simp only [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
            multiBlockExtSeqGauge, multiBlockSeqGauge, ↓reduceDIte, cast_eq, hi, ↓reduceIte,
            Finset.sum_const_zero, mul_zero, Pi.one_apply, Matrix.one_apply_ne hi, zero_mul]
      · simp only [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
          multiBlockExtSeqGauge, multiBlockSeqGauge, ↓reduceDIte, hz, Finset.sum_const_zero,
          mul_zero]
    · simp only [multiBlockMatTriplePartialTraceRight, multiBlockTripleRightEmbed,
        multiBlockExtSeqGauge, hy, ↓reduceDIte, Finset.sum_const_zero, mul_zero]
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
      multiBlockMatPartialTraceRight_coprod_normalized hN hMe hLK hKL hL.1.2 X]
    rcases eq_or_ne z z' with rfl | hz
    · rcases eq_or_ne j j' with rfl | hj
      · rcases eq_or_ne y y' with rfl | hy
        · simp only [multiBlockDiagScalar, multiBlockMatBlockTrace, multiBlockExtSeqGauge,
            multiBlockSeqGauge, X, g, gExt, multiBlockMatPartialTraceRight, W, ↓reduceDIte,
            ↓reduceIte, Pi.one_apply, Matrix.one_apply_eq, mul_one]
        · simp only [multiBlockDiagScalar, multiBlockMatBlockTrace, multiBlockExtSeqGauge, X, Ψ, hy,
            ↓reduceDIte, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      · rcases eq_or_ne y y' with rfl | hy
        · simp only [multiBlockDiagScalar, multiBlockExtSeqGauge, multiBlockSeqGauge, ↓reduceDIte,
            hj, ↓reduceIte, Pi.one_apply, Matrix.one_apply_ne hj, mul_zero]
        · simp only [multiBlockDiagScalar, multiBlockExtSeqGauge, hy, ↓reduceDIte, hj, ↓reduceIte]
    · rcases eq_or_ne y y' with rfl | hy
      · simp only [multiBlockDiagScalar, multiBlockExtSeqGauge, multiBlockSeqGauge, ↓reduceDIte, hz]
      · simp only [multiBlockDiagScalar, multiBlockExtSeqGauge, hy, ↓reduceDIte, hz]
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
end NormalizedContractingHomotopy

/-! ### Off-Haar local Ocneanu rigidity, orbit clopenness, and unitary inclusion -/

section OffHaarRigidityAndClopenness
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}

/-- **Off-Haar multi-block local Ocneanu rigidity:** at every
`L ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F`, `L` admits an open neighborhood whose
coupled-pentagon solutions all lie in the `GL`-orbit of `L`. -/
theorem exists_open_nhds_multiBlockGaugeEquiv_of_nonzeroDim (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F) :
    ∃ U : Set (MultiBlockLSymbols Nf M), IsOpen U ∧ L ∈ U ∧
      ∀ L' ∈ U, MultiBlockCoupledPentagon F L' → MultiBlockLSymbolGaugeEquiv L' L :=
  exists_open_nhds_multiBlockGaugeEquiv_of_ker_eq_range hL.1
    (ker_multiBlockCoupledPentagonDeriv_eq_range_orbitDeriv_of_nonzeroDim hN hMe hL)

/-- Local Ocneanu rigidity on `MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F`. -/
theorem locallyRigidMultiBlockLSymbols_nonzeroDimCoupledPentagonLocus
    (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0) (F : FusionFSymbols Nf) :
    LocallyRigidMultiBlockLSymbols (MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F) :=
  ⟨fun G _ hL ↦ multiBlockNonzeroDimCoupledPentagon_regauge_invariant hN hMe F G hL, fun _ hL ↦
    let ⟨U, hUopen, hLU, hUsub⟩ := exists_open_nhds_multiBlockGaugeEquiv_of_nonzeroDim hN hMe hL
    ⟨U, hUopen, hLU, fun L' ⟨hL'S, hL'U⟩ ↦ hUsub L' hL'U hL'S.1.2⟩⟩

/-- **Full orbit closedness in `MultiBlockCoupledPentagonLocus F`:** for every
`L₀ ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F`, continuity and `GL`-invariance of
`canonicalMultiBlockGlobalDim` force every coupled-pentagon limit of `GL · L₀` to inherit
`λ_t(L) = λ_t(L₀) ≠ 0`, hence to lie in `GL · L₀`. -/
theorem closure_orbit_inter_multiBlockCoupledPentagon_eq_of_nonzeroDim
    (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M}
    (hL₀ : L₀ ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F) :
    closure { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } ∩
      MultiBlockCoupledPentagonLocus F =
      { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ } := by
  let O : Set (MultiBlockLSymbols Nf M) := { L | MultiBlockLSymbolGaugeEquiv L L₀ }
  have hO_sub : O ⊆ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F := by
    rintro L ⟨G, rfl⟩
    exact multiBlockNonzeroDimCoupledPentagon_regauge_invariant hN hMe F G hL₀
  refine Set.Subset.antisymm ?_ fun L hLO ↦ ⟨subset_closure hLO, (hO_sub hLO).1⟩
  rintro L ⟨hCl, hPentL⟩
  have hDimL : HasNonzeroMultiBlockGlobalDim hN hMe L := fun t ↦ by
    have hEq : canonicalMultiBlockGlobalDim hN hMe L t =
        canonicalMultiBlockGlobalDim hN hMe L₀ t := by
      by_contra hne
      obtain ⟨V, W, hVo, hWo, hLV, hL₀W, hdisj⟩ := t2_separation hne
      have hmem : (fun L' ↦ canonicalMultiBlockGlobalDim hN hMe L' t) ⁻¹' V ∈ 𝓝 L :=
        (continuousAt_canonicalMultiBlockGlobalDim hN hMe hPentL t).preimage_mem_nhds
          (hVo.mem_nhds hLV)
      obtain ⟨L', hL'V, ⟨G, rfl⟩⟩ := mem_closure_iff_nhds.mp hCl _ hmem
      have hL'V' : canonicalMultiBlockGlobalDim hN hMe (regaugeMultiBlockLSymbols G L₀) t ∈ V :=
        hL'V
      rw [canonicalMultiBlockGlobalDim_regauge hN hMe hL₀.1 G t] at hL'V'
      exact Set.disjoint_left.mp hdisj hL'V' hL₀W
    rw [hEq]; exact hL₀.2 t
  obtain ⟨U, hUopen, hLU, hUsub⟩ :=
    exists_open_nhds_multiBlockGaugeEquiv_of_nonzeroDim hN hMe ⟨hPentL, hDimL⟩
  obtain ⟨L', hL'U, hL'O⟩ := mem_closure_iff.mp hCl U hUopen hLU
  exact (hUsub L' hL'U (hO_sub hL'O).1.2).symm.trans hL'O

/-- **Full orbit clopenness in `MultiBlockCoupledPentagonLocus F`:** for every
`L₀ ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F`, the `GL`-orbit of `L₀` is clopen in the
subspace topology on `MultiBlockCoupledPentagonLocus F`. -/
theorem isClopen_multiBlockGaugeOrbit_of_nonzeroDim (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L₀ : MultiBlockLSymbols Nf M}
    (hL₀ : L₀ ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F) :
    IsClopen { x : MultiBlockCoupledPentagonLocus F | MultiBlockLSymbolGaugeEquiv x.1 L₀ } := by
  refine ⟨?_, ?_⟩
  · rw [isClosed_induced_iff]
    refine ⟨closure { L : MultiBlockLSymbols Nf M | MultiBlockLSymbolGaugeEquiv L L₀ },
      isClosed_closure, Set.ext fun x ↦ ?_⟩
    exact ⟨fun hx ↦ (closure_orbit_inter_multiBlockCoupledPentagon_eq_of_nonzeroDim hN hMe
      hL₀).subset ⟨hx, x.2⟩, fun hx ↦ subset_closure hx⟩
  · refine isOpen_iff_mem_nhds.mpr fun x ⟨G, hG⟩ ↦ ?_
    have hxMem : x.1 ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F :=
      hG ▸ multiBlockNonzeroDimCoupledPentagon_regauge_invariant hN hMe F G hL₀
    obtain ⟨U, hUopen, hxU, hUsub⟩ :=
      exists_open_nhds_multiBlockGaugeEquiv_of_nonzeroDim hN hMe hxMem
    refine Filter.mem_of_superset ((hUopen.preimage continuous_subtype_val).mem_nhds hxU)
      fun y hy ↦ (hUsub y.1 hy y.2.2).trans ⟨G, hG⟩

/-- Every unitary fusion-ring coupled-pentagon solution automatically satisfies
`HasNonzeroMultiBlockGlobalDim` (`Re(λ_t(L)) > 0`). -/
theorem hasNonzeroMultiBlockGlobalDim_of_isUnitary (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hPent : MultiBlockCoupledPentagon F L) (hU : IsUnitaryMultiBlockLSymbol L) :
    HasNonzeroMultiBlockGlobalDim hN hMe L := by
  have hLK : ∀ a b x y, L a b x y *ₘ (L a b x y)ᴴ = 1 := fun a b x y ↦ (hU a b x y).2
  have hKL : ∀ a b x y, (L a b x y)ᴴ *ₘ L a b x y = 1 := fun a b x y ↦ (hU a b x y).1
  have hL : L ∈ MultiBlockCoupledPentagonLocus F :=
    ⟨fun a b x y ↦ ⟨(L a b x y)ᴴ, hLK a b x y, hKL a b x y⟩, hPent⟩
  let K : MultiBlockLSymbolInv Nf M := fun a b x y ↦ (L a b x y)ᴴ
  have hBC : ∀ a x t, multiBlockPairB hN hMe K a x t = (multiBlockPairC hN hMe L a x t)ᴴ :=
    fun _ _ _ ↦ rfl
  intro t
  have hterm_nonneg : ∀ (a : Fin r) (x : Fin s),
      0 ≤ ((canonicalMultiBlockCointegralWeight hN hMe L (dual a) x t).trace).re := by
    intro a x
    obtain ⟨Ci, hCCi, hCiC⟩ := exists_multiBlockPairC_inv hN hMe hL a x t
    have hBBi : multiBlockPairB hN hMe K a x t *ₘ Ciᴴ = 1 := by
      rw [hBC, ← Matrix.conjTranspose_mul, hCiC, Matrix.conjTranspose_one]
    have hUT := canonicalMultiBlockCointegralWeight_dual_transpose hN hMe hLK hKL hPent
      a x t hCCi hBBi
    have htr : (canonicalMultiBlockCointegralWeight hN hMe L (dual a) x t).trace =
        ∑ j, ∑ i, Ci j i * star (Ci j i) := by
      rw [← Matrix.trace_transpose, hUT]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [htr, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  have he_pos : 0 < ((canonicalMultiBlockCointegralWeight hN hMe L (dual e) t t).trace).re := by
    obtain ⟨Ci, hCCi, hCiC⟩ := exists_multiBlockPairC_inv hN hMe hL e t t
    have hBBi : multiBlockPairB hN hMe K e t t *ₘ Ciᴴ = 1 := by
      rw [hBC, ← Matrix.conjTranspose_mul, hCiC, Matrix.conjTranspose_one]
    have hUT := canonicalMultiBlockCointegralWeight_dual_transpose hN hMe hLK hKL hPent
      e t t hCCi hBBi
    have htr : (canonicalMultiBlockCointegralWeight hN hMe L (dual e) t t).trace =
        ∑ j, ∑ i, Ci j i * star (Ci j i) := by
      rw [← Matrix.trace_transpose, hUT]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hMett : M e t t = 1 := by simp [hMe]
    have hMdett : M (dual e) t t = 1 := by
      rw [isTransposeDual_of_mem_multiBlockCoupledPentagonLocus hN hMe hL e t t, hMett]
    let i0 : Fin (M e t t) := ⟨0, by omega⟩
    let j0 : Fin (M (dual e) t t) := ⟨0, by omega⟩
    have hCi_ne : Ci j0 i0 ≠ 0 := by
      intro h0
      have h1 := congrFun (congrFun hCCi i0) i0
      rw [Matrix.mul_apply, Matrix.one_apply_eq,
        Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj) (by simp),
        h0, mul_zero] at h1
      exact zero_ne_one h1
    rw [htr, Complex.re_sum]
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j0, Finset.mem_univ _, ?_⟩
    · rw [Complex.re_sum]
      exact Finset.sum_nonneg fun i _ ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    · rw [Complex.re_sum]
      refine Finset.sum_pos' (fun i _ ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]; exact Complex.normSq_nonneg _)
        ⟨i0, Finset.mem_univ _, by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          exact Complex.normSq_pos.mpr hCi_ne⟩
  have hre_pos : 0 < (canonicalMultiBlockGlobalDim hN hMe L t).re := by
    let dPerm : Equiv.Perm (Fin r) := ⟨dual, dual, hN.dual_dual, hN.dual_dual⟩
    have hsum : canonicalMultiBlockGlobalDim hN hMe L t =
        ∑ a, ∑ x, (canonicalMultiBlockCointegralWeight hN hMe L (dual a) x t).trace := by
      unfold canonicalMultiBlockGlobalDim
      exact (Equiv.sum_comp dPerm _).symm
    rw [hsum, Complex.re_sum]
    refine Finset.sum_pos' (fun a _ ↦ by
        rw [Complex.re_sum]; exact Finset.sum_nonneg fun x _ ↦ hterm_nonneg a x)
      ⟨e, Finset.mem_univ _, by
        rw [Complex.re_sum]
        exact Finset.sum_pos' (fun x _ ↦ hterm_nonneg e x) ⟨t, Finset.mem_univ _, he_pos⟩⟩
  intro h0; rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl _ hre_pos

/-- Every unitarizable fusion-ring coupled-pentagon solution automatically satisfies
`HasNonzeroMultiBlockGlobalDim`. -/
theorem hasNonzeroMultiBlockGlobalDim_of_isUnitarizable (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hPent : MultiBlockCoupledPentagon F L) (hUnit : IsUnitarizableMultiBlockLSymbol L) :
    HasNonzeroMultiBlockGlobalDim hN hMe L := by
  obtain ⟨U, hUU, G, rfl⟩ := hUnit
  have hUeq : U = regaugeMultiBlockLSymbols (fun a x y ↦ (G a x y)⁻¹)
      (regaugeMultiBlockLSymbols G U) := by
    rw [regaugeMultiBlockLSymbols_mul]
    have h1 : (fun a x y ↦ (G a x y)⁻¹ * G a x y) = fun _ _ _ ↦ 1 :=
      funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ inv_mul_cancel _
    rw [h1, regaugeMultiBlockLSymbols_one]
  have hPentU : MultiBlockCoupledPentagon F U := by
    rw [hUeq]; exact multiBlockCoupledPentagon_regauge F _ hPent
  have hUmem : U ∈ MultiBlockCoupledPentagonLocus F :=
    ⟨isInvertibleMultiBlockLSymbol_of_isUnitary hUU, hPentU⟩
  exact hasNonzeroMultiBlockGlobalDim_regauge hN hMe hUmem G
    (hasNonzeroMultiBlockGlobalDim_of_isUnitary hN hMe hPentU hUU)
end OffHaarRigidityAndClopenness

/-! ### Off-Haar path invariance and varying-bond phase invariance upgrade -/

section OffHaarPathAndPhaseInvariance
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {e : Fin r} {dual : Fin r → Fin r}

/-- Regauged-subsequence path gauge invariance from a single nonzero-global-dimension endpoint. -/
theorem multiBlockLSymbolGaugeEquiv_endpoints_of_regauged_subsequence_path_of_nonzeroDim
    {M : Fin r → Fin s → Fin s → ℕ} (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (γ : unitInterval → MultiBlockLSymbols Nf M)
    (hMem : ∀ t : unitInterval, γ t ∈ MultiBlockCoupledPentagonLocus F)
    (hDim₀ : HasNonzeroMultiBlockGlobalDim hN hMe (γ 0))
    (hSeq : ∀ (t₀ : unitInterval) (x : ℕ → unitInterval), Tendsto x atTop (𝓝 t₀) →
      ∃ (ρ : ℕ → ℕ) (G : ℕ → ∀ a u v, GL (Fin (M a u v)) ℂ), StrictMono ρ ∧
        Tendsto (fun n ↦ regaugeMultiBlockLSymbols (G n) (γ (x (ρ n)))) atTop (𝓝 (γ t₀))) :
    MultiBlockLSymbolGaugeEquiv (γ 1) (γ 0) := by
  let C : Set unitInterval := { t | MultiBlockLSymbolGaugeEquiv (γ t) (γ 0) }
  have hL₀ : γ 0 ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMe F := ⟨hMem 0, hDim₀⟩
  have hCopen : IsOpen C := isOpen_iff_mem_nhds.mpr fun t₀ ⟨G₀, hG₀⟩ ↦ by
    obtain ⟨U, hUopen, hγU, hUsub⟩ := exists_open_nhds_multiBlockGaugeEquiv_of_nonzeroDim hN hMe
      (hG₀ ▸ multiBlockNonzeroDimCoupledPentagon_regauge_invariant hN hMe F G₀ hL₀)
    by_contra hNot
    obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNot)
    obtain ⟨ρ, G, _, hTend⟩ := hSeq t₀ x hx
    obtain ⟨n, hn⟩ := (hTend.eventually (hUopen.mem_nhds hγU)).exists
    have hEq := hUsub _ hn
      (multiBlockCoupledPentagon_regauge_invariant F (G n) _ (hMem (x (ρ n)))).2
    exact hBad (ρ n) ((MultiBlockLSymbolGaugeEquiv.symm ⟨G n, rfl⟩).trans (hEq.trans ⟨G₀, hG₀⟩))
  have hCclosed : IsClosed C := isSeqClosed_iff_isClosed.mp fun x t₀ hxC hx ↦ by
    obtain ⟨ρ, G, _, hTend⟩ := hSeq t₀ x hx
    exact (closure_orbit_inter_multiBlockCoupledPentagon_eq_of_nonzeroDim hN hMe hL₀).subset
      ⟨mem_closure_of_tendsto hTend (Eventually.of_forall fun n ↦
        MultiBlockLSymbolGaugeEquiv.trans ⟨G n, rfl⟩ (hxC (ρ n))), hMem t₀⟩
  have hUniv := IsClopen.eq_univ ⟨hCclosed, hCopen⟩ ⟨0, MultiBlockLSymbolGaugeEquiv.refl _⟩
  exact (show (1 : unitInterval) ∈ C from hUniv.symm ▸ trivial)

/-- Continuous-path gauge invariance from a single nonzero-global-dimension endpoint. -/
theorem multiBlockLSymbolGaugeEquiv_endpoints_of_continuous_path_of_nonzeroDim
    {M : Fin r → Fin s → Fin s → ℕ} (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (γ : unitInterval → MultiBlockLSymbols Nf M)
    (hCont : Continuous γ) (hMem : ∀ t : unitInterval, γ t ∈ MultiBlockCoupledPentagonLocus F)
    (hDim₀ : HasNonzeroMultiBlockGlobalDim hN hMe (γ 0)) :
    MultiBlockLSymbolGaugeEquiv (γ 1) (γ 0) :=
  multiBlockLSymbolGaugeEquiv_endpoints_of_regauged_subsequence_path_of_nonzeroDim hN hMe γ hMem
    hDim₀ fun _ _ hx ↦ ⟨id, fun _ _ _ _ ↦ 1, strictMono_id,
      (hCont.continuousAt.tendsto.comp hx).congr fun _ ↦ (regaugeMultiBlockLSymbols_one _).symm⟩

/-- **Off-Haar block-permutation-plus-`GL` path invariance on `[0, 1]`:** along any varying-`M`
family `L t ∈ MultiBlockCoupledPentagonLocus F` whose `t = 0` endpoint satisfies
`M 0 e x y = δ_{x,y}` and `HasNonzeroMultiBlockGlobalDim`, regauged-subsequence convergence implies
`MultiBlockLSymbolPermGaugeEquiv (L 1) (L 0)`. -/
theorem
    multiBlockLSymbolPermGaugeEquiv_endpoints_of_permuted_regauged_subsequence_path_of_nonzeroDim
    (hN : IsFusionRing Nf e dual) {F : FusionFSymbols Nf}
    (M : unitInterval → Fin r → Fin s → Fin s → ℕ)
    (L : ∀ t : unitInterval, MultiBlockLSymbols Nf (M t))
    (hMem : ∀ t : unitInterval, L t ∈ MultiBlockCoupledPentagonLocus F)
    (hMe₀ : ∀ x y : Fin s, M 0 e x y = if x = y then 1 else 0)
    (hDim₀ : HasNonzeroMultiBlockGlobalDim hN hMe₀ (L 0))
    (hSeq : ∀ (t₀ : unitInterval) (x : ℕ → unitInterval), Tendsto x atTop (𝓝 t₀) →
      ∃ (ρ : ℕ → ℕ) (σ : Equiv.Perm (Fin s))
        (hM : ∀ n, M (x (ρ n)) = permuteMultiplicity σ (M t₀))
        (G : ∀ n, ∀ a u v, GL (Fin (M (x (ρ n)) a u v)) ℂ),
        StrictMono ρ ∧
        Tendsto (fun n ↦ hM n ▸ regaugeMultiBlockLSymbols (G n) (L (x (ρ n))))
          atTop (𝓝 (permuteMultiBlockLSymbols σ (L t₀)))) :
    MultiBlockLSymbolPermGaugeEquiv (L 1) (L 0) := by
  classical
  let C : Set unitInterval := { t | MultiBlockLSymbolPermGaugeEquiv (L t) (L 0) }
  have hPermEq : ∀ {M' : Fin r → Fin s → Fin s → ℕ} (σ : Equiv.Perm (Fin s))
      (L' : MultiBlockLSymbols Nf M'),
      MultiBlockLSymbolPermGaugeEquiv (permuteMultiBlockLSymbols σ L') L' :=
    fun σ L' ↦ ⟨σ, rfl, MultiBlockLSymbolGaugeEquiv.refl _⟩
  have hCastStep : ∀ {M₁ M₂ : Fin r → Fin s → Fin s → ℕ} (hM : M₁ = M₂)
      (L₁ : MultiBlockLSymbols Nf M₁) (G : ∀ a u v, GL (Fin (M₁ a u v)) ℂ)
      (L₂ : MultiBlockLSymbols Nf M₂),
      MultiBlockLSymbolGaugeEquiv (hM ▸ regaugeMultiBlockLSymbols G L₁) L₂ →
      MultiBlockLSymbolPermGaugeEquiv L₁ L₂ := by
    rintro _ _ rfl L₁ G L₂ hG
    exact ⟨Equiv.refl _, rfl, (MultiBlockLSymbolGaugeEquiv.symm ⟨G, rfl⟩).trans hG⟩
  have hCopen : IsOpen C := isOpen_iff_mem_nhds.mpr fun t₀ ht₀ ↦ by
    obtain ⟨hMe_t₀, hDim_t₀⟩ :=
      hasNonzeroMultiBlockGlobalDim_of_permGaugeEquiv hN hMe₀ (hMem 0) ht₀ hDim₀
    by_contra hNot
    obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNot)
    obtain ⟨ρ, σ, hM, G, _, hTend⟩ := hSeq t₀ x hx
    have hMemσ : permuteMultiBlockLSymbols σ (L t₀) ∈
        MultiBlockNonzeroDimCoupledPentagonLocus hN (permuteMultiplicity_unit hMe_t₀ σ) F :=
      ⟨⟨isInvertibleMultiBlockLSymbol_permute σ (hMem t₀).1,
        multiBlockCoupledPentagon_permute σ (hMem t₀).2⟩,
       hasNonzeroMultiBlockGlobalDim_permute hN hMe_t₀ (hMem t₀).1 σ hDim_t₀⟩
    obtain ⟨U, hUopen, hLU, hUsub⟩ :=
      exists_open_nhds_multiBlockGaugeEquiv_of_nonzeroDim hN (permuteMultiplicity_unit hMe_t₀ σ)
        hMemσ
    obtain ⟨n, hn⟩ := (hTend.eventually (hUopen.mem_nhds hLU)).exists
    have hPent_n : MultiBlockCoupledPentagon F
        (hM n ▸ regaugeMultiBlockLSymbols (G n) (L (x (ρ n)))) := by
      have haux : ∀ {M₁ M₂ : Fin r → Fin s → Fin s → ℕ} (h : M₁ = M₂)
          (X : MultiBlockLSymbols Nf M₁),
          MultiBlockCoupledPentagon F X → MultiBlockCoupledPentagon F (h ▸ X) := by
        rintro _ _ rfl _ hP; exact hP
      exact haux (hM n) _ (multiBlockCoupledPentagon_regauge F (G n) (hMem (x (ρ n))).2)
    have hEq_n : MultiBlockLSymbolPermGaugeEquiv (L (x (ρ n))) (L t₀) :=
      (hCastStep (hM n) (L (x (ρ n))) (G n) _ (hUsub _ hn hPent_n)).trans (hPermEq σ (L t₀))
    exact hBad (ρ n) (hEq_n.trans ht₀)
  have hCclosed : IsClosed C := isSeqClosed_iff_isClosed.mp fun x t₀ hxC hx ↦ by
    obtain ⟨ρ, σ₂, hM₂, G₂, _, hTend₂⟩ := hSeq t₀ x hx
    choose σ₁ hM₁ hG₁ using fun n ↦ hxC (ρ n)
    obtain ⟨τ, hInf⟩ := Finite.exists_infinite_fiber σ₁
    have hInf' : {n | σ₁ n = τ}.Infinite := Set.infinite_coe_iff.mp hInf
    let ψ : ℕ → ℕ := Nat.nth (fun n ↦ σ₁ n = τ)
    have hψ : StrictMono ψ := Nat.nth_strictMono hInf'
    have hστ : ∀ n, σ₁ (ψ n) = τ := fun n ↦ Nat.nth_mem_of_infinite hInf' n
    have hMeq : permuteMultiplicity σ₂ (M t₀) = permuteMultiplicity τ (M 0) :=
      (hM₂ (ψ 0)).symm.trans ((hM₁ (ψ 0)).trans (by rw [hστ 0]))
    have hStep : ∀ {Ma Mb : Fin r → Fin s → Fin s → ℕ} (hMab : Ma = Mb)
        (hMeb : ∀ u v : Fin s, Mb e u v = if u = v then 1 else 0)
        (La : MultiBlockLSymbols Nf Ma) (Lb : MultiBlockLSymbols Nf Mb)
        (seq : ℕ → MultiBlockLSymbols Nf Ma),
        La ∈ MultiBlockCoupledPentagonLocus F →
        Lb ∈ MultiBlockNonzeroDimCoupledPentagonLocus hN hMeb F →
        Tendsto seq atTop (𝓝 La) →
        (∀ n, MultiBlockLSymbolGaugeEquiv (hMab ▸ seq n) Lb) →
        MultiBlockLSymbolPermGaugeEquiv La Lb := by
      rintro _ _ rfl hMeb La Lb seq hLa hLb hT hOrb
      refine ⟨Equiv.refl _, rfl, ?_⟩
      exact (closure_orbit_inter_multiBlockCoupledPentagon_eq_of_nonzeroDim hN hMeb hLb).subset
        ⟨mem_closure_of_tendsto hT (Eventually.of_forall hOrb), hLa⟩
    have hOrb : ∀ n, MultiBlockLSymbolGaugeEquiv
        (hMeq ▸ (hM₂ (ψ n) ▸ regaugeMultiBlockLSymbols (G₂ (ψ n)) (L (x (ρ (ψ n))))))
        (permuteMultiBlockLSymbols τ (L 0)) := fun n ↦ by
      have haux : ∀ {M₁ M₂ M₃ : Fin r → Fin s → Fin s → ℕ}
          (h12 : M₁ = M₂) (h23 : M₂ = M₃) (h13 : M₁ = M₃)
          (L₁ : MultiBlockLSymbols Nf M₁) (G : ∀ a u v, GL (Fin (M₁ a u v)) ℂ)
          (L₃ : MultiBlockLSymbols Nf M₃),
          MultiBlockLSymbolGaugeEquiv (h13 ▸ L₁) L₃ →
          MultiBlockLSymbolGaugeEquiv (h23 ▸ (h12 ▸ regaugeMultiBlockLSymbols G L₁)) L₃ := by
        rintro _ _ _ rfl rfl _ L₁ G L₃ hOrb'
        exact MultiBlockLSymbolGaugeEquiv.trans ⟨G, rfl⟩ hOrb'
      have h13 : M (x (ρ (ψ n))) = permuteMultiplicity τ (M 0) :=
        (hM₁ (ψ n)).trans (by rw [hστ n])
      have hGτ : MultiBlockLSymbolGaugeEquiv (h13 ▸ L (x (ρ (ψ n))))
          (permuteMultiBlockLSymbols τ (L 0)) := by
        have haux2 : ∀ {τ' : Equiv.Perm (Fin s)} (hτ' : τ' = τ)
            (h1 : M (x (ρ (ψ n))) = permuteMultiplicity τ' (M 0)),
            MultiBlockLSymbolGaugeEquiv (h1 ▸ L (x (ρ (ψ n))))
              (permuteMultiBlockLSymbols τ' (L 0)) →
            MultiBlockLSymbolGaugeEquiv ((h1.trans (by rw [hτ'])) ▸ L (x (ρ (ψ n))))
              (permuteMultiBlockLSymbols τ (L 0)) := by rintro _ rfl _ h'; exact h'
        exact haux2 (hστ n) (hM₁ (ψ n)) (hG₁ (ψ n))
      exact haux (hM₂ (ψ n)) hMeq h13 (L (x (ρ (ψ n)))) (G₂ (ψ n)) _ hGτ
    have hPermTo0 : MultiBlockLSymbolPermGaugeEquiv (permuteMultiBlockLSymbols σ₂ (L t₀))
        (permuteMultiBlockLSymbols τ (L 0)) :=
      hStep hMeq (permuteMultiplicity_unit hMe₀ τ)
        (permuteMultiBlockLSymbols σ₂ (L t₀)) (permuteMultiBlockLSymbols τ (L 0))
        (fun n ↦ hM₂ (ψ n) ▸ regaugeMultiBlockLSymbols (G₂ (ψ n)) (L (x (ρ (ψ n)))))
        ⟨isInvertibleMultiBlockLSymbol_permute σ₂ (hMem t₀).1,
          multiBlockCoupledPentagon_permute σ₂ (hMem t₀).2⟩
        ⟨⟨isInvertibleMultiBlockLSymbol_permute τ (hMem 0).1,
          multiBlockCoupledPentagon_permute τ (hMem 0).2⟩,
         hasNonzeroMultiBlockGlobalDim_permute hN hMe₀ (hMem 0).1 τ hDim₀⟩
        (hTend₂.comp hψ.tendsto_atTop) hOrb
    exact ((hPermEq σ₂ (L t₀)).symm.trans hPermTo0).trans (hPermEq τ (L 0))
  have hUniv := IsClopen.eq_univ ⟨hCclosed, hCopen⟩ ⟨0, MultiBlockLSymbolPermGaugeEquiv.refl _⟩
  exact (show (1 : unitInterval) ∈ C from hUniv.symm ▸ trivial)

/-- **Unconditional off-Haar varying-bond multi-block phase invariance from ONE
nonzero-global-dimension endpoint (fixed `F`):** along any
`MultiBlockFusionPointwiseNormalMPSGroundPath s P` with `WF` satisfying the fusion `F`-move, if the
`t = 0` endpoint satisfies `HasNonzeroMultiBlockGlobalDim`, then the endpoint `actionLMatrix`
families satisfy `ActionLMatrixPermGaugeEquiv`.
Source: GLM23, `arXiv:2203.12563v3`, §§3 & 5 (lines 517–605, 1240–1331, 1551–1650). -/
theorem
    MultiBlockFusionPointwiseNormalMPSGroundPath.actionLMatrixPermGaugeEquiv_endpoints_of_nonzeroDim
    {d : ℕ} {χ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    (hχ : ∀ a, 0 < χ a) (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : MultiBlockFusionPointwiseNormalMPSGroundPath s P)
    {A₀ : ∀ x : Fin s, MPSTensor d (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d (D₁ x)}
    (hA₀Norm : ∀ x, Kraus.IsNormal (A₀ x)) (hA₁Norm : ∀ x, Kraus.IsNormal (A₁ x))
    (hA₀Sep : BlocksNotGaugePhaseEquiv A₀) (hA₁Sep : BlocksNotGaugePhaseEquiv A₁)
    (hEnd₀ : IsMultiBlockGroundSpace h₀ A₀) (hEnd₁ : IsMultiBlockGroundSpace h₁ A₁)
    {VA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (hAct₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M₀ a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hAct₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M₁ a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hN : IsFusionRing Nf e dual)
    (hMe₀ : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    (hDim₀ : HasNonzeroMultiBlockGlobalDim hN hMe₀ (actionLMatrix WF VA₀ WA₀)) :
    ActionLMatrixPermGaugeEquiv WF VA₀ WA₀ WF VA₁ WA₁ := by
  obtain ⟨M, L, hMem, hMatchEnd, hSeq⟩ := Q.exists_subseq_perm_regauged_tendsto hχ VF WF hF
  have hEnd₀' : IsMultiBlockGroundSpace (P.interaction (0 : unitInterval)) A₀ := by
    change IsMultiBlockGroundSpace (P.interaction 0) A₀; rw [P.interaction_zero]; exact hEnd₀
  have hEnd₁' : IsMultiBlockGroundSpace (P.interaction (1 : unitInterval)) A₁ := by
    change IsMultiBlockGroundSpace (P.interaction 1) A₁; rw [P.interaction_one]; exact hEnd₁
  have hL0 := hMatchEnd 0 hD₀ hA₀Norm hA₀Sep hEnd₀' hAct₀
  have hL1 := hMatchEnd 1 hD₁ hA₁Norm hA₁Sep hEnd₁' hAct₁
  obtain ⟨Llen, hLpos, hSpan₀⟩ :=
    exists_positive_wordTupleSpanTop_of_isNormal_blocks hD₀ hA₀Norm hA₀Sep
  have hAct0Mem : actionLMatrix WF VA₀ WA₀ ∈ MultiBlockCoupledPentagonLocus F :=
    actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_exact_action VF WF hF hAct₀ hA₀Norm hD₀
      hFmove hLpos hSpan₀
  obtain ⟨hMeL0, hDimL0⟩ :=
    hasNonzeroMultiBlockGlobalDim_of_permGaugeEquiv hN hMe₀ hAct0Mem hL0 hDim₀
  have h10 :=
    multiBlockLSymbolPermGaugeEquiv_endpoints_of_permuted_regauged_subsequence_path_of_nonzeroDim
      hN M L (hMem F hFmove) hMeL0 hDimL0 hSeq
  exact (multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mp
    ((hL0.symm.trans h10.symm).trans hL1)
end OffHaarPathAndPhaseInvariance
end MPSTensor.MPOSymmetry
