/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockFrobeniusReciprocity

/-!
# Canonical continuous `GL`-covariant multi-block matrix cointegral

Proves the structural, topological, and Hopf-algebraic properties of the canonical matrix
cointegral weight `\widetilde U_{c,x,t}(L)` and block global dimension `λ_t(L)` on the entire
coupled-pentagon locus `MultiBlockCoupledPentagonLocus F` of any fusion ring — with no unitarity,
positivity, or Haar-cointegral assumption:

1. `canonicalMultiBlockCointegralWeight_regauge` and `canonicalMultiBlockGlobalDim_regauge`:
   exact `GL`-covariance with zero scalar anomaly (`\widetilde U_{c,x,t}(G · L) =
   G_{c,x,t} * \widetilde U_{c,x,t}(L) * G_{c,x,t}⁻¹`) and exact `GL`-invariance of `λ_t(L)`.
2. `continuousAt_canonicalMultiBlockInv`, `continuousAt_canonicalMultiBlockCointegralWeight`,
   `continuousAt_canonicalMultiBlockGlobalDim`, and `continuousOn_canonicalMultiBlockGlobalDim`:
   continuity of the canonical inverse, weight matrices, and block global dimensions on all of
   `MultiBlockCoupledPentagonLocus F`.
3. `multiBlockMatTriplePartialTraceRight_coprodLeft`,
   `multiBlockMatPartialTraceRight_coprod_integral_canonical`,
   `multiBlockMatPartialTraceRight_coprod_canonical`, and `canonicalMultiBlockGlobalDim_eq_of_pos`:
   the exact unnormalized matrix cointegral identity
   `P_R^{\widetilde U(L)}(Δ^{ext}_{L,K}(X)) = multiBlockDiagScalar (z ↦ λ_z^{\widetilde U(L)}(X))`
   and automatic constancy `λ_t(L) = λ_z(L)` along every active transition `0 < M b t z`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §3 (`coupledpent`, lines 517–605);
Etingof–Nikshych–Ostrik 2005, Thm. 2.28.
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

section CanonicalCointegralProperties
variable {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
  {M : Fin r → Fin s → Fin s → ℕ} {e : Fin r} {dual : Fin r → Fin r}

private theorem sum_single_fc {α : Type*} [Fintype α] (a : α) (f : α → ℂ)
    (h : ∀ b, b ≠ a → f b = 0) : (∑ b, f b) = f a :=
  Finset.sum_eq_single a (fun b _ hb ↦ h b hb) (by simp)

private theorem sum_pull_dep3_fc {κ α : Type*} {β γ : α → Type*}
    [Fintype κ] [Fintype α] [∀ a, Fintype (β a)] [∀ a, Fintype (γ a)]
    (f : κ → (a : α) → β a → γ a → ℂ) :
    (∑ k, ∑ a, ∑ b, ∑ c, f k a b c) = ∑ a, ∑ b, ∑ c, ∑ k, f k a b c :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))

private theorem sum_pull_dep4_fc {κ α : Type*} {β γ δ : α → Type*}
    [Fintype κ] [Fintype α] [∀ a, Fintype (β a)] [∀ a, Fintype (γ a)]
    [∀ a, Fintype (δ a)] (f : κ → (a : α) → β a → γ a → δ a → ℂ) :
    (∑ k, ∑ a, ∑ b, ∑ c, ∑ d, f k a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ k, f k a b c d :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ sum_pull_dep3_fc _)

private theorem contAt_sum_fc {α ι : Type*} [TopologicalSpace α] {t : Finset ι}
    {f : ι → α → ℂ} {x : α} (hf : ∀ i ∈ t, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ t, f i y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Exact `GL`-covariance of `canonicalMultiBlockCointegralWeight` with zero scalar anomaly:
`\widetilde U_{c,x,t}(G · L) = G_{c,x,t} * \widetilde U_{c,x,t}(L) * G_{c,x,t}⁻¹`. -/
theorem canonicalMultiBlockCointegralWeight_regauge (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (G : ∀ a x y, GL (Fin (M a x y)) ℂ)
    (c : Fin r) (x t : Fin s) :
    canonicalMultiBlockCointegralWeight hN hMe (regaugeMultiBlockLSymbols G L) c x t =
      (G c x t).val * canonicalMultiBlockCointegralWeight hN hMe L c x t *
        ((G c x t)⁻¹).val := by
  choose K hLK hKL using hL.1
  let GM : MultiBlockBlockAlg M := fun d u v ↦ (G d u v).val
  let Gi : MultiBlockBlockAlg M := fun d u v ↦ ((G d u v)⁻¹).val
  let K' : MultiBlockLSymbolInv Nf M := fun a b u v ↦
    multiBlockFusDiag Nf GM a b u v *ₘ K a b u v *ₘ multiBlockSeqGauge Gi Gi a b u v
  have hGGi : GM * Gi = 1 := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Units.mul_inv _
  have hGiG : Gi * GM = 1 := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Units.inv_mul _
  have hLK' : ∀ a b u v, regaugeMultiBlockLSymbols G L a b u v *ₘ K' a b u v = 1 := by
    intro a b u v; dsimp only [K']; rw [regaugeMultiBlockLSymbols_eq_gauge_mul_diag]
    calc _ = multiBlockSeqGauge GM GM a b u v *ₘ (L a b u v *ₘ ((multiBlockFusDiag Nf Gi a b u v
          *ₘ multiBlockFusDiag Nf GM a b u v) *ₘ K a b u v)) *ₘ
          multiBlockSeqGauge Gi Gi a b u v := by simp only [Matrix.mul_assoc]; rfl
      _ = 1 := by rw [← multiBlockFusDiag_mul, hGiG, multiBlockFusDiag_one, Matrix.one_mul,
          hLK, Matrix.mul_one, multiBlockSeqGauge_mul, hGGi, multiBlockSeqGauge_one]
  have hKL' : ∀ a b u v, K' a b u v *ₘ regaugeMultiBlockLSymbols G L a b u v = 1 := by
    intro a b u v; dsimp only [K']; rw [regaugeMultiBlockLSymbols_eq_gauge_mul_diag]
    calc _ = multiBlockFusDiag Nf GM a b u v *ₘ (K a b u v *ₘ ((multiBlockSeqGauge Gi Gi a b u v
          *ₘ multiBlockSeqGauge GM GM a b u v) *ₘ L a b u v)) *ₘ
          multiBlockFusDiag Nf Gi a b u v := by simp only [Matrix.mul_assoc]; rfl
      _ = 1 := by rw [multiBlockSeqGauge_mul, hGiG, multiBlockSeqGauge_one, Matrix.one_mul,
          hKL, Matrix.mul_one, ← multiBlockFusDiag_mul, hGGi, multiBlockFusDiag_one]
  have hGramDual : ∀ a : Fin r,
      canonicalMultiBlockGram hN hMe (regaugeMultiBlockLSymbols G L) (dual a) x t =
        GM (dual a) x t * canonicalMultiBlockGram hN hMe L (dual a) x t * Gi (dual a) x t := by
    intro a; let ie : Fin (M e x x) := ⟨0, by rw [hMe]; simp⟩
    have hie : ∀ l : Fin (M e x x), l = ie := fun l ↦
      Fin.ext (by have := l.isLt; have h1 : M e x x = 1 := (by simp [hMe]); omega)
    have hge_mul : GM e x x ie ie * Gi e x x ie ie = 1 := by
      have h1 := congrFun (congrFun (Units.mul_inv (G e x x)) ie) ie
      rw [Matrix.mul_apply, sum_single_fc ie _ fun l hl ↦ absurd (hie l) hl] at h1
      simpa [GM, Gi] using h1
    have hCreg : multiBlockPairC hN hMe (regaugeMultiBlockLSymbols G L) a x t =
        (Gi e x x ie ie) •
          (GM a t x *ₘ multiBlockPairC hN hMe L a x t *ₘ (GM (dual a) x t)ᵀ) := by
      ext i j; simp only [multiBlockPairC, regaugeMultiBlockLSymbols, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext i'; arg 2; ext j'
        rw [sum_single_fc ie _ fun l hl ↦ absurd (hie l) hl]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        by dsimp only [GM, Gi, ie]; ring
    have hBreg : multiBlockPairB hN hMe K' a x t =
        (GM e x x ie ie) •
          ((Gi (dual a) x t)ᵀ *ₘ multiBlockPairB hN hMe K a x t *ₘ Gi a t x) := by
      ext j i; simp only [multiBlockPairB, K', Matrix.mul_apply, multiBlockFusDiag,
        multiBlockSeqGauge, Fintype.sum_sigma, Fintype.sum_prod_type]
      rw [sum_single_fc t _ fun z hz ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by simp [hz]]
      simp only [↓reduceDIte, Matrix.smul_apply, smul_eq_mul]
      have hinner : ∀ (i' : Fin (M a t x)) (j' : Fin (M (dual a) x t)),
          (∑ c', ∑ k', ∑ μ', (if hc : e = c' then
              if ⟨0, by rw [hN.apply_unit]; simp⟩ = hc ▸ μ' then GM e x x ie (hc ▸ k') else 0
            else 0) * K a (dual a) x x ⟨c', k', μ'⟩ ⟨t, i', j'⟩) =
          GM e x x ie ie * multiBlockPairB hN hMe K a x t j' i' := fun i' j' ↦ by
        rw [sum_single_fc e _ fun c' hc ↦ Finset.sum_eq_zero fun _ _ ↦
          Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hc]]
        simp only [↓reduceDIte]
        rw [sum_single_fc ie _ fun k' hk ↦ absurd (hie k') hk,
          sum_single_fc (⟨0, by rw [hN.apply_unit]; simp⟩ : Fin (Nf a (dual a) e)) _
            fun μ' hμ' ↦ by simp [Ne.symm hμ']]
        simp only [↓reduceIte]; rfl
      calc _ = ∑ i', ∑ j', GM e x x ie ie * multiBlockPairB hN hMe K a x t j' i' *
              (Gi a t x i' i * Gi (dual a) x t j' j) :=
            Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
              congrArg (· * _) (hinner i' j')
        _ = _ := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [canonicalMultiBlockGram_dual, canonicalMultiBlockGram_dual,
      canonicalMultiBlockInv_eq hLK hKL, canonicalMultiBlockInv_eq hLK' hKL', hBreg, hCreg,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hge_mul, one_smul]
    have hcancel : ((Gi (dual a) x t)ᵀ *ₘ multiBlockPairB hN hMe K a x t *ₘ Gi a t x) *ₘ
          (GM a t x *ₘ multiBlockPairC hN hMe L a x t *ₘ (GM (dual a) x t)ᵀ) =
        (Gi (dual a) x t)ᵀ *ₘ (multiBlockPairB hN hMe K a x t *ₘ
          multiBlockPairC hN hMe L a x t) *ₘ (GM (dual a) x t)ᵀ := by
      calc _ = (Gi (dual a) x t)ᵀ *ₘ multiBlockPairB hN hMe K a x t *ₘ
              ((Gi a t x *ₘ GM a t x) *ₘ multiBlockPairC hN hMe L a x t) *ₘ
              (GM (dual a) x t)ᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [show Gi a t x *ₘ GM a t x = 1 from Units.inv_mul (G a t x), Matrix.one_mul]
            simp only [Matrix.mul_assoc]
    rw [hcancel, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, Matrix.mul_assoc]
  have hGram : canonicalMultiBlockGram hN hMe (regaugeMultiBlockLSymbols G L) c x t =
      GM c x t * canonicalMultiBlockGram hN hMe L c x t * Gi c x t := by
    have haux : ∀ c' (_ : c' = c),
        canonicalMultiBlockGram hN hMe (regaugeMultiBlockLSymbols G L) c' x t =
          GM c' x t * canonicalMultiBlockGram hN hMe L c' x t * Gi c' x t →
        canonicalMultiBlockGram hN hMe (regaugeMultiBlockLSymbols G L) c x t =
          GM c x t * canonicalMultiBlockGram hN hMe L c x t * Gi c x t := by rintro _ rfl h; exact h
    exact haux (dual (dual c)) (hN.dual_dual c) (hGramDual (dual c))
  dsimp only [canonicalMultiBlockCointegralWeight]; refine Matrix.inv_eq_right_inv ?_; rw [hGram]
  calc (GM c x t * canonicalMultiBlockGram hN hMe L c x t * Gi c x t) *
        (GM c x t * canonicalMultiBlockCointegralWeight hN hMe L c x t * Gi c x t)
      = GM c x t * (canonicalMultiBlockGram hN hMe L c x t *
        ((Gi c x t * GM c x t) * canonicalMultiBlockCointegralWeight hN hMe L c x t)) *
        Gi c x t := by simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [show Gi c x t * GM c x t = 1 from Units.inv_mul (G c x t), Matrix.one_mul,
          canonicalMultiBlockGram_mul_cointegralWeight hN hMe hL c x t, Matrix.mul_one]
        exact Units.mul_inv (G c x t)

/-- Exact `GL`-invariance of `canonicalMultiBlockGlobalDim`. -/
theorem canonicalMultiBlockGlobalDim_regauge (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F)
    (G : ∀ a x y, GL (Fin (M a x y)) ℂ) (t : Fin s) :
    canonicalMultiBlockGlobalDim hN hMe (regaugeMultiBlockLSymbols G L) t =
      canonicalMultiBlockGlobalDim hN hMe L t :=
  Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun x _ ↦ by
    rw [canonicalMultiBlockCointegralWeight_regauge hN hMe hL G c x t, Matrix.trace_mul_cycle,
      Units.inv_mul (G c x t), Matrix.one_mul]

private theorem continuousAt_matrix_inv_entry_fc {α ι : Type*} [TopologicalSpace α]
    [Fintype ι] [DecidableEq ι] {A : α → Matrix ι ι ℂ} {x : α}
    (hA : ContinuousAt A x) (hdet : (A x).det ≠ 0) (i j : ι) :
    ContinuousAt (fun y ↦ (A y)⁻¹ i j) x := by
  have hEq : (fun y ↦ (A y)⁻¹ i j) = fun y ↦ (A y).det⁻¹ * (A y).adjugate i j :=
    funext fun y ↦ by simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hEq]
  refine (((continuous_id.matrix_det.continuousAt).comp hA).inv₀ hdet).mul ?_
  have hadj : Continuous (fun B : Matrix ι ι ℂ ↦ B.adjugate i j) := by
    simp only [Matrix.adjugate_apply]
    exact (continuous_id.matrix_updateRow j continuous_const).matrix_det
  exact hadj.continuousAt.comp hA

/-- Continuity of `canonicalMultiBlockInv` at every invertible `L`. -/
theorem continuousAt_canonicalMultiBlockInv {L : MultiBlockLSymbols Nf M}
    (hInv : IsInvertibleMultiBlockLSymbol L) (a b : Fin r) (x y : Fin s)
    (p : FusionActionMultiplicity Nf M a b x y) (q : SequentialActionMultiplicity M a b x y) :
    ContinuousAt (fun L' : MultiBlockLSymbols Nf M ↦
      canonicalMultiBlockInv L' a b x y p q) L := by
  have hcard : Fintype.card (FusionActionMultiplicity Nf M a b x y) =
      Fintype.card (SequentialActionMultiplicity M a b x y) := by
    simpa only [FusionActionMultiplicity, SequentialActionMultiplicity, Fintype.card_sigma,
      Fintype.card_prod, Fintype.card_fin] using
      card_multiBlockFusionAction_eq_seq_of_isInvertible hInv a b x y
  let eqv := Fintype.equivOfCardEq hcard
  let toSq : MultiBlockLSymbols Nf M → Matrix (SequentialActionMultiplicity M a b x y) _ ℂ :=
    fun L' ↦ Matrix.of fun r₁ r₂ ↦ L' a b x y r₁ (eqv.symm r₂)
  have htoSq : Continuous toSq := continuous_pi fun r₁ ↦ continuous_pi fun r₂ ↦ by
    change Continuous (fun L' : MultiBlockLSymbols Nf M ↦ L' a b x y r₁ (eqv.symm r₂))
    fun_prop
  obtain ⟨K, hLK, _⟩ := hInv a b x y
  have hdet_ne : (toSq L).det ≠ 0 := fun h0 ↦ by
    let B : Matrix (SequentialActionMultiplicity M a b x y) _ ℂ :=
      fun r₁ r₂ ↦ K (eqv.symm r₁) r₂
    have hmul : toSq L * B = 1 :=
      (Matrix.ext fun r₁ r₂ ↦ eqv.symm.sum_comp (fun u ↦ L a b x y r₁ u * K u r₂) :
        toSq L * B = L a b x y *ₘ K).trans hLK
    have hd := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at hd; exact zero_ne_one hd
  have hEq : (fun L' : MultiBlockLSymbols Nf M ↦ canonicalMultiBlockInv L' a b x y p q) =
      fun L' ↦ (toSq L')⁻¹ (eqv p) q := funext fun L' ↦ by
    simp only [canonicalMultiBlockInv, hcard, ↓reduceDIte]; rfl
  rw [hEq]; exact continuousAt_matrix_inv_entry_fc htoSq.continuousAt hdet_ne (eqv p) q

/-- Continuity of `canonicalMultiBlockCointegralWeight` at every
`L ∈ MultiBlockCoupledPentagonLocus F`. -/
theorem continuousAt_canonicalMultiBlockCointegralWeight (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (c : Fin r) (x t : Fin s) :
    ContinuousAt (fun L' ↦ canonicalMultiBlockCointegralWeight hN hMe L' c x t) L := by
  have hGcont : ContinuousAt (fun L' ↦ canonicalMultiBlockGram hN hMe L' c x t) L :=
    continuousAt_pi.mpr fun j₁ ↦ continuousAt_pi.mpr fun j₂ ↦ by
      simp only [canonicalMultiBlockGram, Matrix.mul_apply, multiBlockPairB, multiBlockPairC]
      exact contAt_sum_fc fun i _ ↦
        (continuousAt_canonicalMultiBlockInv hL.1 (dual c) (dual (dual c)) x x _ _).mul
          (show Continuous (fun L' : MultiBlockLSymbols Nf M ↦
            L' (dual c) (dual (dual c)) x x _ _) by fun_prop).continuousAt
  exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    continuousAt_matrix_inv_entry_fc hGcont
      (canonicalMultiBlockGram_det_ne_zero hN hMe hL c x t) i j

/-- Continuity of `canonicalMultiBlockGlobalDim` at every
`L ∈ MultiBlockCoupledPentagonLocus F`. -/
theorem continuousAt_canonicalMultiBlockGlobalDim (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) (t : Fin s) :
    ContinuousAt (fun L' ↦ canonicalMultiBlockGlobalDim hN hMe L' t) L := by
  simp only [canonicalMultiBlockGlobalDim, Matrix.trace, Matrix.diag_apply]
  exact contAt_sum_fc fun c _ ↦ contAt_sum_fc fun x _ ↦ contAt_sum_fc fun i _ ↦
    continuousAt_pi.mp (continuousAt_pi.mp
      (continuousAt_canonicalMultiBlockCointegralWeight hN hMe hL c x t) i) i

/-- `canonicalMultiBlockGlobalDim` is continuous on `MultiBlockCoupledPentagonLocus F`. -/
theorem continuousOn_canonicalMultiBlockGlobalDim (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0) (F : FusionFSymbols Nf) (t : Fin s) :
    ContinuousOn (fun L : MultiBlockLSymbols Nf M ↦ canonicalMultiBlockGlobalDim hN hMe L t)
      (MultiBlockCoupledPentagonLocus F) :=
  fun _ hL ↦ (continuousAt_canonicalMultiBlockGlobalDim hN hMe hL t).continuousWithinAt

/-- Intertwining of the matrix-weighted third-leg partial trace with `(Δ^{ext} ⊗ id)` for every
weight matrix family `U : MultiBlockBlockAlg M`. -/
theorem multiBlockMatTriplePartialTraceRight_coprodLeft (U : MultiBlockBlockAlg M)
    (L : MultiBlockLSymbols Nf M) (K : MultiBlockLSymbolInv Nf M) (P : MultiBlockExtPairAlg M) :
    multiBlockMatTriplePartialTraceRight U (multiBlockExtCoprodLeft L K P) =
      multiBlockExtCoprod L K (multiBlockMatPartialTraceRight U P) := by
  funext a b x; ext ⟨y, ⟨z, i, j⟩⟩ ⟨y', ⟨z', i', j'⟩⟩
  rw [multiBlockExtCoprod_apply]
  simp only [multiBlockMatTriplePartialTraceRight, multiBlockExtCoprodLeft,
    multiBlockMatPartialTraceRight]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ sum_pull_dep4_fc _).trans (sum_pull_dep4_fc _)]
  rw [Finset.sum_congr rfl fun _ _ ↦ sum_pull_dep4_fc _, sum_pull_dep4_fc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact Fourier inversion at the integral: `P_R^{\widetilde U(L)}(Δ^{ext}_{L,K}(Λ)) = 1`. -/
theorem multiBlockMatPartialTraceRight_coprod_integral_canonical (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) :
    multiBlockMatPartialTraceRight (canonicalMultiBlockCointegralWeight hN hMe L)
        (multiBlockExtCoprod L K (multiBlockIntegral e M)) = 1 := by
  have hL : L ∈ MultiBlockCoupledPentagonLocus F :=
    ⟨fun a b u v ↦ ⟨K a b u v, hLK a b u v, hKL a b u v⟩, hPent⟩
  funext a t; ext ⟨z₁, i₁⟩ ⟨z₂, i₂⟩
  simp only [multiBlockMatPartialTraceRight, Pi.one_apply, Matrix.one_apply]
  rw [sum_single_fc (dual a) _ fun c hc ↦ Finset.sum_eq_zero fun _ _ ↦
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp [hc]]
  rcases eq_or_ne z₁ z₂ with rfl | hz
  · rw [sum_single_fc z₁ _ fun x hx ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by
        rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp [Ne.symm hx]]
    obtain ⟨Ci, hCCi, _⟩ := exists_multiBlockPairC_inv hN hMe hL a z₁ t
    obtain ⟨Bi, hBBi, hBiB⟩ := exists_multiBlockPairB_inv hN hMe hLK hKL hPent a z₁ t
    calc _ = (multiBlockPairC hN hMe L a z₁ t *ₘ
              (canonicalMultiBlockCointegralWeight hN hMe L (dual a) z₁ t)ᵀ *ₘ
              multiBlockPairB hN hMe K a z₁ t) i₁ i₂ := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp only [↓reduceDIte]; ring
      _ = _ := by
          rw [canonicalMultiBlockCointegralWeight_dual_transpose hN hMe hLK hKL hPent a z₁ t hCCi
            hBBi, ← Matrix.mul_assoc (multiBlockPairC hN hMe L a z₁ t) Ci Bi, hCCi,
            Matrix.one_mul, hBiB, Matrix.one_apply]
          by_cases hi : i₁ = i₂ <;> simp [hi]
  · have hne : (⟨z₁, i₁⟩ : MultiBlockExtIdx M a t) ≠ ⟨z₂, i₂⟩ :=
      fun h0 ↦ hz (Sigma.mk.inj_iff.mp h0).1
    simp only [hne, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by
        rw [multiBlockExtCoprod_integral_apply hN hMe L K]
        rcases eq_or_ne z₁ x with rfl | h1 <;> simp [*, Ne.symm hz]

/-- **Exact canonical matrix cointegral identity on the entire coupled-pentagon locus:**
for every fusion ring `(Nf, e, dual)` with `M e x y = δ_{x,y}` and every invertible
coupled-pentagon solution `L ∈ MultiBlockCoupledPentagonLocus F` with inverse `K`,
`P_R^{\widetilde U(L)}(Δ^{ext}_{L,K}(X)) = multiBlockDiagScalar (z ↦ λ_z^{\widetilde U(L)}(X))`. -/
theorem multiBlockMatPartialTraceRight_coprod_canonical (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M} {K : MultiBlockLSymbolInv Nf M}
    (hLK : ∀ a b x y, L a b x y *ₘ K a b x y = 1)
    (hKL : ∀ a b x y, K a b x y *ₘ L a b x y = 1)
    (hPent : MultiBlockCoupledPentagon F L) (X : MultiBlockExtAlg M) :
    multiBlockMatPartialTraceRight (canonicalMultiBlockCointegralWeight hN hMe L)
        (multiBlockExtCoprod L K X) =
      multiBlockDiagScalar (fun z ↦
        multiBlockMatBlockTrace (canonicalMultiBlockCointegralWeight hN hMe L) z X) := by
  let U := canonicalMultiBlockCointegralWeight hN hMe L
  have hL : L ∈ MultiBlockCoupledPentagonLocus F :=
    ⟨fun a b u v ↦ ⟨K a b u v, hLK a b u v, hKL a b u v⟩, hPent⟩
  have hQ_eq : ∀ (a b : Fin r) (x y z₁ z₂ : Fin s)
      (j₁ : Fin (M b x z₁)) (j₂ : Fin (M b x z₂))
      (l₁ : Fin (M (dual a) y z₁)) (l₂ : Fin (M (dual a) y z₂)),
      (∑ c : Fin r, ∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
        ∑ μ : Fin (Nf b c (dual a)),
          L b c y z₁ ⟨x, j₁, k₁⟩ ⟨dual a, l₁, μ⟩ *
            K b c y z₂ ⟨dual a, l₂, μ⟩ ⟨x, j₂, k₂⟩) =
      if hz : z₁ = z₂ then if j₁ = hz ▸ j₂ then
        U (dual a) y z₁ (hz ▸ l₂) l₁ else 0 else 0 := by
    intro a b x y z₁ z₂ j₁ j₂ l₁ l₂
    let Q : Matrix (Fin (M (dual a) y z₁)) (Fin (M (dual a) y z₂)) ℂ := fun u₁ u₂ ↦
      ∑ c : Fin r, ∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
        ∑ μ : Fin (Nf b c (dual a)),
          L b c y z₁ ⟨x, j₁, k₁⟩ ⟨dual a, u₁, μ⟩ *
            K b c y z₂ ⟨dual a, u₂, μ⟩ ⟨x, j₂, k₂⟩
    have hCQB : multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ multiBlockPairB hN hMe K a y z₂ =
        fun i₁ i₂ ↦ if hz : z₁ = z₂ then
          if i₁ = hz ▸ i₂ ∧ j₁ = hz ▸ j₂ then 1 else 0 else 0 := by
      ext i₁ i₂
      have hco := congrFun (congrFun (congrFun (congrFun (congrFun
        (congrArg (multiBlockMatTriplePartialTraceRight U)
          (multiBlockExtCoprod_coassoc hLK hKL hPent (multiBlockIntegral e M)))
        a) b) x) ⟨y, ⟨z₁, i₁, j₁⟩⟩) ⟨y, ⟨z₂, i₂, j₂⟩⟩
      rw [multiBlockMatTriplePartialTraceRight_coprodLeft,
        multiBlockMatPartialTraceRight_coprod_integral_canonical hN hMe hLK hKL hPent,
        multiBlockExtCoprod_one hLK] at hco
      have hRHS : multiBlockMatTriplePartialTraceRight U
            (multiBlockExtCoprodRight L K (multiBlockExtCoprod L K (multiBlockIntegral e M)))
            a b x ⟨y, ⟨z₁, i₁, j₁⟩⟩ ⟨y, ⟨z₂, i₂, j₂⟩⟩ =
          (multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ
            multiBlockPairB hN hMe K a y z₂) i₁ i₂ := by
        simp only [multiBlockMatTriplePartialTraceRight, multiBlockExtCoprodRight]
        calc _ = ∑ c, ∑ u₂ : Fin (M (dual a) y z₂), ∑ u₁ : Fin (M (dual a) y z₁),
              multiBlockPairC hN hMe L a y z₁ i₁ u₁ *
                (∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
                  ∑ μ : Fin (Nf b c (dual a)),
                    L b c y z₁ ⟨x, j₁, k₁⟩ ⟨dual a, u₁, μ⟩ *
                      K b c y z₂ ⟨dual a, u₂, μ⟩ ⟨x, j₂, k₂⟩) *
                multiBlockPairB hN hMe K a y z₂ u₂ i₂ := Finset.sum_congr rfl fun c _ ↦ by
              rw [sum_single_fc y _ fun w hw ↦ Finset.sum_eq_zero fun _ _ ↦
                Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦
                  Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
                    Finset.sum_eq_zero fun _ _ ↦ by
                      rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp [Ne.symm hw])]
              have hfa : ∀ k₁ k₂,
                  (∑ f, ∑ μ, ∑ u₁, ∑ u₂, L b c y z₁ ⟨x, j₁, k₁⟩ ⟨f, u₁, μ⟩ *
                    multiBlockExtCoprod L K (multiBlockIntegral e M) a f y
                      ⟨y, ⟨z₁, i₁, u₁⟩⟩ ⟨y, ⟨z₂, i₂, u₂⟩⟩ *
                    K b c y z₂ ⟨f, u₂, μ⟩ ⟨x, j₂, k₂⟩) =
                  ∑ u₂, ∑ u₁, multiBlockPairC hN hMe L a y z₁ i₁ u₁ *
                    (∑ μ, L b c y z₁ ⟨x, j₁, k₁⟩ ⟨dual a, u₁, μ⟩ *
                      K b c y z₂ ⟨dual a, u₂, μ⟩ ⟨x, j₂, k₂⟩) *
                    multiBlockPairB hN hMe K a y z₂ u₂ i₂ := fun k₁ k₂ ↦ by
                rw [sum_single_fc (dual a) _ fun f hf ↦ Finset.sum_eq_zero fun _ _ ↦
                  Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
                    rw [multiBlockExtCoprod_integral_apply hN hMe L K]; simp [hf]]
                rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
                refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
                  (Finset.sum_congr rfl fun _ _ ↦ by
                    simp_rw [multiBlockExtCoprod_integral_apply hN hMe L K]
                    simp only [↓reduceDIte, Finset.mul_sum, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun _ _ ↦ by ring)
              simp_rw [hfa, Finset.mul_sum]
              rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              simp only [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = _ := by
              rw [Finset.sum_comm]; simp only [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
              rw [Finset.sum_comm, Finset.sum_mul]
              exact Finset.sum_congr rfl fun u₁ _ ↦ by
                simp only [Q, Finset.mul_sum, Finset.sum_mul]
      rw [← hRHS, ← hco, Matrix.one_apply]
      rcases eq_or_ne z₁ z₂ with rfl | hz
      · simp only [↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq, true_and, Prod.mk.injEq]
      · simp [hz]
    obtain ⟨Ci, hCCi, hCiC⟩ := exists_multiBlockPairC_inv hN hMe hL a y z₁
    obtain ⟨Bi, hBBi, _⟩ := exists_multiBlockPairB_inv hN hMe hLK hKL hPent a y z₂
    have hQ : Q = Ci *ₘ (multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ
        multiBlockPairB hN hMe K a y z₂) *ₘ Bi := by
      simp only [Matrix.mul_assoc, hBBi, Matrix.mul_one]
      rw [← Matrix.mul_assoc Ci, hCiC, Matrix.one_mul]
    rcases eq_or_ne z₁ z₂ with rfl | hz
    · simp only [↓reduceDIte]
      rcases eq_or_ne j₁ j₂ with rfl | hj
      · simp only [↓reduceIte]
        have h1 : multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ
            multiBlockPairB hN hMe K a y z₁ = 1 := by
          rw [hCQB]; ext i₁ i₂; simp [Matrix.one_apply]
        have hUT := canonicalMultiBlockCointegralWeight_dual_transpose hN hMe hLK hKL hPent
          a y z₁ hCCi hBBi
        exact congrFun (congrFun ((by rw [hQ, h1, Matrix.mul_one] : Q = Ci *ₘ Bi).trans hUT.symm)
          l₁) l₂
      · simp only [hj, ↓reduceIte]
        have h0 : multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ
            multiBlockPairB hN hMe K a y z₁ = 0 := by
          rw [hCQB]; ext i₁ i₂; simp [hj]
        change Q l₁ l₂ = 0; rw [hQ, h0, Matrix.mul_zero, Matrix.zero_mul]; rfl
    · simp only [hz, ↓reduceDIte]
      have h0 : multiBlockPairC hN hMe L a y z₁ *ₘ Q *ₘ
          multiBlockPairB hN hMe K a y z₂ = 0 := by
        rw [hCQB]; ext i₁ i₂; simp [hz]
      change Q l₁ l₂ = 0; rw [hQ, h0, Matrix.mul_zero, Matrix.zero_mul]; rfl
  funext b x; ext ⟨z₁, j₁⟩ ⟨z₂, j₂⟩
  simp only [multiBlockMatPartialTraceRight, multiBlockExtCoprod_apply]
  have hLHS : (∑ c, ∑ y, ∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
        ∑ f, ∑ μ, ∑ l₁ : Fin (M f y z₁), ∑ l₂ : Fin (M f y z₂),
          L b c y z₁ ⟨x, j₁, k₁⟩ ⟨f, l₁, μ⟩ * X f y ⟨z₁, l₁⟩ ⟨z₂, l₂⟩ *
            K b c y z₂ ⟨f, l₂, μ⟩ ⟨x, j₂, k₂⟩) =
      ∑ f : Fin r, ∑ y : Fin s, ∑ l₁ : Fin (M f y z₁), ∑ l₂ : Fin (M f y z₂),
        X f y ⟨z₁, l₁⟩ ⟨z₂, l₂⟩ *
          (∑ c, ∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
            ∑ μ : Fin (Nf b c f), L b c y z₁ ⟨x, j₁, k₁⟩ ⟨f, l₁, μ⟩ *
              K b c y z₂ ⟨f, l₂, μ⟩ ⟨x, j₂, k₂⟩) := by
    have hpull : ∀ (c : Fin r) (y : Fin s),
        (∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
          ∑ f, ∑ μ, ∑ l₁ : Fin (M f y z₁), ∑ l₂ : Fin (M f y z₂),
            L b c y z₁ ⟨x, j₁, k₁⟩ ⟨f, l₁, μ⟩ * X f y ⟨z₁, l₁⟩ ⟨z₂, l₂⟩ *
              K b c y z₂ ⟨f, l₂, μ⟩ ⟨x, j₂, k₂⟩) =
        ∑ f, ∑ l₁ : Fin (M f y z₁), ∑ l₂ : Fin (M f y z₂), X f y ⟨z₁, l₁⟩ ⟨z₂, l₂⟩ *
          (∑ k₁ : Fin (M c y x), ∑ k₂ : Fin (M c y x), U c y x k₂ k₁ *
            ∑ μ : Fin (Nf b c f), L b c y z₁ ⟨x, j₁, k₁⟩ ⟨f, l₁, μ⟩ *
              K b c y z₂ ⟨f, l₂, μ⟩ ⟨x, j₂, k₂⟩) := fun c y ↦ by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_comm)]
      rw [Finset.sum_congr rfl fun _ _ ↦ sum_pull_dep3_fc _, sum_pull_dep3_fc]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hpull]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ sum_pull_dep3_fc _, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hLHS]
  let dPerm : Equiv.Perm (Fin r) := ⟨dual, dual, hN.dual_dual, hN.dual_dual⟩
  rw [← Equiv.sum_comp dPerm]
  simp only [dPerm, Equiv.coe_fn_mk, hQ_eq, multiBlockDiagScalar]
  rcases eq_or_ne z₁ z₂ with rfl | hz
  · simp only [↓reduceDIte]
    rcases eq_or_ne j₁ j₂ with rfl | hj
    · simp only [↓reduceIte, multiBlockMatBlockTrace]
      conv_rhs => rw [← Equiv.sum_comp dPerm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · simp [hj]
  · simp [hz]

/-- **Automatic constancy of `canonicalMultiBlockGlobalDim` along active transitions:**
whenever `0 < M b t z` for `L ∈ MultiBlockCoupledPentagonLocus F`, `λ_t(L) = λ_z(L)`. -/
theorem canonicalMultiBlockGlobalDim_eq_of_pos (hN : IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} {L : MultiBlockLSymbols Nf M}
    (hL : L ∈ MultiBlockCoupledPentagonLocus F) {b : Fin r} {t z : Fin s} (hpos : 0 < M b t z) :
    canonicalMultiBlockGlobalDim hN hMe L t = canonicalMultiBlockGlobalDim hN hMe L z := by
  choose K hLK hKL using hL.1; let j₀ : Fin (M b t z) := ⟨0, hpos⟩
  have h := congrFun (congrFun (congrFun (congrFun
    (multiBlockMatPartialTraceRight_coprod_canonical hN hMe hLK hKL hL.2 1) b) t)
    ⟨z, j₀⟩) ⟨z, j₀⟩
  rw [show multiBlockExtCoprod L K 1 = 1 from
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ multiBlockExtCoprod_one hLK _ _ _] at h
  have hLHS : multiBlockMatPartialTraceRight (canonicalMultiBlockCointegralWeight hN hMe L)
        (1 : MultiBlockExtPairAlg M) b t ⟨z, j₀⟩ ⟨z, j₀⟩ =
      canonicalMultiBlockGlobalDim hN hMe L t := by
    simp only [multiBlockMatPartialTraceRight, canonicalMultiBlockGlobalDim, Pi.one_apply,
      Matrix.one_apply, Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun k₁ _ ↦ by
        rw [sum_single_fc k₁ _ fun _ hk ↦ by simp [Ne.symm hk]]; simp
  have hRHS : multiBlockDiagScalar (fun u ↦
        multiBlockMatBlockTrace (canonicalMultiBlockCointegralWeight hN hMe L) u 1)
        b t ⟨z, j₀⟩ ⟨z, j₀⟩ =
      canonicalMultiBlockGlobalDim hN hMe L z := by
    simp only [multiBlockDiagScalar, multiBlockMatBlockTrace, canonicalMultiBlockGlobalDim,
      Pi.one_apply, Matrix.one_apply, Matrix.trace, Matrix.diag_apply, ↓reduceDIte, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun l₁ _ ↦ by
        rw [sum_single_fc l₁ _ fun _ hl ↦ by simp [Ne.symm hl]]; simp
  exact hLHS.symm.trans (h.trans hRHS)
end CanonicalCointegralProperties
end MPSTensor.MPOSymmetry
