/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockCanonicalRigidity
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockNonHaarYangLeeCounterexample

/-!
# Off-Haar local Ocneanu rigidity, orbit clopenness, and phase invariance for Yang–Lee Fibonacci

Applies `FusionMultiBlockCanonicalRigidity` to the non-unitary, non-Haar Yang–Lee Fibonacci
coupled-pentagon solution `(yangLeeFSymbols, yangLeeLSymbols)`:

1. `canonicalMultiBlockGlobalDim_yangLeeLSymbols`: exact evaluation
   `λ_0(yangLeeLSymbols) = λ_1(yangLeeLSymbols) = (5 - √5) / 2`.
2. `hasNonzeroMultiBlockGlobalDim_yangLeeLSymbols`: nonvanishing canonical global dimension
   despite `¬ HasMultiBlockHaarCointegral yangLeeLSymbols` and
   `¬ IsUnitarizableMultiBlockLSymbol yangLeeLSymbols`.
3. `exists_open_nhds_multiBlockGaugeEquiv_yangLeeLSymbols` and
   `isClopen_multiBlockGaugeOrbit_yangLeeLSymbols`: unconditional off-Haar local Ocneanu rigidity
   and full `GL`-orbit clopenness inside `MultiBlockCoupledPentagonLocus yangLeeFSymbols`.
4. `actionLMatrixPermGaugeEquiv_endpoints_yangLeeLSymbols` and
   `exists_offHaar_rigid_multiBlockLSymbol_of_isFusionRing`: unconditional varying-bond phase
   invariance from a Yang–Lee endpoint and strict off-Haar rigidity witness.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 & 5 (lines 517–605, 1240–1331,
1551–1650); Etingof–Nikshych–Ostrik 2005, §2 & Thm. 2.28.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section
open Filter Topology MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix
namespace MPSTensor.MPOSymmetry

section YangLeeOffHaarRigidity

private theorem hMe_fibonacci :
    ∀ x y : Fin 2, fibonacciFusionTable 0 x y = if x = y then 1 else 0 := by decide

private theorem fib_sub_yl {u v t : Fin 2} (p₁ p₂ : Fin (fibonacciFusionTable u v t)) : p₁ = p₂ :=
  Fin.ext (by have h : fibonacciFusionTable u v t ≤ 1 := (by revert u v t; decide); omega)

private theorem yangLeeGoldenRatio_sq_c :
    (yangLeeGoldenRatio : ℂ) ^ 2 = (yangLeeGoldenRatio : ℂ) + 1 := by
  have hreal : yangLeeGoldenRatio ^ 2 = yangLeeGoldenRatio + 1 := by
    unfold yangLeeGoldenRatio
    have hsq : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith
  exact_mod_cast hreal

private theorem yangLeeGoldenRatio_ne_zero_c : (yangLeeGoldenRatio : ℂ) ≠ 0 := by
  have hpos : 0 < yangLeeGoldenRatio := by
    unfold yangLeeGoldenRatio
    have h5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

private theorem trace_inv_one_by_one_yl {m : ℕ} (hm : m = 1) (A : Matrix (Fin m) (Fin m) ℂ)
    (v : ℂ) (hv : v ≠ 0) (hA : ∀ i j, A i j = v) : (A⁻¹).trace = v⁻¹ := by
  subst hm
  have hinv : A * (Matrix.of fun (_ _ : Fin 1) ↦ v⁻¹) = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, hA, mul_inv_cancel₀ hv]
  rw [Matrix.inv_eq_right_inv hinv]; simp [Matrix.trace]

/-- **Exact canonical global dimension of Yang–Lee Fibonacci:**
`λ_0(yangLeeLSymbols) = λ_1(yangLeeLSymbols) = (5 - √5) / 2`. -/
theorem canonicalMultiBlockGlobalDim_yangLeeLSymbols
    (hMe : ∀ x y : Fin 2, fibonacciFusionTable 0 x y = if x = y then 1 else 0) (t : Fin 2) :
    canonicalMultiBlockGlobalDim isFusionRing_fibonacciFusionTable hMe yangLeeLSymbols t =
      (((5 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
  have hinv : canonicalMultiBlockInv yangLeeLSymbols = yangLeeLSymbolsInv :=
    canonicalMultiBlockInv_eq yangLeeLSymbols_mul_inv yangLeeLSymbolsInv_mul
  have hphi := yangLeeGoldenRatio_sq_c
  have hphi_ne := yangLeeGoldenRatio_ne_zero_c
  have h3phi : (3 : ℂ) - (yangLeeGoldenRatio : ℂ) = (((5 - Real.sqrt 5) / 2 : ℝ) : ℂ) := by
    push_cast [yangLeeGoldenRatio]; ring
  have hGval : ∀ (c x u : Fin 2) (hc : fibonacciFusionTable c x u = 1)
      (w : ℂ) (hw : w ≠ 0),
      (∀ (i j : Fin (fibonacciFusionTable c x u)),
        canonicalMultiBlockGram isFusionRing_fibonacciFusionTable hMe
          yangLeeLSymbols c x u i j = w) →
      (canonicalMultiBlockCointegralWeight isFusionRing_fibonacciFusionTable hMe
        yangLeeLSymbols c x u).trace = w⁻¹ := fun c x u hc w hw hG ↦
    trace_inv_one_by_one_yl hc _ w hw hG
  have hU000 : (canonicalMultiBlockCointegralWeight isFusionRing_fibonacciFusionTable hMe
      yangLeeLSymbols 0 0 0).trace = 1 := by
    refine (hGval 0 0 0 (by decide) 1 one_ne_zero fun i j ↦ ?_).trans (by norm_num)
    simp only [canonicalMultiBlockGram, hinv, Matrix.mul_apply, multiBlockPairB, multiBlockPairC,
      yangLeeLSymbols_apply, yangLeeLSymbolsInv_apply]
    rw [Finset.sum_eq_single ⟨0, by decide⟩ (fun k _ hk ↦ (hk (fib_sub_yl k _)).elim) (by simp)]
    simp
  have hU011 : (canonicalMultiBlockCointegralWeight isFusionRing_fibonacciFusionTable hMe
      yangLeeLSymbols 0 1 1).trace = 1 := by
    refine (hGval 0 1 1 (by decide) 1 one_ne_zero fun i j ↦ ?_).trans (by norm_num)
    simp only [canonicalMultiBlockGram, hinv, Matrix.mul_apply, multiBlockPairB, multiBlockPairC,
      yangLeeLSymbols_apply, yangLeeLSymbolsInv_apply]
    rw [Finset.sum_eq_single ⟨0, by decide⟩ (fun k _ hk ↦ (hk (fib_sub_yl k _)).elim) (by simp)]
    simp
  have hU101 : (canonicalMultiBlockCointegralWeight isFusionRing_fibonacciFusionTable hMe
      yangLeeLSymbols 1 0 1).trace = 1 := by
    refine (hGval 1 0 1 (by decide) 1 one_ne_zero fun i j ↦ ?_).trans (by norm_num)
    simp only [canonicalMultiBlockGram, hinv, Matrix.mul_apply, multiBlockPairB, multiBlockPairC,
      yangLeeLSymbols_apply, yangLeeLSymbolsInv_apply]
    rw [Finset.sum_eq_single ⟨0, by decide⟩ (fun k _ hk ↦ (hk (fib_sub_yl k _)).elim) (by simp)]
    simp
  have hU110 : (canonicalMultiBlockCointegralWeight isFusionRing_fibonacciFusionTable hMe
      yangLeeLSymbols 1 1 0).trace = 2 - (yangLeeGoldenRatio : ℂ) := by
    have htr := hGval 1 1 0 (by decide) ((yangLeeGoldenRatio : ℂ) ^ 2) (pow_ne_zero 2 hphi_ne)
      fun i j ↦ by
        simp only [canonicalMultiBlockGram, hinv, Matrix.mul_apply, multiBlockPairB,
          multiBlockPairC, yangLeeLSymbols_apply, yangLeeLSymbolsInv_apply]
        rw [Finset.sum_eq_single ⟨0, by decide⟩ (fun k _ hk ↦ (hk (fib_sub_yl k _)).elim) (by simp)]
        simp; ring
    rw [htr]; apply inv_eq_of_mul_eq_one_right
    linear_combination (2 - (yangLeeGoldenRatio : ℂ)) * hphi - hphi
  have hU111 : (canonicalMultiBlockCointegralWeight isFusionRing_fibonacciFusionTable hMe
      yangLeeLSymbols 1 1 1).trace = 1 - (yangLeeGoldenRatio : ℂ) := by
    have htr := hGval 1 1 1 (by decide) (-(yangLeeGoldenRatio : ℂ)) (neg_ne_zero.mpr hphi_ne)
      fun i j ↦ by
        simp only [canonicalMultiBlockGram, hinv, Matrix.mul_apply, multiBlockPairB,
          multiBlockPairC, yangLeeLSymbols_apply, yangLeeLSymbolsInv_apply]
        rw [Finset.sum_eq_single ⟨0, by decide⟩ (fun k _ hk ↦ (hk (fib_sub_yl k _)).elim) (by simp)]
        simp
    rw [htr]; apply inv_eq_of_mul_eq_one_right
    linear_combination hphi
  have hZero : ∀ c x u : Fin 2, fibonacciFusionTable c x u = 0 →
      (canonicalMultiBlockCointegralWeight isFusionRing_fibonacciFusionTable hMe
        yangLeeLSymbols c x u).trace = 0 := fun c x u h0 ↦ by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
  unfold canonicalMultiBlockGlobalDim
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [hU000, hU110, hZero 0 1 0 (by decide), hZero 1 0 0 (by decide), ← h3phi]; ring
  · rw [hU011, hU101, hU111, hZero 0 0 1 (by decide), ← h3phi]; ring

/-- `yangLeeLSymbols` satisfies `HasNonzeroMultiBlockGlobalDim` despite lying strictly outside
`HasMultiBlockHaarCointegral` and `IsUnitarizableMultiBlockLSymbol`. -/
theorem hasNonzeroMultiBlockGlobalDim_yangLeeLSymbols
    (hMe : ∀ x y : Fin 2, fibonacciFusionTable 0 x y = if x = y then 1 else 0) :
    HasNonzeroMultiBlockGlobalDim isFusionRing_fibonacciFusionTable hMe yangLeeLSymbols := by
  intro t
  rw [canonicalMultiBlockGlobalDim_yangLeeLSymbols hMe t]
  refine Complex.ofReal_ne_zero.mpr ?_
  have h5 : Real.sqrt 5 < 5 := by
    have hsq : Real.sqrt 5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 5]
  linarith

/-- Off-Haar local Ocneanu rigidity at `yangLeeLSymbols`. -/
theorem exists_open_nhds_multiBlockGaugeEquiv_yangLeeLSymbols :
    ∃ U : Set (MultiBlockLSymbols fibonacciFusionTable fibonacciFusionTable),
      IsOpen U ∧ yangLeeLSymbols ∈ U ∧
      ∀ L' ∈ U, MultiBlockCoupledPentagon yangLeeFSymbols L' →
        MultiBlockLSymbolGaugeEquiv L' yangLeeLSymbols :=
  exists_open_nhds_multiBlockGaugeEquiv_of_nonzeroDim isFusionRing_fibonacciFusionTable
    hMe_fibonacci ⟨yangLeeLSymbols_mem_coupledPentagonLocus,
      hasNonzeroMultiBlockGlobalDim_yangLeeLSymbols hMe_fibonacci⟩

/-- Full `GL`-orbit clopenness of `yangLeeLSymbols` inside
`MultiBlockCoupledPentagonLocus yangLeeFSymbols`. -/
theorem isClopen_multiBlockGaugeOrbit_yangLeeLSymbols :
    IsClopen { x : MultiBlockCoupledPentagonLocus yangLeeFSymbols |
      MultiBlockLSymbolGaugeEquiv x.1 yangLeeLSymbols } :=
  isClopen_multiBlockGaugeOrbit_of_nonzeroDim isFusionRing_fibonacciFusionTable hMe_fibonacci
    ⟨yangLeeLSymbols_mem_coupledPentagonLocus,
      hasNonzeroMultiBlockGlobalDim_yangLeeLSymbols hMe_fibonacci⟩

namespace MultiBlockFusionPointwiseNormalMPSGroundPath

/-- **Unconditional off-Haar varying-bond phase invariance at a Yang–Lee Fibonacci endpoint:**
along any `MultiBlockFusionPointwiseNormalMPSGroundPath 2 P` whose `t = 0` endpoint realizes
`yangLeeLSymbols`, the endpoint `actionLMatrix` families satisfy `ActionLMatrixPermGaugeEquiv`. -/
theorem actionLMatrixPermGaugeEquiv_endpoints_yangLeeLSymbols
    {d : ℕ} {χ : Fin 2 → ℕ} {D₀ D₁ : Fin 2 → ℕ} {M₁ : Fin 2 → Fin 2 → Fin 2 → ℕ}
    (hχ : ∀ a, 0 < χ a) (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {O : ∀ a : Fin 2, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (fibonacciFusionTable a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (fibonacciFusionTable a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin 2) × Fin (fibonacciFusionTable a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : MultiBlockFusionPointwiseNormalMPSGroundPath 2 P)
    {A₀ : ∀ x : Fin 2, MPSTensor d (D₀ x)} {A₁ : ∀ x : Fin 2, MPSTensor d (D₁ x)}
    (hA₀Norm : ∀ x, Kraus.IsNormal (A₀ x)) (hA₁Norm : ∀ x, Kraus.IsNormal (A₁ x))
    (hA₀Sep : BlocksNotGaugePhaseEquiv A₀) (hA₁Sep : BlocksNotGaugePhaseEquiv A₁)
    (hEnd₀ : IsMultiBlockGroundSpace h₀ A₀) (hEnd₁ : IsMultiBlockGroundSpace h₁ A₁)
    {VA₀ : ∀ a x y, Fin (fibonacciFusionTable a x y) → Matrix (Fin (D₀ y)) (Fin (χ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (fibonacciFusionTable a x y) → Matrix (Fin (χ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {VA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (hAct₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A₀ x))
      (fun q : (y : Fin 2) × Fin (fibonacciFusionTable a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hAct₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A₁ x))
      (fun q : (y : Fin 2) × Fin (M₁ a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hFmove : SatisfiesFusionSynthesisFMove WF yangLeeFSymbols)
    (hYL₀ : actionLMatrix WF VA₀ WA₀ = yangLeeLSymbols) :
    ActionLMatrixPermGaugeEquiv WF VA₀ WA₀ WF VA₁ WA₁ :=
  Q.actionLMatrixPermGaugeEquiv_endpoints_of_nonzeroDim hχ hD₀ hD₁ VF WF hF hA₀Norm hA₁Norm hA₀Sep
    hA₁Sep hEnd₀ hEnd₁ hAct₀ hAct₁ isFusionRing_fibonacciFusionTable hMe_fibonacci hFmove
    (hYL₀ ▸ hasNonzeroMultiBlockGlobalDim_yangLeeLSymbols hMe_fibonacci)

end MultiBlockFusionPointwiseNormalMPSGroundPath

/-- **Strict off-Haar local Ocneanu rigidity witness:** there exists a rank-2 fusion ring
(`fibonacciFusionTable`) and a coupled-pentagon solution (`yangLeeLSymbols`) that carries neither
`HasMultiBlockHaarCointegral` nor unitarizability, yet has nonvanishing canonical global dimension
and a clopen `GL`-orbit in `MultiBlockCoupledPentagonLocus`. -/
theorem exists_offHaar_rigid_multiBlockLSymbol_of_isFusionRing :
    ∃ (r s : ℕ) (Nf : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ)
      (e : Fin r) (dual : Fin r → Fin r)
      (F : FusionFSymbols Nf) (L : MultiBlockLSymbols Nf M)
      (hN : MPOTensor.IsFusionRing Nf e dual)
      (hMe : ∀ x y : Fin s, M e x y = if x = y then 1 else 0),
      L ∈ MultiBlockCoupledPentagonLocus F ∧
      ¬ HasMultiBlockHaarCointegral L ∧
      ¬ IsUnitarizableMultiBlockLSymbol L ∧
      HasNonzeroMultiBlockGlobalDim hN hMe L ∧
      IsClopen { x : MultiBlockCoupledPentagonLocus F | MultiBlockLSymbolGaugeEquiv x.1 L } :=
  ⟨2, 2, fibonacciFusionTable, fibonacciFusionTable, 0, id, yangLeeFSymbols, yangLeeLSymbols,
    isFusionRing_fibonacciFusionTable, hMe_fibonacci, yangLeeLSymbols_mem_coupledPentagonLocus,
    not_hasMultiBlockHaarCointegral_yangLeeLSymbols,
    not_isUnitarizableMultiBlockLSymbol_yangLeeLSymbols,
    hasNonzeroMultiBlockGlobalDim_yangLeeLSymbols hMe_fibonacci,
    isClopen_multiBlockGaugeOrbit_yangLeeLSymbols⟩
end YangLeeOffHaarRigidity
end MPSTensor.MPOSymmetry
