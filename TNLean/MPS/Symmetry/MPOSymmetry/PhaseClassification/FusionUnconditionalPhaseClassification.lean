/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionLocalOcneanuRigidity
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionSingleBlockOcneanuRigidity

/-!
# Unconditional fusion-category phase invariance and arbitrary-multiplicity classification

Combines general single-block local Ocneanu rigidity on `HaarCoupledPentagonLocus F`
(`FusionSingleBlockOcneanuRigidity`) with varying-bond regauged-subsequence convergence
(`FusionPointwisePhaseInvariance`) and the arbitrary-multiplicity mixed-endpoint parent-Hamiltonian
construction (`InjectivePhaseCapstone`, `FusionPointwisePhaseClassification`):

1. **Fusion-ring multiplicities and automatic unitary gauge upgrade:**
   `eq_one_and_dual_eq_of_isFusionRing_pos`, `hasHaarCointegral_of_isFusionRing_pos_unitarizable`,
   `exists_unitaryGauge_of_isUnitary_of_hasHaarCointegral`,
   `unitaryActionLMatrixGaugeEquiv_of_actionLMatrixGaugeEquiv_of_isUnitary`, and
   `isLeftCancellativeOnSupport_of_isFusionRing_eq_one`.
2. **Unconditional varying-bond phase invariance from ONE Haar/unitarizable endpoint:**
   `FusionPointwiseNormalMPSGroundPath.singleBlockLSymbolGaugeEquiv_endpoints_of_hasHaarCointegral`
   and embedded-endpoint variants for fixed `F`, ambient normal pairwise-inequivalent MPOs, and any
   fusion ring with `∀ a, 0 < m a` and a unitarizable endpoint (no `LocallyRigidSingleBlockLSymbols`
   and no interior unitarity assumption).
3. **General arbitrary-multiplicity fixed-`F` bidirectional phase classification:**
   necessity (`actionLMatrixGaugeEquiv_of_hasHaarCointegral`,
   `actionLMatrixGaugeEquiv_of_isFusionRing_pos_unitarizable`,
   `unitaryActionLMatrixGaugeEquiv_of_isFusionRing_pos_isUnitary`), arbitrary-multiplicity
   sufficiency (`isSameFusionMPOPointwiseExactMPSPhaseWithF_of_fusion_lMatrix`), and complete
   bidirectional (`↔`) classification theorems for arbitrary fusion rings (`∀ a, 0 < m a`, both
   `UnitaryActionLMatrixGaugeEquiv` and `ActionLMatrixGaugeEquiv`, plus `m = 1` scalar-Gram).

**Scope restriction (single-block Haar/unitarizable actions, exact-MPS interior paths, and scalar
physical Gram in sufficiency):** Necessity applies to varying-bond pointwise-normal exact-MPS ground
paths whose `t = 0` endpoint carries `HasHaarCointegral` (automatically discharged for any
unitarizable positive-multiplicity fusion-ring action); sufficiency constructs the mixed-endpoint
parent path under scalar physical Gram and normalized dual/unit/cap data. Non-unitarizable
non-Haar coupled-pentagon solutions, multi-block Ocneanu rigidity, and beyond-MPS gapped
Hamiltonian necessity remain open. See `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 & 5 (`defphase`, lines 517–605 and
1240–1692); `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology ManyBody MPOTensor MPSTensor MPTensor
open TNLean.MPS.MPOPointwiseGroundPathClass (IsUniqueGroundLine)
open scoped BigOperators Matrix ComplexOrder MatrixOrder Kronecker

namespace MPSTensor.MPOSymmetry

local macro:70 lhs:term:70 " *ₘ " rhs:term:71 : term =>
  `(@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid $lhs $rhs)

/-! ### Fusion-ring multiplicities and automatic unitary gauge upgrade -/

section FusionRingAndUnitaryUpgrade

/-- **Automatic unit and dual multiplicities for positive fusion-ring actions:**
for any fusion ring `MPOTensor.IsFusionRing Nf e dual`, strictly positive action multiplicities
`∀ a, 0 < m a`, and an invertible single-block `L`-symbol, the multiplicities agree with the
Perron–Frobenius dimensions `perronFrobeniusDim Nf a`, forcing `m e = 1` and `m (dual a) = m a`. -/
theorem eq_one_and_dual_eq_of_isFusionRing_pos {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    {L : SingleBlockLSymbols Nf m} (hInv : IsInvertibleSingleBlockLSymbol L) :
    m e = 1 ∧ ∀ a : Fin r, m (dual a) = m a := by
  have hPF : ∀ a : Fin r, MPOTensor.perronFrobeniusDim Nf a = (m a : ℝ) := fun a ↦
    MPOTensor.perronFrobeniusDim_eq_of_pos_right_eigenvector
      (fun c ↦ Nat.cast_pos.mpr (hm c)) fun b ↦ by
        have hnat : ∑ c, Nf a b c * m c = m a * m b := by
          simpa [mul_comm] using card_fusionAction_eq_mul_of_isInvertible hInv a b
        exact_mod_cast hnat
  exact ⟨by exact_mod_cast (hPF e).symm.trans hN.perronFrobeniusDim_unit, fun a ↦ by
    exact_mod_cast (hPF (dual a)).symm.trans ((hN.perronFrobeniusDim_dual a).trans (hPF a))⟩

/-- Every unitarizable single-block `L`-symbol is invertible. -/
theorem isInvertibleSingleBlockLSymbol_of_isUnitarizable {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ} {L : SingleBlockLSymbols Nf m}
    (hU : IsUnitarizableSingleBlockLSymbol L) :
    IsInvertibleSingleBlockLSymbol L := by
  rcases hU with ⟨L₀, hU₀, G, rfl⟩
  let GM : SingleBlockBlockAlg m := fun c ↦ (G c).val
  let Ginv : SingleBlockBlockAlg m := fun c ↦ ((G c)⁻¹).val
  have hGGinv : GM * Ginv = 1 := funext fun c ↦ Units.mul_inv (G c)
  have hGinvG : Ginv * GM = 1 := funext fun c ↦ Units.inv_mul (G c)
  intro a b
  refine ⟨singleBlockFusDiag Nf GM a b *ₘ (L₀ a b)ᴴ *ₘ singleBlockSeqKron Ginv Ginv a b, ?_, ?_⟩
  · rw [regaugeSingleBlockLSymbols_eq_kron_mul_diag]
    calc _ = singleBlockSeqKron GM GM a b *ₘ
          (L₀ a b *ₘ (singleBlockFusDiag Nf Ginv a b *ₘ singleBlockFusDiag Nf GM a b) *ₘ
            (L₀ a b)ᴴ) *ₘ singleBlockSeqKron Ginv Ginv a b := by simp only [Matrix.mul_assoc]; rfl
      _ = 1 := by
          rw [← singleBlockFusDiag_mul, hGinvG, singleBlockFusDiag_one, Matrix.mul_one,
            (hU₀ a b).2, Matrix.mul_one, singleBlockSeqKron_mul, hGGinv, singleBlockSeqKron_one]
  · rw [regaugeSingleBlockLSymbols_eq_kron_mul_diag]
    calc _ = singleBlockFusDiag Nf GM a b *ₘ
          ((L₀ a b)ᴴ *ₘ (singleBlockSeqKron Ginv Ginv a b *ₘ singleBlockSeqKron GM GM a b) *ₘ
            L₀ a b) *ₘ singleBlockFusDiag Nf Ginv a b := by simp only [Matrix.mul_assoc]; rfl
      _ = 1 := by
          rw [singleBlockSeqKron_mul, hGinvG, singleBlockSeqKron_one, Matrix.mul_one, (hU₀ a b).1,
            Matrix.mul_one, ← singleBlockFusDiag_mul, hGGinv, singleBlockFusDiag_one]

/-- Every unitarizable coupled-pentagon solution for a fusion ring with strictly positive action
multiplicities `∀ a, 0 < m a` satisfies `HasHaarCointegral`. -/
theorem hasHaarCointegral_of_isFusionRing_pos_unitarizable {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ} {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    {F : FusionFSymbols Nf} {L : SingleBlockLSymbols Nf m}
    (hPent : SingleBlockCoupledPentagon F L) (hUnit : IsUnitarizableSingleBlockLSymbol L) :
    HasHaarCointegral L := by
  have ⟨hme, hdual_m⟩ := eq_one_and_dual_eq_of_isFusionRing_pos hN hm
    (isInvertibleSingleBlockLSymbol_of_isUnitarizable hUnit)
  exact hasHaarCointegral_of_isUnitarizable hN.isFusionUnit hme hN.frobenius_left hdual_m hPent
    hUnit

/-- **Automatic unitary gauge upgrade:** if `L₀` and `L₁ = regauge G L₀` are both unitary
single-block `L`-symbols, `L₀` satisfies `HasHaarCointegral`, and `0 < singleBlockDimSq m`,
then every gauge matrix `(G a).val` is automatically unitary. -/
theorem exists_unitaryGauge_of_isUnitary_of_hasHaarCointegral {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ} (hDpos : 0 < singleBlockDimSq m)
    {L₀ L₁ : SingleBlockLSymbols Nf m} (hU₀ : IsUnitarySingleBlockLSymbol L₀)
    (hHaar₀ : HasHaarCointegral L₀) (hU₁ : IsUnitarySingleBlockLSymbol L₁)
    (G : ∀ a : Fin r, GL (Fin (m a)) ℂ) (hreg : L₁ = regaugeSingleBlockLSymbols G L₀) :
    ∀ a : Fin r, (G a).val ∈ Matrix.unitaryGroup (Fin (m a)) ℂ := by
  let GM : SingleBlockBlockAlg m := fun c ↦ (G c).val
  let M : SingleBlockBlockAlg m := fun c ↦ ((G c)⁻¹).val
  let H : SingleBlockBlockAlg m := fun c ↦ M c * (M c)ᴴ
  have hMG : M * GM = 1 := funext fun c ↦ Units.inv_mul (G c)
  have hGM_H : (fun c ↦ (GM c)ᴴ) * (fun c ↦ (M c)ᴴ) = 1 := funext fun c ↦ by
    change (GM c)ᴴ * (M c)ᴴ = 1
    rw [← Matrix.conjTranspose_mul, show M c * GM c = 1 from Units.inv_mul (G c),
      Matrix.conjTranspose_one]
  have hCop : singleBlockCoprod L₀ (fun a b ↦ (L₀ a b)ᴴ) H = singleBlockSeqKron H H := by
    funext a b
    have h1 : L₁ a b *ₘ (L₁ a b)ᴴ = 1 := (hU₁ a b).2
    rw [hreg, regaugeSingleBlockLSymbols_eq_kron_mul_diag] at h1
    have hL1H : (singleBlockSeqKron GM GM a b *ₘ L₀ a b *ₘ singleBlockFusDiag Nf M a b)ᴴ =
        singleBlockFusDiag Nf (fun c ↦ (M c)ᴴ) a b *ₘ (L₀ a b)ᴴ *ₘ
          singleBlockSeqKron (fun c ↦ (GM c)ᴴ) (fun c ↦ (GM c)ᴴ) a b := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, singleBlockSeqKron_conjTranspose,
        singleBlockFusDiag_conjTranspose, Matrix.mul_assoc]
    rw [hL1H] at h1
    have h2 : singleBlockSeqKron M M a b *ₘ
        ((singleBlockSeqKron GM GM a b *ₘ L₀ a b *ₘ singleBlockFusDiag Nf M a b) *ₘ
          (singleBlockFusDiag Nf (fun c ↦ (M c)ᴴ) a b *ₘ (L₀ a b)ᴴ *ₘ
            singleBlockSeqKron (fun c ↦ (GM c)ᴴ) (fun c ↦ (GM c)ᴴ) a b)) *ₘ
        singleBlockSeqKron (fun c ↦ (M c)ᴴ) (fun c ↦ (M c)ᴴ) a b =
        singleBlockSeqKron H H a b := by
      rw [h1, Matrix.mul_one, singleBlockSeqKron_mul]; rfl
    calc singleBlockCoprod L₀ (fun a b ↦ (L₀ a b)ᴴ) H a b
        = (singleBlockSeqKron M M a b *ₘ singleBlockSeqKron GM GM a b) *ₘ
          (L₀ a b *ₘ (singleBlockFusDiag Nf M a b *ₘ singleBlockFusDiag Nf (fun c ↦ (M c)ᴴ) a b) *ₘ
            (L₀ a b)ᴴ) *ₘ
          (singleBlockSeqKron (fun c ↦ (GM c)ᴴ) (fun c ↦ (GM c)ᴴ) a b *ₘ
            singleBlockSeqKron (fun c ↦ (M c)ᴴ) (fun c ↦ (M c)ᴴ) a b) := by
          rw [singleBlockSeqKron_mul, hMG, singleBlockSeqKron_one, Matrix.one_mul,
            singleBlockSeqKron_mul, hGM_H, singleBlockSeqKron_one, Matrix.mul_one,
            ← singleBlockFusDiag_mul]; rfl
      _ = singleBlockSeqKron H H a b := by simp only [Matrix.mul_assoc] at h2 ⊢; exact h2
  have hpt := congrArg singleBlockPartialTraceRight hCop
  rw [hHaar₀.partialTraceRight_coprod (fun a b ↦ (hU₀ a b).2) H] at hpt
  have hptR : singleBlockPartialTraceRight (singleBlockSeqKron H H) =
      singleBlockBlockTraceState H • H := by
    funext a; ext i i'
    simp only [singleBlockPartialTraceRight, singleBlockSeqKron, singleBlockBlockTraceState,
      Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
    simp_rw [← Finset.mul_sum]
    have houter : (∑ b : Fin r, (m b : ℂ) * (H a i i' * ∑ j : Fin (m b), H b j j)) =
        (∑ b : Fin r, (m b : ℂ) * ∑ j : Fin (m b), H b j j) * H a i i' := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [houter, mul_assoc]
  rw [hptR] at hpt
  have hτne : singleBlockBlockTraceState H ≠ 0 := fun h0 ↦ by
    have hM0 : (fun c ↦ (M c)ᴴ) = (0 : SingleBlockBlockAlg m) :=
      singleBlockBlockTraceState_faithful hDpos
        (by rwa [show (fun c ↦ ((M c)ᴴ)ᴴ * (M c)ᴴ) = H from
          funext fun c ↦ by simp [H, Matrix.conjTranspose_conjTranspose]])
    obtain ⟨a₀, ha₀⟩ : ∃ a : Fin r, 0 < m a := by
      by_contra hall; push Not at hall
      have hz : singleBlockDimSq m = 0 := Finset.sum_eq_zero fun a _ ↦ by
        simp [Nat.eq_zero_of_le_zero (hall a)]
      omega
    have hMa : M a₀ = 0 := by
      rw [← Matrix.conjTranspose_conjTranspose (M a₀), show (M a₀)ᴴ = 0 from congrFun hM0 a₀,
        Matrix.conjTranspose_zero]
    have h01 : (0 : Matrix (Fin (m a₀)) (Fin (m a₀)) ℂ) = 1 := by
      rw [← Matrix.zero_mul (GM a₀), ← hMa]; exact Units.inv_mul (G a₀)
    simpa using congrFun (congrFun h01 ⟨0, ha₀⟩) ⟨0, ha₀⟩
  have hH1 : H = 1 := by
    have h1 := congrArg ((singleBlockBlockTraceState H)⁻¹ • ·) hpt
    simp only [smul_smul, inv_mul_cancel₀ hτne, one_smul] at h1; exact h1.symm
  intro a
  have hMH : (M a)ᴴ = (G a).val := by
    rw [← Matrix.one_mul (M a)ᴴ, ← Units.mul_inv (G a), Matrix.mul_assoc,
      show M a * (M a)ᴴ = 1 from congrFun hH1 a, Matrix.mul_one]
  rw [Matrix.mem_unitaryGroup_iff']
  calc (G a).valᴴ * (G a).val = M a * (G a).val := by
        rw [← hMH, Matrix.conjTranspose_conjTranspose]
    _ = 1 := Units.inv_mul (G a)

/-- Upgrades `ActionLMatrixGaugeEquiv` to `UnitaryActionLMatrixGaugeEquiv` between two unitary
single-block `L`-symbols whenever the first carries `HasHaarCointegral` and
`0 < singleBlockDimSq m`. -/
theorem unitaryActionLMatrixGaugeEquiv_of_actionLMatrixGaugeEquiv_of_isUnitary
    {r D₀ D₁ : ℕ} {χ₀ χ₁ : Fin r → ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    (hDpos : 0 < singleBlockDimSq m)
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
    (hU₀ : IsUnitarySingleBlockLSymbol (singleBlockActionLMatrix WF₀ VA₀ WA₀))
    (hHaar₀ : HasHaarCointegral (singleBlockActionLMatrix WF₀ VA₀ WA₀))
    (hU₁ : IsUnitarySingleBlockLSymbol (singleBlockActionLMatrix WF₁ VA₁ WA₁))
    (hEq : ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a)) :
    UnitaryActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) := by
  obtain ⟨G, hG⟩ := ((singleBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv WF₀ VA₀ WA₀
    WF₁ VA₁ WA₁).mpr hEq).symm
  have hUnitG := exists_unitaryGauge_of_isUnitary_of_hasHaarCointegral hDpos hU₀ hHaar₀ hU₁ G hG
  have hGinv_eq_H : ∀ a : Fin r, ((G a)⁻¹).val = (G a).valᴴ := fun a ↦ by
    have hmul : (G a).val * (G a).valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hUnitG a)
    rw [← Matrix.mul_one ((G a)⁻¹).val, ← hmul, ← Matrix.mul_assoc, Units.inv_mul (G a),
      Matrix.one_mul]
  let U : ∀ a (_ _ : Fin 1), Matrix.unitaryGroup (Fin (m a)) ℂ := fun a _ _ ↦
    ⟨((G a)⁻¹).val, by
      rw [hGinv_eq_H a, Matrix.mem_unitaryGroup_iff]
      change (G a).valᴴ * ((G a).valᴴ)ᴴ = 1
      rw [Matrix.conjTranspose_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp (hUnitG a)⟩
  have hGinvEq : singleBlockActionLMatrix WF₀ VA₀ WA₀ =
      regaugeSingleBlockLSymbols (fun a ↦ (G a)⁻¹) (singleBlockActionLMatrix WF₁ VA₁ WA₁) := by
    have hGinvG : (fun c ↦ ((G c)⁻¹).val) * (fun c ↦ (G c).val) = (1 : SingleBlockBlockAlg m) :=
      funext fun c ↦ Units.inv_mul (G c)
    funext a b
    rw [hG, regaugeSingleBlockLSymbols_eq_kron_mul_diag,
      regaugeSingleBlockLSymbols_eq_kron_mul_diag,
      show (fun c ↦ (((G c)⁻¹)⁻¹).val) = fun c ↦ (G c).val from funext fun c ↦ by simp]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (singleBlockSeqKron _ _ a b) (singleBlockSeqKron _ _ a b),
      singleBlockSeqKron_mul, hGinvG, singleBlockSeqKron_one, Matrix.one_mul,
      ← singleBlockFusDiag_mul, hGinvG, singleBlockFusDiag_one, Matrix.mul_one]
  refine ⟨U, fun a b c x y z i j k μ ↦ ?_⟩
  obtain rfl : x = 0 := Fin.eq_zero x; obtain rfl : y = 0 := Fin.eq_zero y
  obtain rfl : z = 0 := Fin.eq_zero z
  refine (congrFun (congrFun (congrFun (congrFun hGinvEq a) b) ⟨0, i, j⟩) ⟨c, k, μ⟩).trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun k' _ ↦
      by rw [show ((((G c)⁻¹)⁻¹).val) k' k = star ((U c 0 0 : Matrix _ _ ℂ) k k') by
          simp only [inv_inv, U, hGinv_eq_H c, Matrix.conjTranspose_apply, star_star]]; rfl)

/-- Any fusion ring `MPOTensor.IsFusionRing Nf e dual` with `∀ a, m a = 1` admitting an invertible
single-block `L`-symbol is automatically left-cancellative on support. -/
theorem isLeftCancellativeOnSupport_of_isFusionRing_eq_one {r : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ} {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, m a = 1)
    {L : SingleBlockLSymbols Nf m} (hInv : IsInvertibleSingleBlockLSymbol L) :
    IsLeftCancellativeOnSupport Nf m := by
  have hsum1 : ∀ x y : Fin r, ∑ z : Fin r, Nf x y z = 1 := fun x y ↦ by
    simpa [hm] using card_fusionAction_eq_mul_of_isInvertible hInv x y
  intro a b₁ b₂ c _ _ _ _ h₁ h₂
  by_contra hne
  have h1 : 1 ≤ Nf (dual a) c b₁ := by rw [← hN.frobenius_left]; omega
  have h2 : 1 ≤ Nf (dual a) c b₂ := by rw [← hN.frobenius_left]; omega
  have hpair : Nf (dual a) c b₁ + Nf (dual a) c b₂ ≤ ∑ z : Fin r, Nf (dual a) c z := by
    have hle := Finset.sum_le_sum_of_subset (f := fun z ↦ Nf (dual a) c z)
      (Finset.subset_univ ({b₁, b₂} : Finset (Fin r)))
    rwa [Finset.sum_pair hne] at hle
  rw [hsum1 (dual a) c] at hpair; omega

end FusionRingAndUnitaryUpgrade

/-! ### Unconditional varying-bond phase invariance from a single Haar/unitarizable endpoint -/

section UnconditionalInvariance

private theorem isNormal_rotatePhysical_isometry'' {d₀ d D : ℕ} {A : MPSTensor d₀ D}
    {E : Matrix (Fin d) (Fin d₀) ℂ} (hIso : Eᴴ * E = 1) (hA : Kraus.IsNormal A) :
    Kraus.IsNormal (rotatePhysical E A) := by
  obtain ⟨L, hL, hInj⟩ := hA; refine ⟨L, hL, ?_⟩
  have hstep : ∀ j : Fin d₀, A j = ∑ i : Fin d, star (E i j) • rotatePhysical E A i := fun j ↦ by
    simp only [rotatePhysical_apply, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    have hcol : ∀ k : Fin d₀, ∑ i : Fin d, star (E i j) * E i k = if j = k then 1 else 0 :=
      fun k ↦ by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hIso j) k
    simp only [← Finset.sum_smul, hcol, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hGen : ∀ (k : ℕ) (σ : Fin k → Fin d₀),
      Kraus.evalWord A (List.ofFn σ) ∈ Kraus.wordSpan (rotatePhysical E A) k := fun k ↦ by
    induction k with
    | zero => intro _; exact Submodule.subset_span ⟨Fin.elim0, by simp⟩
    | succ k ih =>
      intro σ; rw [List.ofFn_succ, Kraus.evalWord_cons, hstep (σ 0), Matrix.sum_mul]
      refine Submodule.sum_mem _ fun i _ ↦ by
        rw [Matrix.smul_mul]; refine Submodule.smul_mem _ _ ?_
        have hMul : ∀ Z ∈ Kraus.wordSpan (rotatePhysical E A) k,
            rotatePhysical E A i * Z ∈ Kraus.wordSpan (rotatePhysical E A) (k + 1) := by
          intro Z hZ; induction hZ using Submodule.span_induction with
          | mem _ hY =>
            obtain ⟨τ, rfl⟩ := hY
            exact Submodule.subset_span
              ⟨Fin.cons i τ, by simp [List.ofFn_succ, Kraus.evalWord_cons]⟩
          | zero => simp
          | add _ _ _ _ h₁ h₂ => rw [Matrix.mul_add]; exact Submodule.add_mem _ h₁ h₂
          | smul _ _ _ h₁ => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ h₁
        exact hMul _ (ih (fun j ↦ σ j.succ))
  rw [Kraus.IsNBlkInjective] at hInj ⊢
  exact eq_top_iff.mpr
    (hInj.symm.le.trans (Submodule.span_le.mpr (by rintro _ ⟨σ, rfl⟩; exact hGen L σ)))

namespace FusionPointwiseNormalMPSGroundPath

/-- **Unconditional varying-bond phase invariance from ONE Haar-cointegral endpoint:**
along any `FusionPointwiseNormalMPSGroundPath` whose realized `L`-symbols lie in
`SingleBlockCoupledPentagonLocus F`, if the `t = 0` endpoint satisfies `HasHaarCointegral`, then
both endpoints are gauge-equivalent — with NO `LocallyRigidSingleBlockLSymbols` assumption and NO
interior unitarity assumption. -/
theorem singleBlockLSymbolGaugeEquiv_endpoints_of_hasHaarCointegral
    {r d D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ : Fin r → ℕ} (hχ : ∀ a, 0 < χ a)
    {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : FusionPointwiseNormalMPSGroundPath P)
    {A₀ : MPSTensor d D₀} {A₁ : MPSTensor d D₁} (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
    (hEnd₀ : IsUniqueGroundLine h₀ A₀) (hEnd₁ : IsUniqueGroundLine h₁ A₁)
    {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ a * D₀)) ℂ}
    {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ a * D₀)) (Fin D₀) ℂ}
    {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ a * D₁)) ℂ}
    {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ a * D₁)) (Fin D₁) ℂ}
    (hAct₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A₀) (fun _ ↦ A₀) (VA₀ a) (WA₀ a))
    (hAct₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (O a) A₁) (fun _ ↦ A₁) (VA₁ a) (WA₁ a))
    {F : FusionFSymbols Nf}
    (hSub : RealizedSingleBlockLSymbols O WF m ⊆ SingleBlockCoupledPentagonLocus F)
    (hHaar₀ : HasHaarCointegral (singleBlockActionLMatrix WF VA₀ WA₀)) :
    SingleBlockLSymbolGaugeEquiv
      (singleBlockActionLMatrix WF VA₀ WA₀) (singleBlockActionLMatrix WF VA₁ WA₁) := by
  obtain ⟨Lpath, h0, h1, hReal, hSeq⟩ :=
    Q.exists_regauged_subsequence_path hχ VF WF hF hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁
  have hPentPath : ∀ t : unitInterval, Lpath t ∈ SingleBlockCoupledPentagonLocus F :=
    fun t ↦ hSub (hReal t)
  have hHaar0 : Lpath 0 ∈ HaarCoupledPentagonLocus F := ⟨hPentPath 0, h0.symm ▸ hHaar₀⟩
  let C : Set unitInterval := { t | SingleBlockLSymbolGaugeEquiv (Lpath t) (Lpath 0) }
  have hCopen : IsOpen C := isOpen_iff_mem_nhds.mpr fun t₀ ⟨G₀, hG₀⟩ ↦ by
    obtain ⟨U, hUopen, hLt₀, hUsub⟩ := exists_open_nhds_gaugeEquiv_of_mem_haarCoupledPentagon
      (hG₀.symm ▸ haarCoupledPentagon_regauge_invariant F G₀ hHaar0)
    by_contra hNot
    obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNot)
    obtain ⟨ρ, G, _, hTend⟩ := hSeq t₀ x hx
    obtain ⟨n, hn⟩ := (hTend.eventually (hUopen.mem_nhds hLt₀)).exists
    have hEq := hUsub _ hn (coupledPentagon_regauge_invariant F (G n) _ (hPentPath (x (ρ n)))).2
    exact hBad (ρ n) ((SingleBlockLSymbolGaugeEquiv.symm ⟨G n, rfl⟩).trans (hEq.trans ⟨G₀, hG₀⟩))
  have hCclosed : IsClosed C := IsSeqClosed.isClosed fun x t₀ hxC hxt₀ ↦ by
    obtain ⟨ρ, G, _, hTend⟩ := hSeq t₀ x hxt₀
    have hmem : Lpath t₀ ∈
        closure { L : SingleBlockLSymbols Nf m | SingleBlockLSymbolGaugeEquiv L (Lpath 0) } ∩
          SingleBlockCoupledPentagonLocus F :=
      ⟨mem_closure_of_tendsto hTend (Eventually.of_forall fun n ↦
          SingleBlockLSymbolGaugeEquiv.trans ⟨G n, rfl⟩ (hxC (ρ n))), hPentPath t₀⟩
    rwa [closure_orbit_inter_coupledPentagon_eq_of_mem_haar hHaar0] at hmem
  have h10 : SingleBlockLSymbolGaugeEquiv (Lpath 1) (Lpath 0) := by
    change (1 : unitInterval) ∈ C
    rw [IsClopen.eq_univ ⟨hCclosed, hCopen⟩ ⟨0, SingleBlockLSymbolGaugeEquiv.refl _⟩]; trivial
  rw [h0, h1] at h10; exact h10.symm

section EmbeddedInvariance

variable {r d₀ d₁ D₀ D₁ d : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ χ : Fin r → ℕ}
  (hχ : ∀ a, 0 < χ a) {Nf : Fin r → Fin r → Fin r → ℕ} {m : Fin r → ℕ}
  {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
  {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
  {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
  {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
  {O : ∀ a : Fin r, MPOTensor d (χ a)}
  (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
  (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
  (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
    (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
  {E₀ : Matrix (Fin d) (Fin d₀) ℂ} {E₁ : Matrix (Fin d) (Fin d₁) ℂ}
  (emb₀ : FusionEndpointEmbedding A₀ O₀ WF₀ O WF E₀)
  (emb₁ : FusionEndpointEmbedding A₁ O₁ WF₁ O WF E₁)
  {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
  (Q : FusionPointwiseNormalMPSGroundPath P)
  (hA₀ : Kraus.IsNormal A₀) (hA₁ : Kraus.IsNormal A₁)
  (hEnd₀ : IsUniqueGroundLine h₀ (rotatePhysical E₀ A₀))
  (hEnd₁ : IsUniqueGroundLine h₁ (rotatePhysical E₁ A₁))
  {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
  {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
  {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
  {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
  (hAct₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ ↦ A₀) (VA₀ a) (WA₀ a))
  (hAct₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ ↦ A₁) (VA₁ a) (WA₁ a))

include hχ VF hF emb₀ emb₁ Q hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁

/-- **Embedded varying-bond phase invariance from ONE Haar-cointegral endpoint (fixed `F`).** -/
theorem actionLMatrixGaugeEquiv_embedded_endpoints_of_hasHaarCointegral
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    (hHaar₀ : HasHaarCointegral (singleBlockActionLMatrix WF₀ VA₀ WA₀)) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) := by
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_action_lMatrix_eq hAct₀
  obtain ⟨VA₁', WA₁', hAct₁', hL₁'⟩ := emb₁.exists_exact_action_lMatrix_eq hAct₁
  have hEq' := Q.singleBlockLSymbolGaugeEquiv_endpoints_of_hasHaarCointegral hχ VF WF hF
    (isNormal_rotatePhysical_isometry'' emb₀.isometry hA₀)
    (isNormal_rotatePhysical_isometry'' emb₁.isometry hA₁)
    hEnd₀ hEnd₁ hAct₀' hAct₁'
    (realizedSingleBlockLSymbols_subset_coupledPentagon VF WF hF hFmove) (hL₀'.symm ▸ hHaar₀)
  rw [hL₀', hL₁'] at hEq'
  exact (singleBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁).mp hEq'

/-- **Embedded varying-bond phase invariance for normal pairwise gauge-phase-inequivalent ambient
MPOs (automatic `F`-symbols).** -/
theorem actionLMatrixGaugeEquiv_embedded_endpoints_of_isNormal_hasHaarCointegral
    (hO : ∀ a, Kraus.IsNormal (O a)) (hneO : MPSTensor.BlocksNotGaugePhaseEquiv O)
    (hHaar₀ : HasHaarCointegral (singleBlockActionLMatrix WF₀ VA₀ WA₀)) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_hasHaarCointegral hχ VF WF hF emb₀ emb₁
    hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁
    (satisfiesFusionSynthesisFMove_of_isNormal_separated hO hχ hneO VF WF hF) hHaar₀

/-- **Embedded varying-bond phase invariance for any fusion ring with `∀ a, 0 < m a` and a
unitarizable `t = 0` endpoint.** -/
theorem actionLMatrixGaugeEquiv_embedded_endpoints_of_isFusionRing_pos_unitarizable
    {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    (hUnit₀ : IsUnitarizableSingleBlockLSymbol (singleBlockActionLMatrix WF₀ VA₀ WA₀)) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) := by
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_action_lMatrix_eq hAct₀
  have hPent₀ : SingleBlockCoupledPentagon F (singleBlockActionLMatrix WF₀ VA₀ WA₀) := by
    rw [← hL₀']
    exact singleBlockCoupledPentagon_of_exact_action VF WF hF hFmove
      (isNormal_rotatePhysical_isometry'' emb₀.isometry hA₀) (NeZero.pos D₀) hAct₀'
  exact Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_hasHaarCointegral hχ VF WF hF emb₀ emb₁
    hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁ hFmove
    (hasHaarCointegral_of_isFusionRing_pos_unitarizable hN hm hPent₀ hUnit₀)

end EmbeddedInvariance

end FusionPointwiseNormalMPSGroundPath

end UnconditionalInvariance

/-! ### General arbitrary-multiplicity fixed-`F` necessity, sufficiency, and classification -/

section FixedFUnconditionalClassification

private theorem isUniqueGroundLine_parent_isometry' {d₀ d D : ℕ} [NeZero D]
    {A : MPSTensor d₀ D} {E : Matrix (Fin d) (Fin d₀) ℂ}
    (hIso : Eᴴ * E = 1) (hInj : Kraus.IsInjective A) :
    IsUniqueGroundLine (LinearMap.toMatrix' (parentInteraction (rotatePhysical E A) 2))
      (rotatePhysical E A) := by
  have hInj' := isInjective_kraus_isometry A E hIso hInj
  intro N hN; have : NeZero N := ⟨by omega⟩
  have hHpos : (Interaction.translationInvariant N
      (LinearMap.toMatrix' (parentInteraction (rotatePhysical E A) 2))).hamiltonian.PosSemidef :=
    Interaction.posSemidef_hamiltonian fun _ ↦ Matrix.LE.le.posSemidef
      (Interaction.translationInvariant_term_nonneg
        (posSemidef_toMatrix'_parentInteraction (rotatePhysical E A) 2).nonneg _)
  have hker := hamiltonian_translationInvariant_parent_groundSpace_eq_span_mpv
    (rotatePhysical E A) hInj' hN
  have h0mem : (0 : ℂ) ∈ spectrum ℂ (Interaction.translationInvariant N
      (LinearMap.toMatrix' (parentInteraction (rotatePhysical E A) 2))).hamiltonian := by
    rw [← Matrix.hasEigenvalue_toEuclideanLin_iff_mem_spectrum]
    obtain ⟨σ, hσ⟩ := exists_mpv_ne_zero_of_isInjective hInj' (by omega : 0 < N)
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := WithLp.toLp 2 (mpv (N := N) (rotatePhysical E A)))
      ⟨by rw [Module.End.mem_eigenspace_iff, zero_smul]
          exact LinearMap.mem_ker.mp (hker.symm ▸ Submodule.mem_span_singleton_self _),
       fun hz ↦ hσ (congrFun (congrArg WithLp.ofLp hz) σ)⟩
  refine ⟨0, h0mem, fun z hz ↦ (RCLike.nonneg_iff.mp (show (0 : ℂ) ≤ z from
    (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hHpos).2 hz)).1, ?_⟩
  rw [Complex.ofReal_zero, zero_smul, sub_zero]; exact hker

private theorem isUnitarizable_of_isUnitary {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} {L : SingleBlockLSymbols Nf m} (hU : IsUnitarySingleBlockLSymbol L) :
    IsUnitarizableSingleBlockLSymbol L :=
  ⟨L, hU, fun _ ↦ 1, funext fun a ↦ funext fun b ↦ by
    rw [regaugeSingleBlockLSymbols_eq_kron_mul_diag]
    change _ = singleBlockSeqKron 1 1 a b *ₘ L a b *ₘ singleBlockFusDiag Nf 1 a b
    rw [singleBlockSeqKron_one, singleBlockFusDiag_one, Matrix.one_mul, Matrix.mul_one]⟩

namespace IsSameFusionMPOPointwiseExactMPSPhaseWithF

section FixedFNecessity

variable {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin r → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {m : Fin r → ℕ}
  {A₀ : MPSTensor d₀ D₀} {A₁ : MPSTensor d₁ D₁}
  {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
  {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
  {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
  {VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ}
  {WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ}
  {VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ}
  {WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ}
  (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
  (hAct₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ ↦ A₀) (VA₀ a) (WA₀ a))
  (hAct₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ ↦ A₁) (VA₁ a) (WA₁ a))

include hInj₀ hInj₁ hAct₀ hAct₁

/-- **Unconditional fixed-`F` phase necessity from ONE Haar-cointegral endpoint.** -/
theorem actionLMatrixGaugeEquiv_of_hasHaarCointegral
    (hHaar₀ : HasHaarCointegral (singleBlockActionLMatrix WF₀ VA₀ WA₀))
    (hPhase : IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) := by
  rcases hPhase with ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  exact Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_hasHaarCointegral hχ VF WF hF emb₀ emb₁
    hInj₀.isNormal hInj₁.isNormal (isUniqueGroundLine_parent_isometry' emb₀.isometry hInj₀)
    (isUniqueGroundLine_parent_isometry' emb₁.isometry hInj₁) hAct₀ hAct₁ hFmove hHaar₀

/-- **Unconditional fixed-`F` phase necessity for arbitrary fusion rings and arbitrary strictly
positive action multiplicities `∀ a, 0 < m a`** (unitarizable `t = 0` endpoint). -/
theorem actionLMatrixGaugeEquiv_of_isFusionRing_pos_unitarizable
    {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    (hUnit₀ : IsUnitarizableSingleBlockLSymbol (singleBlockActionLMatrix WF₀ VA₀ WA₀))
    (hPhase : IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) := by
  rcases hPhase with ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  exact Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_isFusionRing_pos_unitarizable hχ VF WF hF
    emb₀ emb₁ hInj₀.isNormal hInj₁.isNormal
    (isUniqueGroundLine_parent_isometry' emb₀.isometry hInj₀)
    (isUniqueGroundLine_parent_isometry' emb₁.isometry hInj₁) hAct₀ hAct₁ hN hm hFmove hUnit₀

/-- **Unconditional fixed-`F` unitary gauge necessity for arbitrary fusion rings and arbitrary
strictly positive multiplicities `∀ a, 0 < m a`** with unitary endpoint `L`-symbols. -/
theorem unitaryActionLMatrixGaugeEquiv_of_isFusionRing_pos_isUnitary
    {e : Fin r} {dual : Fin r → Fin r}
    (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    (hU₀ : IsUnitarySingleBlockLSymbol (singleBlockActionLMatrix WF₀ VA₀ WA₀))
    (hU₁ : IsUnitarySingleBlockLSymbol (singleBlockActionLMatrix WF₁ VA₁ WA₁))
    (hPhase : IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁) :
    UnitaryActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) := by
  rcases hPhase with ⟨d, χ, hχ, O, VF, WF, hF, hFmove, E₀, E₁, ⟨emb₀⟩, ⟨emb₁⟩, P, ⟨Q⟩⟩
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_action_lMatrix_eq hAct₀
  have hPent₀ : SingleBlockCoupledPentagon F (singleBlockActionLMatrix WF₀ VA₀ WA₀) := by
    rw [← hL₀']
    exact singleBlockCoupledPentagon_of_exact_action VF WF hF hFmove
      (isNormal_rotatePhysical_isometry'' emb₀.isometry hInj₀.isNormal) (NeZero.pos D₀) hAct₀'
  have hHaar₀ := hasHaarCointegral_of_isFusionRing_pos_unitarizable hN hm hPent₀
    (isUnitarizable_of_isUnitary hU₀)
  have hEq := Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_hasHaarCointegral hχ VF WF hF
    emb₀ emb₁ hInj₀.isNormal hInj₁.isNormal
    (isUniqueGroundLine_parent_isometry' emb₀.isometry hInj₀)
    (isUniqueGroundLine_parent_isometry' emb₁.isometry hInj₁) hAct₀ hAct₁ hFmove hHaar₀
  exact unitaryActionLMatrixGaugeEquiv_of_actionLMatrixGaugeEquiv_of_isUnitary
    (singleBlockDimSq_pos (hm e)) hU₀ hHaar₀ hU₁ hEq

end FixedFNecessity

end IsSameFusionMPOPointwiseExactMPSPhaseWithF

private theorem satisfiesFusionSynthesisFMove_mixed' {r : ℕ} {χ₀ χ₁ : Fin r → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ}
    {WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {F : FusionFSymbols Nf}
    (hF₀ : SatisfiesFusionSynthesisFMove WF₀ F) (hF₁ : SatisfiesFusionSynthesisFMove WF₁ F) :
    SatisfiesFusionSynthesisFMove
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ)) F := by
  intro a b c e f μ ν xa xb xc z
  obtain ⟨sa, rfl⟩ := finSumFinEquiv.surjective xa; obtain ⟨sb, rfl⟩ := finSumFinEquiv.surjective xb
  obtain ⟨sc, rfl⟩ := finSumFinEquiv.surjective xc; obtain ⟨sz, rfl⟩ := finSumFinEquiv.surjective z
  have hEntry : ∀ {x y w : Fin r} (α : Fin (Nf x y w))
      (sx : Fin (χ₀ x) ⊕ Fin (χ₁ x)) (sy : Fin (χ₀ y) ⊕ Fin (χ₁ y))
      (sw : Fin (χ₀ w) ⊕ Fin (χ₁ w)),
      mixedEndpointMPOFusionSynthesis (WF₀ x y w α) (WF₁ x y w α)
          (finProdFinEquiv (finSumFinEquiv sx, finSumFinEquiv sy)) (finSumFinEquiv sw) =
        mixedEndpointFusionSynthesis (WF₀ x y w α) (WF₁ x y w α) (sx, sy) sw :=
    fun _ _ _ _ ↦ by simp [mixedEndpointMPOFusionSynthesis, mixedEndpointActedEquiv]
  simp_rw [← finSumFinEquiv.sum_comp, hEntry, Fintype.sum_sum_type]
  cases sa <;> cases sb <;> cases sc <;> cases sz <;>
    simp only [mixedEndpointFusionSynthesis, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
      zero_add]
  · exact hF₀ a b c e f μ ν _ _ _ _
  · exact hF₁ a b c e f μ ν _ _ _ _

private theorem mult_eq_one_of_chi_eq_one' {d D χ m : ℕ} [NeZero D]
    {O : MPOTensor d χ} {A : MPSTensor d D}
    {V : Fin m → Matrix (Fin D) (Fin (χ * D)) ℂ} {W : Fin m → Matrix (Fin (χ * D)) (Fin D) ℂ}
    (hχ : χ = 1) (m_e : Fin m)
    (h : IsBiorthogonalDecomposition (actTensor O A) (fun _ : Fin m ↦ A) V W) : m = 1 := by
  let f : (Fin (χ * D) → ℂ) →ₗ[ℂ] (Fin m × Fin D → ℂ) :=
    { toFun := fun v p ↦ (V p.1 *ᵥ v) p.2
      map_add' := fun _ _ ↦ by ext p; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext p; simp [Matrix.mulVec_smul] }
  have hsurj : Function.Surjective f := fun w ↦ ⟨∑ ν, W ν *ᵥ (fun s ↦ w (ν, s)), by
    ext ⟨μ, r⟩; change (V μ *ᵥ ∑ ν, W ν *ᵥ (fun s ↦ w (ν, s))) r = w (μ, r)
    rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_eq_single μ
      (fun ν _ hν ↦ by rw [Matrix.mulVec_mulVec, h.orthogonal μ ν hν.symm, Matrix.zero_mulVec]; rfl)
      (by simp), Matrix.mulVec_mulVec, h.retract μ, Matrix.one_mulVec]⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, hχ, one_mul] at hle
  have hm_le : m ≤ 1 := Nat.le_of_mul_le_mul_right (by simpa [one_mul] using hle) (NeZero.pos D)
  have hm_pos : 0 < m := Nat.zero_lt_of_lt m_e.isLt; omega

section FusionLMatrixBidirectional

variable {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁] {χ₀ χ₁ : Fin r → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf} {m : Fin r → ℕ}
  (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
  (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
  (VF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
  (WF₀ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
  (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
  (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
  (VF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
  (WF₁ : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
  (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
  (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
  (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
  {lam₀ lam₁ : ℂ} (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
  (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
  (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
  (hDim₀ : ∀ a, 0 < χ₀ a)
  (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₀ q.1)
    (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
  (hA₀ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₀ a) A₀) (fun _ ↦ A₀) (VA₀ a) (WA₀ a))
  (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
    (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O₁ q.1)
    (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
  (hA₁ : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ ↦ A₁) (VA₁ a) (WA₁ a))
  (hFmove₀ : SatisfiesFusionSynthesisFMove WF₀ F) (hFmove₁ : SatisfiesFusionSynthesisFMove WF₁ F)

include VF₀ VF₁ hInj₀ hInj₁ hlam₀ hlam₁ hGram₀ hGram₁ hDim₀ hF₀ hA₀ hF₁ hA₁ hFmove₀ hFmove₁

section DualCapData

variable {dual : Fin r → Fin r} (e : Fin r) (he₀ : χ₀ e = 1) (he₁ : χ₁ e = 1)
  (m_e : Fin (m e)) (k_e : ∀ a, Fin (Nf a (dual a) e))
  (G₀ : ∀ a, Matrix (Fin (χ₀ a)) (Fin (χ₀ (dual a))) ℂ)
  (H₀ : ∀ a, Matrix (Fin (χ₀ (dual a))) (Fin (χ₀ a)) ℂ)
  (G₁ : ∀ a, Matrix (Fin (χ₁ a)) (Fin (χ₁ (dual a))) ℂ)
  (H₁ : ∀ a, Matrix (Fin (χ₁ (dual a))) (Fin (χ₁ a)) ℂ)
  (hGH₀ : ∀ a, G₀ a * H₀ a = 1) (hHG₀ : ∀ a, H₀ a * G₀ a = 1)
  (hGH₁ : ∀ a, G₁ a * H₁ a = 1) (hHG₁ : ∀ a, H₁ a * G₁ a = 1)
  (hT₀ : ∀ a i j, physicalAdjointTensor (O₀ a) (i, j) = G₀ a * O₀ (dual a) (i, j) * H₀ a)
  (hT₁ : ∀ a i j, physicalAdjointTensor (O₁ a) (i, j) = G₁ a * O₁ (dual a) (i, j) * H₁ a)
  {ρ₀ κ₀ ρ₁ κ₁ : Fin r → ℂ}
  (hρ₀ : ∀ a, ρ₀ a ≠ 0) (hκ₀ : ∀ a, κ₀ a ≠ 0) (hρ₁ : ∀ a, ρ₁ a ≠ 0) (hκ₁ : ∀ a, κ₁ a ≠ 0)
  (hIso₀ : ∀ a μ r' β l, VA₀ a μ r' (finProdFinEquiv (β, l)) =
    ρ₀ a * star (WA₀ a μ (finProdFinEquiv (β, l)) r'))
  (hIso₁ : ∀ a μ r' β l, VA₁ a μ r' (finProdFinEquiv (β, l)) =
    ρ₁ a * star (WA₁ a μ (finProdFinEquiv (β, l)) r'))
  (hUnit₀ : ∀ (u : Fin (χ₀ e)) k r',
    WA₀ e m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
  (hUnit₁ : ∀ (u : Fin (χ₁ e)) k r',
    WA₁ e m_e (finProdFinEquiv (u, k)) r' = if k = r' then 1 else 0)
  (hCap₀ : ∀ a (β : Fin (χ₀ a)) (β' : Fin (χ₀ (dual a))) (u : Fin (χ₀ e)),
    WF₀ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₀ a * H₀ a β' β)
  (hCap₁ : ∀ a (β : Fin (χ₁ a)) (β' : Fin (χ₁ (dual a))) (u : Fin (χ₁ e)),
    WF₁ a (dual a) e (k_e a) (finProdFinEquiv (β, β')) u = κ₁ a * H₁ a β' β)

include he₀ he₁ hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hρ₀ hκ₀ hρ₁ hκ₁ hIso₀ hIso₁ hUnit₀ hUnit₁ hCap₀ hCap₁

/-- **Fixed-`F` sufficiency for arbitrary fusion tables and arbitrary single-block multiplicities:**
upgrades the mixed-endpoint canonical parent path construction for `UnitaryActionLMatrixGaugeEquiv`
to `IsSameFusionMPOPointwiseExactMPSPhaseWithF F` (without requiring `m = 1` or polar-support
injectivity).
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 593–605 and 1582–1692). -/
theorem isSameFusionMPOPointwiseExactMPSPhaseWithF_of_fusion_lMatrix
    (hL : UnitaryActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
      (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
      WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a)) :
    IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ := by
  have hme1 : m e = 1 := mult_eq_one_of_chi_eq_one' he₁ m_e (hA₁ e)
  obtain ⟨U, hU⟩ := hL
  let Gg : ∀ a (_ _ : Fin 1), GL (Fin (m a)) ℂ := fun a x y ↦ unitaryToGL (U a x y)
  let VA₁b := blockMultGaugeAnalysis (D := fun _ : Fin 1 ↦ D₁) (M := fun a _ _ ↦ m a) Gg
    (fun a _ _ ↦ VA₁ a)
  let WA₁b := blockMultGaugeSynthesis (D := fun _ : Fin 1 ↦ D₁) (M := fun a _ _ ↦ m a) Gg
    (fun a _ _ ↦ WA₁ a)
  let VA₁' : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ := fun a ↦ VA₁b a 0 0
  let WA₁' : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ := fun a ↦ WA₁b a 0 0
  have hA₁b := IsBiorthogonalDecomposition.blockMultGauge (O := O₁) (A := fun _ : Fin 1 ↦ A₁)
    (VA := fun c (_ _ : Fin 1) ↦ VA₁ c) (WA := fun c (_ _ : Fin 1) ↦ WA₁ c) (fun c _ ↦
      ⟨fun q ↦ (hA₁ c).retract q.2, fun q₁ q₂ hq ↦ (hA₁ c).orthogonal q₁.2 q₂.2 fun h2 ↦ hq
        (by cases q₁; cases q₂; exact Sigma.ext (Subsingleton.elim _ _) (heq_of_eq h2)),
       fun p ↦ by rw [(hA₁ c).letter p, Fintype.sum_sigma, Fin.sum_univ_one]⟩) Gg
  have hA₁' : ∀ a, IsBiorthogonalDecomposition (actTensor (O₁ a) A₁) (fun _ : Fin (m a) ↦ A₁)
      (VA₁' a) (WA₁' a) := fun a ↦
    ⟨fun i ↦ (hA₁b a 0).retract ⟨0, i⟩,
     fun i j hij ↦ (hA₁b a 0).orthogonal ⟨0, i⟩ ⟨0, j⟩ fun h' ↦ hij (by simpa using h'),
     fun p ↦ by rw [(hA₁b a 0).letter p, Fintype.sum_sigma, Fin.sum_univ_one]⟩
  have hL' : ∀ a b,
      actionLMatrix (D := fun _ : Fin 1 ↦ D₀) (M := fun c _ _ ↦ m c) WF₀ (fun c _ _ ↦ VA₀ c)
          (fun c _ _ ↦ WA₀ c) a b 0 0 =
        actionLMatrix (D := fun _ : Fin 1 ↦ D₁) (M := fun c _ _ ↦ m c) WF₁ (fun c _ _ ↦ VA₁' c)
          (fun c _ _ ↦ WA₁' c) a b 0 0 := fun a b ↦ by
    rw [show (fun c (_ _ : Fin 1) ↦ VA₁' c) = VA₁b from
          funext fun _ ↦ funext fun x ↦ funext fun y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y],
        show (fun c (_ _ : Fin 1) ↦ WA₁' c) = WA₁b from
          funext fun _ ↦ funext fun x ↦ funext fun y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y]]
    ext ⟨z, i, j⟩ ⟨c, k, μ⟩
    refine (hU a b c 0 0 z i j k μ).trans (Eq.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [unitaryToGL_val, unitaryToGL_val, unitaryToGL_inv_val, Matrix.conjTranspose_apply])
      (actionLMatrix_actionRegauge (D := fun _ : Fin 1 ↦ D₁) (M := fun c _ _ ↦ m c)
        WF₁ (fun c _ _ ↦ VA₁ c) (fun c _ _ ↦ WA₁ c) Gg a b c 0 0 z i j k μ).symm)
  have hIso₁' : ∀ a μ r' β l,
      VA₁' a μ r' (finProdFinEquiv (β, l)) = ρ₁ a * star (WA₁' a μ (finProdFinEquiv (β, l)) r') :=
    fun a μ r' β l ↦ by
      simp only [VA₁', WA₁', VA₁b, WA₁b, blockMultGaugeAnalysis, blockMultGaugeSynthesis,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ by
        rw [hIso₁ a ν r' β l, unitaryToGL_val, unitaryToGL_inv_val,
          Matrix.conjTranspose_apply, star_star]; ring
  let ue : ℂ := (U e 0 0 : Matrix (Fin (m e)) (Fin (m e)) ℂ) m_e m_e
  have huniq_e : ∀ ν : Fin (m e), ν = m_e := fun ν ↦ Fin.ext (by omega)
  have hue_ne : ue ≠ 0 := left_ne_zero_of_mul_eq_one (by
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (U e 0 0).property) m_e) m_e
    rw [Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.sum_eq_single m_e (fun ν _ hν ↦ (hν (huniq_e ν)).elim) (by simp)] at h1
    simpa [ue, Matrix.conjTranspose_apply] using h1)
  have hWA₁'_e : WA₁' e m_e = star ue • WA₁ e m_e := by
    ext x y
    simp only [WA₁', WA₁b, blockMultGaugeSynthesis, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single m_e (fun ν _ hν ↦ (hν (huniq_e ν)).elim) (by simp),
      unitaryToGL_inv_val, Matrix.conjTranspose_apply]
  have hstar : ∀ b (X : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ),
      ∃ b', ∃ Y : Matrix (Fin (χ₀ b' + χ₁ b')) (Fin (χ₀ b' + χ₁ b')) ℂ,
        (mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (O₀ b) (O₁ b) (VA₀ b) (VA₁' b)
            (WA₀ b) (WA₁' b)) X 2)ᴴ =
          mpoWithBoundary (arbitraryPhysicalMixedMPO A₀ A₁ (O₀ b') (O₁ b') (VA₀ b') (VA₁' b')
            (WA₀ b') (WA₁' b')) Y 2 := fun b X ↦ ⟨dual b, by
    refine exists_conjTranspose_mpoWithBoundary_arbitraryPhysicalMixedMPO_of_dual_gauge
      A₀ A₁ O₀ O₁ VA₀ VA₁' WA₀ WA₁' (dual := dual) (fun a ↦ ?_) b X 2
    have hcoeff_ne : star ue * (ρ₁ a * κ₁ a) ≠ 0 :=
      mul_ne_zero (star_ne_zero.mpr hue_ne) (mul_ne_zero (hρ₁ a) (hκ₁ a))
    refine dualEndpointGaugeData_of_scalarGram_of_sliceAdjointM_smul
      (NeZero.pos D₀) (NeZero.pos D₁) hlam₀ hlam₁ hGram₀ hGram₁
      (hA₀ a) (hA₀ (dual a)) (hA₁' a) (hA₁' (dual a))
      (hGH₀ a) (hHG₀ a) (hGH₁ a) (hHG₁ a) (hT₀ a) (hT₁ a)
      (mul_ne_zero (inv_ne_zero hcoeff_ne) (mul_ne_zero (hρ₀ a) (hκ₀ a))) ?_
    ext μ ν
    have hL0 := actionLMatrix_eq_smul_sliceAdjointM WF₀ VA₀ WA₀ a (dual a) e he₀ m_e (k_e a)
      (hIso₀ a) hUnit₀ (hCap₀ a) μ ν
    let WA₁t : ∀ c, Fin (m c) → Matrix (Fin (χ₁ c * D₁)) (Fin D₁) ℂ :=
      fun c ↦ if h : c = e then h ▸ WA₁ e else WA₁' c
    have hL1_scale : actionLMatrix (D := fun _ : Fin 1 ↦ D₁) (M := fun c _ _ ↦ m c) WF₁
          (fun c _ _ ↦ VA₁' c) (fun c _ _ ↦ WA₁' c) a (dual a) 0 0 ⟨0, μ, ν⟩ ⟨e, m_e, k_e a⟩ =
        star ue * actionLMatrix (D := fun _ : Fin 1 ↦ D₁) (M := fun c _ _ ↦ m c) WF₁
          (fun c _ _ ↦ VA₁' c) (fun c _ _ ↦ WA₁t c) a (dual a) 0 0 ⟨0, μ, ν⟩ ⟨e, m_e, k_e a⟩ := by
      let S := sequentialActionAnalysis (D := fun _ : Fin 1 ↦ D₁) (M := fun c _ _ ↦ m c)
        (fun c _ _ ↦ VA₁' c) a (dual a) 0 ⟨⟨0, ν⟩, 0, μ⟩
      let K := kronId (WF₁ a (dual a) e (k_e a)) D₁
      change (D₁ : ℂ)⁻¹ * Matrix.trace (S * (K * WA₁' e m_e)) =
        star ue * ((D₁ : ℂ)⁻¹ * Matrix.trace (S * (K * WA₁t e m_e)))
      rw [hWA₁'_e, show WA₁t e m_e = WA₁ e m_e by simp [WA₁t], Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul]; ring
    have hL1_eval : actionLMatrix (D := fun _ : Fin 1 ↦ D₁) (M := fun c _ _ ↦ m c) WF₁
          (fun c _ _ ↦ VA₁' c) (fun c _ _ ↦ WA₁' c) a (dual a) 0 0 ⟨0, μ, ν⟩ ⟨e, m_e, k_e a⟩ =
        (star ue * (ρ₁ a * κ₁ a)) * sliceAdjointM (H₁ a) (WA₁' a) (VA₁' (dual a)) μ ν := by
      rw [hL1_scale]; by_cases hae : a = e
      · subst hae
        have hVA_e : ∀ μ' r' β l, VA₁' a μ' r' (finProdFinEquiv (β, l)) =
            (ue * ρ₁ a) * star (WA₁t a μ' (finProdFinEquiv (β, l)) r') := fun μ' r' β l ↦ by
          rw [huniq_e μ', hIso₁' a m_e r' β l, hWA₁'_e]
          simp only [WA₁t, ↓reduceDIte, Matrix.smul_apply, smul_eq_mul, star_mul', star_star]; ring
        have hM_e : sliceAdjointM (H₁ a) (WA₁' a) (VA₁' (dual a)) μ ν =
            ue * sliceAdjointM (H₁ a) (WA₁t a) (VA₁' (dual a)) μ ν := by
          rw [huniq_e μ]; simp only [sliceAdjointM, WA₁t, ↓reduceDIte, hWA₁'_e, Matrix.smul_apply,
            smul_eq_mul, star_mul', star_star]
          rw [mul_left_comm]; congr 1; simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [actionLMatrix_eq_smul_sliceAdjointM WF₁ VA₁' WA₁t a (dual a) a he₁ m_e (k_e a)
          hVA_e (by simpa [WA₁t] using hUnit₁) (hCap₁ a) μ ν, hM_e]; ring
      · rw [actionLMatrix_eq_smul_sliceAdjointM WF₁ VA₁' WA₁t a (dual a) e he₁ m_e (k_e a)
          (by simpa [WA₁t, hae] using hIso₁' a) (by simpa [WA₁t] using hUnit₁) (hCap₁ a) μ ν,
          show WA₁t a = WA₁' a by simp [WA₁t, hae]]; ring
    have hEq := (congrFun (congrFun (hL' a (dual a)) ⟨0, μ, ν⟩) ⟨e, m_e, k_e a⟩).symm
    rw [hL1_eval, hL0] at hEq
    have hmul := congrArg (fun z ↦ (star ue * (ρ₁ a * κ₁ a))⁻¹ * z) hEq
    rw [← mul_assoc, inv_mul_cancel₀ hcoeff_ne, one_mul] at hmul
    rw [hmul, Matrix.smul_apply, smul_eq_mul]; ring⟩
  exact ⟨(((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁, fun a ↦ χ₀ a + χ₁ a,
    fun a ↦ Nat.add_pos_left (hDim₀ a) (χ₁ a),
    fun a ↦ arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a) (VA₀ a) (VA₁' a) (WA₀ a) (WA₁' a),
    fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ),
    fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ),
    fun a b ↦ isBiorthogonalDecomposition_arbitraryPhysicalMixedMPO O₀ O₁ A₀ A₁
      VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁' WA₁' hF₀ hA₀ hF₁ hA₁' hInj₀ hInj₁
      (NeZero.pos D₀) (NeZero.pos D₁) a b (hL' a b),
    satisfiesFusionSynthesisFMove_mixed' hFmove₀ hFmove₁,
    commonPhysicalEmbeddingLeft d₁ D₁ A₀, commonPhysicalEmbeddingRight d₀ D₀ A₁,
    ⟨fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_left A₀ A₁ O₀ O₁
      WF₀ WF₁ VA₀ VA₁' WA₀ WA₁' hInj₀ hA₀⟩,
    ⟨fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_right A₀ A₁ O₀ O₁
      WF₀ WF₁ VA₀ VA₁' WA₀ WA₁' hInj₁ hA₁'⟩,
    (arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ O₀ O₁ VA₀ VA₁' WA₀ WA₁'
      hInj₀ hInj₁ hA₀ hA₁' hstar).toFusionGappedPath,
    ⟨arbitraryPhysicalMixedCanonicalParentPath_toFusionPointwise A₀ A₁ O₀ O₁
      VA₀ VA₁' WA₀ WA₁' hInj₀ hInj₁ hA₀ hA₁' hstar⟩⟩

/-- **Complete bidirectional varying-bond pointwise exact-MPS phase classification for arbitrary
fusion rings and arbitrary positive single-block multiplicities `∀ a, 0 < m a`** (stated via
`UnitaryActionLMatrixGaugeEquiv`).
Source: GLM23, `arXiv:2203.12563v3`, §§3 & 5 (`defphase`, lines 517–605 and 1240–1692). -/
theorem isSameFusionMPOPointwiseExactMPSPhaseWithF_iff_unitaryActionLMatrixGaugeEquiv
    (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    (hU₀ : IsUnitarySingleBlockLSymbol (singleBlockActionLMatrix WF₀ VA₀ WA₀))
    (hU₁ : IsUnitarySingleBlockLSymbol (singleBlockActionLMatrix WF₁ VA₁ WA₁)) :
    IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ ↔
      UnitaryActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
        (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
        WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  ⟨fun h ↦ h.unitaryActionLMatrixGaugeEquiv_of_isFusionRing_pos_isUnitary hInj₀ hInj₁
     hA₀ hA₁ hN hm hU₀ hU₁,
   fun hL ↦ isSameFusionMPOPointwiseExactMPSPhaseWithF_of_fusion_lMatrix A₀ A₁ O₀ O₁
     VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hInj₀ hInj₁ hlam₀ hlam₁ hGram₀ hGram₁ hDim₀
     hF₀ hA₀ hF₁ hA₁ hFmove₀ hFmove₁ e he₀ he₁ m_e k_e G₀ H₀ G₁ H₁
     hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hρ₀ hκ₀ hρ₁ hκ₁ hIso₀ hIso₁ hUnit₀ hUnit₁ hCap₀ hCap₁ hL⟩

/-- **Complete bidirectional varying-bond pointwise exact-MPS phase classification for arbitrary
fusion rings and arbitrary positive single-block multiplicities `∀ a, 0 < m a`** (stated via
`ActionLMatrixGaugeEquiv`), combining local Ocneanu rigidity on `HaarCoupledPentagonLocus F` with
automatic unitary gauge upgrade. -/
theorem isSameFusionMPOPointwiseExactMPSPhaseWithF_iff_actionLMatrixGaugeEquiv
    (hN : MPOTensor.IsFusionRing Nf e dual) (hm : ∀ a, 0 < m a)
    (hU₀ : IsUnitarySingleBlockLSymbol (singleBlockActionLMatrix WF₀ VA₀ WA₀))
    (hU₁ : IsUnitarySingleBlockLSymbol (singleBlockActionLMatrix WF₁ VA₁ WA₁)) :
    IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ ↔
      ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
        (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
        WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) := by
  have hiff := isSameFusionMPOPointwiseExactMPSPhaseWithF_iff_unitaryActionLMatrixGaugeEquiv
    A₀ A₁ O₀ O₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hInj₀ hInj₁ hlam₀ hlam₁ hGram₀ hGram₁
    hDim₀ hF₀ hA₀ hF₁ hA₁ hFmove₀ hFmove₁ e he₀ he₁ m_e k_e G₀ H₀ G₁ H₁
    hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁ hρ₀ hκ₀ hρ₁ hκ₁ hIso₀ hIso₁ hUnit₀ hUnit₁ hCap₀ hCap₁ hN hm hU₀ hU₁
  refine hiff.trans ⟨fun hU ↦ hU.toActionLMatrixGaugeEquiv, fun hEq ↦ ?_⟩
  have hPent₀ := singleBlockCoupledPentagon_of_exact_action VF₀ WF₀ hF₀ hFmove₀ hInj₀.isNormal
    (NeZero.pos D₀) hA₀
  have hHaar₀ := hasHaarCointegral_of_isFusionRing_pos_unitarizable hN hm hPent₀
    (isUnitarizable_of_isUnitary hU₀)
  exact unitaryActionLMatrixGaugeEquiv_of_actionLMatrixGaugeEquiv_of_isUnitary
    (singleBlockDimSq_pos (hm e)) hU₀ hHaar₀ hU₁ hEq

end DualCapData

/-- **Complete bidirectional varying-bond fixed-`F` classification for `m = 1` scalar-Gram endpoints
on any fusion ring `MPOTensor.IsFusionRing Nf e dual`** (automatic left-cancellativity, with no
separate cancellativity or unitarity assumption). -/
theorem isSameFusionMPOPointwiseExactMPSPhaseWithF_iff_scalarGram_of_isFusionRing
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    (hm : ∀ a, m a = 1)
    (hAdj₀ : IsPeriodicAdjointFamily O₀ dual) (hAdj₁ : IsPeriodicAdjointFamily O₁ dual)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDim₁ : ∀ a, 0 < χ₁ a) :
    IsSameFusionMPOPointwiseExactMPSPhaseWithF F A₀ A₁ O₀ O₁ WF₀ WF₁ ↔
      ActionLMatrixGaugeEquiv (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁)
        (M := fun a _ _ ↦ m a) WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
        WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
  isSameFusionMPOPointwiseExactMPSPhaseWithF_iff_actionLMatrixGaugeEquiv_of_scalarGram
    (isLeftCancellativeOnSupport_of_isFusionRing_eq_one hN hm
      (isInvertibleSingleBlockLSymbol_of_exact_action VF₀ WF₀ hF₀ hInj₀.isNormal (NeZero.pos D₀)
        hA₀))
    A₀ A₁ O₀ O₁ VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁ WA₁ hInj₀ hInj₁ hF₀ hA₀ hF₁ hA₁
    hFmove₀ hFmove₁ hlam₀ hlam₁ hGram₀ hGram₁ hm hN.dual_dual hAdj₀ hAdj₁
    hNorm₀ hNorm₁ hDim₀ hDim₁

end FusionLMatrixBidirectional

end FixedFUnconditionalClassification

end MPSTensor.MPOSymmetry
