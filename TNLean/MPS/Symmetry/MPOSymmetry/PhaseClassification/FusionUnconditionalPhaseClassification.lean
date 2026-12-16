/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.FusionRing
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionHaarCointegral
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionLocalOcneanuRigidity

/-!
# Unconditional fusion-category phase invariance and arbitrary-multiplicity classification

Combines general single-block local Ocneanu rigidity on `HaarCoupledPentagonLocus F`
(`FusionHaarCointegral`) with varying-bond regauged-subsequence convergence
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
  exact isInvertibleSingleBlockLSymbol_regauge G (isInvertibleSingleBlockLSymbol_of_isUnitary hU₀)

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
  obtain ⟨ρ, hρ_pos, hUmem⟩ :=
    exists_coboundary_unitaryGauge_of_isUnitary_of_hasWeightedMultiBlockHaarCointegral
      (w := singleBlockWeight m) singleBlockWeight_nonneg
      ((isUnitarySingleBlockLSymbol_iff_multiBlock L₀).mp hU₀)
      ((isUnitarySingleBlockLSymbol_iff_multiBlock L₁).mp hU₁)
      ((hasHaarCointegral_iff_hasWeightedMultiBlockHaarCointegral hDpos L₀).mp hHaar₀)
      (fun a _ _ ↦ G a) (by rw [← toMultiBlockLSymbols_regauge, hreg])
  intro a
  simpa [div_self (hρ_pos 0).ne'] using hUmem a 0 0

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
  have hto₀ : toMultiBlockLSymbols (singleBlockActionLMatrix WF₀ VA₀ WA₀) =
      actionLMatrix (D := fun _ : Fin 1 ↦ D₀) (M := fun a _ _ ↦ m a)
        WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a) :=
    funext fun _ ↦ funext fun _ ↦ funext fun x ↦ funext fun y ↦ by
      obtain rfl := Fin.eq_zero x; obtain rfl := Fin.eq_zero y; rfl
  have hto₁ : toMultiBlockLSymbols (singleBlockActionLMatrix WF₁ VA₁ WA₁) =
      actionLMatrix (D := fun _ : Fin 1 ↦ D₁) (M := fun a _ _ ↦ m a)
        WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) :=
    funext fun _ ↦ funext fun _ ↦ funext fun x ↦ funext fun y ↦ by
      obtain rfl := Fin.eq_zero x; obtain rfl := Fin.eq_zero y; rfl
  obtain ⟨G, hG⟩ := ((multiBlockLSymbolGaugeEquiv_iff_actionLMatrixGaugeEquiv
    (D₀ := fun _ : Fin 1 ↦ D₀) (D₁ := fun _ : Fin 1 ↦ D₁) (M := fun a _ _ ↦ m a)
    WF₀ (fun a _ _ ↦ VA₀ a) (fun a _ _ ↦ WA₀ a)
    WF₁ (fun a _ _ ↦ VA₁ a) (fun a _ _ ↦ WA₁ a)).mpr hEq).symm
  have hUeq := exists_unitaryGauge_of_isUnitary_of_hasWeightedMultiBlockHaarCointegral
    (w := singleBlockWeight m) singleBlockWeight_nonneg
    (hto₀ ▸ (isUnitarySingleBlockLSymbol_iff_multiBlock _).mp hU₀)
    (hto₁ ▸ (isUnitarySingleBlockLSymbol_iff_multiBlock _).mp hU₁)
    (hto₀ ▸ (hasHaarCointegral_iff_hasWeightedMultiBlockHaarCointegral hDpos _).mp hHaar₀)
    G hG
  exact (unitaryMultiBlockLSymbolGaugeEquiv_iff_unitaryActionLMatrixGaugeEquiv ..).mp hUeq.symm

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
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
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
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_singleBlock_action_lMatrix_eq hAct₀
  obtain ⟨VA₁', WA₁', hAct₁', hL₁'⟩ := emb₁.exists_exact_singleBlock_action_lMatrix_eq hAct₁
  have hEq' := Q.singleBlockLSymbolGaugeEquiv_endpoints_of_hasHaarCointegral hχ VF WF hF
    (isNormal_rotatePhysical_isometry emb₀.isometry hA₀)
    (isNormal_rotatePhysical_isometry emb₁.isometry hA₁)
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
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_singleBlock_action_lMatrix_eq hAct₀
  have hPent₀ : SingleBlockCoupledPentagon F (singleBlockActionLMatrix WF₀ VA₀ WA₀) := by
    rw [← hL₀']
    exact singleBlockCoupledPentagon_of_exact_action VF WF hF hFmove
      (isNormal_rotatePhysical_isometry emb₀.isometry hA₀) (NeZero.pos D₀) hAct₀'
  exact Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_hasHaarCointegral hχ VF WF hF emb₀ emb₁
    hA₀ hA₁ hEnd₀ hEnd₁ hAct₀ hAct₁ hFmove
    (hasHaarCointegral_of_isFusionRing_pos_unitarizable hN hm hPent₀ hUnit₀)

end EmbeddedInvariance

end FusionPointwiseNormalMPSGroundPath

end UnconditionalInvariance

/-! ### General arbitrary-multiplicity fixed-`F` necessity, sufficiency, and classification -/

section FixedFUnconditionalClassification

private theorem isUnitarizable_of_isUnitary {r : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ}
    {m : Fin r → ℕ} {L : SingleBlockLSymbols Nf m} (hU : IsUnitarySingleBlockLSymbol L) :
    IsUnitarizableSingleBlockLSymbol L :=
  ⟨L, hU, SingleBlockLSymbolGaugeEquiv.refl L⟩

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
    hInj₀.isNormal hInj₁.isNormal
    (isUniqueGroundLine_parent_of_isInjective (isInjective_kraus_isometry _ _ emb₀.isometry hInj₀))
    (isUniqueGroundLine_parent_of_isInjective (isInjective_kraus_isometry _ _ emb₁.isometry hInj₁))
    hAct₀ hAct₁ hFmove hHaar₀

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
    (isUniqueGroundLine_parent_of_isInjective (isInjective_kraus_isometry _ _ emb₀.isometry hInj₀))
    (isUniqueGroundLine_parent_of_isInjective (isInjective_kraus_isometry _ _ emb₁.isometry hInj₁))
    hAct₀ hAct₁ hN hm hFmove hUnit₀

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
  obtain ⟨VA₀', WA₀', hAct₀', hL₀'⟩ := emb₀.exists_exact_singleBlock_action_lMatrix_eq hAct₀
  have hPent₀ : SingleBlockCoupledPentagon F (singleBlockActionLMatrix WF₀ VA₀ WA₀) := by
    rw [← hL₀']
    exact singleBlockCoupledPentagon_of_exact_action VF WF hF hFmove
      (isNormal_rotatePhysical_isometry emb₀.isometry hInj₀.isNormal) (NeZero.pos D₀) hAct₀'
  have hHaar₀ := hasHaarCointegral_of_isFusionRing_pos_unitarizable hN hm hPent₀
    (isUnitarizable_of_isUnitary hU₀)
  have hEq := Q.actionLMatrixGaugeEquiv_embedded_endpoints_of_hasHaarCointegral hχ VF WF hF
    emb₀ emb₁ hInj₀.isNormal hInj₁.isNormal
    (isUniqueGroundLine_parent_of_isInjective (isInjective_kraus_isometry _ _ emb₀.isometry hInj₀))
    (isUniqueGroundLine_parent_of_isInjective (isInjective_kraus_isometry _ _ emb₁.isometry hInj₁))
    hAct₀ hAct₁ hFmove hHaar₀
  exact unitaryActionLMatrixGaugeEquiv_of_actionLMatrixGaugeEquiv_of_isUnitary
    (singleBlockDimSq_pos (hm e)) hU₀ hHaar₀ hU₁ hEq

end FixedFNecessity

end IsSameFusionMPOPointwiseExactMPSPhaseWithF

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
  obtain ⟨VA₁', WA₁', hA₁', hL', hstar⟩ :=
    exists_unitaryRegauged_actionLMatrix_eq_and_union_adjoint
      A₀ A₁ O₀ O₁ WF₀ VA₀ WA₀ WF₁ VA₁ WA₁ hlam₀ hlam₁ hGram₀ hGram₁ hA₀ hA₁
      e he₀ he₁ m_e k_e G₀ H₀ G₁ H₁ hGH₀ hHG₀ hGH₁ hHG₁ hT₀ hT₁
      hρ₀ hκ₀ hρ₁ hκ₁ hIso₀ hIso₁ hUnit₀ hUnit₁ hCap₀ hCap₁ hL
  exact ⟨(((D₀ + D₁) * (D₀ + D₁)) + d₀) + d₁, fun a ↦ χ₀ a + χ₁ a,
    fun a ↦ Nat.add_pos_left (hDim₀ a) (χ₁ a),
    fun a ↦ arbitraryPhysicalMixedMPO A₀ A₁ (O₀ a) (O₁ a) (VA₀ a) (VA₁' a) (WA₀ a) (WA₁' a),
    fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (VF₀ a b c μ) (VF₁ a b c μ),
    fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (WF₀ a b c μ) (WF₁ a b c μ),
    fun a b ↦ isBiorthogonalDecomposition_arbitraryPhysicalMixedMPO O₀ O₁ A₀ A₁
      VF₀ WF₀ VA₀ WA₀ VF₁ WF₁ VA₁' WA₁' hF₀ hA₀ hF₁ hA₁' hInj₀ hInj₁
      (NeZero.pos D₀) (NeZero.pos D₁) a b (hL' a b),
    satisfiesFusionSynthesisFMove_mixedEndpointMPOFusionSynthesis hFmove₀ hFmove₁,
    commonPhysicalEmbeddingLeft d₁ D₁ A₀, commonPhysicalEmbeddingRight d₀ D₀ A₁,
    ⟨fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_left A₀ A₁ O₀ O₁
      WF₀ WF₁ VA₀ VA₁' WA₀ WA₁' hInj₀ hA₀⟩,
    ⟨fusionEndpointEmbedding_arbitraryPhysicalMixedMPO_right A₀ A₁ O₀ O₁
      WF₀ WF₁ VA₀ VA₁' WA₀ WA₁' hInj₁ hA₁'⟩,
    (arbitraryPhysicalMixedCanonicalParentPath A₀ A₁ O₀ O₁ VA₀ VA₁' WA₀ WA₁'
      hInj₀ hInj₁ hA₀ hA₁' hstar).toMPOSymmetricGappedPath,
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
