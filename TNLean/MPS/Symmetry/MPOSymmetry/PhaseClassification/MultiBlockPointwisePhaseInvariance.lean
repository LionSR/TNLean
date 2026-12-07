/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionPointwisePhaseInvariance
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockSameGroundSpaceInvariance

/-!
# Multi-block varying-bond pointwise-normal phase invariance

Combines multi-block regauged sequence stability (`MultiBlockPointwiseSequenceStability`) and
same-ground-space invariance (`MultiBlockSameGroundSpaceInvariance`) into multi-block local
Ocneanu rigidity (`FusionMultiBlockOcneanuRigidity`) and block-permutation algebra
(`MultiBlockBlockPermutation`) to prove unconditional varying-bond phase invariance for arbitrary
multi-block (`s ≥ 1`) fusion-category MPO symmetries from a single Haar-cointegral or unitarizable
endpoint:

1. `MultiBlockFusionPointwiseNormalMPSGroundPath`: pointwise bounded-bond unital normal exact-MPS
   realization of degenerate `s`-block periodic ground spaces along a `FusionMPOSymmetricGappedPath`
   (with no constancy of bond dimensions or action multiplicities, and no continuity or
   differentiability of tensors or action maps).
2. `MultiBlockFusionPointwiseNormalMPSGroundPath.exists_subseq_perm_regauged_tendsto`: every
   convergent parameter sequence `x n → t₀` in `[0, 1]` has a subsequence with constant bond
   dimensions, permuted action multiplicities `permuteMultiplicity σ (M t₀)`, and invertible
   multiplicity gauges converging entrywise to `permuteMultiBlockLSymbols σ (L t₀)`.
3. `multiBlockLSymbolPermGaugeEquiv_endpoints_of_permuted_regauged_subsequence_path` and
   unconditional varying-bond fixed-`F` endpoint necessity from one Haar-cointegral, unitarizable,
   or unitary endpoint (`actionLMatrixPermGaugeEquiv_endpoints_of_hasMultiBlockHaarCointegral`,
   `actionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing_unitarizable`,
   `unitaryActionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing_isUnitary`).

**Scope restriction (multi-block Haar-cointegral endpoint and exact-MPS ground spaces):**
Necessity applies to varying-bond pointwise-normal exact-MPS ground paths whose `t = 0` endpoint
carries `HasMultiBlockHaarCointegral` (automatically discharged for any unitarizable fusion-ring
action with identity unit channel); off-Haar solutions with nonvanishing canonical global
dimension (`HasNonzeroMultiBlockGlobalDim`) are established in
`FusionMultiBlockCanonicalRigidity.lean`, while degenerate `λ_t(L) = 0` solutions and beyond-MPS
gapped paths remain open. See `docs/paper-gaps/glm23_mpo_symmetric_mps_scope.tex`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 & 5 (lines 517–605, 1240–1331,
1551–1650); Schuch–Pérez-García–Cirac, `arXiv:1010.3732`, §II.F.2.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix ComplexOrder

namespace MPSTensor.MPOSymmetry

/-! ### Multi-block pointwise-normal ground paths and uniform transfer bound -/

section GroundPathDef

/-- A pointwise bounded-bond unital normal exact-MPS realization of the degenerate `s`-block
periodic ground spaces (`N ≥ 2`) of a `FusionMPOSymmetricGappedPath`, with exact biorthogonal
multi-block action decompositions at each parameter `γ ∈ [0, 1]`. Neither constancy of the bond
dimensions or action multiplicities nor continuity or differentiability of tensors or action maps
is assumed.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331, 1551); SPC11, §II.F.2. -/
structure MultiBlockFusionPointwiseNormalMPSGroundPath {r d : ℕ} (s : ℕ) {χ : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : FusionMPOSymmetricGappedPath O h₀ h₁) where
  bondDimension : ℕ
  bondDimension_pos : 0 < bondDimension
  normal_ground_space : ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    ∃ D : Fin s → ℕ, (∀ x, 0 < D x) ∧ (∀ x, D x ≤ bondDimension) ∧
      ∃ (A : ∀ x : Fin s, MPSTensor d (D x)) (M : Fin r → Fin s → Fin s → ℕ)
        (VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
        (WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ),
        (∀ x, Kraus.IsNormal (A x)) ∧
        (∀ x, Kraus.IsUnital (A x)) ∧
        BlocksNotGaugePhaseEquiv A ∧
        IsMultiBlockGroundSpace (P.interaction γ) A ∧
        (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
          (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
          (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))

/-- Uniform non-unit transfer spectral bound `q ∈ (0, 1)` across all parameters `γ ∈ [0, 1]` and
all unital normal pairwise gauge-phase-inequivalent multi-block families generating the ground
spaces of a `MultiBlockFusionPointwiseNormalMPSGroundPath`.
Source: Hastings–Koma, `arXiv:math-ph/0507008`, §3; SPC11, §II.F (lines 929–953). -/
theorem MultiBlockFusionPointwiseNormalMPSGroundPath.exists_uniform_unital_transfer_bound
    {r d s : ℕ} {χ : Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (_Q : MultiBlockFusionPointwiseNormalMPSGroundPath s P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (D : Fin s → ℕ), (∀ x, 0 < D x) →
        ∀ (B : ∀ x : Fin s, MPSTensor d (D x)),
          (∀ x, Kraus.IsNormal (B x)) → (∀ x, Kraus.IsUnital (B x)) →
          BlocksNotGaugePhaseEquiv B → IsMultiBlockGroundSpace (P.interaction γ) B →
          ∀ (x : Fin s), ∀ z ∈ spectrum ℂ (Kraus.transferMap (B x)), z ≠ 1 → ‖z‖ ≤ q := by
  obtain ⟨q, hq0, hq1, hBnd⟩ := exists_uniform_unital_transfer_bound_of_multiBlock_gapped_path
    P.interaction P.hermitian P.norm_le_one P.gap
  exact ⟨q, hq0, hq1, fun γ hγ D hD B hN hU hSep hGS x z hz hne ↦
    hBnd γ hγ s D hD B hN hU hSep hGS x z hz hne⟩

end GroundPathDef

/-! ### Subsequence extraction and clopenness on `[0, 1]` -/

section SubsequenceAndClopenness

private theorem mb_mult_le_of_biorthogonal {d s χ : ℕ} {D : Fin s → ℕ} {M : Fin s → ℕ}
    {x₀ : Fin s} {O : MPOTensor d χ} {A : ∀ x : Fin s, MPSTensor d (D x)}
    {V : ∀ y, Fin (M y) → Matrix (Fin (D y)) (Fin (χ * D x₀)) ℂ}
    {W : ∀ y, Fin (M y) → Matrix (Fin (χ * D x₀)) (Fin (D y)) ℂ}
    (hD : ∀ y, 0 < D y)
    (hAct : IsBiorthogonalDecomposition (actTensor O (A x₀))
      (fun q : (y : Fin s) × Fin (M y) ↦ A q.1) (fun q ↦ V q.1 q.2) (fun q ↦ W q.1 q.2))
    (y : Fin s) : M y ≤ χ * D x₀ := by
  let f : (Fin (χ * D x₀) → ℂ) →ₗ[ℂ] ((q : (z : Fin s) × Fin (M z)) → Fin (D q.1) → ℂ) :=
    { toFun := fun v q r ↦ (V q.1 q.2 *ᵥ v) r
      map_add' := fun _ _ ↦ by ext q r; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext q r; simp [Matrix.mulVec_smul] }
  have hsurj : Function.Surjective f := fun w ↦
    ⟨∑ q : (z : Fin s) × Fin (M z), W q.1 q.2 *ᵥ w q, by
      ext ⟨z, μ⟩ r; change (V z μ *ᵥ ∑ q, W q.1 q.2 *ᵥ w q) r = w ⟨z, μ⟩ r
      rw [Matrix.mulVec_sum, Finset.sum_apply, Finset.sum_eq_single ⟨z, μ⟩]
      · rw [Matrix.mulVec_mulVec, hAct.retract ⟨z, μ⟩, Matrix.one_mulVec]
      · intro q _ hq
        rw [Matrix.mulVec_mulVec, hAct.orthogonal ⟨z, μ⟩ q hq.symm, Matrix.zero_mulVec]; rfl
      · intro hm; exact (hm (Finset.mem_univ _)).elim⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simp only [Module.finrank_pi, Module.finrank_pi_fintype, Fintype.card_fin, Fintype.sum_sigma,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  calc M y ≤ M y * D y := Nat.le_mul_of_pos_right _ (hD y)
    _ ≤ ∑ z : Fin s, M z * D z :=
        Finset.single_le_sum (f := fun z ↦ M z * D z) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ y)
    _ ≤ χ * D x₀ := hle

private theorem mb_exists_faithful_adjoint_density' {d D : ℕ} [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (hAU : Kraus.IsUnital A) :
    ∃ σ : Matrix (Fin D) (Fin D) ℂ,
      σ.PosDef ∧ Kraus.adjointMap A σ = σ ∧ σ.trace = 1 := by
  have hLetter : ∃ i, A i ≠ 0 := by
    by_contra! hZero; have h1 := Kraus.map_one_of_isUnital A hAU
    simp only [Kraus.map_apply, hZero, Matrix.zero_mul, Finset.sum_const_zero] at h1
    exact one_ne_zero h1.symm
  obtain ⟨Λ, r, hΛ, _, hEig⟩ := Kraus.exists_posDef_adjoint_eigenvector A
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A (isIrreducibleFamily_of_isNormal A hA))
    hLetter
  have htr : 0 < Λ.trace := hΛ.trace_pos
  have hr : (r : ℂ) = 1 := mul_right_cancel₀ htr.ne' (by
    have h1 := (Kraus.trace_mul_mapLM_adjoint A rfl Λ 1).symm
    have hU1 : Kraus.mapLM A 1 = 1 := Kraus.map_one_of_isUnital A hAU
    rw [hU1, hEig, Matrix.mul_one, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at h1
    simpa only [one_mul] using h1)
  have hFix : Kraus.adjointMap A Λ = Λ := by
    simpa only [Kraus.mapLM_apply, Kraus.map_apply, Matrix.conjTranspose_conjTranspose,
      Kraus.adjointMap_apply, hr, one_smul] using hEig
  exact ⟨Λ.trace⁻¹ • Λ, hΛ.smul (inv_pos.mpr htr), by rw [Kraus.adjointMap_smul, hFix],
    by rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']⟩

private theorem exists_simultaneous_subseq_unital_stationary {d s : ℕ} {k : Fin s → ℕ}
    (B : ℕ → ∀ x : Fin s, MPSTensor d (k x))
    (σs : ℕ → ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ)
    (hBU : ∀ n x, Kraus.IsUnital (B n x))
    (hσMem : ∀ n x, σs n x ∈ densityMatrices (k x))
    (hσFix : ∀ n x, Kraus.adjointMap (B n x) (σs n x) = σs n x) :
    ∃ (b : ∀ x : Fin s, MPSTensor d (k x))
      (τ : ∀ x : Fin s, Matrix (Fin (k x)) (Fin (k x)) ℂ)
      (ψ : ℕ → ℕ), StrictMono ψ ∧
      (∀ x, Kraus.IsUnital (b x)) ∧ (∀ x, τ x ∈ densityMatrices (k x)) ∧
      (∀ x, Kraus.adjointMap (b x) (τ x) = τ x) ∧
      (∀ x, Tendsto (fun n ↦ B (ψ n) x) atTop (𝓝 (b x))) ∧
      (∀ x, Tendsto (fun n ↦ σs (ψ n) x) atTop (𝓝 (τ x))) := by
  let S : Set (∀ x : Fin s, MPSTensor d (k x) × Matrix (Fin (k x)) (Fin (k x)) ℂ) :=
    Set.pi Set.univ fun x ↦ {A : MPSTensor d (k x) | Kraus.IsUnital A} ×ˢ densityMatrices (k x)
  have hScomp : IsCompact S := isCompact_univ_pi fun x ↦
    (MPSTensor.isCompact_setOf_isUnital (Fin d) (k x)).prod (densityMatrices_isCompact (D := k x))
  have : ∀ x, FirstCountableTopology (MPSTensor d (k x)) := fun x ↦
    inferInstanceAs (FirstCountableTopology (Fin d → Fin (k x) → Fin (k x) → ℂ))
  have : ∀ x, FirstCountableTopology (Matrix (Fin (k x)) (Fin (k x)) ℂ) := fun x ↦
    inferInstanceAs (FirstCountableTopology (Fin (k x) → Fin (k x) → ℂ))
  obtain ⟨p, hp, ψ, hψ, hconv⟩ := hScomp.tendsto_subseq
    (x := fun n x ↦ (B n x, σs n x)) fun n x _ ↦ ⟨hBU n x, hσMem n x⟩
  have hBconv : ∀ x, Tendsto (fun n ↦ B (ψ n) x) atTop (𝓝 (p x).1) := fun x ↦
    continuous_fst.continuousAt.tendsto.comp ((continuous_apply x).continuousAt.tendsto.comp hconv)
  have hσconv : ∀ x, Tendsto (fun n ↦ σs (ψ n) x) atTop (𝓝 (p x).2) := fun x ↦
    continuous_snd.continuousAt.tendsto.comp ((continuous_apply x).continuousAt.tendsto.comp hconv)
  have hFix : ∀ x, Kraus.adjointMap (p x).1 (p x).2 = (p x).2 := fun x ↦ by
    have hadj : Continuous (fun q : MPSTensor d (k x) × Matrix (Fin (k x)) (Fin (k x)) ℂ ↦
        Kraus.adjointMap q.1 q.2) := by unfold Kraus.adjointMap; fun_prop
    exact tendsto_nhds_unique_of_eventuallyEq
      (hadj.continuousAt.tendsto.comp ((continuous_apply x).continuousAt.tendsto.comp hconv))
      (hσconv x) (Eventually.of_forall fun n ↦ hσFix (ψ n) x)
  exact ⟨fun x ↦ (p x).1, fun x ↦ (p x).2, ψ, hψ, fun x ↦ (hp x (Set.mem_univ x)).1,
    fun x ↦ (hp x (Set.mem_univ x)).2, hFix, hBconv, hσconv⟩

/-- **Multi-block varying-bond regauged-subsequence stability along `[0, 1]`:** every
`MultiBlockFusionPointwiseNormalMPSGroundPath s P` furnishes pointwise multiplicity tables `M t`
and action `L`-symbol families `L t` (in `MultiBlockCoupledPentagonLocus F` whenever `WF` satisfies
the fusion `F`-move) matching any given endpoint families up to `MultiBlockLSymbolPermGaugeEquiv`,
such that every convergent parameter sequence `x n → t₀` has a subsequence `x (ρ n)` with constant
permuted multiplicities `permuteMultiplicity σ (M t₀)` and invertible multiplicity gauges `G n`
satisfying `regaugeMultiBlockLSymbols (G n) (L (x (ρ n))) → permuteMultiBlockLSymbols σ (L t₀)`.
Source: GLM23, `arXiv:2203.12563v3`, §5 (lines 517–605, 1551–1650); SPC11, §II.F.2. -/
theorem MultiBlockFusionPointwiseNormalMPSGroundPath.exists_subseq_perm_regauged_tendsto
    {r s d : ℕ} {χ : Fin r → ℕ} (hχ : ∀ a, 0 < χ a)
    {Nf : Fin r → Fin r → Fin r → ℕ} {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : FusionMPOSymmetricGappedPath O h₀ h₁}
    (Q : MultiBlockFusionPointwiseNormalMPSGroundPath s P) :
    ∃ (M : unitInterval → Fin r → Fin s → Fin s → ℕ)
      (L : ∀ t : unitInterval, MultiBlockLSymbols Nf (M t)),
      (∀ (F : FusionFSymbols Nf), SatisfiesFusionSynthesisFMove WF F →
        ∀ t : unitInterval, L t ∈ MultiBlockCoupledPentagonLocus F) ∧
      (∀ (t : unitInterval) {D : Fin s → ℕ} (_ : ∀ x, 0 < D x)
          {A : ∀ x : Fin s, MPSTensor d (D x)}
          (_ : ∀ x, Kraus.IsNormal (A x)) (_ : BlocksNotGaugePhaseEquiv A)
          (_ : IsMultiBlockGroundSpace (P.interaction t) A)
          {MA : Fin r → Fin s → Fin s → ℕ}
          {VA : ∀ a x y, Fin (MA a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
          {WA : ∀ a x y, Fin (MA a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
          (_ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
            (fun q : (y : Fin s) × Fin (MA a x y) ↦ A q.1)
            (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2)),
        MultiBlockLSymbolPermGaugeEquiv (L t) (actionLMatrix WF VA WA)) ∧
      (∀ (t₀ : unitInterval) (x : ℕ → unitInterval), Tendsto x atTop (𝓝 t₀) →
        ∃ (ρ : ℕ → ℕ) (σ : Equiv.Perm (Fin s))
          (hM : ∀ n, M (x (ρ n)) = permuteMultiplicity σ (M t₀))
          (G : ∀ n, ∀ a u v, GL (Fin (M (x (ρ n)) a u v)) ℂ),
          StrictMono ρ ∧
          Tendsto (fun n ↦ hM n ▸ regaugeMultiBlockLSymbols (G n) (L (x (ρ n))))
            atTop (𝓝 (permuteMultiBlockLSymbols σ (L t₀)))) := by
  classical
  obtain ⟨q, hq0, hq1, hTransfer⟩ := Q.exists_uniform_unital_transfer_bound
  obtain ⟨Δ, hΔ, hGap⟩ := P.gap
  choose D hD hBound A M VA WA hNorm hU hSep hGS hAct using fun t : unitInterval ↦
    Q.normal_ground_space t t.property
  let L : ∀ t : unitInterval, MultiBlockLSymbols Nf (M t) :=
    fun t ↦ actionLMatrix WF (VA t) (WA t)
  refine ⟨M, L, fun F hFmove t ↦ ?_, fun t {_} hDA {_} hNA hSepA hGSA {_ _ _} hActA ↦
    actionLMatrixPermGaugeEquiv_of_same_multiBlockGroundSpace hDA (hD t) VF WF hF hNA hSepA hGSA
      hActA (hNorm t) (hU t) (hSep t) (hGS t) (hAct t), fun t₀ x hx ↦ ?_⟩
  · have : ∀ y, NeZero (D t y) := fun y ↦ ⟨(hD t y).ne'⟩
    have hNT : ∀ y, IsNormalTensor (A t y) := fun y ↦
      (isNormalTensor_iff_isNormal_and_spectralRadius_eq_one (A t y)).mpr ⟨hNorm t y,
        (Kraus.isPositiveMap_mapLM (A t y)).spectralRadius_eq_one_of_map_one_eq_one
          (Kraus.map_one_of_isUnital (A t y) (hU t y))⟩
    obtain ⟨Llen, hLpos, hSpan⟩ :=
      MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal hNT (hD t) (hSep t)
    exact actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_exact_action VF WF hF (hAct t)
      (hNorm t) (hD t) hFmove hLpos hSpan
  · have hMbound : ∀ (t : unitInterval) (a : Fin r) (u v : Fin s),
        M t a u v ≤ χ a * Q.bondDimension := fun t a u v ↦
      (mb_mult_le_of_biorthogonal (hD t) (hAct t a u) v).trans
        (Nat.mul_le_mul_left (χ a) (hBound t u))
    let tag : ℕ → (Fin s → Fin (Q.bondDimension + 1)) ×
        (∀ a : Fin r, Fin s → Fin s → Fin (χ a * Q.bondDimension + 1)) := fun n ↦
      (fun u ↦ ⟨D (x n) u, Nat.lt_succ_of_le (hBound (x n) u)⟩,
       fun a u v ↦ ⟨M (x n) a u v, Nat.lt_succ_of_le (hMbound (x n) a u v)⟩)
    obtain ⟨⟨kFin, mFin⟩, hInf⟩ := Finite.exists_infinite_fiber tag
    have hInf' : {n | tag n = (kFin, mFin)}.Infinite := Set.infinite_coe_iff.mp hInf
    let φ : ℕ → ℕ := Nat.nth (fun n ↦ tag n = (kFin, mFin))
    have hφ : StrictMono φ := Nat.nth_strictMono hInf'
    let k : Fin s → ℕ := fun u ↦ (kFin u).val
    let M' : Fin r → Fin s → Fin s → ℕ := fun a u v ↦ (mFin a u v).val
    have hD_eq : ∀ n, D (x (φ n)) = k := fun n ↦ funext fun u ↦
      congrArg (fun p ↦ (p.1 u).val) (Nat.nth_mem_of_infinite hInf' n)
    have hM_eq : ∀ n, M (x (φ n)) = M' := fun n ↦ funext fun a ↦ funext fun u ↦ funext fun v ↦
      congrArg (fun p ↦ (p.2 a u v).val) (Nat.nth_mem_of_infinite hInf' n)
    have hkPos : ∀ u, 0 < k u := fun u ↦ by rw [← hD_eq 0]; exact hD (x (φ 0)) u
    have hReidx : ∀ n, ∃ (B : ∀ u : Fin s, MPSTensor d (k u))
        (VB : ∀ a u v, Fin (M' a u v) → Matrix (Fin (k v)) (Fin (χ a * k u)) ℂ)
        (WB : ∀ a u v, Fin (M' a u v) → Matrix (Fin (χ a * k u)) (Fin (k v)) ℂ),
        (∀ u, Kraus.IsNormal (B u)) ∧ (∀ u, Kraus.IsUnital (B u)) ∧
        BlocksNotGaugePhaseEquiv B ∧ IsMultiBlockGroundSpace (P.interaction (x (φ n))) B ∧
        (∀ a u, IsBiorthogonalDecomposition (actTensor (O a) (B u))
          (fun q : (v : Fin s) × Fin (M' a u v) ↦ B q.1)
          (fun q ↦ VB a u q.1 q.2) (fun q ↦ WB a u q.1 q.2)) ∧
        (∀ (hM : M (x (φ n)) = M'),
          hM ▸ L (x (φ n)) = actionLMatrix WF VB WB) := fun n ↦ by
      have haux : ∀ {Dn : Fin s → ℕ} {Mn : Fin r → Fin s → Fin s → ℕ}
          (hd : Dn = k) (hm : Mn = M')
          (An : ∀ u, MPSTensor d (Dn u))
          (VAn : ∀ a u v, Fin (Mn a u v) → Matrix (Fin (Dn v)) (Fin (χ a * Dn u)) ℂ)
          (WAn : ∀ a u v, Fin (Mn a u v) → Matrix (Fin (χ a * Dn u)) (Fin (Dn v)) ℂ),
          (∀ u, Kraus.IsNormal (An u)) → (∀ u, Kraus.IsUnital (An u)) →
          BlocksNotGaugePhaseEquiv An → IsMultiBlockGroundSpace (P.interaction (x (φ n))) An →
          (∀ a u, IsBiorthogonalDecomposition (actTensor (O a) (An u))
            (fun q : (v : Fin s) × Fin (Mn a u v) ↦ An q.1)
            (fun q ↦ VAn a u q.1 q.2) (fun q ↦ WAn a u q.1 q.2)) →
          ∃ (B : ∀ u, MPSTensor d (k u))
            (VB : ∀ a u v, Fin (M' a u v) → Matrix (Fin (k v)) (Fin (χ a * k u)) ℂ)
            (WB : ∀ a u v, Fin (M' a u v) → Matrix (Fin (χ a * k u)) (Fin (k v)) ℂ),
            (∀ u, Kraus.IsNormal (B u)) ∧ (∀ u, Kraus.IsUnital (B u)) ∧
            BlocksNotGaugePhaseEquiv B ∧ IsMultiBlockGroundSpace (P.interaction (x (φ n))) B ∧
            (∀ a u, IsBiorthogonalDecomposition (actTensor (O a) (B u))
              (fun q : (v : Fin s) × Fin (M' a u v) ↦ B q.1)
              (fun q ↦ VB a u q.1 q.2) (fun q ↦ WB a u q.1 q.2)) ∧
            (∀ hM : Mn = M', hM ▸ actionLMatrix WF VAn WAn = actionLMatrix WF VB WB) := by
        rintro _ _ rfl rfl An VAn WAn h1 h2 h3 h4 h5
        exact ⟨An, VAn, WAn, h1, h2, h3, h4, h5, fun _ ↦ rfl⟩
      exact haux (hD_eq n) (hM_eq n) (A (x (φ n))) (VA (x (φ n))) (WA (x (φ n)))
        (hNorm (x (φ n))) (hU (x (φ n))) (hSep (x (φ n))) (hGS (x (φ n))) (hAct (x (φ n)))
    choose B VB WB hBN hBU hBSep hBGS hBAct hBL using hReidx
    have : ∀ u, NeZero (k u) := fun u ↦ ⟨(hkPos u).ne'⟩
    choose σs hσPD hσFix hσTr using
      fun n u ↦ mb_exists_faithful_adjoint_density' (hBN n u) (hBU n u)
    obtain ⟨b, τ, ψ, hψ, _, hτMem, _, hbLim, hτLim⟩ :=
      exists_simultaneous_subseq_unital_stationary B σs hBU
        (fun n u ↦ ⟨(hσPD n u).posSemidef, hσTr n u⟩) hσFix
    choose E K hK hSupport using fun u : Fin s ↦
      (hτMem u).1.isOrthogonalProjection_supportProj.exists_range_isometry
    have hhLim : Tendsto (fun n ↦ P.interaction (x (φ (ψ n)))) atTop (𝓝 (P.interaction t₀)) :=
      (P.continuous.continuousWithinAt t₀.property).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_subtype_val.continuousAt.tendsto.comp hx).comp
            (hφ.comp hψ).tendsto_atTop) (Eventually.of_forall fun n ↦ (x (φ (ψ n))).property))
    obtain ⟨σ, hM', G', hTend'⟩ :=
      exists_perm_regauged_tendsto_multiBlockActionLMatrix_of_uniform_gap
        hχ (hD t₀) hkPos VF WF hF
        (fun n ↦ P.hermitian _ (x (φ (ψ n))).property) (P.hermitian _ t₀.property) hhLim
        hΔ (fun n N hN ↦ hGap _ (x (φ (ψ n))).property N hN)
        (hNorm t₀) (hU t₀) (hSep t₀) (hGS t₀) (hAct t₀)
        (fun n ↦ hBN (ψ n)) (fun n ↦ hBU (ψ n)) (fun n ↦ hBSep (ψ n)) (fun n ↦ hBGS (ψ n))
        (fun n ↦ hBAct (ψ n)) (fun n ↦ hσFix (ψ n)) (fun n ↦ hσTr (ψ n))
        hbLim hτLim (fun u ↦ (hτMem u).1) hK hSupport (fun _ _ ↦ rfl) hq0.le hq1
        (fun n ↦ hTransfer _ (x (φ (ψ n))).property k hkPos (B (ψ n)) (hBN (ψ n)) (hBU (ψ n))
          (hBSep (ψ n)) (hBGS (ψ n)))
    let ρ : ℕ → ℕ := φ ∘ ψ
    have hMρ : ∀ n, M (x (ρ n)) = permuteMultiplicity σ (M t₀) := fun n ↦ (hM_eq (ψ n)).trans hM'
    let G : ∀ n, ∀ a u v, GL (Fin (M (x (ρ n)) a u v)) ℂ := fun n a u v ↦
      cast (congrArg (fun N' ↦ GL (Fin (N' a u v)) ℂ) (hM_eq (ψ n)).symm) (G' n a u v)
    refine ⟨ρ, σ, hMρ, G, hφ.comp hψ, hTend'.congr fun n ↦ ?_⟩
    have hEqCast : ∀ {M₁ M₂ M₃ : Fin r → Fin s → Fin s → ℕ} (h12 : M₁ = M₂) (h23 : M₂ = M₃)
        (L₁ : MultiBlockLSymbols Nf M₁) (L₂ : MultiBlockLSymbols Nf M₂)
        (G₂ : ∀ a u v, GL (Fin (M₂ a u v)) ℂ),
        h12 ▸ L₁ = L₂ →
        h23 ▸ regaugeMultiBlockLSymbols G₂ L₂ =
          (h12.trans h23) ▸ regaugeMultiBlockLSymbols
            (fun a u v ↦ cast (congrArg (fun N' ↦ GL (Fin (N' a u v)) ℂ) h12.symm) (G₂ a u v))
            L₁ := by rintro _ _ _ rfl rfl L₁ L₂ G₂ rfl; rfl
    exact hEqCast (hM_eq (ψ n)) hM' (L (x (ρ n)))
      (actionLMatrix WF (VB (ψ n)) (WB (ψ n))) (G' n) (hBL (ψ n) (hM_eq (ψ n)))

private theorem hasMultiBlockHaarCointegral_of_permGaugeEquiv {r s : ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    {L₀ : MultiBlockLSymbols Nf M₀} {L₁ : MultiBlockLSymbols Nf M₁}
    (hEq : MultiBlockLSymbolPermGaugeEquiv L₀ L₁) (hH : HasMultiBlockHaarCointegral L₁) :
    HasMultiBlockHaarCointegral L₀ := by
  obtain ⟨σ, rfl, G, hG⟩ := hEq
  dsimp only at hG; rw [hG]
  exact hasMultiBlockHaarCointegral_regauge G (hasMultiBlockHaarCointegral_permute σ hH)

/-- **Abstract clopen-orbit varying-multiplicity path invariance on `[0, 1]`:** along any family
`L t ∈ MultiBlockCoupledPentagonLocus F` with varying multiplicity tables `M t`, if every
coupled-pentagon solution equivalent to `L 0` under `MultiBlockLSymbolPermGaugeEquiv` is locally
rigid in `MultiBlockCoupledPentagonLocus F` and every block-permuted `GL`-orbit of `L 0` is closed
inside `MultiBlockCoupledPentagonLocus F`, then permuted regauged-subsequence convergence implies
`MultiBlockLSymbolPermGaugeEquiv (L 1) (L 0)`.
Source: GLM23, `arXiv:2203.12563v3`, §§3 & 5; ENO05, Thm. 2.28. -/
theorem multiBlockLSymbolPermGaugeEquiv_endpoints_of_localRigidity_and_orbitClosed
    {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf}
    (M : unitInterval → Fin r → Fin s → Fin s → ℕ)
    (L : ∀ t : unitInterval, MultiBlockLSymbols Nf (M t))
    (hMem : ∀ t : unitInterval, L t ∈ MultiBlockCoupledPentagonLocus F)
    (hOpen : ∀ {M' : Fin r → Fin s → Fin s → ℕ} (L' : MultiBlockLSymbols Nf M'),
      L' ∈ MultiBlockCoupledPentagonLocus F → MultiBlockLSymbolPermGaugeEquiv L' (L 0) →
      ∃ U : Set (MultiBlockLSymbols Nf M'), IsOpen U ∧ L' ∈ U ∧
        ∀ L'' ∈ U, MultiBlockCoupledPentagon F L'' → MultiBlockLSymbolGaugeEquiv L'' L')
    (hClosed : ∀ (τ : Equiv.Perm (Fin s))
      (L' : MultiBlockLSymbols Nf (permuteMultiplicity τ (M 0))),
      L' ∈ closure { X | MultiBlockLSymbolGaugeEquiv X (permuteMultiBlockLSymbols τ (L 0)) } →
      L' ∈ MultiBlockCoupledPentagonLocus F →
      MultiBlockLSymbolGaugeEquiv L' (permuteMultiBlockLSymbols τ (L 0)))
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
    by_contra hNot
    obtain ⟨x, hx, hBad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hNot)
    obtain ⟨ρ, σ, hM, G, _, hTend⟩ := hSeq t₀ x hx
    obtain ⟨U, hUopen, hLU, hUsub⟩ := hOpen (permuteMultiBlockLSymbols σ (L t₀))
      ⟨isInvertibleMultiBlockLSymbol_permute σ (hMem t₀).1,
       multiBlockCoupledPentagon_permute σ (hMem t₀).2⟩
      ((hPermEq σ (L t₀)).trans ht₀)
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
        (La : MultiBlockLSymbols Nf Ma) (Lb : MultiBlockLSymbols Nf Mb)
        (seq : ℕ → MultiBlockLSymbols Nf Ma),
        La ∈ MultiBlockCoupledPentagonLocus F →
        (∀ X : MultiBlockLSymbols Nf Mb,
          X ∈ closure { Y | MultiBlockLSymbolGaugeEquiv Y Lb } →
          X ∈ MultiBlockCoupledPentagonLocus F → MultiBlockLSymbolGaugeEquiv X Lb) →
        Tendsto seq atTop (𝓝 La) →
        (∀ n, MultiBlockLSymbolGaugeEquiv (hMab ▸ seq n) Lb) →
        MultiBlockLSymbolPermGaugeEquiv La Lb := by
      rintro _ _ rfl La Lb seq hLa hCl hT hOrb
      exact ⟨Equiv.refl _, rfl, hCl La (mem_closure_of_tendsto hT (Eventually.of_forall hOrb)) hLa⟩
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
      hStep hMeq (permuteMultiBlockLSymbols σ₂ (L t₀)) (permuteMultiBlockLSymbols τ (L 0))
        (fun n ↦ hM₂ (ψ n) ▸ regaugeMultiBlockLSymbols (G₂ (ψ n)) (L (x (ρ (ψ n)))))
        ⟨isInvertibleMultiBlockLSymbol_permute σ₂ (hMem t₀).1,
          multiBlockCoupledPentagon_permute σ₂ (hMem t₀).2⟩
        (hClosed τ) (hTend₂.comp hψ.tendsto_atTop) hOrb
    exact ((hPermEq σ₂ (L t₀)).symm.trans hPermTo0).trans (hPermEq τ (L 0))
  have hUniv := IsClopen.eq_univ ⟨hCclosed, hCopen⟩ ⟨0, MultiBlockLSymbolPermGaugeEquiv.refl _⟩
  exact (show (1 : unitInterval) ∈ C from hUniv.symm ▸ trivial)

/-- **Block-permutation-plus-`GL` path invariance on `[0, 1]`:** along any family `L t` in
`MultiBlockCoupledPentagonLocus F` with varying multiplicity tables `M t` and `t = 0` carrying
`HasMultiBlockHaarCointegral`, if every convergent parameter sequence has a subsequence whose
regauged `L`-symbols converge to a block permutation of the limit, then the endpoints satisfy
`MultiBlockLSymbolPermGaugeEquiv (L 1) (L 0)`.
Source: GLM23, `arXiv:2203.12563v3`, §§3 & 5; ENO05, Thm. 2.28. -/
theorem multiBlockLSymbolPermGaugeEquiv_endpoints_of_permuted_regauged_subsequence_path
    {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {F : FusionFSymbols Nf}
    (M : unitInterval → Fin r → Fin s → Fin s → ℕ)
    (L : ∀ t : unitInterval, MultiBlockLSymbols Nf (M t))
    (hMem : ∀ t : unitInterval, L t ∈ MultiBlockCoupledPentagonLocus F)
    (hHaar₀ : HasMultiBlockHaarCointegral (L 0))
    (hSeq : ∀ (t₀ : unitInterval) (x : ℕ → unitInterval), Tendsto x atTop (𝓝 t₀) →
      ∃ (ρ : ℕ → ℕ) (σ : Equiv.Perm (Fin s))
        (hM : ∀ n, M (x (ρ n)) = permuteMultiplicity σ (M t₀))
        (G : ∀ n, ∀ a u v, GL (Fin (M (x (ρ n)) a u v)) ℂ),
        StrictMono ρ ∧
        Tendsto (fun n ↦ hM n ▸ regaugeMultiBlockLSymbols (G n) (L (x (ρ n))))
          atTop (𝓝 (permuteMultiBlockLSymbols σ (L t₀)))) :
    MultiBlockLSymbolPermGaugeEquiv (L 1) (L 0) :=
  multiBlockLSymbolPermGaugeEquiv_endpoints_of_localRigidity_and_orbitClosed M L hMem
    (fun _ hL' hEq ↦ exists_open_nhds_multiBlockGaugeEquiv_of_mem_haarCoupledPentagon
      ⟨hL', hasMultiBlockHaarCointegral_of_permGaugeEquiv hEq hHaar₀⟩)
    (fun τ _ hCl hL' ↦ (closure_orbit_inter_multiBlockCoupledPentagon_eq_of_mem_haar
      ⟨⟨isInvertibleMultiBlockLSymbol_permute τ (hMem 0).1,
        multiBlockCoupledPentagon_permute τ (hMem 0).2⟩,
       hasMultiBlockHaarCointegral_permute τ hHaar₀⟩).subset ⟨hCl, hL'⟩)
    hSeq

end SubsequenceAndClopenness

/-! ### Unconditional varying-bond fixed-`F` endpoint necessity theorems -/

section UnconditionalNecessity

namespace MultiBlockFusionPointwiseNormalMPSGroundPath

variable {r s d : ℕ} {χ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
  {Nf : Fin r → Fin r → Fin r → ℕ} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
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

include hχ hD₀ hD₁ VF hF Q hA₀Norm hA₁Norm hA₀Sep hA₁Sep hEnd₀ hEnd₁ hAct₀ hAct₁

/-- **Unconditional multi-block varying-bond phase invariance from ONE Haar-cointegral endpoint
(fixed `F`):** along any `MultiBlockFusionPointwiseNormalMPSGroundPath s P` with `WF` satisfying
the fusion `F`-move, if the `t = 0` endpoint satisfies `HasMultiBlockHaarCointegral`, then the
endpoint `actionLMatrix` families satisfy `ActionLMatrixPermGaugeEquiv`.
Source: GLM23, `arXiv:2203.12563v3`, §§3 & 5 (lines 517–605, 1240–1331, 1551–1650). -/
theorem actionLMatrixPermGaugeEquiv_endpoints_of_hasMultiBlockHaarCointegral
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    (hHaar₀ : HasMultiBlockHaarCointegral (actionLMatrix WF VA₀ WA₀)) :
    ActionLMatrixPermGaugeEquiv WF VA₀ WA₀ WF VA₁ WA₁ := by
  obtain ⟨M, L, hMem, hMatchEnd, hSeq⟩ := Q.exists_subseq_perm_regauged_tendsto hχ VF WF hF
  have hEnd₀' : IsMultiBlockGroundSpace (P.interaction (0 : unitInterval)) A₀ := by
    change IsMultiBlockGroundSpace (P.interaction 0) A₀; rw [P.interaction_zero]; exact hEnd₀
  have hEnd₁' : IsMultiBlockGroundSpace (P.interaction (1 : unitInterval)) A₁ := by
    change IsMultiBlockGroundSpace (P.interaction 1) A₁; rw [P.interaction_one]; exact hEnd₁
  have hL0 := hMatchEnd 0 hD₀ hA₀Norm hA₀Sep hEnd₀' hAct₀
  have hL1 := hMatchEnd 1 hD₁ hA₁Norm hA₁Sep hEnd₁' hAct₁
  have hHaarL0 : HasMultiBlockHaarCointegral (L 0) :=
    hasMultiBlockHaarCointegral_of_permGaugeEquiv hL0 hHaar₀
  have h10 := multiBlockLSymbolPermGaugeEquiv_endpoints_of_permuted_regauged_subsequence_path
    M L (hMem F hFmove) hHaarL0 hSeq
  exact (multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mp
    ((hL0.symm.trans h10.symm).trans hL1)

/-- **Unconditional multi-block varying-bond phase invariance from ONE unitarizable fusion-ring
endpoint (fixed `F`).** -/
theorem actionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing_unitarizable
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    (hUnit₀ : IsUnitarizableMultiBlockLSymbol (actionLMatrix WF VA₀ WA₀)) :
    ActionLMatrixPermGaugeEquiv WF VA₀ WA₀ WF VA₁ WA₁ := by
  obtain ⟨Llen, hLpos, hSpan₀⟩ :=
    exists_positive_wordTupleSpanTop_of_isNormal_blocks hD₀ hA₀Norm hA₀Sep
  have hPent₀ := multiBlockCoupledPentagon_of_exact_action VF WF hF hAct₀ hA₀Norm hD₀ hFmove
    hLpos hSpan₀
  exact Q.actionLMatrixPermGaugeEquiv_endpoints_of_hasMultiBlockHaarCointegral hχ hD₀ hD₁ VF WF hF
    hA₀Norm hA₁Norm hA₀Sep hA₁Sep hEnd₀ hEnd₁ hAct₀ hAct₁ hFmove
    (hasMultiBlockHaarCointegral_of_isUnitarizable hN hMe hPent₀ hUnit₀)

/-- **Unconditional multi-block varying-bond unitary gauge necessity for fusion rings (fixed `F`)**
between unitary endpoint `actionLMatrix` families, combining multi-block local Ocneanu rigidity
with the coboundary-rescaled unitary gauge upgrade. -/
theorem unitaryActionLMatrixPermGaugeEquiv_endpoints_of_isFusionRing_isUnitary
    {e : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing Nf e dual)
    (hMe : ∀ x y : Fin s, M₀ e x y = if x = y then 1 else 0)
    {F : FusionFSymbols Nf} (hFmove : SatisfiesFusionSynthesisFMove WF F)
    (hU₀ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF VA₀ WA₀))
    (hU₁ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF VA₁ WA₁)) :
    UnitaryActionLMatrixPermGaugeEquiv WF VA₀ WA₀ WF VA₁ WA₁ := by
  obtain ⟨Llen, hLpos, hSpan₀⟩ :=
    exists_positive_wordTupleSpanTop_of_isNormal_blocks hD₀ hA₀Norm hA₀Sep
  have hPent₀ := multiBlockCoupledPentagon_of_exact_action VF WF hF hAct₀ hA₀Norm hD₀ hFmove
    hLpos hSpan₀
  have hH₀ := hasMultiBlockHaarCointegral_of_isUnitary hN hMe hPent₀ hU₀
  have hEq := Q.actionLMatrixPermGaugeEquiv_endpoints_of_hasMultiBlockHaarCointegral hχ hD₀ hD₁
    VF WF hF hA₀Norm hA₁Norm hA₀Sep hA₁Sep hEnd₀ hEnd₁ hAct₀ hAct₁ hFmove hH₀
  have hEqSym : MultiBlockLSymbolPermGaugeEquiv (actionLMatrix WF VA₁ WA₁)
      (actionLMatrix WF VA₀ WA₀) :=
    ((multiBlockLSymbolPermGaugeEquiv_iff_actionLMatrixPermGaugeEquiv ..).mpr hEq).symm
  exact (unitaryMultiBlockLSymbolPermGaugeEquiv_iff_unitaryActionLMatrixPermGaugeEquiv ..).mp
    (((unitaryMultiBlockLSymbolPermGaugeEquiv_iff_multiBlockLSymbolPermGaugeEquiv_of_isUnitary
      hU₀ hU₁ hH₀).mpr hEqSym).symm)

end MultiBlockFusionPointwiseNormalMPSGroundPath

end UnconditionalNecessity

end MPSTensor.MPOSymmetry
