/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Interaction.GappedInteractionPath
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockWordSpanNormalization
import TNLean.MPS.Symmetry.GroundPath.InjectiveTracePreservingGauge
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
   realization of degenerate `s`-block periodic ground spaces along a `MPOSymmetricGappedPath`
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
4. Periodic-adjoint unitalization (`exists_unital_normal_exact_action_of_periodicAdjoint`) and
   block separation from one-site spanning (`blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one`).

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
periodic ground spaces (`N ≥ 2`) of a `MPOSymmetricGappedPath`, with exact biorthogonal
multi-block action decompositions at each parameter `γ ∈ [0, 1]`. Neither constancy of the bond
dimensions or action multiplicities nor continuity or differentiability of tensors or action maps
is assumed.
Source: GLM23, `arXiv:2203.12563v3`, §5 (`defphase`, lines 1240–1331, 1551); SPC11, §II.F.2. -/
structure MultiBlockFusionPointwiseNormalMPSGroundPath {r d : ℕ} (s : ℕ) {χ : Fin r → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : MPOSymmetricGappedPath O h₀ h₁) where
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
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
    (_Q : MultiBlockFusionPointwiseNormalMPSGroundPath s P) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (D : Fin s → ℕ), (∀ x, 0 < D x) →
        ∀ (B : ∀ x : Fin s, MPSTensor d (D x)),
          (∀ x, Kraus.IsNormal (B x)) → (∀ x, Kraus.IsUnital (B x)) →
          BlocksNotGaugePhaseEquiv B → IsMultiBlockGroundSpace (P.interaction γ) B →
          ∀ (x : Fin s), ∀ z ∈ spectrum ℂ (Kraus.mapLM (B x)), z ≠ 1 → ‖z‖ ≤ q := by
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
    {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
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
    choose σs hσPD hσTr hσFix using
      fun n u ↦ exists_faithful_adjoint_density_of_isNormal_unital (hBN n u) (hBU n u)
    obtain ⟨b, τ, ψ, hψ, _, hτMem, _, hbLim, hτLim⟩ :=
      exists_simultaneous_subseq_unital_stationary B σs hBU
        (fun n u ↦ ⟨(hσPD n u).posSemidef, hσTr n u⟩) hσFix
    choose E K hK hSupport using fun u : Fin s ↦
      (hτMem u).1.isOrthogonalProjection_supportProj.exists_range_isometry
    have hhLim : Tendsto (fun n ↦ P.interaction (x (φ (ψ n)))) atTop (𝓝 (P.interaction t₀)) :=
      (P.continuous.continuousWithinAt t₀.property).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_subtypeVal.continuousAt.tendsto.comp hx).comp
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
  {h₀ h₁ : MPOTensor.ChainOperator d 2} {P : MPOSymmetricGappedPath O h₀ h₁}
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

/-! ### Periodic-adjoint unitalization and block separation -/

section PeriodicAdjointUnitalization

open scoped InnerProductSpace

private theorem mb_exists_unital_normal_pos {d D : ℕ} [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) :
    ∃ (B : MPSTensor d D) (X : GL (Fin D) ℂ) (ρ : ℝ),
      Kraus.IsNormal B ∧ Kraus.IsUnital B ∧ 0 < ρ ∧
      (∀ i, B i = ((ρ⁻¹ : ℝ) : ℂ) •
        ((X : Matrix _ _ ℂ) * A i * ((X⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ))) ∧
      SamePositiveMpvRay A B := by
  obtain ⟨B, r, _, _, hr, _, hBU, X, hX⟩ :=
    exists_unital_data_of_irreducible A (isIrreducibleFamily_of_isNormal A hA)
      (exists_apply_ne_zero_of_isNormal hA)
  let ρ : ℝ := Real.sqrt r
  have hρ : 0 < ρ := Real.sqrt_pos.mpr hr
  have hc : ((ρ⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hρ.ne')
  have hEq : ∀ i, B i = ((ρ⁻¹ : ℝ) : ℂ) •
      ((X : Matrix _ _ ℂ) * A i * ((X⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)) :=
    fun i ↦ by simpa only [ρ, Matrix.mul_smul, Matrix.smul_mul] using hX i
  exact ⟨B, X, ρ, isNormal_of_gaugeEquiv ((isNormal_smul_iff hc A).mpr hA) ⟨X, hX⟩, hBU, hρ, hEq,
    samePositiveMpvRay_of_smul_gaugeEquiv _ hc ⟨X, hX⟩⟩

/-- If a Gram-matrix sequence `G N → 1` intertwines rescaled nonnegative multiplicity matrices
`T a N z x = M a x z * (ρ z / ρ x)^N` via `G N * T a N = (T (dual a) N)ᴴ * G N`, then
every positive multiplicity entry satisfies `ρ z ≤ ρ x`. -/
private theorem rho_le_of_gram_intertwine {r s : ℕ} (M : Fin r → Fin s → Fin s → ℕ)
    (dual : Fin r → Fin r) {ρ : Fin s → ℝ} (hρ : ∀ x, 0 < ρ x)
    (G : ℕ → Matrix (Fin s) (Fin s) ℂ)
    (hG : ∀ y z, Tendsto (fun N ↦ G N y z) atTop (𝓝 ((1 : Matrix (Fin s) (Fin s) ℂ) y z)))
    (hAdjGT : ∀ a (N : ℕ), 2 ≤ N →
      G N * (Matrix.of fun z x ↦ (M a x z : ℂ) * (((ρ z / ρ x : ℝ) : ℂ) ^ N)) =
      (Matrix.of fun z x ↦ (M (dual a) x z : ℂ) * (((ρ z / ρ x : ℝ) : ℂ) ^ N))ᴴ * G N) :
    ∀ a x z, 0 < M a x z → ρ z ≤ ρ x := by
  let T : Fin r → ℕ → Matrix (Fin s) (Fin s) ℂ :=
    fun a N ↦ Matrix.of fun z x ↦ (M a x z : ℂ) * (((ρ z / ρ x : ℝ) : ℂ) ^ N)
  by_contra! hex
  let S : Finset (Fin r × Fin s × Fin s) :=
    Finset.univ.filter fun p ↦ 0 < M p.fst p.snd.fst p.snd.snd
  have hSne : S.Nonempty := by
    rcases hex with ⟨a, x, z, hm, _⟩
    exact ⟨(a, x, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
  obtain ⟨⟨a₀, x₀, z₀⟩, hmem₀, hmax₀⟩ := S.exists_max_image (fun p ↦ ρ p.snd.snd / ρ p.snd.fst) hSne
  have hm₀ : 0 < M a₀ x₀ z₀ := (Finset.mem_filter.mp hmem₀).right
  let lam : ℝ := ρ z₀ / ρ x₀
  have hlam_gt : 1 < lam := by
    rcases hex with ⟨a, x, z, hm, hgt⟩
    have h1 : 1 < ρ z / ρ x := (one_lt_div (hρ x)).mpr hgt
    exact h1.trans_le (hmax₀ (a, x, z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt
  have hbound : ∀ a u v, 0 < M a u v → ρ v / (ρ u * lam) ≤ 1 := fun a u v hm ↦ by
    have h1 : ρ v / ρ u ≤ lam := hmax₀ (a, u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    rw [div_le_one (mul_pos (hρ u) hlam_pos)]
    exact (div_le_iff₀ (hρ u)).mp h1 |>.trans_eq (mul_comm _ _)
  have hLlim : Tendsto (fun N ↦ ((lam⁻¹ : ℝ) : ℂ) ^ N * (G N * T a₀ N) z₀ x₀) atTop
      (𝓝 (M a₀ x₀ z₀ : ℂ)) := by
    have hsum : Tendsto (fun N ↦ ∑ w : Fin s,
          G N z₀ w * ((M a₀ x₀ w : ℂ) * (((ρ w / (ρ x₀ * lam) : ℝ) : ℂ) ^ N))) atTop
        (𝓝 (∑ w : Fin s, if w = z₀ then (M a₀ x₀ z₀ : ℂ) else 0)) := by
      refine tendsto_finsetSum Finset.univ fun w _ ↦ ?_
      by_cases hw : w = z₀
      · rw [hw]
        have h1 : ρ z₀ / (ρ x₀ * lam) = 1 := by
          dsimp only [lam]; field_simp [(hρ x₀).ne', (hρ z₀).ne']
        simp only [↓reduceIte, h1, Complex.ofReal_one, one_pow, mul_one]
        simpa only [Matrix.one_apply_eq, one_mul] using (hG z₀ z₀).mul_const (M a₀ x₀ z₀ : ℂ)
      · simp only [hw, ↓reduceIte]
        by_cases hmw : M a₀ x₀ w = 0
        · simpa only [hmw, Nat.cast_zero, zero_mul, mul_zero] using tendsto_const_nhds
        · have hle1 : ρ w / (ρ x₀ * lam) ≤ 1 := hbound a₀ x₀ w (Nat.pos_of_ne_zero hmw)
          have hnn : 0 ≤ ρ w / (ρ x₀ * lam) :=
            div_nonneg (hρ w).le (mul_pos (hρ x₀) hlam_pos).le
          refine squeeze_zero_norm (fun N ↦ ?_) (by
            simpa only [Matrix.one_apply_ne (Ne.symm hw), norm_zero, zero_mul] using
              (hG z₀ w).norm.mul_const (M a₀ x₀ w : ℝ))
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg hnn]
          calc ‖G N z₀ w‖ * ((M a₀ x₀ w : ℝ) * (ρ w / (ρ x₀ * lam)) ^ N)
              ≤ ‖G N z₀ w‖ * ((M a₀ x₀ w : ℝ) * 1) := by
                gcongr; exact pow_le_one₀ hnn hle1
            _ = ‖G N z₀ w‖ * (M a₀ x₀ w : ℝ) := by rw [mul_one]
    have heq_sum : (∑ w : Fin s, if w = z₀ then (M a₀ x₀ z₀ : ℂ) else 0) = (M a₀ x₀ z₀ : ℂ) := by
      simp
    rw [heq_sum] at hsum
    refine hsum.congr fun N ↦ ?_
    simp only [Matrix.mul_apply, T, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show (ρ w / (ρ x₀ * lam) : ℝ) = lam⁻¹ * (ρ w / ρ x₀) by ring, Complex.ofReal_mul,
      mul_pow]
    ring
  have hRlim : Tendsto (fun N ↦ ((lam⁻¹ : ℝ) : ℂ) ^ N * ((T (dual a₀) N)ᴴ * G N) z₀ x₀) atTop
      (𝓝 0) := by
    have hsum : Tendsto (fun N ↦ ∑ w : Fin s,
          ((M (dual a₀) z₀ w : ℂ) * (((ρ w / (ρ z₀ * lam) : ℝ) : ℂ) ^ N)) * G N w x₀) atTop
        (𝓝 (∑ _w : Fin s, (0 : ℂ))) := by
      refine tendsto_finsetSum Finset.univ fun w _ ↦ ?_
      by_cases hmw : M (dual a₀) z₀ w = 0
      · simpa only [hmw, Nat.cast_zero, zero_mul] using tendsto_const_nhds
      · by_cases hw : w = x₀
        · rw [hw]
          have hlt1 : ρ x₀ / (ρ z₀ * lam) < 1 := by
            rw [div_lt_one (mul_pos (hρ z₀) hlam_pos)]
            have h1 : ρ x₀ < ρ z₀ := (one_lt_div (hρ x₀)).mp hlam_gt
            have h2 : ρ z₀ < ρ z₀ * lam := lt_mul_of_one_lt_right (hρ z₀) hlam_gt
            linarith
          have hnn : 0 ≤ ρ x₀ / (ρ z₀ * lam) :=
            div_nonneg (hρ x₀).le (mul_pos (hρ z₀) hlam_pos).le
          have hpow : Tendsto (fun N ↦ (((ρ x₀ / (ρ z₀ * lam) : ℝ) : ℂ) ^ N)) atTop (𝓝 0) := by
            have hR := tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1
            simpa only [Function.comp_def, Complex.ofReal_pow, Complex.ofReal_zero] using
              (Complex.continuous_ofReal.tendsto 0).comp hR
          simpa only [mul_zero, zero_mul] using
            (tendsto_const_nhds.mul hpow).mul (hG x₀ x₀)
        · have hle1 : ρ w / (ρ z₀ * lam) ≤ 1 := hbound (dual a₀) z₀ w (Nat.pos_of_ne_zero hmw)
          have hnn : 0 ≤ ρ w / (ρ z₀ * lam) :=
            div_nonneg (hρ w).le (mul_pos (hρ z₀) hlam_pos).le
          refine squeeze_zero_norm (fun N ↦ ?_) (by
            simpa only [Matrix.one_apply_ne hw, norm_zero, mul_zero] using
              tendsto_const_nhds.mul (hG w x₀).norm :
              Tendsto (fun N ↦ (M (dual a₀) z₀ w : ℝ) * ‖G N w x₀‖) atTop (𝓝 0))
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
            Real.norm_of_nonneg hnn]
          calc (M (dual a₀) z₀ w : ℝ) * (ρ w / (ρ z₀ * lam)) ^ N * ‖G N w x₀‖
              ≤ (M (dual a₀) z₀ w : ℝ) * 1 * ‖G N w x₀‖ := by
                gcongr; exact pow_le_one₀ hnn hle1
            _ = (M (dual a₀) z₀ w : ℝ) * ‖G N w x₀‖ := by rw [mul_one]
    simp only [Finset.sum_const_zero] at hsum
    refine hsum.congr fun N ↦ ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, T, Matrix.of_apply, Finset.mul_sum,
      star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_natCast]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show (ρ w / (ρ z₀ * lam) : ℝ) = lam⁻¹ * (ρ w / ρ z₀) by ring, Complex.ofReal_mul,
      mul_pow]
    ring
  have hEq0 : (M a₀ x₀ z₀ : ℂ) = 0 := tendsto_nhds_unique hLlim
    (hRlim.congr' ((eventually_ge_atTop 2).mono fun N hN ↦ by
      dsimp only; rw [hAdjGT a₀ N hN]))
  exact Nat.cast_ne_zero.mpr hm₀.ne' hEq0

/-- **Periodic-adjoint unitalization preserving exact multi-block action:** if a finite MPO family
`O` satisfies `(mpo (O a) N)ᴴ = mpo (O (dual a)) N` (`N ≥ 2`) with
`0 < M a x y → 0 < M (dual a) y x`, then any normal positive-bond pairwise gauge-phase-inequivalent
block family `C` with exact biorthogonal action under `O` admits a unital normal gauge `B`
preserving `SamePositiveMpvRay`, `BlocksNotGaugePhaseEquiv`, and exact biorthogonal action. -/
theorem exists_unital_normal_exact_action_of_periodicAdjoint {d r s : ℕ} {χ : Fin r → ℕ}
    {D : Fin s → ℕ} {M : Fin r → Fin s → Fin s → ℕ} (hD : ∀ x, 0 < D x)
    {O : ∀ a : Fin r, MPOTensor d (χ a)} (dual : Fin r → Fin r)
    (hAdj : ∀ a (N : ℕ), 2 ≤ N → (mpo (O a) N)ᴴ = mpo (O (dual a)) N)
    (hDualM : ∀ a x y, 0 < M a x y → 0 < M (dual a) y x)
    {C : ∀ x : Fin s, MPSTensor d (D x)} (hNorm : ∀ x, Kraus.IsNormal (C x))
    (hSep : BlocksNotGaugePhaseEquiv C)
    {VC : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WC : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hAct : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (C x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ C q.fst)
      (fun q ↦ VC a x q.fst q.snd) (fun q ↦ WC a x q.fst q.snd)) :
    ∃ (B : ∀ x : Fin s, MPSTensor d (D x))
      (VB : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
      (WB : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ),
      (∀ x, Kraus.IsNormal (B x) ∧ Kraus.IsUnital (B x)) ∧
      BlocksNotGaugePhaseEquiv B ∧
      (∀ x, SamePositiveMpvRay (C x) (B x)) ∧
      (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (B x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ B q.fst)
        (fun q ↦ VB a x q.fst q.snd) (fun q ↦ WB a x q.fst q.snd)) := by
  classical
  have : ∀ x, NeZero (D x) := fun x ↦ ⟨(hD x).ne'⟩
  choose B X ρ hBN hBU hρ hBeq hRay using fun x ↦ mb_exists_unital_normal_pos (hNorm x)
  have hBSep : BlocksNotGaugePhaseEquiv B := fun x y hxy hdim hGP ↦ by
    apply hSep x y hxy hdim
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (S T : MPSTensor d n₁),
        GaugePhaseEquiv S T →
        GaugePhaseEquiv (cast (congrArg (MPSTensor d) h) S)
          (cast (congrArg (MPSTensor d) h) T) := by rintro _ _ rfl _ _ h; exact h
    have hcx : ((ρ x)⁻¹ : ℂ) ≠ 0 := by exact_mod_cast (inv_ne_zero (hρ x).ne')
    have hcy : ((ρ y)⁻¹ : ℂ) ≠ 0 := by exact_mod_cast (inv_ne_zero (hρ y).ne')
    exact gaugePhaseEquiv_trans_same_dim
      (hcast hdim (C x) (B x) ⟨X x, ((ρ x)⁻¹ : ℂ), hcx, fun i ↦ by simpa using hBeq x i⟩)
      (gaugePhaseEquiv_trans_same_dim hGP
        (gaugePhaseEquiv_symm_same_dim ⟨X y, ((ρ y)⁻¹ : ℂ), hcy, fun i ↦ by simpa using hBeq y i⟩))
  let G : ℕ → Matrix (Fin s) (Fin s) ℂ :=
    fun N ↦ Matrix.of fun y z ↦ ⟪mpvState (B y) N, mpvState (B z) N⟫_ℂ
  have hG : ∀ y z, Tendsto (fun N ↦ G N y z) atTop
      (𝓝 ((1 : Matrix (Fin s) (Fin s) ℂ) y z)) := fun y z ↦ by
    by_cases hyz : y = z
    · subst hyz; rw [Matrix.one_apply_eq]
      have hNT : IsNormalTensor (B y) :=
        (isNormalTensor_iff_isNormal_and_spectralRadius_eq_one (B y)).mpr ⟨hBN y,
          (Kraus.isPositiveMap_mapLM (B y)).spectralRadius_eq_one_of_map_one_eq_one
            (Kraus.map_one_of_isUnital (B y) (hBU y))⟩
      exact hNT.selfOverlap_tendsto_one.congr fun N ↦ by
        simp only [G, Matrix.of_apply, mpvOverlap, PiLp.inner_apply, mpvState_apply,
          RCLike.inner_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]
    · rw [Matrix.one_apply_ne hyz]
      have hRad := mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital
        (hBN y) (hBU y) (hBN z) (hBU z) fun hdim ↦ hBSep y z hyz hdim
      have hOv := mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one (B z) (B y) hRad
      exact hOv.congr fun N ↦ by
        simp only [G, Matrix.of_apply, mpvOverlap, PiLp.inner_apply, mpvState_apply,
          RCLike.inner_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]
  have hmpvB : ∀ x N s₀, mpv (B x) s₀ = ((ρ x : ℂ)⁻¹) ^ N * mpv (C x) s₀ := fun x N s₀ ↦ by
    rw [show B x = fun i ↦ ((ρ x : ℂ)⁻¹) • ((X x).val * C x i * ((X x)⁻¹ : GL _ ℂ).val) from
      funext fun i ↦ by simpa only [Complex.ofReal_inv] using hBeq x i,
      mpv_smul, (GaugeEquiv.sameMPV (⟨X x, fun _ ↦ rfl⟩ : GaugeEquiv (C x) _)) N s₀]
  let T : Fin r → ℕ → Matrix (Fin s) (Fin s) ℂ :=
    fun a N ↦ Matrix.of fun z x ↦ (M a x z : ℂ) * (((ρ z / ρ x : ℝ) : ℂ) ^ N)
  have hMpoB : ∀ a x (N : ℕ), 1 ≤ N →
      Matrix.toEuclideanLin (mpo (O a) N) (mpvState (B x) N) =
        ∑ z : Fin s, T a N z x • mpvState (B z) N := fun a x N hN ↦ by
    apply PiLp.ext; intro s₀
    have hactC : (mpo (O a) N *ᵥ fun t ↦ mpv (C x) t) s₀ =
        ∑ z : Fin s, (M a x z : ℂ) * mpv (C z) s₀ :=
      congrFun (isMPOSymmetricFamily_of_biorthogonalDecompositions VC WC hAct a x N hN) s₀
    change (mpo (O a) N *ᵥ fun t ↦ mpv (B x) t) s₀ =
      (∑ z : Fin s, T a N z x • mpvState (B z) N) s₀
    have hscaled : (mpo (O a) N *ᵥ fun t ↦ mpv (B x) t) s₀ =
        ((ρ x : ℂ)⁻¹) ^ N * (mpo (O a) N *ᵥ fun t ↦ mpv (C x) t) s₀ := by
      simp only [Matrix.mulVec, dotProduct, hmpvB x N, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hscaled, hactC, Finset.mul_sum]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, mpvState_apply,
      smul_eq_mul, T, Matrix.of_apply, Complex.ofReal_div]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hmpvB z N s₀, inv_pow, inv_pow, div_pow]
    have hρx : (ρ x : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr (hρ x).ne')
    have hρz : (ρ z : ℂ) ^ N ≠ 0 := pow_ne_zero N (Complex.ofReal_ne_zero.mpr (hρ z).ne')
    field_simp [hρx, hρz]
  have hAdjGT : ∀ a (N : ℕ), 2 ≤ N → G N * T a N = (T (dual a) N)ᴴ * G N := fun a N hN ↦ by
    ext y x
    have h1 : ⟪mpvState (B y) N, Matrix.toEuclideanLin (mpo (O a) N) (mpvState (B x) N)⟫_ℂ =
        (G N * T a N) y x := by
      rw [hMpoB a x N (by omega), inner_sum]
      simp only [inner_smul_right, Matrix.mul_apply, G, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have h2 : ⟪mpvState (B y) N, Matrix.toEuclideanLin (mpo (O a) N) (mpvState (B x) N)⟫_ℂ =
        ((T (dual a) N)ᴴ * G N) y x := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hAdj a N hN, hMpoB (dual a) y N (by omega), sum_inner]
      simp only [inner_smul_left, Matrix.mul_apply, Matrix.conjTranspose_apply, G, Matrix.of_apply,
        RCLike.star_def]
    exact h1.symm.trans h2
  have hLe : ∀ a x z, 0 < M a x z → ρ z ≤ ρ x :=
    rho_le_of_gram_intertwine M dual hρ G hG hAdjGT
  have hLock : ∀ a x y, 0 < M a x y → ρ x = ρ y := fun a x y hm ↦
    le_antisymm (hLe (dual a) y x (hDualM a x y hm)) (hLe a x y hm)
  let VB : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ :=
    fun a x y μ ↦ (X y).val * VC a x y μ * idKron (χ a) ((X x)⁻¹ : GL _ ℂ).val
  let WB : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ :=
    fun a x y μ ↦ idKron (χ a) (X x).val * WC a x y μ * ((X y)⁻¹ : GL _ ℂ).val
  have hXinv : ∀ x, ((X x)⁻¹ : GL _ ℂ).val * (X x).val = 1 := fun x ↦ Units.inv_mul (X x)
  have hXmul : ∀ x, (X x).val * ((X x)⁻¹ : GL _ ℂ).val = 1 := fun x ↦ Units.mul_inv (X x)
  refine ⟨B, VB, WB, fun x ↦ ⟨hBN x, hBU x⟩, hBSep, hRay,
    fun a x ↦ ⟨fun ⟨y, μ⟩ ↦ ?_, fun ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ hne ↦ ?_, fun p ↦ ?_⟩⟩
  · simp only [VB, WB, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (idKron (χ a) ((X x)⁻¹).val), idKron_mul, hXinv x, idKron_one,
      Matrix.one_mul, ← Matrix.mul_assoc (VC a x y μ), (hAct a x).retract ⟨y, μ⟩,
      Matrix.one_mul, hXmul y]
  · simp only [VB, WB, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (idKron (χ a) ((X x)⁻¹).val), idKron_mul, hXinv x, idKron_one,
      Matrix.one_mul, ← Matrix.mul_assoc (VC a x y₁ μ₁),
      (hAct a x).orthogonal ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ hne, Matrix.zero_mul, Matrix.mul_zero]
  · have hact : actTensor (O a) (B x) p =
        (((ρ x)⁻¹ : ℝ) : ℂ) • (idKron (χ a) (X x).val * actTensor (O a) (C x) p *
          idKron (χ a) ((X x)⁻¹).val) := by
      rw [show B x = fun i ↦ (((ρ x)⁻¹ : ℝ) : ℂ) • ((X x).val * C x i * ((X x)⁻¹).val) from
        funext (hBeq x), actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum,
        submatrix_sum_mul_idKron]
      ext u v; simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hact, (hAct a x).letter p, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum,
      Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [hLock a x y (Nat.pos_of_ne_zero (Fin.pos μ).ne'), hBeq y p]
    simp only [VB, WB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((X y)⁻¹).val (X y).val, hXinv y, Matrix.one_mul]

/-- Simultaneous one-site spanning `WordTupleSpanTop A 1` with positive bond dimensions implies
`BlocksNotGaugePhaseEquiv A`. -/
theorem blocksNotGaugePhaseEquiv_of_wordTupleSpanTop_one {d s : ℕ} {D : Fin s → ℕ}
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)} (hSpan : WordTupleSpanTop A 1) :
    BlocksNotGaugePhaseEquiv A := fun x y hxy hdim ↦ by
  have : ∀ z, NeZero (D z) := fun z ↦ ⟨(hD z).ne'⟩
  simpa only [eqRec_eq_cast] using
    MPSTensor.not_gaugePhaseEquiv_of_wordTupleSpanTop A hSpan y x (Ne.symm hxy) hdim

end PeriodicAdjointUnitalization

end MPSTensor.MPOSymmetry
