/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.GappedPath.ExactMPSPhaseGaugeInvariance
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockOcneanuRigidity
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.MultiBlockPointwiseSequenceStability

/-!
# Same-ground-space invariance and Schur uniqueness of multi-block `actionLMatrix`

Supplies the static multi-block uniqueness results used by varying-bond pointwise-normal phase
invariance (`MultiBlockPointwisePhaseInvariance`) and multi-block phase classification:

1. `exists_positive_wordTupleSpanTop_of_isNormal_blocks`: any family of individually normal,
   positive-bond, pairwise gauge-phase-inequivalent MPS blocks (without assuming unitality or
   spectral radius `1`) admits a positive simultaneous word-span length `WordTupleSpanTop B L`.
2. `multiBlockLSymbolGaugeEquiv_of_same_blocks`: any two exact biorthogonal multi-block action
   decompositions `(V₁, W₁)` and `(V₂, W₂)` on the same normal positive-bond pairwise
   gauge-phase-inequivalent blocks `B` have `GL`-gauge-equivalent `actionLMatrix` families.
3. `actionLMatrixPermGaugeEquiv_of_same_multiBlockGroundSpace`: any normal positive-bond pairwise
   gauge-phase-inequivalent family `A` (not assumed unital) and unital normal family `B`
   generating the same periodic ground space `IsMultiBlockGroundSpace h` have
   block-permutation-plus-`GL` gauge-equivalent `actionLMatrix` families.
4. `unitaryMultiBlockLSymbolPermGaugeEquiv_iff_multiBlockLSymbolPermGaugeEquiv_of_isUnitary`:
   automatic unitary gauge upgrade for block-permutation-plus-gauge equivalence between unitary
   multi-block `L`-symbols whenever the target carries `HasMultiBlockHaarCointegral`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §§3 & 5 (lines 517–605, 1551–1650).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

noncomputable section

open Filter Topology MPOTensor MPSTensor MPTensor
open scoped BigOperators Matrix Kronecker InnerProductSpace

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

/-! ### Auxiliary normalization, Gram convergence, and simultaneous word span -/

section NormalizationAndWordSpan

private theorem mb_exists_unital_normal_of_normal {d D : ℕ} [NeZero D] {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) :
    ∃ (B : MPSTensor d D) (X : GL (Fin D) ℂ) (c : ℂ),
      Kraus.IsNormal B ∧ Kraus.IsUnital B ∧ c ≠ 0 ∧
      (∀ i, B i = c • ((X : Matrix _ _ ℂ) * A i * ((X⁻¹ : GL (Fin D) ℂ) : Matrix _ _ ℂ))) ∧
      SamePositiveMpvRay A B := by
  obtain ⟨B, r, _, _, hr, _, hBU, X, hX⟩ :=
    exists_unital_data_of_irreducible A (isIrreducibleFamily_of_isNormal A hA)
      (exists_apply_ne_zero_of_isNormal hA)
  let c : ℂ := ((Real.sqrt r)⁻¹ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr hr).ne')
  have hEq : ∀ i, B i = c • ((X : Matrix _ _ ℂ) * A i * ((X⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)) :=
    fun i ↦ by simpa only [c, Matrix.mul_smul, Matrix.smul_mul] using hX i
  exact ⟨B, X, c, isNormal_of_gaugeEquiv ((isNormal_smul_iff hc A).2 hA) ⟨X, hX⟩, hBU, hc, hEq,
    samePositiveMpvRay_of_smul_gaugeEquiv c hc ⟨X, hX⟩⟩

private theorem mb_mpvOverlap_tendsto_zero_unital {d D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂]
    {A : MPSTensor d D₁} {B : MPSTensor d D₂}
    (hNA : Kraus.IsNormal A) (hUA : Kraus.IsUnital A)
    (hNB : Kraus.IsNormal B) (hUB : Kraus.IsUnital B)
    (hne : ∀ h : D₁ = D₂, ¬ GaugePhaseEquiv (cast (congrArg (MPSTensor d) h) A) B) :
    Tendsto (fun N ↦ ⟪mpvState A N, mpvState B N⟫_ℂ) atTop (𝓝 0) := by
  have hRad := mixedMapSpectralRadius_lt_one_of_not_gaugePhase_unital hNA hUA hNB hUB hne
  have hOv := mpvOverlap_tendsto_zero_of_mixedTransferSpectralRadius_lt_one B A hRad
  refine hOv.congr fun N ↦ ?_
  simp only [mpvOverlap, PiLp.inner_apply, mpvState_apply, RCLike.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]

private theorem mb_gram_tendsto_one_of_unital_normal {d s : ℕ} {D : Fin s → ℕ}
    (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)}
    (hNorm : ∀ x, Kraus.IsNormal (A x)) (hU : ∀ x, Kraus.IsUnital (A x))
    (hSep : BlocksNotGaugePhaseEquiv A) :
    Tendsto (fun N ↦ Matrix.of fun y z : Fin s ↦ ⟪mpvState (A y) N, mpvState (A z) N⟫_ℂ)
      atTop (𝓝 (1 : Matrix (Fin s) (Fin s) ℂ)) := by
  have : ∀ x, NeZero (D x) := fun x ↦ ⟨(hD x).ne'⟩
  refine tendsto_pi_nhds.mpr fun y ↦ tendsto_pi_nhds.mpr fun z ↦ ?_
  by_cases hyz : y = z
  · subst hyz
    have h1 : (1 : Matrix (Fin s) (Fin s) ℂ) y y = 1 := Matrix.one_apply_eq y
    rw [h1]
    have hNT : IsNormalTensor (A y) :=
      (isNormalTensor_iff_isNormal_and_spectralRadius_eq_one (A y)).mpr ⟨hNorm y,
        (Kraus.isPositiveMap_mapLM (A y)).spectralRadius_eq_one_of_map_one_eq_one
          (Kraus.map_one_of_isUnital (A y) (hU y))⟩
    exact hNT.selfOverlap_tendsto_one.congr fun N ↦ by
      simp only [mpvOverlap, PiLp.inner_apply, mpvState_apply, RCLike.inner_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.star_def, mul_comm]
  · have h0 : (1 : Matrix (Fin s) (Fin s) ℂ) y z = 0 := Matrix.one_apply_ne hyz
    rw [h0]
    exact (mb_mpvOverlap_tendsto_zero_unital (hNorm y) (hU y) (hNorm z) (hU z)
      fun hdim ↦ hSep y z hyz hdim).congr fun _ ↦ rfl

private theorem mb_norm_tendsto_one_of_gram {d s : ℕ} {D : Fin s → ℕ}
    {A : ∀ x : Fin s, MPSTensor d (D x)}
    (hG : Tendsto (fun N ↦ Matrix.of fun y z : Fin s ↦ ⟪mpvState (A y) N, mpvState (A z) N⟫_ℂ)
      atTop (𝓝 (1 : Matrix (Fin s) (Fin s) ℂ))) (y : Fin s) :
    Tendsto (fun N ↦ ‖mpvState (A y) N‖) atTop (𝓝 1) := by
  have hself : Tendsto (fun N ↦ ⟪mpvState (A y) N, mpvState (A y) N⟫_ℂ) atTop (𝓝 1) := by
    have h1 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hG y) y
    have hone : (1 : Matrix (Fin s) (Fin s) ℂ) y y = 1 := Matrix.one_apply_eq y
    simpa only [Matrix.of_apply, hone] using h1
  have hsqrt : Tendsto (fun N ↦ Real.sqrt (⟪mpvState (A y) N, mpvState (A y) N⟫_ℂ).re)
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.one_re, Real.sqrt_one] using
      (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp hself
  exact hsqrt.congr fun N ↦ by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow, Real.sqrt_sq (norm_nonneg _)]

private theorem mb_evalWord_intertwine_left {α : Type*} {D₁ D₂ : ℕ}
    (B : MPTensor α (Fin D₁)) (C : MPTensor α (Fin D₂)) (P : Matrix (Fin D₂) (Fin D₁) ℂ)
    (h : ∀ i, P * B i = C i * P) : ∀ w : List α, P * Kraus.evalWord B w = Kraus.evalWord C w * P
  | [] => by simp only [Kraus.evalWord_nil, Matrix.mul_one, Matrix.one_mul]
  | i :: w => by
    simp only [Kraus.evalWord_cons, ← Matrix.mul_assoc, h i]
    rw [Matrix.mul_assoc, mb_evalWord_intertwine_left B C P h w, ← Matrix.mul_assoc]

private theorem mb_evalWord_intertwine_right {α : Type*} {D₁ D₂ : ℕ}
    (B : MPTensor α (Fin D₁)) (C : MPTensor α (Fin D₂)) (Q : Matrix (Fin D₁) (Fin D₂) ℂ)
    (h : ∀ i, B i * Q = Q * C i) : ∀ w : List α, Kraus.evalWord B w * Q = Q * Kraus.evalWord C w
  | [] => by simp only [Kraus.evalWord_nil, Matrix.mul_one, Matrix.one_mul]
  | i :: w => by
    simp only [Kraus.evalWord_cons, Matrix.mul_assoc, mb_evalWord_intertwine_right B C Q h w]
    rw [← Matrix.mul_assoc, h i, Matrix.mul_assoc]

private theorem mb_evalWord_conj_smul {d D : ℕ} {A B : MPSTensor d D}
    (X : GL (Fin D) ℂ) (c : ℂ) (hRel : ∀ i, B i = c • (X.val * A i * ((X⁻¹ : GL _ ℂ).val)))
    (w : List (Fin d)) :
    Kraus.evalWord B w = c ^ w.length • (X.val * Kraus.evalWord A w * ((X⁻¹ : GL _ ℂ).val)) := by
  rw [show B = fun i ↦ c • (X.val * A i * ((X⁻¹ : GL _ ℂ).val)) from funext hRel,
    Kraus.evalWord_smul, evalWord_gauge X (fun _ ↦ rfl)]

private theorem mb_eq_inv_dim_trace_smul_one_of_commute {d D : ℕ} {A : MPSTensor d D}
    (hA : Kraus.IsNormal A) (hD : 0 < D) (S : Matrix (Fin D) (Fin D) ℂ)
    (hS : ∀ i, S * A i = A i * S) : S = ((D : ℂ)⁻¹ * S.trace) • 1 := by
  obtain ⟨z, hz⟩ := hA.eq_smul_one_of_commute hS
  rw [hz, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
    mul_comm _ z, mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hD.ne'), mul_one]

/-- Any family of individually normal, positive-bond, pairwise gauge-phase-inequivalent MPS blocks
admits a positive simultaneous word-span length `WordTupleSpanTop B L` (without assuming unitality
or spectral radius `1`). -/
theorem exists_positive_wordTupleSpanTop_of_isNormal_blocks {d s : ℕ} {D : Fin s → ℕ}
    (hD : ∀ x, 0 < D x) {B : ∀ x : Fin s, MPSTensor d (D x)}
    (hBNorm : ∀ x, Kraus.IsNormal (B x)) (hBSep : BlocksNotGaugePhaseEquiv B) :
    ∃ Llen : ℕ, 0 < Llen ∧ WordTupleSpanTop B Llen := by
  have : ∀ x, NeZero (D x) := fun x ↦ ⟨(hD x).ne'⟩
  choose Bu Xu cu hBuN hBuU hcu hBuEq _ using fun x ↦ mb_exists_unital_normal_of_normal (hBNorm x)
  have hBuNT : ∀ x, IsNormalTensor (Bu x) := fun x ↦
    (isNormalTensor_iff_isNormal_and_spectralRadius_eq_one (Bu x)).mpr ⟨hBuN x,
      (Kraus.isPositiveMap_mapLM (Bu x)).spectralRadius_eq_one_of_map_one_eq_one
        (Kraus.map_one_of_isUnital (Bu x) (hBuU x))⟩
  have hBuSep : BlocksNotGaugePhaseEquiv Bu := fun x y hxy hdim hGP ↦ by
    apply hBSep x y hxy hdim
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (X Y : MPSTensor d n₁),
        GaugePhaseEquiv X Y →
        GaugePhaseEquiv (cast (congrArg (MPSTensor d) h) X)
          (cast (congrArg (MPSTensor d) h) Y) := by rintro n₁ _ rfl X Y h; exact h
    exact gaugePhaseEquiv_trans_same_dim (hcast hdim (B x) (Bu x) ⟨Xu x, cu x, hcu x, hBuEq x⟩)
      (gaugePhaseEquiv_trans_same_dim hGP
        (gaugePhaseEquiv_symm_same_dim ⟨Xu y, cu y, hcu y, hBuEq y⟩))
  obtain ⟨Lspan, hLspanPos, hSpanBu⟩ :=
    MPSTensor.exists_positive_wordTupleSpanTop_of_isNormal hBuNT hD hBuSep
  refine ⟨Lspan, hLspanPos, ?_⟩
  have hXinv : ∀ x, ((Xu x)⁻¹ : GL _ ℂ).val * (Xu x).val = 1 := fun x ↦ Units.inv_mul (Xu x)
  have hInv : ∀ x (Z : Matrix (Fin (D x)) (Fin (D x)) ℂ),
      ((cu x) ^ Lspan)⁻¹ • (((Xu x)⁻¹ : GL _ ℂ).val *
        ((cu x) ^ Lspan • ((Xu x).val * Z * ((Xu x)⁻¹ : GL _ ℂ).val)) * (Xu x).val) = Z :=
    fun x Z ↦ by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero Lspan (hcu x)), one_smul, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((Xu x)⁻¹).val (Xu x).val, hXinv, Matrix.one_mul, Matrix.mul_one]
  rw [WordTupleSpanTop, eq_top_iff]; intro M _
  let Φ : (∀ x : Fin s, Matrix (Fin (D x)) (Fin (D x)) ℂ) →ₗ[ℂ]
      (∀ x : Fin s, Matrix (Fin (D x)) (Fin (D x)) ℂ) :=
    { toFun := fun Z x ↦ ((cu x) ^ Lspan)⁻¹ • (((Xu x)⁻¹ : GL _ ℂ).val * Z x * (Xu x).val)
      map_add' := fun _ _ ↦ by funext x; simp [Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' := fun r Z ↦ by
        funext x; dsimp only [Pi.smul_apply, RingHom.id_apply]
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm] }
  have hM' : (fun x ↦ (cu x) ^ Lspan • ((Xu x).val * M x * ((Xu x)⁻¹ : GL _ ℂ).val)) ∈
      Submodule.span ℂ (Set.range (wordTuple Bu Lspan)) := hSpanBu ▸ Submodule.mem_top
  rw [show M = Φ (fun x ↦ (cu x) ^ Lspan • ((Xu x).val * M x * ((Xu x)⁻¹ : GL _ ℂ).val)) from
    funext fun x ↦ (hInv x (M x)).symm]
  refine Submodule.span_le.mpr ?_ (Submodule.apply_mem_span_image_of_mem_span Φ hM')
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨w, funext fun x ↦ ?_⟩
  simpa only [Φ, wordTuple, LinearMap.coe_mk, AddHom.coe_mk,
    mb_evalWord_conj_smul (Xu x) (cu x) (hBuEq x), List.length_ofFn] using
      (hInv x (Kraus.evalWord (B x) (List.ofFn w))).symm

end NormalizationAndWordSpan

/-! ### Same-block Schur uniqueness of `actionLMatrix` -/

section SameBlockUniqueness

/-- Change of analysis basis inside the sequential action analysis map applied to a word: the
coefficients of the first analysis family in the second one multiply along both action steps. -/
private theorem mb_sequentialActionAnalysis_evalWord_eq_sum
    {r s d : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {B : ∀ x : Fin s, MPSTensor d (D x)}
    {V₁ V₂ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {W₂ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hAct₂ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (B x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ B q.1)
      (fun q ↦ V₂ a x q.1 q.2) (fun q ↦ W₂ a x q.1 q.2))
    (C : ∀ a x y, Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ)
    (hV1_word : ∀ a x y μ (w : List (Fin d)), w ≠ [] →
      V₁ a x y μ * Kraus.evalWord (actTensor (O a) (B x)) w =
        ∑ κ : Fin (M a x y), C a x y μ κ •
          (V₂ a x y κ * Kraus.evalWord (actTensor (O a) (B x)) w))
    {L₀ : ℕ} (hL₀pos : 0 < L₀) (s₀ : Fin L₀ → Fin d) (w : List (Fin d))
    (hw_def : w = List.ofFn s₀)
    (a b : Fin r) (x y z : Fin s) (i : Fin (M a z y)) (j : Fin (M b x z)) :
    sequentialActionAnalysis V₁ a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ *
        Kraus.evalWord (actTensor (mulTensor (O a) (O b)) (B x)) w =
      ∑ i' : Fin (M a z y), ∑ j' : Fin (M b x z),
        (C a z y i i' * C b x z j j') •
          (sequentialActionAnalysis V₂ a b x ⟨⟨z, j'⟩, ⟨y, i'⟩⟩ *
            Kraus.evalWord (actTensor (mulTensor (O a) (O b)) (B x)) w) := by
  have hw : w ≠ [] := by rw [hw_def, Ne, List.ofFn_eq_nil_iff]; omega
  simp only [sequentialActionAnalysis, Matrix.mul_assoc]
  rw [mb_evalWord_intertwine_left _ _ _
    (assocInvMatrix_mul_actTensor_mulTensor (O a) (O b) (B x)) w,
    ← Matrix.mul_assoc (idKron (χ a) (V₁ b x z j))]
  have hpull : idKron (χ a) (V₁ b x z j) *
        Kraus.evalWord (actTensor (O a) (actTensor (O b) (B x))) w =
      ∑ j' : Fin (M b x z), C b x z j j' •
        (idKron (χ a) (V₂ b x z j') *
          Kraus.evalWord (actTensor (O a) (actTensor (O b) (B x))) w) := by
    rw [hw_def, evalWord_actTensor (O a) (actTensor (O b) (B x)) s₀,
      idKron_mul_submatrix_sum]
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum, idKron_mul_submatrix_sum]
    have hterm : ∀ t : Fin L₀ → Fin d,
        (V₁ b x z j * Kraus.evalWord (actTensor (O b) (B x)) (List.ofFn t))
            (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 =
          ∑ j' : Fin (M b x z), C b x z j j' *
            (V₂ b x z j' * Kraus.evalWord (actTensor (O b) (B x)) (List.ofFn t))
              (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 := fun t ↦ by
      have hv := hV1_word b x z j (List.ofFn t) (by rw [Ne, List.ofFn_eq_nil_iff]; omega)
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
        congrFun (congrFun hv (finProdFinEquiv.symm p).2) (finProdFinEquiv.symm q).2
    simp_rw [hterm, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hpull, Matrix.sum_mul, Matrix.mul_sum]
  simp_rw [Matrix.smul_mul, Matrix.mul_smul]
  have hinner : ∀ j' : Fin (M b x z),
      V₁ a z y i * (idKron (χ a) (V₂ b x z j') *
          Kraus.evalWord (actTensor (O a) (actTensor (O b) (B x))) w *
          mulTensorAssocInvMatrix (χ a) (χ b) (D x)) =
      ∑ i' : Fin (M a z y), C a z y i i' •
        (V₂ a z y i' * (idKron (χ a) (V₂ b x z j') *
          (Kraus.evalWord (actTensor (O a) (actTensor (O b) (B x))) w *
            mulTensorAssocInvMatrix (χ a) (χ b) (D x)))) := fun j' ↦ by
    have hstep : idKron (χ a) (V₂ b x z j') *
          Kraus.evalWord (actTensor (O a) (actTensor (O b) (B x))) w =
        Kraus.evalWord (actTensor (O a) (B z)) w * idKron (χ a) (V₂ b x z j') :=
      mb_evalWord_intertwine_left _ _ _ (fun p ↦ by
        rw [actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum,
          submatrix_sum_mul_idKron]
        simp only [(hAct₂ b x).analysis_mul_letter ⟨z, j'⟩]) w
    rw [← Matrix.mul_assoc (V₁ a z y i), Matrix.mul_assoc (V₁ a z y i), hstep,
      ← Matrix.mul_assoc (V₁ a z y i), ← Matrix.mul_assoc (V₁ a z y i), hV1_word a z y i w hw,
      Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    simp only [Matrix.smul_mul]
    rw [Matrix.mul_assoc (V₂ a z y i'), ← hstep]
    simp only [Matrix.mul_assoc]
  simp_rw [hinner, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    congr 1; exact mul_comm _ _

/-- Change of synthesis basis inside the fusion-then-action synthesis map applied to a word. -/
private theorem mb_evalWord_fusionThenActionSynthesis_eq_sum
    {r s d : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {B : ∀ x : Fin s, MPSTensor d (D x)}
    {Nf : Fin r → Fin r → Fin r → ℕ}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {W₁ W₂ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (Ci : ∀ a x y, Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ)
    (hW1_word : ∀ a x y ν (w : List (Fin d)), w ≠ [] →
      Kraus.evalWord (actTensor (O a) (B x)) w * W₁ a x y ν =
        ∑ κ : Fin (M a x y), Ci a x y κ ν •
          (Kraus.evalWord (actTensor (O a) (B x)) w * W₂ a x y κ))
    (w : List (Fin d)) (hw : w ≠ []) (a b c : Fin r) (μ : Fin (Nf a b c)) (x y : Fin s)
    (k : Fin (M c x y)) :
    Kraus.evalWord (actTensor (mulTensor (O a) (O b)) (B x)) w *
        fusionThenActionSynthesis WF W₁ a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩ =
      ∑ k' : Fin (M c x y), Ci c x y k' k •
        (Kraus.evalWord (actTensor (mulTensor (O a) (O b)) (B x)) w *
          fusionThenActionSynthesis WF W₂ a b x ⟨⟨c, μ⟩, ⟨y, k'⟩⟩) := by
  have hkron : Kraus.evalWord (actTensor (mulTensor (O a) (O b)) (B x)) w *
        kronId (WF a b c μ) (D x) =
      kronId (WF a b c μ) (D x) * Kraus.evalWord (actTensor (O c) (B x)) w :=
    mb_evalWord_intertwine_right _ _ _ (fun p ↦ by
      rw [actTensor_apply, actTensor_apply, submatrix_sum_mul_kronId,
        kronId_mul_submatrix_sum]
      refine congrArg (fun Z : Matrix _ _ ℂ ↦ Z.submatrix _ _)
        (Finset.sum_congr rfl fun q _ ↦ ?_)
      have hFl : mulTensor (O a) (O b) (p, q) * WF a b c μ = WF a b c μ * O c (p, q) := by
        rw [(hF a b).letter (p, q), Matrix.sum_mul, Finset.sum_eq_single (⟨c, μ⟩ :
          (c' : Fin r) × Fin (Nf a b c'))]
        · rw [Matrix.mul_assoc, (hF a b).retract ⟨c, μ⟩, Matrix.mul_one]
        · intro q' _ hq'
          rw [Matrix.mul_assoc, (hF a b).orthogonal q' ⟨c, μ⟩ hq', Matrix.mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      exact congrArg (· ⊗ₖ B x q) hFl) w
  change Kraus.evalWord (actTensor (mulTensor (O a) (O b)) (B x)) w *
      (kronId (WF a b c μ) (D x) * W₁ c x y k) =
    ∑ k' : Fin (M c x y), Ci c x y k' k •
      (Kraus.evalWord (actTensor (mulTensor (O a) (O b)) (B x)) w *
        (kronId (WF a b c μ) (D x) * W₂ c x y k'))
  rw [← Matrix.mul_assoc, hkron, Matrix.mul_assoc, hW1_word c x y k w hw, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← hkron, Matrix.mul_assoc]

/-- **Schur uniqueness of multi-block `actionLMatrix` on fixed normal blocks:** any two exact
biorthogonal multi-block action decompositions `(V₁, W₁)` and `(V₂, W₂)` of `O` on the same
normal positive-bond pairwise gauge-phase-inequivalent blocks `B` have `GL`-gauge-equivalent
`actionLMatrix` families. -/
theorem multiBlockLSymbolGaugeEquiv_of_same_blocks {r s d : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (hD : ∀ x, 0 < D x) {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {B : ∀ x : Fin s, MPSTensor d (D x)} (hBNorm : ∀ x, Kraus.IsNormal (B x))
    (hBSep : BlocksNotGaugePhaseEquiv B)
    {V₁ V₂ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {W₁ W₂ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hAct₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (B x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ B q.1)
      (fun q ↦ V₁ a x q.1 q.2) (fun q ↦ W₁ a x q.1 q.2))
    (hAct₂ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (B x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ B q.1)
      (fun q ↦ V₂ a x q.1 q.2) (fun q ↦ W₂ a x q.1 q.2)) :
    MultiBlockLSymbolGaugeEquiv (actionLMatrix WF V₁ W₁) (actionLMatrix WF V₂ W₂) := by
  classical
  obtain ⟨_, _, hSpanB⟩ := exists_positive_wordTupleSpanTop_of_isNormal_blocks hD hBNorm hBSep
  let C : ∀ a x y, Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ :=
    fun a x y μ ν ↦ (D y : ℂ)⁻¹ * (V₁ a x y μ * W₂ a x y ν).trace
  let Ci : ∀ a x y, Matrix (Fin (M a x y)) (Fin (M a x y)) ℂ :=
    fun a x y μ ν ↦ (D y : ℂ)⁻¹ * (V₂ a x y μ * W₁ a x y ν).trace
  have hVW12 : ∀ a x y z μ ν, V₁ a x y μ * W₂ a x z ν =
      if hyz : y = z then hyz ▸ (C a x y μ (hyz ▸ ν) • (1 : Matrix (Fin (D y)) (Fin (D y)) ℂ))
      else 0 := fun a x y z μ ν ↦ by
    by_cases hyz : y = z
    · subst hyz; simpa only [↓reduceDIte] using
        mb_eq_inv_dim_trace_smul_one_of_commute (hBNorm y) (hD y) _ fun i ↦
          ((hAct₁ a x).cross_intertwines (hAct₂ a x) ⟨y, μ⟩ ⟨y, ν⟩ i).symm
    · simpa only [hyz, ↓reduceDIte] using
        MPSTensor.rectangularIntertwiner_eq_zero_of_wordTupleSpanTop hSpanB y z hyz _ fun i ↦
          (hAct₁ a x).cross_intertwines (hAct₂ a x) ⟨y, μ⟩ ⟨z, ν⟩ i
  have hVW21 : ∀ a x y z μ ν, V₂ a x y μ * W₁ a x z ν =
      if hyz : y = z then hyz ▸ (Ci a x y μ (hyz ▸ ν) • (1 : Matrix (Fin (D y)) (Fin (D y)) ℂ))
      else 0 := fun a x y z μ ν ↦ by
    by_cases hyz : y = z
    · subst hyz; simpa only [↓reduceDIte] using
        mb_eq_inv_dim_trace_smul_one_of_commute (hBNorm y) (hD y) _ fun i ↦
          ((hAct₂ a x).cross_intertwines (hAct₁ a x) ⟨y, μ⟩ ⟨y, ν⟩ i).symm
    · simpa only [hyz, ↓reduceDIte] using
        MPSTensor.rectangularIntertwiner_eq_zero_of_wordTupleSpanTop hSpanB y z hyz _ fun i ↦
          (hAct₂ a x).cross_intertwines (hAct₁ a x) ⟨y, μ⟩ ⟨z, ν⟩ i
  have hCCi : ∀ a x y, C a x y * Ci a x y = 1 := fun a x y ↦ by
    obtain ⟨L₀, hL₀pos, hL₀inj⟩ := hBNorm y
    obtain ⟨s₀, hs₀ne⟩ := exists_evalWord_ne_zero_of_isNBlkInjective (hD y).ne' hL₀inj
    let w := List.ofFn s₀
    have hw : w ≠ [] := by rw [Ne, List.ofFn_eq_nil_iff]; omega
    ext μ ν
    have h1 : V₁ a x y μ * Kraus.evalWord (actTensor (O a) (B x)) w * W₁ a x y ν =
        (if μ = ν then (1 : ℂ) else 0) • Kraus.evalWord (B y) w := by
      rw [mb_evalWord_intertwine_left _ _ _ ((hAct₁ a x).analysis_mul_letter ⟨y, μ⟩) w,
        Matrix.mul_assoc]
      by_cases hμν : μ = ν
      · subst hμν; simp [(hAct₁ a x).retract ⟨y, μ⟩]
      · simp [(hAct₁ a x).orthogonal ⟨y, μ⟩ ⟨y, ν⟩ (fun h0 ↦ hμν (by simpa using h0)), hμν]
    have h2 : V₁ a x y μ * Kraus.evalWord (actTensor (O a) (B x)) w * W₁ a x y ν =
        (C a x y * Ci a x y) μ ν • Kraus.evalWord (B y) w := by
      rw [(hAct₂ a x).evalWord w hw, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_sigma,
        Finset.sum_eq_single y]
      · simp_rw [show ∀ κ : Fin (M a x y),
            V₁ a x y μ * (W₂ a x y κ * Kraus.evalWord (B y) w * V₂ a x y κ) * W₁ a x y ν =
              (C a x y μ κ * Ci a x y κ ν) • Kraus.evalWord (B y) w from fun κ ↦ by
          have h12 := hVW12 a x y y μ κ; have h21 := hVW21 a x y y κ ν
          simp only [↓reduceDIte] at h12 h21
          rw [show V₁ a x y μ * (W₂ a x y κ * Kraus.evalWord (B y) w * V₂ a x y κ) * W₁ a x y ν =
              (V₁ a x y μ * W₂ a x y κ) * Kraus.evalWord (B y) w * (V₂ a x y κ * W₁ a x y ν) by
            simp only [Matrix.mul_assoc], h12, h21]
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
            mul_comm]]
        rw [← Finset.sum_smul, Matrix.mul_apply]
      · intro z _ hzy; refine Finset.sum_eq_zero fun κ _ ↦ ?_
        rw [← Matrix.mul_assoc (V₁ a x y μ), ← Matrix.mul_assoc (V₁ a x y μ), hVW12 a x y z μ κ]
        simp [Ne.symm hzy]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    exact smul_left_injective ℂ hs₀ne (by simpa only [Matrix.one_apply] using h2.symm.trans h1)
  have hCiC : ∀ a x y, Ci a x y * C a x y = 1 := fun a x y ↦ mul_eq_one_comm.mp (hCCi a x y)
  let G : ∀ a x y, GL (Fin (M a x y)) ℂ := fun a x y ↦ ⟨C a x y, Ci a x y, hCCi a x y, hCiC a x y⟩
  have hV1_word : ∀ a x y μ (w : List (Fin d)), w ≠ [] →
      V₁ a x y μ * Kraus.evalWord (actTensor (O a) (B x)) w =
        ∑ κ : Fin (M a x y), C a x y μ κ •
          (V₂ a x y κ * Kraus.evalWord (actTensor (O a) (B x)) w) := fun a x y μ w hw ↦ by
    conv_lhs => rw [(hAct₂ a x).evalWord w hw]
    rw [Matrix.mul_sum, Fintype.sum_sigma, Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVW12 a x y y μ κ]
      simp only [↓reduceDIte, Matrix.smul_mul, Matrix.one_mul]
      exact congrArg (C a x y μ κ • ·)
        (mb_evalWord_intertwine_left _ _ _ ((hAct₂ a x).analysis_mul_letter ⟨y, κ⟩) w).symm
    · intro z _ hzy; refine Finset.sum_eq_zero fun κ _ ↦ ?_
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVW12 a x y z μ κ]; simp [Ne.symm hzy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hW1_word : ∀ a x y ν (w : List (Fin d)), w ≠ [] →
      Kraus.evalWord (actTensor (O a) (B x)) w * W₁ a x y ν =
        ∑ κ : Fin (M a x y), Ci a x y κ ν •
          (Kraus.evalWord (actTensor (O a) (B x)) w * W₂ a x y κ) := fun a x y ν w hw ↦ by
    conv_lhs => rw [(hAct₂ a x).evalWord w hw]
    rw [Matrix.sum_mul, Fintype.sum_sigma, Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [Matrix.mul_assoc, hVW21 a x y y κ ν]
      simp only [↓reduceDIte, Matrix.mul_smul, Matrix.mul_one]
      exact congrArg (Ci a x y κ ν • ·)
        (mb_evalWord_intertwine_right _ _ _ ((hAct₂ a x).letter_mul_synthesis ⟨y, κ⟩) w).symm
    · intro z _ hzy; refine Finset.sum_eq_zero fun κ _ ↦ ?_
      rw [Matrix.mul_assoc, hVW21 a x z y κ ν]; simp [hzy]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  refine ⟨G, funext fun a ↦ funext fun b ↦ funext fun x ↦ funext fun y ↦ ?_⟩
  ext ⟨z, i, j⟩ ⟨c, k, μ⟩
  obtain ⟨L₀, hL₀pos, hL₀inj⟩ := hBNorm y
  obtain ⟨s₀, hs₀ne⟩ := exists_evalWord_ne_zero_of_isNBlkInjective (hD y).ne' hL₀inj
  let w := List.ofFn s₀
  have hw : w ≠ [] := by rw [Ne, List.ofFn_eq_nil_iff]; omega
  have hcross : ∀ (Va : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ)
      (Wa : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ)
      (hAct : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (B x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ B q.1)
        (fun q ↦ Va a x q.1 q.2) (fun q ↦ Wa a x q.1 q.2))
      (i' : Fin (M a z y)) (j' : Fin (M b x z)) (k' : Fin (M c x y)),
      sequentialActionAnalysis Va a b x ⟨⟨z, j'⟩, ⟨y, i'⟩⟩ *
          Kraus.evalWord (actTensor (mulTensor (O a) (O b)) (B x)) w *
          fusionThenActionSynthesis WF Wa a b x ⟨⟨c, μ⟩, ⟨y, k'⟩⟩ =
        actionLMatrix WF Va Wa a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩ • Kraus.evalWord (B y) w := by
    intro Va Wa hAct i' j' k'
    have h1 := mb_evalWord_intertwine_left _ _ _
      ((sequentialAction_isBiorthogonal Va Wa hAct a b x).analysis_mul_letter ⟨⟨z, j'⟩, ⟨y, i'⟩⟩) w
    have hcr : sequentialActionAnalysis Va a b x ⟨⟨z, j'⟩, ⟨y, i'⟩⟩ *
          fusionThenActionSynthesis WF Wa a b x ⟨⟨c, μ⟩, ⟨y, k'⟩⟩ =
        actionLMatrix WF Va Wa a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩ • 1 :=
      actionLMatrix_cross VF WF Va Wa hF hAct hBNorm hD a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩
    rw [h1, Matrix.mul_assoc]
    exact (congrArg (Kraus.evalWord (B y) w * ·) hcr).trans
      (by rw [Matrix.mul_smul, Matrix.mul_one])
  have hLHS := hcross V₁ W₁ hAct₁ i j k
  have hRHS : sequentialActionAnalysis V₁ a b x ⟨⟨z, j⟩, ⟨y, i⟩⟩ *
        Kraus.evalWord (actTensor (mulTensor (O a) (O b)) (B x)) w *
        fusionThenActionSynthesis WF W₁ a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩ =
      regaugeMultiBlockLSymbols G (actionLMatrix WF V₂ W₂) a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ •
        Kraus.evalWord (B y) w := by
    have hS1 := mb_sequentialActionAnalysis_evalWord_eq_sum hAct₂ C hV1_word hL₀pos s₀ w rfl
      a b x y z i j
    have hF1 := mb_evalWord_fusionThenActionSynthesis_eq_sum VF WF hF Ci hW1_word w hw
      a b c μ x y k
    have hTerm : ∀ (i' : Fin (M a z y)) (j' : Fin (M b x z)),
        sequentialActionAnalysis V₂ a b x ⟨⟨z, j'⟩, ⟨y, i'⟩⟩ *
            Kraus.evalWord (actTensor (mulTensor (O a) (O b)) (B x)) w *
            fusionThenActionSynthesis WF W₁ a b x ⟨⟨c, μ⟩, ⟨y, k⟩⟩ =
          ∑ k' : Fin (M c x y),
            (Ci c x y k' k * actionLMatrix WF V₂ W₂ a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩) •
              Kraus.evalWord (B y) w := fun i' j' ↦ by
      rw [Matrix.mul_assoc, hF1]
      exact (Matrix.mul_sum _ _ _).trans (Finset.sum_congr rfl fun k' _ ↦ by
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, hcross V₂ W₂ hAct₂ i' j' k', smul_smul])
    rw [hS1, Matrix.sum_mul]
    simp_rw [Matrix.sum_mul, Matrix.smul_mul, hTerm, Finset.smul_sum, smul_smul, ← Finset.sum_smul]
    refine congrArg (· • _) ?_; simp only [regaugeMultiBlockLSymbols, G]
    refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
      Finset.sum_congr rfl fun k' _ ↦ ?_
    change C a z y i i' * C b x z j j' *
        (Ci c x y k' k * actionLMatrix WF V₂ W₂ a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩) =
      C a z y i i' * C b x z j j' * Ci c x y k' k *
        actionLMatrix WF V₂ W₂ a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩
    ring
  exact smul_left_injective ℂ hs₀ne (hLHS.symm.trans hRHS)

end SameBlockUniqueness

/-! ### Same-ground-space invariance and unitary permutation-gauge upgrade -/

section SameGroundSpace

private theorem mb_exists_exact_action_lMatrix_eq_permute_of_gl_phase_locked
    {r s d : ℕ} {χ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M₀ : Fin r → Fin s → Fin s → ℕ}
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    {A₀ : ∀ y : Fin s, MPSTensor d (D₀ y)}
    {VA₀ : ∀ a y z, Fin (M₀ a y z) → Matrix (Fin (D₀ z)) (Fin (χ a * D₀ y)) ℂ}
    {WA₀ : ∀ a y z, Fin (M₀ a y z) → Matrix (Fin (χ a * D₀ y)) (Fin (D₀ z)) ℂ}
    (hActA₀ : ∀ a y, IsBiorthogonalDecomposition (actTensor (O a) (A₀ y))
      (fun q : (z : Fin s) × Fin (M₀ a y z) ↦ A₀ q.1)
      (fun q ↦ VA₀ a y q.1 q.2) (fun q ↦ WA₀ a y q.1 q.2))
    (σ : Equiv.Perm (Fin s)) {B : ∀ x : Fin s, MPSTensor d (D₁ x)}
    (hdim : ∀ x, D₁ x = D₀ (σ x))
    (γ : Fin s → ℂ) (X : ∀ x, GL (Fin (D₀ (σ x))) ℂ)
    (hRel : ∀ x i, cast (congrArg (MPSTensor d) (hdim x)) (B x) i =
      γ x • ((X x : Matrix _ _ ℂ) * A₀ (σ x) i * ((X x)⁻¹ : GL _ ℂ).val))
    (hLock : ∀ a x y, 0 < M₀ a (σ x) (σ y) → γ x = γ y) :
    ∃ (VB : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
          Matrix (Fin (D₁ y)) (Fin (χ a * D₁ x)) ℂ)
      (WB : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
          Matrix (Fin (χ a * D₁ x)) (Fin (D₁ y)) ℂ),
      (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (B x))
        (fun q : (y : Fin s) × Fin (permuteMultiplicity σ M₀ a x y) ↦ B q.1)
        (fun q ↦ VB a x q.1 q.2) (fun q ↦ WB a x q.1 q.2)) ∧
      actionLMatrix WF VB WB = permuteMultiBlockLSymbols σ (actionLMatrix WF VA₀ WA₀) := by
  have haux : ∀ {D₁' : Fin s → ℕ} (hdim' : D₁' = fun x ↦ D₀ (σ x))
      (B' : ∀ x, MPSTensor d (D₁' x)),
      (∀ x i, cast (congrArg (MPSTensor d) (congrFun hdim' x)) (B' x) i =
        γ x • ((X x : Matrix _ _ ℂ) * A₀ (σ x) i * ((X x)⁻¹ : GL _ ℂ).val)) →
      ∃ (VB : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
            Matrix (Fin (D₁' y)) (Fin (χ a * D₁' x)) ℂ)
        (WB : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
            Matrix (Fin (χ a * D₁' x)) (Fin (D₁' y)) ℂ),
        (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (B' x))
          (fun q : (y : Fin s) × Fin (permuteMultiplicity σ M₀ a x y) ↦ B' q.1)
          (fun q ↦ VB a x q.1 q.2) (fun q ↦ WB a x q.1 q.2)) ∧
        actionLMatrix WF VB WB = permuteMultiBlockLSymbols σ (actionLMatrix WF VA₀ WA₀) := by
    rintro _ rfl B' hRel'
    have hB' : ∀ x i, B' x i = γ x • ((X x).val * A₀ (σ x) i * ((X x)⁻¹ : GL _ ℂ).val) :=
      fun x i ↦ by simpa only [cast_eq] using hRel' x i
    let VB : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
        Matrix (Fin (D₀ (σ y))) (Fin (χ a * D₀ (σ x))) ℂ :=
      fun a x y μ ↦ (X y).val * VA₀ a (σ x) (σ y) μ * idKron (χ a) ((X x)⁻¹ : GL _ ℂ).val
    let WB : ∀ a x y, Fin (permuteMultiplicity σ M₀ a x y) →
        Matrix (Fin (χ a * D₀ (σ x))) (Fin (D₀ (σ y))) ℂ :=
      fun a x y μ ↦ idKron (χ a) (X x).val * WA₀ a (σ x) (σ y) μ * ((X y)⁻¹ : GL _ ℂ).val
    have hXinv : ∀ x, ((X x)⁻¹ : GL _ ℂ).val * (X x).val = 1 := fun x ↦ Units.inv_mul (X x)
    have hXmul : ∀ x, (X x).val * ((X x)⁻¹ : GL _ ℂ).val = 1 := fun x ↦ Units.mul_inv (X x)
    refine ⟨VB, WB, fun a x ↦ ⟨fun ⟨y, μ⟩ ↦ ?_, fun ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ hne ↦ ?_, fun p ↦ ?_⟩, ?_⟩
    · simp only [VB, WB, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (idKron (χ a) ((X x)⁻¹).val), idKron_mul, hXinv x, idKron_one,
        Matrix.one_mul, ← Matrix.mul_assoc (VA₀ a (σ x) (σ y) μ), (hActA₀ a (σ x)).retract ⟨σ y, μ⟩,
        Matrix.one_mul, hXmul y]
    · simp only [VB, WB, Matrix.mul_assoc]
      have hne' : (⟨σ y₁, μ₁⟩ : (z : Fin s) × Fin (M₀ a (σ x) z)) ≠ ⟨σ y₂, μ₂⟩ := fun h0 ↦ hne <|
        by have hy : y₁ = y₂ := σ.injective (Sigma.mk.inj_iff.mp h0).1; subst hy
           exact Sigma.ext rfl (Sigma.mk.inj_iff.mp h0).2
      rw [← Matrix.mul_assoc (idKron (χ a) ((X x)⁻¹).val), idKron_mul, hXinv x, idKron_one,
        Matrix.one_mul, ← Matrix.mul_assoc (VA₀ a (σ x) (σ y₁) μ₁),
        (hActA₀ a (σ x)).orthogonal ⟨σ y₁, μ₁⟩ ⟨σ y₂, μ₂⟩ hne', Matrix.zero_mul, Matrix.mul_zero]
    · have hact : actTensor (O a) (B' x) p =
          γ x • (idKron (χ a) (X x).val * actTensor (O a) (A₀ (σ x)) p *
            idKron (χ a) ((X x)⁻¹).val) := by
        rw [show B' x = fun i ↦ γ x • ((X x).val * A₀ (σ x) i * ((X x)⁻¹).val) from funext (hB' x),
          actTensor_apply, actTensor_apply, idKron_mul_submatrix_sum, submatrix_sum_mul_idKron]
        ext u v; simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.kroneckerMap_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hact, (hActA₀ a (σ x)).letter p, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum,
        Fintype.sum_sigma, Fintype.sum_sigma, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [hLock a x y (Nat.pos_of_ne_zero (Fin.pos μ).ne'), hB' y p]
      simp only [VB, WB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((X y)⁻¹).val (X y).val, hXinv y, Matrix.one_mul]
    · funext a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩
      change (D₀ (σ y) : ℂ)⁻¹ * Matrix.trace _ = (D₀ (σ y) : ℂ)⁻¹ * Matrix.trace _
      refine congrArg _ ?_
      have hmid : VB a z y i * idKron (χ a) (VB b x z j) *
            mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
            (kronId (WF a b c μ) (D₀ (σ x)) * WB c x y k) =
          (X y).val * (VA₀ a (σ z) (σ y) i * idKron (χ a) (VA₀ b (σ x) (σ z) j) *
            mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
            (kronId (WF a b c μ) (D₀ (σ x)) * WA₀ c (σ x) (σ y) k)) * ((X y)⁻¹).val := by
        simp only [VB, WB, ← idKron_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (idKron (χ a) ((X z)⁻¹).val) (idKron (χ a) (X z).val),
          idKron_mul, hXinv z, idKron_one, Matrix.one_mul,
          ← Matrix.mul_assoc (idKron (χ a) (idKron (χ b) ((X x)⁻¹).val)),
          ← assocInv_mul_idKron (χ a) (χ b) ((X x)⁻¹).val, Matrix.mul_assoc,
          ← Matrix.mul_assoc (idKron (χ a * χ b) ((X x)⁻¹).val) (kronId (WF a b c μ) (D₀ (σ x))),
          ← kronId_mul_idKron (WF a b c μ) ((X x)⁻¹).val, Matrix.mul_assoc,
          ← Matrix.mul_assoc (idKron (χ c) ((X x)⁻¹).val) (idKron (χ c) (X x).val),
          idKron_mul, hXinv x, idKron_one, Matrix.one_mul]
      exact (show (VB a z y i * idKron (χ a) (VB b x z j) *
          mulTensorAssocInvMatrix (χ a) (χ b) (D₀ (σ x)) *
          (kronId (WF a b c μ) (D₀ (σ x)) * WB c x y k)).trace = _ from by
        rw [hmid, Matrix.trace_mul_cycle, hXinv y, Matrix.one_mul]; rfl)
  exact haux (funext hdim) B hRel

/-- Separation of a block family passes to any blockwise gauge-phase-equivalent family. -/
private theorem mb_blocksNotGaugePhaseEquiv_of_gaugePhaseEquiv {d s : ℕ} {D : Fin s → ℕ}
    {A A' : ∀ x : Fin s, MPSTensor d (D x)} (hASep : BlocksNotGaugePhaseEquiv A)
    (hAA' : ∀ x, GaugePhaseEquiv (A x) (A' x)) : BlocksNotGaugePhaseEquiv A' :=
  fun x y hxy hdim hGP ↦ by
    apply hASep x y hxy hdim
    have hcast : ∀ {n₁ n₂ : ℕ} (h' : n₁ = n₂) (X Y : MPSTensor d n₁),
        GaugePhaseEquiv X Y →
        GaugePhaseEquiv (cast (congrArg (MPSTensor d) h') X)
          (cast (congrArg (MPSTensor d) h') Y) := by rintro _ _ rfl _ _ h'; exact h'
    exact gaugePhaseEquiv_trans_same_dim (hcast hdim (A x) (A' x) (hAA' x))
      (gaugePhaseEquiv_trans_same_dim hGP (gaugePhaseEquiv_symm_same_dim (hAA' y)))

/-- Two tensors that are gauge-phase equivalent, after transport along dimension equalities, to a
common tensor are gauge-phase equivalent to each other. -/
private theorem mb_gaugePhaseEquiv_cast_of_common {d a₁ a₂ b : ℕ} (ha : a₁ = b) (hb : a₂ = b)
    {X₁ : MPSTensor d a₁} {X₂ : MPSTensor d a₂} {Y : MPSTensor d b}
    (h₁ : GaugePhaseEquiv (cast (congrArg (MPSTensor d) ha) X₁) Y)
    (h₂ : GaugePhaseEquiv (cast (congrArg (MPSTensor d) hb) X₂) Y) :
    GaugePhaseEquiv (cast (congrArg (MPSTensor d) (ha.trans hb.symm)) X₁) X₂ := by
  subst ha hb; exact gaugePhaseEquiv_trans_same_dim h₁ (gaugePhaseEquiv_symm_same_dim h₂)

/-- Gauge-phase equivalence after transport along a dimension equality is symmetric. -/
private theorem mb_gaugePhaseEquiv_cast_symm {d n₁ n₂ : ℕ} (h : n₁ = n₂) {X : MPSTensor d n₁}
    {Y : MPSTensor d n₂} (hXY : GaugePhaseEquiv (cast (congrArg (MPSTensor d) h) X) Y) :
    GaugePhaseEquiv (cast (congrArg (MPSTensor d) h.symm) Y) X := by
  subst h; exact gaugePhaseEquiv_symm_same_dim hXY

/-- If `m₁ = m₀ (γx / γy) ^ N` for all large `N`, with `γx` and `γy` nonzero, then `m₁ = m₀`, and
`γx = γy` whenever `m₀` is positive. -/
private theorem mb_eq_and_eq_of_eventually_eq_mul_div_pow {m₁ m₀ : ℕ} {γx γy : ℂ}
    (hx : γx ≠ 0) (hy : γy ≠ 0)
    (h : ∀ᶠ N : ℕ in atTop, (m₁ : ℂ) = (m₀ : ℂ) * (γx / γy) ^ N) :
    m₁ = m₀ ∧ (0 < m₀ → γx = γy) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have h1 := hN N le_rfl; have h2 := hN (N + 1) (Nat.le_succ N)
  by_cases hm0 : m₀ = 0
  · subst hm0; rw [Nat.cast_zero, zero_mul] at h1
    exact ⟨by exact_mod_cast h1, fun hpos ↦ by omega⟩
  · have hm0_ne : (m₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hpow_ne : (γx / γy) ^ N ≠ 0 := pow_ne_zero N (div_ne_zero hx hy)
    have hratio : γx / γy = 1 := by
      have hstep : (m₀ : ℂ) * (γx / γy) ^ N * (γx / γy) = (m₀ : ℂ) * (γx / γy) ^ N * 1 := by
        rw [mul_one, mul_assoc, ← pow_succ, ← h2, h1]
      exact mul_left_cancel₀ (mul_ne_zero hm0_ne hpow_ne) hstep
    rw [hratio, one_pow, mul_one] at h1
    exact ⟨by exact_mod_cast h1, fun _ ↦ (div_eq_one_iff_eq hy).mp hratio⟩

/-- **Same-ground-space invariance of `actionLMatrix` up to block permutation and `GL` gauge:**
if a normal positive-bond pairwise gauge-phase-inequivalent family `A` (not assumed unital) and a
unital normal positive-bond pairwise gauge-phase-inequivalent family `B` generate the same
multi-block periodic ground space `IsMultiBlockGroundSpace h`, then their exact biorthogonal action
`L`-matrices satisfy `MultiBlockLSymbolPermGaugeEquiv`. -/
theorem actionLMatrixPermGaugeEquiv_of_same_multiBlockGroundSpace
    {r s d : ℕ} {χ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
    {Nf : Fin r → Fin r → Fin r → ℕ} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (VF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ)
    (WF : ∀ a b c, Fin (Nf a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (Nf a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    {h : MPOTensor.ChainOperator d 2}
    {A : ∀ x : Fin s, MPSTensor d (D₀ x)} (hANorm : ∀ x, Kraus.IsNormal (A x))
    (hASep : BlocksNotGaugePhaseEquiv A) (hAGS : IsMultiBlockGroundSpace h A)
    {VA : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (D₀ y)) (Fin (χ a * D₀ x)) ℂ}
    {WA : ∀ a x y, Fin (M₀ a x y) → Matrix (Fin (χ a * D₀ x)) (Fin (D₀ y)) ℂ}
    (hActA : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M₀ a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    {B : ∀ x : Fin s, MPSTensor d (D₁ x)} (hBNorm : ∀ x, Kraus.IsNormal (B x))
    (hBU : ∀ x, Kraus.IsUnital (B x)) (hBSep : BlocksNotGaugePhaseEquiv B)
    (hBGS : IsMultiBlockGroundSpace h B)
    {VB : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (D₁ y)) (Fin (χ a * D₁ x)) ℂ}
    {WB : ∀ a x y, Fin (M₁ a x y) → Matrix (Fin (χ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (hActB : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (B x))
      (fun q : (y : Fin s) × Fin (M₁ a x y) ↦ B q.1)
      (fun q ↦ VB a x q.1 q.2) (fun q ↦ WB a x q.1 q.2)) :
    MultiBlockLSymbolPermGaugeEquiv (actionLMatrix WF VB WB) (actionLMatrix WF VA WA) := by
  classical
  have : ∀ x, NeZero (D₀ x) := fun x ↦ ⟨(hD₀ x).ne'⟩
  have : ∀ x, NeZero (D₁ x) := fun x ↦ ⟨(hD₁ x).ne'⟩
  choose Au Xu cu hAuN hAuU hcu hAuEq hAuRay using fun x ↦
    mb_exists_unital_normal_of_normal (hANorm x)
  have hAuGS : IsMultiBlockGroundSpace h Au :=
    isMultiBlockGroundSpace_of_samePositiveMpvRay hAGS hAuRay
  have hAuSep : BlocksNotGaugePhaseEquiv Au :=
    mb_blocksNotGaugePhaseEquiv_of_gaugePhaseEquiv hASep fun x ↦ ⟨Xu x, cu x, hcu x, hAuEq x⟩
  have hRangeEq : ∀ (N : ℕ), 2 ≤ N →
      (blockPeriodicMpvMapES B N).range = (blockPeriodicMpvMapES Au N).range := fun N hN ↦ by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨E₀, hE₀Spec, hE₀Min, hE₀R⟩ := hAuGS N hN
    obtain ⟨E₁, hE₁Spec, hE₁Min, hE₁R⟩ := hBGS N hN
    have hEeq : E₀ = E₁ := le_antisymm
      (by simpa only [Complex.ofReal_re] using hE₀Min _ hE₁Spec)
      (by simpa only [Complex.ofReal_re] using hE₁Min _ hE₀Spec)
    subst hEeq; exact hE₁R.symm.trans hE₀R
  let GA : ℕ → Matrix (Fin s) (Fin s) ℂ :=
    fun N ↦ Matrix.of fun y z ↦ ⟪mpvState (Au y) N, mpvState (Au z) N⟫_ℂ
  let GB : ℕ → Matrix (Fin s) (Fin s) ℂ :=
    fun N ↦ Matrix.of fun y z ↦ ⟪mpvState (B y) N, mpvState (B z) N⟫_ℂ
  have hGA : Tendsto GA atTop (𝓝 1) := mb_gram_tendsto_one_of_unital_normal hD₀ hAuN hAuU hAuSep
  have hGB : Tendsto GB atTop (𝓝 1) := mb_gram_tendsto_one_of_unital_normal hD₁ hBNorm hBU hBSep
  have hGA_det : Tendsto (fun N ↦ (GA N).det) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using
      continuous_id.matrix_det.continuousAt.tendsto.comp hGA
  have hGA_inv : Tendsto (fun N ↦ (GA N)⁻¹) atTop (𝓝 1) := by
    simpa only [Matrix.inv_def, Ring.inverse_eq_inv', Function.comp_def, id_eq, inv_one,
      Matrix.adjugate_one, one_smul] using
      (hGA_det.inv₀ one_ne_zero).smul
        (continuous_id.matrix_adjugate.continuousAt.tendsto.comp hGA)
  have hMatch : ∀ x : Fin s, ∃ (y : Fin s) (hdim : D₁ x = D₀ y),
      GaugePhaseEquiv (cast (congrArg (MPSTensor d) hdim) (B x)) (Au y) := fun x ↦ by
    by_contra! hno
    have hInner0 : ∀ y, Tendsto (fun N ↦ ⟪mpvState (Au y) N, mpvState (B x) N⟫_ℂ) atTop (𝓝 0) :=
      fun y ↦ mb_mpvOverlap_tendsto_zero_unital (hAuN y) (hAuU y) (hBNorm x) (hBU x)
        fun hdim hGP ↦ hno y hdim.symm (mb_gaugePhaseEquiv_cast_symm hdim hGP)
    let coeff : ℕ → Fin s → ℂ := fun N ↦ (GA N)⁻¹ *ᵥ fun z ↦ ⟪mpvState (Au z) N, mpvState (B x) N⟫_ℂ
    have hcoeff0 : ∀ y, Tendsto (fun N ↦ coeff N y) atTop (𝓝 0) := fun y ↦ by
      dsimp only [coeff, Matrix.mulVec, dotProduct]
      simpa only [mul_zero, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun z _ ↦
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hGA_inv y) z).mul (hInner0 z)
    have hB0 : Tendsto (fun N ↦ ‖mpvState (B x) N‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa only [norm_zero, zero_mul, Finset.sum_const_zero] using
          tendsto_finsetSum Finset.univ fun y _ ↦
            (hcoeff0 y).norm.mul (mb_norm_tendsto_one_of_gram hGA y))
      filter_upwards [eventually_ge_atTop 2, hGA_det.eventually_ne one_ne_zero] with N hN hdet
      obtain ⟨c, hc⟩ : mpvState (B x) N ∈ (blockPeriodicMpvMapES Au N).range := by
        rw [← hRangeEq N hN]; refine ⟨EuclideanSpace.single x 1, PiLp.ext fun σ ↦ ?_⟩
        change (blockPeriodicMpvMapES B N _) σ = _
        rw [blockPeriodicMpvMapES_apply]; simp [EuclideanSpace.single, PiLp.single_apply]
      have hBeq : mpvState (B x) N = ∑ y : Fin s, c y • mpvState (Au y) N := by
        rw [← hc]; refine PiLp.ext fun σ ↦ ?_; change (blockPeriodicMpvMapES Au N c) σ = _
        rw [blockPeriodicMpvMapES_apply]; simp [mpvState_apply]
      have hGc : GA N *ᵥ WithLp.ofLp c = fun z ↦ ⟪mpvState (Au z) N, mpvState (B x) N⟫_ℂ := by
        funext z; simp only [Matrix.mulVec, dotProduct, GA, hBeq, inner_sum, inner_smul_right]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hceq : WithLp.ofLp c = coeff N := by
        dsimp only [coeff]; rw [← hGc, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
      rw [Real.norm_of_nonneg (norm_nonneg _), hBeq]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ ↦ by
        rw [norm_smul]; exact congrArg (‖·‖ * _) (congrFun hceq y))
    exact zero_ne_one (tendsto_nhds_unique hB0 (mb_norm_tendsto_one_of_gram hGB x))
  choose f hdim hGP using hMatch
  have hf_inj : Function.Injective f := fun x₁ x₂ hfx ↦ by
    by_contra hne
    have hcomp : ∀ {y₁ y₂ : Fin s} (hy : y₁ = y₂) (h1 : D₁ x₁ = D₀ y₁) (h2 : D₁ x₂ = D₀ y₂),
        GaugePhaseEquiv (cast (congrArg (MPSTensor d) h1) (B x₁)) (Au y₁) →
        GaugePhaseEquiv (cast (congrArg (MPSTensor d) h2) (B x₂)) (Au y₂) →
        GaugePhaseEquiv (cast (congrArg (MPSTensor d) (h1.trans (congrArg D₀ hy |>.trans h2.symm)))
          (B x₁)) (B x₂) := by
      rintro y₁ _ rfl h1 h2 g1 g2; exact mb_gaugePhaseEquiv_cast_of_common h1 h2 g1 g2
    exact hBSep x₁ x₂ hne ((hdim x₁).trans (congrArg D₀ hfx |>.trans (hdim x₂).symm))
      (hcomp hfx (hdim x₁) (hdim x₂) (hGP x₁) (hGP x₂))
  let σ : Equiv.Perm (Fin s) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hdim' : ∀ x, D₁ x = D₀ (σ x) := hdim
  have hRelA : ∀ x : Fin s, ∃ (γ : ℂ) (X : GL (Fin (D₀ (σ x))) ℂ), γ ≠ 0 ∧
      ∀ i, cast (congrArg (MPSTensor d) (hdim' x)) (B x) i =
        γ • ((X : Matrix _ _ ℂ) * A (σ x) i * ((X⁻¹ : GL _ ℂ) : Matrix _ _ ℂ)) := fun x ↦ by
    obtain ⟨Z, ω, hω, hZ⟩ := gaugePhaseEquiv_symm_same_dim (hGP x)
    refine ⟨ω * cu (f x), Z * Xu (f x), mul_ne_zero hω (hcu (f x)), fun i ↦ ?_⟩
    change cast (congrArg (MPSTensor d) (hdim x)) (B x) i =
      (ω * cu (f x)) • ((Z * Xu (f x)).val * A (f x) i * (((Z * Xu (f x))⁻¹ : GL _ ℂ).val))
    rw [hZ i, hAuEq (f x) i]
    simp only [Units.val_mul, mul_inv_rev, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc]
  choose γ X hγne hRel using hRelA
  have hmpvRel : ∀ x N (s₀ : Fin N → Fin d),
      mpv (B x) s₀ = (γ x) ^ N * mpv (A (σ x)) s₀ := fun x N s₀ ↦ by
    have htrCast : ∀ {n₁ n₂ : ℕ} (h' : n₁ = n₂) (T : MPSTensor d n₁),
        mpv (cast (congrArg (MPSTensor d) h') T) s₀ = mpv T s₀ := by rintro _ _ rfl _; rfl
    rw [← htrCast (hdim' x) (B x), mpv, coeff, mpv, coeff]
    have heval := mb_evalWord_conj_smul (X x) (γ x) (hRel x) (List.ofFn s₀)
    have hXinv : ((X x)⁻¹ : GL _ ℂ).val * (X x).val = 1 := Units.inv_mul (X x)
    exact (congrArg Matrix.trace heval).trans (by
      rw [List.length_ofFn, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, hXinv,
        Matrix.one_mul])
  have hGB_det : Tendsto (fun N ↦ (GB N).det) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Matrix.det_one] using
      continuous_id.matrix_det.continuousAt.tendsto.comp hGB
  have hCoeffEq : ∀ a x y, ∀ᶠ N : ℕ in atTop,
      (M₁ a x y : ℂ) = (M₀ a (σ x) (σ y) : ℂ) * (γ x / γ y) ^ N := fun a x y ↦ by
    filter_upwards [eventually_ge_atTop 1, hGB_det.eventually_ne one_ne_zero] with N hN hdet
    have hL1 := isMPOSymmetricFamily_of_biorthogonalDecompositions VB WB hActB a x N hN
    have hL0 := isMPOSymmetricFamily_of_biorthogonalDecompositions VA WA hActA a (σ x) N hN
    have hEqVec : ∑ u : Fin s, ((M₁ a x u : ℂ) - (M₀ a (σ x) (σ u) : ℂ) * (γ x / γ u) ^ N) •
        mpvState (B u) N = 0 := by
      apply PiLp.ext; intro s₀
      have h1 := congrFun hL1 s₀; have h0 := congrFun hL0 s₀
      have hscaled : (mpo (O a) N *ᵥ fun t ↦ mpv (B x) t) s₀ =
          (γ x) ^ N * (mpo (O a) N *ᵥ fun t ↦ mpv (A (σ x)) t) s₀ := by
        simp only [Matrix.mulVec, dotProduct, hmpvRel x N, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hscaled, h0] at h1
      simp only [Finset.mul_sum] at h1
      rw [← Equiv.sum_comp σ (fun z ↦ (γ x) ^ N * ((M₀ a (σ x) z : ℂ) * mpv (A z) s₀))] at h1
      have hterm : ∀ u : Fin s,
          (γ x) ^ N * ((M₀ a (σ x) (σ u) : ℂ) * mpv (A (σ u)) s₀) =
            ((M₀ a (σ x) (σ u) : ℂ) * (γ x / γ u) ^ N) * mpv (B u) s₀ := fun u ↦ by
        rw [hmpvRel u N s₀, div_pow]
        have hγu : (γ u) ^ N ≠ 0 := pow_ne_zero N (hγne u)
        field_simp [hγu]
      simp_rw [hterm] at h1
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        PiLp.zero_apply, mpvState_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact h1.symm
    let v : Fin s → ℂ := fun u ↦ (M₁ a x u : ℂ) - (M₀ a (σ x) (σ u) : ℂ) * (γ x / γ u) ^ N
    have hGv : GB N *ᵥ v = 0 := by
      funext w; simp only [Matrix.mulVec, dotProduct, GB, Matrix.of_apply, Pi.zero_apply]
      have h0 : ⟪mpvState (B w) N, ∑ u : Fin s, v u • mpvState (B u) N⟫_ℂ = 0 := by
        rw [hEqVec, inner_zero_right]
      simpa only [inner_sum, inner_smul_right, mul_comm] using h0
    have hv0 : v = 0 := by
      have hmul := congrArg ((GB N)⁻¹ *ᵥ ·) hGv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact hmul
    exact sub_eq_zero.mp (congrFun hv0 y)
  have hLockAndM : ∀ a x y, M₁ a x y = M₀ a (σ x) (σ y) ∧
      (0 < M₀ a (σ x) (σ y) → γ x = γ y) := fun a x y ↦
    mb_eq_and_eq_of_eventually_eq_mul_div_pow (hγne x) (hγne y) (hCoeffEq a x y)
  have hM : M₁ = permuteMultiplicity σ M₀ := funext fun a ↦ funext fun x ↦ funext fun y ↦
    (hLockAndM a x y).1
  obtain ⟨VB', WB', hActB', hLB'⟩ := mb_exists_exact_action_lMatrix_eq_permute_of_gl_phase_locked
    WF hActA σ hdim' γ X hRel fun a x y hpos ↦ (hLockAndM a x y).2 hpos
  have hAux : ∀ {M₁' : Fin r → Fin s → Fin s → ℕ} (hM' : M₁' = permuteMultiplicity σ M₀)
      (VB₁ : ∀ a x y, Fin (M₁' a x y) → Matrix (Fin (D₁ y)) (Fin (χ a * D₁ x)) ℂ)
      (WB₁ : ∀ a x y, Fin (M₁' a x y) → Matrix (Fin (χ a * D₁ x)) (Fin (D₁ y)) ℂ),
      (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (B x))
        (fun q : (y : Fin s) × Fin (M₁' a x y) ↦ B q.1)
        (fun q ↦ VB₁ a x q.1 q.2) (fun q ↦ WB₁ a x q.1 q.2)) →
      MultiBlockLSymbolPermGaugeEquiv (actionLMatrix WF VB₁ WB₁) (actionLMatrix WF VA WA) := by
    rintro _ rfl VB₁ WB₁ hAct₁
    exact ⟨σ, rfl, hLB' ▸ multiBlockLSymbolGaugeEquiv_of_same_blocks hD₁ VF WF hF hBNorm hBSep
      hAct₁ hActB'⟩
  exact hAux hM VB WB hActB

/-- Automatic unitary upgrade for block-permutation-plus-gauge equivalence between unitary
multi-block `L`-symbols whenever the target carries `HasMultiBlockHaarCointegral`. -/
theorem unitaryMultiBlockLSymbolPermGaugeEquiv_iff_multiBlockLSymbolPermGaugeEquiv_of_isUnitary
    {r s : ℕ} {Nf : Fin r → Fin r → Fin r → ℕ} {M₀ M₁ : Fin r → Fin s → Fin s → ℕ}
    {L₀ : MultiBlockLSymbols Nf M₀} {L₁ : MultiBlockLSymbols Nf M₁}
    (hU₀ : IsUnitaryMultiBlockLSymbol L₀) (hU₁ : IsUnitaryMultiBlockLSymbol L₁)
    (hH₀ : HasMultiBlockHaarCointegral L₀) :
    UnitaryMultiBlockLSymbolPermGaugeEquiv L₁ L₀ ↔ MultiBlockLSymbolPermGaugeEquiv L₁ L₀ := by
  constructor
  · rintro ⟨σ, rfl, hU⟩; exact ⟨σ, rfl, hU.toMultiBlockLSymbolGaugeEquiv⟩
  · rintro ⟨σ, rfl, hG⟩
    exact ⟨σ, rfl, (unitaryMultiBlockLSymbolGaugeEquiv_iff_multiBlockLSymbolGaugeEquiv_of_isUnitary
      (isUnitaryMultiBlockLSymbol_permute σ hU₀) hU₁
      (hasMultiBlockHaarCointegral_permute σ hH₀)).mpr hG⟩

end SameGroundSpace

end MPSTensor.MPOSymmetry
