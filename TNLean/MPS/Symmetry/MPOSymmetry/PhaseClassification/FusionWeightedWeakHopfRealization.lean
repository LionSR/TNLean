/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Spectral.Projection.TwoForms
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfWeightedDerivation
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.ActionLMatrixGaugeEquiv
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockHaarCointegral

/-!
# Raw-data weighted weak-Hopf realization from gauge-equivalent action L-matrices

Removes both the pre-isometric action hypothesis (`VA = WAᴴ`) and literal `actionLMatrix`
equality (`L₀ = L₁`) from the weighted multi-block `C*`-weak-Hopf realization:

* `actionWhiteningGauge` and `orthonormalizeBlockAction`: Gram-square-root whitening via
  `Matrix.PosSemidef.supportWhitening` turns any raw exact biorthogonal action decomposition under
  `IsBlockScalarPhysicalGram` and column-unitary MPOs into an isometric one (`VA' = (WA')ᴴ`)
  while preserving `IsBiorthogonalDecomposition`, unit-block action conventions
  (`hVA_unit`, `hWA_unit`), and `ActionLMatrixGaugeEquiv`.
* `isUnitaryMultiBlockLSymbol_actionLMatrix_of_isometric`: automatic unitarity of `actionLMatrix`
  under isometric fusion and action intertwiners.
* `exists_weightedBNSWeakHopf_of_actionLMatrixGaugeEquiv`: full raw-data realization dropping
  both isometric action maps and literal `L₀ = L₁` equality (requiring only
  `ActionLMatrixGaugeEquiv`), constructing orthonormalized and unitarily aligned action maps,
  `WeightedFrobeniusReciprocity` with the purely combinatorial Perron--Frobenius NIM-rep weight
  `multiBlockNimVec N M`, and all 15 Böhm--Nill--Szlachányi `C*`-weak-Hopf axioms.

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Sections 3 and 5 (`REsubmission.tex`,
  lines 517--605 and 1580--1777).
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

open scoped Matrix BigOperators Kronecker ComplexOrder
open MPTensor
open MPSTensor (WordTupleSpanTop BlocksNotGaugePhaseEquiv)
open MPOTensor (actTensor mulTensor actionLMatrix inverseActionLMatrix fusionFMatrix
  kronId idKron mulTensorAssocMatrix mulTensorAssocInvMatrix
  fusionThenActionAnalysis fusionThenActionSynthesis
  sequentialActionAnalysis sequentialActionSynthesis
  ActionLMatrixGaugeEquiv UnitaryActionLMatrixGaugeEquiv)

noncomputable section

namespace MPSTensor.MPOSymmetry

section ActionWhitening

variable {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

private theorem posDef_eq_one_of_sq_eq_one {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosDef) (hsq : P * P = 1) : P = 1 := by
  have hQ : (P + 1).PosDef := hP.add Matrix.PosDef.one
  have hcol (v : Fin n → ℂ) : (P - 1) *ᵥ v = 0 := by
    let y := (P - 1) *ᵥ v
    by_contra hy
    have hQy : (P + 1) *ᵥ y = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hsq]
      have h0 : (1 : Matrix (Fin n) (Fin n) ℂ) - P + (P - 1) = 0 := by abel
      rw [h0, Matrix.zero_mulVec]
    have hpos := hQ.dotProduct_mulVec_pos (show y ≠ 0 from hy)
    rw [hQy, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  ext i j
  have h := congrFun (hcol (Pi.single j 1)) i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.sub_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at h
  exact sub_eq_zero.mp h

/-- Positive-definite Gram-square-root whitening gauge `G a x y = H^{1/2}` (with inverse
`H^{-1/2}`) for raw action maps `(VA, WA)` under `IsBlockScalarPhysicalGram`.
Source: GLM23, Section 5. -/
def actionWhiteningGauge (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)}
    {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ)
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (a : Fin r) (x y : Fin s) : GL (Fin (M a x y)) ℂ :=
  let hPos := (actionGram_and_complete_of_blockScalarGram hD hGram (hO_col a) (hA a)).2.1 x y
  Units.mk hPos.posSemidef.supportWhiteningInv hPos.posSemidef.supportWhitening
    hPos.posSemidef.supportWhiteningInv_mul_supportWhitening
    hPos.posSemidef.supportWhitening_mul_supportWhiteningInv

/-- **Action Gram-square-root orthonormalization:** turns any raw exact biorthogonal action
decomposition `(VA, WA)` under `IsBlockScalarPhysicalGram` and column-unitary MPOs into an
isometric one (`VA' = (WA')ᴴ`) while preserving `IsBiorthogonalDecomposition`, unit-block action
conventions (`hVA_unit`, `hWA_unit`), and `ActionLMatrixGaugeEquiv`.
Source: GLM23, Section 5. -/
theorem orthonormalizeBlockAction (hD : ∀ x, 0 < D x) {A : ∀ x : Fin s, MPSTensor d (D x)}
    {γ : Fin s → ℝ} (hGram : IsBlockScalarPhysicalGram A γ)
    {O : ∀ a : Fin r, MPOTensor d (χ a)}
    (hO_col : ∀ a i j, ∑ k, (O a (k, i))ᴴ * O a (k, j) = if i = j then 1 else 0)
    {N : Fin r → Fin r → Fin r → ℕ}
    (WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ)
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hA : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    {unit : Fin r} (hχ_unit : χ unit = 1)
    (hM_unit : ∀ x y : Fin s, M unit x y = if x = y then 1 else 0)
    (hVA_unit : ∀ x μ r' k α,
      VA unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA_unit : ∀ x μ α k r',
      WA unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0) :
    let G := actionWhiteningGauge hD hGram hO_col hA
    let VA' := blockMultGaugeAnalysis G VA
    let WA' := blockMultGaugeSynthesis G WA
    (∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA' a x q.1 q.2) (fun q ↦ WA' a x q.1 q.2)) ∧
    (∀ a x y μ, VA' a x y μ = (WA' a x y μ)ᴴ) ∧
    (∀ x μ r' k α, VA' unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0) ∧
    (∀ x μ α k r', WA' unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0) ∧
    ActionLMatrixGaugeEquiv WF VA' WA' WF VA WA := by
  let G := actionWhiteningGauge hD hGram hO_col hA
  let VA' := blockMultGaugeAnalysis G VA
  let WA' := blockMultGaugeSynthesis G WA
  have hA' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA' a x q.1 q.2) (fun q ↦ WA' a x q.1 q.2) :=
    fun a x ↦ IsBiorthogonalDecomposition.blockMultGauge hA G a x
  have hIso' : ∀ a x y μ, VA' a x y μ = (WA' a x y μ)ᴴ := by
    intro a x y μ
    have hGr := actionGram_and_complete_of_blockScalarGram hD hGram (hO_col a) (hA a)
    let H := blockActionGramMatrix (WA a) x y
    have hPos : H.PosDef := hGr.2.1 x y
    let S := hPos.posSemidef.supportWhiteningInv
    let Si := hPos.posSemidef.supportWhitening
    have hS_Si : S * Si = 1 := hPos.posSemidef.supportWhiteningInv_mul_supportWhitening
    have hSi_S : Si * S = 1 := hPos.posSemidef.supportWhitening_mul_supportWhiteningInv
    have hSi_H_Si : Si * H * Si = 1 :=
      hPos.posSemidef.supportWhitening_mul_self_mul_supportWhitening.trans hPos.supportProj_eq_one
    have hH_inv : H⁻¹ = Si * Si := by
      have hmul : H * (Si * Si) = 1 := by
        have h1 := congrArg (S * ·) hSi_H_Si
        simp only [← Matrix.mul_assoc, hS_Si, Matrix.one_mul, Matrix.mul_one] at h1
        rw [← Matrix.mul_assoc, h1, hS_Si]
      exact Matrix.inv_eq_right_inv hmul
    have hS_Hinv : S * H⁻¹ = Si := by rw [hH_inv, ← Matrix.mul_assoc, hS_Si, Matrix.one_mul]
    have hSi_herm : Siᴴ = Si := hPos.posSemidef.supportWhitening_isHermitian.eq
    calc VA' a x y μ
        = ∑ ρ, S μ ρ • VA a x y ρ := rfl
      _ = ∑ ρ, S μ ρ • ∑ ν, H⁻¹ ρ ν • (WA a x y ν)ᴴ :=
          Finset.sum_congr rfl fun ρ _ ↦ congrArg (S μ ρ • ·) (hGr.2.2.2.2.1 x y ρ)
      _ = ∑ ν, (S * H⁻¹) μ ν • (WA a x y ν)ᴴ := by
          simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun ν _ ↦ by
            rw [← Finset.sum_smul, Matrix.mul_apply]
      _ = ∑ ν, star (Si ν μ) • (WA a x y ν)ᴴ := by
          rw [hS_Hinv]
          exact Finset.sum_congr rfl fun ν _ ↦ congrArg (· • _) (by
            simpa only [Matrix.conjTranspose_apply] using
              (congrFun (congrFun hSi_herm μ) ν).symm)
      _ = (WA' a x y μ)ᴴ := by
          simp only [WA', blockMultGaugeSynthesis, Matrix.conjTranspose_sum,
            Matrix.conjTranspose_smul]; rfl
  have hG_unit (x : Fin s) : G unit x x = 1 := by
    have hGr := actionGram_and_complete_of_blockScalarGram hD hGram (hO_col unit) (hA unit)
    let H := blockActionGramMatrix (WA unit) x x
    have hPos : H.PosDef := hGr.2.1 x x
    have hH1 : H = 1 := by
      have hm1 : M unit x x = 1 := by simp [hM_unit]
      ext μ ν
      have hμν : μ = ν := Fin.ext (by omega)
      subst hμν
      have hWW : (WA unit x x μ)ᴴ * WA unit x x μ = 1 := by
        ext r₁ r₂
        rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        have hα : ∀ α : Fin (χ unit), α = ⟨0, by omega⟩ := fun α ↦ Fin.ext (by omega)
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (χ unit))
          (fun α _ hne ↦ absurd (hα α) hne) (by simp)]
        simp only [Matrix.conjTranspose_apply, hWA_unit, Matrix.one_apply]
        rw [Finset.sum_eq_single r₁ (fun k _ hne ↦ by simp [hne]) (by simp)]
        by_cases h : r₁ = r₂ <;> simp [h]
      have hDx : (D x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hD x).ne'
      simp only [H, blockActionGramMatrix, hWW, Matrix.trace_one, Fintype.card_fin,
        Matrix.one_apply_eq, inv_mul_cancel₀ hDx]
    have hSi_sq : hPos.posSemidef.supportWhitening * hPos.posSemidef.supportWhitening = 1 := by
      have h1 := hPos.posSemidef.supportWhitening_mul_self_mul_supportWhitening.trans
        hPos.supportProj_eq_one
      simpa only [hH1, Matrix.mul_one] using h1
    have hSi1 : hPos.posSemidef.supportWhitening = 1 :=
      posDef_eq_one_of_sq_eq_one hPos.posSemidef.supportWhitening_posDef hSi_sq
    have hS1 : hPos.posSemidef.supportWhiteningInv = 1 := by
      simpa only [hSi1, Matrix.mul_one] using
        hPos.posSemidef.supportWhiteningInv_mul_supportWhitening
    exact Units.ext hS1
  have hVA'_unit : ∀ x μ r' k α,
      VA' unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0 := by
    intro x μ r' k α
    have hv : VA' unit x x μ = VA unit x x μ := by
      simp [VA', blockMultGaugeAnalysis, hG_unit x, Matrix.one_apply]
    rw [hv, hVA_unit]
  have hWA'_unit : ∀ x μ α k r',
      WA' unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0 := by
    intro x μ α k r'
    have hw : WA' unit x x μ = WA unit x x μ := by
      simp [WA', blockMultGaugeSynthesis, hG_unit x, Matrix.one_apply]
    rw [hw, hWA_unit]
  have hEq : ActionLMatrixGaugeEquiv WF VA' WA' WF VA WA :=
    ⟨G, fun a b c x y z i j k μ ↦
      MPOTensor.actionLMatrix_actionRegauge WF VA WA G a b c x y z i j k μ⟩
  exact ⟨hA', hIso', hVA'_unit, hWA'_unit, hEq⟩

end ActionWhitening

section UnitaryActionLMatrix

variable {d r s : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

private theorem kronId_conjTranspose {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) :
    (kronId V k)ᴴ = kronId Vᴴ k := by
  ext p q
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [kronId, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero,
    eq_comm]

private theorem idKron_conjTranspose {m n : ℕ} (k : ℕ) (V : Matrix (Fin m) (Fin n) ℂ) :
    (idKron k V)ᴴ = idKron k Vᴴ := by
  ext p q
  obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [idKron, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero,
    eq_comm]

private theorem mulTensorAssocInvMatrix_conjTranspose (D₁ D₂ D₃ : ℕ) :
    (mulTensorAssocInvMatrix D₁ D₂ D₃)ᴴ = mulTensorAssocMatrix D₁ D₂ D₃ := by
  ext p q
  simp only [mulTensorAssocInvMatrix, mulTensorAssocMatrix, Matrix.conjTranspose_apply,
    PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    apply_ite star, star_one, star_zero, eq_comm, Equiv.eq_symm_apply]

/-- **Automatic unitarity of `actionLMatrix` under isometric fusion and action intertwiners.**
When `VF = WFᴴ` and `VA = WAᴴ`, `(actionLMatrix WF VA WA a b x y)ᴴ = inverseActionLMatrix VF VA WA`,
so `MPOTensor.actionLMatrix_inverse` directly yields two-sided unitarity.
Source: GLM23, Sections 3 and 5. -/
theorem isUnitaryMultiBlockLSymbol_actionLMatrix_of_isometric
    {O : ∀ a : Fin r, MPOTensor d (χ a)} {A : ∀ x : Fin s, MPSTensor d (D x)}
    {VF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ c)) (Fin (χ a * χ b)) ℂ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    (hF : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O a) (O b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O q.1)
      (fun q ↦ VF a b q.1 q.2) (fun q ↦ WF a b q.1 q.2))
    (hA : ∀ a x, IsBiorthogonalDecomposition (actTensor (O a) (A x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A q.1)
      (fun q ↦ VA a x q.1 q.2) (fun q ↦ WA a x q.1 q.2))
    (hNormal : ∀ y, Kraus.IsNormal (A y)) (hD : ∀ y, 0 < D y)
    {Llen : ℕ} (hLpos : 0 < Llen) (hSpan : WordTupleSpanTop A Llen)
    (hIsoF : ∀ a b c μ, VF a b c μ = (WF a b c μ)ᴴ)
    (hIsoA : ∀ a x y μ, VA a x y μ = (WA a x y μ)ᴴ) :
    IsUnitaryMultiBlockLSymbol (actionLMatrix WF VA WA) := by
  intro a b x y
  have hAdj : (actionLMatrix WF VA WA a b x y)ᴴ = inverseActionLMatrix VF VA WA a b x y := by
    ext q p
    change star ((D y : ℂ)⁻¹ * Matrix.trace
        (sequentialActionAnalysis VA a b x ⟨⟨p.1, p.2.2⟩, ⟨y, p.2.1⟩⟩ *
          fusionThenActionSynthesis WF WA a b x ⟨⟨q.1, q.2.2⟩, ⟨y, q.2.1⟩⟩)) =
      (D y : ℂ)⁻¹ * Matrix.trace
        (fusionThenActionAnalysis VF VA a b x ⟨⟨q.1, q.2.2⟩, ⟨y, q.2.1⟩⟩ *
          sequentialActionSynthesis WA a b x ⟨⟨p.1, p.2.2⟩, ⟨y, p.2.1⟩⟩)
    rw [star_mul', star_inv₀, star_natCast, ← Matrix.trace_conjTranspose, mul_comm,
      Matrix.conjTranspose_mul]
    have hFus : (fusionThenActionSynthesis WF WA a b x ⟨⟨q.1, q.2.2⟩, ⟨y, q.2.1⟩⟩)ᴴ =
        fusionThenActionAnalysis VF VA a b x ⟨⟨q.1, q.2.2⟩, ⟨y, q.2.1⟩⟩ := by
      simp only [fusionThenActionSynthesis, fusionThenActionAnalysis, Matrix.conjTranspose_mul,
        kronId_conjTranspose, ← hIsoA, ← hIsoF]
    have hSeq : (sequentialActionAnalysis VA a b x ⟨⟨p.1, p.2.2⟩, ⟨y, p.2.1⟩⟩)ᴴ =
        sequentialActionSynthesis WA a b x ⟨⟨p.1, p.2.2⟩, ⟨y, p.2.1⟩⟩ := by
      simp only [sequentialActionAnalysis, sequentialActionSynthesis, Matrix.conjTranspose_mul,
        mulTensorAssocInvMatrix_conjTranspose, idKron_conjTranspose, hIsoA,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hFus, hSeq, mul_comm]
  have hInv := MPOTensor.actionLMatrix_inverse VF WF VA WA hF hA hNormal hD a b x y hLpos hSpan
  rw [hAdj]
  exact ⟨hInv.2, hInv.1⟩

end UnitaryActionLMatrix

section RawWeakHopfRealization

variable {d₀ d₁ r s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}

private theorem actionLMatrix_unit_unit_apply {χ : Fin r → ℕ} {D : Fin s → ℕ}
    {WF : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ a * χ b)) (Fin (χ c)) ℂ}
    {VA : ∀ a x y, Fin (M a x y) → Matrix (Fin (D y)) (Fin (χ a * D x)) ℂ}
    {WA : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ a * D x)) (Fin (D y)) ℂ}
    {unit : Fin r} (hχ_unit : χ unit = 1) (hD : ∀ x, 0 < D x)
    (hVA_unit : ∀ x μ r' k α,
      VA unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA_unit : ∀ x μ α k r',
      WA unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (x : Fin s) (m_e : Fin (M unit x x)) (k_ee : Fin (N unit unit unit)) :
    actionLMatrix WF VA WA unit unit x x ⟨x, m_e, m_e⟩ ⟨unit, m_e, k_ee⟩ =
      WF unit unit unit k_ee ⟨0, by rw [hχ_unit]; decide⟩ ⟨0, by rw [hχ_unit]; decide⟩ := by
  let p₀ : Fin (χ unit * χ unit) := ⟨0, by rw [hχ_unit]; decide⟩
  let q₀ : Fin (χ unit) := ⟨0, by rw [hχ_unit]; decide⟩
  have hSeq_entry (r' : Fin (D x)) (u : Fin (χ unit * χ unit * D x)) :
      sequentialActionAnalysis VA unit unit x ⟨⟨x, m_e⟩, ⟨x, m_e⟩⟩ r' u =
        if r' = (finProdFinEquiv.symm u).2 then 1 else 0 := by
    obtain ⟨⟨ab, k⟩, rfl⟩ := finProdFinEquiv.surjective u
    obtain ⟨⟨α, β⟩, rfl⟩ := finProdFinEquiv.surjective ab
    have hα : α = q₀ := Fin.ext (by omega)
    have hβ : β = q₀ := Fin.ext (by omega)
    rw [sequentialActionAnalysis, Matrix.mul_apply]
    let t₀ : Fin (χ unit * (χ unit * D x)) :=
      MPOTensor.mulTensorAssocEquiv (χ unit) (χ unit) (D x)
        (finProdFinEquiv (finProdFinEquiv (α, β), k))
    have ht₀ : t₀ = finProdFinEquiv (α, finProdFinEquiv (β, k)) := by
      simp [t₀, MPOTensor.mulTensorAssocEquiv]
    rw [Finset.sum_eq_single t₀]
    · have hassoc : mulTensorAssocInvMatrix (χ unit) (χ unit) (D x) t₀
          (finProdFinEquiv (finProdFinEquiv (α, β), k)) = 1 := by
        simp [mulTensorAssocInvMatrix, t₀, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
      rw [hassoc, mul_one, ht₀, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single α (fun α' _ hne ↦ by
        exact absurd ((Fin.ext (by omega) : α' = q₀).trans hα.symm) hne) (by simp)]
      simp only [hVA_unit, idKron, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single r' (fun t _ hne ↦ by simp [Ne.symm hne]) (by simp)]
      simp
    · intro t _ ht
      have h0 : mulTensorAssocInvMatrix (χ unit) (χ unit) (D x) t
          (finProdFinEquiv (finProdFinEquiv (α, β), k)) = 0 := by
        simp only [mulTensorAssocInvMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq]
        exact ite_eq_right fun h ↦ ht h
      rw [h0, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hFus_entry (u : Fin (χ unit * χ unit * D x)) (s' : Fin (D x)) :
      fusionThenActionSynthesis WF WA unit unit x ⟨⟨unit, k_ee⟩, ⟨x, m_e⟩⟩ u s' =
        if (finProdFinEquiv.symm u).2 = s' then WF unit unit unit k_ee p₀ q₀ else 0 := by
    obtain ⟨⟨ab, k⟩, rfl⟩ := finProdFinEquiv.surjective u
    have hab : ab = p₀ := Fin.ext (by
      have h1 : χ unit * χ unit = 1 := by rw [hχ_unit]
      dsimp only [p₀]; omega)
    rw [fusionThenActionSynthesis, Matrix.mul_apply, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q₀ (fun q _ hne ↦ absurd (Fin.ext (by dsimp only [q₀]; omega)) hne)
      (by simp)]
    simp only [kronId, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, hWA_unit, hab]
    rw [Finset.sum_eq_single k (fun k' _ hne ↦ by simp [Ne.symm hne]) (by simp)]
    by_cases hks : k = s' <;> simp [hks]
  have hprod : sequentialActionAnalysis VA unit unit x ⟨⟨x, m_e⟩, ⟨x, m_e⟩⟩ *
      fusionThenActionSynthesis WF WA unit unit x ⟨⟨unit, k_ee⟩, ⟨x, m_e⟩⟩ =
      WF unit unit unit k_ee p₀ q₀ • (1 : Matrix (Fin (D x)) (Fin (D x)) ℂ) := by
    ext r' s'
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hp : ∀ ab : Fin (χ unit * χ unit), ab = p₀ := fun ab ↦ Fin.ext (by
      have h1 : χ unit * χ unit = 1 := by rw [hχ_unit]
      dsimp only [p₀]; omega)
    rw [Finset.sum_eq_single p₀ (fun ab _ hne ↦ absurd (hp ab) hne) (by simp)]
    simp_rw [hSeq_entry, hFus_entry, Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single r' (fun k _ hne ↦ by simp [Ne.symm hne]) (by simp)]
    by_cases h : r' = s' <;> simp [h]
  have hDx : (D x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hD x).ne'
  change (D x : ℂ)⁻¹ * Matrix.trace
      (sequentialActionAnalysis VA unit unit x ⟨⟨x, m_e⟩, ⟨x, m_e⟩⟩ *
        fusionThenActionSynthesis WF WA unit unit x ⟨⟨unit, k_ee⟩, ⟨x, m_e⟩⟩) = _
  rw [hprod, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  change (D x : ℂ)⁻¹ * (WF unit unit unit k_ee p₀ q₀ * (D x : ℂ)) = WF unit unit unit k_ee p₀ q₀
  rw [← mul_assoc, mul_comm (D x : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ hDx, mul_one]

/-- A unitary gauge between two action L-matrix families in the unit convention is the identity
on every unit action block. -/
private theorem unitaryGauge_unit_eq_one {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)}
    {unit : Fin r} {dual : Fin r → Fin r} (hN : MPOTensor.IsFusionRing N unit dual)
    (hχ₀_unit : χ₀ unit = 1) (hχ₁_unit : χ₁ unit = 1) (hD₀ : ∀ x, 0 < D₀ x)
    (hD₁ : ∀ x, 0 < D₁ x) (hM_unit : ∀ x y : Fin s, M unit x y = if x = y then 1 else 0)
    {VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ}
    {WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ}
    {WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ}
    {VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ}
    {WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ}
    {VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ}
    {WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ}
    (hVA₀_unit : ∀ x μ r' k α,
      VA₀ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₀_unit : ∀ x μ α k r',
      WA₀ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hVA₁_unit : ∀ x μ r' k α,
      VA₁ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₁_unit : ∀ x μ α k r',
      WA₁ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hWF_unit_eq : ∀ (μ : Fin (N unit unit unit)) (p₀ : Fin (χ₀ unit * χ₀ unit))
      (q₀ : Fin (χ₀ unit)) (p₁ : Fin (χ₁ unit * χ₁ unit)) (q₁ : Fin (χ₁ unit)),
      WF₀ unit unit unit μ p₀ q₀ = WF₁ unit unit unit μ p₁ q₁)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hIsoF₀ : ∀ a b c μ, VF₀ a b c μ = (WF₀ a b c μ)ᴴ)
    (U : ∀ a x y, Matrix.unitaryGroup (Fin (M a x y)) ℂ)
    (hU : ∀ a b c x y z (i : Fin (M a z y)) (j : Fin (M b x z))
      (k : Fin (M c x y)) (μ : Fin (N a b c)),
      actionLMatrix WF₁ VA₁ WA₁ a b x y ⟨z, i, j⟩ ⟨c, k, μ⟩ =
        ∑ i' : Fin (M a z y), ∑ j' : Fin (M b x z), ∑ k' : Fin (M c x y),
          ((U a z y : Matrix _ _ ℂ) i i') * ((U b x z : Matrix _ _ ℂ) j j') *
            star ((U c x y : Matrix _ _ ℂ) k k') *
            actionLMatrix WF₀ VA₀ WA₀ a b x y ⟨z, i', j'⟩ ⟨c, k', μ⟩)
    (x : Fin s) : U unit x x = 1 := by
  have hm1 : M unit x x = 1 := by simp [hM_unit]
  let m_e : Fin (M unit x x) := ⟨0, by omega⟩
  let k_ee : Fin (N unit unit unit) := ⟨0, by rw [hN.unit_left]; decide⟩
  have h1 := hU unit unit unit x x x m_e m_e m_e k_ee
  have hm_eq : ∀ m : Fin (M unit x x), m = m_e := fun m ↦ Fin.ext (by dsimp only [m_e]; omega)
  have hsum1 (f : Fin (M unit x x) → ℂ) : ∑ m, f m = f m_e :=
    Finset.sum_eq_single m_e (fun m _ hne ↦ absurd (hm_eq m) hne) (by simp)
  simp_rw [hsum1] at h1
  rw [actionLMatrix_unit_unit_apply hχ₁_unit hD₁ hVA₁_unit hWA₁_unit x m_e k_ee,
    actionLMatrix_unit_unit_apply hχ₀_unit hD₀ hVA₀_unit hWA₀_unit x m_e k_ee,
    ← hWF_unit_eq k_ee ⟨0, by rw [hχ₀_unit]; decide⟩ ⟨0, by rw [hχ₀_unit]; decide⟩
      ⟨0, by rw [hχ₁_unit]; decide⟩ ⟨0, by rw [hχ₁_unit]; decide⟩] at h1
  let z : ℂ := (U unit x x).val m_e m_e
  have hz_unit : z * star z = 1 := by
    have hu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (U unit x x).property) m_e) m_e
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single m_e
      (fun m _ hne ↦ absurd (hm_eq m) hne) (by simp)] at hu
    simpa only [z, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using hu
  have hWF_ne : WF₀ unit unit unit k_ee ⟨0, by rw [hχ₀_unit]; decide⟩
      ⟨0, by rw [hχ₀_unit]; decide⟩ ≠ 0 := by
    intro h0
    have hret := congrFun (congrFun ((hF₀ unit unit).retract ⟨unit, k_ee⟩)
      ⟨0, by rw [hχ₀_unit]; decide⟩) ⟨0, by rw [hχ₀_unit]; decide⟩
    have hp_eq : ∀ p : Fin (χ₀ unit * χ₀ unit), p = ⟨0, by rw [hχ₀_unit]; decide⟩ := fun p ↦
      Fin.ext (by
        have : χ₀ unit * χ₀ unit = 1 := by rw [hχ₀_unit]
        omega)
    rw [hIsoF₀, Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single
      ⟨0, by rw [hχ₀_unit]; decide⟩ (fun p _ hne ↦ absurd (hp_eq p) hne) (by simp),
      Matrix.conjTranspose_apply, h0, star_zero, mul_zero] at hret
    exact zero_ne_one hret
  have hz1 : z = 1 := by
    have hmul : z * WF₀ unit unit unit k_ee ⟨0, by rw [hχ₀_unit]; decide⟩
        ⟨0, by rw [hχ₀_unit]; decide⟩ = WF₀ unit unit unit k_ee ⟨0, by rw [hχ₀_unit]; decide⟩
        ⟨0, by rw [hχ₀_unit]; decide⟩ := by
      have hstep : z * z * star z = z := by rw [mul_assoc, hz_unit, mul_one]
      simpa only [z, hstep] using h1.symm
    exact mul_right_cancel₀ hWF_ne (by simpa only [one_mul] using hmul)
  exact Subtype.ext (Matrix.ext fun i j ↦ by
    rw [hm_eq i, hm_eq j]; simpa [Matrix.one_apply, z] using hz1)

/-- **Full raw-data weighted C\*-weak-Hopf realization from gauge-equivalent action L-matrices:**
drops BOTH pre-isometric action maps (`VA = WAᴴ`) AND literal `actionLMatrix` equality (`L₀ = L₁`).
Given raw endpoint fusion/action decompositions satisfying `ActionLMatrixGaugeEquiv`, unitary
normal MPOs with `IsPeriodicAdjointFamily`, `IsFusionRing N unit dual`, matching unit fusion
scalars `WF₀ unit unit unit = WF₁ unit unit unit`, `BlocksNotGaugePhaseEquiv O₀`, and
`IsBlockScalarPhysicalGram` on `A₀, A₁`, constructs orthonormalized and unitarily aligned action
intertwiners `(VA₀', WA₀')`, `(VA₁', WA₁')` forming `B : JointMixedFusionBase` with literal
`L₀ = L₁`, `WeightedFrobeniusReciprocity B (multiBlockNimVec N M)`, and all 15
Böhm--Nill--Szlachányi `C*`-weak-Hopf axioms.
Source: Böhm--Nill--Szlachányi Defs. 2.1, 3.1; GLM23, Sections 3 and 5. -/
theorem exists_weightedBNSWeakHopf_of_actionLMatrixGaugeEquiv
    {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
    {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
    {γ₀ γ₁ : Fin s → ℝ} {unit : Fin r} {dual : Fin r → Fin r}
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x) (hDim₀ : ∀ a, 0 < χ₀ a)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDistinct₀ : BlocksNotGaugePhaseEquiv O₀)
    (hM_pos : ∀ a, ∃ x y, 0 < M a x y)
    (hN : MPOTensor.IsFusionRing N unit dual)
    (hχ₀_unit : χ₀ unit = 1) (hχ₁_unit : χ₁ unit = 1)
    (hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0)
    (hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0)
    (hM_unit : ∀ x y : Fin s, M unit x y = if x = y then 1 else 0)
    (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (hVA₀_unit : ∀ x μ r' k α,
      VA₀ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₀_unit : ∀ x μ α k r',
      WA₀ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hVA₁_unit : ∀ x μ r' k α,
      VA₁ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₁_unit : ∀ x μ α k r',
      WA₁ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hWF_unit_eq : ∀ (μ : Fin (N unit unit unit)) (p₀ : Fin (χ₀ unit * χ₀ unit))
      (q₀ : Fin (χ₀ unit)) (p₁ : Fin (χ₁ unit * χ₁ unit)) (q₁ : Fin (χ₁ unit)),
      WF₀ unit unit unit μ p₀ q₀ = WF₁ unit unit unit μ p₁ q₁)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hO₀_row : ∀ a i j, ∑ k, O₀ a (i, k) * (O₀ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₀_col : ∀ a i j, ∑ k, (O₀ a (k, i))ᴴ * O₀ a (k, j) = if i = j then 1 else 0)
    (hO₁_row : ∀ a i j, ∑ k, O₁ a (i, k) * (O₁ a (j, k))ᴴ = if i = j then 1 else 0)
    (hO₁_col : ∀ a i j, ∑ k, (O₁ a (k, i))ᴴ * O₁ a (k, j) = if i = j then 1 else 0)
    (hIsoF₀ : ∀ a b c μ, VF₀ a b c μ = (WF₀ a b c μ)ᴴ)
    (hIsoF₁ : ∀ a b c μ, VF₁ a b c μ = (WF₁ a b c μ)ᴴ)
    (hGram₀ : IsBlockScalarPhysicalGram A₀ γ₀)
    (hGram₁ : IsBlockScalarPhysicalGram A₁ γ₁)
    (hPer₀ : MPOTensor.IsPeriodicAdjointFamily O₀ dual)
    (hPer₁ : MPOTensor.IsPeriodicAdjointFamily O₁ dual)
    (hEq : ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁) :
    ∃ (VA₀' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
      (WA₀' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
      (VA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
      (WA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
      (hA₀' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
        (fun q ↦ VA₀' a x q.1 q.2) (fun q ↦ WA₀' a x q.1 q.2))
      (hA₁' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
        (fun q ↦ VA₁' a x q.1 q.2) (fun q ↦ WA₁' a x q.1 q.2))
      (hL' : ∀ a b x y, actionLMatrix WF₀ VA₀' WA₀' a b x y = actionLMatrix WF₁ VA₁' WA₁' a b x y)
      (hVA₀'_unit : ∀ x μ r' k α,
        VA₀' unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
      (hWA₀'_unit : ∀ x μ α k r',
        WA₀' unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
      (hVA₁'_unit : ∀ x μ r' k α,
        VA₁' unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
      (hWA₁'_unit : ∀ x μ α k r',
        WA₁' unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0),
      let B : JointMixedFusionBase r s d₀ d₁ D₀ D₁ :=
        { A₀, A₁, hSpan₀ := hGram₀.wordTupleSpanTop_one, hSpan₁ := hGram₁.wordTupleSpanTop_one,
          hD₀, hD₁, χ₀, χ₁, hDim₀, O₀, O₁, hNorm₀, hNorm₁, N, M, hM_pos,
          VF₀, WF₀, VF₁, WF₁, VA₀ := VA₀', WA₀ := WA₀', VA₁ := VA₁', WA₁ := WA₁',
          hF₀, hF₁, hA₀ := hA₀', hA₁ := hA₁', hL := hL', dual, unit,
          hχ₀_unit, hχ₁_unit, hO₀_unit, hO₁_unit, hM_unit,
          hVA₀_unit := hVA₀'_unit, hWA₀_unit := hWA₀'_unit,
          hVA₁_unit := hVA₁'_unit, hWA₁_unit := hWA₁'_unit,
          hDistinct := blocksNotGaugePhaseEquiv_jointMixedMPO_of_left _ _ _ _ _ _
            hNorm₀ hDistinct₀ }
      (∀ a x y μ, VA₀' a x y μ = (WA₀' a x y μ)ᴴ) ∧
      (∀ a x y μ, VA₁' a x y μ = (WA₁' a x y μ)ᴴ) ∧
      ActionLMatrixGaugeEquiv WF₀ VA₀' WA₀' WF₀ VA₀ WA₀ ∧
      ActionLMatrixGaugeEquiv WF₁ VA₁' WA₁' WF₁ VA₁ WA₁ ∧
      ∃ F : WeightedFrobeniusReciprocity B (multiBlockNimVec N M),
        let W := JointMixedFusionData.ofWeightedFrobeniusReciprocity F
        IsBNSWeakHopfData W.boundaryStar W.weakHopfRepresentation.pullThrough
          W.weakHopfRepresentation.integral := by
  have hW₀ := orthonormalizeBlockAction hD₀ hGram₀ hO₀_col WF₀ hA₀ hχ₀_unit hM_unit
    hVA₀_unit hWA₀_unit
  have hW₁ := orthonormalizeBlockAction hD₁ hGram₁ hO₁_col WF₁ hA₁ hχ₁_unit hM_unit
    hVA₁_unit hWA₁_unit
  let G₀ := actionWhiteningGauge hD₀ hGram₀ hO₀_col hA₀
  let G₁ := actionWhiteningGauge hD₁ hGram₁ hO₁_col hA₁
  let VA₀' := blockMultGaugeAnalysis G₀ VA₀
  let WA₀' := blockMultGaugeSynthesis G₀ WA₀
  let VA₁' := blockMultGaugeAnalysis G₁ VA₁
  let WA₁' := blockMultGaugeSynthesis G₁ WA₁
  obtain ⟨hA₀', hIsoA₀', hVA₀'_unit, hWA₀'_unit, hEq₀⟩ := hW₀
  obtain ⟨hA₁', hIsoA₁', hVA₁'_unit, hWA₁'_unit, hEq₁⟩ := hW₁
  have hU₀ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₀ VA₀' WA₀') :=
    isUnitaryMultiBlockLSymbol_actionLMatrix_of_isometric hF₀ hA₀' hGram₀.isNormal hD₀
      Nat.one_pos hGram₀.wordTupleSpanTop_one hIsoF₀ hIsoA₀'
  have hU₁ : IsUnitaryMultiBlockLSymbol (actionLMatrix WF₁ VA₁' WA₁') :=
    isUnitaryMultiBlockLSymbol_actionLMatrix_of_isometric hF₁ hA₁' hGram₁.isNormal hD₁
      Nat.one_pos hGram₁.wordTupleSpanTop_one hIsoF₁ hIsoA₁'
  have hPent₀ : MultiBlockCoupledPentagon (fusionFMatrix VF₀ WF₀) (actionLMatrix WF₀ VA₀' WA₀') :=
    (actionLMatrix_mem_multiBlockCoupledPentagonLocus_of_isNormal_mpo VF₀ WF₀ hF₀ hA₀'
      hGram₀.isNormal hD₀ hNorm₀ hDim₀ hDistinct₀ Nat.one_pos hGram₀.wordTupleSpanTop_one).2
  have hH₀ : HasMultiBlockHaarCointegral (actionLMatrix WF₀ VA₀' WA₀') :=
    hasMultiBlockHaarCointegral_of_isUnitary hN hM_unit hPent₀ hU₀
  have hEq10 : ActionLMatrixGaugeEquiv WF₁ VA₁' WA₁' WF₀ VA₀' WA₀' :=
    hEq₁.trans (hEq.symm.trans hEq₀.symm)
  obtain ⟨U, hU⟩ := (unitaryActionLMatrixGaugeEquiv_iff_actionLMatrixGaugeEquiv_of_isUnitary
    WF₀ VA₀' WA₀' WF₁ VA₁' WA₁' hU₀ hU₁ hH₀).mpr hEq10
  have hU_unit (x : Fin s) : U unit x x = 1 :=
    unitaryGauge_unit_eq_one hN hχ₀_unit hχ₁_unit hD₀ hD₁ hM_unit hVA₀'_unit hWA₀'_unit
      hVA₁'_unit hWA₁'_unit hWF_unit_eq hF₀ hIsoF₀ U hU x
  let Galign : ∀ a x y, GL (Fin (M a x y)) ℂ := fun a x y ↦ (MPOTensor.unitaryToGL (U a x y))⁻¹
  let VA₁'' := blockMultGaugeAnalysis Galign VA₁'
  let WA₁'' := blockMultGaugeSynthesis Galign WA₁'
  have hA₁'' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁'' a x q.1 q.2) (fun q ↦ WA₁'' a x q.1 q.2) :=
    fun a x ↦ IsBiorthogonalDecomposition.blockMultGauge hA₁' Galign a x
  have hIsoA₁'' : ∀ a x y μ, VA₁'' a x y μ = (WA₁'' a x y μ)ᴴ := by
    intro a x y μ
    simp only [VA₁'', WA₁'', blockMultGaugeAnalysis, blockMultGaugeSynthesis, Galign, inv_inv,
      MPOTensor.unitaryToGL_val, MPOTensor.unitaryToGL_inv_val, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul]
    exact Finset.sum_congr rfl fun ν _ ↦ by
      rw [Matrix.conjTranspose_apply]; dsimp only [VA₁', WA₁']; rw [hIsoA₁' a x y ν]
  have hGalign_unit (x : Fin s) : Galign unit x x = 1 := by
    simp [Galign, hU_unit x, MPOTensor.unitaryToGL, Units.ext_iff]
  have hVA₁''_unit : ∀ x μ r' k α,
      VA₁'' unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0 := by
    intro x μ r' k α
    have hv : VA₁'' unit x x μ = VA₁' unit x x μ := by
      simp [VA₁'', blockMultGaugeAnalysis, hGalign_unit x, Matrix.one_apply]
    rw [hv]; exact hVA₁'_unit x μ r' k α
  have hWA₁''_unit : ∀ x μ α k r',
      WA₁'' unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0 := by
    intro x μ α k r'
    have hw : WA₁'' unit x x μ = WA₁' unit x x μ := by
      simp [WA₁'', blockMultGaugeSynthesis, hGalign_unit x, Matrix.one_apply]
    rw [hw]; exact hWA₁'_unit x μ α k r'
  have hL' : ∀ a b x y,
      actionLMatrix WF₀ VA₀' WA₀' a b x y = actionLMatrix WF₁ VA₁'' WA₁'' a b x y := by
    have hL10 : actionLMatrix WF₁ VA₁' WA₁' =
        regaugeMultiBlockLSymbols (fun a x y ↦ MPOTensor.unitaryToGL (U a x y))
          (actionLMatrix WF₀ VA₀' WA₀') := by
      funext a b x y; ext ⟨z, i, j⟩ ⟨c, k, μ⟩
      rw [hU a b c x y z i j k μ]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [MPOTensor.unitaryToGL_val, MPOTensor.unitaryToGL_val, MPOTensor.unitaryToGL_inv_val,
        Matrix.conjTranspose_apply]
    have hL01 : actionLMatrix WF₀ VA₀' WA₀' =
        regaugeMultiBlockLSymbols Galign (actionLMatrix WF₁ VA₁' WA₁') := by
      rw [hL10, regaugeMultiBlockLSymbols_mul, show (fun a x y ↦ Galign a x y *
        MPOTensor.unitaryToGL (U a x y)) = fun _ _ _ ↦ 1 from
        funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ inv_mul_cancel _,
        regaugeMultiBlockLSymbols_one]
    intro a b x y; ext ⟨z, i, j⟩ ⟨c, k, μ⟩
    have h1 := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun hL01 a) b) x) y)
      ⟨z, i, j⟩) ⟨c, k, μ⟩
    exact h1.trans
      (MPOTensor.actionLMatrix_actionRegauge WF₁ VA₁' WA₁' Galign a b c x y z i j k μ).symm
  have hEq₁'' : ActionLMatrixGaugeEquiv WF₁ VA₁'' WA₁'' WF₁ VA₁ WA₁ :=
    ActionLMatrixGaugeEquiv.trans ⟨Galign, fun a b c x y z i j k μ ↦
      MPOTensor.actionLMatrix_actionRegauge WF₁ VA₁' WA₁' Galign a b c x y z i j k μ⟩ hEq₁
  let B : JointMixedFusionBase r s d₀ d₁ D₀ D₁ :=
    { A₀, A₁, hSpan₀ := hGram₀.wordTupleSpanTop_one, hSpan₁ := hGram₁.wordTupleSpanTop_one,
      hD₀, hD₁, χ₀, χ₁, hDim₀, O₀, O₁, hNorm₀, hNorm₁, N, M, hM_pos,
      VF₀, WF₀, VF₁, WF₁, VA₀ := VA₀', WA₀ := WA₀', VA₁ := VA₁'', WA₁ := WA₁'',
      hF₀, hF₁, hA₀ := hA₀', hA₁ := hA₁'', hL := hL', dual, unit,
      hχ₀_unit, hχ₁_unit, hO₀_unit, hO₁_unit, hM_unit,
      hVA₀_unit := hVA₀'_unit, hWA₀_unit := hWA₀'_unit,
      hVA₁_unit := hVA₁''_unit, hWA₁_unit := hWA₁''_unit,
      hDistinct := blocksNotGaugePhaseEquiv_jointMixedMPO_of_left _ _ _ _ _ _
        hNorm₀ hDistinct₀ }
  let F : WeightedFrobeniusReciprocity B (multiBlockNimVec N M) :=
    WeightedFrobeniusReciprocity.ofFusionRingPeriodicAdjoint B hN hO₀_row hO₀_col hO₁_row hO₁_col
      hIsoF₀ hIsoF₁ hIsoA₀' hIsoA₁'' hGram₀ hGram₁ hPer₀ hPer₁
  exact ⟨VA₀', WA₀', VA₁'', WA₁'', hA₀', hA₁'', hL', hVA₀'_unit, hWA₀'_unit, hVA₁''_unit,
    hWA₁''_unit, hIsoA₀', hIsoA₁'', hEq₀, hEq₁'', F,
    isBNSWeakHopfData_ofFusionRingPeriodicAdjoint B hN hO₀_row hO₀_col hO₁_row hO₁_col
      hIsoF₀ hIsoF₁ hIsoA₀' hIsoA₁'' hGram₀ hGram₁ hPer₀ hPer₁⟩

end RawWeakHopfRealization

end MPSTensor.MPOSymmetry
