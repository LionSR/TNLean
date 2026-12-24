/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointBlockActionGram
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointFusionGramWhitening
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfWeightedAxioms
public import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.FusionMultiBlockHaarCointegral
import TNLean.MPS.Symmetry.MPOSymmetry.PhaseClassification.JointAutomaticPeriodicAdjoint
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfWeightedDerivation

/-!
# Non-isometric weighted C*-weak-Hopf realizations

Eliminates isometric fusion (`VF = WFᴴ`), isometric action (`VA = WAᴴ`), row-unitarity redundancy
(`hO_row`), and the separate periodic-adjoint hypothesis (`IsPeriodicAdjointFamily`) from the
multi-block weighted Böhm--Nill--Szlachányi `C*`-weak-Hopf realization:

* `exists_weightedBNSWeakHopf_of_whitened_actionLMatrixGaugeEquiv`: full weighted BNS
  `C*`-weak-Hopf realization from raw non-isometric fusion and action data given
  `ActionLMatrixGaugeEquiv` on the Gram-whitened fusion maps.
* `exists_weightedBNSWeakHopf_of_nonisometric_fusion_and_action`: the same realization directly from
  raw `ActionLMatrixGaugeEquiv` under coboundary-aligned fusion Gram matrices
  `H₁ a b c = (κ a * κ b / κ c)^2 • H₀ a b c`.
* `exists_weightedBNSWeakHopf_of_nonisometric_fusion`: on any `JointMixedFusionBase` with raw
  non-isometric fusion and isometric action maps, `B.hL` automatically forces equal fusion Gram
  matrices, so fusion Gram whitening leaves `B.VA₀, B.WA₀, B.VA₁, B.WA₁`, `B.hL`, and
  `weightedJointMixedMPO` verbatim unchanged while yielding all 15 BNS `C*`-weak-Hopf axioms.

## Scope Restriction
**Scope restriction (block-scalar endpoint physical Gram matrices and fusion-whitening
compatibility):** While this module eliminates isometric fusion (`VF = WFᴴ`), isometric action
(`VA = WAᴴ`), row-unitarity redundancy, and the separate periodic-adjoint hypothesis from the
weighted BNS `C*`-weak-Hopf realizations, the three realization theorems here still require
column-unitary normal endpoint MPOs with a fusion-ring unit channel, block-scalar endpoint
physical Gram matrices (`IsBlockScalarPhysicalGram`), and two-endpoint fusion-whitening
compatibility (either `ActionLMatrixGaugeEquiv` on the Gram-whitened fusion maps with matching
unit fusion scalars, raw `ActionLMatrixGaugeEquiv` under coboundary-aligned fusion Gram matrices
`H₁ = (κ_a κ_b / κ_c)² H₀`, or literal `L₀ = L₁` under isometric action maps). Documented in
`docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.

## References
* Böhm--Nill--Szlachányi, J. Algebra 221 (1999), 385--438, Definitions 2.1 and 3.1.
* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Sections 3 and 5 (`REsubmission.tex`,
  lines 517--605 and 1580--1777).
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open MPTensor
open MPSTensor (BlocksNotGaugePhaseEquiv)
open MPOTensor (actTensor mulTensor actionLMatrix ActionLMatrixGaugeEquiv)

noncomputable section

namespace MPSTensor.MPOSymmetry

section RawRealization

variable {d₀ d₁ r s : ℕ} {χ₀ χ₁ : Fin r → ℕ} {D₀ D₁ : Fin s → ℕ}
  {N : Fin r → Fin r → Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
  {O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)} {O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a)}
  {A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)} {A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)}
  {γ₀ γ₁ : Fin s → ℝ} {unit : Fin r} {dual : Fin r → Fin r}

/-- **Full non-isometric weighted `C*`-weak-Hopf realization from whitened action gauge
equivalence.**
Eliminates isometric fusion (`hIsoF₀`, `hIsoF₁`), isometric action (`hIsoA₀`, `hIsoA₁`),
row-unitarity redundancy (`hO₀_row`, `hO₁_row`), and the separate periodic-adjoint hypothesis
(`hPer₀`, `hPer₁`). Given column-unitary normal pairwise distinct MPOs `O₀, O₁`,
`IsBlockScalarPhysicalGram` on `A₀, A₁`, `IsFusionRing N unit dual`, raw exact biorthogonal fusion
and action maps whose Gram-whitened fusion maps satisfy `ActionLMatrixGaugeEquiv` and share the
whitened unit fusion scalar, constructs isometric fusion and action intertwiners, literal
`L₀' = L₁'`, `WeightedFrobeniusReciprocity B (multiBlockNimVec N M)`, and all 15 BNS
`C*`-weak-Hopf axioms. Source: Böhm--Nill--Szlachányi Defs. 2.1, 3.1; GLM23, Sections 3 and 5. -/
theorem exists_weightedBNSWeakHopf_of_whitened_actionLMatrixGaugeEquiv
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDistinct₀ : BlocksNotGaugePhaseEquiv O₀) (hDistinct₁ : BlocksNotGaugePhaseEquiv O₁)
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
    (hO₀_col : ∀ a i j, ∑ k, (O₀ a (k, i))ᴴ * O₀ a (k, j) = if i = j then 1 else 0)
    (hO₁_col : ∀ a i j, ∑ k, (O₁ a (k, i))ᴴ * O₁ a (k, j) = if i = j then 1 else 0)
    (hGram₀ : IsBlockScalarPhysicalGram A₀ γ₀)
    (hGram₁ : IsBlockScalarPhysicalGram A₁ γ₁)
    (hWF'_unit_eq : ∀ (μ : Fin (N unit unit unit)) (p₀ : Fin (χ₀ unit * χ₀ unit))
      (q₀ : Fin (χ₀ unit)) (p₁ : Fin (χ₁ unit * χ₁ unit)) (q₁ : Fin (χ₁ unit)),
      orthonormalizeFusionWF hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀ unit unit unit μ p₀ q₀ =
        orthonormalizeFusionWF hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁ unit unit unit μ p₁ q₁)
    (hEq' : ActionLMatrixGaugeEquiv
      (orthonormalizeFusionWF hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀) VA₀ WA₀
      (orthonormalizeFusionWF hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁) VA₁ WA₁) :
    let VF₀' := orthonormalizeFusionVF hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀
    let WF₀' := orthonormalizeFusionWF hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀
    let VF₁' := orthonormalizeFusionVF hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁
    let WF₁' := orthonormalizeFusionWF hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁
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
      (hL' : ∀ a b x y,
        actionLMatrix WF₀' VA₀' WA₀' a b x y = actionLMatrix WF₁' VA₁' WA₁' a b x y)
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
          VF₀ := VF₀', WF₀ := WF₀', VF₁ := VF₁', WF₁ := WF₁',
          VA₀ := VA₀', WA₀ := WA₀', VA₁ := VA₁', WA₁ := WA₁',
          hF₀ := (orthonormalizeFusion hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀).1,
          hF₁ := (orthonormalizeFusion hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁).1,
          hA₀ := hA₀', hA₁ := hA₁', hL := hL', dual, unit,
          hχ₀_unit, hχ₁_unit, hO₀_unit, hO₁_unit, hM_unit,
          hVA₀_unit := hVA₀'_unit, hWA₀_unit := hWA₀'_unit,
          hVA₁_unit := hVA₁'_unit, hWA₁_unit := hWA₁'_unit,
          hDistinct := blocksNotGaugePhaseEquiv_jointMixedMPO_of_left _ _ _ _ _ _
            hNorm₀ hDistinct₀ }
      (∀ a b c μ, VF₀' a b c μ = (WF₀' a b c μ)ᴴ) ∧
      (∀ a b c μ, VF₁' a b c μ = (WF₁' a b c μ)ᴴ) ∧
      (∀ a x y μ, VA₀' a x y μ = (WA₀' a x y μ)ᴴ) ∧
      (∀ a x y μ, VA₁' a x y μ = (WA₁' a x y μ)ᴴ) ∧
      ∃ F : WeightedFrobeniusReciprocity B (multiBlockNimVec N M),
        let W := JointMixedFusionData.ofWeightedFrobeniusReciprocity F
        IsBNSWeakHopfData W.boundaryStar W.weakHopfRepresentation.pullThrough
          W.weakHopfRepresentation.integral := by
  have hO₀_row : ∀ a i j, ∑ k, O₀ a (i, k) * (O₀ a (j, k))ᴴ = if i = j then 1 else 0 :=
    fun a ↦ (rowUnitary_iff_colUnitary (O := O₀ a)).mpr (hO₀_col a)
  have hO₁_row : ∀ a i j, ∑ k, O₁ a (i, k) * (O₁ a (j, k))ᴴ = if i = j then 1 else 0 :=
    fun a ↦ (rowUnitary_iff_colUnitary (O := O₁ a)).mpr (hO₁_col a)
  have hk_e : ∀ a : Fin r, Fin (N a (dual a) unit) :=
    fun a ↦ ⟨0, by rw [hN.apply_unit]; simp⟩
  have hPer₀ : MPOTensor.IsPeriodicAdjointFamily O₀ dual :=
    (exists_unitaryBondGauge_of_fusionRing_unitary hN.dual_dual hNorm₀ hO₀_col
      hχ₀_unit hO₀_unit hF₀ hk_e).2
  have hPer₁ : MPOTensor.IsPeriodicAdjointFamily O₁ dual :=
    (exists_unitaryBondGauge_of_fusionRing_unitary hN.dual_dual hNorm₁ hO₁_col
      hχ₁_unit hO₁_unit hF₁ hk_e).2
  obtain ⟨hF₀', hIsoF₀'⟩ := orthonormalizeFusion hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀
  obtain ⟨hF₁', hIsoF₁'⟩ := orthonormalizeFusion hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁
  obtain ⟨VA₀', WA₀', VA₁', WA₁', hA₀', hA₁', hL', hVA₀'_unit, hWA₀'_unit, hVA₁'_unit, hWA₁'_unit,
      hIsoA₀', hIsoA₁', -, -, F, hBNS⟩ :=
    exists_weightedBNSWeakHopf_of_actionLMatrixGaugeEquiv hD₀ hD₁ hDim₀ hNorm₀ hNorm₁ hDistinct₀
      hM_pos hN hχ₀_unit hχ₁_unit hO₀_unit hO₁_unit hM_unit
      (orthonormalizeFusionVF hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀)
      (orthonormalizeFusionWF hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀)
      (orthonormalizeFusionVF hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁)
      (orthonormalizeFusionWF hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁)
      VA₀ WA₀ VA₁ WA₁ hVA₀_unit hWA₀_unit hVA₁_unit hWA₁_unit hWF'_unit_eq hF₀' hF₁' hA₀ hA₁
      hO₀_row hO₀_col hO₁_row hO₁_col hIsoF₀' hIsoF₁' hGram₀ hGram₁ hPer₀ hPer₁ hEq'
  exact ⟨VA₀', WA₀', VA₁', WA₁', hA₀', hA₁', hL', hVA₀'_unit, hWA₀'_unit, hVA₁'_unit, hWA₁'_unit,
    hIsoF₀', hIsoF₁', hIsoA₀', hIsoA₁', F, hBNS⟩

/-- **Non-isometric weighted `C*`-weak-Hopf realization from raw `ActionLMatrixGaugeEquiv` and
coboundary-aligned fusion Gram matrices.**
If raw non-isometric fusion and action maps satisfy `ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁
WA₁` and their fusion Gram matrices agree up to a positive scalar coboundary
`fusionGramMatrix WF₁ a b c = (κ a * κ b / κ c)^2 • fusionGramMatrix WF₀ a b c` (matching the unit
fusion scalar scaling `WF₁ unit unit unit = κ unit * WF₀ unit unit unit`), then Gram whitening
absorbs the coboundary into the action gauge and yields full weighted BNS `C*`-weak-Hopf data.
In particular `κ ≡ 1` covers equal fusion Gram matrices.
Source: Böhm--Nill--Szlachányi Defs. 2.1, 3.1; GLM23, Sections 3 and 5. -/
theorem exists_weightedBNSWeakHopf_of_nonisometric_fusion_and_action
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hDistinct₀ : BlocksNotGaugePhaseEquiv O₀) (hDistinct₁ : BlocksNotGaugePhaseEquiv O₁)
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
    (hO₀_col : ∀ a i j, ∑ k, (O₀ a (k, i))ᴴ * O₀ a (k, j) = if i = j then 1 else 0)
    (hO₁_col : ∀ a i j, ∑ k, (O₁ a (k, i))ᴴ * O₁ a (k, j) = if i = j then 1 else 0)
    (hGram₀ : IsBlockScalarPhysicalGram A₀ γ₀)
    (hGram₁ : IsBlockScalarPhysicalGram A₁ γ₁)
    (κ : Fin r → ℝ) (hκ : ∀ a, 0 < κ a)
    (hGramF : ∀ a b c,
      fusionGramMatrix WF₁ a b c =
        (((κ a * κ b / κ c) ^ 2 : ℝ) : ℂ) • fusionGramMatrix WF₀ a b c)
    (hWF_unit : ∀ (μ : Fin (N unit unit unit)) (p₀ : Fin (χ₀ unit * χ₀ unit))
      (q₀ : Fin (χ₀ unit)) (p₁ : Fin (χ₁ unit * χ₁ unit)) (q₁ : Fin (χ₁ unit)),
      WF₁ unit unit unit μ p₁ q₁ = (κ unit : ℂ) * WF₀ unit unit unit μ p₀ q₀)
    (hEq : ActionLMatrixGaugeEquiv WF₀ VA₀ WA₀ WF₁ VA₁ WA₁) :
    ∃ (VF₀' : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
      (WF₀' : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
      (VF₁' : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
      (WF₁' : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
      (VA₀' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
      (WA₀' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
      (VA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
      (WA₁' : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
      (hF₀' : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
        (fun q ↦ VF₀' a b q.1 q.2) (fun q ↦ WF₀' a b q.1 q.2))
      (hF₁' : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
        (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
        (fun q ↦ VF₁' a b q.1 q.2) (fun q ↦ WF₁' a b q.1 q.2))
      (hA₀' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
        (fun q ↦ VA₀' a x q.1 q.2) (fun q ↦ WA₀' a x q.1 q.2))
      (hA₁' : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
        (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
        (fun q ↦ VA₁' a x q.1 q.2) (fun q ↦ WA₁' a x q.1 q.2))
      (hL' : ∀ a b x y,
        actionLMatrix WF₀' VA₀' WA₀' a b x y = actionLMatrix WF₁' VA₁' WA₁' a b x y)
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
          VF₀ := VF₀', WF₀ := WF₀', VF₁ := VF₁', WF₁ := WF₁',
          VA₀ := VA₀', WA₀ := WA₀', VA₁ := VA₁', WA₁ := WA₁',
          hF₀ := hF₀', hF₁ := hF₁', hA₀ := hA₀', hA₁ := hA₁', hL := hL', dual, unit,
          hχ₀_unit, hχ₁_unit, hO₀_unit, hO₁_unit, hM_unit,
          hVA₀_unit := hVA₀'_unit, hWA₀_unit := hWA₀'_unit,
          hVA₁_unit := hVA₁'_unit, hWA₁_unit := hWA₁'_unit,
          hDistinct := blocksNotGaugePhaseEquiv_jointMixedMPO_of_left _ _ _ _ _ _
            hNorm₀ hDistinct₀ }
      (∀ a b c μ, VF₀' a b c μ = (WF₀' a b c μ)ᴴ) ∧
      (∀ a b c μ, VF₁' a b c μ = (WF₁' a b c μ)ᴴ) ∧
      (∀ a x y μ, VA₀' a x y μ = (WA₀' a x y μ)ᴴ) ∧
      (∀ a x y μ, VA₁' a x y μ = (WA₁' a x y μ)ᴴ) ∧
      ∃ F : WeightedFrobeniusReciprocity B (multiBlockNimVec N M),
        let W := JointMixedFusionData.ofWeightedFrobeniusReciprocity F
        IsBNSWeakHopfData W.boundaryStar W.weakHopfRepresentation.pullThrough
          W.weakHopfRepresentation.integral := by
  obtain ⟨x₀, -, -⟩ := hM_pos unit
  have hd₀ : 0 < d₀ := hGram₀.alphabet_pos x₀ (hD₀ x₀)
  have hd₁ : 0 < d₁ := hGram₁.alphabet_pos x₀ (hD₁ x₀)
  let F₀ := fusionWhiteningGauge hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀
  let F₁ := fusionWhiteningGauge hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁
  let Fi₀ (a b c : Fin r) : Matrix (Fin (N a b c)) (Fin (N a b c)) ℂ := (F₀ a b c)⁻¹.val
  let Fi₁ (a b c : Fin r) : Matrix (Fin (N a b c)) (Fin (N a b c)) ℂ := (F₁ a b c)⁻¹.val
  have hS_scale (a b c : Fin r) :
      Fi₁ a b c = (((κ a * κ b / κ c)⁻¹ : ℝ) : ℂ) • Fi₀ a b c :=
    supportWhitening_smul_sq
      ((fusionGram_and_inversion_of_unitary hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀).1 a b c)
      ((fusionGram_and_inversion_of_unitary hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁).1 a b c)
      (div_pos (mul_pos (hκ a) (hκ b)) (hκ c)) (hGramF a b c)
  have hWF'_unit_eq : ∀ (μ : Fin (N unit unit unit)) (p₀ : Fin (χ₀ unit * χ₀ unit))
      (q₀ : Fin (χ₀ unit)) (p₁ : Fin (χ₁ unit * χ₁ unit)) (q₁ : Fin (χ₁ unit)),
      orthonormalizeFusionWF hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀ unit unit unit μ p₀ q₀ =
        orthonormalizeFusionWF hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁ unit unit unit μ p₁ q₁ := by
    intro μ p₀ q₀ p₁ q₁
    change (∑ ν, Fi₀ unit unit unit ν μ • WF₀ unit unit unit ν) p₀ q₀ =
      (∑ ν, Fi₁ unit unit unit ν μ • WF₁ unit unit unit ν) p₁ q₁
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have h1 := congrFun (congrFun (hS_scale unit unit unit) ν) μ
    have hk : κ unit * κ unit / κ unit = κ unit := mul_div_cancel_right₀ _ (hκ unit).ne'
    rw [hk, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv] at h1
    rw [h1, hWF_unit ν p₀ q₀ p₁ q₁]
    have hne : (κ unit : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hκ unit).ne'
    calc Fi₀ unit unit unit ν μ * WF₀ unit unit unit ν p₀ q₀
        = ((κ unit : ℂ)⁻¹ * (κ unit : ℂ)) *
            (Fi₀ unit unit unit ν μ * WF₀ unit unit unit ν p₀ q₀) := by
            rw [inv_mul_cancel₀ hne, one_mul]
      _ = ((κ unit : ℂ)⁻¹ * Fi₀ unit unit unit ν μ) *
            ((κ unit : ℂ) * WF₀ unit unit unit ν p₀ q₀) := by ring
  obtain ⟨G, hG⟩ := hEq
  let G' : ∀ a x y, GL (Fin (M a x y)) ℂ := fun a x y ↦
    Units.mk ((κ a : ℂ) • (G a x y).val) ((κ a : ℂ)⁻¹ • (G a x y)⁻¹.val)
      (by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hκ a).ne'), one_smul]
        exact (G a x y).mul_inv)
      (by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hκ a).ne'), one_smul]
        exact (G a x y).inv_mul)
  have hEq' : ActionLMatrixGaugeEquiv
      (orthonormalizeFusionWF hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀) VA₀ WA₀
      (orthonormalizeFusionWF hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁) VA₁ WA₁ := by
    refine ⟨G', fun a b c x y z i j k μ ↦ ?_⟩
    rw [orthonormalizeFusionWF, actionLMatrix_fusionRegauge]
    change ∑ ν, Fi₀ a b c ν μ * actionLMatrix WF₀ VA₀ WA₀ a b x y ⟨z, i, j⟩ ⟨c, k, ν⟩ = _
    simp_rw [hG a b c x y z i j k]
    have hF₀_eq (ν : Fin (N a b c)) : Fi₀ a b c ν μ =
        ((κ a : ℂ) * (κ b : ℂ) * (κ c : ℂ)⁻¹) * Fi₁ a b c ν μ := by
      have h1 := congrFun (congrFun (hS_scale a b c) ν) μ
      rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_div,
        Complex.ofReal_mul] at h1
      have hne : (κ a : ℂ) * (κ b : ℂ) / (κ c : ℂ) ≠ 0 :=
        div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hκ a).ne')
          (Complex.ofReal_ne_zero.mpr (hκ b).ne')) (Complex.ofReal_ne_zero.mpr (hκ c).ne')
      calc Fi₀ a b c ν μ
          = ((κ a : ℂ) * (κ b : ℂ) / (κ c : ℂ)) *
              (((κ a : ℂ) * (κ b : ℂ) / (κ c : ℂ))⁻¹ * Fi₀ a b c ν μ) := by
              rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        _ = ((κ a : ℂ) * (κ b : ℂ) * (κ c : ℂ)⁻¹) * Fi₁ a b c ν μ := by
              rw [← h1, div_eq_mul_inv]
    simp_rw [hF₀_eq, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [orthonormalizeFusionWF, actionLMatrix_fusionRegauge]
    change _ = _ * ∑ ν, Fi₁ a b c ν μ * actionLMatrix WF₁ VA₁ WA₁ a b x y ⟨z, i', j'⟩ ⟨c, k', ν⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    change ((κ a : ℂ) * (κ b : ℂ) * (κ c : ℂ)⁻¹ * Fi₁ a b c ν μ) *
        ((G a z y).val i i' * (G b x z).val j j' * (G c x y)⁻¹.val k' k *
          actionLMatrix WF₁ VA₁ WA₁ a b x y ⟨z, i', j'⟩ ⟨c, k', ν⟩) =
      (((κ a : ℂ) * (G a z y).val i i') * ((κ b : ℂ) * (G b x z).val j j') *
          ((κ c : ℂ)⁻¹ * (G c x y)⁻¹.val k' k)) *
        (Fi₁ a b c ν μ * actionLMatrix WF₁ VA₁ WA₁ a b x y ⟨z, i', j'⟩ ⟨c, k', ν⟩)
    ring
  obtain ⟨VA₀', WA₀', VA₁', WA₁', hA₀', hA₁', hL', hVA₀'_unit, hWA₀'_unit, hVA₁'_unit, hWA₁'_unit,
      hIsoF₀', hIsoF₁', hIsoA₀', hIsoA₁', F, hBNS⟩ :=
    exists_weightedBNSWeakHopf_of_whitened_actionLMatrixGaugeEquiv hd₀ hd₁ hD₀ hD₁ hDim₀ hDim₁
      hNorm₀ hNorm₁ hDistinct₀ hDistinct₁ hM_pos hN hχ₀_unit hχ₁_unit hO₀_unit hO₁_unit hM_unit
      VF₀ WF₀ VF₁ WF₁ VA₀ WA₀ VA₁ WA₁ hVA₀_unit hWA₀_unit hVA₁_unit hWA₁_unit hF₀ hF₁ hA₀ hA₁
      hO₀_col hO₁_col hGram₀ hGram₁ hWF'_unit_eq hEq'
  exact ⟨_, _, _, _, VA₀', WA₀', VA₁', WA₁',
    (orthonormalizeFusion hd₀ hDim₀ hNorm₀ hDistinct₀ hO₀_col hF₀).1,
    (orthonormalizeFusion hd₁ hDim₁ hNorm₁ hDistinct₁ hO₁_col hF₁).1,
    hA₀', hA₁', hL', hVA₀'_unit, hWA₀'_unit, hVA₁'_unit, hWA₁'_unit,
    hIsoF₀', hIsoF₁', hIsoA₀', hIsoA₁', F, hBNS⟩

end RawRealization

section FusionBaseRealization

variable {d₀ d₁ r s : ℕ} {D₀ D₁ : Fin s → ℕ}

/-- The fusion data with its analysis and synthesis maps replaced by another biorthogonal
decomposition. -/
def JointMixedFusionBase.replaceFusion
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁)
    (VF₀' : ∀ a b c, Fin (B.N a b c) → Matrix (Fin (B.χ₀ c)) (Fin (B.χ₀ a * B.χ₀ b)) ℂ)
    (WF₀' : ∀ a b c, Fin (B.N a b c) → Matrix (Fin (B.χ₀ a * B.χ₀ b)) (Fin (B.χ₀ c)) ℂ)
    (VF₁' : ∀ a b c, Fin (B.N a b c) → Matrix (Fin (B.χ₁ c)) (Fin (B.χ₁ a * B.χ₁ b)) ℂ)
    (WF₁' : ∀ a b c, Fin (B.N a b c) → Matrix (Fin (B.χ₁ a * B.χ₁ b)) (Fin (B.χ₁ c)) ℂ)
    (hF₀' : ∀ a b, IsBiorthogonalDecomposition (mulTensor (B.O₀ a) (B.O₀ b))
      (fun q : (c : Fin r) × Fin (B.N a b c) ↦ B.O₀ q.1)
      (fun q ↦ VF₀' a b q.1 q.2) (fun q ↦ WF₀' a b q.1 q.2))
    (hF₁' : ∀ a b, IsBiorthogonalDecomposition (mulTensor (B.O₁ a) (B.O₁ b))
      (fun q : (c : Fin r) × Fin (B.N a b c) ↦ B.O₁ q.1)
      (fun q ↦ VF₁' a b q.1 q.2) (fun q ↦ WF₁' a b q.1 q.2))
    (hL' : ∀ a b x y, actionLMatrix WF₀' B.VA₀ B.WA₀ a b x y =
      actionLMatrix WF₁' B.VA₁ B.WA₁ a b x y) :
    JointMixedFusionBase r s d₀ d₁ D₀ D₁ where
  A₀ := B.A₀; A₁ := B.A₁; hSpan₀ := B.hSpan₀; hSpan₁ := B.hSpan₁; hD₀ := B.hD₀; hD₁ := B.hD₁
  χ₀ := B.χ₀; χ₁ := B.χ₁; hDim₀ := B.hDim₀; O₀ := B.O₀; O₁ := B.O₁
  hNorm₀ := B.hNorm₀; hNorm₁ := B.hNorm₁; N := B.N; M := B.M; hM_pos := B.hM_pos
  VF₀ := VF₀'; WF₀ := WF₀'; VF₁ := VF₁'; WF₁ := WF₁'
  VA₀ := B.VA₀; WA₀ := B.WA₀; VA₁ := B.VA₁; WA₁ := B.WA₁
  hF₀ := hF₀'; hF₁ := hF₁'; hA₀ := B.hA₀; hA₁ := B.hA₁; hL := hL'
  dual := B.dual; unit := B.unit; hχ₀_unit := B.hχ₀_unit; hχ₁_unit := B.hχ₁_unit
  hO₀_unit := B.hO₀_unit; hO₁_unit := B.hO₁_unit; hM_unit := B.hM_unit
  hVA₀_unit := B.hVA₀_unit; hWA₀_unit := B.hWA₀_unit
  hVA₁_unit := B.hVA₁_unit; hWA₁_unit := B.hWA₁_unit; hDistinct := B.hDistinct

/-- **Automatic fusion-Gram matching and non-isometric fusion elimination on
`JointMixedFusionBase`.**
On any `B : JointMixedFusionBase` with column-unitary normal distinct MPOs, isometric action maps,
and `IsBlockScalarPhysicalGram`, `B.hL` automatically forces `fusionGramMatrix B.WF₀ =
fusionGramMatrix B.WF₁`, so Gram-whitening both fusion maps leaves `B.VA₀, B.WA₀, B.VA₁, B.WA₁`,
`B.hL`, and `weightedJointMixedMPO` verbatim unchanged while deriving `WeightedFrobeniusReciprocity`
and all 15 Böhm--Nill--Szlachányi `C*`-weak-Hopf axioms without `hIsoF₀`, `hIsoF₁`, `hO_row`, or
`IsPeriodicAdjointFamily`. Source: Böhm--Nill--Szlachányi Defs. 2.1, 3.1; GLM23, Section 5. -/
theorem exists_weightedBNSWeakHopf_of_nonisometric_fusion
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {γ₀ γ₁ : Fin s → ℝ}
    (hDim₁ : ∀ a, 0 < B.χ₁ a)
    (hDistinct₀ : BlocksNotGaugePhaseEquiv B.O₀) (hDistinct₁ : BlocksNotGaugePhaseEquiv B.O₁)
    (hN : MPOTensor.IsFusionRing B.N B.unit B.dual)
    (hO₀_col : ∀ a i j, ∑ k, (B.O₀ a (k, i))ᴴ * B.O₀ a (k, j) = if i = j then 1 else 0)
    (hO₁_col : ∀ a i j, ∑ k, (B.O₁ a (k, i))ᴴ * B.O₁ a (k, j) = if i = j then 1 else 0)
    (hIsoA₀ : ∀ a x y μ, B.VA₀ a x y μ = (B.WA₀ a x y μ)ᴴ)
    (hIsoA₁ : ∀ a x y μ, B.VA₁ a x y μ = (B.WA₁ a x y μ)ᴴ)
    (hGram₀ : IsBlockScalarPhysicalGram B.A₀ γ₀)
    (hGram₁ : IsBlockScalarPhysicalGram B.A₁ γ₁) :
    ∃ (VF₀' : ∀ a b c, Fin (B.N a b c) → Matrix (Fin (B.χ₀ c)) (Fin (B.χ₀ a * B.χ₀ b)) ℂ)
      (WF₀' : ∀ a b c, Fin (B.N a b c) → Matrix (Fin (B.χ₀ a * B.χ₀ b)) (Fin (B.χ₀ c)) ℂ)
      (VF₁' : ∀ a b c, Fin (B.N a b c) → Matrix (Fin (B.χ₁ c)) (Fin (B.χ₁ a * B.χ₁ b)) ℂ)
      (WF₁' : ∀ a b c, Fin (B.N a b c) → Matrix (Fin (B.χ₁ a * B.χ₁ b)) (Fin (B.χ₁ c)) ℂ)
      (hF₀' : ∀ a b, IsBiorthogonalDecomposition (mulTensor (B.O₀ a) (B.O₀ b))
        (fun q : (c : Fin r) × Fin (B.N a b c) ↦ B.O₀ q.1)
        (fun q ↦ VF₀' a b q.1 q.2) (fun q ↦ WF₀' a b q.1 q.2))
      (hF₁' : ∀ a b, IsBiorthogonalDecomposition (mulTensor (B.O₁ a) (B.O₁ b))
        (fun q : (c : Fin r) × Fin (B.N a b c) ↦ B.O₁ q.1)
        (fun q ↦ VF₁' a b q.1 q.2) (fun q ↦ WF₁' a b q.1 q.2))
      (hL' : ∀ a b x y, actionLMatrix WF₀' B.VA₀ B.WA₀ a b x y =
        actionLMatrix WF₁' B.VA₁ B.WA₁ a b x y),
      let B' := B.replaceFusion VF₀' WF₀' VF₁' WF₁' hF₀' hF₁' hL'
      (∀ w, weightedJointMixedMPO B' w = weightedJointMixedMPO B w) ∧
      (∀ a b c μ, VF₀' a b c μ = (WF₀' a b c μ)ᴴ) ∧
      (∀ a b c μ, VF₁' a b c μ = (WF₁' a b c μ)ᴴ) ∧
      ∃ F : WeightedFrobeniusReciprocity B' (multiBlockNimVec B.N B.M),
        let W := JointMixedFusionData.ofWeightedFrobeniusReciprocity F
        IsBNSWeakHopfData W.boundaryStar W.weakHopfRepresentation.pullThrough
          W.weakHopfRepresentation.integral := by
  obtain ⟨x₀, -, -⟩ := B.hM_pos B.unit
  have hd₀ : 0 < d₀ := hGram₀.alphabet_pos x₀ (B.hD₀ x₀)
  have hd₁ : 0 < d₁ := hGram₁.alphabet_pos x₀ (B.hD₁ x₀)
  have hO₀_row : ∀ a i j, ∑ k, B.O₀ a (i, k) * (B.O₀ a (j, k))ᴴ = if i = j then 1 else 0 :=
    fun a ↦ (rowUnitary_iff_colUnitary (O := B.O₀ a)).mpr (hO₀_col a)
  have hO₁_row : ∀ a i j, ∑ k, B.O₁ a (i, k) * (B.O₁ a (j, k))ᴴ = if i = j then 1 else 0 :=
    fun a ↦ (rowUnitary_iff_colUnitary (O := B.O₁ a)).mpr (hO₁_col a)
  have hk_e : ∀ a : Fin r, Fin (B.N a (B.dual a) B.unit) :=
    fun a ↦ ⟨0, by rw [hN.apply_unit]; simp⟩
  have hPer₀ : MPOTensor.IsPeriodicAdjointFamily B.O₀ B.dual :=
    (exists_unitaryBondGauge_of_fusionRing_unitary hN.dual_dual B.hNorm₀ hO₀_col
      B.hχ₀_unit B.hO₀_unit B.hF₀ hk_e).2
  have hPer₁ : MPOTensor.IsPeriodicAdjointFamily B.O₁ B.dual :=
    (exists_unitaryBondGauge_of_fusionRing_unitary hN.dual_dual B.hNorm₁ hO₁_col
      B.hχ₁_unit B.hO₁_unit B.hF₁ hk_e).2
  have hGramEq (a b c : Fin r) : fusionGramMatrix B.WF₀ a b c = fusionGramMatrix B.WF₁ a b c := by
    obtain ⟨x, y, hMxy⟩ := B.hM_pos c
    ext μ₁ μ₂
    rw [fusionGramMatrix_eq_actionLMatrix_gram hd₀ B.hDim₀ B.hD₀ B.hNorm₀ hDistinct₀ hO₀_col
        hGram₀ B.hF₀ B.hA₀ hIsoA₀ a b c x y ⟨0, hMxy⟩ μ₁ μ₂,
      fusionGramMatrix_eq_actionLMatrix_gram hd₁ hDim₁ B.hD₁ B.hNorm₁ hDistinct₁ hO₁_col
        hGram₁ B.hF₁ B.hA₁ hIsoA₁ a b c x y ⟨0, hMxy⟩ μ₁ μ₂,
      B.hL a b x y]
  let F₀ := fusionWhiteningGauge hd₀ B.hDim₀ B.hNorm₀ hDistinct₀ hO₀_col B.hF₀
  let F₁ := fusionWhiteningGauge hd₁ hDim₁ B.hNorm₁ hDistinct₁ hO₁_col B.hF₁
  let Fi₀ (a b c : Fin r) : Matrix (Fin (B.N a b c)) (Fin (B.N a b c)) ℂ := (F₀ a b c)⁻¹.val
  let Fi₁ (a b c : Fin r) : Matrix (Fin (B.N a b c)) (Fin (B.N a b c)) ℂ := (F₁ a b c)⁻¹.val
  have hF_inv_eq (a b c : Fin r) : Fi₁ a b c = Fi₀ a b c := by
    have h1 : Fi₁ a b c = (((1 : ℝ)⁻¹ : ℝ) : ℂ) • Fi₀ a b c :=
      supportWhitening_smul_sq
        ((fusionGram_and_inversion_of_unitary hd₀ B.hDim₀ B.hNorm₀ hDistinct₀ hO₀_col B.hF₀).1
          a b c)
        ((fusionGram_and_inversion_of_unitary hd₁ hDim₁ B.hNorm₁ hDistinct₁ hO₁_col B.hF₁).1
          a b c)
        one_pos (by simp [hGramEq a b c])
    simpa only [inv_one, Complex.ofReal_one, one_smul] using h1
  obtain ⟨hF₀', hIsoF₀'⟩ := orthonormalizeFusion hd₀ B.hDim₀ B.hNorm₀ hDistinct₀ hO₀_col B.hF₀
  obtain ⟨hF₁', hIsoF₁'⟩ := orthonormalizeFusion hd₁ hDim₁ B.hNorm₁ hDistinct₁ hO₁_col B.hF₁
  have hL' : ∀ a b x y,
      actionLMatrix (orthonormalizeFusionWF hd₀ B.hDim₀ B.hNorm₀ hDistinct₀ hO₀_col B.hF₀)
        B.VA₀ B.WA₀ a b x y =
      actionLMatrix (orthonormalizeFusionWF hd₁ hDim₁ B.hNorm₁ hDistinct₁ hO₁_col B.hF₁)
        B.VA₁ B.WA₁ a b x y := by
    intro a b x y; ext ⟨z, i, j⟩ ⟨c, k, μ⟩
    rw [orthonormalizeFusionWF, actionLMatrix_fusionRegauge, orthonormalizeFusionWF,
      actionLMatrix_fusionRegauge]
    change ∑ ν, Fi₀ a b c ν μ * actionLMatrix B.WF₀ B.VA₀ B.WA₀ a b x y ⟨z, i, j⟩ ⟨c, k, ν⟩ =
      ∑ ν, Fi₁ a b c ν μ * actionLMatrix B.WF₁ B.VA₁ B.WA₁ a b x y ⟨z, i, j⟩ ⟨c, k, ν⟩
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [hF_inv_eq a b c, B.hL a b x y]
  let B' := B.replaceFusion
    (orthonormalizeFusionVF hd₀ B.hDim₀ B.hNorm₀ hDistinct₀ hO₀_col B.hF₀)
    (orthonormalizeFusionWF hd₀ B.hDim₀ B.hNorm₀ hDistinct₀ hO₀_col B.hF₀)
    (orthonormalizeFusionVF hd₁ hDim₁ B.hNorm₁ hDistinct₁ hO₁_col B.hF₁)
    (orthonormalizeFusionWF hd₁ hDim₁ B.hNorm₁ hDistinct₁ hO₁_col B.hF₁)
    hF₀' hF₁' hL'
  refine ⟨_, _, _, _, hF₀', hF₁', hL', fun _ ↦ rfl, hIsoF₀', hIsoF₁',
    WeightedFrobeniusReciprocity.ofFusionRingPeriodicAdjoint B' hN hO₀_row hO₀_col hO₁_row hO₁_col
      hIsoF₀' hIsoF₁' hIsoA₀ hIsoA₁ hGram₀ hGram₁ hPer₀ hPer₁,
    isBNSWeakHopfData_ofFusionRingPeriodicAdjoint B' hN hO₀_row hO₀_col hO₁_row hO₁_col
      hIsoF₀' hIsoF₁' hIsoA₀ hIsoA₁ hGram₀ hGram₁ hPer₀ hPer₁⟩

end FusionBaseRealization

end MPSTensor.MPOSymmetry
