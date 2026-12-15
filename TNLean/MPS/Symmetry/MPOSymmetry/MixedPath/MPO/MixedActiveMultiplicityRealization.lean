/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Boundary.PreBialgebraDualWordSpan
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedActiveMultiBlockRealization

/-!
# Arbitrary-multiplicity active weak-Hopf realization from fusion data

Generalizes `MixedActiveMultiBlockRealization` from uniform multiplicity one (`m = 1`) to
arbitrary positive dependent action multiplicities `m : Fin r → ℕ` (`∀ a, 0 < m a`, `m unit = 1`)
and arbitrary block counts `r ≥ 1`, with zero one-site simultaneous spanning or slice-span
hypotheses:

1. **Bundled arbitrary-multiplicity data:** `MixedActiveMultiplicityFusionData` carries dependent
   action multiplicities `m : Fin r → ℕ`, exact endpoint fusion and action decompositions with
   equal raw `actionLMatrix`, dual-endpoint gauge data `DualEndpointGaugeData`, compressed endpoint
   normality, a unit block (`χ₀ unit = χ₁ unit = m unit = 1`), and pairwise gauge-phase separation.
2. **Constructive unit-channel L-matrix constructor:** `ofFusionLMatrix` derives
   `DualEndpointGaugeData` automatically for arbitrary multiplicities `m a ≥ 1` via
   `dualEndpointGaugeData_of_actionLMatrix` from scalar physical Gram matrices,
   proportional-to-adjoint action maps, unit-channel fusion caps, and equal `actionLMatrix`,
   and derives pairwise mixed separation from the left endpoint alone.
3. **Unblocked weak-Hopf realization and completed parent path:** `weakHopfRepresentation` builds
   an unblocked length-1 `WeakHopfRepresentation` on `Fin ((D₀ + D₁) * (D₀ + D₁))` whose operator
   tensor equals `mixedEndpointMPO` of `(blockSum O₀, blockSum O₁)` with
   `blockSumMultiplicityAnalysis` / `blockSumMultiplicitySynthesis`, discharging equality with
   `arbitraryPhysicalMixedInteraction`, continuity, positive semidefiniteness, periodic
   commutation (total and per-label `a : Fin r`), and the uniform `[0, 1]` spectral gap.

**Scope restriction (scalar Gram / dual-gauge alignment and unit-block integral):**
deriving cross-sector slice adjoints without changing virtual coordinates still uses the scalar
physical Gram condition (refuted without it in `ActiveMixedWeakHopfObstruction`), and for `m a > 1`
`ofFusionLMatrix` uses proportional-to-adjoint action maps and unit-channel fusion-cap
compatibility; the `m = 1` multiplicity restriction is eliminated here. Documented in
`docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5, `REsubmission.tex`, lines
  1584--1692; Appendix B, lines 2463--2466.
* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1606.00608, lines 317--345.
* Molnár et al., arXiv:2204.05940v1, Section 4, Proposition 5.4, and Section 6.
-/

open scoped Matrix BigOperators ComplexOrder

open ManyBody
open MPOTensor (PreBialgebraBoundaryStar PreBialgebraDual CompleteZipperFusionFamily
  physicalAdjointTensor)
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

noncomputable section

namespace MPSTensor.MPOSymmetry

/-- Bundled arbitrary-multiplicity (`m : Fin r → ℕ`, `∀ a, 0 < m a`, `m unit = 1`) endpoint
fusion, exact action, equal raw action L-matrix, dual-endpoint gauge, unit-block, compressed
endpoint normality, and pairwise gauge-phase separation data for constructing an unblocked
active-space weak-Hopf realization for arbitrary `r ≥ 1`, with zero one-site simultaneous
spanning or `m = 1` restrictions.

Source: arXiv:2203.12563v3, Section 5 (`REsubmission.tex`, lines 1584--1692) and Appendix B
(lines 2463--2466); `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`. -/
structure MixedActiveMultiplicityFusionData (r d₀ d₁ D₀ D₁ : ℕ) [NeZero D₀] [NeZero D₁] where
  A₀ : MPSTensor d₀ D₀
  A₁ : MPSTensor d₁ D₁
  hInj₀ : Kraus.IsInjective A₀
  hInj₁ : Kraus.IsInjective A₁
  χ₀ : Fin r → ℕ
  χ₁ : Fin r → ℕ
  hDim₀ : ∀ a, 0 < χ₀ a
  hDim₁ : ∀ a, 0 < χ₁ a
  O₀ : ∀ a, MPOTensor d₀ (χ₀ a)
  O₁ : ∀ a, MPOTensor d₁ (χ₁ a)
  hNormPol₀ : ∀ a, Kraus.IsNormal (polarSupportMPO A₀ (O₀ a))
  hNormPol₁ : ∀ a, Kraus.IsNormal (polarSupportMPO A₁ (O₁ a))
  N : Fin r → Fin r → Fin r → ℕ
  m : Fin r → ℕ
  hm : ∀ a, 0 < m a
  VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ
  WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ
  VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ
  WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ
  VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ
  WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ
  VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ
  WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ
  hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
    (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
    (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2)
  hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
    (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
    (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2)
  hA₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) A₀)
    (fun _ : Fin (m a) ↦ A₀) (VA₀ a) (WA₀ a)
  hA₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) A₁)
    (fun _ : Fin (m a) ↦ A₁) (VA₁ a) (WA₁ a)
  hL : ∀ a b,
    MPOTensor.actionLMatrix WF₀ (fun a (_ _ : Fin 1) ↦ VA₀ a) (fun a _ _ ↦ WA₀ a) a b 0 0 =
    MPOTensor.actionLMatrix WF₁ (fun a (_ _ : Fin 1) ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) a b 0 0
  dual : Fin r → Fin r
  dualGauge : ∀ a : Fin r,
    DualEndpointGaugeData (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
      (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))
  unit : Fin r
  hχ₀_unit : χ₀ unit = 1
  hχ₁_unit : χ₁ unit = 1
  hm_unit : m unit = 1
  hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0
  hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0
  hVA₀_unit : ∀ (μ : Fin (m unit)) (r' k : Fin D₀) (α : Fin (χ₀ unit)),
    VA₀ unit μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0
  hWA₀_unit : ∀ (μ : Fin (m unit)) (α : Fin (χ₀ unit)) (k r' : Fin D₀),
    WA₀ unit μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0
  hVA₁_unit : ∀ (μ : Fin (m unit)) (r' k : Fin D₁) (α : Fin (χ₁ unit)),
    VA₁ unit μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0
  hWA₁_unit : ∀ (μ : Fin (m unit)) (α : Fin (χ₁ unit)) (k r' : Fin D₁),
    WA₁ unit μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0
  hDistinct : MPSTensor.BlocksNotGaugePhaseEquiv
    (fun a ↦ mixedEndpointMPO (polarSupportMPO A₀ (O₀ a)) (polarSupportMPO A₁ (O₁ a))
      (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a))

namespace MixedActiveMultiplicityFusionData

variable {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]

/-- Construct `MixedActiveMultiplicityFusionData` assuming pairwise gauge-phase
inequivalence only on the compressed left endpoint operators. -/
def ofLeftEndpointDistinct
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (χ₀ χ₁ : Fin r → ℕ) (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (hNormPol₀ : ∀ a, Kraus.IsNormal (polarSupportMPO A₀ (O₀ a)))
    (hNormPol₁ : ∀ a, Kraus.IsNormal (polarSupportMPO A₁ (O₁ a)))
    (N : Fin r → Fin r → Fin r → ℕ) (m : Fin r → ℕ) (hm : ∀ a, 0 < m a)
    (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) A₀)
      (fun _ : Fin (m a) ↦ A₀) (VA₀ a) (WA₀ a))
    (hA₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) A₁)
      (fun _ : Fin (m a) ↦ A₁) (VA₁ a) (WA₁ a))
    (hL : ∀ a b,
      MPOTensor.actionLMatrix WF₀ (fun a (_ _ : Fin 1) ↦ VA₀ a)
          (fun a _ _ ↦ WA₀ a) a b 0 0 =
        MPOTensor.actionLMatrix WF₁ (fun a (_ _ : Fin 1) ↦ VA₁ a)
          (fun a _ _ ↦ WA₁ a) a b 0 0)
    (dual : Fin r → Fin r)
    (dualGauge : ∀ a : Fin r,
      DualEndpointGaugeData (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
        (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
        (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a)))
    (unit : Fin r) (hχ₀_unit : χ₀ unit = 1) (hχ₁_unit : χ₁ unit = 1) (hm_unit : m unit = 1)
    (hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0)
    (hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0)
    (hVA₀_unit : ∀ (μ : Fin (m unit)) (r' k : Fin D₀) (α : Fin (χ₀ unit)),
      VA₀ unit μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₀_unit : ∀ (μ : Fin (m unit)) (α : Fin (χ₀ unit)) (k r' : Fin D₀),
      WA₀ unit μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hVA₁_unit : ∀ (μ : Fin (m unit)) (r' k : Fin D₁) (α : Fin (χ₁ unit)),
      VA₁ unit μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₁_unit : ∀ (μ : Fin (m unit)) (α : Fin (χ₁ unit)) (k r' : Fin D₁),
      WA₁ unit μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hDistinct₀ : MPSTensor.BlocksNotGaugePhaseEquiv (fun a ↦ polarSupportMPO A₀ (O₀ a))) :
    MixedActiveMultiplicityFusionData r d₀ d₁ D₀ D₁ :=
  ⟨A₀, A₁, hInj₀, hInj₁, χ₀, χ₁, hDim₀, hDim₁, O₀, O₁, hNormPol₀, hNormPol₁, N, m, hm,
    VF₀, WF₀, VF₁, WF₁, VA₀, WA₀, VA₁, WA₁, hF₀, hF₁, hA₀, hA₁, hL, dual, dualGauge,
    unit, hχ₀_unit, hχ₁_unit, hm_unit, hO₀_unit, hO₁_unit,
    hVA₀_unit, hWA₀_unit, hVA₁_unit, hWA₁_unit,
    blocksNotGaugePhaseEquiv_mixedEndpointMPO_of_left
      (fun a ↦ polarSupportMPO A₀ (O₀ a)) (fun a ↦ polarSupportMPO A₁ (O₁ a))
      VA₀ VA₁ WA₀ WA₁ hNormPol₀ hNormPol₁ hDistinct₀⟩

/-- **Constructive arbitrary-multiplicity constructor from unit-channel `actionLMatrix` alignment.**
Derives `DualEndpointGaugeData` automatically for arbitrary `m : Fin r → ℕ` (`∀ a, 0 < m a`,
`m unit = 1`) via `dualEndpointGaugeData_of_actionLMatrix` from scalar physical Gram matrices,
endpoint bond similarities, proportional-to-adjoint action maps, unit-channel fusion caps, and
equal raw `actionLMatrix`, together with left-endpoint pairwise gauge-phase separation.
Source: GLM23, arXiv:2203.12563v3, Section 5 (`REsubmission.tex`, lines 1584--1692) and
`eq:F_symbol2` / `1Fsymbol` (lines 517--552). -/
def ofFusionLMatrix
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (lam₀ lam₁ : ℂ) (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (χ₀ χ₁ : Fin r → ℕ) (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (hNormPol₀ : ∀ a, Kraus.IsNormal (polarSupportMPO A₀ (O₀ a)))
    (hNormPol₁ : ∀ a, Kraus.IsNormal (polarSupportMPO A₁ (O₁ a)))
    (N : Fin r → Fin r → Fin r → ℕ) (m : Fin r → ℕ) (hm : ∀ a, 0 < m a)
    (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a, Fin (m a) → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin (m a) → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VA₁ : ∀ a, Fin (m a) → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin (m a) → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) A₀)
      (fun _ : Fin (m a) ↦ A₀) (VA₀ a) (WA₀ a))
    (hA₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) A₁)
      (fun _ : Fin (m a) ↦ A₁) (VA₁ a) (WA₁ a))
    (hL : ∀ a b,
      MPOTensor.actionLMatrix WF₀ (fun a (_ _ : Fin 1) ↦ VA₀ a)
          (fun a _ _ ↦ WA₀ a) a b 0 0 =
        MPOTensor.actionLMatrix WF₁ (fun a (_ _ : Fin 1) ↦ VA₁ a)
          (fun a _ _ ↦ WA₁ a) a b 0 0)
    (dual : Fin r → Fin r)
    (unit : Fin r) (hχ₀_unit : χ₀ unit = 1) (hχ₁_unit : χ₁ unit = 1) (hm_unit : m unit = 1)
    (k_e : ∀ a, Fin (N a (dual a) unit))
    (G₀ : ∀ a, Matrix (Fin (χ₀ a)) (Fin (χ₀ (dual a))) ℂ)
    (H₀ : ∀ a, Matrix (Fin (χ₀ (dual a))) (Fin (χ₀ a)) ℂ)
    (G₁ : ∀ a, Matrix (Fin (χ₁ a)) (Fin (χ₁ (dual a))) ℂ)
    (H₁ : ∀ a, Matrix (Fin (χ₁ (dual a))) (Fin (χ₁ a)) ℂ)
    (hGH₀ : ∀ a, G₀ a * H₀ a = 1) (hHG₀ : ∀ a, H₀ a * G₀ a = 1)
    (hGH₁ : ∀ a, G₁ a * H₁ a = 1) (hHG₁ : ∀ a, H₁ a * G₁ a = 1)
    (hT₀ : ∀ a i j, physicalAdjointTensor (O₀ a) (i, j) = G₀ a * O₀ (dual a) (i, j) * H₀ a)
    (hT₁ : ∀ a i j, physicalAdjointTensor (O₁ a) (i, j) = G₁ a * O₁ (dual a) (i, j) * H₁ a)
    {ρ₀ κ₀ ρ₁ κ₁ : Fin r → ℂ}
    (hρ₀ : ∀ a, ρ₀ a ≠ 0) (hκ₀ : ∀ a, κ₀ a ≠ 0)
    (hρ₁ : ∀ a, ρ₁ a ≠ 0) (hκ₁ : ∀ a, κ₁ a ≠ 0)
    (hIso₀ : ∀ a μ r' β l,
      VA₀ a μ r' (finProdFinEquiv (β, l)) =
        ρ₀ a * star (WA₀ a μ (finProdFinEquiv (β, l)) r'))
    (hIso₁ : ∀ a μ r' β l,
      VA₁ a μ r' (finProdFinEquiv (β, l)) =
        ρ₁ a * star (WA₁ a μ (finProdFinEquiv (β, l)) r'))
    (hCap₀ : ∀ a (β : Fin (χ₀ a)) (β' : Fin (χ₀ (dual a))) (u : Fin (χ₀ unit)),
      WF₀ a (dual a) unit (k_e a) (finProdFinEquiv (β, β')) u = κ₀ a * H₀ a β' β)
    (hCap₁ : ∀ a (β : Fin (χ₁ a)) (β' : Fin (χ₁ (dual a))) (u : Fin (χ₁ unit)),
      WF₁ a (dual a) unit (k_e a) (finProdFinEquiv (β, β')) u = κ₁ a * H₁ a β' β)
    (hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0)
    (hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0)
    (hVA₀_unit : ∀ (μ : Fin (m unit)) (r' k : Fin D₀) (α : Fin (χ₀ unit)),
      VA₀ unit μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₀_unit : ∀ (μ : Fin (m unit)) (α : Fin (χ₀ unit)) (k r' : Fin D₀),
      WA₀ unit μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hVA₁_unit : ∀ (μ : Fin (m unit)) (r' k : Fin D₁) (α : Fin (χ₁ unit)),
      VA₁ unit μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₁_unit : ∀ (μ : Fin (m unit)) (α : Fin (χ₁ unit)) (k r' : Fin D₁),
      WA₁ unit μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hDistinct₀ : MPSTensor.BlocksNotGaugePhaseEquiv (fun a ↦ polarSupportMPO A₀ (O₀ a))) :
    MixedActiveMultiplicityFusionData r d₀ d₁ D₀ D₁ :=
  let m_e : Fin (m unit) := ⟨0, hm unit⟩
  ofLeftEndpointDistinct A₀ A₁ hInj₀ hInj₁ χ₀ χ₁ hDim₀ hDim₁ O₀ O₁ hNormPol₀ hNormPol₁ N m hm
    VF₀ WF₀ VF₁ WF₁ VA₀ WA₀ VA₁ WA₁ hF₀ hF₁ hA₀ hA₁ hL dual
    (fun a ↦ dualEndpointGaugeData_of_actionLMatrix (NeZero.pos D₀) (NeZero.pos D₁)
      hlam₀ hlam₁ hGram₀ hGram₁ WF₀ WF₁ VA₀ WA₀ VA₁ WA₁ a (dual a) unit hχ₀_unit hχ₁_unit
      m_e (k_e a) (hA₀ a) (hA₀ (dual a)) (hA₁ a) (hA₁ (dual a))
      (hGH₀ a) (hHG₀ a) (hGH₁ a) (hHG₁ a) (hT₀ a) (hT₁ a)
      (hρ₀ a) (hκ₀ a) (hρ₁ a) (hκ₁ a) one_ne_zero
      (hIso₀ a) (hIso₁ a) (hWA₀_unit m_e) (hWA₁_unit m_e) (hCap₀ a) (hCap₁ a)
      (fun μ ν ↦ by
        simpa only [one_mul] using
          (congrFun (congrFun (hL a (dual a)) ⟨0, μ, ν⟩) ⟨unit, m_e, k_e a⟩).symm))
    unit hχ₀_unit hχ₁_unit hm_unit hO₀_unit hO₁_unit
    hVA₀_unit hWA₀_unit hVA₁_unit hWA₁_unit hDistinct₀

/-- Constructive multiplicity-one (`m = 1`) specialization deriving `DualEndpointGaugeData`
directly from scalar physical Gram matrices and periodic adjoint duality via
`dualEndpointGaugeData_of_scalarGram_multOne`, together with left-endpoint pairwise
gauge-phase separation.
Source: GLM23, arXiv:2203.12563v3, Section 5 (`REsubmission.tex`, lines 1584--1692) and
Appendix B (lines 2463--2466). -/
def ofScalarGramMultOne
    (A₀ : MPSTensor d₀ D₀) (A₁ : MPSTensor d₁ D₁)
    (hInj₀ : Kraus.IsInjective A₀) (hInj₁ : Kraus.IsInjective A₁)
    (lam₀ lam₁ : ℂ) (hlam₀ : lam₀ ≠ 0) (hlam₁ : lam₁ ≠ 0)
    (hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1)
    (hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1)
    (χ₀ χ₁ : Fin r → ℕ) (hDim₀ : ∀ a, 0 < χ₀ a) (hDim₁ : ∀ a, 0 < χ₁ a)
    (O₀ : ∀ a, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a, MPOTensor d₁ (χ₁ a))
    (hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)) (hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a))
    (hNormPol₀ : ∀ a, Kraus.IsNormal (polarSupportMPO A₀ (O₀ a)))
    (hNormPol₁ : ∀ a, Kraus.IsNormal (polarSupportMPO A₁ (O₁ a)))
    (N : Fin r → Fin r → Fin r → ℕ)
    (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a, Fin 1 → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ)
    (WA₀ : ∀ a, Fin 1 → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ)
    (VA₁ : ∀ a, Fin 1 → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ)
    (WA₁ : ∀ a, Fin 1 → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
      (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
      (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
      (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) A₀)
      (fun _ : Fin 1 ↦ A₀) (VA₀ a) (WA₀ a))
    (hA₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) A₁)
      (fun _ : Fin 1 ↦ A₁) (VA₁ a) (WA₁ a))
    (hL : ∀ a b,
      MPOTensor.actionLMatrix WF₀ (fun a (_ _ : Fin 1) ↦ VA₀ a)
          (fun a _ _ ↦ WA₀ a) a b 0 0 =
        MPOTensor.actionLMatrix WF₁ (fun a (_ _ : Fin 1) ↦ VA₁ a)
          (fun a _ _ ↦ WA₁ a) a b 0 0)
    (dual : Fin r → Fin r) (hdual : Function.Involutive dual)
    (hAdj₀ : MPOTensor.IsPeriodicAdjointFamily O₀ dual)
    (hAdj₁ : MPOTensor.IsPeriodicAdjointFamily O₁ dual)
    (unit : Fin r) (hχ₀_unit : χ₀ unit = 1) (hχ₁_unit : χ₁ unit = 1)
    (hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0)
    (hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0)
    (hVA₀_unit : ∀ (r' k : Fin D₀) (α : Fin (χ₀ unit)),
      VA₀ unit 0 r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₀_unit : ∀ (α : Fin (χ₀ unit)) (k r' : Fin D₀),
      WA₀ unit 0 (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hVA₁_unit : ∀ (r' k : Fin D₁) (α : Fin (χ₁ unit)),
      VA₁ unit 0 r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₁_unit : ∀ (α : Fin (χ₁ unit)) (k r' : Fin D₁),
      WA₁ unit 0 (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hDistinct₀ : MPSTensor.BlocksNotGaugePhaseEquiv (fun a ↦ polarSupportMPO A₀ (O₀ a))) :
    MixedActiveMultiplicityFusionData r d₀ d₁ D₀ D₁ :=
  ofLeftEndpointDistinct A₀ A₁ hInj₀ hInj₁ χ₀ χ₁ hDim₀ hDim₁ O₀ O₁
    hNormPol₀ hNormPol₁ N (fun _ ↦ 1) (fun _ ↦ Nat.one_pos)
    VF₀ WF₀ VF₁ WF₁ VA₀ WA₀ VA₁ WA₁ hF₀ hF₁ hA₀ hA₁ hL dual
    (fun a ↦
      let h0' := (hAdj₀.exists_boundaryGauge hdual hNorm₀ hDim₀ a).choose_spec.choose_spec
      let h1' := (hAdj₁.exists_boundaryGauge hdual hNorm₁ hDim₁ a).choose_spec.choose_spec
      dualEndpointGaugeData_of_scalarGram_multOne (NeZero.pos D₀) (NeZero.pos D₁) rfl rfl
        hlam₀ hlam₁ hGram₀ hGram₁ (hA₀ a) (hA₀ (dual a)) (hA₁ a) (hA₁ (dual a))
        h0'.2.1 h0'.1 h1'.2.1 h1'.1 h0'.2.2.1 h1'.2.2.1)
    unit hχ₀_unit hχ₁_unit rfl hO₀_unit hO₁_unit
    (fun μ ↦ Fin.eq_zero μ ▸ hVA₀_unit) (fun μ ↦ Fin.eq_zero μ ▸ hWA₀_unit)
    (fun μ ↦ Fin.eq_zero μ ▸ hVA₁_unit) (fun μ ↦ Fin.eq_zero μ ▸ hWA₁_unit)
    hDistinct₀

variable (D : MixedActiveMultiplicityFusionData r d₀ d₁ D₀ D₁)

/-- The active mixed operator tensor for label `a : Fin r`. -/
def activeMixedMPO (a : Fin r) : MPOTensor ((D₀ + D₁) * (D₀ + D₁)) (D.χ₀ a + D.χ₁ a) :=
  mixedEndpointMPO (polarSupportMPO D.A₀ (D.O₀ a)) (polarSupportMPO D.A₁ (D.O₁ a))
    (D.VA₀ a) (D.VA₁ a) (D.WA₀ a) (D.WA₁ a)

private theorem activeMixedMPO_fusion (a b : Fin r) :
    IsBiorthogonalDecomposition (MPOTensor.mulTensor (D.activeMixedMPO a) (D.activeMixedMPO b))
      (fun q : (c : Fin r) × Fin (D.N a b c) ↦ D.activeMixedMPO q.1)
      (fun q ↦ mixedEndpointMPOFusionAnalysis (D.VF₀ a b q.1 q.2) (D.VF₁ a b q.1 q.2))
      (fun q ↦ mixedEndpointMPOFusionSynthesis (D.WF₀ a b q.1 q.2) (D.WF₁ a b q.1 q.2)) :=
  isBiorthogonalDecomposition_mixedEndpointMPO
    (fun c ↦ polarSupportMPO D.A₀ (D.O₀ c)) (fun c ↦ polarSupportMPO D.A₁ (D.O₁ c))
    (polarPosTensor D.A₀) (polarPosTensor D.A₁)
    D.VF₀ D.WF₀ D.VA₀ D.WA₀ D.VF₁ D.WF₁ D.VA₁ D.WA₁
    (fun c c' ↦ (D.hF₀ c c').mulTensor_polarSupportMPO D.hInj₀ (D.hA₀ c'))
    (fun c ↦ isBiorthogonalDecomposition_polarSupportMPO (D.hA₀ c))
    (fun c c' ↦ (D.hF₁ c c').mulTensor_polarSupportMPO D.hInj₁ (D.hA₁ c'))
    (fun c ↦ isBiorthogonalDecomposition_polarSupportMPO (D.hA₁ c))
    (isInjective_polarPosTensor D.hInj₀) (isInjective_polarPosTensor D.hInj₁)
    (NeZero.pos D₀) (NeZero.pos D₁) a b (D.hL a b)

/-- Existence of a positive common simultaneous word-spanning length for `D.activeMixedMPO`. -/
theorem exists_positive_wordTupleSpanTop :
    ∃ L : ℕ, 0 < L ∧ MPSTensor.WordTupleSpanTop D.activeMixedMPO L :=
  exists_positive_wordTupleSpanTop_mixedEndpointMPO
    (fun a ↦ polarSupportMPO D.A₀ (D.O₀ a)) (fun a ↦ polarSupportMPO D.A₁ (D.O₁ a))
    D.VA₀ D.VA₁ D.WA₀ D.WA₁ (NeZero.pos D₀) (NeZero.pos D₁) D.hm D.hDim₀
    D.hNormPol₀ D.hNormPol₁ (fun a ↦ (D.hA₀ a).retract) (fun a ↦ (D.hA₁ a).retract)
    (fun a ↦ (D.hA₀ a).orthogonal) (fun a ↦ (D.hA₁ a).orthogonal) D.hDistinct

/-- Chosen positive simultaneous word-spanning length of `D.activeMixedMPO`. -/
def spanLength : ℕ := D.exists_positive_wordTupleSpanTop.choose

/-- Positivity of the chosen simultaneous word-spanning length `D.spanLength`. -/
theorem spanLength_pos : 0 < D.spanLength := D.exists_positive_wordTupleSpanTop.choose_spec.1

/-- Simultaneous full-matrix-algebra word span of `D.activeMixedMPO` at length `D.spanLength`. -/
theorem wordTupleSpanTop : MPSTensor.WordTupleSpanTop D.activeMixedMPO D.spanLength :=
  D.exists_positive_wordTupleSpanTop.choose_spec.2

/-- The length-`D.spanLength` blocked complete zipper fusion family of `D.activeMixedMPO`. -/
@[reducible] def blockedFusionFamily :
    CompleteZipperFusionFamily (Fin r) (Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :=
  CompleteZipperFusionFamily.ofWordSpan D.spanLength_pos
    (fun a ↦ Nat.add_pos_left (D.hDim₀ a) _)
    (fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (D.VF₀ a b c μ) (D.VF₁ a b c μ))
    (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (D.WF₀ a b c μ) (D.WF₁ a b c μ))
    D.activeMixedMPO_fusion D.wordTupleSpanTop

/-- The boundary counit witness supported on `D.unit` as the `2 × 2` all-ones matrix. -/
def counitWitness : D.blockedFusionFamily.BoundarySpace :=
  fun c ↦ if c = D.unit then Matrix.of (fun _ _ ↦ (1 : ℂ)) else 0

private theorem activeMixedMPO_unit_eq_finOne :
    D.activeMixedMPO D.unit =
      mixedEndpointMPO (polarSupportMPO D.A₀ (D.O₀ D.unit))
        (polarSupportMPO D.A₁ (D.O₁ D.unit))
        (D.VA₀ D.unit ∘ finCongr D.hm_unit.symm)
        (D.VA₁ D.unit ∘ finCongr D.hm_unit.symm)
        (D.WA₀ D.unit ∘ finCongr D.hm_unit.symm)
        (D.WA₁ D.unit ∘ finCongr D.hm_unit.symm) :=
  mixedEndpointMPO_eq_reindex_mult (finCongr D.hm_unit.symm) _ _ _ _ _ _

/-- Evaluation of the unit block on a length-`D.spanLength` word. -/
theorem activeMixedMPO_unit_blockOp_apply
    (u v : Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    (D.activeMixedMPO D.unit).blockOp D.spanLength (u, v) =
      if u = v ∧ IsMixedChainCompatible D₀ D₁ u then
        Matrix.single
          (unitSideBond (D.hDim₀ D.unit) (D.hDim₁ D.unit)
            (physLeftSide D₀ D₁ (u ⟨0, D.spanLength_pos⟩)))
          (unitSideBond (D.hDim₀ D.unit) (D.hDim₁ D.unit)
            (physRightSide D₀ D₁ (u ⟨D.spanLength - 1, Nat.sub_lt D.spanLength_pos Nat.one_pos⟩)))
          1
      else 0 := by
  rw [D.activeMixedMPO_unit_eq_finOne]
  exact mixedEndpointMPO_unitBlock_blockOp_apply D.hχ₀_unit D.hχ₁_unit
    (polarSupportMPO_identity D.hInj₀ D.hO₀_unit)
    (polarSupportMPO_identity D.hInj₁ D.hO₁_unit)
    (fun r' k α ↦ D.hVA₀_unit _ r' k α) (fun α k r' ↦ D.hWA₀_unit _ α k r')
    (fun r' k α ↦ D.hVA₁_unit _ r' k α) (fun α k r' ↦ D.hWA₁_unit _ α k r')
    D.spanLength_pos u v

/-- Evaluation of the trace pairing with `D.counitWitness` on a length-`D.spanLength` letter. -/
theorem counitWitness_wordLetter
    (u v : Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter u v) =
      if u = v ∧ IsMixedChainCompatible D₀ D₁ u then 1 else 0 := by
  rw [CompleteZipperFusionFamily.tracePairing_apply, Finset.sum_eq_single D.unit]
  · simp only [counitWitness, ↓reduceIte]
    change ((Matrix.of fun _ _ ↦ (1 : ℂ)) *
        (D.activeMixedMPO D.unit).blockOp D.spanLength (u, v)).trace = _
    rw [D.activeMixedMPO_unit_blockOp_apply]
    split_ifs <;> simp [Matrix.trace_mul_single]
  · intro c _ hcu; simp [counitWitness, hcu]
  · intro hu; exact (hu (Finset.mem_univ D.unit)).elim

/-- Generalized left word-counit contraction on `D.blockedFusionFamily`. -/
theorem counitWitness_word_left
    (u v : Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    (∑ w, D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter u w) •
        D.blockedFusionFamily.letter w v) =
      D.blockedFusionFamily.letter u v := by
  simp_rw [D.counitWitness_wordLetter]
  rw [Finset.sum_eq_single u]
  · by_cases hu : IsMixedChainCompatible D₀ D₁ u
    · simp [hu]
    · simp only [hu, and_false, ↓reduceIte, zero_smul]
      funext a
      exact (mixedEndpointMPO_blockOp_eq_zero_of_not_compatible_left _ _ _ _ _ _
        D.spanLength_pos hu).symm
  · intro w _ hwu; simp [Ne.symm hwu]
  · intro hu; exact (hu (Finset.mem_univ u)).elim

/-- Generalized right word-counit contraction on `D.blockedFusionFamily`. -/
theorem counitWitness_word_right
    (u v : Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    (∑ w, D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter w v) •
        D.blockedFusionFamily.letter u w) =
      D.blockedFusionFamily.letter u v := by
  simp_rw [D.counitWitness_wordLetter]
  rw [Finset.sum_eq_single v]
  · by_cases hv : IsMixedChainCompatible D₀ D₁ v
    · simp [hv]
    · simp only [hv, and_false, ↓reduceIte, zero_smul]
      funext a
      exact (mixedEndpointMPO_blockOp_eq_zero_of_not_compatible_right _ _ _ _ _ _
        D.spanLength_pos hv).symm
  · intro w _ hwv; simp [hwv]
  · intro hv; exact (hv (Finset.mem_univ v)).elim

/-- On unblocked length-1 letters, the counit trace pairing evaluates to `δ_{ik}`. -/
theorem counitWitness_singleLetter (i k : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    D.blockedFusionFamily.tracePairing D.counitWitness (fun c ↦ D.activeMixedMPO c (i, k)) =
      if i = k then 1 else 0 := by
  obtain ⟨⟨r', s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
  rw [CompleteZipperFusionFamily.tracePairing_apply, Finset.sum_eq_single D.unit]
  · simp only [counitWitness, ↓reduceIte]
    change ((Matrix.of fun _ _ ↦ (1 : ℂ)) *
        D.activeMixedMPO D.unit (mixedEndpointPhysicalEquiv D₀ D₁ (r', s), k)).trace = _
    rw [D.activeMixedMPO_unit_eq_finOne,
      mixedEndpointMPO_unitBlock_apply D.hχ₀_unit D.hχ₁_unit
        (polarSupportMPO_identity D.hInj₀ D.hO₀_unit)
        (polarSupportMPO_identity D.hInj₁ D.hO₁_unit)
        (fun r' k α ↦ D.hVA₀_unit _ r' k α) (fun α k r' ↦ D.hWA₀_unit _ α k r')
        (fun r' k α ↦ D.hVA₁_unit _ r' k α) (fun α k r' ↦ D.hWA₁_unit _ α k r') r' s k]
    split_ifs <;> simp [Matrix.trace_mul_single]
  · intro c _ hcu; simp [counitWitness, hcu]
  · intro hu; exact (hu (Finset.mem_univ D.unit)).elim

/-- Word-level row orthonormality of the unit block relative to the word counit. -/
theorem unitBlock_wordRowOrthonormal
    (u v : Fin D.spanLength → Fin ((D₀ + D₁) * (D₀ + D₁))) :
    (∑ w, D.blockedFusionFamily.tensor D.unit (u, w) *
        (D.blockedFusionFamily.tensor D.unit (v, w))ᴴ).trace =
      D.blockedFusionFamily.tracePairing D.counitWitness (D.blockedFusionFamily.letter u v) := by
  rw [D.counitWitness_wordLetter]
  change (∑ w, (D.activeMixedMPO D.unit).blockOp D.spanLength (u, w) *
      ((D.activeMixedMPO D.unit).blockOp D.spanLength (v, w))ᴴ).trace = _
  by_cases huv : u = v ∧ IsMixedChainCompatible D₀ D₁ u
  · obtain ⟨rfl, hu⟩ := huv
    simp only [hu, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single u]
    · rw [D.activeMixedMPO_unit_blockOp_apply]
      simp [hu, Matrix.conjTranspose_single, Matrix.single_mul_single_same, Matrix.trace]
    · intro w _ hwu; rw [D.activeMixedMPO_unit_blockOp_apply u w]; simp [Ne.symm hwu]
    · intro hm; exact (hm (Finset.mem_univ u)).elim
  · simp only [huv, ↓reduceIte]
    have hzero : (∑ w, (D.activeMixedMPO D.unit).blockOp D.spanLength (u, w) *
        ((D.activeMixedMPO D.unit).blockOp D.spanLength (v, w))ᴴ) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ by
        rw [D.activeMixedMPO_unit_blockOp_apply u w, D.activeMixedMPO_unit_blockOp_apply v w]
        by_cases h1 : u = w ∧ IsMixedChainCompatible D₀ D₁ u
        · have h2 : ¬ (v = w ∧ IsMixedChainCompatible D₀ D₁ v) := by
            rintro ⟨hvw, _⟩; exact huv ⟨h1.1.trans hvw.symm, h1.2⟩
          simp [h1, h2]
        · simp [h1]
    rw [hzero, Matrix.trace_zero]

/-- The boundary star involution on `D.blockedFusionFamily.WordBoundaryPreBialgebra`,
derived from `D.dualGauge` via `boundaryStarOfWordGauge`. -/
def boundaryStar :
    PreBialgebraBoundaryStar
      (D.blockedFusionFamily.WordBoundaryPreBialgebra
        (D.blockedFusionFamily.tracePairing D.counitWitness)
        D.counitWitness_word_left D.counitWitness_word_right) :=
  CompleteZipperFusionFamily.boundaryStarOfWordGauge D.spanLength_pos
    (fun a ↦ Nat.add_pos_left (D.hDim₀ a) _)
    (fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (D.VF₀ a b c μ) (D.VF₁ a b c μ))
    (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (D.WF₀ a b c μ) (D.WF₁ a b c μ))
    D.activeMixedMPO_fusion D.wordTupleSpanTop
    (D.blockedFusionFamily.tracePairing D.counitWitness)
    D.counitWitness_word_left D.counitWitness_word_right D.dual
    (fun a ↦ mixedEndpointBondGauge (D.dualGauge a).G₀ (D.dualGauge a).G₁ (D.dualGauge a).c)
    (fun a ↦ mixedEndpointBondGauge (D.dualGauge a).H₀ (D.dualGauge a).H₁ (D.dualGauge a).c⁻¹)
    (fun a ↦ by
      have h := mixedEndpointBondGauge_mul (D.dualGauge a).H₀ (D.dualGauge a).H₁
        (D.dualGauge a).G₀ (D.dualGauge a).G₁ (inv_ne_zero (D.dualGauge a).hc)
        (D.dualGauge a).hHG₀ (D.dualGauge a).hHG₁
      rw [inv_inv] at h; exact h)
    (fun a i k ↦
      physicalAdjointTensor_mixedEndpointMPO_of_gauge (D.dualGauge a).hc
        (fun u v ↦ by
          rw [polarSupportMPO, polarSupportMPO, MPOTensor.physicalAdjointTensor_changePhysicalBasis]
          exact MPOTensor.changePhysicalBasis_conj_bond _ _ _ (D.dualGauge a).hT₀ u v)
        (fun u v ↦ by
          rw [polarSupportMPO, polarSupportMPO, MPOTensor.physicalAdjointTensor_changePhysicalBasis]
          exact MPOTensor.changePhysicalBasis_conj_bond _ _ _ (D.dualGauge a).hT₁ u v)
        (D.dualGauge a).hW₀ (D.dualGauge a).hW₁ (D.dualGauge a).hV₀ (D.dualGauge a).hV₁
        (D.dualGauge a).hMN₀₁ (D.dualGauge a).hMN₁₀ i k)

/-- **Unblocked arbitrary-multiplicity active-space `WeakHopfRepresentation`.** Constructed
for every `r ≥ 1` and arbitrary positive dependent action multiplicities `m : Fin r → ℕ`
(`m unit = 1`) with zero one-site simultaneous spanning or `m = 1` hypotheses.
Source: arXiv:2203.12563v3, Section 5 and Appendix B; arXiv:2204.05940v1, Section 4. -/
def weakHopfRepresentation :
    MPOTensor.WeakHopfRepresentation (PreBialgebraDual D.boundaryStar)
      ((D₀ + D₁) * (D₀ + D₁)) ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a)) :=
  D.blockedFusionFamily.toWeakHopfRepresentationOfWordUnitBlock D.boundaryStar
    D.activeMixedMPO
    (CompleteZipperFusionFamily.ofWordSpan_comul_singleLetter D.spanLength_pos
      (fun a ↦ Nat.add_pos_left (D.hDim₀ a) _)
      (fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (D.VF₀ a b c μ) (D.VF₁ a b c μ))
      (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (D.WF₀ a b c μ) (D.WF₁ a b c μ))
      D.activeMixedMPO_fusion D.wordTupleSpanTop)
    D.counitWitness_singleLetter
    (mixedBlockSumEquiv D.χ₀ D.χ₁)
    (CompleteZipperFusionFamily.boundaryStarOfWordGauge_singleLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (CompleteZipperFusionFamily.boundaryStarOfWordGauge_wordLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    D.unit D.unitBlock_wordRowOrthonormal

/-- The operator tensor of `D.weakHopfRepresentation` equals the unblocked active
`mixedEndpointMPO` of the total block-sum endpoint operators with dependent-multiplicity
block-sum action maps. -/
theorem weakHopfRepresentation_tensor :
    D.weakHopfRepresentation.tensor =
      mixedEndpointMPO (polarSupportMPO D.A₀ (MPOTensor.blockSum D.O₀))
        (polarSupportMPO D.A₁ (MPOTensor.blockSum D.O₁))
        (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicityAnalysis D.VA₁)
        (blockSumMultiplicitySynthesis D.WA₀) (blockSumMultiplicitySynthesis D.WA₁) := by
  have hW : D.weakHopfRepresentation.tensor = fun ik ↦
      Matrix.reindex (mixedBlockSumEquiv D.χ₀ D.χ₁) (mixedBlockSumEquiv D.χ₀ D.χ₁)
        (Matrix.blockDiagonal' fun a ↦ D.activeMixedMPO a ik) :=
    D.blockedFusionFamily.toWeakHopfRepresentationOfWordUnitBlock_tensor D.boundaryStar
      D.activeMixedMPO _ D.counitWitness_singleLetter (mixedBlockSumEquiv D.χ₀ D.χ₁)
      _ _ D.unit D.unitBlock_wordRowOrthonormal
  rw [hW, polarSupportMPO_blockSum, polarSupportMPO_blockSum]
  exact reindex_blockDiagonal_mixedEndpointMPO_multiplicity
    (fun a ↦ polarSupportMPO D.A₀ (D.O₀ a)) (fun a ↦ polarSupportMPO D.A₁ (D.O₁ a))
    D.VA₀ D.VA₁ D.WA₀ D.WA₁

/-- Closing the enlarged total block-sum common MPO with `mixedBlockSelector D.χ₀ D.χ₁ a`
recovers the periodic enlarged common operator of individual label `a : Fin r`. -/
theorem mpoWithBoundary_total_mixedBlockSelector (a : Fin r) (N : ℕ) :
    MPOTensor.mpoWithBoundary
        (arbitraryPhysicalMixedMPO D.A₀ D.A₁ (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
          (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicityAnalysis D.VA₁)
          (blockSumMultiplicitySynthesis D.WA₀) (blockSumMultiplicitySynthesis D.WA₁))
        (mixedBlockSelector D.χ₀ D.χ₁ a) N =
      MPOTensor.mpo
        (arbitraryPhysicalMixedMPO D.A₀ D.A₁ (D.O₀ a) (D.O₁ a)
          (D.VA₀ a) (D.VA₁ a) (D.WA₀ a) (D.WA₁ a)) N := by
  have hT : arbitraryPhysicalMixedMPO D.A₀ D.A₁
        (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
        (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicityAnalysis D.VA₁)
        (blockSumMultiplicitySynthesis D.WA₀) (blockSumMultiplicitySynthesis D.WA₁) =
      fun ik ↦ Matrix.reindex (mixedBlockSumEquiv D.χ₀ D.χ₁) (mixedBlockSumEquiv D.χ₀ D.χ₁)
        (Matrix.blockDiagonal' fun b ↦
          arbitraryPhysicalMixedMPO D.A₀ D.A₁ (D.O₀ b) (D.O₁ b)
            (D.VA₀ b) (D.VA₁ b) (D.WA₀ b) (D.WA₁ b) ik) := by
    unfold arbitraryPhysicalMixedMPO
    rw [polarSupportMPO_blockSum, polarSupportMPO_blockSum,
      ← reindex_blockDiagonal_mixedEndpointMPO_multiplicity]
    funext ⟨i, j⟩; ext x y
    simp only [changePhysicalBasis, MPOTensor.physicalSlice, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases hx : (mixedBlockSumEquiv D.χ₀ D.χ₁).symm x with ⟨a₀, α₀⟩
    rcases hy : (mixedBlockSumEquiv D.χ₀ D.χ₁).symm y with ⟨b₀, β₀⟩
    by_cases hab : a₀ = b₀
    · subst hab
      simp [Matrix.blockDiagonal'_apply_eq, changePhysicalBasis, MPOTensor.physicalSlice,
        Matrix.mul_apply]
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
  rw [hT]
  exact mpoWithBoundary_mixedBlockSelector
    (fun b ↦ arbitraryPhysicalMixedMPO D.A₀ D.A₁ (D.O₀ b) (D.O₁ b)
      (D.VA₀ b) (D.VA₁ b) (D.WA₀ b) (D.WA₁ b)) a N

/-- Exact block-sum action decomposition at the left endpoint for total multiplicity `∑ a, m a`. -/
theorem act_blockSum₀ :
    IsBiorthogonalDecomposition (MPOTensor.actTensor (MPOTensor.blockSum D.O₀) D.A₀)
      (fun _ : Fin (∑ a, D.m a) ↦ D.A₀)
      (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicitySynthesis D.WA₀) :=
  isBiorthogonalDecomposition_actTensor_blockSum_multiplicity D.O₀ D.A₀ D.VA₀ D.WA₀ D.hA₀

/-- Exact block-sum action decomposition at the right endpoint for total multiplicity `∑ a, m a`. -/
theorem act_blockSum₁ :
    IsBiorthogonalDecomposition (MPOTensor.actTensor (MPOTensor.blockSum D.O₁) D.A₁)
      (fun _ : Fin (∑ a, D.m a) ↦ D.A₁)
      (blockSumMultiplicityAnalysis D.VA₁) (blockSumMultiplicitySynthesis D.WA₁) :=
  isBiorthogonalDecomposition_actTensor_blockSum_multiplicity D.O₁ D.A₁ D.VA₁ D.WA₁ D.hA₁

/-- Completed enlarged weak-Hopf parent equals `arbitraryPhysicalMixedInteraction` on `[0, 1]`. -/
theorem completedParent_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ =
      arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ :=
  arbitraryPhysicalMixedWeakHopfParent_eq D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation
    D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor hγ

/-- Continuity of the arbitrary-multiplicity completed enlarged weak-Hopf parent on `[0, 1]`. -/
theorem continuousOn_completedParent :
    ContinuousOn (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation)
      (Set.Icc (0 : ℝ) 1) :=
  continuousOn_arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation
    D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor

/-- Positive semidefiniteness of the arbitrary-multiplicity completed enlarged parent on
`[0, 1]`. -/
theorem completedParent_posSemidef {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ).PosSemidef :=
  arbitraryPhysicalMixedWeakHopfParent_posSemidef D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation
    D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor hγ

/-- Periodic commutation with the total block-sum common MPO at every `N ≥ 2`, `γ ∈ [0, 1]`. -/
theorem hamiltonian_completedParent_commute_total {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ)).hamiltonian
      (MPOTensor.mpo (arbitraryPhysicalMixedMPO D.A₀ D.A₁
        (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
        (blockSumMultiplicityAnalysis D.VA₀) (blockSumMultiplicityAnalysis D.VA₁)
        (blockSumMultiplicitySynthesis D.WA₀) (blockSumMultiplicitySynthesis D.WA₁)) N) :=
  hamiltonian_arbitraryPhysicalMixedWeakHopfParent_commute D.A₀ D.A₁ _ _ _ _ _ _
    D.weakHopfRepresentation D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁
    D.weakHopfRepresentation_tensor hγ hN

/-- Periodic commutation with every individual label `a : Fin r` common MPO at `N ≥ 2`. -/
theorem hamiltonian_completedParent_commute_label {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) (a : Fin r) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ)).hamiltonian
      (MPOTensor.mpo (arbitraryPhysicalMixedMPO D.A₀ D.A₁ (D.O₀ a) (D.O₁ a)
        (D.VA₀ a) (D.VA₁ a) (D.WA₀ a) (D.WA₁ a)) N) := by
  have : NeZero N := ⟨by omega⟩
  rw [D.completedParent_eq hγ]
  exact hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_dual_gauge
    D.A₀ D.A₁ D.O₀ D.O₁ D.VA₀ D.VA₁ D.WA₀ D.WA₁ D.hInj₀ D.hInj₁
    D.hA₀ D.hA₁ D.dualGauge hγ hN a

/-- Uniform `[0, 1]` spectral gap (`0 < δ ≤ 1`) above `0` at all periodic lengths `N ≥ 2`. -/
theorem exists_uniform_completedParent_gap :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ N : ℕ, ∀ hN : 2 ≤ N,
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N
        (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ)).hamiltonian
        0 δ :=
  exists_uniform_arbitraryPhysicalMixedWeakHopfParent_gap D.A₀ D.A₁ _ _ _ _ _ _
    D.weakHopfRepresentation D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁
    D.weakHopfRepresentation_tensor

end MixedActiveMultiplicityFusionData

end MPSTensor.MPOSymmetry
