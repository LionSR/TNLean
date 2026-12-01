/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BlockSeparation.TraceSeparation
import TNLean.MPS.Operator.Boundary.PreBialgebraDualWeakHopf
import TNLean.MPS.Operator.Fusion.BoundaryZipper
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.ArbitraryPhysicalMixedWeakHopfParent
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointFusionAdjoint
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointMPONormality

import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointBlockSum
/-!
# Active-space weak-Hopf realization of the mixed common MPO from fusion data

By `MixedWeakHopfRealizationObstruction`, the zero-padded enlarged common MPO
cannot equal the tensor of a unital `WeakHopfRepresentation` whenever
`d₀ + d₁ > 0`. This file constructs a genuine `WeakHopfRepresentation` on the
**active** square alphabet `Fin ((D₀ + D₁) * (D₀ + D₁))` from multiplicity-one
(`m = 1`) endpoint fusion, exact action, equal raw action L-matrix, scalar
physical Gram, periodic adjoint duality, unit-block, and simultaneous one-site
spanning data, then connects it into `ArbitraryPhysicalMixedWeakHopfParent`:

1. `MixedActiveFusionData.fusionFamily` assembles the active
   `CompleteZipperFusionFamily`, with `counitWitness` (the `2 × 2` all-ones
   matrix on `unit`) realizing the one-site identity across all four sectors.
2. `MixedActiveFusionData.boundaryStar` derives the boundary star involution
   from periodic adjoint duality via `dualEndpointGaugeData_of_scalarGram_multOne`.
3. `MixedActiveFusionData.weakHopfRepresentation` applies
   `PreBialgebraDualWeakHopf` along `mixedBlockSumEquiv` using the canonical
   unit-block trace integral; its tensor equals the active `mixedEndpointMPO`
   of `(MPOTensor.blockSum O₀, MPOTensor.blockSum O₁)`.
4. Connecting into `ArbitraryPhysicalMixedWeakHopfParent` yields equality with
   `arbitraryPhysicalMixedInteraction`, continuity, positivity, periodic
   commutation (total and per-label `a : Fin r`), and the uniform `[0, 1]` gap.

**Scope restriction (multiplicity-one, scalar Gram, and one-site spanning interface):**
one-site injectivity of the active mixed operator holds for `m = 1` and fails in general
for `m ≥ 2` (`docs/paper-gaps/glm23_mixed_operator_one_site_injectivity.tex`); scalar
physical Gram is load-bearing for deriving slice adjoints and is sharp on the active space
(`docs/paper-gaps/glm23_mixed_endpoint_adjoint.tex`, `ActiveMixedWeakHopfObstruction`).
The explicit one-site simultaneous spanning hypothesis `hSpan` of `MixedActiveFusionData`
(which fails by dimension counting whenever `D₀^2 * D₁^2 < ∑ a, χ₀ a * χ₁ a`) is removed
for arbitrary `r ≥ 1` in `MixedActiveMultiBlockRealization` via the finite-length word-span
construction of `PreBialgebraDualWordSpan`, while full C*-weak-Hopf antipode axioms and
Haar invariance across all blocks are characterized with sharp positive and negative models
in `PreBialgebraDualAntipode`, `PreBialgebraDualHaar`, and `PreBialgebraDualAntipodeModels`.
Documented in `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.

## References

* Garre-Rubio--Lootens--Molnár, arXiv:2203.12563v3, Section 5,
  `REsubmission.tex`, lines 1584--1692; Appendix B, lines 2463--2466.
* Molnár et al., arXiv:2204.05940v1, Section 4, Proposition 5.4, and Section 6.
-/

open scoped Matrix BigOperators ComplexOrder

open ManyBody
open MPOTensor (PreBialgebraBoundaryStar PreBialgebraDual CompleteZipperFusionFamily
  physicalAdjointTensor)
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

noncomputable section

namespace MPSTensor.MPOSymmetry

/-! ### Active-space weak-Hopf realization from fusion data -/

/-- Bundled multiplicity-one (`m = 1`) endpoint fusion, exact action, equal raw
action L-matrix, scalar physical Gram, periodic adjoint duality, unit-block, and
simultaneous one-site spanning data for constructing a weak-Hopf realization of
the active mixed common MPO.

Source: arXiv:2203.12563v3, Section 5 (`REsubmission.tex`, lines 1584--1692) and
Appendix B (lines 2463--2466); `docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`. -/
structure MixedActiveFusionData (r d₀ d₁ D₀ D₁ : ℕ) [NeZero D₀] [NeZero D₁] where
  A₀ : MPSTensor d₀ D₀
  A₁ : MPSTensor d₁ D₁
  hInj₀ : Kraus.IsInjective A₀
  hInj₁ : Kraus.IsInjective A₁
  lam₀ : ℂ
  lam₁ : ℂ
  hlam₀ : lam₀ ≠ 0
  hlam₁ : lam₁ ≠ 0
  hGram₀ : (physicalMatrix A₀)ᴴ * physicalMatrix A₀ = lam₀ • 1
  hGram₁ : (physicalMatrix A₁)ᴴ * physicalMatrix A₁ = lam₁ • 1
  χ₀ : Fin r → ℕ
  χ₁ : Fin r → ℕ
  hDim₀ : ∀ a, 0 < χ₀ a
  hDim₁ : ∀ a, 0 < χ₁ a
  O₀ : ∀ a, MPOTensor d₀ (χ₀ a)
  O₁ : ∀ a, MPOTensor d₁ (χ₁ a)
  hNorm₀ : ∀ a, Kraus.IsNormal (O₀ a)
  hNorm₁ : ∀ a, Kraus.IsNormal (O₁ a)
  N : Fin r → Fin r → Fin r → ℕ
  VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ
  WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ
  VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ
  WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ
  VA₀ : ∀ a, Fin 1 → Matrix (Fin D₀) (Fin (χ₀ a * D₀)) ℂ
  WA₀ : ∀ a, Fin 1 → Matrix (Fin (χ₀ a * D₀)) (Fin D₀) ℂ
  VA₁ : ∀ a, Fin 1 → Matrix (Fin D₁) (Fin (χ₁ a * D₁)) ℂ
  WA₁ : ∀ a, Fin 1 → Matrix (Fin (χ₁ a * D₁)) (Fin D₁) ℂ
  hF₀ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₀ a) (O₀ b))
    (fun q : (c : Fin r) × Fin (N a b c) ↦ O₀ q.1)
    (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2)
  hF₁ : ∀ a b, IsBiorthogonalDecomposition (MPOTensor.mulTensor (O₁ a) (O₁ b))
    (fun q : (c : Fin r) × Fin (N a b c) ↦ O₁ q.1)
    (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2)
  hA₀ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) A₀)
    (fun _ : Fin 1 ↦ A₀) (VA₀ a) (WA₀ a)
  hA₁ : ∀ a, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) A₁)
    (fun _ : Fin 1 ↦ A₁) (VA₁ a) (WA₁ a)
  hL : ∀ a b,
    MPOTensor.actionLMatrix WF₀ (fun a (_ _ : Fin 1) ↦ VA₀ a) (fun a _ _ ↦ WA₀ a) a b 0 0 =
    MPOTensor.actionLMatrix WF₁ (fun a (_ _ : Fin 1) ↦ VA₁ a) (fun a _ _ ↦ WA₁ a) a b 0 0
  dual : Fin r → Fin r
  hdual : Function.Involutive dual
  hAdj₀ : MPOTensor.IsPeriodicAdjointFamily O₀ dual
  hAdj₁ : MPOTensor.IsPeriodicAdjointFamily O₁ dual
  unit : Fin r
  hχ₀_unit : χ₀ unit = 1
  hχ₁_unit : χ₁ unit = 1
  hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0
  hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0
  hVA₀_unit : ∀ (r' k : Fin D₀) (α : Fin (χ₀ unit)),
    VA₀ unit 0 r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0
  hWA₀_unit : ∀ (α : Fin (χ₀ unit)) (k r' : Fin D₀),
    WA₀ unit 0 (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0
  hVA₁_unit : ∀ (r' k : Fin D₁) (α : Fin (χ₁ unit)),
    VA₁ unit 0 r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0
  hWA₁_unit : ∀ (α : Fin (χ₁ unit)) (k r' : Fin D₁),
    WA₁ unit 0 (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0
  hSpan : MPSTensor.WordTupleSpanTop
    (fun a ↦ mixedEndpointMPO (polarSupportMPO A₀ (O₀ a)) (polarSupportMPO A₁ (O₁ a))
      (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) 1

namespace MixedActiveFusionData

variable {r d₀ d₁ D₀ D₁ : ℕ} [NeZero D₀] [NeZero D₁]
variable (D : MixedActiveFusionData r d₀ d₁ D₀ D₁)

/-- The active mixed operator tensor for label `a : Fin r`, on physical space
`Fin ((D₀ + D₁) * (D₀ + D₁))`. -/
def activeMixedMPO (a : Fin r) : MPOTensor ((D₀ + D₁) * (D₀ + D₁)) (D.χ₀ a + D.χ₁ a) :=
  mixedEndpointMPO (polarSupportMPO D.A₀ (D.O₀ a)) (polarSupportMPO D.A₁ (D.O₁ a))
    (D.VA₀ a) (D.VA₁ a) (D.WA₀ a) (D.WA₁ a)

/-- The complete zipper fusion family of the active mixed common operators. -/
def fusionFamily : CompleteZipperFusionFamily (Fin r) (Fin ((D₀ + D₁) * (D₀ + D₁))) :=
  CompleteZipperFusionFamily.ofBiorthogonal
    (fun a ↦ Nat.add_pos_left (D.hDim₀ a) _)
    (fun a ↦ D.hSpan.isInjective_one a)
    (fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (D.VF₀ a b c μ) (D.VF₁ a b c μ))
    (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (D.WF₀ a b c μ) (D.WF₁ a b c μ))
    (fun a b ↦ isBiorthogonalDecomposition_mixedEndpointMPO
      (fun c ↦ polarSupportMPO D.A₀ (D.O₀ c)) (fun c ↦ polarSupportMPO D.A₁ (D.O₁ c))
      (polarPosTensor D.A₀) (polarPosTensor D.A₁)
      D.VF₀ D.WF₀ D.VA₀ D.WA₀ D.VF₁ D.WF₁ D.VA₁ D.WA₁
      (fun c c' ↦ (D.hF₀ c c').mulTensor_polarSupportMPO D.hInj₀ (D.hA₀ c'))
      (fun c ↦ isBiorthogonalDecomposition_polarSupportMPO (D.hA₀ c))
      (fun c c' ↦ (D.hF₁ c c').mulTensor_polarSupportMPO D.hInj₁ (D.hA₁ c'))
      (fun c ↦ isBiorthogonalDecomposition_polarSupportMPO (D.hA₁ c))
      (isInjective_polarPosTensor D.hInj₀) (isInjective_polarPosTensor D.hInj₁)
      (NeZero.pos D₀) (NeZero.pos D₁) a b (D.hL a b))
    D.hSpan.exists_mpo_block_left_inverse.choose
    D.hSpan.exists_mpo_block_left_inverse.choose_spec

/-- The one-site identity boundary witness supported on `D.unit` as the `2 × 2`
all-ones matrix. -/
def counitWitness : D.fusionFamily.BoundarySpace :=
  fun c ↦ if c = D.unit then Matrix.of (fun _ _ ↦ (1 : ℂ)) else 0

/-- The unit block of `D.activeMixedMPO` acts on physical pairs `(r, s)` by the
diagonal `2 × 2` sector matrix unit `E_{side r, side s}`. -/
theorem activeMixedMPO_unit_apply (r' s : Fin D₀ ⊕ Fin D₁)
    (j : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    D.activeMixedMPO D.unit (mixedEndpointPhysicalEquiv D₀ D₁ (r', s), j) =
      if mixedEndpointPhysicalEquiv D₀ D₁ (r', s) = j then
        Matrix.single
          (finSumFinEquiv (unitSectorSide (D.hDim₀ D.unit) (D.hDim₁ D.unit) r'))
          (finSumFinEquiv (unitSectorSide (D.hDim₀ D.unit) (D.hDim₁ D.unit) s)) 1
      else 0 :=
  mixedEndpointMPO_unitBlock_apply D.hχ₀_unit D.hχ₁_unit
    (polarSupportMPO_identity D.hInj₀ D.hO₀_unit)
    (polarSupportMPO_identity D.hInj₁ D.hO₁_unit)
    D.hVA₀_unit D.hWA₀_unit D.hVA₁_unit D.hWA₁_unit r' s j

/-- The trace pairing with `D.counitWitness` evaluates to `δ_{ik}` on all letters
of `D.fusionFamily`. -/
theorem counitWitness_letter (i k : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    D.fusionFamily.tracePairing D.counitWitness (D.fusionFamily.letter i k) =
      if i = k then 1 else 0 := by
  obtain ⟨⟨r', s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
  rw [CompleteZipperFusionFamily.tracePairing_apply, Finset.sum_eq_single D.unit]
  · dsimp only [counitWitness, CompleteZipperFusionFamily.letter, fusionFamily,
      CompleteZipperFusionFamily.ofBiorthogonal]
    simp only [↓reduceIte]
    change ((Matrix.of fun _ _ => (1 : ℂ)) *
        D.activeMixedMPO D.unit (mixedEndpointPhysicalEquiv D₀ D₁ (r', s), k)).trace = _
    rw [D.activeMixedMPO_unit_apply]
    split_ifs <;> simp [Matrix.trace_mul_single]
  · intro c _ hcu
    simp [counitWitness, hcu]
  · intro hu; exact (hu (Finset.mem_univ D.unit)).elim

/-- Row orthonormality of the unit block for the canonical unit-block trace integral. -/
theorem unitBlock_rowOrthonormal (i k : Fin ((D₀ + D₁) * (D₀ + D₁))) :
    (∑ j, D.fusionFamily.tensor D.unit (i, j) *
      (D.fusionFamily.tensor D.unit (k, j))ᴴ).trace = if i = k then 1 else 0 := by
  dsimp only [fusionFamily, CompleteZipperFusionFamily.ofBiorthogonal]
  change (∑ j, D.activeMixedMPO D.unit (i, j) *
      (D.activeMixedMPO D.unit (k, j))ᴴ).trace = if i = k then 1 else 0
  have hzero_tr : ∀ i k, i ≠ k →
      (∑ j, D.activeMixedMPO D.unit (i, j) * (D.activeMixedMPO D.unit (k, j))ᴴ) = 0 := by
    intro i k hik
    obtain ⟨⟨r', s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
    obtain ⟨⟨r'', s'⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective k
    exact Finset.sum_eq_zero fun j _ => by
      rw [D.activeMixedMPO_unit_apply, D.activeMixedMPO_unit_apply]
      by_cases hj : mixedEndpointPhysicalEquiv D₀ D₁ (r', s) = j
      · simp [hj, show mixedEndpointPhysicalEquiv D₀ D₁ (r'', s') ≠ j from
          fun h => hik (hj.trans h.symm)]
      · simp [hj]
  by_cases hik : i = k
  · subst hik; simp only [↓reduceIte]
    obtain ⟨⟨r', s⟩, rfl⟩ := (mixedEndpointPhysicalEquiv D₀ D₁).surjective i
    rw [Finset.sum_eq_single (mixedEndpointPhysicalEquiv D₀ D₁ (r', s))]
    · rw [D.activeMixedMPO_unit_apply]
      simp [Matrix.conjTranspose_single, Matrix.single_mul_single_same, Matrix.trace]
    · intro j _ hj; rw [D.activeMixedMPO_unit_apply]; simp [Ne.symm hj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp only [hik, ↓reduceIte, hzero_tr i k hik, Matrix.trace_zero]

/-- Constructive dual-endpoint gauge data for each label `a`, derived from periodic
adjoint duality and the scalar physical Gram identities at `m = 1`. -/
def dualGauge (a : Fin r) :
    DualEndpointGaugeData (D.O₀ a) (D.O₀ (D.dual a)) (D.O₁ a) (D.O₁ (D.dual a))
      (D.VA₀ a) (D.VA₀ (D.dual a)) (D.VA₁ a) (D.VA₁ (D.dual a))
      (D.WA₀ a) (D.WA₀ (D.dual a)) (D.WA₁ a) (D.WA₁ (D.dual a)) :=
  let h0' := (D.hAdj₀.exists_boundaryGauge D.hdual D.hNorm₀ D.hDim₀ a).choose_spec.choose_spec
  let h1' := (D.hAdj₁.exists_boundaryGauge D.hdual D.hNorm₁ D.hDim₁ a).choose_spec.choose_spec
  dualEndpointGaugeData_of_scalarGram_multOne (NeZero.pos D₀) (NeZero.pos D₁) rfl rfl
    D.hlam₀ D.hlam₁ D.hGram₀ D.hGram₁ (D.hA₀ a) (D.hA₀ (D.dual a)) (D.hA₁ a) (D.hA₁ (D.dual a))
    h0'.2.1 h0'.1 h1'.2.1 h1'.1 h0'.2.2.1 h1'.2.2.1

/-- The boundary star involution on `D.fusionFamily.BoundaryPreBialgebra`, derived
from `D.dualGauge` via `boundaryStarOfGauge`. -/
def boundaryStar :
    PreBialgebraBoundaryStar
      (D.fusionFamily.BoundaryPreBialgebra (D.fusionFamily.tracePairing D.counitWitness)
        D.counitWitness_letter) :=
  D.fusionFamily.boundaryStarOfGauge (D.fusionFamily.tracePairing D.counitWitness)
    D.counitWitness_letter D.dual
    (fun a ↦ mixedEndpointBondGauge (D.dualGauge a).G₀ (D.dualGauge a).G₁ (D.dualGauge a).c)
    (fun a ↦ mixedEndpointBondGauge (D.dualGauge a).H₀ (D.dualGauge a).H₁ (D.dualGauge a).c⁻¹)
    (fun a ↦ by
      have h := mixedEndpointBondGauge_mul (D.dualGauge a).H₀ (D.dualGauge a).H₁
        (D.dualGauge a).G₀ (D.dualGauge a).G₁ (inv_ne_zero (D.dualGauge a).hc)
        (D.dualGauge a).hHG₀ (D.dualGauge a).hHG₁
      rw [inv_inv] at h
      exact h)
    (fun a i k ↦ by
      dsimp only [fusionFamily, CompleteZipperFusionFamily.ofBiorthogonal]
      refine physicalAdjointTensor_mixedEndpointMPO_of_gauge (D.dualGauge a).hc
        (fun u v ↦ by
          rw [polarSupportMPO, polarSupportMPO, MPOTensor.physicalAdjointTensor_changePhysicalBasis]
          exact MPOTensor.changePhysicalBasis_conj_bond _ _ _ (D.dualGauge a).hT₀ u v)
        (fun u v ↦ by
          rw [polarSupportMPO, polarSupportMPO, MPOTensor.physicalAdjointTensor_changePhysicalBasis]
          exact MPOTensor.changePhysicalBasis_conj_bond _ _ _ (D.dualGauge a).hT₁ u v)
        (D.dualGauge a).hW₀ (D.dualGauge a).hW₁ (D.dualGauge a).hV₀ (D.dualGauge a).hV₁
        (D.dualGauge a).hMN₀₁ (D.dualGauge a).hMN₁₀ i k)

/-- The active-space `WeakHopfRepresentation` constructed from fusion data alone.
Source: arXiv:2203.12563v3, Section 5 and Appendix B; arXiv:2204.05940v1, Section 4. -/
def weakHopfRepresentation :
    MPOTensor.WeakHopfRepresentation (PreBialgebraDual D.boundaryStar)
      ((D₀ + D₁) * (D₀ + D₁)) ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a)) :=
  D.fusionFamily.toWeakHopfRepresentationOfUnitBlock D.boundaryStar
    (mixedBlockSumEquiv D.χ₀ D.χ₁)
    (D.fusionFamily.boundaryStarOfGauge_letter _ _ _ _ _ _ _)
    D.unit D.unitBlock_rowOrthonormal

/-- The operator tensor of `D.weakHopfRepresentation` equals the active `mixedEndpointMPO`
of the total block-sum endpoint operators `(MPOTensor.blockSum D.O₀, MPOTensor.blockSum D.O₁)`. -/
theorem weakHopfRepresentation_tensor :
    D.weakHopfRepresentation.tensor =
      mixedEndpointMPO (polarSupportMPO D.A₀ (MPOTensor.blockSum D.O₀))
        (polarSupportMPO D.A₁ (MPOTensor.blockSum D.O₁))
        (blockSumActionAnalysis D.VA₀) (blockSumActionAnalysis D.VA₁)
        (blockSumActionSynthesis D.WA₀) (blockSumActionSynthesis D.WA₁) := by
  have hW : D.weakHopfRepresentation.tensor = fun ik =>
      Matrix.reindex (mixedBlockSumEquiv D.χ₀ D.χ₁) (mixedBlockSumEquiv D.χ₀ D.χ₁)
        (Matrix.blockDiagonal' fun a => D.activeMixedMPO a ik) :=
    D.fusionFamily.toWeakHopfRepresentationOfUnitBlock_tensor D.boundaryStar
      (mixedBlockSumEquiv D.χ₀ D.χ₁)
      (D.fusionFamily.boundaryStarOfGauge_letter _ _ _ _ _ _ _)
      D.unit D.unitBlock_rowOrthonormal
  rw [hW, polarSupportMPO_blockSum, polarSupportMPO_blockSum]
  exact reindex_blockDiagonal_mixedEndpointMPO
    (fun a ↦ polarSupportMPO D.A₀ (D.O₀ a)) (fun a ↦ polarSupportMPO D.A₁ (D.O₁ a))
    D.VA₀ D.VA₁ D.WA₀ D.WA₁

/-- Closing the enlarged total common MPO with `mixedBlockSelector D.χ₀ D.χ₁ a`
recovers the periodic enlarged common operator of individual label `a : Fin r`. -/
theorem mpoWithBoundary_total_mixedBlockSelector (a : Fin r) (N : ℕ) :
    MPOTensor.mpoWithBoundary
        (arbitraryPhysicalMixedMPO D.A₀ D.A₁ (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
          (blockSumActionAnalysis D.VA₀) (blockSumActionAnalysis D.VA₁)
          (blockSumActionSynthesis D.WA₀) (blockSumActionSynthesis D.WA₁))
        (mixedBlockSelector D.χ₀ D.χ₁ a) N =
      MPOTensor.mpo
        (arbitraryPhysicalMixedMPO D.A₀ D.A₁ (D.O₀ a) (D.O₁ a)
          (D.VA₀ a) (D.VA₁ a) (D.WA₀ a) (D.WA₁ a)) N := by
  have hT : arbitraryPhysicalMixedMPO D.A₀ D.A₁
        (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
        (blockSumActionAnalysis D.VA₀) (blockSumActionAnalysis D.VA₁)
        (blockSumActionSynthesis D.WA₀) (blockSumActionSynthesis D.WA₁) =
      fun ik => Matrix.reindex (mixedBlockSumEquiv D.χ₀ D.χ₁) (mixedBlockSumEquiv D.χ₀ D.χ₁)
        (Matrix.blockDiagonal' fun b =>
          arbitraryPhysicalMixedMPO D.A₀ D.A₁ (D.O₀ b) (D.O₁ b)
            (D.VA₀ b) (D.VA₁ b) (D.WA₀ b) (D.WA₁ b) ik) := by
    unfold arbitraryPhysicalMixedMPO
    rw [polarSupportMPO_blockSum, polarSupportMPO_blockSum,
      ← reindex_blockDiagonal_mixedEndpointMPO]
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
    (fun b => arbitraryPhysicalMixedMPO D.A₀ D.A₁ (D.O₀ b) (D.O₁ b)
      (D.VA₀ b) (D.VA₁ b) (D.WA₀ b) (D.WA₁ b)) a N

private theorem act_blockSum₀ :
    IsBiorthogonalDecomposition (MPOTensor.actTensor (MPOTensor.blockSum D.O₀) D.A₀)
      (fun _ : Fin r => D.A₀) (blockSumActionAnalysis D.VA₀) (blockSumActionSynthesis D.WA₀) :=
  isBiorthogonalDecomposition_actTensor_blockSum D.O₀ D.A₀ D.VA₀ D.WA₀ D.hA₀

private theorem act_blockSum₁ :
    IsBiorthogonalDecomposition (MPOTensor.actTensor (MPOTensor.blockSum D.O₁) D.A₁)
      (fun _ : Fin r => D.A₁) (blockSumActionAnalysis D.VA₁) (blockSumActionSynthesis D.WA₁) :=
  isBiorthogonalDecomposition_actTensor_blockSum D.O₁ D.A₁ D.VA₁ D.WA₁ D.hA₁

/-- Completed enlarged weak-Hopf parent equals `arbitraryPhysicalMixedInteraction` on `[0, 1]`. -/
theorem completedParent_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation γ =
      arbitraryPhysicalMixedInteraction D.A₀ D.A₁ γ :=
  arbitraryPhysicalMixedWeakHopfParent_eq D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation
    D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor hγ

/-- Continuity of the fusion-constructed completed enlarged weak-Hopf parent on `[0, 1]`. -/
theorem continuousOn_completedParent :
    ContinuousOn (arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ D.weakHopfRepresentation)
      (Set.Icc (0 : ℝ) 1) :=
  continuousOn_arbitraryPhysicalMixedWeakHopfParent D.A₀ D.A₁ _ _ _ _ _ _ D.weakHopfRepresentation
    D.hInj₀ D.hInj₁ D.act_blockSum₀ D.act_blockSum₁ D.weakHopfRepresentation_tensor

/-- Positive semidefiniteness of the fusion-constructed completed enlarged parent on `[0, 1]`. -/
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
        (blockSumActionAnalysis D.VA₀) (blockSumActionAnalysis D.VA₁)
        (blockSumActionSynthesis D.WA₀) (blockSumActionSynthesis D.WA₁)) N) :=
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
  exact hamiltonian_arbitraryPhysicalMixedInteraction_commute_mpo_of_scalarGram
    D.A₀ D.A₁ D.O₀ D.O₁ D.VA₀ D.VA₁ D.WA₀ D.WA₁ D.hInj₀ D.hInj₁
    D.hlam₀ D.hlam₁ D.hGram₀ D.hGram₁ (fun _ => rfl) D.hA₀ D.hA₁
    D.hdual D.hAdj₀ D.hAdj₁ D.hNorm₀ D.hNorm₁ D.hDim₀ D.hDim₁ hγ hN a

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

end MixedActiveFusionData

end MPSTensor.MPOSymmetry
