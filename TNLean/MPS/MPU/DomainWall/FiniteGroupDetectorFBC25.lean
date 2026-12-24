/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Representation.GroupIndex
public import TNLean.MPS.MPU.Simple.TruncatedSymmetryGrowth
public import TNLean.MPS.MPU.DomainWall.DetectorGeometry
public import TNLean.MPS.MPU.DomainWall.FiniteGroupDetectorTransport
import TNLean.MPS.MPU.DomainWall.FiniteGroupDetectorCorrected
import QICLean.Analysis.Isometry.UnitaryKronecker

/-!
# Unconditional line-2108 anomaly detection for FBC25 truncated-symmetry intervals

This module specializes the unconditional line-2108 finite-group anomaly detector of
`FiniteGroupDetectorCorrected` to the native truncated-symmetry operators
`truncatedSymmetryOfEndpoints` of arXiv:2502.20257 (`eq:truncsym`, lines 2062–2100).

For any finite-group representation `hF : F.IsRepresentation` by simple injective matrix
product unitaries and any group element `g` in canonical form II (`IsMPUCanonicalFormII`),
`IsRepresentation.sourceRanks_eq_physDim` automatically identifies the left and right source
endpoint dimensions with the physical dimension `d` (`ℓ[F.tensor g] = d` and
`r[F.tensor g] = d`), and `IsMPUCanonicalFormII.truncatedSymmetry_isUnitaryBetween`
automatically proves unitarity of every placed truncated-symmetry interval
`physicalTruncatedInterval`. Consequently, the line-2108 detector word built from FBC25
truncated-symmetry intervals extracts `(cyclicInvariant fd.omega g m)⁻¹` unconditionally,
with no supplied endpoint identifications, no unitarity assumptions, and no endpoint
calibration.

## Main definitions and results

* `MPOTensor.FiniteGroupDetector.physicalTruncatedInterval`: placement of
  `truncatedSymmetryOfEndpoints` on a finite periodic chain with identity exterior.
* `MPOTensor.FiniteGroupDetector.physicalTruncatedInterval_eq_stringOperator`: exact
  entrywise identification of `physicalTruncatedInterval` with `stringOperator`.
* `MPOTensor.FiniteGroupDetector.sourceFactors_physicalTruncatedInterval_mem_unitaryGroup`:
  automatic unitarity of canonical-form-II source-factor truncated intervals.
* `MPOTensor.GroupFamily.BlockActionData.exists_fbc25Detector_mulVec_eq_inv_cyclicInvariant`,
  `exists_fbc25Detector_expectation_eq_inv_cyclicInvariant`, and
  `exists_fbc25Z2Detector_mulVec_eq_inv_cyclicInvariant`: unconditional FBC25 line-2108
  anomaly detection theorems.
-/

@[expose] public section

open Matrix
open scoped Matrix Kronecker

namespace MPOTensor.FiniteGroupDetector

section PhysicalInterval

variable {d D L : ℕ}

/-- Group the physical endpoint and bulk coordinates into one window, retaining the two
exterior configurations on a chain of fixed length. -/
def intervalWindowEquiv (k l n : ℕ) (h : k + 1 + l + 1 + n = L) :
    (((Fin k → Fin d) × (Fin d × (Fin l → Fin d) × Fin d)) × (Fin n → Fin d)) ≃
      (Fin L → Fin d) :=
  ((Equiv.prodAssoc _ _ _).trans
    (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.prodAssoc _ _ _).trans
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _))))).trans (wallConfig h)

/-- The left string endpoint tensor obtained from a source triangle `Y₂`, with its source leg
identified with the physical one-site space via `el`. Source: arXiv:2502.20257, `eq:truncsym`. -/
def sourceStringLeftEndpoint (U : MPOTensor d D) (el : Fin ℓ[U] ≃ Fin d)
    (Y₂ : Matrix (Fin ℓ[U]) (Fin d × Fin D) ℂ) :
    Fin d → Fin d → Matrix (Fin 1) (Fin D) ℂ :=
  fun a a' _ α ↦ Y₂ (el.symm a) (a', α)

/-- The right string endpoint tensor obtained from a source triangle `Y₁`, with its source leg
identified with the physical one-site space via `er`. Source: arXiv:2502.20257, `eq:truncsym`. -/
def sourceStringRightEndpoint (U : MPOTensor d D) (er : Fin r[U] ≃ Fin d)
    (Y₁ : Matrix (Fin r[U]) (Fin D × Fin d) ℂ) :
    Fin d → Fin d → Matrix (Fin D) (Fin 1) ℂ :=
  fun b b' β _ ↦ Y₁ (er.symm b) (β, b')

/-- Spatial placement of `truncatedSymmetryOfEndpoints` on a periodic chain of length `L`,
acting by the identity outside the interval `[k, k + 1 + l]`.
Source: arXiv:2502.20257, `eq:truncsym`, lines 2062–2100. -/
noncomputable def physicalTruncatedInterval (U : MPOTensor d D)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d)
    (Y₂ : Matrix (Fin ℓ[U]) (Fin d × Fin D) ℂ)
    (Y₁ : Matrix (Fin r[U]) (Fin D × Fin d) ℂ)
    (k l n : ℕ) (h : k + 1 + l + 1 + n = L) :
    Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ :=
  Matrix.reindex (intervalWindowEquiv k l n h) (intervalWindowEquiv k l n h)
    (((1 : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) ⊗ₖ
      Matrix.reindex (Equiv.prodCongr el (Equiv.prodCongr (Equiv.refl _) er)) (Equiv.refl _)
        (truncatedSymmetryOfEndpoints U Y₂ Y₁ l)) ⊗ₖ
          (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ))

/-- Entries of `physicalTruncatedInterval` on a split configuration. -/
theorem physicalTruncatedInterval_apply_wallConfig (U : MPOTensor d D)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d)
    (Y₂ : Matrix (Fin ℓ[U]) (Fin d × Fin D) ℂ)
    (Y₁ : Matrix (Fin r[U]) (Fin D × Fin d) ℂ)
    (k l n : ℕ) (h : k + 1 + l + 1 + n = L)
    (p p' : Fin k → Fin d) (a a' : Fin d) (μ μ' : Fin l → Fin d)
    (b b' : Fin d) (q q' : Fin n → Fin d) :
    physicalTruncatedInterval U el er Y₂ Y₁ k l n h
        (wallConfig h (p, a, μ, b, q)) (wallConfig h (p', a', μ', b', q')) =
      (if p = p' then 1 else 0) * (if q = q' then 1 else 0) *
        truncatedSymmetryOfEndpoints U Y₂ Y₁ l (el.symm a, μ, er.symm b) (a', μ', b') := by
  classical
  by_cases hp : p = p' <;> by_cases hq : q = q' <;>
    simp [physicalTruncatedInterval, intervalWindowEquiv, Matrix.reindex_apply,
      Matrix.kroneckerMap_apply, hp, hq]

/-- `physicalTruncatedInterval` equals the string operator whose endpoints are the source
triangles `(sourceStringLeftEndpoint, sourceStringRightEndpoint)`. -/
theorem physicalTruncatedInterval_eq_stringOperator (U : MPOTensor d D)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d)
    (Y₂ : Matrix (Fin ℓ[U]) (Fin d × Fin D) ℂ)
    (Y₁ : Matrix (Fin r[U]) (Fin D × Fin d) ℂ)
    (k l n : ℕ) (h : k + 1 + l + 1 + n = L) :
    physicalTruncatedInterval U el er Y₂ Y₁ k l n h =
      stringOperator U (sourceStringLeftEndpoint U el Y₂)
        (sourceStringRightEndpoint U er Y₁) k l n h := by
  classical
  ext τ σ
  obtain ⟨⟨p, a, μ, b, q⟩, rfl⟩ := (wallConfig h).surjective τ
  obtain ⟨⟨p', a', μ', b', q'⟩, rfl⟩ := (wallConfig h).surjective σ
  rw [physicalTruncatedInterval_apply_wallConfig]
  simp only [stringOperator, stringKernel, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.of_apply, truncatedSymmetryOfEndpoints,
    sourceStringLeftEndpoint, sourceStringRightEndpoint,
    Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  congr 2
  exact Finset.sum_comm

/-- Coordinate reindexing and exterior identities preserve two-sided unitarity. -/
theorem physicalTruncatedInterval_isUnitaryBetween (U : MPOTensor d D)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d)
    (Y₂ : Matrix (Fin ℓ[U]) (Fin d × Fin D) ℂ)
    (Y₁ : Matrix (Fin r[U]) (Fin D × Fin d) ℂ)
    (k l n : ℕ) (h : k + 1 + l + 1 + n = L)
    (hT : (truncatedSymmetryOfEndpoints U Y₂ Y₁ l).IsUnitaryBetween) :
    (physicalTruncatedInterval U el er Y₂ Y₁ k l n h).IsUnitaryBetween := by
  classical
  have hleft : (1 : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ).IsUnitaryBetween := by
    simp [Matrix.IsUnitaryBetween, Matrix.IsIsometry, Matrix.IsCoisometry]
  have hright : (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ).IsUnitaryBetween := by
    simp [Matrix.IsUnitaryBetween, Matrix.IsIsometry, Matrix.IsCoisometry]
  let e := Equiv.prodCongr el (Equiv.prodCongr (Equiv.refl (Fin l → Fin d)) er)
  let A := Matrix.reindex e (Equiv.refl _) (truncatedSymmetryOfEndpoints U Y₂ Y₁ l)
  have hA : A.IsUnitaryBetween := hT.reindex _ _ _
  change (Matrix.reindex (intervalWindowEquiv k l n h) (intervalWindowEquiv k l n h)
    (((1 : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) ⊗ₖ A) ⊗ₖ
      (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ))).IsUnitaryBetween
  exact ((hleft.kronecker _ _ hA).kronecker _ _ hright).reindex _ _ _

/-- Canonical-form-II source factors of a simple MPU automatically yield unitary
`physicalTruncatedInterval` operators on the physical chain. -/
theorem sourceFactors_physicalTruncatedInterval_mem_unitaryGroup
    {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d)
    (k l n : ℕ) (h : k + 1 + l + 1 + n = L) :
    physicalTruncatedInterval U el er (sourceFactors U hU.ρ hU.ρ_posDef).Y₂
      (sourceFactors U hU.ρ hU.ρ_posDef).Y₁ k l n h ∈ unitaryGroup (Fin L → Fin d) ℂ := by
  apply (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
  exact physicalTruncatedInterval_isUnitaryBetween U el er _ _ k l n h
    (hU.truncatedSymmetry_isUnitaryBetween hsimple l)

/-- Forward line-2108 detector operators built from `physicalTruncatedInterval`. -/
noncomputable def fbc25ForwardOp (U : MPOTensor d D)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d)
    (Y₂ : Matrix (Fin ℓ[U]) (Fin d × Fin D) ℂ)
    (Y₁ : Matrix (Fin r[U]) (Fin D × Fin d) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) :
    ℕ → Matrix (Fin geom.chainLen → Fin d) (Fin geom.chainLen → Fin d) ℂ
  | 0 => physicalTruncatedInterval U el er Y₂ Y₁ (geom.leftPos 0)
      (geom.K + geom.f0MidLen + geom.K) (geom.b + geom.rightInnerSum 0 + geom.q₀) geom.f0_eq
  | r + 1 =>
      if hr : r < m then
        physicalTruncatedInterval U el er Y₂ Y₁ (geom.leftPos (r + 1))
          (geom.K + geom.fStepLeftGap r hr + geom.wLen + (geom.fStepRightGap r hr + geom.K))
          (geom.rightOuterSum r + geom.q₀) (geom.fStep_eq r hr)
      else 1

/-- Undo line-2108 detector operators built from `physicalTruncatedInterval`. -/
noncomputable def fbc25UndoOp (U : MPOTensor d D)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d)
    (Y₂ : Matrix (Fin ℓ[U]) (Fin d × Fin D) ℂ)
    (Y₁ : Matrix (Fin r[U]) (Fin D × Fin d) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) :
    ℕ → Matrix (Fin geom.chainLen → Fin d) (Fin geom.chainLen → Fin d) ℂ
  | 0 => physicalTruncatedInterval U el er Y₂ Y₁ (geom.leftPos m)
      (geom.K + geom.d0MidLen + geom.K) (geom.b + geom.rightInnerSum 0 + geom.q₀) geom.d0_eq
  | s + 1 =>
      if hs : s < m then
        physicalTruncatedInterval U el er Y₂ Y₁ (geom.leftPos (m - 1 - s))
          (geom.K + geom.dOuterMidLen (m - 1 - s) (by omega) + geom.K)
          (geom.rightOuterSum (m - 1 - s) + geom.q₀) (geom.dOuter_eq (m - 1 - s) (by omega))
      else 1

theorem fbc25ForwardOp_eq_correctedForwardOp (U : MPOTensor d D)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d)
    (Y₂ : Matrix (Fin ℓ[U]) (Fin d × Fin D) ℂ)
    (Y₁ : Matrix (Fin r[U]) (Fin D × Fin d) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) :
    fbc25ForwardOp U el er Y₂ Y₁ geom =
      correctedForwardOp U (sourceStringLeftEndpoint U el Y₂)
        (sourceStringRightEndpoint U er Y₁) geom := by
  funext r
  cases r with
  | zero =>
      exact physicalTruncatedInterval_eq_stringOperator U el er Y₂ Y₁ _ _ _ _
  | succ r =>
      simp only [fbc25ForwardOp, correctedForwardOp]
      split_ifs
      · exact physicalTruncatedInterval_eq_stringOperator U el er Y₂ Y₁ _ _ _ _
      · rfl

theorem fbc25UndoOp_eq_correctedUndoOp (U : MPOTensor d D)
    (el : Fin ℓ[U] ≃ Fin d) (er : Fin r[U] ≃ Fin d)
    (Y₂ : Matrix (Fin ℓ[U]) (Fin d × Fin D) ℂ)
    (Y₁ : Matrix (Fin r[U]) (Fin D × Fin d) ℂ)
    {m : ℕ} (geom : DetectorGeometry m) :
    fbc25UndoOp U el er Y₂ Y₁ geom =
      correctedUndoOp U (sourceStringLeftEndpoint U el Y₂)
        (sourceStringRightEndpoint U er Y₁) geom := by
  funext s
  cases s with
  | zero =>
      exact physicalTruncatedInterval_eq_stringOperator U el er Y₂ Y₁ _ _ _ _
  | succ s =>
      simp only [fbc25UndoOp, correctedUndoOp]
      split_ifs
      · exact physicalTruncatedInterval_eq_stringOperator U el er Y₂ Y₁ _ _ _ _
      · rfl

end PhysicalInterval

end MPOTensor.FiniteGroupDetector

/-! ### Unconditional FBC25 anomaly detection theorems -/

namespace MPOTensor.GroupFamily.BlockActionData

open MPOTensor.FiniteGroupDetector

variable {d : ℕ} {G : Type} {X : Type*} [Group G] [Finite G] {F : GroupFamily G (Fin d)}
  [MulAction G X] {D : X → ℕ} {A : (x : X) → MPSTensor d (D x)}

/-- **Unconditional FBC25 line-2108 finite-group anomaly detector (eigenvalue form).**
For any finite-group representation `hF : F.IsRepresentation` by simple injective MPUs, any
`g` in canonical form II (`IsMPUCanonicalFormII (F.tensor g)`) with `g ^ m = 1`, and any
normal MPS orbit `A` permuted by `F`, the line-2108 detector word built from the canonical
FBC25 truncated-symmetry intervals `sourceFactors (F.tensor g) hCF.ρ hCF.ρ_posDef` (with
endpoint identifications deduced automatically from `IsRepresentation.sourceRanks_eq_physDim`,
or arbitrary `el`, `er`) acts on `MPTensor.mpv (A x)` by `(cyclicInvariant fd.omega g m)⁻¹`.

Zero endpoint identifications, unitarity assumptions, or calibration hypotheses are added.
Sources: arXiv:2502.20257 (`eq:truncsym`) and arXiv:2405.00439 (line 2108 prose ordering). -/
theorem exists_fbc25Detector_mulVec_eq_inv_cyclicInvariant
    (hF : F.IsRepresentation) {g : G} (hCF : IsMPUCanonicalFormII (F.tensor g))
    (fd : FusionData F) (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    {m : ℕ} (hg : g ^ m = 1) (x : X) :
    let hrank := hF.sourceRanks_eq_physDim F g
    let el : Fin ℓ[F.tensor g] ≃ Fin d := finCongr hrank.2
    let er : Fin r[F.tensor g] ≃ Fin d := finCongr hrank.1
    let S := sourceFactors (F.tensor g) hCF.ρ hCF.ρ_posDef
    ∃ K₀ B₀ : ℕ, ∀ (geom : DetectorGeometry m),
      K₀ ≤ geom.K → B₀ + m * geom.K ≤ geom.b →
      detectorTransportWord (fbc25ForwardOp (F.tensor g) el er S.Y₂ S.Y₁ geom)
          (fbc25UndoOp (F.tensor g) el er S.Y₂ S.Y₁ geom) m *ᵥ
          MPTensor.mpv (N := geom.chainLen) (A x) =
        (((ScalarCohomology.cyclicInvariant fd.omega g m)⁻¹ : ℂˣ) : ℂ) •
          MPTensor.mpv (N := geom.chainLen) (A x) := by
  intro hrank el er S
  have : NeZero d := hF.toIsRawRepresentation.neZero_phys F
  have hd : 0 < d := NeZero.pos d
  obtain ⟨K₀, B₀, hdet⟩ := exists_correctedDetector_mulVec_eq_inv_cyclicInvariant (A := A) fd
    hF.isNormalRepresentation hd hF.operator_one hA hD hperm hg x
  refine ⟨K₀, B₀, fun geom hK hb ↦ ?_⟩
  rw [fbc25ForwardOp_eq_correctedForwardOp, fbc25UndoOp_eq_correctedUndoOp]
  refine hdet geom hK hb (sourceStringLeftEndpoint (F.tensor g) el S.Y₂)
    (sourceStringRightEndpoint (F.tensor g) er S.Y₁) fun s hs ↦ ?_
  rw [← fbc25UndoOp_eq_correctedUndoOp]
  cases s with
  | zero =>
      exact sourceFactors_physicalTruncatedInterval_mem_unitaryGroup hCF (hF.isSimple g) el er
        _ _ _ _
  | succ s =>
      have hs' : s < m := by omega
      simp only [fbc25UndoOp, dite_eq_left hs']
      exact sourceFactors_physicalTruncatedInterval_mem_unitaryGroup hCF (hF.isSimple g) el er
        _ _ _ _

/-- **Unconditional FBC25 line-2108 finite-group anomaly detector (expectation-value form).** -/
theorem exists_fbc25Detector_expectation_eq_inv_cyclicInvariant
    (hF : F.IsRepresentation) {g : G} (hCF : IsMPUCanonicalFormII (F.tensor g))
    (fd : FusionData F) (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    {m : ℕ} (hg : g ^ m = 1) (x : X) :
    let hrank := hF.sourceRanks_eq_physDim F g
    let el : Fin ℓ[F.tensor g] ≃ Fin d := finCongr hrank.2
    let er : Fin r[F.tensor g] ≃ Fin d := finCongr hrank.1
    let S := sourceFactors (F.tensor g) hCF.ρ hCF.ρ_posDef
    ∃ K₀ B₀ : ℕ, ∀ (geom : DetectorGeometry m),
      K₀ ≤ geom.K → B₀ + m * geom.K ≤ geom.b →
      star (MPTensor.mpv (N := geom.chainLen) (A x)) ⬝ᵥ
          (detectorTransportWord (fbc25ForwardOp (F.tensor g) el er S.Y₂ S.Y₁ geom)
            (fbc25UndoOp (F.tensor g) el er S.Y₂ S.Y₁ geom) m *ᵥ
            MPTensor.mpv (N := geom.chainLen) (A x)) =
        (((ScalarCohomology.cyclicInvariant fd.omega g m)⁻¹ : ℂˣ) : ℂ) *
          (star (MPTensor.mpv (N := geom.chainLen) (A x)) ⬝ᵥ
            MPTensor.mpv (N := geom.chainLen) (A x)) := by
  intro hrank el er S
  obtain ⟨K₀, B₀, hdet⟩ :=
    exists_fbc25Detector_mulVec_eq_inv_cyclicInvariant (A := A) hF hCF fd hA hD hperm hg x
  refine ⟨K₀, B₀, fun geom hK hb ↦ ?_⟩
  rw [hdet geom hK hb, dotProduct_smul, smul_eq_mul]

/-- **Unconditional FBC25 six-operator `ℤ₂` anomaly detector (`m = 2`).** -/
theorem exists_fbc25Z2Detector_mulVec_eq_inv_cyclicInvariant
    (hF : F.IsRepresentation) {g : G} (hCF : IsMPUCanonicalFormII (F.tensor g))
    (fd : FusionData F) (hA : ∀ x, Kraus.IsNormal (A x)) (hD : ∀ x, 0 < D x)
    (hperm : ∀ g x, CarriesMPV (F.tensor g) (A x) (A (g • x)))
    (hg : g * g = 1) (x : X) :
    let hrank := hF.sourceRanks_eq_physDim F g
    let el : Fin ℓ[F.tensor g] ≃ Fin d := finCongr hrank.2
    let er : Fin r[F.tensor g] ≃ Fin d := finCongr hrank.1
    let S := sourceFactors (F.tensor g) hCF.ρ hCF.ρ_posDef
    ∃ K₀ B₀ : ℕ, ∀ (geom : DetectorGeometry 2),
      K₀ ≤ geom.K → B₀ + 2 * geom.K ≤ geom.b →
      detectorTransportWord (fbc25ForwardOp (F.tensor g) el er S.Y₂ S.Y₁ geom)
          (fbc25UndoOp (F.tensor g) el er S.Y₂ S.Y₁ geom) 2 *ᵥ
          MPTensor.mpv (N := geom.chainLen) (A x) =
        (((ScalarCohomology.cyclicInvariant fd.omega g 2)⁻¹ : ℂˣ) : ℂ) •
          MPTensor.mpv (N := geom.chainLen) (A x) :=
  exists_fbc25Detector_mulVec_eq_inv_cyclicInvariant hF hCF fd hA hD hperm
    (by simpa [sq] using hg) x

end MPOTensor.GroupFamily.BlockActionData
