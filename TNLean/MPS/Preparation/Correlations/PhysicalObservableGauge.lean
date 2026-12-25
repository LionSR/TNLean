/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Correlation.DecayingCorrelations
public import TNLean.MPS.CanonicalForm.Definitions
import TNLean.MPS.CanonicalForm.Correlation.WindowCorrelator
import TNLean.MPS.FundamentalTheorem.SectorBNT.NormalGauge
import TNLean.MPS.CanonicalForm.Correlation.PhysicalCorrelationDecay
import TNLean.MPS.CanonicalForm.Correlation.PhysicalCorrelationJordan
import QICLean.Channel.Peripheral.Irreducible.IrreducibleChannel
import QICLean.Kraus.Transfer
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge
import QICLean.Channel.KrausMap.KrausMap

/-!
# Physical correlations with left and right fixed matrices

Physical insertions transform by congruence under a pure invertible bond gauge.
Transforming the left matrix by inverse congruence and the right matrix by
congruence therefore preserves the connected contraction, at every separation.
For a normalized fixed pair this is the infinite-chain physical correlator of
arXiv:2011.12127, Section II.B.3, lines 433–441. The trace-preserving expression
is its specialization to the identity left matrix.

It also contains the following results.

* `MPTensor.IsNormalTensor.exists_physicalCorrelation_normalGauge`,
  `MPTensor.IsNormalTensor.exists_physicalLeftRightCorrelation_decay`: decay of physical
  correlations in an arbitrary normal representation.
* `MPSTensor.physicalConnectedCorrelator_exists_normal_jordan_expansion`,
  `MPTensor.IsNormalTensor.exists_physicalLeftRightCorrelation_jordan_expansion`: Jordan-aware
  physical correlation expansions for normal tensors in trace-preserving and arbitrary bond gauges.

**Scope restriction (normal tensors):** The theorems
`MPTensor.IsNormalTensor.exists_physicalCorrelation_normalGauge`,
`MPTensor.IsNormalTensor.exists_physicalLeftRightCorrelation_decay`,
`MPSTensor.physicalConnectedCorrelator_exists_normal_jordan_expansion`, and
`MPTensor.IsNormalTensor.exists_physicalLeftRightCorrelation_jordan_expansion` assume
irreducibility and the normalized peripheral spectral condition of normality. The source's
broader class, with a unique eigenvalue of largest modulus that is algebraically simple but
possibly singular fixed matrices, remains untreated here; see
`docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`.

**Local fix (Jordan blocks):** The source's pure-exponential expansion omits polynomial Jordan
factors. The decay bound uses a strictly larger rate without assuming diagonalizability, and the
Jordan expansions retain polynomial weights and finite zero-eigenvalue transients; see
`docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`.
-/

@[expose] public section

open MPTensor

section PhysicalObservableGauge

open scoped Matrix BigOperators

namespace MPSTensor

variable {d D : ℕ}

/-- A pure invertible bond similarity transports every finite physical insertion by
congruence. This is the gauge covariance needed for arXiv:2011.12127,
Section II.B.3, lines 433–441. No unitarity or normalization is assumed. -/
theorem physicalObservableTransfer_congruence_of_gauge
    {A B : MPSTensor d D} (U : (Matrix (Fin D) (Fin D) ℂ)ˣ)
    (hU : ∀ i, B i = (U : Matrix (Fin D) (Fin D) ℂ) * A i *
      (↑U⁻¹ : Matrix (Fin D) (Fin D) ℂ))
    (L : ℕ) (O : Matrix (Cfg d L) (Cfg d L) ℂ)
    (Z : Matrix (Fin D) (Fin D) ℂ) :
    physicalObservableTransfer B L O ((U : Matrix (Fin D) (Fin D) ℂ) * Z *
      (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) =
      (U : Matrix (Fin D) (Fin D) ℂ) * physicalObservableTransfer A L O Z *
        (U : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  simp only [physicalObservableTransfer_apply, evalWord_gauge U hU,
    Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  simp only [Units.inv_mul_cancel_left, ← Matrix.conjTranspose_mul,
    Units.inv_mul_cancel_right]

private theorem trace_inverseCongruence_mul_congruence
    (U : (Matrix (Fin D) (Fin D) ℂ)ˣ)
    (ℓ Z : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.trace (((↑U⁻¹ : Matrix (Fin D) (Fin D) ℂ)ᴴ * ℓ *
      (↑U⁻¹ : Matrix (Fin D) (Fin D) ℂ)) *
      ((U : Matrix (Fin D) (Fin D) ℂ) * Z * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ)) =
      Matrix.trace (ℓ * Z) := by
  simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  simpa only [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, Units.inv_mul,
    Matrix.conjTranspose_one, Matrix.mul_one] using
    Matrix.trace_mul_comm (↑U⁻¹ : Matrix (Fin D) (Fin D) ℂ)ᴴ
      (ℓ * (Z * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ))

private theorem transferMap_pow_congruence_of_gauge
    {A B : MPSTensor d D} (U : (Matrix (Fin D) (Fin D) ℂ)ˣ)
    (hU : ∀ i, B i = (U : Matrix (Fin D) (Fin D) ℂ) * A i *
      (↑U⁻¹ : Matrix (Fin D) (Fin D) ℂ))
    (n : ℕ) (Z : Matrix (Fin D) (Fin D) ℂ) :
    ((Kraus.mapLM B) ^ n) ((U : Matrix (Fin D) (Fin D) ℂ) * Z *
      (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) =
      (U : Matrix (Fin D) (Fin D) ℂ) * ((Kraus.mapLM A) ^ n) Z *
        (U : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  simpa only [physicalObservableTransfer_one] using
    physicalObservableTransfer_congruence_of_gauge U hU n
      (1 : Matrix (Cfg d n) (Cfg d n) ℂ) Z

/-- The connected contraction with left matrix `ℓ` and right matrix `ρ`, for physical
operators on independently chosen finite blocks and `n` unobserved intermediate sites.
When these matrices form a normalized positive fixed pair, this is the physical
connected correlator in arXiv:2011.12127, Section II.B.3, lines 433–441. -/
noncomputable def physicalLeftRightConnectedCorrelator (A : MPSTensor d D)
    (ℓ ρ : Matrix (Fin D) (Fin D) ℂ) (L₁ L₂ : ℕ)
    (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ)
    (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ) (n : ℕ) : ℂ :=
  Matrix.trace (ℓ * physicalObservableTransfer A L₁ X
    (((Kraus.mapLM A) ^ n) (physicalObservableTransfer A L₂ Y ρ))) -
    Matrix.trace (ℓ * physicalObservableTransfer A L₁ X ρ) *
      Matrix.trace (ℓ * physicalObservableTransfer A L₂ Y ρ)

/-- A pure invertible bond gauge preserves the physical connected contraction when
the left and right matrices are transported by inverse congruence and congruence.
This is the gauge independence of the left-right contraction in
arXiv:2011.12127, Section II.B.3, lines 433–441; the identity itself needs no
fixed-point, positivity, or normalization assumptions. -/
theorem physicalLeftRightConnectedCorrelator_eq_of_gauge
    {A B : MPSTensor d D} (U : (Matrix (Fin D) (Fin D) ℂ)ˣ)
    (hU : ∀ i, B i = (U : Matrix (Fin D) (Fin D) ℂ) * A i *
      (↑U⁻¹ : Matrix (Fin D) (Fin D) ℂ))
    (ℓ ρ : Matrix (Fin D) (Fin D) ℂ) (L₁ L₂ : ℕ)
    (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ)
    (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ) (n : ℕ) :
    physicalLeftRightConnectedCorrelator B
      ((↑U⁻¹ : Matrix (Fin D) (Fin D) ℂ)ᴴ * ℓ *
        (↑U⁻¹ : Matrix (Fin D) (Fin D) ℂ))
      ((U : Matrix (Fin D) (Fin D) ℂ) * ρ * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ)
      L₁ L₂ X Y n = physicalLeftRightConnectedCorrelator A ℓ ρ L₁ L₂ X Y n := by
  simp only [physicalLeftRightConnectedCorrelator,
    physicalObservableTransfer_congruence_of_gauge U hU,
    transferMap_pow_congruence_of_gauge U hU, trace_inverseCongruence_mul_congruence]

/-- With identity left matrix and a trace-one right fixed state, the left-right
contraction equals the centered trace-preserving expression at every separation.
This is the canonical-gauge form of arXiv:2011.12127, Section II.B.3, lines 433–441. -/
theorem physicalLeftRightConnectedCorrelator_one
    (A : MPSTensor d D) (ρ : Matrix (Fin D) (Fin D) ℂ)
    (hTr : Matrix.trace ρ = 1) (hTP : ∑ i, (A i)ᴴ * A i = 1)
    (hFix : Kraus.mapLM A ρ = ρ) (L₁ L₂ : ℕ)
    (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ)
    (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ) (n : ℕ) :
    physicalLeftRightConnectedCorrelator A 1 ρ L₁ L₂ X Y n =
      physicalConnectedCorrelator A ρ (by simp [hTr]) L₁ L₂ X Y n := by
  simpa only [physicalLeftRightConnectedCorrelator, Matrix.one_mul] using
    (physicalConnectedCorrelator_eq_twoPoint_sub A ρ (by simp [hTr]) hTr hTP hFix
      L₁ L₂ X Y n).symm

end MPSTensor

end PhysicalObservableGauge

section PhysicalCorrelationGauge

/-!
## Decay of physical correlations in an arbitrary normal representation

A normal tensor has positive definite left and right transfer fixed matrices
whose trace pairing is one. These matrices define the connected physical
correlation by the left-right contraction. Passing to a trace-preserving bond
gauge preserves this contraction and supplies one geometric decay rate for
all finite supports, including adjacent observables.

Normality already includes spectral-radius-one normalization; the bond gauge
in this argument introduces no scalar rescaling.

### References

- arXiv:2011.12127, Section II.B.3, lines 433–441.
-/

open scoped Matrix BigOperators ComplexOrder NNReal ENNReal
namespace MPSTensor
variable {d D : ℕ}

private theorem gauge_left_posDef (U : GL (Fin D) ℂ) :
    ((U : Matrix (Fin D) (Fin D) ℂ)ᴴ * (U : Matrix (Fin D) (Fin D) ℂ)).PosDef := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_one] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (Units.isUnit U)).mpr
      (Matrix.PosDef.one : (1 : Matrix (Fin D) (Fin D) ℂ).PosDef)

private theorem gauge_right_posDef (U : GL (Fin D) ℂ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    ((↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ) * ρ * (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ)ᴴ).PosDef := by
  simpa only [Matrix.star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff (Units.isUnit U⁻¹)).mpr hρ

private theorem gauge_pair_trace (U : GL (Fin D) ℂ) (ρ : Matrix (Fin D) (Fin D) ℂ) :
    Matrix.trace (((U : Matrix (Fin D) (Fin D) ℂ)ᴴ * (U : Matrix (Fin D) (Fin D) ℂ)) *
      ((↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ) * ρ *
        (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ)ᴴ)) = ρ.trace := by
  simp only [← Matrix.mul_assoc, Units.mul_inv_cancel_right]
  rw [Matrix.trace_mul_cycle, ← Matrix.conjTranspose_mul, Units.mul_inv,
    Matrix.conjTranspose_one, Matrix.one_mul]

private theorem gauge_right_fixedPoint {A B : MPSTensor d D} (U : GL (Fin D) ℂ)
    (hU : ∀ i, B i = (U : Matrix (Fin D) (Fin D) ℂ) * A i * (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ))
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hFix : Kraus.mapLM B ρ = ρ) :
    Kraus.mapLM A
      ((↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ) * ρ * (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ)ᴴ) =
      (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ) * ρ * (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
  have hB : B = fun i => (U : Matrix (Fin D) (Fin D) ℂ) * A i *
      (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ) := funext hU
  have h := Kraus.transferMap_gauge_conj A U ρ
  rw [← Matrix.GeneralLinearGroup.coe_inv, ← hB, hFix] at h
  have h' := congrArg (fun Z => (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ) * Z *
    (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ)ᴴ) h
  simpa only [Matrix.mul_assoc, Units.inv_mul_cancel_left, ← Matrix.conjTranspose_mul,
    Units.inv_mul, Matrix.conjTranspose_one, Matrix.mul_one] using h'.symm

private theorem gauge_left_fixedPoint {A B : MPSTensor d D} (U : GL (Fin D) ℂ)
    (hU : ∀ i, B i = (U : Matrix (Fin D) (Fin D) ℂ) * A i * (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ))
    (hTP : ∑ i, (B i)ᴴ * B i = 1) :
    Kraus.mapLM (fun i => (A i)ᴴ)
      ((U : Matrix (Fin D) (Fin D) ℂ)ᴴ * (U : Matrix (Fin D) (Fin D) ℂ)) =
      (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * (U : Matrix (Fin D) (Fin D) ℂ) := by
  classical
  have hUA (i : Fin d) : (U : Matrix (Fin D) (Fin D) ℂ) * A i =
      B i * (U : Matrix (Fin D) (Fin D) ℂ) := by
    rw [hU i]
    simp only [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hUAh (i : Fin d) := congrArg Matrix.conjTranspose (hUA i)
  simp only [Matrix.conjTranspose_mul] at hUAh
  calc
    _ = ∑ i, ((U : Matrix (Fin D) (Fin D) ℂ)ᴴ * (B i)ᴴ) *
        (B i * (U : Matrix (Fin D) (Fin D) ℂ)) := by
      simp only [Kraus.transferMap_apply, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_assoc, hUAh]
      simp only [Matrix.mul_assoc, hUA]
    _ = (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * (∑ i, (B i)ᴴ * B i) *
        (U : Matrix (Fin D) (Fin D) ℂ) := by
      simp only [Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul]
    _ = _ := by rw [hTP, Matrix.mul_one]

/-- A normal tensor with leading transfer eigenvalue one has a trace-preserving
representative and positive left/right
fixed matrices whose physical connected contractions agree at every separation.
This packages the existing gauge transport independently of any decay estimate.

Source: arXiv:2011.12127, Section II.B.3, source lines 433–441.
The Jordan correction is documented in
`docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`. -/
theorem _root_.MPTensor.IsNormalTensor.exists_physicalCorrelation_normalGauge
    {A : MPSTensor d D} (hNormal : IsNormalTensor A) :
    ∃ B : MPSTensor d D, ∃ ρB ℓ ρ : Matrix (Fin D) (Fin D) ℂ,
      GaugeEquiv A B ∧ IsNormalTensor B ∧ (∑ i, (B i)ᴴ * B i = 1) ∧
      ρB.PosDef ∧ Kraus.mapLM B ρB = ρB ∧ Matrix.trace ρB = 1 ∧
      ℓ.PosDef ∧ ρ.PosDef ∧ Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ ∧
      Kraus.mapLM A ρ = ρ ∧ Matrix.trace (ℓ * ρ) = 1 ∧
      ∀ (L₁ L₂ : ℕ) (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ)
        (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ) (n : ℕ),
        physicalLeftRightConnectedCorrelator A ℓ ρ L₁ L₂ X Y n =
          physicalLeftRightConnectedCorrelator B 1 ρB L₁ L₂ X Y n := by
  obtain ⟨B, _, ρB, hG, -, -, hTP, hρB, hFix, hTr⟩ := hNormal.exists_normalGauge
  have hNormalB := hNormal.of_gaugeEquiv hG.symm
  obtain ⟨U, hU⟩ := hG
  have hU' : ∀ i, B i = (U : Matrix (Fin D) (Fin D) ℂ) * A i *
      (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ) := by
    simpa only [Matrix.GeneralLinearGroup.coe_inv] using hU
  let ℓ := (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * (U : Matrix (Fin D) (Fin D) ℂ)
  let ρ := (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ) * ρB *
    (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ)ᴴ
  have hℓ : (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ)ᴴ * ℓ *
      (↑(U⁻¹) : Matrix (Fin D) (Fin D) ℂ) = 1 := by
    simp only [ℓ, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
      ← Matrix.conjTranspose_mul, Matrix.conjTranspose_one]
  have hρ : (U : Matrix (Fin D) (Fin D) ℂ) * ρ * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ = ρB := by
    simp only [ρ, Matrix.mul_assoc, Units.mul_inv_cancel_left,
      ← Matrix.conjTranspose_mul, Units.mul_inv, Matrix.conjTranspose_one, Matrix.mul_one]
  refine ⟨B, ρB, ℓ, ρ, ⟨U, hU⟩, hNormalB, hTP, hρB, hFix, hTr,
    gauge_left_posDef U, gauge_right_posDef U ρB hρB,
    gauge_left_fixedPoint U hU' hTP, gauge_right_fixedPoint U hU' ρB hFix,
    (gauge_pair_trace U ρB).trans hTr, ?_⟩
  intro L₁ L₂ X Y n
  rw [← physicalLeftRightConnectedCorrelator_eq_of_gauge U hU' ℓ ρ L₁ L₂ X Y n, hℓ, hρ]

/-- A normal tensor admits positive left and right transfer fixed matrices with
trace pairing one, and one rate strictly below one controls every connected
physical correlation on independently chosen finite supports.

Reference: arXiv:2011.12127, Section II.B.3, lines 433–441. Normality includes
the source's leading-eigenvalue normalization. No trace-preserving gauge is
assumed for the given tensor. -/
theorem _root_.MPTensor.IsNormalTensor.exists_physicalLeftRightCorrelation_decay
    {A : MPSTensor d D} (hNormal : IsNormalTensor A) :
    ∃ ℓ ρ : Matrix (Fin D) (Fin D) ℂ,
      ℓ.PosDef ∧ ρ.PosDef ∧ Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ ∧
      Kraus.mapLM A ρ = ρ ∧ Matrix.trace (ℓ * ρ) = 1 ∧
      ∃ rate : ℝ≥0, 0 < rate ∧ rate < 1 ∧
        ∀ (L₁ L₂ : ℕ) (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ)
          (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ),
          ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
            ‖physicalLeftRightConnectedCorrelator A ℓ ρ L₁ L₂ X Y n‖ ≤
              C * (rate : ℝ) ^ n := by
  obtain ⟨B, ρB, ℓ, ρ, -, hNormalB, hTP, hρB, hFix, hTr,
    hℓ, hρ, hLeft, hRight, hPair, hCorr⟩ := hNormal.exists_physicalCorrelation_normalGauge
  obtain ⟨rate, hRate, hRate1, hBound⟩ :=
    exists_rate_physicalConnectedCorrelator_le_geometric hNormalB hTP hρB.posSemidef hTr hFix
  have hRate0 : 0 < rate := by
    have h : (0 : ℝ≥0∞) < (rate : ℝ≥0∞) := lt_of_le_of_lt bot_le hRate
    exact_mod_cast h
  refine ⟨ℓ, ρ, hℓ, hρ, hLeft, hRight, hPair, rate, hRate0, hRate1, ?_⟩
  intro L₁ L₂ X Y
  obtain ⟨C, hC, hCn⟩ := hBound L₁ L₂ X Y
  refine ⟨C, hC, fun n => ?_⟩
  rw [hCorr, physicalLeftRightConnectedCorrelator_one B ρB hTr hTP hFix]
  exact hCn n
end MPSTensor

end PhysicalCorrelationGauge

section PhysicalCorrelationExpansion

/-!
## Jordan-aware physical correlation expansion for normal tensors

Normality with leading transfer eigenvalue one supplies subleading eigenvalues
of modulus strictly below one.
The physical correlator is expanded at every separation as polynomial-weighted
nonzero exponentials plus a finite zero-eigenvalue transient. The arbitrary
bond-basis theorem constructs the positive left/right fixed pair and uses the
existing exact gauge invariance of physical insertions.
-/

open scoped Matrix BigOperators ComplexOrder Polynomial

namespace MPSTensor

private theorem transfer_eigenvalue_of_complement_ne_zero {d D : ℕ}
    (A : MPSTensor d D) (hTP : ∑ i, (A i)ᴴ * A i = 1)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (htr : Matrix.trace ρ ≠ 0)
    {μ : ℂ} (hμ : μ ≠ 0)
    (hEig : Module.End.HasEigenvalue (Kraus.mapLM A - fixedPointProj ρ htr) μ) :
    Module.End.HasEigenvalue (Kraus.mapLM A) μ := by
  obtain ⟨v, hv⟩ := hEig.exists_hasEigenvector
  have hEv := Module.End.mem_eigenspace_iff.mp hv.1
  have hPtr : Matrix.trace (fixedPointProj ρ htr v) = Matrix.trace v := by
    change Matrix.trace ((Matrix.trace v / Matrix.trace ρ) • ρ) = Matrix.trace v
    rw [Matrix.trace_smul, smul_eq_mul, div_mul_cancel₀ _ htr]
  have ht := congrArg Matrix.trace hEv
  rw [LinearMap.sub_apply, Matrix.trace_sub,
    Kraus.isTracePreservingMap_mapLM_of_isTP A hTP v, hPtr, sub_self,
    Matrix.trace_smul, smul_eq_mul] at ht
  have hvtr : Matrix.trace v = 0 := (mul_eq_zero.mp ht.symm).resolve_left hμ
  have hAev : Kraus.mapLM A v = μ • v := by
    change Kraus.mapLM A v - (Matrix.trace v / Matrix.trace ρ) • ρ = μ • v at hEv
    simpa only [hvtr, zero_div, zero_smul, sub_zero] using hEv
  exact hasEigenvalue_of_eigenvector_eq _ μ v hAev hv.2

/-- In trace-preserving gauge, a normal tensor has an all-separation physical
Jordan expansion whose nonzero frequencies are genuine subleading transfer
eigenvalues. The zero-eigenvalue transient vanishes by the squared bond
dimension, and each polynomial has degree below its maximal Jordan-block size.

Source: arXiv:2011.12127, Section II.B.3, source lines 433–441.
The Jordan correction is documented in
`docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`. -/
theorem physicalConnectedCorrelator_exists_normal_jordan_expansion {d D : ℕ}
    {A : MPSTensor d D} (hNormal : IsNormalTensor A)
    (hTP : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hTr : Matrix.trace ρ = 1) (hFix : Kraus.mapLM A ρ = ρ)
    (L₁ L₂ : ℕ) (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ)
    (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ) :
    let htr : Matrix.trace ρ ≠ 0 := by simp [hTr]
    let T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) := Kraus.mapLM A - fixedPointProj ρ htr
    ∃ s : Finset ℂ, ∃ p : ℂ → Polynomial ℂ, ∃ t : ℕ → ℂ,
      0 ∉ s ∧ (∀ μ ∈ s, Module.End.HasEigenvalue (Kraus.mapLM A) μ ∧ ‖μ‖ < 1) ∧
      (∀ μ ∈ s, (p μ).degree < (T.maxGenEigenspaceIndex μ : WithBot ℕ)) ∧
      (∀ n, D ^ 2 ≤ n → t n = 0) ∧
      ∀ n, physicalConnectedCorrelator A ρ htr L₁ L₂ X Y n =
        t n + ∑ μ ∈ s, (p μ).eval (n : ℂ) * μ ^ n := by
  classical
  let : NeZero D := ⟨hNormal.bondDim_ne_zero⟩
  dsimp only
  let htr : Matrix.trace ρ ≠ 0 := by simp [hTr]
  let T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) := Kraus.mapLM A - fixedPointProj ρ htr
  obtain ⟨s, p, t, hs0, hs, hp, ht, hsum⟩ :=
    physicalConnectedCorrelator_exists_jordan_expansion A ρ htr L₁ L₂ X Y
  refine ⟨s, p, t, hs0, ?_, hp, ?_, hsum⟩
  · intro μ hμ
    have hμ0 : μ ≠ 0 := fun h => hs0 (h ▸ hμ)
    have hρ0 : ρ ≠ 0 := by intro h; simp [h] at hTr
    exact ⟨transfer_eigenvalue_of_complement_ne_zero A hTP ρ htr hμ0 (hs μ hμ),
      compl_eigenvalue_norm_lt_one_of_primitive_of_irreducible_channel _
        (Kraus.isChannel_mapLM A hTP)
        (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hNormal.no_invariant_proj)
        ρ hFix hρ0 htr hNormal.primitive_transfer μ (hs μ hμ)⟩
  · intro n hn
    apply ht n
    have hk : T.maxGenEigenspaceIndex 0 ≤ D ^ 2 := by
      simpa [Module.finrank_matrix, pow_two] using T.maxUnifEigenspaceIndex_le_finrank 0
    exact hk.trans hn

/-- Every normal tensor with leading transfer eigenvalue one admits positive
normalized left/right fixed matrices
for which every finite-support physical connected correlator has an exact
Jordan expansion, without a trace-preserving hypothesis on the original
representation. A single canonical representative supplies the sharp Jordan
indices for all supports and observables.

Source: arXiv:2011.12127, Section II.B.3, source lines 433–441.
The Jordan correction is documented in
`docs/paper-gaps/cpgsv21_correlator_diagonalizable_expansion.tex`. -/
theorem _root_.MPTensor.IsNormalTensor.exists_physicalLeftRightCorrelation_jordan_expansion
    {d D : ℕ} {A : MPSTensor d D} (hNormal : IsNormalTensor A) :
    ∃ ℓ ρ : Matrix (Fin D) (Fin D) ℂ,
      ℓ.PosDef ∧ ρ.PosDef ∧ Kraus.mapLM (fun i => (A i)ᴴ) ℓ = ℓ ∧
      Kraus.mapLM A ρ = ρ ∧ Matrix.trace (ℓ * ρ) = 1 ∧
      ∃ B : MPSTensor d D, ∃ ρB : Matrix (Fin D) (Fin D) ℂ,
        ∃ htrB : Matrix.trace ρB ≠ 0, GaugeEquiv A B ∧ IsNormalTensor B ∧ (∑ i, (B i)ᴴ * B i = 1) ∧
        ρB.PosDef ∧ Kraus.mapLM B ρB = ρB ∧ Matrix.trace ρB = 1 ∧
        ∀ (L₁ L₂ : ℕ) (X : Matrix (Cfg d L₁) (Cfg d L₁) ℂ)
          (Y : Matrix (Cfg d L₂) (Cfg d L₂) ℂ),
          let T : Module.End ℂ (Matrix (Fin D) (Fin D) ℂ) :=
            Kraus.mapLM B - fixedPointProj ρB htrB
          ∃ s : Finset ℂ, ∃ p : ℂ → Polynomial ℂ, ∃ t : ℕ → ℂ,
            0 ∉ s ∧
            (∀ μ ∈ s, Module.End.HasEigenvalue (Kraus.mapLM A) μ ∧ ‖μ‖ < 1) ∧
            (∀ μ ∈ s, (p μ).degree < (T.maxGenEigenspaceIndex μ : WithBot ℕ)) ∧
            (∀ n, D ^ 2 ≤ n → t n = 0) ∧
            ∀ n, physicalLeftRightConnectedCorrelator A ℓ ρ L₁ L₂ X Y n =
              t n + ∑ μ ∈ s, (p μ).eval (n : ℂ) * μ ^ n := by
  obtain ⟨B, ρB, ℓ, ρ, hG, hNormalB, hTP, hρB, hFix, hTr,
    hℓ, hρ, hLeft, hRight, hPair, hCorr⟩ := hNormal.exists_physicalCorrelation_normalGauge
  refine ⟨ℓ, ρ, hℓ, hρ, hLeft, hRight, hPair,
    B, ρB, (by simp [hTr]), hG, hNormalB, hTP, hρB, hFix, hTr, ?_⟩
  intro L₁ L₂ X Y
  obtain ⟨s, p, t, hs0, hs, hp, ht, hsum⟩ :=
    physicalConnectedCorrelator_exists_normal_jordan_expansion
      hNormalB hTP hTr hFix L₁ L₂ X Y
  refine ⟨s, p, t, hs0, ?_, hp, ht, ?_⟩
  · intro μ hμ
    exact ⟨(hasEigenvalue_transferMap_iff_of_gaugeEquiv hG μ).mpr (hs μ hμ).1,
      (hs μ hμ).2⟩
  · intro n
    rw [hCorr, physicalLeftRightConnectedCorrelator_one B ρB hTr hTP hFix]
    exact hsum n

end MPSTensor

end PhysicalCorrelationExpansion
