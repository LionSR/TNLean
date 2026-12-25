/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Correlation.StringOrderDefs
public import QICLean.Channel.Irreducible.Ergodicity
public import QICLean.Channel.Irreducible.InvariantProjection
public import QICLean.Channel.KrausMap.KrausGauge
public import TNLean.MPS.Tensor.Defs
public import QICLean.Channel.Irreducible.KrausGauge
public import QICLean.Channel.KrausMap.KrausFreedom
public import QICLean.Kraus.Transfer
public import QICLean.Channel.Irreducible.AdjointFamily
public import QICLean.Channel.KrausMap.KrausMap
public import QICLean.Channel.KrausMap.KrausRepresentation
import TNLean.MPS.Tensor.Gauge.TPGauge
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.Transfer.Spectrum.TransferOperatorGapNT
import QICLean.Algebra.Unitary.MatrixIsometryEntries
import QICLean.Channel.Irreducible.CollatzWielandt

/-!
# String order: peripheral rigidity of the twisted transfer map

The auxiliary proofs in this module
support the main string-order equivalence theorems:
the eigenvalue bound and peripheral rigidity of the twisted transfer map,
normalization of gauge-phase intertwiners to unitary form, and
boundary-state invariance `V† Λ V = Λ`.

## Contents

* `twistedTransfer_eigenvalue_norm_le_one` — the twisted eigenvalue bound
* `twistedTransfer_modulus_one_implies_gaugePhase_of_irreducible` — peripheral rigidity
* `Kraus.mapLM_tpGauge_eq_similarityMap` — similarity transform of the transfer map
* `Kraus.isPrimitive_mapLM_tpGauge_iff` — invariance of primitivity under the
  Perron gauge
* `virtualUnitary_of_gaugePhaseEquiv_twisted` — normalization of a gauge-phase
  intertwiner to a unitary
* `boundaryState_invariant_of_virtualUnitary` — boundary-state invariance `V† Λ V = Λ`

## References

* Pérez-García, Wolf, Sanz, Verstraete, Cirac, arXiv:0802.0447 (PRL 2008)
-/

@[expose] public section

open MPTensor Matrix

open scoped Matrix BigOperators ComplexOrder MatrixOrder TNOperatorSpace

namespace MPSTensor

variable {d D : ℕ}

/-- Unitary physical mixing can be inverted by conjugating its coefficients. -/
lemma unitary_mix_inverse
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : uᴴ * u = 1)
    (k : Fin d) :
    ∑ i : Fin d, (starRingEnd ℂ) (u i k) • (∑ j : Fin d, u i j • A j) = A k := by
  have hcoeff :
      ∀ j : Fin d,
        ∑ i : Fin d, (starRingEnd ℂ) (u i k) * u i j = if k = j then 1 else 0 := by
    intro j
    exact Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one u hu k j
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hcoeff]
  simp

/-- If the twisted companion family is gauge-phase equivalent to a tensor with
irreducible transfer map, its gauge can be normalized to a unitary. This gives
the phased virtual symmetry relation of arXiv:0802.0447, Lemma 1. -/
theorem virtualUnitary_of_gaugePhaseEquiv_twisted_of_irreducible
    (A : MPSTensor d D)
    (hIrrA : IsIrreducibleMap (Kraus.mapLM A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
    (hGauge : GaugePhaseEquiv A (twistedMixedCompanion A u)) :
    ∃ V : Matrix (Fin D) (Fin D) ℂ, ∃ μ : ℂ,
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ ‖μ‖ = 1 ∧
      ∀ i : Fin d,
        ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ) := by
  obtain rfl | hD := eq_or_ne D 0
  · exact ⟨1, 1, by simp, by simp, by simp, fun _ ↦ Subsingleton.elim _ _⟩
  have : NeZero D := ⟨hD⟩
  obtain ⟨X, ζ, hζ, hX⟩ := hGauge
  have hB : Kraus.mapLM (twistedMixedCompanion A u) = Kraus.mapLM A :=
    LinearMap.ext (transferMap_twistedMixedCompanion_eq A u hu)
  obtain ⟨U, -, -, -, hζ1, hU⟩ := exists_unitaryConj_of_gaugePhase_data_of_unital_irreducible
    X ζ hζ hX hNorm (hB ▸ hNorm) (hB ▸ hIrrA)
  have hUU : (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  refine ⟨(U : Matrix (Fin D) (Fin D) ℂ)ᴴ, ζ⁻¹, by simpa using hUU,
    by simpa using mul_eq_one_comm.mp hUU, by simp [hζ1], fun i ↦ ?_⟩
  -- Undo the unitary physical action, then the virtual conjugation.
  have hA : A i = ζ • ((U : Matrix (Fin D) (Fin D) ℂ) * (∑ j, u i j • A j) *
      (U : Matrix (Fin D) (Fin D) ℂ)ᴴ) := by
    rw [← unitary_mix_inverse A uᴴ (by simpa using hu) i]
    simp only [Matrix.conjTranspose_apply, starRingEnd_apply, star_star]
    change ∑ j, u i j • twistedMixedCompanion A u j = _
    simp [hU, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul, smul_comm ζ]
  rw [hA]
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hζ, one_smul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one,
    ← Matrix.mul_assoc, hUU, Matrix.one_mul]

/-- An injective tensor admits a unitary representative of a twisted gauge-phase
equivalence.
Source: arXiv:0802.0447, Lemma 1, lines 189–239. -/
theorem virtualUnitary_of_gaugePhaseEquiv_twisted
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
    (hGauge : GaugePhaseEquiv A (twistedMixedCompanion A u)) :
    ∃ V : Matrix (Fin D) (Fin D) ℂ, ∃ μ : ℂ,
      V * Vᴴ = 1 ∧ Vᴴ * V = 1 ∧ ‖μ‖ = 1 ∧
      ∀ i : Fin d,
        ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ) :=
  virtualUnitary_of_gaugePhaseEquiv_twisted_of_irreducible
    A (Kraus.injective_implies_irreducibleCP A hA) u hu hNorm hGauge

/-- A phased virtual symmetry immediately produces a peripheral eigenvector of the
twisted transfer map. -/
theorem twistedTransfer_eigen_of_virtualUnitary
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (V : Matrix (Fin D) (Fin D) ℂ)
    (μ : ℂ)
    (hNorm : Kraus.mapLM A 1 = 1)
    (hV : V * Vᴴ = 1)
    (hC1μ : ∀ i : Fin d,
      ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ)) :
    twistedTransferMap A u V = μ • V := by
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.mp hV
  calc twistedTransferMap A u V
      = ∑ i : Fin d, (∑ j : Fin d, u i j • A j) * V * (A i)ᴴ := by
          rw [twistedTransferMap_apply, Finset.sum_comm]
          simp [Finset.sum_mul, Matrix.mul_assoc]
    _ = μ • (V * Kraus.mapLM A 1) := by
          simp [hC1μ, Matrix.mul_assoc, Finset.smul_sum, Matrix.mul_sum, hV']
    _ = μ • V := by rw [hNorm, Matrix.mul_one]

/-- A phased virtual symmetry of a tensor with irreducible transfer map preserves
its stationary boundary state. This is the conclusion `V† Λ V = Λ` of
arXiv:0802.0447, Lemma 1. -/
theorem boundaryState_invariant_of_virtualUnitary_of_irreducible
    (A : MPSTensor d D)
    (hIrrA : IsIrreducibleMap (Kraus.mapLM A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (V : Matrix (Fin D) (Fin D) ℂ)
    (μ : ℂ)
    (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (hμ : ‖μ‖ = 1)
    (hC1μ : ∀ i : Fin d,
      ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ)) :
    Vᴴ * Λ * V = Λ := by
  obtain rfl | hD := eq_or_ne D 0
  · exact Subsingleton.elim _ _
  have : NeZero D := ⟨hD⟩
  -- The adjoint map is unchanged by the physical unitary, which acts as conjugation by `V`.
  have hrot : Kraus.mapLM (fun i ↦ (μ • (V * A i * Vᴴ))ᴴ) = Kraus.mapLM fun i ↦ (A i)ᴴ := by
    have h : (fun i ↦ μ • (V * A i * Vᴴ)) = twistedMixedCompanion A uᴴ := by
      ext1 i; simp [← hC1μ, twistedMixedCompanion]
    rw [← Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose, h,
      LinearMap.ext (transferMap_twistedMixedCompanion_eq A uᴴ
        (by simpa using mul_eq_one_comm.1 hu)),
      Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose]
  have hfix : Kraus.mapLM (fun i ↦ (A i)ᴴ) (Vᴴ * Λ * V) = Vᴴ * Λ * V := by
    have hμ2 : μ * starRingEnd ℂ μ = 1 := by simp [Complex.mul_conj', hμ]
    have h : V * Kraus.mapLM (fun i ↦ (A i)ᴴ) (Vᴴ * Λ * V) * Vᴴ = Λ := by
      rw [← hrot] at hΛfix
      conv_rhs => rw [← hΛfix]
      simp [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, smul_smul, hμ2]
    calc _ = Vᴴ * V * Kraus.mapLM (fun i ↦ (A i)ᴴ) (Vᴴ * Λ * V) * (Vᴴ * V) := by simp [hV']
      _ = _ := by
        conv_rhs => rw [← h]
        simp only [Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := eigenvector_eq_smul_of_irreducible_positive _
    (Kraus.isPositiveMap_mapLM (fun i => (A i)ᴴ))
    (Kraus.isIrreducibleMap_mapLM_conjTranspose A hIrrA)
    (r := 1) zero_le_one hΛpos (by simpa using hΛfix) (by simpa using hfix)
  have h1 : c = 1 := by
    simpa [Matrix.trace_mul_cycle, hV, hΛtr] using (congrArg Matrix.trace hc).symm
  rw [hc, h1, one_smul]

/-- A phased virtual symmetry of an injective tensor preserves its stationary
boundary state.
Source: arXiv:0802.0447, Lemma 1, lines 189–239. -/
theorem boundaryState_invariant_of_virtualUnitary
    (A : MPSTensor d D)
    (hA : Kraus.IsInjective A)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (Λ : Matrix (Fin D) (Fin D) ℂ)
    (hΛpos : Λ.PosDef) (hΛtr : Matrix.trace Λ = 1)
    (hΛfix : Kraus.mapLM (fun i => (A i)ᴴ) Λ = Λ)
    (V : Matrix (Fin D) (Fin D) ℂ)
    (μ : ℂ)
    (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (hμ : ‖μ‖ = 1)
    (hC1μ : ∀ i : Fin d,
      ∑ j : Fin d, u i j • A j = μ • (V * A i * Vᴴ)) :
    Vᴴ * Λ * V = Λ :=
  boundaryState_invariant_of_virtualUnitary_of_irreducible
    A (Kraus.injective_implies_irreducibleCP A hA) u hu Λ hΛpos hΛtr hΛfix
    V μ hV hV' hμ hC1μ

/-! ### Twisted-transfer eigenvalue bound and irreducible rigidity -/

/-- The trace adjoint of the mixed transfer map of `A` and `B` is the mixed transfer map of the
conjugate-transposed families, in the opposite order. -/
private theorem traceAdjointMap_mixedMapLM (A B : MPSTensor d D) :
    Matrix.traceAdjointMap (Kraus.mixedMapLM A B) =
      Kraus.mixedMapLM (fun i ↦ (B i)ᴴ) (fun i ↦ (A i)ᴴ) := by
  refine LinearMap.ext fun Y ↦ Matrix.ext_iff_trace_mul_right.2 fun X ↦ ?_
  rw [Matrix.trace_traceAdjointMap_mul]
  simp only [Kraus.mixedMapLM_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
    Matrix.conjTranspose_conjTranspose]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The conjugate transpose of a unital family is trace preserving. -/
private theorem isTP_conjTranspose {A : MPSTensor d D} (h : Kraus.mapLM A 1 = 1) :
    Kraus.IsTP fun i ↦ (A i)ᴴ := by
  simpa [Kraus.IsTP] using h

/-- An eigenvalue of the twisted transfer map of `A` is an eigenvalue of the mixed transfer map of
the conjugate-transposed companion and the conjugate transpose of `A`. For unital `A` both
families are trace preserving. -/
private theorem exists_conjTranspose_eigenvector_of_twistedTransfer (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ) (ev : ℂ) (V : Matrix (Fin D) (Fin D) ℂ) (hV : V ≠ 0)
    (hEig : twistedTransferMap A u V = ev • V) :
    ∃ Y : Matrix (Fin D) (Fin D) ℂ, Y ≠ 0 ∧
      Kraus.mixedMapLM (fun i ↦ (twistedMixedCompanion A u i)ᴴ) (fun i ↦ (A i)ᴴ) Y = ev • Y := by
  rw [twistedTransferMap_eq_mixedTransfer] at hEig
  have h := (Matrix.traceAdjointMap_hasEigenvalue_iff _ ev).2
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hEig, hV⟩)
  rw [traceAdjointMap_mixedMapLM] at h
  obtain ⟨Y, hY, hY0⟩ := h.exists_hasEigenvector
  exact ⟨Y, hY0, Module.End.mem_eigenspace_iff.1 hY⟩

/-- Every eigenvalue of a unital tensor's twisted transfer map has modulus at most one
(arXiv:0802.0447, Lemma 1; neither injectivity nor irreducibility is needed). The twisted
companion is unital as well, so the trace adjoint of the twisted transfer map is the mixed
transfer map of two trace-preserving families, whose eigenvalues have modulus at most one. -/
theorem twistedTransfer_eigenvalue_norm_le_one
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
    (ev : ℂ) (V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ≠ 0)
    (hEig : twistedTransferMap A u V = ev • V) :
    ‖ev‖ ≤ 1 := by
  obtain ⟨Y, hY0, hY⟩ := exists_conjTranspose_eigenvector_of_twistedTransfer A u ev V hV hEig
  exact Kraus.eigenvalue_norm_le_one_mixedMapLM_of_isTP _ _
    (isTP_conjTranspose ((transferMap_twistedMixedCompanion_eq A u hu 1).trans hNorm))
    (isTP_conjTranspose hNorm) ev
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hY, hY0⟩)

/-- For a unital irreducible tensor, a modulus-one twisted-transfer eigenvalue
forces the twisted companion tensor to be gauge-phase equivalent to the original
tensor (arXiv:0802.0447, Lemma 1). The adjoint families of the two tensors are irreducible and
trace-preserving, and their mixed transfer map is the transpose of the twisted one, so it has the
same eigenvalue; mixed-transfer rigidity applies to them. -/
theorem twistedTransfer_modulus_one_implies_gaugePhase_of_irreducible
    (A : MPSTensor d D)
    (hIrrA : IsIrreducibleMap (Kraus.mapLM A))
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
    (ev : ℂ) (V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ≠ 0)
    (hEig : twistedTransferMap A u V = ev • V)
    (hev : ‖ev‖ = 1) :
    GaugePhaseEquiv A (twistedMixedCompanion A u) := by
  obtain rfl | hD := eq_or_ne D 0
  · exact absurd (Subsingleton.elim V 0) hV
  have : NeZero D := ⟨hD⟩
  let B := twistedMixedCompanion A u
  have hB : Kraus.mapLM B = Kraus.mapLM A :=
    LinearMap.ext (transferMap_twistedMixedCompanion_eq A u hu)
  obtain ⟨Y, hY0, hY⟩ := exists_conjTranspose_eigenvector_of_twistedTransfer A u ev V hV hEig
  obtain ⟨Z, Zinv, μ, h1, h2, hμ, hZ⟩ :=
    Kraus.modulus_one_mixedMapLM_eigenvector_implies_gauge_of_irreducible_TP _ _ Y ev
      (Kraus.isIrreducibleMap_mapLM_conjTranspose B (hB ▸ hIrrA))
      (Kraus.isIrreducibleMap_mapLM_conjTranspose A hIrrA)
      (isTP_conjTranspose (hB ▸ hNorm)) (isTP_conjTranspose hNorm) hY hev hY0
  have hμ1 : μ * star μ = 1 := by rw [← starRingEnd_apply, Complex.mul_conj', hμ]; simp
  refine gaugePhaseEquiv_of_krausGaugePhaseEquiv ⟨Zᴴ, Zinvᴴ, μ, ?_, ?_, hμ, fun i ↦ ?_⟩
  · rw [← conjTranspose_mul, h2, conjTranspose_one]
  · rw [← conjTranspose_mul, h1, conjTranspose_one]
  · have := congrArg conjTranspose (hZ i)
    simp only [conjTranspose_mul, conjTranspose_smul, conjTranspose_conjTranspose] at this
    rw [smul_mul, this, Matrix.mul_smul, smul_smul, hμ1, one_smul]

end MPSTensor
