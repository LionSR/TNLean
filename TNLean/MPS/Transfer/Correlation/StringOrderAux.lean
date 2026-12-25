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
import QICLean.Channel.Schwarz.RussoDye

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
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have h j : ∑ i, (starRingEnd ℂ) (u i k) * u i j = if k = j then 1 else 0 :=
    Matrix.sum_star_mul_eq_ite_of_conjTranspose_mul_eq_one u hu k j
  simp [← Finset.sum_smul, h]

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
  have hinv : ∑ i, A i * (A i)ᴴ = 1 := by simpa using hNorm
  rw [twistedTransferMap_apply, Finset.sum_comm]
  simp only [← Finset.sum_mul, ← smul_mul_assoc, hC1μ]
  have hterm i : V * A i * Vᴴ * V * (A i)ᴴ = V * (A i * (A i)ᴴ) := by
    rw [Matrix.mul_assoc _ Vᴴ, mul_eq_one_comm.mp hV, Matrix.mul_one, Matrix.mul_assoc]
  simp only [Matrix.smul_mul, hterm]
  rw [← Finset.smul_sum, ← Matrix.mul_sum, hinv, Matrix.mul_one]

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
  rcases eq_or_ne D 0 with hD | hD
  · subst hD
    simp at hΛtr
  have : NeZero D := ⟨hD⟩
  have hμμ : μ * star μ = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj', hμ]; simp
  let ρ : Matrix (Fin D) (Fin D) ℂ := V * Λ * Vᴴ
  -- The adjoint family has the same transfer map after the unitary mixing.
  have hmix : twistedMixedCompanion (fun i ↦ (A i)ᴴ) uᵀ = fun k ↦ star μ • (V * (A k)ᴴ * Vᴴ) := by
    funext k
    have := congrArg conjTranspose (hC1μ k)
    simpa [twistedMixedCompanion, Matrix.conjTranspose_sum, Matrix.mul_assoc] using this
  have hρ_fix : Kraus.mapLM (fun i ↦ (A i)ᴴ) ρ = ρ := by
    rw [← transferMap_twistedMixedCompanion_eq _ uᵀ (by
        rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
          mul_eq_one_comm.mp hu, transpose_one]) ρ, hmix]
    have hterm (k : Fin d) : (star μ • (V * (A k)ᴴ * Vᴴ)) * ρ * (star μ • (V * (A k)ᴴ * Vᴴ))ᴴ =
        V * ((A k)ᴴ * Λ * A k) * Vᴴ := by
      simp only [ρ, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, star_star,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hμμ, one_smul, Matrix.mul_assoc]
      simp only [← Matrix.mul_assoc Vᴴ V, hV', Matrix.one_mul]
    refine (Kraus.mapLM_apply _ _).trans ?_
    change ∑ k, (star μ • (V * (A k)ᴴ * Vᴴ)) * ρ * (star μ • (V * (A k)ᴴ * Vᴴ))ᴴ = ρ
    simp only [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
    rw [show ∑ k, (A k)ᴴ * Λ * A k = Λ by simpa using hΛfix]
  have hρ_tr : Matrix.trace ρ = 1 := by
    rw [show ρ = V * Λ * Vᴴ from rfl, Matrix.trace_mul_cycle, hV', Matrix.one_mul, hΛtr]
  have hIrrAdj :
      IsIrreducibleMap (Kraus.mapLM (ι := Fin d) (n := Fin D) fun i => (A i)ᴴ) :=
    Kraus.isIrreducibleMap_mapLM_conjTranspose A
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A
        (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM A hIrrA))
  rcases eigenvector_eq_smul_of_irreducible_positive
      (Kraus.mapLM (ι := Fin d) (n := Fin D) fun i => (A i)ᴴ)
      (Kraus.isPositiveMap_mapLM (fun i => (A i)ᴴ)) hIrrAdj
      (r := 1) zero_le_one hΛpos (by simpa using hΛfix) (by simpa using hρ_fix) with
    ⟨c, hρ_scalar⟩
  have hc : c = 1 := by
    rw [hρ_scalar, Matrix.trace_smul, hΛtr] at hρ_tr
    simpa using hρ_tr
  have hρ_eq : ρ = Λ := by simpa [hc] using hρ_scalar
  calc Vᴴ * Λ * V
      = Vᴴ * ρ * V := by rw [← hρ_eq]
    _ = (Vᴴ * V) * Λ * (Vᴴ * V) := by
          simp [show ρ = V * Λ * Vᴴ from rfl, Matrix.mul_assoc]
    _ = Λ := by simp [hV']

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

open scoped Matrix.Norms.L2Operator in
/-- Every eigenvalue of a unital tensor's twisted transfer map has modulus at most one
(arXiv:0802.0447, Lemma 1; neither injectivity nor irreducibility is needed). The twisted
companion is unital as well, so the block-diagonal sum of the two Kraus families defines a unital
completely positive map, a contraction for the operator norm, and its off-diagonal corner is the
twisted transfer map. -/
theorem twistedTransfer_eigenvalue_norm_le_one
    (A : MPSTensor d D)
    (u : Matrix (Fin d) (Fin d) ℂ)
    (hu : u * uᴴ = 1)
    (hNorm : Kraus.mapLM A 1 = 1)
    (ev : ℂ) (V : Matrix (Fin D) (Fin D) ℂ)
    (hV : V ≠ 0)
    (hEig : twistedTransferMap A u V = ev • V) :
    ‖ev‖ ≤ 1 := by
  let B := twistedMixedCompanion A u
  let C : Fin d → Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℂ := fun i ↦
    Matrix.fromBlocks (A i) 0 0 (B i)
  let W : Matrix (Fin D ⊕ Fin D) (Fin D ⊕ Fin D) ℂ := Matrix.fromBlocks 0 V 0 0
  have hB : Kraus.mapLM B 1 = 1 := (transferMap_twistedMixedCompanion_eq A u hu 1).trans hNorm
  have hC (P Q R S : Matrix (Fin D) (Fin D) ℂ) :
      Kraus.mapLM C (Matrix.fromBlocks P Q R S) =
        Matrix.fromBlocks (Kraus.mapLM A P) (Kraus.mixedMapLM A B Q)
          (Kraus.mixedMapLM B A R) (Kraus.mapLM B S) := by
    simp only [Kraus.mapLM_apply, Kraus.map_apply, Kraus.mixedMapLM_apply, C,
      Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.sum_apply]
  have hC1 : Kraus.mapLM C 1 = 1 := by
    rw [← Matrix.fromBlocks_one, hC, hNorm, hB, map_zero, map_zero]
  have hW : Kraus.mapLM C W = ev • W := by
    rw [hC, ← twistedTransferMap_eq_mixedTransfer, hEig, Matrix.fromBlocks_smul]
    simp
  have hW0 : 0 < ‖W‖ := norm_pos_iff.mpr fun h ↦ hV (Matrix.fromBlocks_inj.mp
    (h.trans Matrix.fromBlocks_zero.symm)).2.1
  have h := (Kraus.isCPMap_mapLM C).norm_apply_le_of_map_one_eq_one hC1 W
  rw [hW, norm_smul] at h
  exact le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm) hW0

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
  -- The adjoint families are trace-preserving and irreducible.
  have hirr (C : MPSTensor d D) (hC : Kraus.mapLM C = Kraus.mapLM A) :
      IsIrreducibleMap (Kraus.mapLM fun i ↦ (C i)ᴴ) :=
    Kraus.isIrreducibleMap_mapLM_conjTranspose C
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily C
        (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM C (hC ▸ hIrrA)))
  have htp (C : MPSTensor d D) (hC : Kraus.mapLM C = Kraus.mapLM A) :
      Kraus.IsTP fun i ↦ (C i)ᴴ := by
    simpa [Kraus.IsTP] using (Kraus.mapLM_apply C 1).symm.trans (hC ▸ hNorm)
  -- The transpose of the twisted transfer map has the same eigenvalue.
  let T := Kraus.mixedMapLM (fun i ↦ (B i)ᴴ) fun i ↦ (A i)ᴴ
  have hdual (Y : Matrix (Fin D) (Fin D) ℂ) : (T Y * V).trace = ev * (Y * V).trace := by
    have h : (T Y * V).trace = (Y * twistedTransferMap A u V).trace := by
      rw [twistedTransferMap_eq_mixedTransfer]
      simp only [T, Kraus.mixedMapLM_apply, conjTranspose_conjTranspose, Finset.sum_mul,
        Finset.mul_sum, trace_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
      simp only [B, Matrix.mul_assoc]
    rw [h, hEig, Matrix.mul_smul, trace_smul, smul_eq_mul]
  obtain ⟨Y, hY, hY0⟩ : ∃ Y, T Y = ev • Y ∧ Y ≠ 0 := by
    by_contra! h
    have hsurj :=
      (LinearMap.injective_iff_surjective (f := T - ev • LinearMap.id)).mp <|
        (injective_iff_map_eq_zero _).mpr fun Y hY ↦ h Y (sub_eq_zero.mp hY)
    obtain ⟨Y, hY⟩ := hsurj Vᴴ
    refine hV (conjTranspose_mul_self_eq_zero.mp ?_ )
    refine (Matrix.posSemidef_conjTranspose_mul_self V).trace_eq_zero_iff.mp ?_
    rw [← hY, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_mul, trace_sub,
      hdual, smul_mul, trace_smul, smul_eq_mul, sub_self]
  obtain ⟨Z, Zinv, μ, h1, h2, hμ, hZ⟩ :=
    Kraus.modulus_one_mixedMapLM_eigenvector_implies_gauge_of_irreducible_TP _ _ Y ev
      (hirr B hB) (hirr A rfl) (htp B hB) (htp A rfl) hY hev hY0
  have hμ1 : μ * star μ = 1 := by rw [← starRingEnd_apply, Complex.mul_conj', hμ]; simp
  refine gaugePhaseEquiv_of_krausGaugePhaseEquiv ⟨Zᴴ, Zinvᴴ, μ, ?_, ?_, hμ, fun i ↦ ?_⟩
  · rw [← conjTranspose_mul, h2, conjTranspose_one]
  · rw [← conjTranspose_mul, h1, conjTranspose_one]
  · have := congrArg conjTranspose (hZ i)
    simp only [conjTranspose_mul, conjTranspose_smul, conjTranspose_conjTranspose] at this
    rw [smul_mul, this, Matrix.mul_smul, smul_smul, hμ1, one_smul]

end MPSTensor
