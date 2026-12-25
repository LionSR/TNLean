/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import QICLean.Channel.Irreducible.Similarity
public import QICLean.Channel.KrausMap.KrausGauge
public import TNLean.MPS.CanonicalForm.Definitions
import QICLean.Channel.Irreducible.SpectralRadius
import QICLean.Channel.Peripheral.Spectrum.Conjugation
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral
import TNLean.MPS.Transfer.Irreducible.PerronGauge
import TNLean.MPS.Tensor.Gauge.TPGauge
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.Irreducible.KrausGauge
import QICLean.Channel.KrausMap.KrausMap

/-!
# Trace-preserving Perron gauges of normal tensors

For a normal tensor, irreducible Perron--Frobenius theory gives positive-definite
right and left eigenvectors of the transfer map.  The spectral-radius-one
normalization forces both Perron eigenvalues to be one.  Gauging with the left
eigenvector therefore gives a trace-preserving tensor without any scalar
rescaling, and peripheral primitivity and irreducibility survive this gauge.

The physical alphabet is an arbitrary finite type.

## Main statements

* `GaugeEquiv.transferMap_eq_similarityMap`: gauge-equivalent tensors have
  similar transfer maps.
* `GaugeEquiv.transferMap_comp_self_eq_smul_iff`: transfer quasi-idempotence is
  invariant under gauge equivalence.
* `IsNormalTensor.of_gaugeEquiv`: CPSV normal-tensor status is invariant under
  gauge equivalence.
* `exists_tpGauge_of_irreducible_spectralRadius_one`: an irreducible
  spectral-radius-one tensor admits a pure trace-preserving Perron gauge.
* `IsNormalTensor.exists_tpGauge`: a normal tensor admits a pure
  trace-preserving Perron gauge.
* `IsNormalTensor.exists_apply_ne_zero`: a normal tensor has a nonzero letter.

## References

* Cirac--Pérez-García--Schuch--Verstraete, arXiv:1606.00608, lines 219--235
  and 264--268.
* Pérez-García--Verstraete--Wolf--Cirac, arXiv:1708.00029, lines 313--332.
* Wolf, *Quantum Channels & Operations*, Theorem 6.3.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators Matrix.Norms.Operator ComplexOrder Kraus

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The transfer maps of gauge-equivalent tensors are related by the standard
congruence similarity of completely positive maps.

Source: arXiv:1606.00608, lines 219--223 define the transfer map and lines
264--268 give the invertible gauge relation. -/
theorem _root_.MPTensor.GaugeEquiv.transferMap_eq_similarityMap {A B : MPTensor α (Fin D)}
    (h : GaugeEquiv A B) :
    ∃ C : Matrix (Fin D) (Fin D) ℂ, C.det ≠ 0 ∧
      Kraus.mapLM (ι := α) (n := Fin D) B =
        similarityMap (D := D) C (Kraus.mapLM (ι := α) (n := Fin D) A) := by
  obtain ⟨X, hX⟩ := h
  refine ⟨((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ),
    Matrix.GeneralLinearGroup.det_ne_zero _, LinearMap.ext fun Y => ?_⟩
  have hdet : IsUnit (X : Matrix (Fin D) (Fin D) ℂ).det :=
    (Matrix.GeneralLinearGroup.det_ne_zero X).isUnit
  have hinv := Matrix.nonsing_inv_nonsing_inv _ hdet
  have hstar := Matrix.nonsing_inv_nonsing_inv (X : Matrix (Fin D) (Fin D) ℂ)ᴴ
    (by simpa [Matrix.det_conjTranspose] using hdet.star)
  simp [similarityMap, hX, hinv, hstar, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]

/-- Gauge equivalence transports quasi-idempotence of the transfer map. -/
theorem _root_.MPTensor.GaugeEquiv.transferMap_comp_self_eq_smul_iff {A B : MPTensor α (Fin D)}
    (h : GaugeEquiv A B) (c : ℂ) :
    Kraus.mapLM (ι := α) (n := Fin D) B ∘ₗ Kraus.mapLM (ι := α) (n := Fin D) B =
        c • Kraus.mapLM (ι := α) (n := Fin D) B ↔
      Kraus.mapLM (ι := α) (n := Fin D) A ∘ₗ
        Kraus.mapLM (ι := α) (n := Fin D) A =
        c • Kraus.mapLM (ι := α) (n := Fin D) A := by
  obtain ⟨C, hC, hMap⟩ := h.transferMap_eq_similarityMap
  let e := (Matrix.congruenceLinearEquiv C hC).symm.conjAlgEquiv ℂ
  have hSimilarity (E : Matrix (Fin D) (Fin D) ℂ →ₗ[ℂ]
      Matrix (Fin D) (Fin D) ℂ) :
      similarityMap (D := D) C E = e E := by
    apply LinearMap.ext
    intro X
    ext i j
    simp [e, similarityMap, LinearEquiv.conjAlgEquiv_apply, Matrix.mul_assoc]
  rw [hMap, hSimilarity]
  constructor
  · intro hPoly
    apply e.injective
    rw [← Module.End.mul_eq_comp] at hPoly ⊢
    simpa using hPoly
  · intro hPoly
    rw [← Module.End.mul_eq_comp] at hPoly ⊢
    simpa using congrArg e hPoly

section IsNormalTensor

open MPTensor.IsNormalTensor

/-- Transport normal-tensor status backward along a gauge equivalence.

The transfer maps are similar, hence have the same spectral radius and
peripheral spectrum; irreducibility is transported through the corresponding
irreducible-map similarity.

Source: arXiv:1606.00608, lines 233--235 define normal tensors and lines
264--268 give the invertible gauge relation between normal representatives. -/
theorem _root_.MPTensor.IsNormalTensor.of_gaugeEquiv {A B : MPTensor α (Fin D)}
    (hB : IsNormalTensor B) (hGauge : GaugeEquiv A B) :
    IsNormalTensor A := by
  obtain ⟨C, hC, hMap⟩ := hGauge.transferMap_eq_similarityMap
  have hIrr := Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hB.no_invariant_proj
  have hsr := hB.spectral_radius_one
  have hPrim := hB.primitive_transfer
  rw [hMap] at hIrr hsr hPrim
  exact ⟨Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM A
      ((isIrreducibleMap_similarity_iff hC).1 hIrr),
    (spectralRadius_similarityMap_eq C hC _).symm.trans hsr,
    (IsPrimitive.similarityMap_iff C hC _).1 hPrim⟩

end IsNormalTensor

/-- An irreducible tensor of spectral radius one admits a trace-preserving Perron gauge with no
scalar rescaling.

The positive-definite right and left Perron eigenvectors have the same positive eigenvalue.  The
spectral-radius-one hypothesis forces this eigenvalue to be one, so the left Perron eigenvector is
an adjoint fixed point of the original transfer map.  Gauging by its positive square root is
therefore a pure similarity, is left-canonical, and preserves irreducibility.

Source: arXiv:1708.00029, lines 313--332; Wolf, *Quantum Channels & Operations*, Theorem 6.3. -/
theorem exists_tpGauge_of_irreducible_spectralRadius_one
    {A : MPTensor α (Fin D)}
    (hIrr : Kraus.IsIrreducibleFamily A)
    (hRadius :
      spectralRadius ℂ
        ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
          (Kraus.mapLM (ι := α) (n := Fin D) A)) = 1) :
    ∃ σ : Matrix (Fin D) (Fin D) ℂ,
      σ.PosDef ∧
      Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) σ = σ ∧
      IsLeftCanonical (Kraus.tpGauge (ι := α) (D := D) A σ) ∧
      GaugeEquiv A (Kraus.tpGauge (ι := α) (D := D) A σ) ∧
      Kraus.IsIrreducibleFamily (Kraus.tpGauge (ι := α) (D := D) A σ) := by
  have hD : D ≠ 0 :=
    matrix_dim_ne_zero_of_spectralRadius_eq_one
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
        (Kraus.mapLM (ι := α) (n := Fin D) A))
      hRadius
  let : NeZero D := ⟨hD⟩
  have hA : ∃ i, A i ≠ 0 := by
    by_contra! hzero
    have hmap : Kraus.mapLM (ι := α) (n := Fin D) A = 0 := by
      ext X a b
      simp [hzero]
    simp [hmap] at hRadius
  obtain ⟨ρ, r, hρ, hr, hρeig⟩ :=
    exists_posDef_transferMap_eigenvector_of_irreducible A hIrr hA
  have hr1 : r = 1 := by
    have h := congrArg ENNReal.toReal ((spectralRadius_eq_of_posDef_eigenvector_of_positive _
      (Kraus.isPositiveMap_mapLM A) ρ r hρ hr hρeig).symm.trans hRadius)
    simpa [ENNReal.toReal_ofReal hr.le] using h
  obtain ⟨σ, t, hσ, ht, hσeig⟩ := exists_posDef_adjoint_eigenvector A hIrr hA
  -- Pairing the two eigenvectors identifies their eigenvalues.
  have ht1 : (t : ℂ) = 1 := by
    have htrace := Kraus.trace_mul_mapLM_adjoint A rfl σ ρ
    rw [hρeig, hσeig, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      hr1, Complex.ofReal_one] at htrace
    exact (smul_left_injective ℂ (hσ.trace_mul_pos_of_posSemidef_of_ne_zero hρ.posSemidef
      (Matrix.PosDef.isUnit hρ).ne_zero).ne' htrace).symm
  have hσfix : Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) σ = σ := by
    rw [hσeig, ht1, one_smul]
  exact ⟨σ, hσ, hσfix, Kraus.tpGauge_isTP_of_map_conjTranspose_fixedPoint A σ hσ hσfix,
    gaugeEquiv_tpGauge A σ hσ, Kraus.isIrreducibleFamily_tpGauge_of_isIrreducibleMap A σ hσ
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr)⟩

/-- A normal tensor admits a trace-preserving gauge with no scalar rescaling.

The tensor is normal in the sense of arXiv:1606.00608, lines 231--235: its
transfer map has spectral radius one and unique peripheral eigenvalue one.
The spectral-radius normalization forces positive bond dimension. The
positive-definite left Perron eigenvector consequently has eigenvalue one, so
the usual Perron gauge is a pure similarity of the original tensor. -/
theorem _root_.MPTensor.IsNormalTensor.exists_tpGauge
    {A : MPTensor α (Fin D)} (h : IsNormalTensor A) :
    ∃ σ : Matrix (Fin D) (Fin D) ℂ,
      σ.PosDef ∧
      Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ) σ = σ ∧
      IsLeftCanonical (Kraus.tpGauge (ι := α) (D := D) A σ) ∧
      GaugeEquiv A (Kraus.tpGauge (ι := α) (D := D) A σ) ∧
      _root_.IsPrimitive
        (Kraus.mapLM (ι := α) (n := Fin D) (Kraus.tpGauge (ι := α) (D := D) A σ)) ∧
      Kraus.IsIrreducibleFamily (Kraus.tpGauge (ι := α) (D := D) A σ) := by
  obtain ⟨σ, hσ, hσfix, hTP, hGauge, hIrr⟩ :=
    exists_tpGauge_of_irreducible_spectralRadius_one
      h.no_invariant_proj h.spectral_radius_one
  have hPrim : _root_.IsPrimitive
      (Kraus.mapLM (ι := α) (n := Fin D) (Kraus.tpGauge (ι := α) (D := D) A σ)) :=
    (Kraus.isPrimitive_mapLM_tpGauge_iff A σ hσ).2 h.primitive_transfer
  exact ⟨σ, hσ, hσfix, hTP, hGauge, hPrim, hIrr⟩


/-- A normal tensor has a nonzero letter.

Indeed, if every letter vanished, then its transfer map and hence its spectral
radius would vanish, contradicting the spectral-radius-one normalization of
arXiv:1606.00608, lines 231--235. -/
theorem _root_.MPTensor.IsNormalTensor.exists_apply_ne_zero
    {A : MPTensor α (Fin D)} (h : IsNormalTensor A) : ∃ i, A i ≠ 0 := by
  have : NeZero D := ⟨h.bondDim_ne_zero⟩
  by_contra hzero
  push Not at hzero
  have hmap : Kraus.mapLM (ι := α) (n := Fin D) A = 0 := by
    ext X a b
    simp [hzero]
  have hspectral := h.spectral_radius_one
  rw [hmap] at hspectral
  simp at hspectral

end MPSTensor
