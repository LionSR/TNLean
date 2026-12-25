/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausGauge
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Kraus.Wielandt.QuantumWielandt
import TNLean.MPS.CanonicalForm.Periodic.Blocking.IrreducibleFormBlocking
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.PeriodicSectorDecomposition
import QICLean.Channel.Peripheral.Spectrum.SpectralRadius
import TNLean.MPS.CanonicalForm.NormalBlocks.TPGauge
import QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureSpectral
import TNLean.MPS.Transfer.Scaling
import QICLean.Algebra.Combinatorics.ZModCyclicSums
import QICLean.Channel.Peripheral.Spectrum.Conjugation
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.StateVectorDecomposition
import TNLean.MPS.Tensor.DirectSum.IrreducibleDecomposition
import TNLean.MPS.Transfer.Irreducible.CommonBlockingPeriod
import TNLean.MPS.Transfer.Irreducible.PhysicalReindexTransport
import Mathlib.RingTheory.RootsOfUnity.Complex
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.Irreducible.KrausGauge
import QICLean.Channel.Irreducible.SpectralRadius
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Peripheral.Irreducible.AbstractEigenvectors
import QICLean.Channel.Schwarz.Basic
import QICLean.Kraus.Wielandt.Primitivity.VectorSpreadToPrimitive

/-!
# Perron normalization and period of irreducible blocks

An irreducible block of spectral radius one has a period, and a pure Perron
similarity makes it left-canonical. Hence every tensor has the matrix product
vectors of a direct sum of left-canonical periodic blocks with positive weights.

## Main results

* `MPSTensor.exists_isPeriodic_of_irreducible_of_isLeftCanonical`,
  `MPSTensor.exists_periodic_blockDecomposition`: positive-weight periodic blocks for an arbitrary
  tensor.
* `MPSTensor.IsSpectrallyPeriodic.exists_isPeriodic_tpGauge`: Perron normalization of spectral
  periodic blocks.
* `IsPrimitiveRoot.powRange_eq_setOf_pow_eq_one`,
  `MPSTensor.exists_isSpectrallyPeriodic_of_irreducible_of_spectralRadius_one`: the period of an
  irreducible-form block.
* `MPSTensor.exists_leftCanonical_periodic_scale_of_irreducible`: periodic normalization of an
  arbitrary nonzero irreducible tensor.

* `MPSTensor.exists_primitive_blocks_of_gcd_factorial_eq`: after blocking `g` sites, one family
  of primitive tensors represents an arbitrary tensor at every length `M * g` with
  `gcd (M * g) D! = g`.
* `MPSTensor.exists_primitive_blocks_at_gcd_factorial`: at every positive represented length,
  blocking by `gcd N D!` gives primitive sectors of total bond dimension at most `D`,
  with common injectivity length `(D² + 1)²` in the blocked alphabet. Phase grouping
  and the polynomial W-state bound remain separate.

## Reference

De las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029,
equation `eq:bdnr` and lines 286--332.
-/

@[expose] public section

open MPTensor

section Normalization

/-!
## Perron normalization of spectral periodic blocks

This file passes from an irreducible periodic block of spectral radius one to a
left-canonical periodic block by a pure Perron similarity.  No scalar rescales
the tensor, so the similarity preserves every matrix-product vector and leaves
the multiplicity matrices of a block-diagonal irreducible form unchanged.

### Main result

* `IsSpectrallyPeriodic.exists_isPeriodic_tpGauge`: a spectrally periodic block
  has a gauge-equivalent trace-preserving representative with the same period.

### Reference

De las Cuevas--Cirac--Schuch--Pérez-García, arXiv:1708.00029, lines 313--332.
-/

open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.Operator Kraus

namespace MPSTensor

variable {α : Type*} [Fintype α] {D m : ℕ}

/-- A spectrally periodic block has a gauge-equivalent left-canonical periodic
representative obtained without scalar rescaling.

The positive-definite adjoint Perron fixed point gives the trace-preserving
gauge.  The transfer map changes by similarity, so irreducibility and the
prescribed roots-of-unity peripheral spectrum are unchanged.

Source: arXiv:1708.00029, lines 313--332. -/
theorem IsSpectrallyPeriodic.exists_isPeriodic_tpGauge
    {A : MPTensor α (Fin D)} (hA : IsSpectrallyPeriodic m A) :
    ∃ σ : Matrix (Fin D) (Fin D) ℂ,
      σ.PosDef ∧
      Kraus.mapLM (ι := α) (n := Fin D) (fun i ↦ (A i)ᴴ) σ = σ ∧
      GaugeEquiv A (Kraus.tpGauge (ι := α) (D := D) A σ) ∧
      IsPeriodic m (Kraus.tpGauge (ι := α) (D := D) A σ) := by
  obtain ⟨σ, hσ, hσfix, hLeft, hGauge, hIrr⟩ :=
    exists_tpGauge_of_irreducible_spectralRadius_one
      hA.irreducible hA.spectral_radius_one
  have hSdet : (CFC.sqrt σ).det ≠ 0 :=
    (Matrix.PosDef.isUnit_det_cfc_sqrt hσ).ne_zero
  have hSinvDet : ((CFC.sqrt σ)⁻¹).det ≠ 0 := by
    simpa [Matrix.det_nonsing_inv] using inv_ne_zero hSdet
  have hPeripheral :
      peripheralEigenvalues
          (Kraus.mapLM (ι := α) (n := Fin D) (Kraus.tpGauge (ι := α) (D := D) A σ)) =
        peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) A) := by
    rw [Kraus.mapLM_tpGauge_eq_similarityMap A σ hσ]
    exact peripheralEigenvalues_similarityMap_eq
      (CFC.sqrt σ)⁻¹ hSinvDet (Kraus.mapLM (ι := α) (n := Fin D) A)
  refine ⟨σ, hσ, hσfix, hGauge, ?_⟩
  exact ⟨hIrr, hLeft, hA.period_pos, hPeripheral.trans hA.peripheral_eq⟩

/-- Left-canonical periodic blocks have spectral radius one, as used in
arXiv:1708.00029, lines 248–261 and 313–332. -/
theorem IsPeriodic.isSpectrallyPeriodic {A : MPTensor α (Fin D)} (hA : IsPeriodic m A) :
    IsSpectrallyPeriodic m A := by
  let : NeZero D := ⟨hA.bondDim_ne_zero⟩
  have hC := Kraus.isChannel_mapLM A hA.leftCanonical
  exact ⟨hA.irreducible, hC.pos.spectralRadius_eq_one_of_tracePreserving hC.tp,
    hA.period_pos, hA.peripheral_eq⟩

/-- A spectrally periodic block generates the zero vector at every length that its period does not
divide.

Source: arXiv:1708.00029, theorem `thm:bdequal`, lines 660--661. -/
theorem IsSpectrallyPeriodic.mpv_eq_zero_of_not_dvd {A : MPTensor α (Fin D)}
    (hA : IsSpectrallyPeriodic m A) {N : ℕ} (hN : ¬ m ∣ N) (σ : Fin N → α) : mpv A σ = 0 := by
  obtain ⟨_, -, -, hG, hB⟩ := hA.exists_isPeriodic_tpGauge
  rw [GaugeEquiv.sameMPV hG N σ]
  exact pgvwc07_stateVector_eq_zero_of_not_dvd _ hB hN σ

end MPSTensor

end Normalization

section PeriodExistence

/-!
## The period of an irreducible-form block

The source defines the irreducible form of a tensor by two conditions on each
block: the transfer map is an irreducible completely positive map, and its
spectral radius is one (arXiv:1708.00029, lines 248--261).  The period of such
a block is not a further hypothesis but a consequence: the eigenvalues of
modulus one are exactly the `m`-th roots of unity for some positive `m`
(arXiv:1708.00029, lines 257--258, citing Wolf).

This file derives that consequence.  The block is first put in the
trace-preserving normalization of `eq:unital` (arXiv:1708.00029, line 316) by
the positive-definite adjoint Perron fixed point; the normalized block has a
unital adjoint family, so the cyclic peripheral structure of Wolf Theorem
6.6(1) applies to it.  The normalization is a similarity, so the peripheral
spectrum obtained is that of the original block.

### Main results

* `IsPrimitiveRoot.powRange_eq_setOf_pow_eq_one`: the powers of a primitive
  `m`-th root of unity are exactly the `m`-th roots of unity.
* `MPSTensor.exists_isSpectrallyPeriodic_of_irreducible_of_spectralRadius_one`:
  an irreducible tensor of spectral radius one is spectrally periodic of some
  positive period.

### References

* De las Cuevas, Cirac, Schuch, Pérez-García, arXiv:1708.00029, lines 248--261,
  257--258 and 313--332.
* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Theorem
  6.6][Wolf2012QChannels]
-/

open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.Operator Kraus

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- **The period of an irreducible-form block.**

An MPS tensor whose transfer map is irreducible with spectral radius one — the
two conditions defining the irreducible form of arXiv:1708.00029, lines
248--261 — is spectrally periodic of some positive period.  The period is the
derived one of arXiv:1708.00029, lines 257--258: the eigenvalues of modulus one
of the transfer map are exactly the `m`-th roots of unity.

The proof passes to the trace-preserving normalization of arXiv:1708.00029,
equation `eq:unital`, line 316, by the positive-definite adjoint Perron fixed
point.  For the normalized block the conjugate-transposed Kraus family is
unital and its map is the trace adjoint of the transfer map, so the cyclic
peripheral structure of Wolf Theorem 6.6(1) applies with the forward Perron
fixed point as the required positive-definite adjoint fixed point.  Complex
conjugation carries the resulting peripheral spectrum back to that of the
transfer map, and the normalization is a similarity, so the peripheral spectrum
is that of the original tensor.

Source: arXiv:1708.00029, lines 248--261, 257--258 and 313--332;
Wolf, *Quantum Channels & Operations*, Theorem 6.6(1). -/
theorem exists_isSpectrallyPeriodic_of_irreducible_of_spectralRadius_one
    {A : MPTensor α (Fin D)}
    (hIrr : Kraus.IsIrreducibleFamily (ι := α) (n := Fin D) A)
    (hRadius :
      spectralRadius ℂ
        ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
          (Kraus.mapLM (ι := α) (n := Fin D) A)) = 1) :
    ∃ m : ℕ, IsSpectrallyPeriodic m A := by
  classical
  have hD : D ≠ 0 :=
    matrix_dim_ne_zero_of_spectralRadius_eq_one
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
        (Kraus.mapLM (ι := α) (n := Fin D) A))
      hRadius
  have : NeZero D := ⟨hD⟩
  obtain ⟨σ, hσ, -, hLeft, -, hIrrB⟩ :=
    exists_tpGauge_of_irreducible_spectralRadius_one hIrr hRadius
  set B : MPTensor α (Fin D) := Kraus.tpGauge (ι := α) (D := D) A σ with hBdef
  have hSdet : (CFC.sqrt σ).det ≠ 0 :=
    (Matrix.PosDef.isUnit_det_cfc_sqrt hσ).ne_zero
  have hSinvDet : ((CFC.sqrt σ)⁻¹).det ≠ 0 := by
    simpa [Matrix.det_nonsing_inv] using inv_ne_zero hSdet
  -- The normalization is a similarity, so it preserves the peripheral spectrum.
  have hPerB :
      peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) B) =
        peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) A) := by
    rw [hBdef, Kraus.mapLM_tpGauge_eq_similarityMap A σ hσ]
    exact peripheralEigenvalues_similarityMap_eq
      (CFC.sqrt σ)⁻¹ hSinvDet (Kraus.mapLM (ι := α) (n := Fin D) A)
  have hLeft' : ∑ i : α, (B i)ᴴ * B i = 1 := hLeft
  have hIrrMapB : IsIrreducibleMap (Kraus.mapLM (ι := α) (n := Fin D) B) :=
    Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hIrrB
  -- The conjugate-transposed family of the normalized block is unital, and its
  -- map is the trace adjoint of the transfer map.
  have hUnital : Kraus.IsUnital (ι := α) (n := Fin D) (fun i => (B i)ᴴ) := by
    change ∑ i : α, (B i)ᴴ * ((B i)ᴴ)ᴴ = 1
    simpa using hLeft'
  have hIrrAdj : IsIrreducibleMap (Kraus.mapLM (fun i => (B i)ᴴ)) :=
    Kraus.isIrreducibleMap_mapLM_conjTranspose B hIrrMapB
  obtain ⟨m, hm, -, hrange, -⟩ := SchwarzMap.wolf_theorem_6_6
    (Kraus.mapLM (fun i => (B i)ᴴ)) (Kraus.isPositiveMap_mapLM _)
    (by simpa only [Kraus.mapLM_apply] using Kraus.map_one_of_isUnital _ hUnital)
    (Kraus.mapLM_isSchwarzMap _ hUnital) hIrrAdj
  let γ : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)
  have hγ : IsPrimitiveRoot γ m := Complex.isPrimitiveRoot_exp m hm.ne'
  have : NeZero m := ⟨hm.ne'⟩
  -- Transport the peripheral spectrum across the conjugation.
  have hStarB :
      star '' peripheralEigenvalues (Kraus.mapLM B) = {μ : ℂ | μ ^ m = 1} := by
    rw [← Kraus.peripheralEigenvalues_mapLM_conjTranspose B, hrange,
      show Set.range (fun j : Fin m => γ ^ (j : ℕ)) = {z : ℂ | ∃ k : Fin m, z = γ ^ (k : ℕ)} by
        ext z; simp [Set.mem_range, eq_comm]]
    exact hγ.powRange_eq_setOf_pow_eq_one
  have hPerBset :
      peripheralEigenvalues (Kraus.mapLM B) = {μ : ℂ | μ ^ m = 1} := by
    ext μ
    constructor
    · intro hμ
      have himg : star μ ∈ star '' peripheralEigenvalues (Kraus.mapLM B) :=
        Set.mem_image_of_mem _ hμ
      rw [hStarB] at himg
      have hpow : (star μ) ^ m = 1 := himg
      simpa using congrArg star hpow
    · intro hμ
      have hpow : (star μ) ^ m = 1 := by
        simpa using congrArg star (show μ ^ m = 1 from hμ)
      have hstar : star μ ∈ star '' peripheralEigenvalues (Kraus.mapLM B) := by
        rw [hStarB]
        exact hpow
      obtain ⟨x, hx, hxe⟩ := hstar
      have hxμ : x = μ := star_injective hxe
      exact hxμ ▸ hx
  refine ⟨m, hIrr, hRadius, hm, ?_⟩
  rw [← hPerB]
  exact hPerBset

end MPSTensor

end PeriodExistence

section BlockDecomposition

/-!
## Positive-weight periodic blocks for an arbitrary tensor

The irreducible decomposition of arXiv:1708.00029, Proposition `thm:irr`,
followed by its trace-preserving normalization `eq:unital`, gives periodic
left-canonical blocks with positive real weights. Equality is at positive
physical lengths; removing zero blocks can reduce the bond dimension.

This decomposition does not yet group repeated blocks into a basis, diagonalize
fixed points, or decompose the blocks after an arbitrary prescribed blocking.

### References

* De las Cuevas, Cirac, Schuch, Pérez-García, arXiv:1708.00029, Proposition
  `thm:irr`, lines 238--271, and `eq:unital`, lines 313--320.
* [M. Wolf, *Quantum Channels & Operations: Guided Tour*, Proposition
  6.1][Wolf2012QChannels]
-/

open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.Operator Kraus

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- Every irreducible left-canonical tensor of positive bond dimension has a period.
Source: arXiv:1708.00029, lines 248–258 and `eq:unital`; Wolf Proposition 6.1. -/
theorem exists_isPeriodic_of_irreducible_of_isLeftCanonical [NeZero D]
    (A : MPTensor α (Fin D)) (hIrr : Kraus.IsIrreducibleFamily A)
    (hA : IsLeftCanonical A) : ∃ m, IsPeriodic m A := by
  have hRad := (Kraus.isPositiveMap_mapLM A).spectralRadius_eq_one_of_tracePreserving
    (Kraus.isTracePreservingMap_mapLM_of_isTP A hA)
  obtain ⟨m, hm⟩ :=
    exists_isSpectrallyPeriodic_of_irreducible_of_spectralRadius_one hIrr hRad
  exact ⟨m, hIrr, hA, hm.period_pos, hm.peripheral_eq⟩

/-- An arbitrary tensor has the same positive-length MPVs as a direct sum of periodic
left-canonical tensors with strictly positive real weights and total bond dimension at most D.
Source: arXiv:1708.00029, Proposition `thm:irr`, lines 238–271, and `eq:unital`, lines 313–320.
No blocking of the physical sites is performed. -/
theorem exists_periodic_blockDecomposition (A : MPTensor α (Fin D)) :
    ∃ (r : ℕ) (dim : Fin r → ℕ) (μ : Fin r → ℂ)
      (blocks : (k : Fin r) → MPTensor α (Fin (dim k))) (period : Fin r → ℕ),
      (∀ k, IsPeriodic (period k) (blocks k)) ∧
      (∀ k, 0 < μ k) ∧ (∀ k, 0 < dim k) ∧
      SameMPV₂Pos A (toTensorFromBlocks (μ := μ) blocks) ∧
      ∑ k, dim k ≤ D := by
  obtain ⟨r, dim, μ, blocks, hIrr, hTP, hμ, hDim, hSame, hBound⟩ :=
    exists_tp_gauge_from_arbitrary A
  have hp : ∀ k, ∃ m, IsPeriodic m (blocks k) := by
    intro k
    let : NeZero (dim k) := ⟨Nat.ne_of_gt (hDim k)⟩
    exact exists_isPeriodic_of_irreducible_of_isLeftCanonical (blocks k) (hIrr k) (hTP k)
  choose period hperiod using hp
  exact ⟨r, dim, μ, blocks, period, hperiod, hμ, hDim, hSame, hBound⟩

end MPSTensor

end BlockDecomposition

section ScaledNormalization

/-!
## Periodic normalization of an arbitrary nonzero irreducible tensor

Every nonzero irreducible MPS tensor becomes, after a nonzero scalar rescaling
and a gauge transformation, left-canonical with a transfer map of spectral
radius one and peripheral spectrum the `m`-th roots of unity for some positive
`m`: a periodic block in the sense of `IsPeriodic`.  This generalizes
`MPSTensor.exists_leftCanonical_normalTensor_scale_of_isNormal`
(`TNLean/MPS/CanonicalForm/NormalBlocks/NormalTensorGauge.lean`), which
covers only the period-one (algebraically normal) case, to tensors that may be
genuinely periodic.

This is the trace-reduction normalization step of
`Notes/OpenProblemsTN/followup/asymmetric_mpoa/sections/t1_unblocked.tex`,
§"Trace reduction and explicit multiplicities": rescaling a nonzero
irreducible composition factor `T_a` by `s_a⁻¹ = ρ(𝓔_{T_a})^{-1/2}` and gauging
by the positive-definite fixed point of the rescaled adjoint transfer map
produces the normalized periodic representative `A_a`.

### Main result

* `MPSTensor.exists_leftCanonical_periodic_scale_of_irreducible`
-/

open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.Operator Kraus

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- **Periodic normalization of a nonzero irreducible tensor.**

For a nonzero irreducible tensor `A`, rescaling by `ζ = ρ(𝓔_A)^{-1/2}` and
gauging by the positive-definite fixed point of the trace-preserving
normalization produces a left-canonical representative `B` whose transfer map
has spectral radius one and peripheral spectrum the `m`-th roots of unity for
some positive `m`.  The scalar `ζ` records the rescaling in the matrix product
vectors.

Source: `t1_unblocked.tex`, §"Trace reduction and explicit multiplicities",
equations `moa-t1:factor-normalization`. -/
theorem exists_leftCanonical_periodic_scale_of_irreducible
    [NeZero D] {A : MPTensor α (Fin D)}
    (hIrr : Kraus.IsIrreducibleFamily A) (hA : ∃ i, A i ≠ 0) :
    ∃ (B : MPTensor α (Fin D)) (ζ : ℂ) (m : ℕ), ζ ≠ 0 ∧
      GaugeEquiv (fun i => ζ • A i) B ∧
      (∀ (N : ℕ) (σ : Fin N → α), mpv B σ = ζ ^ N * mpv A σ) ∧
      IsPeriodic m B := by
  classical
  obtain ⟨ρ, r, hρ, hr, hEig⟩ := exists_posDef_transferMap_eigenvector_of_irreducible A hIrr hA
  have hRad :
      spectralRadius ℂ
          ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
            (Kraus.mapLM (ι := α) (n := Fin D) A)) =
        ENNReal.ofReal r :=
    spectralRadius_eq_of_posDef_eigenvector_of_positive
      (Kraus.mapLM A) (Kraus.isPositiveMap_mapLM A) ρ r hρ hr hEig
  set ζ : ℂ := (↑((Real.sqrt r)⁻¹) : ℂ) with hζ_def
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hζ : ζ ≠ 0 := by
    simp only [hζ_def, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
    exact hsqrt_pos.ne'
  have hnormζ : ‖ζ‖ = (Real.sqrt r)⁻¹ := by
    rw [hζ_def, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsqrt_pos)]
  have hIrrScaled : Kraus.IsIrreducibleFamily (fun i => ζ • A i) :=
    isIrreducibleFamily_smul hζ A hIrr
  have hRadScaled :
      spectralRadius ℂ
          ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
            (Kraus.mapLM (ι := α) (n := Fin D) (fun i => ζ • A i))) = 1 := by
    rw [spectralRadius_transferMap_smul ζ A, hRad]
    have hval : ‖ζ‖ ^ 2 * r = 1 := by
      rw [hnormζ, inv_pow, Real.sq_sqrt hr.le]
      field_simp
    have hnnreal : ‖ζ‖₊ ^ 2 * r.toNNReal = 1 := by
      apply NNReal.coe_injective
      push_cast [Real.coe_toNNReal r hr.le]
      exact hval
    change (↑‖ζ‖₊ : ENNReal) ^ 2 * (↑r.toNNReal : ENNReal) = 1
    rw [← ENNReal.coe_pow, ← ENNReal.coe_mul, hnnreal, ENNReal.coe_one]
  obtain ⟨m, hSpec⟩ :=
    exists_isSpectrallyPeriodic_of_irreducible_of_spectralRadius_one hIrrScaled hRadScaled
  obtain ⟨σ, hσ, hσfix, hGauge, hPer⟩ := hSpec.exists_isPeriodic_tpGauge
  refine ⟨Kraus.tpGauge (ι := α) (D := D) (fun i => ζ • A i) σ, ζ, m, hζ, hGauge, ?_, hPer⟩
  intro N τ
  rw [← hGauge.sameMPV N τ]
  simp only [mpv, coeff]
  rw [Kraus.evalWord_smul]
  simp [List.length_ofFn, Matrix.trace_smul]

end MPSTensor

end ScaledNormalization

open scoped ComplexOrder

namespace MPSTensor

/-- A tensor of period one and bond dimension at most `D` is injective after `(D² + 1)²` blocked
sites, by the general quantum Wielandt bound of arXiv:0909.5347, Theorem 1. -/
theorem IsPeriodic.isNBlkInjective_of_period_one {α : Type*} [Fintype α] {n D : ℕ}
    {B : MPTensor α (Fin n)} (hB : IsPeriodic 1 B) (hn : n ≤ D) :
    Kraus.IsNBlkInjective B ((D ^ 2 + 1) ^ 2) := by
  have : NeZero n := ⟨hB.bondDim_ne_zero⟩
  obtain ⟨hIrr, hTP, hPrim⟩ := (IsPeriodic.one_iff_primitive B).mp hB
  have hIrrMap := Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily B hIrr
  refine Kraus.hasFullWordSpanFrom_wielandtIndex B
    (Kraus.isNormal_of_isIrreducibleMap_of_isPrimitive B hTP hIrrMap hPrim) _
    ((Kraus.wielandtIndex_le_general B hTP hIrrMap hPrim).trans ?_)
  have hn2 := Nat.pow_le_pow_left hn 2
  calc (n ^ 2 - Kraus.krausRank B + 1) * n ^ 2 ≤ (D ^ 2 + 1) * D ^ 2 :=
        Nat.mul_le_mul (by omega) hn2
    _ ≤ (D ^ 2 + 1) ^ 2 := by nlinarith only

/-- After blocking `g` sites, an arbitrary tensor is a combination of primitive tensors at every
chain length `M * g` with `(M * g).gcd D.factorial = g`. The primitive tensors and the weights do
not depend on `M`. The periodic blocks whose period does not divide `g` generate the zero vector
at these lengths and are omitted.

Source: PGVWC07, Theorem 5 and lines 2090–2097. -/
theorem exists_primitive_blocks_of_gcd_factorial_eq {d D g : ℕ} (A : MPSTensor d D) (hg : 0 < g) :
    ∃ (r : ℕ) (dim : Fin r → ℕ)
      (B : (j : Fin r) → MPTensor (Fin g → Fin d) (Fin (dim j))) (ν : Fin r → ℂ),
      (∀ j, 0 < dim j) ∧ (∑ j, dim j) ≤ D ∧ (∀ j, IsPeriodic 1 (B j)) ∧ (∀ j, ν j ≠ 0) ∧
      ∀ M : ℕ, 0 < M → (M * g).gcd D.factorial = g → ∀ σ : Fin M → Fin g → Fin d,
        mpv (Kraus.block A g) σ = ∑ j, ν j ^ M * mpv (B j) σ := by
  classical
  obtain ⟨r, dim, μ, blocks, period, hper, hμ, -, hSame, hsum⟩ :=
    exists_periodic_blockDecomposition A
  have hperiodFac (k : Fin r) : period k ∣ D.factorial :=
    Nat.dvd_factorial (hper k).period_pos ((hper k).period_le_bondDim.trans
      ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (dim j)) (Finset.mem_univ k)).trans hsum))
  let S : Finset (Fin r) := Finset.univ.filter fun k ↦ period k ∣ g
  let e : Fin S.card ≃ S := S.equivFin.symm
  let ι : Fin S.card → Fin r := fun k ↦ (e k : Fin r)
  let n : Fin S.card → ℕ := fun k ↦ (period (ι k)).gcd g
  obtain ⟨sd, B, hsd, htotal, hperB, hblock⟩ :=
    exists_periodic_family_blockDecomposition
      (fun k ↦ blocks (ι k)) (fun k ↦ period (ι k)) (fun k ↦ hper (ι k)) hg
  let f := (finSigmaFinEquiv (n := n)).symm
  refine ⟨∑ k, n k, fun j ↦ sd (f j).1 (f j).2, fun j ↦ B (f j).1 (f j).2,
    fun j ↦ μ (ι (f j).1) ^ g, fun j ↦ hsd _ _, ?_, fun j ↦ ?_,
    fun j ↦ pow_ne_zero _ (hμ _).ne', fun M hM hgcd σ ↦ ?_⟩
  · calc
      (∑ j, sd (f j).1 (f j).2) = ∑ k, dim (ι k) := by
        rw [Equiv.sum_comp f (fun ka ↦ sd ka.1 ka.2), Fintype.sum_sigma]
        exact Finset.sum_congr rfl fun k _ ↦ htotal k
      _ = ∑ k ∈ S, dim k := by
        rw [← Finset.sum_coe_sort S]
        exact e.sum_comp fun k : S ↦ dim k
      _ ≤ D := (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hsum
  · have h1 : period (ι (f j).1) / (period (ι (f j).1)).gcd g = 1 := by
      rw [Nat.gcd_eq_left_iff_dvd.mpr (Finset.mem_filter.mp (e (f j).1).property).2,
        Nat.div_self (hper _).period_pos]
    exact h1 ▸ hperB _ _
  · have hzero (k : Fin r) (hk : ¬ period k ∣ g) : mpv (Kraus.block (blocks k) g) σ = 0 := by
      rw [mpv_block_eq_mpv_blockConfig]
      exact pgvwc07_stateVector_eq_zero_of_not_dvd (blocks k) (hper k)
        (fun hdvd ↦ hk (hgcd ▸ Nat.dvd_gcd hdvd (hperiodFac k))) _
    calc
      mpv (Kraus.block A g) σ =
          ∑ k ∈ S, (μ k ^ g) ^ M * mpv (Kraus.block (blocks k) g) σ := by
        rw [sameMPV₂Pos_block_toTensorFromBlocks A μ blocks hSame g hg M hM σ,
          mpv_toTensorFromBlocks_eq_sum]
        exact (Finset.sum_filter_of_ne fun k _ hk ↦ by
          by_contra hn
          exact right_ne_zero_of_mul hk (hzero k hn)).symm
      _ = mpv (toTensorFromBlocks (fun k ↦ μ (ι k) ^ g)
          (fun k ↦ Kraus.block (blocks (ι k)) g)) σ := by
        rw [mpv_toTensorFromBlocks_eq_sum, ← Finset.sum_coe_sort S]
        exact (e.sum_comp fun k : S ↦ (μ k ^ g) ^ M * mpv (Kraus.block (blocks k) g) σ).symm
      _ = _ := by
        rw [sameMPV_toTensorFromBlocks_refinement (fun k ↦ μ (ι k) ^ g)
          (fun k ↦ Kraus.block (blocks (ι k)) g) n sd B hblock M σ, mpv_toTensorFromBlocks_eq_sum]
        rfl

/-- At every positive chain length, an arbitrary tensor has a derived expansion into
primitive sectors after blocking by `gcd N D!`. The sectors have total bond dimension at
most `D`, have nonzero coefficients at the represented length, and are all injective after
`(D² + 1)²` blocked sites. Equality is only asserted at the original represented length,
not at all lengths after deleting the noncontributing periodic blocks.

Source: PGVWC07, Theorem 5 and lines 2090–2097; arXiv:1708.00029,
`lem:blocking-arbitrary`, with the general bound of arXiv:0909.5347, Theorem 1. -/
theorem exists_primitive_blocks_at_gcd_factorial {d D N : ℕ}
    (A : MPSTensor d D) (hN : 0 < N) :
    let p := N.gcd D.factorial
    0 < p ∧ p ∣ N ∧ p ≤ D.factorial ∧
    ∃ (r : ℕ) (dim : Fin r → ℕ)
      (B : (j : Fin r) → MPTensor (Fin p → Fin d) (Fin (dim j))) (c : Fin r → ℂ),
      (∀ j, 0 < dim j) ∧ (∑ j, dim j) ≤ D ∧
      (∀ j, IsPeriodic 1 (B j)) ∧
      (∀ j, Kraus.IsNBlkInjective (B j) ((D ^ 2 + 1) ^ 2)) ∧
      (∀ j, c j ≠ 0) ∧
      ∀ σ : Fin (N / p) → Fin p → Fin d,
        mpv (Kraus.block A p) σ = ∑ j, c j * mpv (B j) σ := by
  have hp : 0 < N.gcd D.factorial := Nat.gcd_pos_of_pos_left _ hN
  have hpN : N.gcd D.factorial ∣ N := Nat.gcd_dvd_left _ _
  obtain ⟨r, dim, B, ν, hdim, hsum, hB, hν, hA⟩ :=
    exists_primitive_blocks_of_gcd_factorial_eq A hp
  exact ⟨hp, hpN, Nat.gcd_le_right N (Nat.factorial_pos D), r, dim, B,
    fun j ↦ ν j ^ (N / N.gcd D.factorial), hdim, hsum, hB,
    fun j ↦ (hB j).isNBlkInjective_of_period_one
      ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (dim j)) (Finset.mem_univ j)).trans hsum),
    fun j ↦ pow_ne_zero _ (hν j),
    hA _ (Nat.div_pos (Nat.le_of_dvd hN hpN) hp) (by rw [Nat.div_mul_cancel hpN])⟩

end MPSTensor
