/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.CyclicSectorRelation
public import TNLean.MPS.Transfer.Irreducible.Periodic
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.CyclicSectorDecomposition
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.FixedPoint.MeanErgodic.Cesaro
import QICLean.Channel.Peripheral.Spectrum.AdjointSpectrum
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.FixedAdjoint
import TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Kraus.Transfer

/-!
# Periodic overlap dichotomy: cyclic-sector setup

This module contains the cyclic-sector setup used throughout the periodic
overlap argument, together with the non-repetition input from Lemma bdcf
of arXiv:1708.00029.

## Main declarations

* `exists_cyclic_sector_decomp_with_letter_and_isometry_after_blocking_of_isPeriodic`
* `primitive_and_irreducible_sectorBlocks_of_cyclicDecomp`
* `exists_offDiag_eigenvector_of_gaugePhase_cast_left`

## References

* De las Cuevas, Cirac, Schuch, Perez-Garcia,
  *Irreducible forms of Matrix Product States: Theory and Applications*,
  arXiv:1708.00029, Appendix A.

## The period of a tensor is at most its bond dimension

A tensor of period \(m\) has \(m\) nonzero cyclic sectors resolving the identity on its
\(D\)-dimensional bond space. The sector dimensions sum to \(D\), so \(m\le D\).
This sharpens the dimension count on the transfer operator's matrix space, which gives
only \(m\le D^2\).

### Main result

* `MPSTensor.IsPeriodic.period_le_bondDim` — the linear bound on the period.

### References

* arXiv:1708.00029, Lemma `lem:bdcf`, for the cyclic-sector decomposition.
* arXiv:quant-ph/0608197, Theorem 5, for the cyclic projections and the vanishing of the
  periodic vector at lengths not divisible by the period.
-/

@[expose] public section

open MPTensor

section

open scoped Matrix BigOperators ComplexOrder InnerProductSpace
open Filter Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The single-site off-diagonal grading carried by a cyclic sector decomposition:
each one-site tensor matrix carries the cyclic projection index `k` to `k + 1`,
P_{k+1} · A^i = A^i · P_k.  This is the single-site shift for tensor matrices in
arXiv:1708.00029, eq:Aoffdiag, in inverse-indexed form; the later eq:Auprop only defines the
sector letters \(A_u^i = P_u A^i P_{u+1}\).  The relation used here is obtained
from the cyclic relation 𝓔^*(P_{k+1}) = P_k stored in `IsCyclicSectorDecomp`. -/
theorem IsCyclicSectorDecomp.offDiag_shift {m : ℕ} [NeZero m]
    {A : MPTensor α (Fin D)} (hP : IsPeriodic m A) {dim : Fin m → ℕ}
    {blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))}
    (hCyclic : IsCyclicSectorDecomp A blocks)
    (k : Fin m) (i : α) :
    ∃ P : Fin m → Matrix (Fin D) (Fin D) ℂ,
      (∀ l, IsOrthogonalProjection (P l)) ∧ (∑ l : Fin m, P l = 1) ∧
        P (k + 1) * A i = A i * P k := by
  obtain ⟨P, _φ, hPproj, hPsum, hShift, _⟩ := hCyclic
  exact ⟨P, hPproj, hPsum,
    offDiag_shift_of_adjoint_cyclic_shift A hP.leftCanonical hPproj hShift k i⟩

/-- The off-diagonal reconstruction A^i = ∑_u P_{u+1} · A^i · P_u carried by a
cyclic sector decomposition (arXiv:1708.00029, eq:Aoffdiag), graded by the cyclic
projections stored in `IsCyclicSectorDecomp`. -/
theorem IsCyclicSectorDecomp.eq_sum_offDiag {m : ℕ} [NeZero m]
    {A : MPTensor α (Fin D)} (hP : IsPeriodic m A) {dim : Fin m → ℕ}
    {blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))}
    (hCyclic : IsCyclicSectorDecomp A blocks)
    (i : α) :
    ∃ P : Fin m → Matrix (Fin D) (Fin D) ℂ,
      (∀ l, IsOrthogonalProjection (P l)) ∧ (∑ l : Fin m, P l = 1) ∧
        A i = ∑ u : Fin m, P (u + 1) * A i * P u := by
  obtain ⟨P, _φ, hPproj, hPsum, hShift, _⟩ := hCyclic
  exact ⟨P, hPproj, hPsum,
    eq_sum_offDiag_of_adjoint_cyclic_shift A hP.leftCanonical hPproj hPsum hShift i⟩

/-- The peripheral eigenvalues of the adjoint transfer map of a periodic tensor
are the powers of any primitive `m`-th root of unity. -/
private lemma peripheralEigenvalues_adjoint_eq_range_of_isPeriodic
    (A : MPTensor α (Fin D)) {m : ℕ} [NeZero m]
    (hP : IsPeriodic m A) {ω : ℂ} (hωprim : IsPrimitiveRoot ω m) :
    peripheralEigenvalues (Kraus.mapLM (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) =
      Set.range (fun j : Fin m => ω ^ (j : ℕ)) := by
  rw [Kraus.peripheralEigenvalues_mapLM_conjTranspose, hP.peripheral_eq]
  ext μ
  rw [star_involutive.image_eq_preimage_symm, Set.mem_preimage, Set.mem_ofPred_eq, ← star_pow,
    star_eq_iff_star_eq, star_one, eq_comm]
  constructor
  · intro hμ
    obtain ⟨i, hi, h⟩ := hωprim.eq_pow_of_pow_eq_one hμ
    exact ⟨⟨i, hi⟩, h⟩
  · rintro ⟨j, rfl⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul, hωprim.pow_eq_one, one_pow]

/-- A periodic tensor of period `m`, after blocking by `m`, admits a cyclic sector
decomposition whose corner identifications are given by support isometries and send each sector
letter to the corresponding ambient corner.

Source: arXiv:1708.00029, Lemma bdcf, lines 404--423, and eq. Cu. This is the existence of the
cyclic projectors and corner blocks C_u = P_u A^{(m)}. The normality and non-repetition
conclusions of Lemma bdcf are stated separately below, for example in
`sectorBlocked_isNormal_of_isPeriodic` and
`sectorBlocks_not_gaugePhaseEquiv_of_ne`. -/
theorem exists_cyclic_sector_decomp_with_letter_and_isometry_after_blocking_of_isPeriodic
    (A : MPTensor α (Fin D)) {m : ℕ} [NeZero m]
    (hP : IsPeriodic m A) :
    ∃ (dim : Fin m → ℕ) (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
      (P : Fin m → MatrixAlg D)
      (φ : (k : Fin m) →
        Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k))
      (V : (k : Fin m) → Matrix (Fin D) (Fin (dim k)) ℂ),
      IsCyclicSectorDecompWith A blocks P φ ∧
      (∀ k (i : Fin m → α), (φ k (blocks k i)).val = P k * Kraus.block A m i * P k) ∧
      (∀ k, (V k)ᴴ * V k = 1) ∧
      (∀ k, V k * (V k)ᴴ = P k) ∧
      (∀ k X, (φ k X).val = V k * X * (V k)ᴴ) := by
  have : NeZero D := ⟨hP.bondDim_ne_zero⟩
  obtain ⟨ω, hωprim⟩ := hP.primitiveRoot
  exact exists_cyclic_sector_decomp_after_blocking_with_letter_and_isometry A hP.leftCanonical
    (Kraus.isIrreducibleMap_mapLM_conjTranspose A
      (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hP.irreducible)) hωprim
    (peripheralEigenvalues_adjoint_eq_range_of_isPeriodic A hP hωprim)

/-- A periodic tensor of period `m`, after blocking by `m`, admits a cyclic
sector decomposition, whose sectors are left-canonical, have nonzero bond dimension and
reproduce the blocked matrix product vectors.

Source: arXiv:1708.00029, Lemma bdcf, lines 404--423. -/
theorem exists_cyclic_sector_decomp_after_blocking_of_isPeriodic
    (A : MPTensor α (Fin D)) {m : ℕ} [NeZero m]
    (hP : IsPeriodic m A) :
    ∃ (dim : Fin m → ℕ) (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))),
      (∀ k, IsLeftCanonical (blocks k)) ∧
      SameMPV (Kraus.block A m) (toTensorFromBlocks (μ := fun _ => 1) blocks) ∧
      IsCyclicSectorDecomp A blocks ∧
      (∀ k, dim k ≠ 0) := by
  have : NeZero D := ⟨hP.bondDim_ne_zero⟩
  obtain ⟨dim, blocks, P, φ, -, h, -⟩ :=
    exists_cyclic_sector_decomp_with_letter_and_isometry_after_blocking_of_isPeriodic A hP
  have h : IsCyclicSectorDecomp A blocks := ⟨P, φ, h⟩
  exact ⟨dim, blocks, h.isLeftCanonical_blocks hP.leftCanonical, h.sameMPV, h, h.dim_ne_zero⟩

/-- **Structural step** for Case 3 of the source proposition
`equal-or-orthogonal-generalized` (arXiv:1708.00029):
each compressed sector block `blocks u` arising from a cyclic sector
decomposition of a periodic irreducible tensor has both a primitive transfer
map and is tensor-irreducible.

This lemma is invoked by the Case 2 and Case 3 arguments of the periodic
overlap dichotomy. -/
lemma primitive_and_irreducible_sectorBlocks_of_cyclicDecomp
    (A : MPTensor α (Fin D)) {m : ℕ} [NeZero m]
    (hP : IsPeriodic m A)
    {dim : Fin m → ℕ}
    (blocks :
      (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
    (hCyclic : IsCyclicSectorDecomp A blocks)
    (u : Fin m) :
    _root_.IsPrimitive
        (Kraus.mapLM (ι := (Fin m → α)) (n := Fin (dim u)) (blocks u))
      ∧ Kraus.IsIrreducibleFamily (blocks u) := by
  have : NeZero D := ⟨hP.bondDim_ne_zero⟩
  obtain ⟨ω, hωprim⟩ := hP.primitiveRoot
  exact primitive_and_irreducible_sectorBlocks_of_cyclic_decomp_after_blocking
    A hP.leftCanonical hP.irreducible hωprim
    (peripheralEigenvalues_adjoint_eq_range_of_isPeriodic A hP hωprim) hCyclic u

/-! ## Self-overlap (first paragraph of Appendix A) -/

/-- The self-overlap of a blocked tensor at length `N` is the self-overlap of
the original tensor at length `N * L`. -/
theorem mpvOverlap_block_self_eq
    [NeZero D] (A : MPTensor α (Fin D)) (L N : ℕ) :
    mpvOverlap (α := (Fin L → α)) (Kraus.block A L)
        (Kraus.block A L) N =
      mpvOverlap (α := α) A A (N * L) := by
  rw [← trace_mixedMapLM_pow_eq_mpvOverlap
      (A := Kraus.block A L)
      (B := Kraus.block A L) N]
  rw [← trace_mixedMapLM_pow_eq_mpvOverlap (A := A) (B := A) (N * L)]
  simp [Kraus.mixedMapLM_self, Kraus.transferMap_block, pow_mul, Nat.mul_comm]

/-- A same-dimension gauge-phase equivalence between two compressed sector blocks
produces a nonzero off-diagonal eigenvector of the ambient blocked transfer map.

Source: arXiv:1708.00029, Lemma bdcf, lines 409--421.  The paper phrases this
step using a corner partial isometry.  For the spectral contradiction below, the
load-bearing datum is the resulting nonzero (u, v)-corner eigenvector of the
period transfer map.  We obtain that eigenvector as the product ρXᴴ, where ρ is
a positive fixed point of the first compressed transfer map and X is the gauge
matrix.  The rectangular support isometries then embed this coordinate
eigenvector into the two ambient corners. -/
private lemma exists_offDiag_eigenvector_of_gaugePhase_same_dim
    {β : Type*} [Fintype β] {D₀ : ℕ} [NeZero D₀]
    (C : MPTensor β (Fin D)) (Au Av : MPTensor β (Fin D₀))
    (hAu_left : IsLeftCanonical Au) (hAv_left : IsLeftCanonical Av)
    (hAv_irr : Kraus.IsIrreducibleFamily Av)
    {Pu Pv : MatrixAlg D}
    (hComm_u : ∀ i : β, Pu * C i = C i * Pu)
    (hComm_v : ∀ i : β, Pv * C i = C i * Pv)
    {Vu Vv : Matrix (Fin D) (Fin D₀) ℂ}
    (hVu_iso : Vuᴴ * Vu = 1) (hVv_iso : Vvᴴ * Vv = 1)
    (hVu_range : Vu * Vuᴴ = Pu) (hVv_range : Vv * Vvᴴ = Pv)
    (hLetter_u : ∀ i : β, Vu * Au i * Vuᴴ = Pu * C i * Pu)
    (hLetter_v : ∀ i : β, Vv * Av i * Vvᴴ = Pv * C i * Pv)
    (hGPE : GaugePhaseEquiv Au Av) :
    ∃ (U : MatrixAlg D) (ζ : ℂ), ‖ζ‖ = 1 ∧ U ≠ 0 ∧
      U = Pu * U * Pv ∧ Kraus.mapLM (ι := β) (n := Fin D) C U = ζ • U := by
  classical
  obtain ⟨X, η, hη_ne, hAv_eq⟩ := hGPE
  have hη_norm : ‖η‖ = 1 :=
    gaugePhase_scalar_norm_eq_one_of_leftCanonical_irreducible
      hAu_left hAv_left hAv_irr hη_ne hAv_eq
  obtain ⟨ρ, _hρ_psd, hρ_ne, hρ_fix⟩ :=
    IsPositiveMap.exists_posSemidef_fixedPoint (E := Kraus.mapLM (ι := β) (n := Fin D₀) Au)
      (Kraus.isPositiveMap_mapLM Au)
      (Kraus.isTracePreservingMap_mapLM_of_isTP Au hAu_left) (NeZero.pos D₀)
  -- the support isometries intertwine `C` with the compressed blocks
  have hint {P : MatrixAlg D} {V : Matrix (Fin D) (Fin D₀) ℂ} {B : MPTensor β (Fin D₀)}
      (hcomm : ∀ i, P * C i = C i * P) (hiso : Vᴴ * V = 1) (hrange : V * Vᴴ = P)
      (hletter : ∀ i, V * B i * Vᴴ = P * C i * P) (i : β) : C i * V = V * B i := by
    have hPV : P * V = V := by rw [← hrange, Matrix.mul_assoc, hiso, Matrix.mul_one]
    calc C i * V = P * C i * P * V := by
          rw [Matrix.mul_assoc _ P, hPV, hcomm, Matrix.mul_assoc, hPV]
      _ = V * B i := by rw [← hletter, Matrix.mul_assoc _ Vᴴ, hiso, Matrix.mul_one]
  have hCu := hint hComm_u hVu_iso hVu_range hLetter_u
  have hCv := hint hComm_v hVv_iso hVv_range hLetter_v
  -- `R = Vv X` intertwines `C` with `η • Au`
  let R : Matrix (Fin D) (Fin D₀) ℂ := Vv * X.val
  have hCR (i : β) : C i * R = η • (R * Au i) := by
    have hX : X⁻¹.val * X.val = 1 := X.inv_mul
    simp only [R, ← Matrix.mul_assoc]
    rw [hCv, hAv_eq]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hX, Matrix.mul_one]
  refine ⟨Vu * ρ * Rᴴ, star η, by simpa using hη_norm, fun h0 ↦ hρ_ne ?_, ?_, ?_⟩
  · have hR : Rᴴ * (Vv * (X⁻¹.val)ᴴ) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vvᴴ, hVv_iso,
        Matrix.one_mul, ← Matrix.conjTranspose_mul, X.inv_mul, Matrix.conjTranspose_one]
    calc ρ = Vuᴴ * Vu * ρ * (Rᴴ * (Vv * (X⁻¹.val)ᴴ)) := by
          rw [hR, hVu_iso, Matrix.one_mul, Matrix.mul_one]
      _ = Vuᴴ * (Vu * ρ * Rᴴ) * (Vv * (X⁻¹.val)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  · calc Vu * ρ * Rᴴ = Vu * (Vuᴴ * Vu) * ρ * (X.valᴴ * (Vvᴴ * Vv) * Vvᴴ) := by
          rw [hVu_iso, hVv_iso, Matrix.mul_one, Matrix.mul_one, ← Matrix.conjTranspose_mul]
      _ = _ := by
          rw [← hVu_range, ← hVv_range]
          simp only [R, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · calc Kraus.mapLM C (Vu * ρ * Rᴴ) = ∑ i, C i * Vu * ρ * (C i * R)ᴴ := by
          simp only [Kraus.transferMap_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = star η • (Vu * Kraus.mapLM Au ρ * Rᴴ) := by
          simp only [hCu, hCR, Kraus.transferMap_apply, Matrix.conjTranspose_smul,
            Matrix.conjTranspose_mul, Matrix.mul_smul, Finset.smul_sum, Matrix.mul_sum,
            Matrix.sum_mul, Matrix.mul_assoc]
      _ = _ := by rw [hρ_fix]

/-- Variant of `exists_offDiag_eigenvector_of_gaugePhase_same_dim` where the right
bond dimension need not equal the left a priori.

Source: arXiv:1708.00029, Lemma bdcf, lines 409--421.  The equality of compressed
bond dimensions is eliminated here, where the right dimension is a variable. -/
lemma exists_offDiag_eigenvector_of_gaugePhase_cast_left
    {β : Type*} [Fintype β] {Du Dv : ℕ} [NeZero Du]
    (hdim : Dv = Du)
    (C : MPTensor β (Fin D)) (Au : MPTensor β (Fin Du)) (Av : MPTensor β (Fin Dv))
    (hAu_left : IsLeftCanonical Au) (hAv_left : IsLeftCanonical Av)
    (hAv_irr : Kraus.IsIrreducibleFamily Av)
    {Pu Pv : MatrixAlg D}
    (hComm_u : ∀ i : β, Pu * C i = C i * Pu)
    (hComm_v : ∀ i : β, Pv * C i = C i * Pv)
    {Vu : Matrix (Fin D) (Fin Du) ℂ} {Vv : Matrix (Fin D) (Fin Dv) ℂ}
    (hVu_iso : Vuᴴ * Vu = 1) (hVv_iso : Vvᴴ * Vv = 1)
    (hVu_range : Vu * Vuᴴ = Pu) (hVv_range : Vv * Vvᴴ = Pv)
    (hLetter_u : ∀ i : β, Vu * Au i * Vuᴴ = Pu * C i * Pu)
    (hLetter_v : ∀ i : β, Vv * Av i * Vvᴴ = Pv * C i * Pv)
    (hGPE : GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor β (Fin n)) hdim.symm) Au) Av) :
    ∃ (U : MatrixAlg D) (ζ : ℂ), ‖ζ‖ = 1 ∧ U ≠ 0 ∧
      U = Pu * U * Pv ∧ Kraus.mapLM (ι := β) (n := Fin D) C U = ζ • U := by
  cases hdim
  exact
    exists_offDiag_eigenvector_of_gaugePhase_same_dim
      C Au Av hAu_left hAv_left hAv_irr hComm_u hComm_v
      hVu_iso hVv_iso hVu_range hVv_range hLetter_u hLetter_v
      (by simpa using hGPE)

end MPSTensor

end

section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The period is bounded by the bond dimension. The nonzero cyclic sectors resolve the
identity, so their positive dimensions sum to the bond dimension.

Source: arXiv:1708.00029, Lemma `lem:bdcf`, and the cyclic projections in
arXiv:quant-ph/0608197, Theorem 5. -/
theorem IsPeriodic.period_le_bondDim {m : ℕ} {A : MPTensor α (Fin D)}
    (hA : IsPeriodic m A) : m ≤ D := by
  have : NeZero D := ⟨hA.bondDim_ne_zero⟩
  have : NeZero m := ⟨hA.period_pos.ne'⟩
  obtain ⟨dim, _, P, φ, V, h, -, hV, hP, -⟩ :=
    exists_cyclic_sector_decomp_with_letter_and_isometry_after_blocking_of_isPeriodic A hA
  have hsum := h.2.1
  have hdim := IsCyclicSectorDecomp.dim_ne_zero ⟨P, φ, h⟩
  have htrace (k : Fin m) : Matrix.trace (P k) = (dim k : ℂ) := by
    simpa only [hP k, hV k, Matrix.trace_one, Fintype.card_fin] using
      Matrix.trace_mul_comm (V k) (V k)ᴴ
  have hsumdim : ∑ k, dim k = D := Nat.cast_injective (by
    simpa only [Nat.cast_sum, Matrix.trace_sum, htrace, Matrix.trace_one, Fintype.card_fin]
      using congrArg Matrix.trace hsum : (↑(∑ k, dim k) : ℂ) = (D : ℂ))
  calc
    m = ∑ _k : Fin m, 1 := by simp
    _ ≤ ∑ k, dim k := Finset.sum_le_sum fun k _ ↦ Nat.pos_of_ne_zero (hdim k)
    _ = D := hsumdim

end MPSTensor

end
