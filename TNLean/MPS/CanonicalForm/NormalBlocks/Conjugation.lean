/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Matrix.MatrixInvolutionConjugation
public import TNLean.MPS.CanonicalForm.Definitions
import QICLean.Channel.Peripheral.Spectrum.AntilinearConjugation
import QICLean.Kraus.Blocking
import QICLean.Kraus.Transfer

/-!
# MPS canonical-form conjugation

Entrywise complex conjugation preserves injectivity, normality, left-canonical normalization,
and the transfer-map fixed-point equations used in canonical forms.

## Main definitions

* `MPSTensor.mapStar`: entrywise complex conjugation of an MPS tensor.

## Main results

* `Kraus.IsInjective.mapStar`: conjugation preserves injectivity.
* `Kraus.IsNormal.mapStar`: conjugation preserves normality.
* `MPTensor.IsLeftCanonical.mapStar`: conjugation preserves left-canonical normalization.
* `MPTensor.GaugeEquiv.mapStar`: conjugation preserves gauge equivalence.
* `MPSTensor.transferMap_mapStar_eq_entrywiseConjTransport`: conjugating the tensor
  conjugates its transfer map anti-linearly, as an operator identity.
* `Kraus.IsIrreducibleFamily.mapStar`: conjugation preserves irreducibility.
* `MPTensor.IsNormalTensor.mapStar`: conjugation preserves normalized normal tensors.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder Kraus
open Kraus (isNBlkInjective_iff_isInjective_block)

variable {α : Type*} [Fintype α] {D : ℕ}

namespace MPSTensor

/-- Entrywise complex conjugation of every letter of an MPS tensor. -/
def mapStar (A : MPTensor α (Fin D)) : MPTensor α (Fin D) :=
  fun i ↦ (A i).map (starRingEnd ℂ)

omit [Fintype α] in
/-- Entrywise conjugation evaluated at one physical letter. -/
@[simp] theorem mapStar_apply (A : MPTensor α (Fin D)) (i : α) :
    mapStar A i = (A i).map (starRingEnd ℂ) := rfl

omit [Fintype α] in
/-- Entrywise conjugation is an involution on MPS tensors. -/
@[simp] theorem mapStar_mapStar (A : MPTensor α (Fin D)) :
    mapStar (mapStar A) = A := by
  ext i β γ
  simp [mapStar, Matrix.map_apply]

end MPSTensor

namespace Kraus

omit [Fintype α] in
/-- Entrywise conjugation preserves algebraic injectivity. -/
theorem IsInjective.mapStar {A : MPTensor α (Fin D)} (hA : IsInjective A) :
    IsInjective (MPSTensor.mapStar A) := by
  classical
  rw [IsInjective]
  apply top_unique
  intro X _
  have hmem : X.map (starRingEnd ℂ) ∈ Submodule.span ℂ (Set.range A) := by
    rw [hA]
    trivial
  have hconj : ∀ Y ∈ Submodule.span ℂ (Set.range A),
      Y.map (starRingEnd ℂ) ∈ Submodule.span ℂ (Set.range (MPSTensor.mapStar A)) := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem Z hZ =>
        obtain ⟨i, rfl⟩ := hZ
        exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add Y Z _ _ hY hZ =>
        rw [show (Y + Z).map (starRingEnd ℂ) =
          Y.map (starRingEnd ℂ) + Z.map (starRingEnd ℂ) by
            ext i j; simp]
        exact Submodule.add_mem _ hY hZ
    | smul c Y _ hY =>
        rw [Matrix.map_smul_starRingEnd]
        exact Submodule.smul_mem _ (star c) hY
  have := hconj _ hmem
  convert this using 1
  ext i j
  simp [Matrix.map_apply]

end Kraus

namespace MPSTensor

omit [Fintype α] in
/-- Word evaluation commutes with entrywise complex conjugation. -/
theorem evalWord_mapStar (A : MPTensor α (Fin D)) (w : List α) :
    Kraus.evalWord (mapStar A) w = (Kraus.evalWord A w).map (starRingEnd ℂ) := by
  induction w with
  | nil => simp
  | cons i w ih =>
      simp only [Kraus.evalWord, mapStar_apply, ih]
      exact ((starRingEnd ℂ).mapMatrix.map_mul (A i) (Kraus.evalWord A w)).symm

end MPSTensor

namespace Kraus

omit [Fintype α] in
/-- Entrywise conjugation preserves positive-length block injectivity, hence normality. -/
theorem IsNormal.mapStar [Finite α] {A : MPTensor α (Fin D)} (hA : IsNormal A) :
    IsNormal (MPSTensor.mapStar A) := by
  have := Fintype.ofFinite α
  obtain ⟨N, hN, hInj⟩ := hA
  refine ⟨N, hN, ?_⟩
  rw [isNBlkInjective_iff_isInjective_block] at hInj ⊢
  have hConj := hInj.mapStar
  convert hConj using 1
  funext σ
  simp only [Kraus.block_apply, MPSTensor.mapStar_apply, MPSTensor.evalWord_mapStar]

end Kraus

namespace MPSTensor

/-- Left-canonical normalization is preserved by entrywise complex conjugation. -/
theorem _root_.MPTensor.IsLeftCanonical.mapStar {A : MPTensor α (Fin D)} (hA : IsLeftCanonical A) :
    IsLeftCanonical (mapStar A) := by
  classical
  rw [IsLeftCanonical] at hA ⊢
  calc
    ∑ i, (MPSTensor.mapStar A i)ᴴ * MPSTensor.mapStar A i =
        (∑ i, (A i)ᴴ * A i).map (starRingEnd ℂ) := by
      rw [show (∑ i, (A i)ᴴ * A i).map (starRingEnd ℂ) =
        ∑ i, ((A i)ᴴ * A i).map (starRingEnd ℂ) by
      exact map_sum ((starRingEnd ℂ).mapMatrix) _ Finset.univ]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.map_mul, Matrix.conjTranspose_map (starRingEnd ℂ) (by simp [Function.Semiconj])]
      rfl
    _ = 1 := by rw [hA]; simp

omit [Fintype α] in
/-- Gauge equivalence is preserved by entrywise complex conjugation.

This conjugates the invertible gauge in the relation of arXiv:1606.00608,
lines 264--268. -/
theorem _root_.MPTensor.GaugeEquiv.mapStar {A B : MPTensor α (Fin D)} (h : GaugeEquiv A B) :
    GaugeEquiv (mapStar A) (mapStar B) := by
  obtain ⟨X, hX⟩ := h
  let f : Matrix (Fin D) (Fin D) ℂ →+* Matrix (Fin D) (Fin D) ℂ :=
    (starRingEnd ℂ).mapMatrix
  let Xbar : GL (Fin D) ℂ := (Units.map f.toMonoidHom) X
  refine ⟨Xbar, fun i ↦ ?_⟩
  rw [mapStar_apply, mapStar_apply, hX i, Matrix.map_mul, Matrix.map_mul]
  rfl

/-- A diagonal positive-definite complex matrix is fixed by entrywise conjugation. -/
theorem map_star_eq_self_of_posDef_isDiag
    {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℂ} (hΛpos : Λ.PosDef) (hΛdiag : Λ.IsDiag) :
    Λ.map (starRingEnd ℂ) = Λ := by
  ext i j
  by_cases hij : i = j
  · subst j
    simpa [Matrix.map_apply] using hΛpos.1.apply i i
  · simp [Matrix.map_apply, hΛdiag hij]

/-- The transfer map of an entrywise-conjugated tensor is the anti-linear conjugate of the
original transfer map: as operators on the matrix space, conjugating the tensor conjugates
the transfer map of arXiv:1606.00608, lines 219--225, by the entrywise-conjugation
involution on both sides. -/
theorem transferMap_mapStar_eq_entrywiseConjTransport (A : MPTensor α (Fin D)) :
    Kraus.mapLM (mapStar A) =
      entrywiseConjTransport (Kraus.mapLM (ι := α) (n := Fin D) A) := by
  classical
  apply LinearMap.ext
  intro X
  rw [entrywiseConjTransport_apply]
  simp only [Kraus.transferMap_apply]
  rw [show (∑ i, A i * X.map (starRingEnd ℂ) * (A i)ᴴ).map (starRingEnd ℂ) =
      ∑ i, (A i * X.map (starRingEnd ℂ) * (A i)ᴴ).map (starRingEnd ℂ) by
    exact map_sum ((starRingEnd ℂ).mapMatrix) _ Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_starRingEnd_map_starRingEnd,
    Matrix.conjTranspose_map (starRingEnd ℂ) (by simp [Function.Semiconj])]
  rfl

/-- The transfer map of an entrywise-conjugated tensor is the conjugate of the original
transfer map on conjugated inputs: the pointwise form of the operator identity
`transferMap_mapStar_eq_entrywiseConjTransport` (arXiv:1606.00608, lines 219--225). -/
theorem transferMap_mapStar (A : MPTensor α (Fin D))
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Kraus.mapLM (mapStar A) (X.map (starRingEnd ℂ)) =
      (Kraus.mapLM A X).map (starRingEnd ℂ) := by
  rw [transferMap_mapStar_eq_entrywiseConjTransport, entrywiseConjTransport_apply,
    Matrix.map_starRingEnd_map_starRingEnd]

end MPSTensor

namespace Kraus

omit [Fintype α] in
/-- Entrywise conjugation preserves irreducibility: an invariant orthogonal projection of
the conjugated tensor conjugates entrywise to an invariant orthogonal projection of the
original tensor. Transports the no-nontrivial-invariant-projection clause of the
normal-tensor definition, arXiv:1606.00608, lines 233--235. -/
theorem IsIrreducibleFamily.mapStar {A : MPTensor α (Fin D)} (hA : IsIrreducibleFamily A) :
    IsIrreducibleFamily (MPSTensor.mapStar A) := by
  rintro ⟨P, ⟨hHerm, hIdem⟩, hP0, hP1, hLower⟩
  refine hA ⟨P.map (starRingEnd ℂ), ⟨?_, ?_⟩, ?_, ?_, fun i ↦ ?_⟩
  · exact (hHerm.map (starRingEnd ℂ) (by simp [Function.Semiconj])).eq
  · rw [← Matrix.map_mul, hIdem]
  · intro h0
    apply hP0
    have := congrArg (fun M => M.map (starRingEnd ℂ)) h0
    simpa using this
  · intro h1
    apply hP1
    have := congrArg (fun M => M.map (starRingEnd ℂ)) h1
    simpa using this
  · have hi := congrArg ((starRingEnd ℂ).mapMatrix) (hLower i)
    simp only [map_mul, map_sub, map_one, map_zero, RingHom.mapMatrix_apply] at hi
    simpa using hi

end Kraus

namespace MPSTensor

/-- Entrywise complex conjugation preserves CPSV normal tensors.

The proof is the direct spectral one: entrywise conjugation of the tensor conjugates the
transfer map anti-linearly, which conjugates its spectrum, preserves its spectral radius,
preserves primitivity, and preserves irreducibility. This transports both clauses of the
normal-tensor definition of arXiv:1606.00608, lines 224--235, across entrywise
conjugation. -/
theorem _root_.MPTensor.IsNormalTensor.mapStar {A : MPTensor α (Fin D)} (hA : IsNormalTensor A) :
    IsNormalTensor (mapStar A) where
  no_invariant_proj := hA.no_invariant_proj.mapStar
  spectral_radius_one := by
    rw [transferMap_mapStar_eq_entrywiseConjTransport,
      spectralRadius_entrywiseConjTransport]
    exact hA.spectral_radius_one
  primitive_transfer := by
    rw [transferMap_mapStar_eq_entrywiseConjTransport]
    exact (IsPrimitive.entrywiseConjTransport_iff _).2 hA.primitive_transfer

end MPSTensor
