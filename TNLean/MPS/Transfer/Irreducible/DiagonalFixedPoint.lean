/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.Irreducible.InvariantProjection
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TNLean.MPS.Tensor.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
import QICLean.Kraus.Transfer
import QICLean.Channel.Irreducible.Ergodicity
import QICLean.Channel.Irreducible.AdjointFamily
import TNLean.MPS.Tensor.DirectSum.InvariantSubspaceDecomp
import QICLean.Channel.KrausMap.KrausMap

/-!
# Irreducible Form II: diagonal positive-definite fixed point

This module connects the irreducible-block decomposition (`CanonicalFormReduction.lean`)
to channel / QPF normalization, following:

* Cirac–Pérez-García–Schuch–Verstraete, arXiv:1606.00608, Appendix A
  (CFII definition: TP + full-rank diagonal fixed point), and
* De las Cuevas–Cirac–Schuch–Pérez-García, arXiv:1708.00029, Section 2.1
  (irreducible form II discussion, diagonal fixed point).

## Main results

### Main result: CFII-style diagonal fixed point

* `MPSTensor.exists_unitary_diag_posDef_fixedPoint_of_TP_of_isIrreducibleFamily`:
  for a trace-preserving / left-canonical irreducible MPS tensor, there exists a
  unitary conjugation such that the conjugated tensor is still left-canonical and has a
  diagonal positive-definite fixed point.

## References

* [Cirac et al., arXiv:1606.00608, Section 2.3 and Appendix A][Cirac2017Annals]
* [De las Cuevas et al., arXiv:1708.00029, Section 2.1][DeLasCuevas2017Irreducible]
* [Pérez-García et al., quant-ph/0608197, Theorem 3][PerezGarcia2007]

## Irreducibility and conjugate-transposed Kraus families

This file develops dual fixed-point diagonalization for conjugate-transposed
Kraus families. Generic irreducibility transport is supplied by QICLean.

## Shared Kraus-adjoint setup for cyclic-sector arguments

This file collects the common conversion from an irreducible TP MPS tensor to
the conjugate-transposed Kraus family used in cyclic-sector decompositions.
-/

@[expose] public section

open MPTensor

section

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-! ## Part 2: CFII-style diagonal positive-definite fixed point -/

section CFII

/-- The transfer map of a unitary-conjugated tensor equals the
conjugation of the original transfer map.

For `B i = U† A i U`, we have `E_B(X) = U† E_A(U X U†) U`. -/
theorem transferMap_unitaryConj
    (A : MPTensor α (Fin D)) (U : Matrix.unitaryGroup (Fin D) ℂ)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    Kraus.mapLM (ι := α) (n := Fin D)
      (fun i => (↑U : Matrix _ _ ℂ)ᴴ * A i * (↑U : Matrix _ _ ℂ)) X =
    (↑U : Matrix _ _ ℂ)ᴴ *
      (Kraus.mapLM (ι := α) (n := Fin D) A
        ((↑U : Matrix _ _ ℂ) * X * (↑U : Matrix _ _ ℂ)ᴴ)) *
    (↑U : Matrix _ _ ℂ) := by
  simp only [Kraus.transferMap_apply, Finset.mul_sum, Finset.sum_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **CFII diagonal fixed point for left-canonical irreducible tensors.**

Given a trace-preserving / left-canonical irreducible MPS tensor `A`, there exists a
unitary `U` and a diagonal positive-definite matrix `Λ` such that:
1. The conjugated tensor `B i := U† A i U` is still trace-preserving / left-canonical.
2. `Λ` is a fixed point of the transfer map of `B`.

This is the key step in reducing to "Canonical Form II" from
Cirac et al. arXiv:1606.00608 Appendix A. -/
theorem exists_unitary_diag_posDef_fixedPoint_of_TP_of_isIrreducibleFamily
    (A : MPTensor α (Fin D))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrr : Kraus.IsIrreducibleFamily (ι := α) (n := Fin D) A)
    (hD : 0 < D) :
    ∃ (U : Matrix.unitaryGroup (Fin D) ℂ)
      (Λ : Matrix (Fin D) (Fin D) ℂ),
        Λ.PosDef ∧ Λ.IsDiag ∧
        (∑ i : α, ((↑U : Matrix _ _ ℂ)ᴴ * A i * (↑U : Matrix _ _ ℂ))ᴴ
                      * ((↑U : Matrix _ _ ℂ)ᴴ * A i * (↑U : Matrix _ _ ℂ)) = 1) ∧
        Kraus.mapLM (ι := α) (n := Fin D)
          (fun i => (↑U : Matrix _ _ ℂ)ᴴ * A i * (↑U : Matrix _ _ ℂ)) Λ = Λ := by
  have : NeZero D := ⟨hD.ne'⟩
  obtain ⟨ρ, -, hρ, hfix, -⟩ := IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible _
    (Kraus.isPositiveMap_mapLM A) (Kraus.isTracePreservingMap_mapLM_of_isTP A hTP)
    (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr)
  have hH := hρ.isHermitian
  let U := hH.eigenvectorUnitary
  have hUU : (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * U = 1 := Matrix.UnitaryGroup.star_mul_self U
  have hUU' : (U : Matrix (Fin D) (Fin D) ℂ) * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem U.prop
  set Λ : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun j => (hH.eigenvalues j : ℂ) with hΛ
  have hspec : ρ = U * Λ * (U : Matrix (Fin D) (Fin D) ℂ)ᴴ := by
    simpa [U, hΛ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  refine ⟨U, Λ, ?_, Matrix.isDiag_diagonal _, ?_, ?_⟩
  · rw [Matrix.posDef_diagonal_iff]
    exact fun j => Complex.zero_lt_real.mpr (hH.posDef_iff_eigenvalues_pos.mp hρ j)
  · calc
      _ = (U : Matrix (Fin D) (Fin D) ℂ)ᴴ * (∑ i, (A i)ᴴ * A i) * U := by
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        simp only [← Matrix.mul_assoc (U : Matrix (Fin D) (Fin D) ℂ) _ᴴ, hUU', Matrix.one_mul]
      _ = 1 := by rw [hTP, Matrix.mul_one, hUU]
  · rw [transferMap_unitaryConj, ← hspec, hfix, hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hUU, Matrix.one_mul, Matrix.mul_assoc, hUU, Matrix.mul_one]

end CFII

end MPSTensor

end

section

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- **Dual fixed-point diagonalization in PGVWC07 unital orientation.**

Pérez-García, Verstraete, Wolf, and Cirac, Theorem `Th:TIcanonical`, proof
lines 827--832.  If an irreducible block is already in the unital orientation
`∑ᵢ Aᵢ Aᵢ† = I`, then applying the fixed-point argument to the conjugate-transposed
Kraus family gives a positive-definite fixed point of the dual map.  A unitary
gauge diagonalizes that fixed point while preserving the unital normalization
and the finite-ring matrix product vectors. -/
/- Note (for maintainers): the proof reuses the trace-preserving diagonalization
theorem for the conjugate-transposed Kraus family. This keeps the PGVWC07
orientation explicit without repeating the spectral argument. -/
theorem exists_unitary_diag_posDef_adjointFixedPoint_of_unital_of_isIrreducibleFamily
    (A : MPTensor α (Fin D))
    (hUnital : ∑ i : α, A i * (A i)ᴴ = 1)
    (hIrr : Kraus.IsIrreducibleFamily (ι := α) (n := Fin D) A)
    (hD : 0 < D) :
    ∃ (U : Matrix.unitaryGroup (Fin D) ℂ)
      (Λ : Matrix (Fin D) (Fin D) ℂ),
        let B : MPTensor α (Fin D) :=
          fun i =>
            (↑U : Matrix (Fin D) (Fin D) ℂ)ᴴ * A i *
              (↑U : Matrix (Fin D) (Fin D) ℂ);
        SameMPV A B ∧
        Λ.PosDef ∧ Λ.IsDiag ∧
        (∑ i : α, B i * (B i)ᴴ = 1) ∧
        Kraus.mapLM (ι := α) (n := Fin D) (fun i => (B i)ᴴ) Λ = Λ := by
  obtain ⟨U, Λ, hΛ, hdiag, hTP, hfix⟩ :=
    exists_unitary_diag_posDef_fixedPoint_of_TP_of_isIrreducibleFamily (fun i => (A i)ᴴ)
      (by simpa using hUnital)
      (Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM _
        (Kraus.isIrreducibleMap_mapLM_conjTranspose A
          (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr))) hD
  exact ⟨U, Λ, fun N σ => sameMPV_conj_unitary A U N σ, hΛ, hdiag,
    by simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hTP,
    by simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hfix⟩

end MPSTensor

end

section

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor


/-- From an irreducible TP tensor, derive the conjugate-transposed Kraus family `K`,
its unitality and irreducibility, and a `PosDef` fixed point `ρ` of `Kraus.adjointMap K`.

This bundles the common setup shared by cyclic-sector decomposition arguments. -/
theorem conjTranspose_kraus_setup
    {α : Type*} [Fintype α] {D : ℕ} [NeZero D]
    (A : MPTensor α (Fin D))
    (hTP : ∑ i : α, (A i)ᴴ * A i = 1)
    (hIrr : Kraus.IsIrreducibleFamily A) :
    ∃ (K : MPTensor α (Fin D))
      (_ : Kraus.IsUnital (ι := α) (n := Fin D) K)
      (_ : IsIrreducibleMap (Kraus.mapLM (ι := α) (n := Fin D) K))
      (ρ : Matrix (Fin D) (Fin D) ℂ)
      (_ : ρ.PosDef)
      (_ : Kraus.adjointMap K ρ = ρ),
      K = fun i => (A i)ᴴ := by
  have hIrrA := Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hIrr
  obtain ⟨ρ, -, hρ, hfix, -⟩ := IsPositiveMap.exists_unique_density_fixedPoint_of_irreducible _
    (Kraus.isPositiveMap_mapLM A) (Kraus.isTracePreservingMap_mapLM_of_isTP A hTP) hIrrA
  exact ⟨fun i => (A i)ᴴ, Kraus.isUnital_conjTranspose hTP,
    Kraus.isIrreducibleMap_mapLM_conjTranspose A hIrrA, ρ, hρ,
    by simpa [Kraus.adjointMap, Kraus.transferMap_apply, Matrix.mul_assoc] using hfix, rfl⟩

end MPSTensor

end
