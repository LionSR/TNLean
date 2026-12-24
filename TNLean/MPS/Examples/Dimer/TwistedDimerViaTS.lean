/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.KrausMap.KrausAction
public import TNLean.MPS.Examples.Dimer.TwistedDimerMPDO
public import TNLean.MPS.Operator.DensityOperator.RFPViaTS
public import TNLean.MPS.Examples.Dimer.TwistedDimerFactorStates
public import TNLean.MPS.Operator.DensityOperator.RFPBondInsertion
import QICLean.Channel.KrausMap.KrausMap

/-!
# The twisted quantum dimer is a renormalization fixed point

The $\mathbb Z_2$-twisted quantum dimer satisfies the renormalization fixed-point condition of
arXiv:1606.00608, Definition 4.1. The tensor is a project example motivated by the
length-dependence question after Theorem 4.14 of that paper (lines 995--1010); it is not a tensor
stated in the source.

The map from one site to two inserts between the two qubits of the site the bond state `sigma`
and, next to it, a uniform flag `g`; it hands the flag `f + g` to the first site and `g` to the
second, and then applies the controlled flag flip `localV` to the inserted bond and the second
flag. The flip turns `sigma ⊗ Z ^ k` into `bondState k ⊗ Z ^ k` (`localV_conjugate`), which is the
bond factor of the two-site physical operator in the block `k`. The map from two sites to one
undoes the flip and traces out the bond and one flag.

## Main results

* `physClose2_T_eq_conj`: the two-site physical operator as the image of the one-site one.
* `isRFPViaTS_T`: the twisted quantum dimer satisfies Definition 4.1.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Definition 4.1 (lines 645--659) and Theorem 4.14 with lines 995--1010
  (the twisted dimer is a project example, not a tensor stated in the source)
-/

@[expose] public section

open scoped BigOperators Matrix Kronecker ComplexOrder

noncomputable section

namespace MPOTensor.TwistedDimer

/-- Regroup a site `(l, r, f)` and an inserted cell `((u, v), g)` into the two sites
`(l, u, f + g)` and `(v, r, g)`. -/
def cellInsertionEquiv : Fin 8 × Cell ≃ Fin 8 × Fin 8 where
  toFun a := (physIdx (bitL a.1) a.2.1.1 (bitF a.1 + a.2.2), physIdx a.2.1.2 (bitR a.1) a.2.2)
  invFun a := (physIdx (bitL a.1) (bitR a.2) (bitF a.1 + bitF a.2),
    ((bitR a.1, bitL a.2), bitF a.2))
  left_inv a := by
    have h (f g : Fin 2) : f + g + g = f := by decide +revert
    simp [h, physIdx_bits]
  right_inv a := by
    have h (f g : Fin 2) : f + g + g = f := by decide +revert
    simp [h, physIdx_bits]

/-- Split two sites into the outer qubits with the first flag, and the cell formed by the two
inner qubits and the second flag. -/
def outerCellEquiv : Fin 8 × Fin 8 ≃ (Fin 2 × Fin 2 × Fin 2) × Cell where
  toFun a := ((bitL a.1, bitR a.2, bitF a.1), ((bitR a.1, bitL a.2), bitF a.2))
  invFun a := (physIdx a.1.1 a.2.1.1 a.1.2.2, physIdx a.2.1.2 a.1.2.1 a.2.2)
  left_inv a := by simp [physIdx_bits]
  right_inv a := by simp

/-- The part of the two-site physical operator carried by the outer qubits and the first flag, in
the block `k`. -/
private def outerFactor (X : Matrix (Fin 8) (Fin 8) ℂ) (k : Fin 2) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b => (Cmat k a.1 b.1 / 2 : ℂ) * flagMatrix k a.2.2 b.2.2 *
    X (physIdx a.2.1 b.2.1 k) (physIdx a.1 b.1 k)

private lemma physClose2_T_eq_sum (X : Matrix (Fin 8) (Fin 8) ℂ) :
    physClose2 T X =
      (∑ k, outerFactor X k ⊗ₖ ((1 / 2 : ℂ) • bondState k ⊗ₖ flagMatrix k)).submatrix
        outerCellEquiv outerCellEquiv := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rw [physClose2_T]
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kronecker_apply, outerFactor,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, bondState_apply, outerCellEquiv,
    Equiv.coe_fn_mk, flagMatrix, Matrix.diagonal_apply, IsBondMatchedPair, coef]
  split_ifs <;> simp_all
  ring_nf

private lemma insertion_eq_sum (X : Matrix (Fin 8) (Fin 8) ℂ) :
    (physClose1 T X ⊗ₖ (sigma ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))).submatrix
        cellInsertionEquiv.symm cellInsertionEquiv.symm =
      (∑ k, outerFactor X k ⊗ₖ ((1 / 2 : ℂ) • sigma ⊗ₖ flagMatrix k)).submatrix
        outerCellEquiv outerCellEquiv := by
  have htau (k f g : Fin 2) : tau k (f + g) = tau k f * tau k g := by
    fin_cases k <;> fin_cases f <;> fin_cases g <;> simp [tau]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.kronecker_apply, outerFactor,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, outerCellEquiv, cellInsertionEquiv,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, physClose1_T, coef_physIdx, bitL_physIdx, bitR_physIdx,
    flagMatrix, Matrix.diagonal_apply, Matrix.one_apply, htau, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h₂ : bitF i₂ = bitF j₂
  · by_cases h₁ : bitF i₁ = bitF j₁
    · simp [h₁, h₂]
      ring_nf
    · simp [h₁, h₂]
  · simp [h₂]

/-- The controlled flag flip on the inner qubits and the second flag of two sites. -/
def twoSiteUnitary : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
  ((1 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ) ⊗ₖ localV).submatrix
    outerCellEquiv outerCellEquiv

private lemma twoSiteUnitary_conjTranspose : twoSiteUnitaryᴴ = twoSiteUnitary := by
  rw [twoSiteUnitary, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, localV_conjTranspose]

lemma twoSiteUnitary_conjTranspose_mul : twoSiteUnitaryᴴ * twoSiteUnitary = 1 := by
  rw [twoSiteUnitary_conjTranspose, twoSiteUnitary, Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul, localV_mul_self, one_mul, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

/-- The two-site physical operator of the twisted dimer is its one-site physical operator with
the bond state and a uniform flag inserted, conjugated by the controlled flag flip. -/
theorem physClose2_T_eq_conj (X : Matrix (Fin 8) (Fin 8) ℂ) :
    physClose2 T X = twoSiteUnitary *
      (physClose1 T X ⊗ₖ (sigma ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))).submatrix
        cellInsertionEquiv.symm cellInsertionEquiv.symm * twoSiteUnitaryᴴ := by
  rw [insertion_eq_sum, twoSiteUnitary_conjTranspose, twoSiteUnitary, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, physClose2_T_eq_sum, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := localV_conjugate k
  rw [localV_conjTranspose] at h
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    mul_smul_comm, smul_mul_assoc, h]

/-- **The $\mathbb Z_2$-twisted quantum dimer is a renormalization fixed point** in the sense of
arXiv:1606.00608, Definition 4.1 (paper label RFPMixedTS, line 657). The tensor is a project
example, not a tensor stated in the source. -/
theorem isRFPViaTS_T : IsRFPViaTS T :=
  isRFPViaTS_of_physClose2_eq_conj T cellInsertionEquiv (ω := sigma ⊗ₖ ((1 / 2 : ℂ) • 1))
    (sigma_posSemidef.kronecker (Matrix.PosSemidef.one.smul (by positivity)))
    (by rw [Matrix.trace_kronecker, trace_sigma]; simp [Matrix.trace_smul])
    twoSiteUnitary_conjTranspose_mul physClose2_T_eq_conj

end MPOTensor.TwistedDimer
