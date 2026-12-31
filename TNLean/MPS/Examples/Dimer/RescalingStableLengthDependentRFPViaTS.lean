/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dimer.RescalingStableLengthDependentRFP
public import TNLean.MPS.Operator.DensityOperator.RFPViaTS
public import TNLean.Algebra.QubitBasics
import Mathlib.RingTheory.PiTensorProduct
import TNLean.MPS.Operator.DensityOperator.RFPBondInsertion

/-!
# The rescaling-stable example is a renormalization fixed point

The tensor `R` of `TNLean.MPS.Examples.Dimer.RescalingStableLengthDependentRFP` satisfies the
renormalization fixed-point condition of Definition 4.1 (`MPOTensor.IsRFPViaTS`). Its two-site
physical operator is the one-site physical operator on the first bit of the first site and the
second bit of the second site, tensored with the density operator `bondInsertion` on the two bits
in between; so `MPOTensor.isRFPViaTS_of_physClose2_eq_mul` applies.

`IsRFPViaTS M` does not presuppose the source's canonical-form hypothesis: it is the bare
existence of trace-preserving completely positive maps `S`, `T` on the physical indices with
`S[physClose2 M X] = physClose1 M X` and `T[physClose1 M X] = physClose2 M X` for all virtual
operators `X`.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Definition 4.1, lines 645--659, and Theorem 4.14
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace MPOTensor.RescalingStableLengthDependentRFP

/-- The density operator on the two bits between neighbouring sites: the bits agree, and the
common bit carries `(25/32) • wMat`.

Project example; not from CPSV16. -/
noncomputable def bondInsertion : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun b c => if b.1 = b.2 ∧ c.1 = c.2 then (25/32 : ℂ) * wMat b.1 c.1 else 0

lemma bondInsertion_posSemidef : bondInsertion.PosSemidef := by
  let v : Fin 2 × Fin 2 → ℂ := fun b => if b.1 = b.2 then 1 else 0
  have h : bondInsertion =
      (25/32 : ℂ) • (Matrix.vecMulVec v (star v) ⊙ wMat.submatrix Prod.fst Prod.fst) := by
    ext b c
    by_cases hb : b.1 = b.2 <;> by_cases hc : c.1 = c.2 <;>
      simp [bondInsertion, v, Matrix.vecMulVec_apply, hb, hc]
  rw [h]
  exact ((Matrix.posSemidef_vecMulVec_self_star v).hadamard
    (wMat_posSemidef.submatrix Prod.fst)).smul (by positivity)

lemma trace_bondInsertion : bondInsertion.trace = 1 := by
  norm_num [Matrix.trace, bondInsertion, Fintype.sum_prod_type, Fin.sum_univ_two, wMat]

/-- The two-site physical operator of `R` is its one-site physical operator on the two outer
bits, tensored with `bondInsertion` on the two inner bits.

Project example; not from CPSV16. -/
lemma physClose2_R_apply (X : Matrix (Fin 4) (Fin 4) ℂ) (l r l' r' u v u' v' : Fin 2) :
    physClose2 R X (Fin.twoProdEquiv (l, u), Fin.twoProdEquiv (v, r)) (Fin.twoProdEquiv (l', u'),
        Fin.twoProdEquiv (v', r')) =
      physClose1 R X (Fin.twoProdEquiv (l, r)) (Fin.twoProdEquiv (l', r')) * bondInsertion (u,
          v) (u', v') := by
  simp only [physClose2_apply, physClose1_apply, R_eq_vecMulVec, bondBit1_eq_bondEquiv_symm_fst,
    bondBit2_eq_bondEquiv_symm_snd, Equiv.symm_apply_apply, smul_mul_assoc, Matrix.mul_smul,
    Matrix.vecMulVec_mul_vecMulVec, dotProduct_A_col]
  simp only [Matrix.vecMulVec_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.vecMulVec_mul,
    Matrix.trace_vecMulVec, smul_eq_mul, bondInsertion, Matrix.of_apply]
  split_ifs <;> ring

/-- **`R` satisfies the renormalization fixed-point condition of Definition 4.1.** -/
theorem isRFPViaTS_R : IsRFPViaTS R :=
  isRFPViaTS_of_physClose2_eq_mul R Fin.twoProdEquiv bondInsertion_posSemidef trace_bondInsertion
    physClose2_R_apply

end MPOTensor.RescalingStableLengthDependentRFP
