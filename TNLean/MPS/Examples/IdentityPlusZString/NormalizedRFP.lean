/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.IdentityPlusZString.Literal
public import TNLean.MPS.Operator.DensityOperator.RFPBondInsertion
import TNLean.MPS.CanonicalForm.SimpleMPO.SimpleScaling
import QICLean.Channel.KrausMap.KrausMap

/-!
# The density-normalized channel fixed point of CPSV16 Example 4.12

CPSV16 Example 4.12 prints a tensor `M` generating
`I^{⊗ N} + σ_z^{⊗ N}`. Its positive-length trace is `2 ^ N`, so the tensor-level
rescaling
\[
  \widehat M=\tfrac12 M
\]
generates the normalized density family. This file proves the exact scalar law,
shows that two sites are one site at their parity together with a uniform bit, and proves the two
trace-preserving completely positive map equations of CPSV16 Definition 4.1.

The horizontal normal-block weights of `\widehat M` have modulus `1 / √2`, not
one. Thus the theorem here concerns the bare channel predicate `IsRFPViaTS`; it
does not assert the line-246 global unit-weight convention. This scale tension
is documented in <https://sirui-lu.com/QICLean/paper-gaps/cpsv16_unit_weight_rfp_scale_tension.pdf>.

**Local fix (normalization):** The source prints the unscaled tensor `M` (omitting the
factor `1 / 2`), whose positive-length MPO has trace `2 ^ N`, whose physical-trace
transfer is not idempotent, and for which the channel equations are impossible. These
declarations concern the density-normalized representative `Mhat = (1 / 2) • M`; see
<https://sirui-lu.com/QICLean/paper-gaps/cpsv16_example_4_12_normalization.pdf>.
Applies to `Mhat`, `mpo_Mhat`, `mpo_Mhat_eq_normalizedMPO_M`, `trace_mpo_Mhat`,
`Mhat_isMPDO`, `physClose2_Mhat`, `Mhat_isRFPViaTS`.

## Main results

* `Mhat`: the density-normalized representative `(1 / 2) • M`.
* `mpo_Mhat_eq_normalizedMPO_M`: its positive-length MPO is the normalized MPO
  of the printed tensor.
* `Mhat_isMPDO`: the corrected representative generates positive operators.
* `physClose2_Mhat`: two sites are one site at their parity together with a uniform bit.
* `Mhat_isRFPViaTS`: the corrected representative satisfies both channel
  equations of Definition 4.1.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Definition 4.1,
  lines 638--660, and Example 4.12, lines 932--939.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker

noncomputable section

namespace MPOTensor.CPSVExample412NormalizedRFP

/-- The density-normalized representative of the tensor printed in CPSV16
Example 4.12.

Source comparison: CPSV16, arXiv:1606.00608, Example 4.12, lines 932--938. -/
def Mhat : MPOTensor 2 2 :=
  ((1 / 2 : ℝ) : ℂ) • CPSVExample412Literal.M

/-- Scaling the printed tensor by `1 / 2` scales its length-`N` periodic MPO by
`(1 / 2) ^ N`.

Source formula: CPSV16, arXiv:1606.00608, Example 4.12, lines 933--936. -/
theorem mpo_Mhat (N : ℕ) :
    mpo Mhat N = (((1 / 2 : ℝ) : ℂ) ^ N) • mpo CPSVExample412Literal.M N := by
  simpa [Mhat] using
    MPOTensor.mpo_smul (((1 / 2 : ℝ) : ℂ)) CPSVExample412Literal.M N

/-- At every positive length, `Mhat` generates the normalized density operator
of the tensor printed in CPSV16 Example 4.12.

Source comparison: CPSV16, arXiv:1606.00608, Example 4.12, lines 933--938. -/
theorem mpo_Mhat_eq_normalizedMPO_M (N : ℕ) (hN : 0 < N) :
    mpo Mhat N = normalizedMPO CPSVExample412Literal.M N := by
  rw [mpo_Mhat, normalizedMPO, CPSVExample412Literal.trace_rho N hN,
    ← inv_pow]
  norm_num

/-- The positive-length periodic MPO of `Mhat` has trace one.

Source comparison: CPSV16, arXiv:1606.00608, Example 4.12, lines 933--938. -/
theorem trace_mpo_Mhat (N : ℕ) (hN : 0 < N) :
    Matrix.trace (mpo Mhat N) = 1 := by
  rw [mpo_Mhat, Matrix.trace_smul, CPSVExample412Literal.trace_rho N hN]
  change (((1 / 2 : ℝ) : ℂ) ^ N) * (2 : ℂ) ^ N = 1
  rw [← mul_pow]
  norm_num

/-- The density-normalized representative generates positive semidefinite
operators at every positive length.

Source comparison: CPSV16, arXiv:1606.00608, Example 4.12, lines 933--938. -/
theorem Mhat_isMPDO : IsMPDO Mhat := by
  simpa [Mhat] using CPSVExample412Literal.M_isMPDO.smul_ofReal
    (r := (1 / 2 : ℝ)) (by norm_num)

/-- Regroup a site `f` and an inserted bit `g` into the two sites `(f + g, g)`, whose parity
is `f`.

Construction witnessing the channel claim in CPSV16, arXiv:1606.00608,
Example 4.12, lines 932--939; the source does not print the maps. -/
def paritySplitEquiv : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 where
  toFun a := (a.1 + a.2, a.2)
  invFun a := (a.1 + a.2, a.2)
  left_inv := by decide
  right_inv := by decide

/-- The two-site physical operator of `Mhat` is its one-site physical operator at the parity of
the two sites, tensored with the uniform state on the second site.

Source comparison: CPSV16, arXiv:1606.00608, equation `eq:Tmap`, lines 650--660, and
Example 4.12, lines 932--939. -/
theorem physClose2_Mhat (X : Matrix (Fin 2) (Fin 2) ℂ) :
    physClose2 Mhat X =
      (physClose1 Mhat X ⊗ₖ ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))).submatrix
        paritySplitEquiv.symm paritySplitEquiv.symm := by
  have hM (p q : Fin 2 × Fin 2) : Mhat (p.1, q.1) * Mhat (p.2, q.2) =
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) p.2 q.2 •
        Mhat (p.1 + p.2, q.1 + q.2) := by
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> fin_cases a <;>
      fin_cases b <;>
      norm_num [Mhat, CPSVExample412Literal.M, CPSVExample412Literal.sigmaZ, SpinCover.pauli,
        Matrix.mul_apply, Fin.sum_univ_two]
  ext p q
  rw [physClose2_apply, hM, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  rfl

/-- The density-normalized representative of CPSV16 Example 4.12 satisfies the
two trace-preserving completely positive map equations of Definition 4.1.

**Scope restriction (canonical weight):** `IsRFPViaTS` isolates the two channel
equations. This theorem does not assert the line-246 unit-weight horizontal
canonical convention; see
<https://sirui-lu.com/QICLean/paper-gaps/cpsv16_unit_weight_rfp_scale_tension.pdf>.

Source comparison: CPSV16, arXiv:1606.00608, Definition 4.1, lines 638--660,
and Example 4.12, lines 932--939. -/
theorem Mhat_isRFPViaTS : IsRFPViaTS Mhat :=
  isRFPViaTS_of_physClose2_eq_conj Mhat paritySplitEquiv (ω := (1 / 2 : ℂ) • 1)
    (Matrix.PosSemidef.one.smul (by positivity)) (by simp [Matrix.trace_smul])
    (U := 1) (by simp) fun X => by
      rw [physClose2_Mhat, Matrix.conjTranspose_one, one_mul, mul_one]

end MPOTensor.CPSVExample412NormalizedRFP
