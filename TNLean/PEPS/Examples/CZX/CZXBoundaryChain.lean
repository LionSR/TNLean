/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.CZX.CZXOnSiteSymmetry
public import TNLean.MPS.Examples.CZX.CZXReviewTensor
public import TNLean.Algebra.QubitBasics
import TNLean.MPS.Examples.CZX.CZXUnitary

/-!
# Constrained CZX boundary coordinates and boundary matrix product unitary

A cyclic sequence of effective plaquette spins labels each boundary leg by
its adjacent pair. The resulting coordinate embedding is an isometry, and on
the closed chain of `N` boundary legs the virtual action `V^{⊗ N}` of the
on-site CZX symmetry intertwines with the CZX matrix product unitary
`X^{⊗ N} D_N` (`CZXCompression.czxTensor`), which equals `(-1)^N` times the
review's printed operator `O(A)` (`CZXCompression.reviewCZXTensor`).

**Local fix (review CZX normalization):**
`onSiteOperator_czxLegOperator_mul_czxBoundaryEmbedding_review` uses the
review's printed matrices `A^{01}`, `A^{10}` (lines 2588–2591); its bra-ket
display at line 2585 carries a factor `2^{-1/2}` per site and is not unitary.
Documented in `docs/paper-gaps/mpu_czx_tensor_normalization.tex`.

## References

- [arXiv:1106.4752](https://arxiv.org/abs/1106.4752), boundary plaquettes and
  effective boundary symmetry, lines 339–345 and 377–385.
- [arXiv:2011.12127](https://arxiv.org/abs/2011.12127), Appendix A,
  "The CZX MPU", lines 2582–2591.
-/

@[expose] public section

open scoped BigOperators Matrix
open Matrix

namespace TNLean.PEPS

variable (N : ℕ) [NeZero N]

/-- The closed chain of `N` boundary legs carrying the effective spins `c`: leg `m` carries the
qubits `(c m, c (m + 1))` of the two plaquettes it touches, so neighbouring legs carry the same
qubit of their common plaquette (arXiv:1106.4752,
`References/1106.4752/source/dDSPTmodel.tex` lines 339–341). -/
def czxBoundaryLegs (c : Fin N → Fin 2) : Fin N → Fin 4 :=
  fun m => Fin.twoProdEquiv (c m, c (m + 1))

theorem czxBoundaryLegs_injective : Function.Injective (czxBoundaryLegs N) := by
  intro c c' h
  funext m
  have := congrArg (fun x => (Fin.twoProdEquiv.symm (x m)).1) h
  simpa [czxBoundaryLegs] using this

/-- The isometric embedding of the effective spins into the configurations of the boundary
legs. -/
def czxBoundaryEmbedding : Matrix (Fin N → Fin 4) (Fin N → Fin 2) ℂ :=
  Matrix.of fun x c => if x = czxBoundaryLegs N c then 1 else 0

theorem czxBoundaryEmbedding_conjTranspose_mul_self :
    (czxBoundaryEmbedding N)ᴴ * czxBoundaryEmbedding N = 1 := by
  ext c c'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, czxBoundaryEmbedding, Matrix.of_apply,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  simp [(czxBoundaryLegs_injective N).eq_iff]

/-- Source: arXiv:1106.4752, `References/1106.4752/source/dDSPTmodel.tex` lines 339–345 and
377–385; arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex` lines 2582–2587: on the
closed chain of boundary legs subject to the plaquette constraint, the virtual action
`V^{⊗ N}` of the on-site symmetry is the CZX matrix product unitary: it intertwines the
embedding of the effective spins with `X^{⊗ N} D_N`, the operator of `czxTensor`. -/
theorem onSiteOperator_czxLegOperator_mul_czxBoundaryEmbedding :
    onSiteOperator (V := Fin N) czxLegOperator * czxBoundaryEmbedding N =
      czxBoundaryEmbedding N * MPOTensor.mpo CZXCompression.czxTensor N := by
  rw [czxLegOperator, onSiteOperator_monomial, CZXCompression.mpo_czxTensor]
  ext x c
  simp only [Matrix.mul_apply, Matrix.monomial_apply, czxBoundaryEmbedding, Matrix.of_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have hlegs : (Equiv.piCongrRight fun _ : Fin N ↦ czxLegFlip) (czxBoundaryLegs N c) =
      czxBoundaryLegs N (CZXCompression.spinFlip N c) := by
    funext m
    simp [czxBoundaryLegs, CZXCompression.spinFlip_apply]
  have hphase : ∏ m, czxLegPhase (czxBoundaryLegs N c m) =
      (-1 : ℂ) ^ CZXCompression.czExponent c := by
    simp [czxBoundaryLegs, CZXCompression.czExponent, Finset.prod_pow_eq_pow_sum]
  rw [hlegs, hphase]

/-- Source: arXiv:1106.4752, `References/1106.4752/source/dDSPTmodel.tex` lines 339–345: the
effective symmetry on the boundary, the compression of `V^{⊗ N}` to the effective spins, is the
CZX matrix product unitary `X^{⊗ N} D_N`. -/
theorem czxBoundaryEmbedding_conjTranspose_mul_onSiteOperator_mul :
    (czxBoundaryEmbedding N)ᴴ * onSiteOperator (V := Fin N) czxLegOperator *
        czxBoundaryEmbedding N =
      MPOTensor.mpo CZXCompression.czxTensor N := by
  rw [Matrix.mul_assoc, onSiteOperator_czxLegOperator_mul_czxBoundaryEmbedding, ← Matrix.mul_assoc,
    czxBoundaryEmbedding_conjTranspose_mul_self, Matrix.one_mul]

/-- Bridge: arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex` lines 2582–2591: in terms
of the review's tensor with the printed matrices `A^{01}`, `A^{10}`, the boundary action is
`(-1)^N O(A)`. -/
theorem onSiteOperator_czxLegOperator_mul_czxBoundaryEmbedding_review :
    onSiteOperator (V := Fin N) czxLegOperator * czxBoundaryEmbedding N =
      ((-1 : ℂ) ^ N) • (czxBoundaryEmbedding N *
        MPOTensor.mpo CZXCompression.reviewCZXTensor N) := by
  rw [onSiteOperator_czxLegOperator_mul_czxBoundaryEmbedding,
    CZXCompression.mpo_reviewCZXTensor_eq_smul, Matrix.mul_smul, smul_smul, ← pow_add,
    ← two_mul, pow_mul]
  simp

end TNLean.PEPS
