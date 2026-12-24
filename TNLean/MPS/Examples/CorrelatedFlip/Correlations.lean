/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.CorrelatedFlip.Operator
public import TNLean.MPS.MPDO.Entropy.Correlations

/-!
# Correlations across a closed ring with zero correlation length

After the definition of zero correlation length for density operators, CPSV16 states that the
correlation functions do not depend on the length of the ring (arXiv:1606.00608, lines 740--742).
This holds for rings on which the two observables stay apart on the arc that is varied. It fails
when they are neighbors on the shorter ring: in Example 4.10 the right qubit of the last spin and
the left qubit of the first spin form a Bell pair mixed by the flips, so the product of their
Pauli operators has expectation `(1 - 2 p) ^ 2`, whereas on every longer ring it vanishes.

**Local fix (positive gaps):** see
`docs/paper-gaps/cpsv16_mpdo_zcl_correlation_length_boundary.tex`.

## Main results

* `periodicTwoPointCorrelation_wrapGap_zero` and `periodicTwoPointCorrelation_wrapGap_pos`: the
  two values.
* `exists_isPhysicalTraceIdempotent_correlation_ne`: zero correlation length does not imply that
  correlation functions are independent of the length.
-/

@[expose] public section

open scoped Matrix

noncomputable section

namespace MPOTensor.CPSVExample410Operator

variable (p : unitInterval)

/-- The Pauli operator `σ_z` of the left qubit of a spin. -/
def leftPauliZ : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun i ↦ if (pairEquiv i).1 = 0 then 1 else -1

/-- The Pauli operator `σ_z` of the right qubit of a spin. -/
def rightPauliZ : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal fun i ↦ if (pairEquiv i).2 = 0 then 1 else -1

private lemma verticalLoopWith_diagonal (f : Fin 4 → ℂ) :
    verticalLoopWith (M p) (Matrix.diagonal f) = ∑ i, f i • M p (i, i) := by
  unfold verticalLoopWith
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single a (fun i _ hi ↦ by
    rw [Matrix.diagonal_apply_ne _ hi.symm, zero_smul]) (by simp), Matrix.diagonal_apply_eq]

private lemma verticalLoopWith_leftPauliZ :
    verticalLoopWith (M p) leftPauliZ = ((1 - 2 * (p : ℝ) : ℝ) : ℂ) •
      !![1 / 2, 0, 0, 1 / 2; 0, 0, 0, 0; 0, 0, 0, 0; -1 / 2, 0, 0, -1 / 2] := by
  have h0 : (finProdFinEquiv (m := 2) (n := 2)).symm (0 : Fin 4) = (0, 0) := by decide
  have h1 : (finProdFinEquiv (m := 2) (n := 2)).symm (1 : Fin 4) = (0, 1) := by decide
  have h2 : (finProdFinEquiv (m := 2) (n := 2)).symm (2 : Fin 4) = (1, 0) := by decide
  have h3 : (finProdFinEquiv (m := 2) (n := 2)).symm (3 : Fin 4) = (1, 1) := by decide
  rw [leftPauliZ, verticalLoopWith_diagonal]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [-Matrix.submatrix_single_equiv, M_self, bondUnit, correlatedFlip, pairEquiv, h0, h1, h2,
      h3, Fin.sum_univ_four] <;>
    ring

private lemma verticalLoopWith_rightPauliZ :
    verticalLoopWith (M p) rightPauliZ = ((1 - 2 * (p : ℝ) : ℝ) : ℂ) •
      !![1 / 2, 0, 0, -1 / 2; 0, 0, 0, 0; 0, 0, 0, 0; 1 / 2, 0, 0, -1 / 2] := by
  have h0 : (finProdFinEquiv (m := 2) (n := 2)).symm (0 : Fin 4) = (0, 0) := by decide
  have h1 : (finProdFinEquiv (m := 2) (n := 2)).symm (1 : Fin 4) = (0, 1) := by decide
  have h2 : (finProdFinEquiv (m := 2) (n := 2)).symm (2 : Fin 4) = (1, 0) := by decide
  have h3 : (finProdFinEquiv (m := 2) (n := 2)).symm (3 : Fin 4) = (1, 1) := by decide
  rw [rightPauliZ, verticalLoopWith_diagonal]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [-Matrix.submatrix_single_equiv, M_self, bondUnit, correlatedFlip, pairEquiv, h0, h1, h2,
      h3, Fin.sum_univ_four] <;>
    ring

/-- The left Pauli insertion absorbs the transfer matrix. -/
private lemma verticalLoopWith_leftPauliZ_mul_pow (n : ℕ) :
    verticalLoopWith (M p) leftPauliZ * physTraceTransfer (M p) ^ n =
      verticalLoopWith (M p) leftPauliZ := by
  have h : verticalLoopWith (M p) leftPauliZ * physTraceTransfer (M p) =
      verticalLoopWith (M p) leftPauliZ := by
    rw [verticalLoopWith_leftPauliZ, physTraceTransfer_M, Matrix.smul_mul]
    congr 1
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [traceProjector, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  induction n with
  | zero => rw [pow_zero, mul_one]
  | succ n ih => rw [pow_succ, ← mul_assoc, ih, h]

/-- The right Pauli insertion is annihilated by the transfer matrix. -/
private lemma verticalLoopWith_rightPauliZ_mul :
    verticalLoopWith (M p) rightPauliZ * physTraceTransfer (M p) = 0 := by
  rw [verticalLoopWith_rightPauliZ, physTraceTransfer_M, Matrix.smul_mul]
  refine smul_eq_zero_of_right _ ?_
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [traceProjector, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- When the two spins are neighbors across the closing bond, the correlation is
`(1 - 2 p) ^ 2`. -/
theorem periodicTwoPointCorrelation_wrapGap_zero (middleGap : ℕ) :
    periodicTwoPointCorrelation (M p) leftPauliZ rightPauliZ middleGap 0 =
      (((1 - 2 * (p : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rw [periodicTwoPointCorrelation, pow_zero, mul_one, verticalLoopWith_leftPauliZ_mul_pow,
    verticalLoopWith_leftPauliZ, verticalLoopWith_rightPauliZ, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.trace_smul]
  simp [Matrix.trace, Fin.sum_univ_four]
  ring

/-- On every longer ring the correlation vanishes. -/
theorem periodicTwoPointCorrelation_wrapGap_pos (middleGap : ℕ) {wrapGap : ℕ}
    (h : 0 < wrapGap) :
    periodicTwoPointCorrelation (M p) leftPauliZ rightPauliZ middleGap wrapGap = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [periodicTwoPointCorrelation, pow_succ', ← mul_assoc,
    mul_assoc _ (verticalLoopWith (M p) rightPauliZ), verticalLoopWith_rightPauliZ_mul, mul_zero,
    zero_mul, Matrix.trace_zero]

/-- **Zero correlation length does not make correlation functions independent of the length.** The
ring of Bell pairs generates density operators and its transfer matrix is idempotent, but for any
fixed separation of two observables the correlation takes different values on the ring on which
they are neighbors across the closing bond and on the next longer ring. This contradicts the
unrestricted reading of arXiv:1606.00608, lines 740--742. -/
theorem exists_isPhysicalTraceIdempotent_correlation_ne :
    ∃ N : MPOTensor 4 4, IsMPDO N ∧ IsPhysicalTraceIdempotent N ∧
      ∃ O₁ O₂ : Matrix (Fin 4) (Fin 4) ℂ, ∀ middleGap : ℕ,
        periodicTwoPointCorrelation N O₁ O₂ middleGap 0 ≠
          periodicTwoPointCorrelation N O₁ O₂ middleGap 1 := by
  refine ⟨M 0, M_isMPDO 0, physTraceTransfer_M_sq 0, leftPauliZ, rightPauliZ, fun g ↦ ?_⟩
  rw [periodicTwoPointCorrelation_wrapGap_zero, periodicTwoPointCorrelation_wrapGap_pos 0 g one_pos]
  simp

end MPOTensor.CPSVExample410Operator
