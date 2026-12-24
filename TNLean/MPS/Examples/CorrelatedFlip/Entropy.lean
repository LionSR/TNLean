/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import TNLean.MPS.Examples.CorrelatedFlip.Operator
import TNLean.MPS.Examples.CorrelatedFlip.FlipWeights
import TNLean.MPS.Examples.CorrelatedFlip.Spectrum
import TNLean.MPS.Operator.DensityOperator.MutualInfoMonotone

/-!
# CPSV16 Example 4.10: zero correlation length without saturation of the area law

On the ring of four spins the mutual informations of one and of two spins with the rest satisfy
`I₁ < I₂` for every flip probability `p` other than `0`, `1 / 2` and `1`, and `I₁ = I₂` at these
three values. The tensor has zero correlation length for every `p`.

**Local fix (left-right correlated flip, and the case `p = 1`):** CPSV16 lines 901--902 repeat the
left-qubit label, and line 903 lists only the exceptions `0` and `1 / 2`. At `p = 1` every spin is
flipped, which is a local unitary. See
`docs/paper-gaps/cpsv16_examples_4_10_4_11_entropy.tex`.

## Main results

* `mutualInfoChain_one_lt_two_iff`: `I₁ < I₂` if and only if `p` is none of `0`, `1 / 2`, `1`.
* `isSourceZCL_and_not_isSAL`: zero correlation length without saturation of the area law.

## Reference

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Example 4.10, lines 897--905.
-/

@[expose] public section

namespace MPOTensor.CPSVExample410Entropy

open CPSVExample410Operator CPSVExample410Spectrum CPSVExample410CorrelatedFlip

variable (p : unitInterval)

/-- **CPSV16 Example 4.10, corrected.** On the ring of four spins, `I₁ < I₂` if and only if the
flip probability is none of `0`, `1 / 2` and `1`. arXiv:1606.00608, lines 900--905. -/
theorem mutualInfoChain_one_lt_two_iff :
    mutualInfoChain (M p) 4 1 (by omega) (M_isMPDO p 4 (by omega)) <
        mutualInfoChain (M p) 4 2 (by omega) (M_isMPDO p 4 (by omega)) ↔
      (p : ℝ) ≠ 0 ∧ (p : ℝ) ≠ 1 / 2 ∧ (p : ℝ) ≠ 1 := by
  rw [← two_mul_entropyTwo_sub_pos_iff, ← sub_pos, mutualInfoChain_eq, mutualInfoChain_eq,
    blockEntropy_one, blockEntropy_two, blockEntropy_three, blockEntropy_four]
  ring_nf

/-- **CPSV16 Example 4.10.** For every flip probability other than `0`, `1 / 2` and `1` the
corrected tensor has zero correlation length and does not saturate the area law.
arXiv:1606.00608, lines 897--905. -/
theorem isSourceZCL_and_not_isSAL (h0 : (p : ℝ) ≠ 0) (h2 : (p : ℝ) ≠ 1 / 2)
    (h1 : (p : ℝ) ≠ 1) : IsSourceZCL (M p) ∧ ¬ IsSAL (M p) := by
  refine ⟨M_isSourceZCL p, fun hSAL ↦ ?_⟩
  exact ((mutualInfoChain_one_lt_two_iff p).2 ⟨h0, h2, h1⟩).ne
    (mutualInfoChain_eq_of_isSAL (M p) hSAL (N := 4) (L := 1) (L' := 2)
      (by omega) (by omega) (by omega) (by omega))

end MPOTensor.CPSVExample410Entropy
