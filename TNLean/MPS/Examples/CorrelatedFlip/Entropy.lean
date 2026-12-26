/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import TNLean.MPS.Examples.CorrelatedFlip.FlipWeights
public import TNLean.MPS.Examples.CorrelatedFlip.Operator
import QICLean.Entropy.VonNeumann.EntropyDecomposition
import TNLean.Algebra.ClassicalMutualInformation
import TNLean.MPS.Examples.CorrelatedFlip.Spectrum
import TNLean.MPS.Operator.DensityOperator.MutualInfoMonotone

/-!
# Entropies of corrected CPSV16 Example 4.10

CPSV16 Example 4.10 claims `I_2 > I_1` for every flip probability `p ≠ 0, 1/2`, where `I_L` is
the mutual information of `L` consecutive spins of the ring of four with the rest. For the
corrected channel the difference `I_2 - I_1` is the mutual information of the labels of two
consecutive bonds, for every `p` between zero and one. It is positive unless `p = 0`, `p = 1/2`,
or `p = 1`.

**Local fix (left-right correlated flip):** CPSV16 lines 901--902 repeat the left-qubit label. The
tensor used here flips the left and right qubits of the same spin, as required by the Bell-pair
network and the entropy values printed at source line 904.

**Local fix (the value `p = 1`):** the printed claim omits the exception `p = 1`, where the channel
is a unitary on each spin and `I_2 = I_1`. See
`docs/paper-gaps/cpsv16_examples_4_10_4_11_entropy.tex` for both corrections.

## Main results

* `blockEntropy_one`, `blockEntropy_two`, `blockEntropy_three`, `blockEntropy_four`: the block
  entropies for every `p`.
* `mutualInfo_one_lt_two_iff`: `I_1 < I_2` if and only if `p` is none of `0`, `1/2`, `1`.
* `mutualInfo_two_eq_one`: `I_2 = I_1` at `p = 1`, against the printed claim.
* `M_isSourceZCL_and_not_isSAL`: zero correlation length without saturation of the area law.
* `blockEntropy_quarter`, `mutualInfo_two_sub_one_quarter`: the values at `p = 1/4`.

## Reference

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Example 4.10,
  lines 897--905.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace MPOTensor.CPSVExample410Entropy

open CPSVExample410Operator CPSVExample410Spectrum CPSVExample410CorrelatedFlip Real

/-- An isometry preserves the entropy of a diagonal state. -/
private lemma vonNeumannEntropy_of_eq_singleKrausMap {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {ρ : Matrix β β ℂ} (hρ : ρ.IsHermitian) {w : α → ℝ}
    (h : ∃ V : Matrix β α ℂ, Vᴴ * V = 1 ∧
      ρ = singleKrausMap V (Matrix.diagonal fun x => (w x : ℂ))) :
    vonNeumannEntropy ρ hρ = ∑ x, negMulLog (w x) := by
  obtain ⟨V, hV, rfl⟩ := h
  have hd : (Matrix.diagonal fun x => (w x : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (w x))
  exact (vonNeumannEntropy_singleKraus_isometry V hV _ hd).trans
    (Matrix.vonNeumannEntropy_diagonal w hd)

variable {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

include hp0 hp1

/-- One spin of the ring of four has entropy `2 log 2`. -/
theorem blockEntropy_one :
    blockEntropy (M p) 4 1 (by omega) (M_isMPDO p 4 (by omega)) = 2 * log 2 :=
  (vonNeumannEntropy_of_eq_singleKrausMap _
    (exists_isometry_reducedBlockState_one hp0 hp1)).trans sum_negMulLog_windowWeightOne

/-- Two consecutive spins of the ring of four have entropy `2 log 2 + H(x₁)`, where `x₁` is the
label of the bond between them. -/
theorem blockEntropy_two :
    blockEntropy (M p) 4 2 (by omega) (M_isMPDO p 4 (by omega)) =
      2 * log 2 + Entropy.probabilityEntropy (oneBondWeight p) :=
  (vonNeumannEntropy_of_eq_singleKrausMap _
    (exists_isometry_reducedBlockState_two hp0 hp1)).trans (sum_negMulLog_windowWeightTwo p)

/-- Three consecutive spins of the ring of four have entropy `2 log 2 + H(x₁, x₂)`, where `x₁` and
`x₂` are the labels of the two bonds between them. -/
theorem blockEntropy_three :
    blockEntropy (M p) 4 3 (by omega) (M_isMPDO p 4 (by omega)) =
      2 * log 2 + ∑ u, ∑ v, negMulLog (twoBondWeight p u v) :=
  (vonNeumannEntropy_of_eq_singleKrausMap _
    (exists_isometry_reducedBlockState_three hp0 hp1)).trans (sum_negMulLog_windowWeightThree p)

/-- The state of the ring of four has the entropy of the distribution of the bond patterns. -/
theorem blockEntropy_four :
    blockEntropy (M p) 4 4 (by omega) (M_isMPDO p 4 (by omega)) =
      ∑ t, negMulLog (bondWeight p t) :=
  vonNeumannEntropy_of_eq_singleKrausMap _ (exists_isometry_reducedBlockState_four hp0 hp1)

/-- On the ring of four spins `I_2 - I_1` is the mutual information of the labels of two
consecutive bonds. -/
theorem mutualInfo_two_sub_one :
    mutualInfoChain (M p) 4 2 (by omega) (M_isMPDO p 4 (by omega)) -
        mutualInfoChain (M p) 4 1 (by omega) (M_isMPDO p 4 (by omega)) =
      Entropy.classicalMutualInformation (twoBondWeight p) := by
  rw [mutualInfoChain_eq, mutualInfoChain_eq, blockEntropy_one hp0 hp1, blockEntropy_two hp0 hp1,
    blockEntropy_three hp0 hp1, Entropy.classicalMutualInformation,
    (marginals_twoBondWeight p).1, (marginals_twoBondWeight p).2]
  ring

-- Keep `mutualInfoChain` opaque: `Real.lt` would otherwise unfold the explicit entropies.
attribute [local irreducible] mutualInfoChain

/-- **CPSV16 Example 4.10, corrected.** On the ring of four spins `I_1 < I_2` if and only if the
flip probability `p` is none of `0`, `1/2`, `1`. The source (arXiv:1606.00608, line 904) claims
the inequality for every `p ≠ 0, 1/2`. -/
theorem mutualInfo_one_lt_two_iff :
    mutualInfoChain (M p) 4 1 (by omega) (M_isMPDO p 4 (by omega)) <
        mutualInfoChain (M p) 4 2 (by omega) (M_isMPDO p 4 (by omega)) ↔
      p ≠ 0 ∧ p ≠ 1 / 2 ∧ p ≠ 1 := by
  rw [← sub_pos, mutualInfo_two_sub_one hp0 hp1, twoBondWeight_mutualInformation_pos_iff hp0 hp1]

omit hp0 hp1 in
/-- The claim `I_2 > I_1` of CPSV16 Example 4.10 (arXiv:1606.00608, line 904) fails at `p = 1`. -/
theorem mutualInfo_two_eq_one :
    mutualInfoChain (M 1) 4 2 (by omega) (M_isMPDO 1 4 (by omega)) =
      mutualInfoChain (M 1) 4 1 (by omega) (M_isMPDO 1 4 (by omega)) := by
  rw [← sub_eq_zero, mutualInfo_two_sub_one zero_le_one le_rfl]
  refine le_antisymm (not_lt.mp fun h => ?_) (Entropy.classicalMutualInformation_nonneg
    (isJointDistribution_twoBondWeight zero_le_one le_rfl))
  exact ((twoBondWeight_mutualInformation_pos_iff zero_le_one le_rfl).mp h).2.2 rfl

/-- The corrected tensor of CPSV16 Example 4.10 does not satisfy saturation of the area law,
unless the flip probability is `0`, `1/2`, or `1`. -/
theorem M_not_isSAL (h0 : p ≠ 0) (h2 : p ≠ 1 / 2) (h1 : p ≠ 1) : ¬ IsSAL (M p) := by
  intro hSAL
  have hlt := (mutualInfo_one_lt_two_iff hp0 hp1).mpr ⟨h0, h2, h1⟩
  exact hlt.ne (mutualInfoChain_eq_of_isSAL (M p) hSAL (N := 4) (L := 1) (L' := 2)
    (by omega) (by omega) (by omega) (by omega))

/-- **CPSV16 Example 4.10, corrected** (arXiv:1606.00608, lines 897--905): zero correlation length
without saturation of the area law, for every flip probability other than `0`, `1/2`, and `1`. -/
theorem M_isSourceZCL_and_not_isSAL (h0 : p ≠ 0) (h2 : p ≠ 1 / 2) (h1 : p ≠ 1) :
    IsSourceZCL (M p) ∧ ¬ IsSAL (M p) :=
  ⟨CPSVExample410Operator.M_isSourceZCL hp0 hp1, M_not_isSAL hp0 hp1 h0 h2 h1⟩

omit hp0 hp1

/-! ### The values at `p = 1/4` -/

private lemma negMulLog_div_two_pow {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    negMulLog (a / 2 ^ k) = a / 2 ^ k * (k * log 2 - log a) := by
  rw [negMulLog, log_div ha (by positivity), log_pow]
  ring

/-- The block entropies at flip probability `1/4`. Divided by `log 2` they are the values `2`,
`2.9544`, `3.8802`, and `2.7839` printed in CPSV16 Example 4.10 (arXiv:1606.00608, line 904); this
confirms the correction of the channel. -/
theorem blockEntropy_quarter :
    blockEntropy (M (1 / 4)) 4 1 (by omega) (M_isMPDO _ 4 (by omega)) = 2 * log 2 ∧
    blockEntropy (M (1 / 4)) 4 2 (by omega) (M_isMPDO _ 4 (by omega)) =
      5 * log 2 - 5 / 8 * log 5 - 3 / 8 * log 3 ∧
    blockEntropy (M (1 / 4)) 4 3 (by omega) (M_isMPDO _ 4 (by omega)) =
      6 * log 2 - 7 / 16 * log 7 - 9 / 16 * log 3 ∧
    blockEntropy (M (1 / 4)) 4 4 (by omega) (M_isMPDO _ 4 (by omega)) =
      7 * log 2 - 41 / 128 * log 41 - 57 / 64 * log 3 - 15 / 32 * log 5 := by
  have h0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have h9 : log 9 = 2 * log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
    norm_num
  have h15 : log 15 = log 3 + log 5 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have e3 := negMulLog_div_two_pow (a := 3) (by norm_num) 3
  have e5 := negMulLog_div_two_pow (a := 5) (by norm_num) 3
  have f3 := negMulLog_div_two_pow (a := 3) (by norm_num) 4
  have f7 := negMulLog_div_two_pow (a := 7) (by norm_num) 4
  have g41 := negMulLog_div_two_pow (a := 41) (by norm_num) 7
  have g15 := negMulLog_div_two_pow (a := 15) (by norm_num) 7
  have g9 := negMulLog_div_two_pow (a := 9) (by norm_num) 7
  rw [h15] at g15
  rw [h9] at g9
  norm_num at e3 e5 f3 f7 g41 g15 g9
  refine ⟨blockEntropy_one h0 h1, ?_, ?_, ?_⟩
  · rw [blockEntropy_two h0 h1]
    norm_num [Entropy.probabilityEntropy, oneBondWeight, e3, e5]
    ring
  · rw [blockEntropy_three h0 h1]
    norm_num [twoBondWeight, f3, f7]
    ring
  · rw [blockEntropy_four h0 h1, bondWeight_eq_bondWeightValue]
    norm_num [bondWeightValue, Fintype.sum_prod_type, g41, g15, g9]
    ring

/-- The difference `I_2 - I_1` at flip probability `1/4`. -/
theorem mutualInfo_two_sub_one_quarter :
    mutualInfoChain (M (1 / 4)) 4 2 (by omega) (M_isMPDO _ 4 (by omega)) -
        mutualInfoChain (M (1 / 4)) 4 1 (by omega) (M_isMPDO _ 4 (by omega)) =
      (1 / 16 : ℝ) * log (((2 : ℝ) ^ 32 * 7 ^ 7) / (3 ^ 3 * 5 ^ 20)) := by
  obtain ⟨h1, h2, h3, -⟩ := blockEntropy_quarter
  rw [mutualInfoChain_eq, mutualInfoChain_eq, h1, h2, h3,
    log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow, log_pow]
  push_cast
  ring

end MPOTensor.CPSVExample410Entropy
