/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Topology.UnitInterval

/-!
# The bond labels of CPSV16 Example 4.10

CPSV16 Example 4.10 places a maximally entangled qubit pair on each bond of a four-spin ring and
flips both qubits of every spin, independently, with probability `p`. The pair on the bond between
two neighbors becomes the flipped Bell state exactly when one of the two spins is flipped and the
other is not. The state is therefore a mixture of products of Bell states labelled by the
differences of neighboring flips.

A window of `L < 4` spins sees `L - 1` complete bonds and two halves of Bell pairs, which are
maximally mixed. Its entropy is `2 log 2` plus the entropy of the `L - 1` labels. Hence
`2 S₂ - S₁ - S₃` is the mutual information of two consecutive labels. With `t = p (1 - p)`, one
label is flipped with probability `2 t` and two consecutive ones with probability `t`, so the
labels are independent if and only if `t = 4 t ^ 2`, that is, `p = 0`, `p = 1 / 2` or `p = 1`.

**Local fix (left-right correlated flip, and the case `p = 1`):** the printed channel at source
lines 901--902 applies both Pauli factors to the left qubit; the second factor acts on the right
qubit here. The printed exceptions `p = 0, 1 / 2` omit `p = 1`. See
`docs/paper-gaps/cpsv16_examples_4_10_4_11_entropy.tex`.

## Main results

* `entropyOne_eq`, `entropyTwo_eq`, `entropyThree_eq`: the window entropies.
* `two_mul_entropyTwo_sub_pos_iff`: `S₁ + S₃ < 2 S₂` if and only if `p` is none of `0, 1 / 2, 1`.
* `entropies_quarter`: the four entropies at `p = 1 / 4`, printed as decimals in the source.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Example 4.10, lines 897--905.
-/

@[expose] public section

namespace CPSVExample410CorrelatedFlip

open Real

noncomputable section

variable (p : unitInterval)

/-- The probability of one on-site flip outcome; `true` marks a flip.
CPSV16, arXiv:1606.00608, Example 4.10, lines 901--902. -/
def flipWeight (b : Bool) : ℝ := if b then p else 1 - p

/-- The probability of a joint flip configuration on the four spins; the four channels act
independently. -/
def flipProb (s : Bool × Bool × Bool × Bool) : ℝ :=
  flipWeight p s.1 * flipWeight p s.2.1 * flipWeight p s.2.2.1 * flipWeight p s.2.2.2

/-- The labels of the four bonds: bond `n` carries the flipped Bell state exactly when the flips
at spins `n` and `n + 1` disagree, with spin five identified with spin one. -/
def bondPattern (s : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (xor s.1 s.2.1, xor s.2.1 s.2.2.1, xor s.2.2.1 s.2.2.2, xor s.2.2.2 s.1)

/-- The distribution of the four bond labels. -/
def bondWeight (t : Bool × Bool × Bool × Bool) : ℝ :=
  ∑ s : Bool × Bool × Bool × Bool, if bondPattern s = t then flipProb p s else 0

/-- The joint distribution of two consecutive bond labels. -/
def twoBondWeight (u v : Bool) : ℝ :=
  ∑ w : Bool, ∑ x : Bool, bondWeight p (u, v, w, x)

/-- The distribution of one bond label. -/
def oneBondWeight (u : Bool) : ℝ := ∑ v : Bool, twoBondWeight p u v

/-- Two consecutive bonds are both unflipped with probability `1 - 3 t`, and each of the other
three pairs of labels has probability `t = p (1 - p)`. -/
theorem twoBondWeight_eq (u v : Bool) :
    twoBondWeight p u v = if (u, v) = (false, false) then 1 - 3 * ((p : ℝ) * (1 - p)) else
      (p : ℝ) * (1 - p) := by
  rcases u <;> rcases v <;>
    simp [twoBondWeight, bondWeight, bondPattern, flipProb, flipWeight, Fintype.sum_prod_type] <;>
    ring

/-- One bond is flipped with probability `2 t`, where `t = p (1 - p)`. -/
theorem oneBondWeight_eq (u : Bool) :
    oneBondWeight p u = if u then 2 * ((p : ℝ) * (1 - p)) else 1 - 2 * ((p : ℝ) * (1 - p)) := by
  rcases u <;> simp [oneBondWeight, twoBondWeight_eq]; ring

/-- The spectrum of a one-spin window: two maximally mixed halves of Bell pairs. -/
def windowWeightOne : Bool × Bool → ℝ := fun _ ↦ 1 / 4

/-- The spectrum of a two-spin window: one bond label between two maximally mixed halves. -/
def windowWeightTwo (x : Bool × Bool × Bool) : ℝ := oneBondWeight p x.2.1 / 4

/-- The spectrum of a three-spin window: two bond labels between two maximally mixed halves. -/
def windowWeightThree (x : Bool × Bool × Bool × Bool) : ℝ := twoBondWeight p x.2.1 x.2.2.1 / 4

/-- The entropy of a one-spin window. -/
def entropyOne : ℝ := ∑ x, negMulLog (windowWeightOne x)

/-- The entropy of a two-spin window. -/
def entropyTwo : ℝ := ∑ x, negMulLog (windowWeightTwo p x)

/-- The entropy of a three-spin window. -/
def entropyThree : ℝ := ∑ x, negMulLog (windowWeightThree p x)

/-- The entropy of the whole ring. -/
def entropyFour : ℝ := ∑ t, negMulLog (bondWeight p t)

/-- Splitting a weight into four equal parts. -/
private lemma four_mul_negMulLog_div (x : ℝ) :
    4 * negMulLog (x / 4) = negMulLog x + 2 * x * log 2 := by
  rw [div_eq_mul_inv, negMulLog_mul]
  simp only [negMulLog, log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
  push_cast
  ring

/-- The one-spin entropy is two bits. CPSV16, arXiv:1606.00608, Example 4.10, line 904. -/
theorem entropyOne_eq : entropyOne = 2 * log 2 := by
  have h := four_mul_negMulLog_div 1
  simp only [negMulLog_one, zero_add, mul_one] at h
  simpa [entropyOne, windowWeightOne] using h

/-- The two-spin entropy is two bits plus the entropy of one bond label. -/
theorem entropyTwo_eq : entropyTwo p = 2 * log 2 + binEntropy (2 * ((p : ℝ) * (1 - p))) := by
  have h0 := four_mul_negMulLog_div (oneBondWeight p false)
  have h1 := four_mul_negMulLog_div (oneBondWeight p true)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [entropyTwo, windowWeightTwo, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [oneBondWeight_eq, Bool.false_eq_true, ite_true, ite_false] at h0 h1 ⊢
  linarith

/-- The three-spin entropy is two bits plus the entropy of two consecutive bond labels. -/
theorem entropyThree_eq :
    entropyThree p = 2 * log 2 + negMulLog (1 - 3 * ((p : ℝ) * (1 - p))) +
      3 * negMulLog ((p : ℝ) * (1 - p)) := by
  have h0 := four_mul_negMulLog_div (twoBondWeight p false false)
  have h1 := four_mul_negMulLog_div (twoBondWeight p true true)
  simp only [entropyThree, windowWeightThree, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [twoBondWeight_eq] at h0 h1 ⊢
  linarith

/-- The mutual information of two bits whose joint distribution is `1 - 3 t, t, t, t`. It is
positive unless the bits are independent, that is, unless `t = 0` or `t = 1 / 4`. -/
private lemma labelInformation_pos {t : ℝ} (h0 : 0 < t) (h1 : t < 1 / 4) :
    0 < 2 * binEntropy (2 * t) - negMulLog (1 - 3 * t) - 3 * negMulLog t := by
  have ha : 0 < 1 - 3 * t := by linarith
  have hb : 0 < 1 - 2 * t := by linarith
  -- Compare the joint distribution with the product of its marginals.
  have e1 : (1 - 3 * t) * log ((1 - 2 * t) ^ 2 / (1 - 3 * t)) ≤
      (1 - 2 * t) ^ 2 - (1 - 3 * t) := by
    have h := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < (1 - 2 * t) ^ 2 / (1 - 3 * t) by positivity)) ha.le
    rwa [mul_sub, mul_div_cancel₀ _ ha.ne', mul_one] at h
  have e2 : t * log (2 * (1 - 2 * t)) ≤ t * (2 * (1 - 2 * t) - 1) :=
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) h0.le
  have e3 : t * log (4 * t) < t * (4 * t - 1) :=
    mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (by positivity) (by linarith)) h0
  rw [log_div (by positivity) ha.ne', log_pow] at e1
  rw [log_mul two_ne_zero hb.ne'] at e2
  rw [show 4 * t = 2 * (2 * t) by ring, log_mul two_ne_zero (by positivity),
    log_mul two_ne_zero h0.ne'] at e3
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog, log_mul two_ne_zero h0.ne']
  push_cast at e1
  nlinarith

/-- **The entropy defect of CPSV16 Example 4.10.** The window entropies satisfy
`S₁ + S₃ < 2 S₂`, that is `I₁ < I₂` on the ring of four spins, if and only if the flip probability
is none of `0`, `1 / 2` and `1`. The source, arXiv:1606.00608, lines 903--904, lists only the
exceptions `0` and `1 / 2`. -/
theorem two_mul_entropyTwo_sub_pos_iff :
    0 < 2 * entropyTwo p - entropyOne - entropyThree p ↔
      (p : ℝ) ≠ 0 ∧ (p : ℝ) ≠ 1 / 2 ∧ (p : ℝ) ≠ 1 := by
  have hform : 2 * entropyTwo p - entropyOne - entropyThree p =
      2 * binEntropy (2 * ((p : ℝ) * (1 - p))) - negMulLog (1 - 3 * ((p : ℝ) * (1 - p))) -
        3 * negMulLog ((p : ℝ) * (1 - p)) := by
    rw [entropyOne_eq, entropyTwo_eq, entropyThree_eq]
    ring
  rw [hform]
  refine ⟨fun h ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_, fun hp ↦ ?_⟩, fun ⟨h0, h2, h1⟩ ↦ ?_⟩
  · simp [hp] at h
  · rw [hp, show 2 * ((1 : ℝ) / 2 * (1 - 1 / 2)) = 2⁻¹ by norm_num, binEntropy_two_inv,
      show 1 - 3 * ((1 : ℝ) / 2 * (1 - 1 / 2)) = 1 / 4 by norm_num,
      show (1 : ℝ) / 2 * (1 - 1 / 2) = 1 / 4 by norm_num] at h
    have h4 := four_mul_negMulLog_div 1
    simp only [negMulLog_one, zero_add, mul_one] at h4
    linarith
  · simp [hp] at h
  · have hp0 : 0 < (p : ℝ) := lt_of_le_of_ne p.property.1 (Ne.symm h0)
    have hp1 : (p : ℝ) < 1 := lt_of_le_of_ne p.property.2 h1
    refine labelInformation_pos (mul_pos hp0 (sub_pos.2 hp1)) ?_
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 h2)]

/-- The exact entropies at flip probability one quarter. Divided by `log 2` they are the decimals
`2`, `2.9544`, `3.8802` and `2.7839` of CPSV16, arXiv:1606.00608, Example 4.10, line 904. -/
theorem entropies_quarter (hp : (p : ℝ) = 1 / 4) :
    entropyOne = 2 * log 2 ∧
      entropyTwo p = 5 * log 2 - 5 / 8 * log 5 - 3 / 8 * log 3 ∧
      entropyThree p = 6 * log 2 - 7 / 16 * log 7 - 9 / 16 * log 3 ∧
      entropyFour p = 7 * log 2 - 41 / 128 * log 41 - 57 / 64 * log 3 - 15 / 32 * log 5 := by
  have hlog (a : ℝ) (n : ℕ) (ha : a ≠ 0) :
      negMulLog (a / 2 ^ n) = a / 2 ^ n * (n * log 2 - log a) := by
    rw [negMulLog, log_div ha (by positivity), log_pow]
    ring
  refine ⟨entropyOne_eq, ?_, ?_, ?_⟩
  · rw [entropyTwo_eq, hp, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show 2 * ((1 : ℝ) / 4 * (1 - 1 / 4)) = 3 / 2 ^ 3 by norm_num,
      show 1 - (3 : ℝ) / 2 ^ 3 = 5 / 2 ^ 3 by norm_num, hlog _ _ (by norm_num),
      hlog _ _ (by norm_num)]
    push_cast
    ring
  · rw [entropyThree_eq, hp, show (1 : ℝ) / 4 * (1 - 1 / 4) = 3 / 2 ^ 4 by norm_num,
      show 1 - 3 * ((3 : ℝ) / 2 ^ 4) = 7 / 2 ^ 4 by norm_num, hlog _ _ (by norm_num),
      hlog _ _ (by norm_num)]
    push_cast
    ring
  · have h41 := hlog 41 7 (by norm_num)
    have h15 := hlog 15 7 (by norm_num)
    have h9 := hlog 9 7 (by norm_num)
    rw [show (15 : ℝ) = 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num)] at h15
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow] at h9
    norm_num at h41 h15 h9
    simp [entropyFour, bondWeight, bondPattern, flipProb, flipWeight, Fintype.sum_prod_type, hp]
    norm_num [h41, h15, h9]
    ring

end

end CPSVExample410CorrelatedFlip
