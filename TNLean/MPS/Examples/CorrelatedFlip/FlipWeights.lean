/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Classical.MutualInformation
import TNLean.Algebra.ClassicalMutualInformation

/-!
# Correlated-flip weights for CPSV16 Example 4.10

CPSV16 Example 4.10 places one maximally entangled qubit pair on each bond of a four-spin ring
and applies, independently at every spin, the corrected correlated flip channel with flip
probability `p`. A flip at spin $n$ acts by one flip on each of the two bonds adjacent to $n$,
and a joint flip configuration $s$ turns the pair on bond $n$ into the flipped Bell state exactly
when the flips at spins $n$ and $n+1$ disagree. The four-site state is therefore the mixture, over
independent flip configurations, of orthonormal products of Bell states labelled by the cyclic
difference pattern of $s$.

This module defines the distribution of the flip configurations, its pushforward to bond
difference patterns, and the weights attached to windows of one, two, three, and four consecutive
spins. The labels of two consecutive bonds are independent only for `p = 0, 1/2, 1`. The
identification of the weights with the spectra of the reduced states is in
`TNLean.MPS.Examples.CorrelatedFlip.Spectrum`.

**Local fix (left-right correlated flip):** the printed channel at source lines 901--902 applies
both Pauli factors to the left qubit. Here the second factor acts on the right qubit; see
`docs/paper-gaps/cpsv16_examples_4_10_4_11_entropy.tex`.

## Main results

* `bondWeight_eq_bondWeightValue`: closed form of the bond pattern distribution.
* `oneBondWeight_eq_marginal`, `twoBondWeight_eq_marginal`: the distributions of one and two labels.
* `twoBondWeight_mutualInformation_pos_iff`: two consecutive labels are correlated if and only if
  `p` is none of `0`, `1/2`, `1`.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Example 4.10,
  lines 897--905.
-/

@[expose] public section

namespace CPSVExample410CorrelatedFlip

open Real

variable (p : ℝ)

/-- The probability of one on-site flip outcome of the corrected channel with flip probability
`p`; `true` marks a flip.

Source channel: CPSV16, arXiv:1606.00608, Example 4.10, lines 897--905. -/
noncomputable def flipWeight (b : Bool) : ℝ := if b then p else 1 - p

/-- The probability of a joint flip configuration on the four spins; the four
channels act independently.

Source channel: CPSV16, arXiv:1606.00608, Example 4.10, lines 897--905. -/
noncomputable def flipProb (s : Bool × Bool × Bool × Bool) : ℝ :=
  flipWeight p s.1 * flipWeight p s.2.1 * flipWeight p s.2.2.1 * flipWeight p s.2.2.2

/-- The bond difference pattern of a flip configuration: bond $n$ carries the
flipped Bell state exactly when the flips at spins $n$ and $n+1$ disagree,
with spin five identified with spin one.

Derived from the Bell-pair ring of CPSV16, arXiv:1606.00608, Example 4.10,
line 900. -/
def bondPattern (s : Bool × Bool × Bool × Bool) : Bool × Bool × Bool × Bool :=
  (xor s.1 s.2.1, xor s.2.1 s.2.2.1, xor s.2.2.1 s.2.2.2, xor s.2.2.2 s.1)

/-- The distribution of the bond difference patterns. -/
noncomputable def bondWeight (t : Bool × Bool × Bool × Bool) : ℝ :=
  ∑ s : Bool × Bool × Bool × Bool, if bondPattern s = t then flipProb p s else 0

/-- The closed form of the bond pattern distribution: zero on the eight odd patterns,
`p⁴ + (1 - p)⁴` on the unflipped pattern, `2 p² (1 - p)²` on the two opposite flipped pairs and on
the fully flipped pattern, and `p (1 - p) (p² + (1 - p)²)` on the four adjacent flipped pairs. -/
noncomputable def bondWeightValue (t : Bool × Bool × Bool × Bool) : ℝ :=
  if t.1 ^^ t.2.1 ^^ t.2.2.1 ^^ t.2.2.2 then 0
  else if t = (false, false, false, false) then p ^ 4 + (1 - p) ^ 4
  else if t.1 = t.2.2.1 then 2 * p ^ 2 * (1 - p) ^ 2
  else p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)

/-- The flip configuration distribution is normalized. -/
theorem sum_flipProb : ∑ s : Bool × Bool × Bool × Bool, flipProb p s = 1 := by
  simp only [flipProb, flipWeight, Fintype.sum_prod_type, Fintype.sum_bool, ite_true,
    Bool.false_eq_true, ite_false]
  ring

/-- The bond pattern distribution takes exactly the closed-form values. -/
theorem bondWeight_eq_bondWeightValue : bondWeight p = bondWeightValue p := by
  funext t
  rcases t with ⟨_ | _, _ | _, _ | _, _ | _⟩ <;>
    simp [bondWeight, bondWeightValue, bondPattern, flipProb, flipWeight,
      Fintype.sum_prod_type] <;>
    ring

/-- The distribution of a single bond label. -/
noncomputable def oneBondWeight (u : Bool) : ℝ := if u then 2 * p * (1 - p) else p ^ 2 + (1 - p) ^ 2

/-- The joint distribution of two consecutive bond labels. -/
noncomputable def twoBondWeight : Matrix Bool Bool ℝ :=
  fun u v => if u || v then p * (1 - p) else p ^ 3 + (1 - p) ^ 3

/-- The one-bond distribution is the marginal of the bond pattern distribution. -/
theorem oneBondWeight_eq_marginal (u : Bool) :
    oneBondWeight p u = ∑ v : Bool, ∑ w : Bool, ∑ x : Bool, bondWeight p (u, v, w, x) := by
  rw [bondWeight_eq_bondWeightValue]
  cases u <;> simp [oneBondWeight, bondWeightValue] <;> ring

/-- The two-bond distribution is the marginal of the bond pattern distribution. -/
theorem twoBondWeight_eq_marginal (u v : Bool) :
    twoBondWeight p u v = ∑ w : Bool, ∑ x : Bool, bondWeight p (u, v, w, x) := by
  rw [bondWeight_eq_bondWeightValue]
  cases u <;> cases v <;> simp [twoBondWeight, bondWeightValue] <;> ring

/-- Both marginals of the two-bond distribution are the one-bond distribution. -/
theorem marginals_twoBondWeight :
    (twoBondWeight p).rowMarginal = oneBondWeight p ∧
      (twoBondWeight p).columnMarginal = oneBondWeight p := by
  constructor <;> funext u <;> cases u <;>
    simp [Matrix.rowMarginal, Matrix.columnMarginal, twoBondWeight, oneBondWeight] <;> ring

variable {p}

theorem isJointDistribution_twoBondWeight (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoBondWeight p).IsJointDistribution := by
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  refine ⟨fun u v => ?_, ?_⟩
  · unfold twoBondWeight
    split_ifs <;> positivity
  · simp [twoBondWeight]
    ring

/-- The labels of two consecutive bonds are independent only if the flip probability is `0`,
`1/2`, or `1`: their mutual information `2 H(x₁) - H(x₁, x₂)` is positive for every other `p`.

This is the source claim `I_2 > I_1` of CPSV16, arXiv:1606.00608, Example 4.10, line 904, at the
level of the bond labels. -/
theorem twoBondWeight_mutualInformation_pos_iff (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < Entropy.classicalMutualInformation (twoBondWeight p) ↔ p ≠ 0 ∧ p ≠ 1 / 2 ∧ p ≠ 1 := by
  rw [Entropy.classicalMutualInformation_pos_iff (isJointDistribution_twoBondWeight hp0 hp1),
    (marginals_twoBondWeight p).1, (marginals_twoBondWeight p).2]
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert huv <;>
      cases u <;> cases v <;> norm_num [twoBondWeight, oneBondWeight]
  · rintro ⟨h0, h2, h1⟩
    refine ⟨true, true, fun h => ?_⟩
    have : p * (1 - p) * (1 - 2 * p) ^ 2 = 0 := by
      simp only [twoBondWeight, oneBondWeight, Bool.or_self, ite_true] at h
      linear_combination h
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h0 h
      · exact h1 (by linarith)
    · exact h2 (by linarith [pow_eq_zero_iff two_ne_zero |>.mp h])

variable (p)

/-- The weights of a one-spin window: the two boundary bond halves are maximally mixed, giving the
uniform distribution on four labels. -/
noncomputable def windowWeightOne : Bool × Bool → ℝ := fun _ ↦ 1 / 4

/-- The weights of a two-spin window: one interior bond label together with two maximally mixed
boundary bond halves. -/
noncomputable def windowWeightTwo (x : Bool × Bool × Bool) : ℝ :=
  oneBondWeight p x.2.1 / 4

/-- The weights of a three-spin window: two consecutive interior bond labels together with two
maximally mixed boundary bond halves. -/
noncomputable def windowWeightThree (x : Bool × Bool × Bool × Bool) : ℝ :=
  twoBondWeight p x.2.1 x.2.2.1 / 4

/-- Splitting off two maximally mixed boundary qubits adds `2 log 2` to the entropy. -/
private lemma four_mul_negMulLog_div_four (x : ℝ) :
    4 * negMulLog (x / 4) = negMulLog x + x * (2 * log 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [negMulLog, negMulLog, log_div hx (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    push_cast
    ring

/-- The one-spin window has entropy `2 log 2`, that is, two bits. -/
theorem sum_negMulLog_windowWeightOne :
    ∑ x, negMulLog (windowWeightOne x) = 2 * log 2 := by
  have := four_mul_negMulLog_div_four 1
  simp only [windowWeightOne, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [negMulLog_one] at this
  linarith

/-- The two-spin window has entropy `2 log 2 + H(x₁)`. -/
theorem sum_negMulLog_windowWeightTwo :
    ∑ x, negMulLog (windowWeightTwo p x) =
      2 * log 2 + Entropy.probabilityEntropy (oneBondWeight p) := by
  have h := fun u => four_mul_negMulLog_div_four (oneBondWeight p u)
  have hsum : oneBondWeight p true + oneBondWeight p false = 1 := by
    simp only [oneBondWeight, ite_true, Bool.false_eq_true, ite_false]
    ring
  simp only [windowWeightTwo, Entropy.probabilityEntropy, Fintype.sum_prod_type, Fintype.sum_bool]
  linear_combination h true + h false + 2 * log 2 * hsum

/-- The three-spin window has entropy `2 log 2 + H(x₁, x₂)`. -/
theorem sum_negMulLog_windowWeightThree :
    ∑ x, negMulLog (windowWeightThree p x) =
      2 * log 2 + ∑ u, ∑ v, negMulLog (twoBondWeight p u v) := by
  have h := fun u v => four_mul_negMulLog_div_four (twoBondWeight p u v)
  have hsum : twoBondWeight p true true + twoBondWeight p true false +
      twoBondWeight p false true + twoBondWeight p false false = 1 := by
    simp only [twoBondWeight, Bool.or_true, Bool.or_false, ite_true, Bool.false_eq_true, ite_false]
    ring
  simp only [windowWeightThree, Fintype.sum_prod_type, Fintype.sum_bool]
  linear_combination h true true + h true false + h false true + h false false + 2 * log 2 * hsum

end CPSVExample410CorrelatedFlip
