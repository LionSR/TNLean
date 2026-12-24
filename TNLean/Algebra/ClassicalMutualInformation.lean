/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Classical.MutualInformation

/-!
# Mutual information vanishes only for independent variables

The mutual information `H(X) + H(Y) - H(X, Y)` of a joint distribution on a finite product is
nonnegative, and it is zero if and only if the distribution is the product of its marginals.

## Main results

* `Entropy.classicalMutualInformation_eq_zero_iff`: zero mutual information is independence.
* `Entropy.classicalMutualInformation_pos_iff`: strict subadditivity of the Shannon entropy.
-/

@[expose] public section

open scoped BigOperators

namespace Entropy

variable {X Y : Type*} [Fintype X] [Fintype Y] {P : Matrix X Y ℝ}

private lemma le_rowMarginal (hP : P.IsJointDistribution) (x : X) (y : Y) :
    P x y ≤ P.rowMarginal x :=
  Finset.single_le_sum (f := P x) (fun y _ => hP.1 x y) (Finset.mem_univ y)

private lemma le_columnMarginal (hP : P.IsJointDistribution) (x : X) (y : Y) :
    P x y ≤ P.columnMarginal y :=
  Finset.single_le_sum (f := fun x => P x y) (fun x _ => hP.1 x y) (Finset.mem_univ x)

/-- One term of the mutual information is at least `P x y - r c`, with equality only if
`P x y = r c`, by `log t ≤ t - 1`. -/
private lemma sub_le_term {q r c : ℝ} (hq : 0 ≤ q) (hr : q ≤ r) (hc : q ≤ c) :
    q - r * c ≤ q * Real.log q - q * Real.log r - q * Real.log c ∧
      (q - r * c = q * Real.log q - q * Real.log r - q * Real.log c → q = r * c) := by
  rcases hq.eq_or_lt with rfl | hq
  · refine ⟨by simpa using mul_nonneg hr hc, fun h => ?_⟩
    simpa using h
  · have hr0 := hq.trans_le hr
    have hc0 := hq.trans_le hc
    have ht : 0 < r * c / q := by positivity
    have hlog : q * Real.log q - q * Real.log r - q * Real.log c =
        -(q * Real.log (r * c / q)) := by
      rw [Real.log_div (by positivity) hq.ne', Real.log_mul hr0.ne' hc0.ne']
      ring
    have hmul : q * (r * c / q - 1) = r * c - q := by field_simp
    rw [hlog]
    refine ⟨?_, fun h => ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) hq.le]
    · by_contra hne
      have hne' : r * c / q ≠ 1 := fun h1 => hne ((div_eq_one_iff_eq hq.ne').mp h1).symm
      nlinarith [mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos ht hne') hq]

private lemma classicalMutualInformation_eq_sum (P : Matrix X Y ℝ) :
    classicalMutualInformation P = ∑ x, ∑ y, (P x y * Real.log (P x y) -
      P x y * Real.log (P.rowMarginal x) - P x y * Real.log (P.columnMarginal y)) := by
  have hr : probabilityEntropy P.rowMarginal =
      -∑ x, ∑ y, P x y * Real.log (P.rowMarginal x) := by
    simp only [probabilityEntropy, Real.negMulLog, ← Finset.sum_mul, neg_mul,
      Finset.sum_neg_distrib]
    rfl
  have hc : probabilityEntropy P.columnMarginal =
      -∑ x, ∑ y, P x y * Real.log (P.columnMarginal y) := by
    rw [Finset.sum_comm]
    simp only [probabilityEntropy, Real.negMulLog, ← Finset.sum_mul, neg_mul,
      Finset.sum_neg_distrib]
    rfl
  rw [classicalMutualInformation, hr, hc]
  simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
  ring

private lemma sum_sub_marginals (hP : P.IsJointDistribution) :
    ∑ x, ∑ y, (P x y - P.rowMarginal x * P.columnMarginal y) = 0 := by
  have hcol : ∑ y, P.columnMarginal y = 1 := by
    rw [← hP.2]
    exact Finset.sum_comm
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hcol, mul_one, hP.2]
  exact sub_eq_zero.mpr hP.2.symm

/-- The mutual information of a joint distribution is nonnegative. -/
theorem classicalMutualInformation_nonneg (hP : P.IsJointDistribution) :
    0 ≤ classicalMutualInformation P := by
  rw [classicalMutualInformation_eq_sum, ← sum_sub_marginals hP]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    (sub_le_term (hP.1 x y) (le_rowMarginal hP x y) (le_columnMarginal hP x y)).1

/-- The mutual information of a joint distribution is zero if and only if the distribution is the
product of its marginals. -/
theorem classicalMutualInformation_eq_zero_iff (hP : P.IsJointDistribution) :
    classicalMutualInformation P = 0 ↔
      ∀ x y, P x y = P.rowMarginal x * P.columnMarginal y := by
  have hterm := fun x y =>
    sub_le_term (hP.1 x y) (le_rowMarginal hP x y) (le_columnMarginal hP x y)
  rw [classicalMutualInformation_eq_sum]
  constructor
  · intro h x y
    have h1 := (Finset.sum_eq_sum_iff_of_le fun x _ =>
      Finset.sum_le_sum fun y _ => (hterm x y).1).mp ((sum_sub_marginals hP).trans h.symm)
    exact (hterm x y).2 ((Finset.sum_eq_sum_iff_of_le fun y _ => (hterm x y).1).mp
      (h1 x (Finset.mem_univ x)) y (Finset.mem_univ y))
  · intro h
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hz : P x y = 0
    · simp [hz]
    · have hrc := h x y
      rw [hrc] at hz
      rw [show Real.log (P x y) = _ from congrArg Real.log hrc,
        Real.log_mul (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)]
      ring

/-- **Strict subadditivity of the Shannon entropy.** The mutual information of a joint
distribution is positive if and only if the two variables are not independent. -/
theorem classicalMutualInformation_pos_iff (hP : P.IsJointDistribution) :
    0 < classicalMutualInformation P ↔
      ∃ x y, P x y ≠ P.rowMarginal x * P.columnMarginal y := by
  rw [(classicalMutualInformation_nonneg hP).lt_iff_ne', Ne,
    classicalMutualInformation_eq_zero_iff hP]
  push Not
  rfl

end Entropy
