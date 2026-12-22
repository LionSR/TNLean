/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.Index.BlockingRanks
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Source-index value of a specified MPU tensor

This module defines the numerical source-index expression of a specified tensor
from its positive right and left source-cut ranks.

**Scope restriction (specified tensors):** arXiv:1703.09188, Definition IV.1 and
Proposition IV.2, define the public MPU index by choosing a simple blocking and
proving independence of that choice. This module proves only specified-tensor
identities and conditional blocking invariance. The restriction and its
elimination plan are recorded in
`docs/paper-gaps/mpu_shift_specified_tensor_index_scope.tex`.

For a tensor with positive right rank $r$ and left rank $\ell$, the value is
$$
\frac{1}{2}(\log_2 r-\log_2 \ell).
$$
A common positive scaling of both ranks cancels from this expression. If the
supplied ranks satisfy $r\ell=d^2$, the expression also has the two equivalent
forms $\log_2(r/d)$ and $-\log_2(\ell/d)$.

These are the algebraic parts of arXiv:1703.09188, Definition IV.1 and the
following paragraph, lines 681--688. Proposition IV.2, which proves independence
of the chosen simple blocking, is not asserted here.

## Main definitions

* `MPOTensor.sourceIndexValue`: the source-index value of a specified tensor
  whose two source ranks are positive.

## Main results

* `MPOTensor.sourceIndexValue_eq_zero_of_rightRank_eq_leftRank`: equal source
  ranks give value zero.
* `MPOTensor.sourceIndexValue_eq_of_common_rank_scale`: cancellation of a
  supplied common positive rank scale.
* `MPOTensor.sourceIndexValue_blockOp_eq_of_products`: blocking invariance
  under supplied endpoint rank-product identities.
* `MPOTensor.sourceIndexValue_eq_add_of_common_rank_product`: additivity from
  supplied source-rank product identities with a common positive factor.
* `MPOTensor.sourceIndexValue_eq_logb_rightRank_div`: the right-rank formula
  under a supplied rank-product equality.
* `MPOTensor.sourceIndexValue_eq_neg_logb_leftRank_div`: the left-rank formula
  under a supplied rank-product equality.
* `MPOTensor.sourceRanks_eq_physDim_of_sourceIndexValue_eq_zero`: vanishing of the
  source-index value forces both source ranks to equal the physical dimension.
-/

namespace MPOTensor

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] {D E F : ℕ}

/-- The source-index value of a specified tensor with positive right and left
source-cut ranks:
$$
\frac{1}{2}(\log_2 r-\log_2 \ell).
$$

This is the numerical expression in arXiv:1703.09188, Definition IV.1, lines
681--686. It makes no choice of a simple blocking. -/
noncomputable def sourceIndexValue (U : MPTensor (α × α) (Fin D))
    (_hr : 0 < r[U]) (_hℓ : 0 < ℓ[U]) : ℝ :=
  (1 / 2 : ℝ) * (Real.logb 2 r[U] - Real.logb 2 ℓ[U])

omit [Fintype α] in
/-- Equal positive source ranks give source-index value zero.

This is the arithmetic of arXiv:1703.09188, Definition IV.1, lines 681--686, at
$r=\ell$. -/
theorem sourceIndexValue_eq_zero_of_rightRank_eq_leftRank
    (U : MPTensor (α × α) (Fin D)) (hr : 0 < r[U]) (hℓ : 0 < ℓ[U])
    (h : r[U] = ℓ[U]) :
    sourceIndexValue U hr hℓ = 0 := by
  simp only [sourceIndexValue, h, sub_self, mul_zero]

omit [Fintype α] [Fintype β] in
/-- Multiplying both positive source ranks by the same positive natural number
does not change the source-index value.

This is the logarithmic cancellation used in the proof of arXiv:1703.09188,
Proposition IV.2, lines 697--704, stated only for two specified tensors and
supplied rank equalities. -/
theorem sourceIndexValue_eq_of_common_rank_scale
    (U : MPTensor (α × α) (Fin D)) (V : MPTensor (β × β) (Fin E)) (c : ℕ) (hc : 0 < c)
    (hrU : 0 < r[U]) (hℓU : 0 < ℓ[U])
    (hr : r[V] = c * r[U]) (hℓ : ℓ[V] = c * ℓ[U]) :
    sourceIndexValue V (hr.symm ▸ Nat.mul_pos hc hrU) (hℓ.symm ▸ Nat.mul_pos hc hℓU) =
      sourceIndexValue U hrU hℓU := by
  rw [sourceIndexValue, sourceIndexValue, hr, hℓ, Nat.cast_mul, Nat.cast_mul]
  have hcReal : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hrReal : (r[U] : ℝ) ≠ 0 := by exact_mod_cast hrU.ne'
  have hℓReal : (ℓ[U] : ℝ) ≠ 0 := by exact_mod_cast hℓU.ne'
  rw [Real.logb_mul hcReal hrReal, Real.logb_mul hcReal hℓReal]
  ring

/-- Suppose $k₀ \le k$, the physical cardinality $|\alpha|$ is positive, and the
endpoint source ranks satisfy
$$
r_{k₀}\ell_{k₀}=|\alpha|^{2k₀}, \qquad r_k\ell_k=|\alpha|^{2k}.
$$
Then the specified source-index values of the two blocked tensors agree.

This composes the rank-growth and logarithmic-cancellation steps in
arXiv:1703.09188, Proposition IV.2, lines 697--704. The endpoint product
identities are explicit hypotheses. Their positivity consequences supply the
rank positivity required by the specified source-index value. This theorem
neither chooses a simple blocking nor asserts the public blocking-independent
index.

**Local fix (rank-product exponent):** Source line 703 prints $d^k$; consistently
with Theorem III.8 and the blocked physical dimension $d^k$, the endpoint
product is $d^{2k}$. See
`docs/paper-gaps/mpu_blocking_rank_product_exponent.tex`. -/
theorem sourceIndexValue_blockOp_eq_of_products (U : MPTensor (α × α) (Fin D)) {k₀ k : ℕ}
    (h : k₀ ≤ k) (hd : 0 < Fintype.card α)
    (hprod₀ : r[U.blockOp k₀] * ℓ[U.blockOp k₀] = Fintype.card α ^ (2 * k₀))
    (hprod : r[U.blockOp k] * ℓ[U.blockOp k] = Fintype.card α ^ (2 * k)) :
    sourceIndexValue (U.blockOp k)
        (Nat.pos_of_mul_pos_right (hprod.symm ▸ Nat.pow_pos hd))
        (Nat.pos_of_mul_pos_left (hprod.symm ▸ Nat.pow_pos hd)) =
      sourceIndexValue (U.blockOp k₀)
        (Nat.pos_of_mul_pos_right (hprod₀.symm ▸ Nat.pow_pos hd))
        (Nat.pos_of_mul_pos_left (hprod₀.symm ▸ Nat.pow_pos hd)) := by
  have hr : 0 < r[U.blockOp k] :=
    Nat.pos_of_mul_pos_right (hprod.symm ▸ Nat.pow_pos hd)
  have hℓ : 0 < ℓ[U.blockOp k] :=
    Nat.pos_of_mul_pos_left (hprod.symm ▸ Nat.pow_pos hd)
  have hr₀ : 0 < r[U.blockOp k₀] :=
    Nat.pos_of_mul_pos_right (hprod₀.symm ▸ Nat.pow_pos hd)
  have hℓ₀ : 0 < ℓ[U.blockOp k₀] :=
    Nat.pos_of_mul_pos_left (hprod₀.symm ▸ Nat.pow_pos hd)
  change sourceIndexValue (U.blockOp k) hr hℓ =
    sourceIndexValue (U.blockOp k₀) hr₀ hℓ₀
  obtain ⟨hrScale, hℓScale⟩ :=
    blockingRanks_eq_pow_mul_of_products U h hd hprod₀ hprod
  exact sourceIndexValue_eq_of_common_rank_scale
    (U.blockOp k₀) (U.blockOp k) (Fintype.card α ^ (k - k₀)) (Nat.pow_pos hd)
    hr₀ hℓ₀ hrScale hℓScale

omit [Fintype α] [Fintype β] [Fintype γ] in
/-- Suppose the right and left source ranks of specified tensors $U$, $V$, and
$W$ satisfy
$$
r[W] = c\,r[U]r[V], \qquad \ell[W] = c\,\ell[U]\ell[V]
$$
for a positive natural number $c$. Then the base-$2$ source-index value of $W$
is the sum of those of $U$ and $V$.

This is the logarithmic cancellation in arXiv:1703.09188, Theorem `IndexTh`
(ii), lines 837--845. It is a specified-tensor logarithmic cancellation lemma,
not the public blocking-independent MPU index. -/
theorem sourceIndexValue_eq_add_of_common_rank_product
    (U : MPTensor (α × α) (Fin D)) (V : MPTensor (β × β) (Fin E))
    (W : MPTensor (γ × γ) (Fin F))
    (c : ℕ) (hc : 0 < c)
    (hrU : 0 < r[U]) (hℓU : 0 < ℓ[U])
    (hrV : 0 < r[V]) (hℓV : 0 < ℓ[V])
    (hrW : 0 < r[W]) (hℓW : 0 < ℓ[W])
    (hr : r[W] = c * r[U] * r[V]) (hℓ : ℓ[W] = c * ℓ[U] * ℓ[V]) :
    sourceIndexValue W hrW hℓW =
      sourceIndexValue U hrU hℓU + sourceIndexValue V hrV hℓV := by
  rw [sourceIndexValue, sourceIndexValue, sourceIndexValue, hr, hℓ,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hcReal : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have hrUReal : (r[U] : ℝ) ≠ 0 := by exact_mod_cast hrU.ne'
  have hℓUReal : (ℓ[U] : ℝ) ≠ 0 := by exact_mod_cast hℓU.ne'
  have hrVReal : (r[V] : ℝ) ≠ 0 := by exact_mod_cast hrV.ne'
  have hℓVReal : (ℓ[V] : ℝ) ≠ 0 := by exact_mod_cast hℓV.ne'
  rw [Real.logb_mul (mul_ne_zero hcReal hrUReal) hrVReal,
    Real.logb_mul hcReal hrUReal,
    Real.logb_mul (mul_ne_zero hcReal hℓUReal) hℓVReal,
    Real.logb_mul hcReal hℓUReal]
  ring

omit [Fintype α] in
/-- If the supplied source ranks satisfy $r\ell=d^2$ and $d$ is positive, then
its source-index value is $\log_2(r/d)$.

This is the first equivalent formula following arXiv:1703.09188, Definition
IV.1, lines 686--688. -/
theorem sourceIndexValue_eq_logb_rightRank_div (U : MPTensor (α × α) (Fin D))
    (hr : 0 < r[U]) (hℓ : 0 < ℓ[U]) {d : ℕ} (hd : 0 < d)
    (hprod : r[U] * ℓ[U] = d ^ 2) :
    sourceIndexValue U hr hℓ = Real.logb 2 ((r[U] : ℝ) / d) := by
  have hdReal : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hrReal : (r[U] : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hℓReal : (ℓ[U] : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hprodReal : (r[U] : ℝ) * (ℓ[U] : ℝ) = (d : ℝ) * d := by
    exact_mod_cast hprod.trans (pow_two d)
  have hlog := congrArg (Real.logb 2) hprodReal
  rw [Real.logb_mul hrReal hℓReal, Real.logb_mul hdReal hdReal] at hlog
  rw [sourceIndexValue, Real.logb_div hrReal hdReal]
  linarith

omit [Fintype α] in
/-- If the supplied source ranks satisfy $r\ell=d^2$ and $d$ is positive, then
its source-index value is $-\log_2(\ell/d)$.

This is the second equivalent formula following arXiv:1703.09188, Definition
IV.1, lines 686--688. -/
theorem sourceIndexValue_eq_neg_logb_leftRank_div (U : MPTensor (α × α) (Fin D))
    (hr : 0 < r[U]) (hℓ : 0 < ℓ[U]) {d : ℕ} (hd : 0 < d)
    (hprod : r[U] * ℓ[U] = d ^ 2) :
    sourceIndexValue U hr hℓ = -Real.logb 2 ((ℓ[U] : ℝ) / d) := by
  have hdReal : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hrReal : (r[U] : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hℓReal : (ℓ[U] : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have hprodReal : (r[U] : ℝ) * (ℓ[U] : ℝ) = (d : ℝ) * d := by
    exact_mod_cast hprod.trans (pow_two d)
  have hlog := congrArg (Real.logb 2) hprodReal
  rw [Real.logb_mul hrReal hℓReal, Real.logb_mul hdReal hdReal] at hlog
  rw [sourceIndexValue, Real.logb_div hℓReal hdReal]
  linarith

omit [Fintype α] in
/-- If the positive source ranks satisfy $r[U]\ell[U]=d^2$ and the specified
source-index value vanishes, then both source ranks equal the physical dimension:
$$
r[U]=d, \qquad \ell[U]=d.
$$

This is the final arithmetic implication in arXiv:2502.20257, line 1547. The
rank-product identity and vanishing of the source-index value are explicit
hypotheses; no finite-order or blocking-independent index statement is asserted. -/
theorem sourceRanks_eq_physDim_of_sourceIndexValue_eq_zero [Finite α]
    (U : MPTensor (α × α) (Fin D)) (hr : 0 < r[U]) (hℓ : 0 < ℓ[U]) {d : ℕ} (hd : 0 < d)
    (hprod : r[U] * ℓ[U] = d ^ 2) (hindex : sourceIndexValue U hr hℓ = 0) :
    r[U] = d ∧ ℓ[U] = d := by
  have hlog : Real.logb 2 ((r[U] : ℝ) / d) = 0 := by
    rw [← sourceIndexValue_eq_logb_rightRank_div U hr hℓ hd hprod]
    exact hindex
  have hrReal : 0 < (r[U] : ℝ) := by exact_mod_cast hr
  have hdReal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hratio := Real.eq_one_of_pos_of_logb_eq_zero (by norm_num : (1 : ℝ) < 2)
    (div_pos hrReal hdReal) hlog
  have hrEq : r[U] = d := by
    exact_mod_cast eq_of_div_eq_one hratio
  refine ⟨hrEq, ?_⟩
  rw [hrEq, pow_two] at hprod
  exact Nat.mul_left_cancel hd hprod

end MPOTensor
