/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.Relative.MaximalRelativeEntropy
import QICLean.Entropy.Relative.GoldenThompson
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Two mixtures in the charged swap

Use the same scalar weights to make two density matrices, one from the
buffer and the other after the channel. Joint subadditivity estimates
both preparation costs. Golden--Thompson bounds the overlap of the two
unweighted mixtures in terms of these costs and **one** entropy.

Both inputs can be singular. We keep the error at a nonstationary
buffer explicit and remove the regularization for a stationary one.
The quantum inequalities are the existing results of QICLean.
-/

@[expose] public section

noncomputable section

open Matrix Finset Filter
open scoped Topology
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace MPOTensor.ChargeSwap

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

/-- The state obtained by weighting a positive ensemble. -/
def mixture (r : ι → ℝ) (X : ι → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ i, r i • X i

/-- Relative entropy before forgetting the preparation index. -/
def cost (r : ι → ℝ) (X : ι → Matrix n n ℂ) : ℝ :=
  ∑ i, r i * Real.log (r i) * (X i).trace.re

variable {r : ι → ℝ} {X Y : ι → Matrix n n ℂ}

omit [Fintype n] [DecidableEq n] in
theorem mixture_posSemidef (hr : ∀ i, 0 ≤ r i) (hx : ∀ i, (X i).PosSemidef) :
    (mixture r X).PosSemidef :=
  posSemidef_sum _ fun i _ ↦ (hx i).smul (hr i)

/-- The added positive matrix is an extra preparation with weight zero.
Thus the estimate is uniform in the regularization and does not need
support projections as hypotheses. -/
theorem mixture_entropy_le (hr : ∀ i, 0 ≤ r i) (hx : ∀ i, (X i).PosSemidef)
    {P : Matrix n n ℂ} (hp : P.PosSemidef) :
    quantumRelativeEntropy (mixture r X) (P + ∑ i, X i) ≤ cost r X := by
  let W : Option ι → Matrix n n ℂ := fun j ↦ Option.elim j P X
  let t : Option ι → ℝ := fun j ↦ Option.elim j 0 r
  have hw : ∀ j, (W j).PosSemidef := by
    rintro (_ | i)
    · exact hp
    · exact hx i
  have ht : ∀ j, 0 ≤ t j := by
    rintro (_ | i)
    · exact le_rfl
    · exact hr i
  have e := quantumRelativeEntropy_sum_le
    (fun j ↦ (hw j).smul (ht j)) hw (fun j v h ↦ by rw [smul_mulVec, h, smul_zero])
  have g (j) : quantumRelativeEntropy (t j • W j) (W j) =
      t j * Real.log (t j) * (W j).trace.re :=
    quantumRelativeEntropy_smul_self (hw j) (ht j)
  simp_rw [g] at e
  simpa [Fintype.sum_option, W, t, Option.elim, mixture, cost, add_comm] using e

/-- A positive trace pairing of the two unweighted mixtures is forced by
a common weighted state. If these states differ, only the change in the
expectation of one regularized logarithm enters the estimate. -/
theorem log_overlap (hr : ∀ i, 0 ≤ r i) (hx : ∀ i, (X i).PosSemidef)
    (hy : ∀ i, (Y i).PosSemidef) (total : (mixture r Y).trace = 1)
    {δ : ℝ} (hd : 0 < δ) :
    let A := δ • (1 : Matrix n n ℂ) + ∑ i, X i
    let B := δ • (1 : Matrix n n ℂ) + ∑ i, Y i
    (-Real.log (A * B).trace.re) ≤
      vonNeumannEntropy (mixture r X) (mixture_posSemidef hr hx).isHermitian +
      cost r X + cost r Y + ((mixture r X - mixture r Y) * CFC.log A).trace.re := by
  intro A B
  have ha : A.PosDef :=
    (PosDef.one.smul hd).add_posSemidef (posSemidef_sum _ fun i _ ↦ hx i)
  have hb : B.PosDef :=
    (PosDef.one.smul hd).add_posSemidef (posSemidef_sum _ fun i _ ↦ hy i)
  have tx := mixture_posSemidef hr hx
  have ty := mixture_posSemidef hr hy
  have h := neg_log_trace_mul_le_relativeEntropies ty total ha hb
  have hp : (δ • (1 : Matrix n n ℂ)).PosDef := PosDef.one.smul hd
  have ex : quantumRelativeEntropy (mixture r X) A ≤ cost r X :=
    mixture_entropy_le hr hx hp.posSemidef
  have ey : quantumRelativeEntropy (mixture r Y) B ≤ cost r Y :=
    mixture_entropy_le hr hy hp.posSemidef
  rw [quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log tx.isHermitian] at ex
  rw [quantumRelativeEntropy_eq_neg_entropy_sub_trace_mul_log
    (σ := A) ty.isHermitian] at h
  rw [Matrix.sub_mul, trace_sub, Complex.sub_re]
  linarith only [ex, ey, h]

/-- Exact stationarity gives the exponential bound with no correction
for dimension or small eigenvalues. -/
theorem stationary_overlap (hr : ∀ i, 0 ≤ r i) (hx : ∀ i, (X i).PosSemidef)
    (hy : ∀ i, (Y i).PosSemidef) (total : (mixture r Y).trace = 1)
    (stationary : mixture r X = mixture r Y) :
    Real.exp (-(vonNeumannEntropy (mixture r X) (mixture_posSemidef hr hx).isHermitian +
      cost r X + cost r Y)) ≤ ((∑ i, X i) * ∑ i, Y i).trace.re := by
  have : Nonempty n := by
    by_contra! hempty
    simp at total
  let f (t : ℝ) :=
    ((t • (1 : Matrix n n ℂ) + ∑ i, X i) * (t • (1 : Matrix n n ℂ) + ∑ i, Y i)).trace.re
  have hc : Continuous f := by
    unfold f
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
    fun_prop
  have h0 : f 0 = ((∑ i, X i) * ∑ i, Y i).trace.re := by simp [f]
  rw [← h0]
  refine ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hd
  have ht : 0 < δ := hd
  have ha : (δ • (1 : Matrix n n ℂ) + ∑ i, X i).PosDef :=
    (PosDef.one.smul ht).add_posSemidef (posSemidef_sum _ fun i _ ↦ hx i)
  have hb : (δ • (1 : Matrix n n ℂ) + ∑ i, Y i).PosDef :=
    (PosDef.one.smul ht).add_posSemidef (posSemidef_sum _ fun i _ ↦ hy i)
  have pos : 0 < f δ :=
    (Complex.pos_iff.mp
      (ha.trace_mul_pos_of_posSemidef_of_ne_zero hb.posSemidef hb.isUnit.ne_zero)).1
  have e := log_overlap hr hx hy total ht
  have hsub : mixture r X - mixture r Y = 0 := sub_eq_zero.mpr stationary
  simp only [hsub, Matrix.zero_mul, trace_zero, Complex.zero_re, add_zero] at e
  have he := neg_le_neg e
  rw [neg_neg] at he
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log pos)

end MPOTensor.ChargeSwap
