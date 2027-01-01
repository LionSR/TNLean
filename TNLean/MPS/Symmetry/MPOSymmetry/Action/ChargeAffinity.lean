/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargeSwap

/-!
# Choosing the exterior contraction for a charged swap

Let square roots of two local states be written in interior blocks.
Pair their exchanged product with the adjoint exchange. The trace becomes
a sum of nonnegative squares, even with different exterior dimensions.

A spectral cutoff on each side then costs only its likelihood threshold.
There is no factor of the number of interior basis states. This is the
one-scale estimate in the residual charge argument.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped ComplexConjugate Kronecker

namespace MPOTensor.ChargeSwap

variable {V W I J A B : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J]
  [Fintype A] [Fintype B]

/-- In the trace of the two exchanges, the interior indices are reversed
in the second copy and the channel there is adjointed. -/
def affinity (M : V → V → Matrix A A ℂ) (N : W → W → Matrix B B ℂ)
    (F : Matrix B A ℂ) : ℝ :=
  ∑ v, ∑ w, ∑ i, ∑ j,
    (((N j w ⊗ₖ M i v) * ((F * M v i * Fᴴ) ⊗ₖ (Fᴴ * N w j * F))).trace).re

theorem affinity_eq (M : V → V → Matrix A A ℂ) (N : W → W → Matrix B B ℂ)
    (hM : ∀ v i, (M v i)ᴴ = M i v) (hN : ∀ w j, (N w j)ᴴ = N j w)
    (F : Matrix B A ℂ) :
    affinity M N F = ∑ v, ∑ w, ∑ i, ∑ j, ‖signal (M v i) (N j w) F‖ ^ 2 := by
  unfold affinity
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun w _ ↦
    sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  have left : (N j w * (F * M v i * Fᴴ)).trace = signal (M v i) (N j w) F := by
    simp only [signal, Matrix.mul_assoc]
  have right : (M i v * (Fᴴ * N w j * F)).trace = conj (signal (M v i) (N j w) F) := by
    rw [signal, ← Complex.star_def, ← Matrix.trace_conjTranspose]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hM, hN, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm F, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, left, right,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Hermitian blocks from a weighted family of column vectors. The
weight will be an eigenvalue, its square root, or a truncated eigenvalue. -/
def spectralBlock [DecidableEq I] (X : V → Matrix A I ℂ) (a : I → ℝ) (v i : V) :
    Matrix A A ℂ :=
  X v * diagonal (fun k ↦ (a k : ℂ)) * (X i)ᴴ

omit [Fintype V] [Fintype A] in
theorem spectralBlock_adjoint [DecidableEq I] (X : V → Matrix A I ℂ)
    (a : I → ℝ) (v i : V) :
    (spectralBlock X a v i)ᴴ = spectralBlock X a i v := by
  have h : (diagonal fun k ↦ (a k : ℂ))ᴴ = diagonal fun k ↦ (a k : ℂ) := by
    ext k l
    by_cases e : k = l
    · subst k
      simp
    · simp [e, Ne.symm e]
  simp only [spectralBlock, conjTranspose_mul, conjTranspose_conjTranspose, h, Matrix.mul_assoc]

omit [Fintype V] [Fintype W] in
theorem block_weight [DecidableEq I] [DecidableEq J]
    (X : V → Matrix A I ℂ) (Y : W → Matrix B J ℂ) (a : I → ℝ) (b : J → ℝ)
    (v : V) (w : W) (F : Matrix B A ℂ) :
    (signal (spectralBlock X a v v) (spectralBlock Y b w w) F).re =
      ∑ j, ∑ i, b j * a i * ‖((Y w)ᴴ * F * X v) j i‖ ^ 2 := by
  let Z := (Y w)ᴴ * F * X v
  have eq : signal (spectralBlock X a v v) (spectralBlock Y b w w) F =
      (diagonal (fun j ↦ (b j : ℂ)) * Z * diagonal (fun i ↦ (a i : ℂ)) * Zᴴ).trace := by
    simp only [signal, spectralBlock, Z, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (Y w)]
    simp only [Matrix.mul_assoc]
  rw [eq]
  simp only [Matrix.trace, diag_apply, Complex.re_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_diagonal, diagonal_mul, conjTranspose_apply, Complex.star_def,
    mul_right_comm _ (a i : ℂ), mul_assoc _ (Z j i), Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.ofReal_im, mul_zero,
    sub_zero, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  ring

/-- Keep a term only when its weight relative to an interior reference
weight is at most the chosen scale. -/
def clipped (L p a : ℝ) : ℝ := if a ≤ L * p then a else 0

private theorem clipped_nonneg (L p : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ clipped L p a := by
  unfold clipped
  split <;> first | exact ha | exact le_rfl

private theorem clipped_le {L p a : ℝ} (hL : 0 ≤ L) (_hp : 0 ≤ p) (ha : 0 ≤ a) :
    clipped L p a ≤ √L * √p * √a := by
  unfold clipped
  split
  next h =>
    rw [← Real.sqrt_mul hL]
    exact (Real.mul_self_sqrt ha).symm.le.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _))
  · positivity

/-- Marginal built from the retained spectral coefficients. -/
def kept [DecidableEq I] (X : V → Matrix A I ℂ) (a : I → ℝ) (p : V → ℝ) (L : ℝ) :
    Matrix A A ℂ :=
  ∑ v, spectralBlock X (fun i ↦ clipped L (p v) (a i)) v v

omit [Fintype V] [Fintype W] in
private theorem block_le [DecidableEq I] [DecidableEq J]
    (X : V → Matrix A I ℂ) (Y : W → Matrix B J ℂ) (F : Matrix B A ℂ)
    {a : I → ℝ} {b : J → ℝ} {L p q : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hL : 0 ≤ L) (hp : 0 ≤ p) (hq : 0 ≤ q) (v : V) (w : W) :
    (signal (spectralBlock X (fun i ↦ clipped L p (a i)) v v)
      (spectralBlock Y (fun j ↦ clipped L q (b j)) w w) F).re ≤
       L * (√p * √q * ‖signal (spectralBlock X (fun i ↦ √(a i)) v v)
        (spectralBlock Y (fun j ↦ √(b j)) w w) F‖) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)) hL)
  rw [block_weight, block_weight]
  simp only [Finset.mul_sum]
  refine sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦ ?_
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul
    (clipped_le hL hq (hb j)) (clipped_le hL hp (ha i))
    (clipped_nonneg _ _ (ha i)) (by positivity)) (sq_nonneg _))
  apply le_of_eq
  nth_rw 3 [← Real.sq_sqrt hL]
  ring

/-- Cutting off at likelihood ratio L on each input loses a factor of
at most L² in the squared mixed trace. Independent of all dimensions. -/
theorem kept_signal_sq [DecidableEq I] [DecidableEq J]
    (X : V → Matrix A I ℂ) (Y : W → Matrix B J ℂ) (F : Matrix B A ℂ)
    {a : I → ℝ} {b : J → ℝ} {p : V → ℝ} {q : W → ℝ} {L : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ w, 0 ≤ q w)
    (sp : ∑ v, p v ≤ 1) (sq : ∑ w, q w ≤ 1) (hL : 0 ≤ L) :
    (signal (kept X a p L) (kept Y b q L) F).re ^ 2 ≤
      L ^ 2 * affinity (spectralBlock X fun i ↦ √(a i))
        (spectralBlock Y fun j ↦ √(b j)) F := by
  let M := spectralBlock X fun i ↦ √(a i)
  let N := spectralBlock Y fun j ↦ √(b j)
  let z (k : V × W) := ‖signal (M k.1 k.1) (N k.2 k.2) F‖
  let d (k : V × W) := √(p k.1) * √(q k.2)
  have expn : (signal (kept X a p L) (kept Y b q L) F).re =
      ∑ v, ∑ w, (signal
        (spectralBlock X (fun i ↦ clipped L (p v) (a i)) v v)
        (spectralBlock Y (fun j ↦ clipped L (q w) (b j)) w w) F).re := by
    simp only [signal, kept, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have nn : 0 ≤ (signal (kept X a p L) (kept Y b q L) F).re := by
    rw [expn]
    refine sum_nonneg fun v _ ↦ sum_nonneg fun w _ ↦ ?_
    rw [block_weight]
    exact sum_nonneg fun j _ ↦ sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (clipped_nonneg _ _ (hb j))
        (clipped_nonneg _ _ (ha i))) (sq_nonneg _)
  have upper : (signal (kept X a p L) (kept Y b q L) F).re ≤ L * ∑ k, d k * z k := by
    rw [expn, Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    exact sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦
      block_le X Y F ha hb hL (hp v) (hq w) v w
  have dd : ∑ k, d k ^ 2 ≤ 1 := by
    simp only [Fintype.sum_prod_type, d, mul_pow, Real.sq_sqrt (hp _), Real.sq_sqrt (hq _)]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact (mul_le_of_le_one_left (sum_nonneg fun w _ ↦ hq w) sp).trans sq
  have zz : ∑ k, z k ^ 2 ≤ affinity M N F := by
    rw [affinity_eq M N (spectralBlock_adjoint _ _) (spectralBlock_adjoint _ _),
      Fintype.sum_prod_type]
    refine sum_le_sum fun v _ ↦ sum_le_sum fun w _ ↦ ?_
    exact le_trans (single_le_sum (f := fun j ↦ ‖signal (M v v) (N j w) F‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ w)) (single_le_sum
        (f := fun i ↦ ∑ j, ‖signal (M v i) (N j w) F‖ ^ 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ v))
  apply (pow_le_pow_left₀ nn upper 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left ((sum_mul_sq_le_sq_mul_sq univ d z).trans
    ((mul_le_of_le_one_left (sum_nonneg fun _ _ ↦ sq_nonneg _) dd).trans zz))
    (sq_nonneg _)

end MPOTensor.ChargeSwap
