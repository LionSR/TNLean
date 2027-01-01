/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Action.ChargeAffinity
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Recovering spectral mass from the clipped swap estimate

There are two ways to lose mass at a scale. Too many likelihood ratios
might be large, or the channel might lose its weight under truncation.
Relative entropy controls the first loss. A matrix estimate controls the
second without requiring commuting truncations or bounded interior size.

All matrix norms in this file are Frobenius norms.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.Frobenius ComplexConjugate

namespace MPOTensor.ChargeSwap

variable {I A B C : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype C]

/-- A log likelihood test, allowing an exceptional set where the
buffer eigenvalue exceeds the preceding threshold. -/
theorem high_likelihood (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sq : ∑ i, q i ≤ 1) (support : ∀ i, 0 < p i → 0 < q i)
    (bad head : Finset I) {L : ℝ} (hL : 0 ≤ L)
    (test : ∀ i ∈ bad, i ∉ head → 0 < p i → L ≤ Real.log (p i / q i)) :
    L * ((∑ i ∈ bad, p i) - ∑ i ∈ head, p i) ≤
      (∑ i, p i * Real.log (p i / q i)) + 1 := by
  classical
  have neg (i : I) : 0 ≤ p i * Real.log (p i / q i) + q i := by
    rcases (hp i).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_add]
      exact hq i
    have e := Real.log_le_sub_one_of_pos (div_pos (support i h) h)
    rw [← inv_div, Real.log_inv] at e
    have v := mul_le_mul_of_nonneg_left e h.le
    rw [inv_div, mul_sub, mul_div_cancel₀ _ h.ne', mul_one, mul_neg] at v
    linarith
  have eq (s : Finset I) : ∑ i ∈ s, p i = ∑ i, if i ∈ s then p i else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [eq bad, eq head, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply le_trans _ (add_le_add_right sq _)
  rw [← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases b : i ∈ bad
  · by_cases a : i ∈ head
    · simpa [a, b] using neg i
    simp only [ite_eq_left b, ite_eq_right a, sub_zero]
    rcases (hp i).eq_or_lt with hi | hi
    · simpa [← hi] using hq i
    rw [mul_comm]
    exact le_trans (mul_le_mul_of_nonneg_left (test i b a hi) hi.le)
      (le_add_of_nonneg_right (hq i))
  · simp only [ite_eq_right b]
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr (by
      split <;> first | exact hp i | exact le_rfl))) (neg i)

private lemma frob_sq (T : Matrix B A ℂ) : ‖T‖ ^ 2 = ∑ b, ∑ a, ‖T b a‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have ht : 0 ≤ ∑ b, ∑ a, ‖T b a‖ ^ (2 : ℕ) :=
    Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg ‖T b a‖
  simpa using Real.sq_sqrt ht

private lemma trace_bound (X : Matrix B A ℂ) (Y : Matrix A B ℂ) :
    (X * Y).trace.re ≤ ‖X‖ * ‖Y‖ := by
  have h : (X * Y).trace.re ≤ ∑ i : B × A, ‖X i.1 i.2‖ * ‖Y i.2 i.1‖ := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Complex.re_sum,
      Fintype.sum_prod_type]
    exact sum_le_sum fun b _ ↦ sum_le_sum fun a _ ↦
      (Complex.re_le_norm (X b a * Y a b)).trans_eq (norm_mul _ _)
  apply h.trans
  have hs := sum_mul_sq_le_sq_mul_sq (univ : Finset (B × A))
    (fun i ↦ ‖X i.1 i.2‖) (fun i ↦ ‖Y i.2 i.1‖)
  simp only [Fintype.sum_prod_type] at hs ⊢
  rw [Finset.sum_comm (f := fun b a ↦ ‖Y a b‖ ^ 2), ← frob_sq, ← frob_sq, ← mul_pow] at hs
  exact le_of_sq_le_sq hs (by positivity)

private lemma mul_contract (F : Matrix B A ℂ)
    (hF : ∀ v, ∑ b, ‖(F *ᵥ v) b‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2) (X : Matrix A C ℂ) :
    ‖F * X‖ ≤ ‖X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [frob_sq, frob_sq, Finset.sum_comm, Finset.sum_comm (f := fun a c ↦ ‖X a c‖ ^ 2)]
  exact sum_le_sum fun c _ ↦ hF fun a ↦ X a c

private lemma contraction_pair (D : Matrix B A ℂ)
    (hD : ∀ v, ∑ b, ‖(D *ᵥ v) b‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2)
    (X : Matrix B C ℂ) (Y : Matrix C A ℂ) :
    (Dᴴ * (X * Y)).trace.re ≤ ‖X‖ * ‖Y‖ := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  apply (trace_bound _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← frobenius_norm_conjTranspose (Y * Dᴴ), conjTranspose_mul, conjTranspose_conjTranspose]
  exact (mul_contract D hD _).trans_eq (frobenius_norm_conjTranspose _)

private lemma projected_trace (F : Matrix B A ℂ) (Q : Matrix A A ℂ)
    (hF : ∀ v, ∑ b, ‖(F *ᵥ v) b‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2)
    (hQ : ∀ v, ∑ a, ‖(Q *ᵥ v) a‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2)
    (U H : Matrix A A ℂ) (V K : Matrix B B ℂ) (c : ℝ) :
    c * ((F * Q)ᴴ * (F * U * U)).trace.re ≤
      ‖Q‖ * ‖K * F * H‖ + (‖V - K‖ * ‖U‖ + ‖K‖ * ‖U - H‖) +
        ‖(c : ℂ) • (F * U) - V * F‖ * ‖U‖ := by
  let D := F * Q
  have hD (v : A → ℂ) : ∑ b, ‖(D *ᵥ v) b‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2 := by
    rw [show D = F * Q from rfl, ← Matrix.mulVec_mulVec]
    exact (hF _).trans (hQ _)
  have e : (c : ℂ) • (F * U * U) =
      K * F * H + ((V - K) * (F * U) + K * (F * (U - H))) +
        ((c : ℂ) • (F * U) - V * F) * U := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc]
    abel
  rw [← Complex.re_ofReal_mul, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, e]
  simp only [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  refine add_le_add (add_le_add ?_ (add_le_add ?_ ?_)) (contraction_pair _ hD _ _)
  · exact (trace_bound _ _).trans (mul_le_mul_of_nonneg_right
      ((frobenius_norm_conjTranspose _).le.trans (mul_contract F hF _)) (norm_nonneg _))
  · exact (contraction_pair _ hD _ _).trans
      (mul_le_mul_of_nonneg_left (mul_contract F hF _) (norm_nonneg _))
  · exact (contraction_pair _ hD _ _).trans
      (mul_le_mul_of_nonneg_left (mul_contract F hF _) (norm_nonneg _))

variable {V W J : Type*} [Fintype V] [Fintype W] [Fintype J]

/-- The retained transfer need only have fourth power bounded by the
affinity of the untruncated exchange. The square factors can be rectangular. -/
theorem kept_norm_fourth [DecidableEq I] [DecidableEq J]
    (X : V → Matrix A I ℂ) (Y : W → Matrix B J ℂ) (F : Matrix B A ℂ)
    {a : I → ℝ} {b : J → ℝ} {p : V → ℝ} {q : W → ℝ} {L : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hp : ∀ v, 0 ≤ p v) (hq : ∀ w, 0 ≤ q w)
    (sp : ∑ v, p v ≤ 1) (sq : ∑ w, q w ≤ 1) (hL : 0 ≤ L)
    {D : Type*} [Fintype D] (H : Matrix A C ℂ) (K : Matrix D B ℂ)
    (hH : H * Hᴴ = kept X a p L) (hK : Kᴴ * K = kept Y b q L) :
    ‖K * F * H‖ ^ 4 ≤ L ^ 2 * affinity (spectralBlock X fun i ↦ √(a i))
        (spectralBlock Y fun j ↦ √(b j)) F := by
  have eq : (signal (kept X a p L) (kept Y b q L) F).re = ‖K * F * H‖ ^ 2 := by
    rw [← hH, ← hK]
    have tr : signal (H * Hᴴ) (Kᴴ * K) F = ((K * F * H) * (K * F * H)ᴴ).trace := by
      simp only [signal, conjTranspose_mul, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm Kᴴ]
      simp only [Matrix.mul_assoc]
    rw [tr, frob_sq]
    generalize K * F * H = T
    simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
  have h := kept_signal_sq X Y F ha hb hp hq sp sq hL
  rw [eq, ← pow_mul] at h
  exact h

/-- Transfer through a projection Q on the incoming buffer. U and V
are the original square roots, H and K their truncated versions.
No commutation between them is used. The Frobenius cost of Q is
the square root of its rank. Both F and Q can be any contractions. -/
theorem mass_estimate (F : Matrix B A ℂ) (Q : Matrix A A ℂ)
    (hF : ∀ v, ∑ b, ‖(F *ᵥ v) b‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2)
    (hQ : ∀ v, ∑ a, ‖(Q *ᵥ v) a‖ ^ 2 ≤ ∑ a, ‖v a‖ ^ 2)
    (U H : Matrix A A ℂ) (V K : Matrix B B ℂ) (c : ℝ) (hU : ‖U‖ ≤ 1) (hK : ‖K‖ ≤ 1)
    {L q : ℝ} (hL : 0 ≤ L) (hq : 0 ≤ q) (bound : ‖K * F * H‖ ^ 4 ≤ L ^ 2 * q) :
    c * ((F * Q)ᴴ * (F * U * U)).trace.re ≤
      ‖Q‖ * (√L * √(√q)) + (‖V - K‖ + ‖U - H‖) +
        ‖(c : ℂ) • (F * U) - V * F‖ := by
  have hn : ‖K * F * H‖ ≤ √L * √(√q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hL, Real.sq_sqrt (Real.sqrt_nonneg _)]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hq, ← pow_mul]
    exact bound
  exact (projected_trace F Q hF hQ U H V K c).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
      (add_le_add (mul_le_of_le_one_right (norm_nonneg _) hU)
        (mul_le_of_le_one_left (norm_nonneg _) hK)))
      (mul_le_of_le_one_right (norm_nonneg _) hU))

end MPOTensor.ChargeSwap
