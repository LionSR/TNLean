/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.GHZ.WeightedCopyMPDO
public import TNLean.MPS.MPDO.RFP.UniformProjections
import QICLean.Analysis.Exponential.MatrixFilter
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Sharpness of the uniform coefficient bound

Every Gibbs decomposition with a fixed local term and a finite set of
coefficients has to include each of the distinct copy probabilities.
The proof permits arbitrary projections at each size and does not use a
matrix product representation of the projections.

See `docs/new-results/exact-mpdo-rfp-markov-gibbs.tex`, classical copy sectors.
-/

@[expose] public section

open Matrix ManyBody NormedSpace
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace MPOTensor.WeightedCopy

variable {d N : ℕ}

private theorem eigenvalue_mem {α : Type*} [Fintype α] {s : Finset ℝ}
    {P : ℝ → Matrix α α ℂ} (hp : ∀ t ∈ s, IsOrthogonalProjection (P t))
    (ho : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → P t * P u = 0)
    {v : α → ℂ} (hv : v ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (he : (∑ t ∈ s, (t : ℂ) • P t) *ᵥ v = z • v) :
    ∃ t ∈ s, (t : ℂ) = z := by
  have hn : ∃ t ∈ s, P t *ᵥ v ≠ 0 := by
    by_contra! h
    apply smul_ne_zero hz hv
    rw [← he, Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun t ht ↦ by rw [Matrix.smul_mulVec, h t ht, smul_zero]
  obtain ⟨t, ht, ht'⟩ := hn
  have hm : P t * (∑ u ∈ s, (u : ℂ) • P u) = (t : ℂ) • P t := by
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem t ht]
    · rw [Matrix.mul_smul, (hp t ht).2]
    · intro u hu hut
      rw [Matrix.mul_smul, ho t ht u hu hut.symm, smul_zero]
  refine ⟨t, ht, smul_left_injective ℂ ht' ?_⟩
  dsimp only
  rw [← Matrix.smul_mulVec, ← hm, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul]

private theorem column_of_commute (hN : 0 < N) (i : Fin d) {H : ChainOperator d N}
    (hc : Commute H (normalizedMPO (tensor d) N)) :
    let x := fun _ : Fin N ↦ i
    H *ᵥ Pi.single x 1 = H x x • Pi.single x 1 := by
  let x := fun _ : Fin N ↦ i
  rw [commute_iff_eq, normalized_eq_diagonal] at hc
  dsimp only
  rw [Matrix.mulVec_single_one]
  funext y
  by_cases hy : y = x
  · subst y
    simp [x]
  · have h := congrFun (congrFun hc y) x
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm (H y x)] at h
    have hz : H y x = 0 := by
      by_contra hn
      have hw := Complex.ofReal_injective (mul_right_cancel₀ hn h)
      apply hy
      exact (weight_eq_iff hN i y).mp (hw.symm.trans ((weight_eq_iff hN i x).mpr rfl))
    change H y x = H x x * (Pi.single x 1 : (Fin N → Fin d) → ℂ) y
    rw [hz, Pi.single_eq_of_ne hy, mul_zero]

private theorem gibbs_value (hN : 0 < N) (i : Fin d) {s : Finset ℝ}
    (hs : ∀ t ∈ s, 0 < t) {H : ChainOperator d N} {P : ℝ → ChainOperator d N}
    (hp : ∀ t ∈ s, IsOrthogonalProjection (P t))
    (ho : ∀ t ∈ s, ∀ u ∈ s, t ≠ u → P t * P u = 0)
    (hc : ∀ t ∈ s, Commute (P t) H)
    (he : normalizedMPO (tensor d) N = exp (-H) * ∑ t ∈ s, (t : ℂ) • P t) :
    probability i * Real.exp (H (fun _ ↦ i) (fun _ ↦ i)).re ∈ s := by
  let x := fun _ : Fin N ↦ i
  let v : (Fin N → Fin d) → ℂ := Pi.single x 1
  have hv : v ≠ 0 := by
    intro h
    simpa [v] using congrFun h x
  have hcomm : Commute H (normalizedMPO (tensor d) N) := by
    rw [he]
    exact (Commute.refl H).neg_right.exp_right.mul_right
      (Commute.sum_right _ _ _ fun t ht ↦ (hc t ht).symm.smul_right _)
  have heig : normalizedMPO (tensor d) N *ᵥ v = (probability i : ℂ) • v := by
    rw [normalized_eq_diagonal]
    funext y
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hy : y = x
    · subst y
      rw [(weight_eq_iff hN i x).mpr rfl]
    · simp [v, hy]
  have heH : exp H *ᵥ v = Complex.exp (H x x) • v :=
    SpectralFilter.exp_mulVec_of_mulVec_eq_smul _ (column_of_commute hN i hcomm)
  have hv' : (∑ t ∈ s, (t : ℂ) • P t) *ᵥ v =
      ((probability i : ℂ) * Complex.exp (H x x)) • v := by
    conv_rhs => rw [← smul_smul, ← heH, ← Matrix.mulVec_smul, ← heig, he,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← Matrix.exp_add_of_commute _ _ (Commute.refl H).neg_right, add_neg_cancel]
    simp
  obtain ⟨t, ht, ht'⟩ := eigenvalue_mem hp ho hv
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (probability_pos i).ne')
      (Complex.exp_ne_zero _)) hv'
  have hn := congrArg norm ht'
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (hs t ht), abs_of_pos (probability_pos i)] at hn
  exact hn ▸ ht

private theorem constant_of_finite_exponentials {s : Finset ℝ} {p a : ℝ} (hp : 0 < p)
    {N₀ : ℕ} (h : ∀ N : ℕ, N₀ ≤ N → p * Real.exp (N * a) ∈ s) : p ∈ s := by
  by_cases ha : a = 0
  · simpa [ha] using h N₀ le_rfl
  · have hi : Function.Injective (fun N : ℕ ↦ p * Real.exp (N * a)) := by
      intro N M hnm
      exact_mod_cast mul_right_cancel₀ ha (Real.exp_injective (mul_left_cancel₀ hp.ne' hnm))
    obtain ⟨m, hm⟩ := (s.finite_toSet.preimage hi.injOn).bddAbove
    have hbound : m + N₀ + 1 ≤ m := hm (h _ (by omega : N₀ ≤ m + N₀ + 1))
    omega

/-- Sharpness even if the commuting decomposition is only required for a
tail of the lengths. For any fixed two-site term the coefficient set must
contain all the probabilities, and so has at least d elements. No locality
of the projections or commutation between interaction terms is needed. -/
theorem coefficient_lower_bound {s : Finset ℝ} (hs : ∀ t ∈ s, 0 < t)
    (h : ChainOperator d 2) (N₀ : ℕ)
    (hdec : ∀ N : ℕ, ∀ hN : 2 ≤ N, N₀ ≤ N →
      let H := ∑ j : Fin N, placeAlong (X := fun _ ↦ Fin d) (ringWindow hN j) h
      ∃ P : ℝ → ChainOperator d N, (∀ t ∈ s, IsOrthogonalProjection (P t)) ∧
        (∀ t ∈ s, ∀ u ∈ s, t ≠ u → P t * P u = 0) ∧ (∀ t ∈ s, Commute (P t) H) ∧
        normalizedMPO (tensor d) N = exp (-H) * ∑ t ∈ s, (t : ℂ) • P t) :
    (∀ i : Fin d, probability i ∈ s) ∧ d ≤ s.card := by
  have hmem (i : Fin d) : probability i ∈ s := by
    refine constant_of_finite_exponentials (N₀ := max N₀ 2)
      (a := (h (fun _ ↦ i) (fun _ ↦ i)).re) (probability_pos i) ?_
    intro N hN
    obtain ⟨P, hp, ho, hc, he⟩ := hdec N (by omega) (by omega)
    have hval := gibbs_value (by omega) i hs hp ho hc he
    simpa [Matrix.sum_apply, placeAlong_apply, nsmul_eq_mul] using hval
  refine ⟨hmem, ?_⟩
  simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := s) probability
    (fun i _ ↦ hmem i) (probability_injective d).injOn

end MPOTensor.WeightedCopy
