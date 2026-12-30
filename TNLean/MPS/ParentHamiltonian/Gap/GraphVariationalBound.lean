/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.KernelGap

/-!
# A graph variational bound for a quantum spectral gap

Let `v i` be vectors whose sum is a ground state and whose Gram matrix
acts as a positive scalar `a` on the mean-zero subspace. Assume every
ground state pairs equally with all the vectors. Bounds on the off-diagonal
matrix elements of the shifted Hamiltonian between the `v i` then give an
upper bound on its gap by a weighted graph Dirichlet quotient.

Only the real part of the matrix elements is needed. Taking the real and
imaginary parts of a complex profile separately allows traveling waves
without a reality assumption on the Hamiltonian. This is a project result.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators InnerProductSpace

namespace ManyBody

variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]

private theorem sum_dirichlet_eq (B : ι → ι → ℝ) (w : ι → ℝ)
    (hrow : ∀ i, ∑ j, B i j = 0) (hcol : ∀ j, ∑ i, B i j = 0) :
    (∑ i, ∑ j, (w i - w j) ^ 2 * (-B i j)) =
      2 * ∑ i, ∑ j, w i * w j * B i j := by
  have h₁ : ∑ i, ∑ j, w i ^ 2 * B i j = 0 := by
    simp_rw [← Finset.mul_sum, hrow, mul_zero, Finset.sum_const_zero]
  have h₂ : ∑ i, ∑ j, w j ^ 2 * B i j = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, mul_zero, Finset.sum_const_zero]
  conv_rhs => rw [← sub_zero (2 * _), ← h₂, ← sub_zero (2 * _), ← h₁]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

variable {H : Matrix n n ℂ} {E Δ a : ℝ}

omit [DecidableEq n] in
private theorem norm_sq_weighted_sum (v : ι → EuclideanSpace ℂ n)
    (hgram : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = ⟪v i, v i⟫_ℂ - (a : ℂ))
    (w : ι → ℝ) (hw : ∑ i, w i = 0) :
    ‖∑ i, (w i : ℂ) • v i‖ ^ 2 = a * ∑ i, w i ^ 2 := by
  classical
  have hinner (i) : ⟪v i, ∑ j, (w j : ℂ) • v j⟫_ℂ = w i * (a : ℂ) := by
    have he (j) : ⟪v i, v j⟫_ℂ = (⟪v i, v i⟫_ℂ - a) + if j = i then (a : ℂ) else 0 := by
      by_cases h : j = i
      · simp [h]
      · rw [hgram _ _ (Ne.symm h), ite_eq_right h, add_zero]
    rw [inner_sum]
    conv_lhs =>
      arg 2; ext j
      rw [inner_smul_right, he j]
    simp only [mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Complex.ofReal_sum, hw, Complex.ofReal_zero, zero_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_add]
  apply Complex.ofReal_injective
  have hx (x : EuclideanSpace ℂ n) : ⟪x, x⟫_ℂ = (‖x‖ : ℂ) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
  rw [Complex.ofReal_pow, ← hx, sum_inner]
  simp only [inner_smul_left, Complex.conj_ofReal, hinner, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem graph_gap_real (hH : H.IsHermitian) (hgap : IsGapped H E Δ)
    (v : ι → EuclideanSpace ℂ n) (J : ι → ι → ℝ) (ha : 0 < a)
    (hgram : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = ⟪v i, v i⟫_ℂ - (a : ℂ))
    (hsum : ∑ i, v i ∈ groundSpace H E)
    (horth : ∀ u ∈ groundSpace H E, ∃ c, ∀ i, ⟪u, v i⟫_ℂ = c)
    (hoff : ∀ i j, i ≠ j →
      -(⟪v i, toEuclideanLin (H - (E : ℂ) • 1) (v j)⟫_ℂ).re ≤ a * J i j)
    (w : ι → ℝ) (hw : ∑ i, w i = 0) :
    2 * Δ * (∑ i, w i ^ 2) ≤ ∑ i, ∑ j, (w i - w j) ^ 2 * J i j := by
  let K := H - (E : ℂ) • 1
  let A := toEuclideanLin K
  let B (i j) := (⟪v i, A (v j)⟫_ℂ).re
  have hK : K.IsHermitian := hH.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hKsum : A (∑ i, v i) = 0 := by rwa [groundSpace_eq_ker, LinearMap.mem_ker] at hsum
  have hrow (i) : ∑ j, B i j = 0 := by
    simp only [B, ← Complex.re_sum, ← inner_sum, ← map_sum, hKsum,
      inner_zero_right, Complex.zero_re]
  have hcol (j) : ∑ i, B i j = 0 := by
    simp only [B, ← Complex.re_sum, ← sum_inner]
    rw [← (isSymmetric_toEuclideanLin_iff.mpr hK) (∑ i, v i) (v j), hKsum, inner_zero_left,
      Complex.zero_re]
  let x := ∑ i, (w i : ℂ) • v i
  have hx : x ∈ (LinearMap.ker A)ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro u hu
    obtain ⟨c, hc⟩ := horth u (by rw [groundSpace_eq_ker]; exact hu)
    simp only [x, inner_sum, inner_smul_right, hc, ← Finset.sum_mul, ← Complex.ofReal_sum,
      hw, Complex.ofReal_zero, zero_mul]
  have henergy : Δ * (a * ∑ i, w i ^ 2) ≤ ∑ i, ∑ j, w i * w j * B i j := by
    rw [← norm_sq_weighted_sum v hgram w hw]
    refine (hgap.sub_smul_one_self.mul_norm_sq_le_re_inner hK hx).trans_eq ?_
    change (⟪x, A x⟫_ℂ).re = _
    unfold x
    rw [sum_inner]
    simp only [map_sum, inner_sum, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.re_sum, Complex.re_ofReal_mul, B, mul_assoc, mul_left_comm]
  apply le_of_mul_le_mul_left _ ha
  calc
    _ = 2 * (Δ * (a * ∑ i, w i ^ 2)) := by ring
    _ ≤ 2 * ∑ i, ∑ j, w i * w j * B i j := by gcongr
    _ = _ := (sum_dirichlet_eq B w hrow hcol).symm
    _ ≤ _ := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · rw [mul_left_comm a]
        exact mul_le_mul_of_nonneg_left (hoff i j hij) (sq_nonneg _)

/-- A graph Dirichlet inequality for the spectral gap. The vectors `v i`
span trial directions whose sum lies in the ground space. Their Gram
matrix acts by `a` on mean-zero coefficients. Only off-diagonal bounds
are needed, and the ground space need not be a line. -/
theorem IsGapped.graph_variational_bound (hgap : IsGapped H E Δ) (hH : H.IsHermitian)
    (v : ι → EuclideanSpace ℂ n) (J : ι → ι → ℝ) (ha : 0 < a)
    (hgram : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = ⟪v i, v i⟫_ℂ - (a : ℂ))
    (hsum : ∑ i, v i ∈ groundSpace H E)
    (horth : ∀ u ∈ groundSpace H E, ∃ c, ∀ i, ⟪u, v i⟫_ℂ = c)
    (hoff : ∀ i j, i ≠ j →
      -(⟪v i, toEuclideanLin (H - (E : ℂ) • 1) (v j)⟫_ℂ).re ≤ a * J i j)
    (z : ι → ℂ) (hz : ∑ i, z i = 0) :
    2 * Δ * (∑ i, ‖z i‖ ^ 2) ≤ ∑ i, ∑ j, ‖z i - z j‖ ^ 2 * J i j := by
  have h := graph_gap_real hH hgap v J ha hgram hsum horth hoff
  have hr := h (fun i ↦ (z i).re) (by rw [← Complex.re_sum, hz, Complex.zero_re])
  have hi := h (fun i ↦ (z i).im) (by rw [← Complex.im_sum, hz, Complex.zero_im])
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    ← sq, add_mul, Finset.sum_add_distrib, mul_add]
  exact add_le_add hr hi

end ManyBody
