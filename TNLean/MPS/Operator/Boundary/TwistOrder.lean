/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Finite order from the determinant equations for twists

In the determinant argument for a finite semisimple ribbon category, use
the channels from a simple object to its tensor product with its dual
and itself. The three pair monodromies count the intermediate channels
with total multiplicity three times the dimension. The balancing identity
gives the fourth power of the twist for each copy of the output.
Here we prove the finite-order implication of these equations, allowing
zero entries in the multiplicity table and without a modularity input.

Compare Etingof, arXiv:math/0207007, Section 5 on Vafa's theorem.
The order bound for modular tensor categories there is a different statement.
-/

@[expose] public section

open Matrix

namespace MPOTensor.Double

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def defect (d : ι → ℕ) (m : ι → ι → ℕ) : Matrix ι ι ℤ :=
  diagonal (fun i ↦ (d i : ℤ)) - Matrix.of (fun i j ↦ (m i j : ℤ))

private theorem defect_det_ne_zero {d : ι → ℕ} {m : ι → ι → ℕ}
    (h : ∀ i, ∑ j, m i j < d i) :
    (defect d m).det ≠ 0 := by
  intro he
  obtain ⟨v, hv, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j ↦ |v j|) ⟨k, Finset.mem_univ _⟩
  have hp : 0 < |v i| := (abs_pos.mpr hk).trans_le (hi k (Finset.mem_univ _))
  have heq : (d i : ℤ) * v i = ∑ j, (m i j : ℤ) * v j := by
    rw [defect, Matrix.sub_mulVec, sub_eq_zero] at hz
    simpa [mulVec_diagonal, mulVec, dotProduct, diagonal_apply] using congrFun hz i
  have hn : (∑ j, (m i j : ℤ)) < (d i : ℤ) := by exact_mod_cast h i
  apply (lt_irrefl ((d i : ℤ) * |v i|))
  calc
    _ = |(d i : ℤ) * v i| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    _ ≤ ∑ j, |(m i j : ℤ) * v j| := by rw [heq]; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (m i j : ℤ) * |v i| := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hi j hj) (Int.natCast_nonneg _)
    _ < _ := by rw [← Finset.sum_mul]; exact mul_lt_mul_of_pos_right hn hp

private theorem det_annihilates {V : Type} [AddCommGroup V]
    (A : Matrix ι ι ℤ) (v : ι → V) (h : ∀ i, ∑ j, A i j • v j = 0) (i : ι) :
    A.det • v i = 0 := by
  calc
    A.det • v i = ∑ j, ((A.adjugate * A) i j) • v j := by
      rw [Matrix.adjugate_mul]
      simp [Matrix.one_apply, ite_smul]
    _ = ∑ k, A.adjugate i k • ∑ j, A k j • v j := by
      simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    _ = 0 := by simp [h]

omit [DecidableEq ι] in
/-- The determinant equations for three pair monodromies imply a common
positive exponent for all simple twist scalars. -/
theorem exists_twist_exponent {G : Type} [CommGroup G]
    (θ : ι → G) (n : ι → ℕ) (m : ι → ι → ℕ)
    (hn : ∀ i, 0 < n i) (hm : ∀ i, ∑ j, m i j = 3 * n i)
    (hθ : ∀ i, θ i ^ (4 * n i) = ∏ j, θ j ^ m i j) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, θ i ^ N = 1 := by
  classical
  let A := defect (fun i ↦ 4 * n i) m
  have hdet : A.det ≠ 0 := defect_det_ne_zero fun i ↦ by
    rw [hm i]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (hn i)
  have h (i : ι) : ∑ j, A i j • Additive.ofMul (θ j) = 0 := by
    have he := congrArg Additive.ofMul (hθ i)
    simp only [ofMul_prod, ofMul_pow] at he
    simp only [A, defect, Matrix.sub_apply, Matrix.of_apply, diagonal_apply, sub_smul,
      Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, natCast_zsmul, he, sub_self]
  refine ⟨A.det.natAbs, Int.natAbs_pos.mpr hdet, fun i ↦ ?_⟩
  have hi := det_annihilates A (fun i ↦ Additive.ofMul (θ i)) h i
  rw [← ofMul_zpow, ofMul_eq_zero] at hi
  rw [← zpow_natCast, Int.natCast_natAbs]
  rcases le_total 0 A.det with hpos | hneg
  · rwa [abs_of_nonneg hpos]
  · rw [abs_of_nonpos hneg, zpow_neg, hi, inv_one]

end MPOTensor.Double
