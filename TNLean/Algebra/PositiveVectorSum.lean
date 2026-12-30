/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.PositiveVector
import QICLean.Algebra.Combinatorics.FinSum

/-!
# Upper bounds from local positive vectors

Different positive vectors may be used to bound the summands
on a common set of coordinates. The resulting diagonal bounds
can cancel exactly in the sum.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {c : ℝ} {f : ι → ℝ}

/-- A positive test vector controls a principal submatrix of a
nonnegative Hermitian matrix. The row bound may depend on the index. -/
theorem IsHermitian.submatrix_le_diagonal_of_positive_vector
    (hH : H.IsHermitian) (p : ι → Prop) {d : ι → ℝ}
    (hn : ∀ i j, 0 ≤ H i j) (hf : ∀ i, 0 < f i)
    (hr : ∀ i, p i → ((H *ᵥ fun j ↦ (f j : ℂ)) i).re ≤ d i * f i) :
    H.submatrix (Subtype.val : Subtype p → ι) Subtype.val ≤
      diagonal fun i ↦ (d i.val : ℂ) := by
  classical
  have hh : (diagonal (fun i : Subtype p ↦ (d i.val : ℂ))).IsHermitian := by
    rw [IsHermitian, diagonal_conjTranspose]
    simp
  rw [← sub_nonneg]
  suffices (0 : ℝ) • (1 : Matrix (Subtype p) _ ℂ) ≤ _ by
    rwa [zero_smul] at this
  apply (hh.sub (hH.submatrix Subtype.val)).smul_one_le_of_positive_vector _
    (fun i ↦ hf i.val)
  · intro i
    rw [sub_mulVec, Pi.sub_apply, mulVec_diagonal, Complex.sub_re, ← Complex.ofReal_mul,
      Complex.ofReal_re, zero_mul, sub_nonneg]
    apply le_trans _ (hr _ i.property)
    simp only [mulVec, dotProduct, Complex.re_sum, submatrix_apply]
    rw [← Fintype.sum_subtype_add_sum_subtype p]
    apply le_add_of_nonneg_right
    refine sum_nonneg fun j _ ↦ (Complex.nonneg_iff.mp ?_).1
    exact mul_nonneg (hn _ _) (by exact_mod_cast (hf _).le)
  · intro i j hij
    rw [Matrix.sub_apply, diagonal_apply_ne _ hij, submatrix_apply, zero_sub, neg_nonpos]
    exact hn _ _

/-- Independent positive vectors for the summands suffice when the
diagonal row bounds sum to at most a constant on the desired sector. -/
theorem sum_submatrix_le_of_positive_vectors {α : Type*} [Fintype α]
    (A : α → Matrix ι ι ℂ) (p : ι → Prop)
    (f d : α → ι → ℝ) (hA : ∀ a, (A a).IsHermitian)
    (hn : ∀ a i j, 0 ≤ A a i j) (hf : ∀ a i, 0 < f a i)
    (hr : ∀ a i, p i → ((A a *ᵥ fun j ↦ (f a j : ℂ)) i).re ≤ d a i * f a i)
    (hd : ∀ i, p i → ∑ a, d a i ≤ c) :
    (∑ a, A a).submatrix (Subtype.val : Subtype p → ι) Subtype.val ≤
      c • (1 : Matrix (Subtype p) (Subtype p) ℂ) := by
  rw [submatrix_sum]
  refine (sum_le_sum fun a _ ↦ (hA a).submatrix_le_diagonal_of_positive_vector
    p (hn a) (hf a) (hr a)).trans ?_
  have he : c • (1 : Matrix (Subtype p) (Subtype p) ℂ) -
      ∑ a, diagonal (fun i : Subtype p ↦ (d a i.val : ℂ)) =
      diagonal fun i : Subtype p ↦ ((c - ∑ a, d a i.val : ℝ) : ℂ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Matrix.sum_apply, Complex.real_smul]
    simp [Matrix.sum_apply, diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [Matrix.le_iff, he, Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast sub_nonneg.mpr (hd i.val i.property)

end Matrix
