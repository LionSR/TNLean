/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.Coding
public import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Contribution of one contact to the edit cost

If a matrix element can connect only words at distance at most `r`, each row and
each column has at most `(2 * (Fintype.card α + 1)) ^ r` relevant off-diagonal entries.
The resulting bound depends on the alphabet and contact radius, independently of
the lengths of the words.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace WordRecord

/-- A symmetric set of allowed transitions controls a weighted matrix-element sum
by the mean number of neighbours times the maximum charge per transition. -/
theorem contact_le_of_neighbors {X N : Type*} [Fintype X] [Fintype N] [DecidableEq N]
    (ψ : X → EuclideanSpace ℂ N) (A : Matrix N N ℂ) (d : X → X → ℝ)
    (S : X → Finset X) (hs : ∀ x y, y ∈ S x → x ∈ S y)
    {C : ℝ} (hC : 0 ≤ C) (hd : ∀ x y, y ∈ S x → d x y ≤ C)
    (hz : ∀ x y, y ∉ S x → |(⟪ψ x, toEuclideanLin A (ψ y)⟫_ℂ).re| * d x y = 0) :
    ∑ x, ∑ y, |(⟪ψ x, toEuclideanLin A (ψ y)⟫_ℂ).re| * d x y ≤
      ‖A‖ * C * ∑ x, ((S x).card : ℝ) * ‖ψ x‖ ^ 2 := by
  classical
  let P (x y : X) := if y ∈ S x then ‖ψ x‖ ^ 2 else 0
  have hterm (x y) : |(⟪ψ x, toEuclideanLin A (ψ y)⟫_ℂ).re| * d x y ≤
      ‖A‖ * C / 2 * (P x y + P y x) := by
    by_cases h : y ∈ S x
    · simp only [P, ite_eq_left h, ite_eq_left (hs x y h)]
      refine (mul_le_mul_of_nonneg_left (hd x y h) (abs_nonneg _)).trans ?_
      calc
        _ ≤ ‖ψ x‖ * (‖A‖ * ‖ψ y‖) * C := by
          refine mul_le_mul_of_nonneg_right ?_ hC
          exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le _ _) (norm_nonneg _)))
        _ = ‖A‖ * C / 2 * (2 * ‖ψ x‖ * ‖ψ y‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (two_mul_le_add_sq _ _) (by positivity)
    · simp [hz x y h, P, h, mt (hs y x) h]
  refine (sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hterm x y).trans_eq ?_
  simp only [← mul_sum, sum_add_distrib]
  rw [sum_comm (f := fun x y ↦ P y x)]
  simp only [P, sum_ite_mem, sum_const, nsmul_eq_mul, univ_inter]
  ring

/-- An operator that changes one record by at most `r` end edits has bounded weighted
matrix elements between its sectors. This uses only the norm and the vanishing of the
real part beyond distance `r`. -/
theorem contact_le {α X N : Type*} [Fintype α] [Fintype X] [Fintype N] [DecidableEq N]
    (w : X → List α) (hw : Function.Injective w) (ψ : X → EuclideanSpace ℂ N)
    (hs : ∑ x, ‖ψ x‖ ^ 2 = 1) (A : Matrix N N ℂ) (r : ℕ)
    (hm : ∀ x y, r < dist (w x) (w y) → (⟪ψ x, toEuclideanLin A (ψ y)⟫_ℂ).re = 0) :
    ∑ x, ∑ y, |(⟪ψ x, toEuclideanLin A (ψ y)⟫_ℂ).re| * (dist (w x) (w y) : ℝ) ≤
      ‖A‖ * r * (2 * (Fintype.card α + 1 : ℝ)) ^ r := by
  classical
  let S (x : X) := univ.filter fun y ↦ w y ≠ w x ∧ dist (w x) (w y) ≤ r
  let D := 2 * (Fintype.card α + 1 : ℝ)
  have hc (x) : ((S x).card : ℝ) ≤ D ^ r := by
    have hc' : (S x).card ≤ (2 * (Fintype.card α + 1)) ^ r := by
      rw [← card_image_of_injective _ hw]
      apply card_ball_le (w x)
      · intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp hy).2.2
      · intro _ hx
        obtain ⟨y, hy, h⟩ := mem_image.mp hx
        exact (mem_filter.mp hy).2.1 h
    unfold D
    exact_mod_cast hc'
  refine (contact_le_of_neighbors ψ A (fun x y ↦ dist (w x) (w y)) S ?_ (Nat.cast_nonneg r)
    ?_ ?_).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · intro x y h
    obtain ⟨hne, hr⟩ := (mem_filter.mp h).2
    exact mem_filter.mpr ⟨mem_univ _, Ne.symm hne, by rwa [dist_comm]⟩
  · intro x y h
    exact_mod_cast (mem_filter.mp h).2.2
  · intro x y h
    by_cases he : w y = w x
    · simp [he]
    have hr : r < dist (w x) (w y) :=
      lt_of_not_ge fun hr ↦ h (mem_filter.mpr ⟨mem_univ _, he, hr⟩)
    simp [hm x y hr]
  · calc
      _ ≤ ∑ x, D ^ r * ‖ψ x‖ ^ 2 := sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _)
      _ = _ := by rw [← mul_sum, hs, mul_one]

end WordRecord
