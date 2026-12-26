/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of a finite rectangular Hankel matrix

A nonzero linear recurrence on all windows of a finite sequence bounds the
rank of its rectangular Hankel matrix. A minor at the first nonzero
coefficient handles recurrences with vanishing leading or trailing terms.
-/

public section

namespace TNLean.FiniteHankel

open scoped BigOperators

variable {K : Type*} [Field K]

/-- Rectangular Hankel matrix of a scalar sequence on a finite index range. -/
@[expose] def weightHankel (a b : ℕ) (s : ℕ → K) : Matrix (Fin (a + 1)) (Fin (b + 1)) K :=
  fun i j ↦ s (i.val + j.val)

/-- Index of a coefficient in a shifted finite window. -/
def shiftIndex {n k : ℕ} (i : Fin (n + 1)) (d : Fin (k + 1)) :
    Fin (n + k + 1) :=
  ⟨i.val + d.val, by have := i.isLt; have := d.isLt; omega⟩

/-- Finite translates of a window of recurrence coefficients. -/
def contractionMatrix (n : ℕ) {k : ℕ} (p : Fin (k + 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + k + 1)) K :=
  fun i j ↦ ∑ d, if j = shiftIndex i d then p d else 0

/-- The shifts of any nonzero finite coefficient vector have full row rank. -/
theorem rank_contractionMatrix (n : ℕ) {k : ℕ} (p : Fin (k + 1) → K)
    (hp : ∃ d, p d ≠ 0) : (contractionMatrix n p).rank = n + 1 := by
  classical
  let support := Finset.univ.filter fun d ↦ p d ≠ 0
  have hs : support.Nonempty := by
    obtain ⟨d, hd⟩ := hp
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  let d₀ := support.min' hs
  have hd₀ : p d₀ ≠ 0 := (Finset.mem_filter.mp (support.min'_mem hs)).2
  let minor := (contractionMatrix n p).submatrix id (fun i ↦ shiftIndex i d₀)
  have htri : minor.IsUpperTriangular := by
    intro i j hji
    change (∑ d, if shiftIndex j d₀ = shiftIndex i d then p d else 0) = 0
    apply Finset.sum_eq_zero
    intro d _
    split_ifs with h
    · by_contra hn
      have hmin : d₀ ≤ d := Finset.min'_le support d (by simp [support, hn])
      have he := congrArg Fin.val h
      change j.val + d₀.val = i.val + d.val at he
      change j.val < i.val at hji
      change d₀.val ≤ d.val at hmin
      omega
    · rfl
  have hdiag (i : Fin (n + 1)) : minor i i = p d₀ := by
    change (∑ d, if shiftIndex i d₀ = shiftIndex i d then p d else 0) = p d₀
    have hinj (d : Fin (k + 1)) : shiftIndex i d₀ = shiftIndex i d ↔ d₀ = d := by
      simp only [shiftIndex, Fin.mk.injEq, Nat.add_left_cancel_iff, Fin.val_inj]
    simp [hinj]
  have hdet : minor.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hdiag i).symm ▸ hd₀
  apply le_antisymm
  · simpa using (contractionMatrix n p).rank_le_card_height
  · have hminor := (contractionMatrix n p).rank_submatrix_le_of_finite_width id
      (fun i ↦ shiftIndex i d₀)
    change minor.rank ≤ _ at hminor
    simpa [Matrix.rank_of_det_ne_zero hdet] using hminor

/-- A contraction on every permitted window bounds the rectangular Hankel rank
by its order, including for nonmonic and endpoint-supported coefficient vectors. -/
theorem rank_weightHankel_le_of_contraction {a b k : ℕ}
    (s : ℕ → K) (p : Fin (k + 1) → K) (hp : ∃ d, p d ≠ 0)
    (h : ∀ t, t + k ≤ a + b → ∑ d, p d * s (t + d.val) = 0) :
    (weightHankel a b s).rank ≤ k := by
  classical
  by_cases ha : a < k
  · have hh := (weightHankel a b s).rank_le_card_height
    simp only [Fintype.card_fin] at hh
    omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt ha)
  have hz : contractionMatrix n p * weightHankel (n + k) b s = 0 := by
    ext i j
    simp only [Matrix.mul_apply, contractionMatrix, weightHankel, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Matrix.zero_apply]
    have hsum (d : Fin (k + 1)) :
        ∑ x, (if x = shiftIndex i d then p d else 0) * s (x.val + j.val) =
          p d * s ((i.val + j.val) + d.val) := by
      rw [Finset.sum_eq_single (shiftIndex i d)]
      · simp [shiftIndex, Nat.add_right_comm]
      · intro x _ hne
        simp [hne]
      · simp
    simp_rw [hsum]
    exact
      h (i.val + j.val) (by have := i.isLt; have := j.isLt; omega)
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  rw [rank_contractionMatrix n p hp, Fintype.card_fin] at hr
  omega

end TNLean.FiniteHankel
