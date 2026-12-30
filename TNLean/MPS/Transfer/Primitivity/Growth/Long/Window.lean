/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.EvaluationRule

/-!
# The scalar constraints at the first return

At each position `i`, the pair `(t i, x i)` records a nonzero letter
functional in a fixed basis. Call a position active if `x i ≠ 0`.
Two active positions have to be separated by at least the first
return distance. On the other hand every interval one longer than
that distance has to contain an active position.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Long

variable {F : Type*} [Field F] {i j k m n : ℕ} {t x : ℕ → F}

variable {D : ℕ} {c : F} {b : ℕ → F}

/-- The one- and two-insertion identities on the sites `0, …, D`. -/
structure Window (t x : ℕ → F) (D m : ℕ) (c : F) (b : ℕ → F) : Prop where
  two : 2 ≤ m
  length : 4 * m ≤ D
  reference : c ≠ 0
  live : ∀ i ≤ D, x i = 0 → t i ≠ 0
  short : ∀ i j, 0 < j → j < m → i + j ≤ D → ends t x i j = 0
  relation : ∀ i, i + m ≤ D → ends t x i m =
    c * segment t i (m + 1) + ∑ j ∈ Finset.range (m + 1), b j * single t x i m j

namespace Window

variable (w : Window t x D m c b)
include w

/-- Any two distinct active positions are separated by at least `m`. -/
theorem separated (hi : x i ≠ 0) (hj : x j ≠ 0) (h : i < j) (hd : j ≤ D) : i + m ≤ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_contra! hm
    have hseg : segment t (i + 1) (j - i - 1) ≠ 0 := by
      refine segment_ne_zero.mpr fun k hk hk' ↦ w.live k (by omega) ?_
      by_contra hn
      have := ih k (by omega) hn (by omega) (by omega)
      omega
    have hz := w.short i (j - i) (by omega) (by omega) (by omega)
    rw [ends, Nat.add_sub_of_le h.le] at hz
    exact mul_ne_zero (mul_ne_zero hj hseg) hi hz

/-- The reference coefficient rules out a gap of `m + 1` inactive positions. -/
theorem active (hd : i + m ≤ D) : ∃ j, i ≤ j ∧ j ≤ i + m ∧ x j ≠ 0 := by
  by_contra! hc
  have hseg : segment t i (m + 1) ≠ 0 := by
    refine segment_ne_zero.mpr fun j hj hj' ↦ w.live j (by omega) (hc _ hj (by omega))
  have h := w.relation i hd
  have hz (j : ℕ) (hj : j ∈ Finset.range (m + 1)) : b j * single t x i m j = 0 := by
    have := Finset.mem_range.mp hj
    rw [single, hc _ (by omega) (by omega), mul_zero, zero_mul, mul_zero]
  rw [Finset.sum_eq_zero hz, add_zero, ends, hc i le_rfl (by omega), mul_zero] at h
  exact mul_ne_zero w.reference hseg h.symm

/-- At an interior active site the window contains no other active site.
After cancellation its equation has just two terms. -/
theorem interior (hj : 0 < j) (hj' : j < m) (hd : i + m ≤ D) (hx : x (i + j) ≠ 0) :
    c * t (i + j) + b j * x (i + j) = 0 := by
  have off (k : ℕ) (hk : i ≤ k) (hk' : k ≤ i + m) (hne : k ≠ i + j) : x k = 0 := by
    by_contra hn
    rcases hne.lt_or_gt with hl | hl
    · have := w.separated hn hx hl (by omega)
      omega
    have := w.separated hx hn hl (by omega)
    omega
  have h₁ : segment t (i + j + 1) (m - j) ≠ 0 := by
    refine segment_ne_zero.mpr fun k hk hk' ↦ w.live k (by omega) (off k ?_ ?_ ?_) <;> omega
  have h₂ : segment t i j ≠ 0 := by
    refine segment_ne_zero.mpr fun k hk hk' ↦ w.live k (by omega) (off k ?_ ?_ ?_) <;> omega
  have h := w.relation i hd
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)), ends,
    off i le_rfl (by omega) (by omega), mul_zero, single, segment_split hj'.le] at h
  · apply mul_left_cancel₀ h₁
    apply mul_right_cancel₀ h₂
    rw [mul_zero, zero_mul]
    linear_combination -h
  · intro k hk hne
    have := Finset.mem_range.mp hk
    rw [single, off (i + k) (by omega) (by omega) (by omega), mul_zero, zero_mul, mul_zero]

/-- A central active site can be placed at any interior offset, so
all the coefficients at interior offsets are equal. -/
theorem common (hj : 0 < j) (hj' : j < m) : b j = b 1 := by
  have := w.two
  have := w.length
  obtain ⟨k, hk, hk', hx⟩ := w.active (i := m) (by omega)
  have h (l : ℕ) (hl : 0 < l) (hl' : l < m) : c * t k + b l * x k = 0 := by
    have hs : k - l + l = k := by omega
    simpa only [hs] using w.interior (i := k - l) hl hl' (by omega) (by rwa [hs])
  exact mul_right_cancel₀ hx (add_left_cancel ((h j hj hj').trans (h 1 (by omega)
    (by omega)).symm))

/-- Every interior functional kills either the insertion or the same
linear combination of the reference letter and the insertion. -/
theorem alternatives (hi : 0 < i) (hi' : i < D) :
    x i = 0 ∨ c * t i + b 1 * x i = 0 := by
  by_cases hx : x i = 0
  · exact Or.inl hx
  right
  have := w.two
  have := w.length
  let j := min i (m - 1)
  have hj : 0 < j := by unfold j; omega
  have hj' : j < m := by unfold j; omega
  have hs : i - j + j = i := by unfold j; omega
  have hd : i - j + m ≤ D := by unfold j; omega
  simpa only [hs, w.common hj hj'] using w.interior (i := i - j) hj hj' hd (by rwa [hs])

/-- A slope avoiding two exceptional values gives a nonzero scalar
product on the entire open interval. -/
theorem avoid {r : F} (hr : r ≠ 0) (hb : c + b 1 * r ≠ 0) :
    segment (fun i ↦ x i - r * t i) 1 (D - 1) ≠ 0 := by
  refine segment_ne_zero.mpr fun i hi hi' ↦ ?_
  have hd : i < D := by omega
  change x i - r * t i ≠ 0
  intro he
  have h := sub_eq_zero.mp he
  have ht : t i ≠ 0 := fun hz ↦ w.live i hd.le (by rw [h, hz, mul_zero]) hz
  rcases w.alternatives hi hd with hx | hx
  · exact mul_ne_zero hr ht (h.symm.trans hx)
  apply mul_ne_zero hb ht
  rw [h] at hx
  linear_combination hx

end Window

end MPSTensor.WordGrowth.Long
