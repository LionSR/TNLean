/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CosineGrid

/-!
# Sorting every shifted cosine grid

Starting at a point nearest angle zero, alternate sides of the origin.
The sorted angles interlace the Dirichlet grid, including exact ties.
The partial sums telescope, giving the energy of a filled band without
any minimization over subsets.
-/

@[expose] public section

noncomputable section

namespace Real

variable {N : ℕ}

/-- Angular distance of the `j`-th closest point in a shifted grid
with total unsigned residual phase `a ∈ [0,π]`. Indexing starts at zero. -/
def cosGridAngle (a : ℝ) (N j : ℕ) : ℝ :=
  j * (π / N) + (if j % 2 = 0 then a / N else π / N - a / N)

/-- Each ordered angle lies in its own closed Dirichlet interval. -/
theorem cosGridAngle_mem {a : ℝ} (ha : a ∈ Set.Icc 0 π) (N j : ℕ) :
    cosGridAngle a N j ∈ Set.Icc (j * (π / N)) ((j + 1 : ℝ) * (π / N)) := by
  have hi := div_le_div_of_nonneg_right ha.2 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have h₀ := div_nonneg ha.1 (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  rw [cosGridAngle, Set.mem_Icc]
  split <;> constructor <;> linarith

/-- The grid is sorted by nondecreasing distance. Equalities at either
endpoint do not require a separate tie-breaking convention. -/
theorem monotone_cosGridAngle {a : ℝ} (ha : a ∈ Set.Icc 0 π) (N : ℕ) :
    Monotone (cosGridAngle a N) := by
  apply monotone_nat_of_le_succ
  intro j
  refine (cosGridAngle_mem ha N j).2.trans ?_
  simpa only [Nat.cast_succ] using (cosGridAngle_mem ha N (j + 1)).1

private def zigzag (j : ℕ) : ℤ :=
  if j % 2 = 0 then ↑(j / 2) else -↑((j + 1) / 2)

private theorem zigzag_injective {i j : Fin N} (h : (N : ℤ) ∣ zigzag i.val - zigzag j.val) :
    i = j := by
  have hb : (zigzag i.val - zigzag j.val).natAbs < (N : ℤ).natAbs := by
    unfold zigzag
    split <;> split <;> omega
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h hb
  unfold zigzag at he
  split at he <;> split at he <;> omega

private theorem cos_zigzag (a : ℝ) (N j : ℕ) :
    cos ((2 * π * zigzag j + a) / N) = cos (cosGridAngle a N j) := by
  unfold zigzag cosGridAngle
  split
  · next h =>
    have he : (j : ℝ) = 2 * ((j / 2 : ℕ) : ℝ) := by exact_mod_cast (show j = 2 * (j / 2) by omega)
    rw [Int.cast_natCast, he]
    congr 1
    ring
  · next h =>
    have he : (j : ℝ) = 2 * (((j + 1) / 2 : ℕ) : ℝ) - 1 := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast (show j + 1 = 2 * ((j + 1) / 2) by omega)
    rw [Int.cast_neg, Int.cast_natCast, he]
    conv_lhs => rw [← cos_neg]
    congr 1
    ring

private theorem grid_index (hN : 0 < N) (s k : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ e : Equiv.Perm (Fin N), ∀ (j : Fin N) (θ : ℝ),
      cos (2 * π * (e j).val / N + θ) =
        cos (2 * π * ((s * zigzag j.val + k : ℤ) : ℝ) / N + θ) := by
  let : NeZero N := ⟨hN.ne'⟩
  let u (j : Fin N) := s * zigzag j.val + k
  let e (j : Fin N) : Fin N := ⟨(u j : ZMod N).val, ZMod.val_lt _⟩
  have he (j : Fin N) : ((e j).val : ZMod N) = u j := ZMod.natCast_zmod_val _
  have hi : Function.Injective e := by
    intro i j h
    have heq : (↑(u i) : ZMod N) = u j := by rw [← he, ← he, h]
    have hsub : (N : ℤ) ∣ u i - u j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, heq, sub_self])
    apply zigzag_injective
    unfold u at hsub
    rcases hs with rfl | rfl
    · simpa using hsub
    · rw [show zigzag i.val - zigzag j.val = -((-1 * zigzag i.val + k) -
        (-1 * zigzag j.val + k)) by ring]
      exact dvd_neg.mpr hsub
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp hi),
    fun j ↦ cos_grid_eq_of_cast_eq hN (he j)⟩

/-- Exact sorted spectrum of a shifted grid, simultaneously at all
labels. The sign of the total phase is immaterial. -/
theorem exists_equiv_cos_grid (hN : 0 < N) {θ a : ℝ}
    (h : ((a - N * θ : ℝ) : Angle) = 0 ∨ ((-a - N * θ : ℝ) : Angle) = 0) :
    ∃ e : Equiv.Perm (Fin N), ∀ j : Fin N,
      cos (2 * π * (e j).val / N + θ) = cos (cosGridAngle a N j.val) := by
  obtain ⟨s, hs, hθ⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      (((s : ℝ) * a - N * θ : ℝ) : Angle) = 0 := by
    rcases h with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
  obtain ⟨k, hk⟩ := Angle.coe_eq_zero_iff.mp hθ
  rw [zsmul_eq_mul] at hk
  obtain ⟨e, he⟩ := grid_index hN s k hs
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine ⟨e, fun j ↦ ?_⟩
  rw [he, ← cos_zigzag, show 2 * π * ((s * zigzag j.val + k : ℤ) : ℝ) / N + θ =
      s * ((2 * π * zigzag j.val + a) / N) by
        push_cast
        field_simp
        linarith only [hk]]
  rcases hs with rfl | rfl <;> simp

/-- Up to the last label the sorted angles are in the principal half-circle. -/
theorem cosGridAngle_mem_zero_pi {a : ℝ} (ha : a ∈ Set.Icc 0 π) {j : ℕ} (hj : j < N) :
    cosGridAngle a N j ∈ Set.Icc 0 π := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨hl, hu⟩ := cosGridAngle_mem ha N j
  refine ⟨le_trans (by positivity) hl, hu.trans ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ hn, mul_comm π]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show j + 1 ≤ N from hj)) pi_pos.le

private theorem cos_grid_step (h x y : ℝ) :
    sin h * cos (y + x) =
      sin (y + h) * cos x - sin y * cos (h - x) := by
  rw [cos_add, sin_add, cos_sub]
  ring

/-- Exact partial sums of the largest cosines. The endpoint correction
depends on the parity of the occupied number `k`. -/
theorem sum_cosGridAngle (a : ℝ) (hN : 2 ≤ N) (k : ℕ) :
    ∑ j ∈ Finset.range k, cos (cosGridAngle a N j) =
      sin (k * (π / N)) * cos ((if k % 2 = 0 then π - a else a) / N) / sin (π / N) := by
  let G (j : ℕ) := sin (j * (π / N)) * cos ((if j % 2 = 0 then π - a else a) / N)
  have step (j : ℕ) : sin (π / N) * cos (cosGridAngle a N j) = G (j + 1) - G j := by
    unfold G cosGridAngle
    rw [Nat.cast_succ, add_mul, one_mul]
    by_cases h : j % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (by omega : ¬(j + 1) % 2 = 0), ite_eq_left h, sub_div]
      exact cos_grid_step _ _ _
    · rw [ite_eq_right h, ite_eq_left (by omega : (j + 1) % 2 = 0), ite_eq_right h, sub_div,
        cos_grid_step, sub_sub_cancel]
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hs := sin_pos_of_pos_of_lt_pi (by positivity : 0 < π / (N : ℝ))
    (div_lt_self pi_pos hn)
  rw [eq_div_iff hs.ne', mul_comm, Finset.mul_sum]
  simp_rw [step]
  rw [Finset.sum_range_sub, show G 0 = 0 by simp [G], sub_zero]

end Real
