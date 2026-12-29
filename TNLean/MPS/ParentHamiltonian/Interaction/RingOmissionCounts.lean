/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Interaction.RingOmissions
public import TNLean.Algebra.DistanceSum

/-!
# Moments of the number of separating windows

For each pair of sites, count windows covering the first but missing
the second. The coefficient in the second moment counts the total
distance among the starts missing one fixed site.
-/

@[expose] public section

noncomputable section

open Finset Fin.CommRing

namespace ManyBody

variable {N L : ℕ} [NeZero N] {x y a b : Fin N} {i j : Fin (N - L)}

/-- Number of translates that miss both sites. -/
def jointlyMissed (hL : L ≤ N) (x y : Fin N) : ℝ :=
  ((missingStarts hL y ∩ missingStarts hL x).card : ℝ)

/-- Number of translates that see `x` but miss `y`. -/
def separatingCount (hL : L ≤ N) (x y : Fin N) : ℝ :=
  ((missingStarts hL y \ missingStarts hL x).card : ℝ)

/-- Total overlap deficit against windows omitting `y`, for start `a`. -/
def windowDeficit (hL : L ≤ N) (y a : Fin N) : ℝ :=
  ∑ p, jointlyMissed hL (ringWindow hL a p) y

omit [NeZero N] in
theorem jointlyMissed_comm (hL : L ≤ N) (x y : Fin N) :
    jointlyMissed hL x y = jointlyMissed hL y x := by
  rw [jointlyMissed, jointlyMissed, inter_comm]

theorem separatingCount_add (hL : L ≤ N) (x y : Fin N) :
    separatingCount hL x y + jointlyMissed hL x y = (N : ℝ) - L := by
  rw [separatingCount, jointlyMissed, ← Nat.cast_add, card_sdiff_add_card_inter,
    card_missingStarts, Nat.cast_sub hL]

theorem separatingCount_comm (hL : L ≤ N) (x y : Fin N) :
    separatingCount hL x y = separatingCount hL y x := by
  linarith only [separatingCount_add hL x y, separatingCount_add hL y x,
    jointlyMissed_comm hL x y]

omit [NeZero N] in
theorem separatingCount_self (hL : L ≤ N) (x : Fin N) : separatingCount hL x x = 0 := by
  simp [separatingCount]

omit [NeZero N] in
theorem jointlyMissed_nonneg (hL : L ≤ N) (x y : Fin N) :
    0 ≤ jointlyMissed hL x y := Nat.cast_nonneg _

omit [NeZero N] in
theorem separatingCount_nonneg (hL : L ≤ N) (x y : Fin N) :
    0 ≤ separatingCount hL x y := Nat.cast_nonneg _

theorem jointlyMissed_le (hL : L ≤ N) (x y : Fin N) :
    jointlyMissed hL x y ≤ (N : ℝ) - L := by
  rw [← separatingCount_add hL x y]
  exact le_add_of_nonneg_left (separatingCount_nonneg _ _ _)

omit [NeZero N] in
theorem mem_separatingStarts (hL : L ≤ N) :
    a ∈ missingStarts hL y \ missingStarts hL x ↔
      x ∈ windowSites hL a ∧ y ∉ windowSites hL a := by
  simp [mem_missingStarts, and_comm]

omit [NeZero N] in
/-- Count all pairs of a window avoiding `y` and a site inside it
by their inside site. -/
theorem sum_missingStarts (hL : L ≤ N) (y : Fin N) (f : Fin N → ℝ) :
    ∑ a ∈ missingStarts hL y, ∑ p, f (ringWindow hL a p) =
      ∑ x, separatingCount hL x y * f x := by
  have he (a : Fin N) : ∑ p, f (ringWindow hL a p) =
      ∑ x, if x ∈ windowSites hL a then f x else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, windowSites, sum_map]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  have hs : {a ∈ missingStarts hL y | x ∈ windowSites hL a} =
      missingStarts hL y \ missingStarts hL x := by
    ext
    simp [mem_missingStarts]
  rw [← sum_filter, hs, sum_const, nsmul_eq_mul, separatingCount]

theorem sum_separatingCount (hL : L ≤ N) (y : Fin N) :
    ∑ x, separatingCount hL x y = ((N : ℝ) - L) * L := by
  simpa [card_missingStarts, Nat.cast_sub hL] using
    (sum_missingStarts hL y (fun _ ↦ 1)).symm

theorem sum_jointlyMissed (hL : L ≤ N) (y : Fin N) :
    ∑ x, jointlyMissed hL x y = ((N : ℝ) - L) ^ 2 := by
  have h := sum_congr (s₁ := univ) rfl fun x _ ↦ separatingCount_add hL x y
  rw [sum_add_distrib, sum_separatingCount, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  linarith only [h]

/-- Mean over one of the two window offsets of the total distance
to the others. The input is the number of omitted sites. -/
def meanDeficit (d : ℝ) : ℝ := (d ^ 2 - 1) / 3

omit [NeZero N] in
theorem windowDeficit_nonneg (hL : L ≤ N) (y a : Fin N) :
    0 ≤ windowDeficit hL y a := sum_nonneg fun _ _ ↦ jointlyMissed_nonneg _ _ _

theorem windowDeficit_le (hL : L ≤ N) (y a : Fin N) :
    windowDeficit hL y a ≤ ((N : ℝ) - L) ^ 2 := by
  rw [← sum_jointlyMissed hL y, ← Finset.sum_add_sum_compl (windowSites hL a),
    windowSites, sum_map]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ jointlyMissed_nonneg _ _ _)

omit [NeZero N] in
theorem windowDeficit_eq_sum (hL : L ≤ N) (y a : Fin N) :
    windowDeficit hL y a =
      ∑ b ∈ missingStarts hL y, ((windowSites hL a \ windowSites hL b).card : ℝ) := by
  have h (x : Fin N) : jointlyMissed hL x y =
      ∑ b ∈ missingStarts hL y, if x ∉ windowSites hL b then (1 : ℝ) else 0 := by
    have he : {b ∈ missingStarts hL y | x ∉ windowSites hL b} =
        missingStarts hL y ∩ missingStarts hL x := by
      ext
      simp [mem_missingStarts]
    rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one, jointlyMissed]
  have he : windowDeficit hL y a = ∑ x ∈ windowSites hL a, jointlyMissed hL x y := by
    rw [windowSites, sum_map, windowDeficit]
  rw [he]
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext
  simp

/-- A window missing the pinned particle has deficit at most
`d(d−1)/2`. -/
theorem windowDeficit_le_of_missing (hL : L ≤ N) (hn : N ≤ 2 * L)
    (ha : a ∈ missingStarts hL y) :
    2 * windowDeficit hL y a ≤ ((N : ℝ) - L) * ((N : ℝ) - L - 1) := by
  rw [← map_missingStart hL] at ha
  obtain ⟨i, _, rfl⟩ := mem_map.mp ha
  simp_rw [windowDeficit_eq_sum, ← map_missingStart hL y, sum_map, card_windowSites_sdiff hL hn]
  simpa only [Nat.cast_sub hL] using Fin.sum_distance_le (N - L) i

/-- Integrated window deficit, valid whenever each window covers
at least half the ring. -/
theorem sum_windowDeficit (hL : L ≤ N) (hn : N ≤ 2 * L) (y : Fin N) :
    ∑ a ∈ missingStarts hL y, windowDeficit hL y a =
      ((N : ℝ) - L) * meanDeficit ((N : ℝ) - L) := by
  simp_rw [windowDeficit_eq_sum, ← map_missingStart hL y, sum_map, card_windowSites_sdiff hL hn]
  rw [Fin.sum_distance, Nat.cast_sub hL, meanDeficit, mul_div_assoc]

/-- Removing the translates missing both sites costs at most a
sixth of the squared omitted range per removed translate, beyond the
mean deficit. -/
theorem sum_windowDeficit_sdiff_ge (hL : L < N) (hn : N ≤ 2 * L) (x y : Fin N) :
    let d := (N : ℝ) - L
    separatingCount hL.le x y * meanDeficit d - jointlyMissed hL.le x y * (d ^ 2 / 6) ≤
      ∑ a ∈ missingStarts hL.le y \ missingStarts hL.le x, windowDeficit hL.le y a := by
  intro d
  have hd : 1 ≤ d := by
    unfold d
    rw [← Nat.cast_sub hL.le]
    exact_mod_cast (show 1 ≤ N - L by omega)
  have he := sum_windowDeficit hL.le hn y
  rw [← sum_inter_add_sum_sdiff _ (missingStarts hL.le x)] at he
  have hu : ∑ a ∈ missingStarts hL.le y ∩ missingStarts hL.le x, windowDeficit hL.le y a ≤
      jointlyMissed hL.le x y * (meanDeficit d + d ^ 2 / 6) := by
    rw [jointlyMissed, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun a ha ↦ ?_
    have h := windowDeficit_le_of_missing hL.le hn (mem_inter.mp ha).1
    unfold meanDeficit
    unfold d at *
    linarith only [h, hd]
  unfold d at *
  linarith only [he, hu, congrArg (fun t ↦ t * meanDeficit ((N : ℝ) - L))
    (separatingCount_add hL.le x y)]

/-- Second moment of the pair amplitude, in the normalization for
ordered pairs with the second site fixed. -/
theorem sum_sq_separatingCount (hL : L ≤ N) (hn : N ≤ 2 * L) (y : Fin N) :
    let d := (N : ℝ) - L
    ∑ x, separatingCount hL x y ^ 2 = d * (d * L - meanDeficit d) := by
  intro d
  have h := (sum_missingStarts hL y (fun x ↦ jointlyMissed hL x y)).symm.trans
    (sum_windowDeficit hL hn y)
  have he (x) : separatingCount hL x y ^ 2 =
      separatingCount hL x y * d - separatingCount hL x y * jointlyMissed hL x y := by
    unfold d
    rw [← separatingCount_add hL x y]
    ring
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_mul, sum_separatingCount, h]
  unfold d
  ring

end ManyBody
