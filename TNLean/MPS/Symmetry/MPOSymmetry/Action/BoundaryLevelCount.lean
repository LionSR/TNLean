/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Resolving many low levels using independent boundary choices

At either end of a strip the boundary can join or separate each of a
family of pairs of contacts. If a change is visible at the facing pair
and its influence elsewhere has a smaller total, well separated strings
give small overlaps. The Gram bound then counts energy levels without
assuming linear independence of the boundary states.

The rows of the matrix below are the normalized states after evolution
through half the strip, in the energy eigenbasis. A diagonal comparison
at a shorter time bounds their exponential energy moments.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate

namespace MPOTensor

namespace BoundaryLevelCount

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem sum_entries_sq (V : Matrix I J ℂ) :
    ∑ i, ∑ j, ‖V i j‖ ^ 2 = (V * Vᴴ).trace.re := by
  simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

private theorem sum_gram_sq (V : Matrix I J ℂ) :
    ∑ i, ∑ j, ‖(V * Vᴴ) i j‖ ^ 2 = ∑ i, ∑ j, ‖(Vᴴ * V) i j‖ ^ 2 := by
  rw [sum_entries_sq, sum_entries_sq, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc V Vᴴ, Matrix.trace_mul_comm V,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

/-- Squared total weight in any chosen set of levels is bounded by their
number times the sum of squared overlaps. -/
theorem low_weight_sq (V : Matrix I J ℂ) (s : Finset J) :
    (∑ i, ∑ j ∈ s, ‖V i j‖ ^ 2) ^ 2 ≤
      (s.card : ℝ) * ∑ i, ∑ j, ‖(V * Vᴴ) i j‖ ^ 2 := by
  rw [Finset.sum_comm, sum_gram_sq]
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ : J ↦ (1 : ℝ))
    (fun j ↦ ∑ i, ‖V i j‖ ^ 2)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  refine cs.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun _ _ _ ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _)))
  refine sum_le_sum fun j _ ↦ ?_
  apply le_trans _ (single_le_sum (f := fun i ↦ ‖(Vᴴ * V) j i‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ j))
  have hd : (Vᴴ * V) j j = ((∑ i, ‖V i j‖ ^ 2 : ℝ) : ℂ) := by
    simp [Matrix.mul_apply, mul_comm _ (V _ j), Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hd, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- A bound on an exponential moment at positive time ensures that at
least half of each row's weight lies at energies at most `h`. -/
theorem low_weight (v : J → ℂ) (E : J → ℝ) {t h : ℝ} (ht : 0 ≤ t)
    (unit : ∑ j, ‖v j‖ ^ 2 = 1)
    (moment : 2 * (∑ j, Real.exp (t * E j) * ‖v j‖ ^ 2) ≤ Real.exp (t * h)) :
    1 / 2 ≤ ∑ j ∈ univ.filter (fun j ↦ E j ≤ h), ‖v j‖ ^ 2 := by
  have drop : Real.exp (t * h) *
      (∑ j ∈ univ.filter (fun j ↦ ¬ E j ≤ h), ‖v j‖ ^ 2) ≤
      ∑ j, Real.exp (t * E j) * ‖v j‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine le_trans (sum_le_sum fun j hj ↦ ?_)
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ ↦
        mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_of_not_ge (mem_filter.mp hj).2) ht)) (sq_nonneg _)
  have large : (∑ j ∈ univ.filter (fun j ↦ ¬ E j ≤ h), ‖v j‖ ^ 2) ≤ 1 / 2 := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos (t * h))).mp
    linarith only [drop, moment]
  have split := sum_filter_add_sum_filter_not univ (fun j ↦ E j ≤ h) (fun j ↦ ‖v j‖ ^ 2)
  linarith only [large, split, unit]

variable {B : Type*} [Fintype B]

/-- A separate cost for every changed contact. -/
def overlapWeight (r : ℝ) (u v : B → Bool) : ℝ :=
  ∏ i, if u i = v i then 1 else r

theorem sum_overlapWeight [DecidableEq B] (r : ℝ) (u : B → Bool) :
    ∑ v, overlapWeight r u v = (1 + r) ^ Fintype.card B := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  unfold overlapWeight
  rw [← Fintype.prod_sum (fun i (x : Bool) ↦ if u i = x then (1 : ℝ) else r)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases h : u i <;> simp [add_comm]

/-- Exponentially many levels from tests indexed by binary boundary
conditions. Each test keeps half its mass below the cutoff. A change
in any one of the contacts suppresses the squared overlap by `r`. -/
theorem count_levels (V : Matrix (B → Bool) J ℂ) (E : J → ℝ)
    {t h C r : ℝ} (ht : 0 ≤ t)
    (unit : ∀ u, ∑ j, ‖V u j‖ ^ 2 = 1)
    (moment : ∀ u, 2 * (∑ j, Real.exp (t * E j) * ‖V u j‖ ^ 2) ≤ Real.exp (t * h))
    (overlap : ∀ u v, ‖(V * Vᴴ) u v‖ ^ 2 ≤ C * overlapWeight r u v) :
    (2 : ℝ) ^ Fintype.card B ≤ 4 * (univ.filter (fun j ↦ E j ≤ h)).card *
      C * (1 + r) ^ Fintype.card B := by
  classical
  let s := univ.filter (fun j ↦ E j ≤ h)
  let m := Fintype.card B
  have card : (Fintype.card (B → Bool) : ℝ) = 2 ^ m := by
    simp [m]
  have a : 2 ^ m / 2 ≤ ∑ u, ∑ j ∈ s, ‖V u j‖ ^ 2 := by
    refine le_trans ?_ (Finset.sum_le_sum fun u _ ↦ low_weight (V u) E ht (unit u) (moment u))
    simp only [sum_const, card_univ, nsmul_eq_mul, card]
    exact le_of_eq (by ring)
  have b : ∑ u, ∑ v, ‖(V * Vᴴ) u v‖ ^ 2 ≤ 2 ^ m * (C * (1 + r) ^ m) := by
    refine le_trans (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ overlap u v) ?_
    simp_rw [← Finset.mul_sum, sum_overlapWeight]
    simp only [sum_const, card_univ, nsmul_eq_mul, card]
    exact le_of_eq (by unfold m; ring)
  have upper := (pow_le_pow_left₀ (by positivity) a 2).trans
    ((low_weight_sq V s).trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)))
  apply (mul_le_mul_iff_right₀ (show 0 < (2 : ℝ) ^ m by positivity)).mp
  change (2 : ℝ) ^ m * 2 ^ m ≤ 2 ^ m * (4 * (s.card : ℝ) * C * (1 + r) ^ m)
  linarith only [upper]

variable [DecidableEq B]

/-- Change one bit at a time. This works for strings which are not
comparable in the coordinate order. -/
private theorem telescope (F : (B → Bool) → ℝ) (u v : B → Bool) (b : B → ℝ)
    (h : ∀ i x, b i ≤ F (Function.update x i (u i)) - F (Function.update x i (v i))) :
    ∑ i, b i ≤ F u - F v := by
  let z (s : Finset B) := fun i ↦ if i ∈ s then u i else v i
  have go (s : Finset B) : ∑ i ∈ s, b i ≤ F (z s) - F v := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : z ∅ = v := by ext i; simp [z]
      simp [h0]
    | @insert i s hi ih =>
      have hu : Function.update (z s) i (u i) = z (insert i s) := by
        ext j
        by_cases hj : j = i <;> simp [hj, z]
      have hv : Function.update (z s) i (v i) = z s := by
        ext j
        by_cases hj : j = i <;> simp [hj, z, hi]
      have hi' := h i (z s)
      rw [hu, hv] at hi'
      rw [sum_insert hi]
      linarith only [hi', ih]
  have hall : z univ = u := by ext i; simp [z]
  simpa only [hall] using go univ

/-- Mixed difference of log matrix elements for changing one upper
and one lower contact. The two changes have specified orientations. -/
def contrast (F : (B → Bool) → (B → Bool) → ℝ) (i j : B)
    (x y : B → Bool) (a b c d : Bool) : ℝ :=
  (F (Function.update x i a) (Function.update y j c) -
    F (Function.update x i b) (Function.update y j c)) -
  (F (Function.update x i a) (Function.update y j d) -
    F (Function.update x i b) (Function.update y j d))

/-- A local change on one end of a strip is more visible at the facing
contact than at all other contacts together. -/
structure DetectsContacts (F : (B → Bool) → (B → Bool) → ℝ) (δ : ℝ) (w : B → B → ℝ) : Prop where
  /-- The diagonal noise bound is nonnegative. One may take it to be zero. -/
  diag : ∀ i, 0 ≤ w i i
  /-- Change both facing contacts in the same direction. -/
  facing : ∀ i x y a b, a ≠ b → δ + ∑ j, w i j ≤ contrast F i i x y a b a b
  /-- Bounds away from the facing contact in either direction. -/
  away : ∀ i j, i ≠ j → ∀ x y a b c d, -w i j ≤ contrast F i j x y a b c d

/-- The four matrix elements in the normalized overlap can be controlled
by changing both strings one contact at a time. -/
theorem DetectsContacts.overlap_le {F : (B → Bool) → (B → Bool) → ℝ}
    {δ : ℝ} {w : B → B → ℝ} (D : DetectsContacts F δ w) (u v : B → Bool) :
    Real.exp (F u v + F v u - F u u - F v v) ≤ overlapWeight (Real.exp (-δ)) u v := by
  let b (i : B) := if u i = v i then (0 : ℝ) else δ
  have row (i : B) (x : B → Bool) : b i ≤
      (F (Function.update x i (u i)) u - F (Function.update x i (v i)) u) -
      (F (Function.update x i (u i)) v - F (Function.update x i (v i)) v) := by
    by_cases hi : u i = v i
    · simp [hi, b]
    let c (j : B) := (if i = j then δ + ∑ l, w i l else 0) - w i j
    have hc : ∑ j, c j = δ := by
      simp [c, Finset.sum_sub_distrib]
    rw [show b i = δ by simp [hi, b], ← hc]
    refine telescope (fun y ↦ F (Function.update x i (u i)) y -
        F (Function.update x i (v i)) y) u v c fun j y ↦ ?_
    change c j ≤ contrast F i j x y (u i) (v i) (u j) (v j)
    by_cases h : i = j
    · subst j
      refine le_trans ?_ (D.facing i x y _ _ hi)
      simpa only [c, ↓reduceIte] using sub_le_self (δ + ∑ l, w i l) (D.diag i)
    · simpa [c, h] using D.away i j h x y (u i) (v i) (u j) (v j)
  have cross := telescope (fun x ↦ F x u - F x v) u v b fun i x ↦ by
    linarith only [row i x]
  have prod : overlapWeight (Real.exp (-δ)) u v = Real.exp (-(∑ i, b i)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : u i = v i <;> simp [h, b]
  rw [prod, Real.exp_le_exp]
  linarith only [cross]

/-- Count the levels using the local contrasts of a reference strip.
The comparison factor `C` allows an endpoint projection. All energies
and overlaps refer to the projected sector. -/
theorem DetectsContacts.count_levels {F : (B → Bool) → (B → Bool) → ℝ}
    {δ : ℝ} {w : B → B → ℝ} (D : DetectsContacts F δ w)
    (V : Matrix (B → Bool) J ℂ) (E : J → ℝ)
    {t h C : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ C)
    (unit : ∀ u, ∑ j, ‖V u j‖ ^ 2 = 1)
    (moment : ∀ u, 2 * (∑ j, Real.exp (t * E j) * ‖V u j‖ ^ 2) ≤ Real.exp (t * h))
    (gram : ∀ u v, ‖(V * Vᴴ) u v‖ ^ 2 ≤
      C * Real.exp (F u v + F v u - F u u - F v v)) :
    (2 : ℝ) ^ Fintype.card B ≤ 4 * (univ.filter (fun j ↦ E j ≤ h)).card *
      C * (1 + Real.exp (-δ)) ^ Fintype.card B :=
  BoundaryLevelCount.count_levels V E ht unit moment fun u v ↦
    (gram u v).trans <| mul_le_mul_of_nonneg_left (D.overlap_le u v) hc

end BoundaryLevelCount

end MPOTensor
