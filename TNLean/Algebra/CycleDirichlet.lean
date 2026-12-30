/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Real.CycleLaplacianFourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The first Fourier mode on cyclic intervals

The first character of a ring of size `N ≥ 2` has mean zero and unit modulus.
Its nearest-neighbor squared difference is twice the normalized Laplacian
gap. On any subset of an interval of length `L` the sum of squared differences
is at most the normalized gap times `L²(L² − 1)/3`. This estimate is exact
for nearest neighbors. The two-sided bounds on the gap give explicit
inverse-square scaling.

These are project estimates for variational arguments on finite rings.
-/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Real Topology

namespace Real

/-- Uniform fourth-order remainder for the quadratic approximation to a
cosine dispersion. The momentum parameter can vary with the volume. -/
theorem one_sub_cos_scaled_error (x : ℝ) {n : ℝ} (hn : 0 < n) :
    0 ≤ x ^ 2 / 2 - n ^ 2 * (1 - cos (x / n)) ∧
    x ^ 2 / 2 - n ^ 2 * (1 - cos (x / n)) ≤ (x ^ 2 / n) ^ 2 / 24 := by
  have h (u : ℝ) : u ^ 2 / 2 - (1 - cos u) ≤ u ^ 4 / 24 := by
    let y := |u| / 2
    have hy : 0 ≤ y := by unfold y; positivity
    have hb : 2 * y ^ 2 - 2 * sin y ^ 2 ≤ (2 * y) ^ 4 / 24 := by
      nlinarith only [mul_le_mul_of_nonneg_left (sin_ge_sub_cube hy) hy,
        sq_nonneg (y - sin y)]
    rw [show 2 * y = |u| by unfold y; ring, Even.pow_abs (by decide : Even 4)] at hb
    rw [← cos_abs, show |u| = 2 * y by unfold y; ring, cos_two_mul_eq_one_sub]
    have hsq : u ^ 2 = 4 * y ^ 2 := by unfold y; rw [div_pow, sq_abs]; ring
    linarith
  have he : x ^ 2 / 2 - n ^ 2 * (1 - cos (x / n)) =
      n ^ 2 * ((x / n) ^ 2 / 2 - (1 - cos (x / n))) := by field_simp
  rw [he]
  refine ⟨mul_nonneg (sq_nonneg _) (by linarith [one_sub_sq_div_two_le_cos (x := x / n)]),
    (mul_le_mul_of_nonneg_left (h (x / n)) (sq_nonneg n)).trans_eq ?_⟩
  field_simp

/-- Scaling limit for a cosine band, including a varying momentum. -/
theorem tendsto_sq_mul_one_sub_cos_div {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - cos (x n / n))) atTop (𝓝 (a ^ 2 / 2)) := by
  have hz : Tendsto (fun n : ℕ ↦ (x n ^ 2 / (n : ℝ)) ^ 2 / 24) atTop (𝓝 0) := by
    simpa using (((hx.pow 2).div_atTop tendsto_natCast_atTop_atTop).pow 2).div_const 24
  have hb := (eventually_gt_atTop (0 : ℕ)).mono fun n hn ↦
    one_sub_cos_scaled_error (x n) (Nat.cast_pos.mpr hn)
  have h := squeeze_zero' (hb.mono fun _ h ↦ h.1) (hb.mono fun _ h ↦ h.2) hz
  simpa using ((hx.pow 2).div_const 2).sub h

/-- Near unit hopping, the radial change and the momentum contribute
separate squares to the scaled energy of the cosine band. -/
theorem tendsto_sq_mul_cosine_dispersion {r x : ℕ → ℝ} {c a : ℝ}
    (hr : Tendsto (fun n : ℕ ↦ (n : ℝ) * (r n - 1)) atTop (𝓝 c))
    (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (2 * r n / (1 + r n ^ 2)) * cos (x n / n)))
      atTop (𝓝 ((c ^ 2 + a ^ 2) / 2)) := by
  have hn : Tendsto r atTop (𝓝 1) := by
    have ht := (hr.div_atTop tendsto_natCast_atTop_atTop).add_const 1
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n h
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h.ne'), sub_add_cancel]
  have hd := (hn.pow 2).const_add 1
  have hs := tendsto_sq_mul_one_sub_cos_div hx
  have ht := ((hr.pow 2).add ((hn.const_mul 2).mul hs)).div hd (by norm_num)
  convert ht using 2
  · simp only [Pi.div_apply]
    field_simp
    ring
  · ring

end Real

namespace ZMod

variable {N : ℕ}

/-- Half-angle form of the first Fourier eigenvalue. -/
theorem cycleFourierGap_eq_sin_sq (N : ℕ) :
    cycleFourierGap N = 2 * Real.sin (π / N) ^ 2 := by
  rw [cycleFourierGap, mul_div_assoc, Real.cos_two_mul_eq_one_sub]
  ring

/-- Sharp leading upper constant for the inverse-square gap estimate. -/
theorem cycleFourierGap_mul_sq_le (N : ℕ) :
    cycleFourierGap N * (N : ℝ) ^ 2 ≤ 2 * π ^ 2 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [cycleFourierGap_eq_sin_sq, sq_nonneg]
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  rw [cycleFourierGap_eq_sin_sq]
  calc
    _ ≤ 2 * (π / (N : ℝ)) ^ 2 * N ^ 2 := by
      rw [← sq_abs (Real.sin _), ← sq_abs (π / (N : ℝ))]
      gcongr 2 * ?_ ^ 2 * _
      exact Real.abs_sin_le_abs
    _ = _ := by field_simp

/-- The sharp asymptotic constant in the ring gap. -/
theorem tendsto_sq_mul_cycleFourierGap :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * cycleFourierGap n) atTop (𝓝 (2 * π ^ 2)) := by
  rw [show 2 * π ^ 2 = (2 * π) ^ 2 / 2 by ring]
  exact Real.tendsto_sq_mul_one_sub_cos_div (x := fun _ ↦ 2 * π) tendsto_const_nhds

/-- A matching inverse-square lower bound, exact at two sites. -/
theorem le_cycleFourierGap_mul_sq (hN : 2 ≤ N) :
    8 ≤ cycleFourierGap N * (N : ℝ) ^ 2 := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_two.trans_le hn
  have h := Real.mul_le_sin (x := π / N) (by positivity)
    (div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hn)
  rw [cycleFourierGap_eq_sin_sq]
  calc
    8 = 2 * (2 / π * (π / (N : ℝ))) ^ 2 * N ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr

variable [NeZero N]

/-- The first character is orthogonal to constants on a nontrivial ring. -/
theorem sum_stdAddChar_eq_zero (hN : 2 ≤ N) : ∑ i : ZMod N, stdAddChar i = 0 := by
  have : Fact (1 < N) := ⟨hN⟩
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  intro h
  exact one_ne_zero (injective_stdAddChar (N := N)
    (show stdAddChar (1 : ZMod N) = stdAddChar (0 : ZMod N) by rw [h]; rfl))

/-- Unit modulus of every Fourier phase. -/
theorem norm_stdAddChar (i : ZMod N) : ‖stdAddChar i‖ = 1 := by
  rw [stdAddChar_apply]
  simp

/-- Squared distance of adjacent phases, with the normalized cycle
Laplacian convention. -/
theorem norm_stdAddChar_sub_succ_sq (i : ZMod N) :
    ‖stdAddChar i - stdAddChar (i + 1)‖ ^ 2 = 2 * cycleFourierGap N := by
  have hp : stdAddChar (1 : ZMod N) =
      Complex.exp (Complex.I * ((2 * π / N : ℝ) : ℂ)) := by
    rw [show (1 : ZMod N) = ((1 : ℤ) : ZMod N) by simp, stdAddChar_coe]
    push_cast
    congr 1
    ring
  rw [AddChar.map_add_eq_mul, ← mul_one (stdAddChar i), mul_assoc, one_mul, ← mul_sub,
    norm_mul, norm_stdAddChar, one_mul, norm_sub_rev, hp, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, sq_abs, cycleFourierGap_eq_sin_sq, mul_div_assoc,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- The chord over any number of steps is bounded by the path along the
corresponding edges of the cyclic polygon. -/
theorem norm_stdAddChar_sub_sq_le (x : ZMod N) (a b : ℕ) :
    ‖stdAddChar (x + (a : ZMod N)) -
      stdAddChar (x + (b : ZMod N))‖ ^ 2 ≤
      2 * cycleFourierGap N * ((a : ℝ) - b) ^ 2 := by
  let f (i : ℕ) := stdAddChar (x + (i : ZMod N))
  let d := ‖stdAddChar x - stdAddChar (x + 1)‖
  have hd (i : ℕ) : dist (f i) (f (i + 1)) = d := by
    apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
    simp only [dist_eq_norm, f, Nat.cast_add, Nat.cast_one, ← add_assoc,
      norm_stdAddChar_sub_succ_sq]
  have ht (a b : ℕ) (hab : a ≤ b) : dist (f a) (f b) ≤ ((b : ℝ) - a) * d := by
    refine (dist_le_Ico_sum_dist f hab).trans_eq ?_
    simp [hd, Nat.cast_sub hab]
  have he : dist (f a) (f b) ≤ |(a : ℝ) - b| * d := by
    rcases le_total a b with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      exact ht _ _ h
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
      exact ht _ _ h
  have hs := pow_le_pow_left₀ dist_nonneg he 2
  rwa [dist_eq_norm, mul_pow, sq_abs, mul_comm _ (d ^ 2), show d ^ 2 = _ from
    norm_stdAddChar_sub_succ_sq x] at hs

private theorem sum_sq_distance (L : ℕ) :
    (∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L, ((a : ℝ) - b) ^ 2) =
      (L : ℝ) ^ 2 * (L ^ 2 - 1) / 6 := by
  have hs (n : ℕ) : (∑ b ∈ Finset.range n, ((n : ℝ) - b) ^ 2) =
      (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_succ, add_sub_add_right_eq_sub,
        ih, Nat.cast_zero, sub_zero]
      ring
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    conv_lhs =>
      lhs
      arg 2; ext a
      rw [Finset.sum_range_succ, sub_sq_comm (a : ℝ)]
    rw [Finset.sum_add_distrib, ih, hs, Finset.sum_range_succ, hs, Nat.cast_succ]
    ring

variable {V : Type*} [DecidableEq V]

/-- Containment in `L` consecutive positions of a ring with labeling `e`.
Supports may have holes, cross the origin, or be empty. -/
def FitsCyclicInterval (e : V ≃ ZMod N) (D : Finset V) (L : ℕ) : Prop :=
  ∃ x : ZMod N, D ⊆ (Finset.range L).image fun i : ℕ ↦ e.symm (x + (i : ZMod N))

omit [NeZero N] in
/-- A support in an interval of length `L` contains at most `L` sites. -/
theorem FitsCyclicInterval.card_le {e : V ≃ ZMod N} {D : Finset V} {L : ℕ}
    (h : FitsCyclicInterval e D L) : D.card ≤ L := by
  obtain ⟨x, hx⟩ := h
  exact (Finset.card_le_card hx).trans (Finset.card_image_le.trans_eq (Finset.card_range L))

/-- The first Fourier character has an explicitly bounded energy on the
clique of an interval. This estimate allows arbitrary subsets and winding. -/
theorem FitsCyclicInterval.sum_norm_sub_sq_le {e : V ≃ ZMod N} {D : Finset V} {L : ℕ}
    (h : FitsCyclicInterval e D L) :
    (∑ i ∈ D, ∑ j ∈ D, ‖stdAddChar (e i) - stdAddChar (e j)‖ ^ 2) ≤
      cycleFourierGap N * ((L : ℝ) ^ 2 * (L ^ 2 - 1) / 3) := by
  obtain ⟨x, hx⟩ := h
  let f (i : ℕ) := e.symm (x + (i : ZMod N))
  have ht (g : V → ℝ) (hg : ∀ i, 0 ≤ g i) :
      (∑ i ∈ D, g i) ≤ ∑ a ∈ Finset.range L, g (f a) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hx (fun i _ _ ↦ hg i)).trans ?_
    exact Finset.sum_image_le_of_nonneg (fun i _ ↦ hg i)
  have hs : (∑ i ∈ D, ∑ j ∈ D, ‖stdAddChar (e i) - stdAddChar (e j)‖ ^ 2) ≤
      ∑ a ∈ Finset.range L, ∑ b ∈ Finset.range L,
        2 * cycleFourierGap N * ((a : ℝ) - b) ^ 2 := by
    refine (ht _ (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ?_
    refine Finset.sum_le_sum fun a _ ↦ (ht _ (fun _ ↦ sq_nonneg _)).trans ?_
    exact Finset.sum_le_sum fun b _ ↦ by
      simpa only [f, Equiv.apply_symm_apply] using norm_stdAddChar_sub_sq_le x a b
  refine hs.trans_eq ?_
  simp_rw [← Finset.mul_sum, sum_sq_distance]
  ring

end ZMod
