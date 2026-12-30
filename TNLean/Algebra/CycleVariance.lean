/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CycleDirichlet
public import TNLean.Algebra.CenteredProfile

/-!
# Centered Fourier modes on cyclic intervals

On `L` consecutive sites the variance sum of the first Fourier
character is bounded by the first Laplacian gap times `L(L²-1)/6`.
The mean distance of a position to the interval is largest at an
endpoint. This bounds the fourth-moment cost using the same cubic
polynomial.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Real

namespace ZMod

variable {N : ℕ} [NeZero N] {V : Type*} [DecidableEq V] {D : Finset V}
  {e : V ≃ ZMod N} {L : ℕ}

private theorem sum_abs_sub_le {a : ℕ} (ha : a < L) :
    ∑ j ∈ range L, |(a : ℝ) - j| ≤ (L : ℝ) * (L - 1) / 2 := by
  induction L with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h | rfl
    · have hl := ih h
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))]
      linarith [Nat.cast_nonneg (α := ℝ) a]
    · have he : (∑ j ∈ range a, |(a : ℝ) - j|) =
          ∑ j ∈ range a, ((a : ℝ) - j) := by
        refine sum_congr rfl fun j hj ↦ ?_
        exact abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp hj).le))
      rw [he, sub_self, abs_zero, add_zero, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have h : (∑ j ∈ range a, (j : ℝ)) * 2 = (a : ℝ) * (a - 1) := by
        rcases a.eq_zero_or_pos with h | h
        · simp [h]
        have ht := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two a)
        push_cast [h] at ht
        exact ht
      linarith

/-- Cubic upper bound on the local variance, in units of the
nearest-neighbour Fourier energy. -/
def intervalVariance (L : ℕ) : ℝ := (L : ℝ) * (L ^ 2 - 1) / 6

theorem intervalVariance_nonneg (L : ℕ) : 0 ≤ intervalVariance L := by
  rcases L.eq_zero_or_pos with h | h
  · simp [h, intervalVariance]
  have ht : (1 : ℝ) ≤ L := by exact_mod_cast h
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (one_le_pow₀ ht)))
    (by norm_num)

theorem intervalVariance_mono : Monotone intervalVariance := by
  intro n m h
  rcases n.eq_zero_or_pos with hn | hn
  · simpa [hn, intervalVariance] using intervalVariance_nonneg m
  have ht : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := sub_nonneg.mpr (one_le_pow₀ ht (n := 2))
  unfold intervalVariance
  gcongr

omit [NeZero N] [DecidableEq V] in
private theorem interval_inj (e : V ≃ ZMod N) (x : ZMod N) (hL : L ≤ N) :
    Set.InjOn (fun i : ℕ ↦ e.symm (x + (i : ZMod N))) (range L) := by
  intro a ha b hb he
  have hv := congrArg ZMod.val (add_left_cancel (e.symm.injective he))
  rwa [val_natCast_of_lt ((mem_range.mp ha).trans_le hL),
    val_natCast_of_lt ((mem_range.mp hb).trans_le hL)] at hv

private theorem interval_max (e : V ≃ ZMod N) (x : ZMod N) (hL : L ≤ N)
    (hg : 0 ≤ cycleFourierGap N) :
    let S := (range L).image fun i : ℕ ↦ e.symm (x + (i : ZMod N))
    let z (i : V) := stdAddChar (e i)
    ∀ i ∈ S, S.card * ‖z i - S.expect z‖ ^ 2 ≤
      3 * (cycleFourierGap N * intervalVariance L) := by
  let f (i : ℕ) := e.symm (x + (i : ZMod N))
  let S := (range L).image f
  let z (i : V) := stdAddChar (e i)
  have hi := interval_inj e x hL
  have hc : S.card = L := (card_image_of_injOn hi).trans (card_range _)
  dsimp only
  intro i h
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  have hp := Nat.zero_lt_of_lt (mem_range.mp ha)
  have hl : (0 : ℝ) < L := by exact_mod_cast hp
  have hd : ∑ i ∈ S, ‖z (f a) - z i‖ ≤
      √(2 * cycleFourierGap N) * (L * ((L : ℝ) - 1) / 2) := by
    rw [show S = _ from rfl, sum_image hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_abs_sub_le (mem_range.mp ha))
      (Real.sqrt_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    simpa only [z, f, Equiv.apply_symm_apply] using norm_stdAddChar_sub_sq_le x a j
  have hb : ‖z (f a) - S.expect z‖ ≤ √(2 * cycleFourierGap N) * (((L : ℝ) - 1) / 2) := by
    have hm : (L : ℝ) * ‖z (f a) - S.expect z‖ =
        ‖∑ i ∈ S, (z (f a) - z i)‖ := by
      rw [sum_sub_distrib, sum_const, ← card_smul_expect S z, ← smul_sub,
        nsmul_eq_mul, norm_mul, Complex.norm_natCast, hc]
    apply le_of_mul_le_mul_left _ hl
    rw [hm]
    exact (norm_sum_le _ _).trans (hd.trans_eq (by ring))
  change S.card * ‖z (f a) - S.expect z‖ ^ 2 ≤ _
  rw [hc]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hl.le).trans ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), intervalVariance]
  have hl' : (1 : ℝ) ≤ L := by exact_mod_cast hp
  linarith only [mul_nonneg (mul_nonneg hg hl.le) (sub_nonneg.mpr hl')]


/-- Full interval bounds. The second bound uses the same coefficient
as the first, up to the square root of the kurtosis bound. -/
theorem interval_fourier_bounds (e : V ≃ ZMod N) (x : ZMod N)
    (hN : 2 ≤ N) (hL : L ≤ N) :
    let S := (range L).image fun i : ℕ ↦ e.symm (x + (i : ZMod N))
    let z (i : V) := stdAddChar (e i)
    S.centeredSumSq z ≤ cycleFourierGap N * intervalVariance L ∧
      S.fourthMomentCost z ≤ √3 * (cycleFourierGap N * intervalVariance L) := by
  let S := (range L).image fun i : ℕ ↦ e.symm (x + (i : ZMod N))
  let z (i : V) := stdAddChar (e i)
  have hc : S.card = L := (card_image_of_injOn (interval_inj e x hL)).trans (card_range _)
  have h : S.centeredSumSq z ≤ cycleFourierGap N * intervalVariance L := by
    rcases L.eq_zero_or_pos with hl | hl
    · simp [hl, S, centeredSumSq, intervalVariance]
    have ht : FitsCyclicInterval e S L := ⟨x, Subset.rfl⟩
    have hh := ht.sum_norm_sub_sq_le
    rw [sum_norm_sub_sq_eq, hc] at hh
    apply le_of_mul_le_mul_left _ (show 0 < 2 * (L : ℝ) by positivity)
    refine hh.trans_eq ?_
    unfold intervalVariance
    ring
  exact ⟨h, fourthMomentCost_le h (interval_max e x hL (cycleFourierGap_pos hN).le)⟩

/-- Each support can be enlarged to an interval with controlled
moments, even if the specified length exceeds the circumference. -/
theorem FitsCyclicInterval.exists_fourier_bounds (h : FitsCyclicInterval e D L)
    (hN : 2 ≤ N) :
    ∃ S : Finset V, D ⊆ S ∧
      S.centeredSumSq (fun i ↦ stdAddChar (e i)) ≤ cycleFourierGap N * intervalVariance L ∧
      S.fourthMomentCost (fun i ↦ stdAddChar (e i)) ≤
        √3 * (cycleFourierGap N * intervalVariance L) := by
  obtain ⟨x, hx⟩ := h
  have hm : D ⊆ (range (min L N)).image (fun i : ℕ ↦ e.symm (x + (i : ZMod N))) := by
    rcases le_total L N with hl | hl
    · rwa [min_eq_left hl]
    rw [min_eq_right hl]
    intro i _
    exact mem_image.mpr ⟨(e i - x).val, mem_range.mpr (ZMod.val_lt _), by simp⟩
  have hg := (cycleFourierGap_pos hN).le
  have hb := mul_le_mul_of_nonneg_left (intervalVariance_mono (min_le_left L N)) hg
  obtain ⟨hs, ht⟩ := interval_fourier_bounds e x hN (min_le_right L N)
  exact ⟨_, hm, hs.trans hb, ht.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))⟩

end ZMod
