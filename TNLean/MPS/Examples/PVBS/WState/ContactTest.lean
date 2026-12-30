/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.ContactRecurrence

/-!
# Exact integer test for the optimal nearest-neighbour W gap

Testing a rational threshold `2a/b` needs only a two-term recurrence
on natural numbers. The ratio monotonicity arguments tolerate
truncation at zero, so no root isolation and no sign assumptions on
the computed sequence are needed. These are project results.
-/

@[expose] public section

noncomputable section

open Real

namespace MPSTensor.WState

variable {N i a b : ℕ}

/-- Consecutive numerators for the trial contact wave. With
`p>0` the trial value of the ratio is `q/p`. Truncation discards
the tail after the first nonpositive entry. -/
def contactTransfer (a b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (b, 2 * b - 3 * a)
  | i + 1 =>
    let (p, q) := contactTransfer a b i
    (b * q, 2 * b * q - (4 * a * q + b * p))

private theorem le_diff (m n : ℕ) : (m : ℝ) - n ≤ ((m - n : ℕ) : ℝ) := by
  rcases le_total n m with h | h
  · rw [Nat.cast_sub h]
  rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
  exact sub_nonpos.mpr (Nat.cast_le.mpr h)

private theorem diff_le {m n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (m : ℝ) - n ≤ x) :
    ((m - n : ℕ) : ℝ) ≤ x := by
  rcases le_total n m with hn | hn
  · rwa [Nat.cast_sub hn]
  rwa [Nat.sub_eq_zero_of_le hn, Nat.cast_zero]

private theorem ratio_step {p q : ℕ} (hi : i + 4 ≤ N) :
    (2 * (b : ℝ) * q - (4 * a * q + b * (p : ℝ))) -
      contactRatio N (i + 1) * (b * (q : ℝ)) =
        2 * (b * optimalGap N - 2 * a) * q +
        b * ((q : ℝ) / contactRatio N i - p) := by
  rw [contactRatio_succ hi]
  ring

/-- Lower trial energy gives upper ratios, with positive denominators. -/
theorem contactTransfer_upper (hi : i + 3 ≤ N) (hb : 0 < b)
    (h : 2 * (a : ℝ) ≤ b * optimalGap N) :
    let v := contactTransfer a b i
    0 < v.1 ∧ contactRatio N i * v.1 ≤ v.2 := by
  induction i with
  | zero =>
    simp only [contactTransfer]
    refine ⟨hb, le_trans ?_ (le_diff _ _)⟩
    rw [contactRatio_zero (by omega)]
    push_cast
    linarith
  | succ i ih =>
    let v := contactTransfer a b i
    obtain ⟨hp, hq⟩ := ih (by omega)
    have hr := contactRatio_pos (N := N) (i := i) (by omega)
    have hg : 0 < v.2 :=
      Nat.cast_pos.mp ((mul_pos hr (Nat.cast_pos.mpr hp)).trans_le hq)
    simp only [contactTransfer]
    refine ⟨Nat.mul_pos hb hg, le_trans ?_ (le_diff _ _)⟩
    push_cast
    apply sub_nonneg.mp
    rw [ratio_step (by omega)]
    refine add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
      (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) ?_)
    exact sub_nonneg.mpr ((le_div_iff₀ hr).mpr (by rwa [mul_comm]))

/-- Upper trial energy gives lower ratios. This also holds after
truncation, when the approximating denominator may vanish. -/
theorem contactTransfer_lower (hi : i + 3 ≤ N)
    (h : b * optimalGap N ≤ 2 * (a : ℝ)) :
    let v := contactTransfer a b i
    (v.2 : ℝ) ≤ contactRatio N i * v.1 := by
  have ht := contactRatio_pos hi
  induction i with
  | zero =>
    simp only [contactTransfer]
    apply diff_le (by positivity)
    rw [contactRatio_zero (by omega)]
    push_cast
    linarith
  | succ i ih =>
    have hr := contactRatio_pos (N := N) (i := i) (by omega)
    have hq := ih (by omega) hr
    simp only [contactTransfer]
    apply diff_le (by positivity)
    push_cast
    apply sub_nonpos.mp
    rw [ratio_step (by omega)]
    refine add_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr h)) (Nat.cast_nonneg _))
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_)
    exact sub_nonpos.mpr ((div_le_iff₀ hr).mpr (by rwa [mul_comm]))

private theorem contact_balance (hN : 3 ≤ N) (p q : ℕ) :
    2 * (b : ℝ) * q - (b * (p : ℝ) + 3 * a * q) =
      b * ((q : ℝ) * contactRatio N 0 - p) + 3 / 2 * (b * optimalGap N - 2 * a) * q := by
  rw [contactRatio_zero hN]
  ring

private theorem end_upper (hN : 3 ≤ N) (hb : 0 < b)
    (h : 2 * (a : ℝ) ≤ b * optimalGap N) :
    let v := contactTransfer a b (N - 3)
    0 < (v.2 : ℝ) ∧ (v.1 : ℝ) ≤ v.2 * contactRatio N 0 := by
  obtain ⟨hp, hq⟩ := contactTransfer_upper (i := N - 3) (by omega) hb h
  refine ⟨(mul_pos (contactRatio_pos (by omega)) (Nat.cast_pos.mpr hp)).trans_le hq, ?_⟩
  have he := mul_le_mul_of_nonneg_right hq (contactRatio_pos (by omega : 0 + 3 ≤ N)).le
  rwa [mul_right_comm, contactRatio_end hN, one_mul] at he

private theorem end_lower (hN : 3 ≤ N) (h : b * optimalGap N ≤ 2 * (a : ℝ)) :
    let v := contactTransfer a b (N - 3)
    (v.2 : ℝ) * contactRatio N 0 ≤ v.1 := by
  have he := mul_le_mul_of_nonneg_right (contactTransfer_lower (i := N - 3) (by omega) h)
    (contactRatio_pos (by omega : 0 + 3 ≤ N)).le
  rwa [mul_right_comm (contactRatio N (N - 3)), contactRatio_end hN, one_mul] at he

/-- Exact strict threshold comparison with natural numbers. -/
theorem lt_optimalGap_iff_transfer (hN : 3 ≤ N) (hb : 0 < b) :
    2 * (a : ℝ) < b * optimalGap N ↔
      let v := contactTransfer a b (N - 3)
      b * v.1 + 3 * a * v.2 < 2 * b * v.2 := by
  let v := contactTransfer a b (N - 3)
  constructor
  · intro h
    obtain ⟨hq, hp⟩ := end_upper hN hb h.le
    have ht := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg (α := ℝ) b)
      (sub_nonneg.mpr hp)) (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 2)
        (sub_pos.mpr h)) hq)
    rw [← contact_balance hN] at ht
    exact_mod_cast sub_pos.mp ht
  contrapose!
  intro h
  have hp := end_lower hN h
  have ht := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) b)
    (sub_nonpos.mpr hp)) (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 3 / 2) (sub_nonpos.mpr h))
      (Nat.cast_nonneg (α := ℝ) v.2))
  rw [← contact_balance hN] at ht
  apply not_lt.mpr
  exact_mod_cast sub_nonpos.mp ht

/-- Exact non-strict threshold test. A zero last numerator signals
a trial energy strictly above the optimum. -/
theorem le_optimalGap_iff_transfer (hN : 3 ≤ N) (hb : 0 < b) :
    2 * (a : ℝ) ≤ b * optimalGap N ↔
      let v := contactTransfer a b (N - 3)
      0 < v.2 ∧ b * v.1 + 3 * a * v.2 ≤ 2 * b * v.2 := by
  let v := contactTransfer a b (N - 3)
  constructor
  · intro h
    obtain ⟨hq, hp⟩ := end_upper hN hb h
    have ht := add_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sub_nonneg.mpr hp))
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)
        (sub_nonneg.mpr h)) hq.le)
    rw [← contact_balance hN] at ht
    exact ⟨Nat.cast_pos.mp hq, by exact_mod_cast sub_nonneg.mp ht⟩
  rintro ⟨hq, ht⟩
  by_contra! h
  have hp := end_lower hN h.le
  have he := add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
    (Nat.cast_nonneg (α := ℝ) b) (sub_nonpos.mpr hp))
    (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 3 / 2) (sub_neg.mpr h))
      (Nat.cast_pos.mpr hq))
  rw [← contact_balance hN] at he
  exact (not_lt.mpr ht) (by exact_mod_cast sub_neg.mp he)

end MPSTensor.WState
