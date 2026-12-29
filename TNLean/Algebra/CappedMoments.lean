/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.CappedTrial

/-!
# Moments of the capped parabolic trial

Constant exterior weights suffice. The total deficit near one
edge is a sum of squares. At `2d≤L` the two ends of the averaged
profile have disjoint supports, so the squared norm has no mixed
edge term.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace IntervalTrial

variable {N d L : ℕ}

private theorem reflected (i : Fin d) (j : Fin L) :
    L + d - (i.val + 1 + j.val) = i.rev.val + 1 + j.rev.val := by
  rw [Fin.val_rev, Fin.val_rev]
  omega

private theorem sum_row_edge (hd : d ≤ L) (i : Fin d) :
    ∑ j : Fin L, edgeLoss d (d - (i.val + 1 + j.val)) =
      2 * (d : ℝ) ^ 2 * s₂ (d - i.val) - s₄ (d - i.val) := by
  have he := sum_reversed (edgeLoss d) (by simp [edgeLoss]) (show d - i.val ≤ L by omega)
  simp only [Nat.sub_sub, edgeLoss, sum_sub_distrib, ← mul_sum, sum_sq, sum_fourth,
    add_assoc] at he ⊢
  exact he

private theorem sum_edge_loss (hd : d ≤ L) :
    ∑ i : Fin d, ∑ j : Fin L, edgeLoss d (d - (i.val + 1 + j.val)) =
      2 * (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) / 12) -
      (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 - 1) * (2 * (d : ℝ) ^ 2 - 3) / 60 := by
  simp only [sum_row_edge hd, sum_sub_distrib, ← mul_sum]
  rw [sum_descending s₂ (by simp [s₂]) le_rfl, sum_descending s₄ (by simp [s₄]) le_rfl,
    sum_s₂, sum_s₄]

theorem sum_sq_row_capped (hd : d ≤ L) :
    ∑ i, ∑ j, row L d (capped L d) i j ^ 2 =
      (d : ℝ) ^ 2 * (30 * (d : ℝ) ^ 3 * L - 8 * (d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 2 + 3) / 30 := by
  have hr : (∑ i : Fin d, ∑ j : Fin L, edgeLoss d (d - (i.rev.val + 1 + j.rev.val))) =
      ∑ i : Fin d, ∑ j : Fin L, edgeLoss d (d - (i.val + 1 + j.val)) := by
    let f (i : Fin d) (j : Fin L) := edgeLoss d (d - (i.val + 1 + j.val))
    refine (sum_congr rfl ?_).trans (Equiv.sum_comp Fin.revPerm (fun i ↦ ∑ j, f i j))
    exact fun i _ ↦ Equiv.sum_comp Fin.revPerm (f i.rev)
  simp only [row, capped_sq hd, reflected, sum_sub_distrib, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin]
  rw [hr, sum_edge_loss hd]
  ring

/-- Uniform exterior weight gives the sum of two cubic edges and
a constant plateau. -/
theorem mix_capped (d : ℕ) (j : Fin L) :
    mix L (capped L d) (fun _ : Fin d ↦ 1) j =
      (d : ℝ) ^ 3 - s₂ (d - j.val) - s₂ (d - j.rev.val) := by
  have he (k : Fin L) :
      ∑ i : Fin d, ((d - (i.val + 1 + k.val) : ℕ) : ℝ) ^ 2 = s₂ (d - k.val) := by
    refine (sum_congr rfl ?_).trans
      ((sum_reversed (fun i ↦ (i : ℝ) ^ 2) (by simp) (show d - k.val ≤ d by omega)).trans
        (sum_sq _))
    intro i _
    rw [show d - (i.val + 1 + k.val) = d - k.val - 1 - i.val by omega]
  have hr : (∑ i : Fin d, ((d - (i.rev.val + 1 + j.rev.val) : ℕ) : ℝ) ^ 2) =
      s₂ (d - j.rev.val) :=
    (Equiv.sum_comp Fin.revPerm
      (fun i : Fin d ↦ ((d - (i.val + 1 + j.rev.val) : ℕ) : ℝ) ^ 2)).trans (he j.rev)
  simp only [mix, row, one_mul, capped, reflected, sum_sub_distrib, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin]
  rw [he, hr]
  ring

private theorem sum_sq_edge (hd : d ≤ L) :
    ∑ j : Fin L, s₂ (d - j.val) ^ 2 =
      d * ((d : ℝ) ^ 2 - 1) * (4 * (d : ℝ) ^ 2 - 1) * (5 * (d : ℝ) ^ 2 - 6) / 1260 :=
  (sum_descending (fun i ↦ s₂ i ^ 2) (by simp [s₂]) hd).trans (sum_s₂_sq d)

private theorem sum_rev (F : Fin L → ℝ) : ∑ i : Fin L, F i.rev = ∑ i, F i :=
  Equiv.sum_comp Fin.revPerm F

theorem sum_mix_capped (hd : d ≤ L) :
    ∑ j, mix L (capped L d) (fun _ : Fin d ↦ 1) j =
      (d : ℝ) ^ 2 * (6 * (d : ℝ) * L - (d : ℝ) ^ 2 + 1) / 6 := by
  simp only [mix_capped, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  rw [sum_rev (fun j : Fin L ↦ s₂ (d - j.val)),
    sum_descending s₂ (by simp [s₂]) hd, sum_s₂]
  ring

/-- Squared norm of the averaged trial. -/
theorem sum_sq_mix_capped (hd : 2 * d ≤ L) :
    ∑ j, mix L (capped L d) (fun _ : Fin d ↦ 1) j ^ 2 =
      d * (630 * (d : ℝ) ^ 5 * L - 190 * (d : ℝ) ^ 6 + 161 * (d : ℝ) ^ 4 +
        35 * (d : ℝ) ^ 2 - 6) / 630 := by
  have he (j : Fin L) : mix L (capped L d) (fun _ : Fin d ↦ 1) j ^ 2 =
      (d : ℝ) ^ 6 - 2 * (d : ℝ) ^ 3 * s₂ (d - j.val) -
        2 * (d : ℝ) ^ 3 * s₂ (d - j.rev.val) + s₂ (d - j.val) ^ 2 + s₂ (d - j.rev.val) ^ 2 := by
    rw [mix_capped]
    have hj : d - j.val = 0 ∨ d - j.rev.val = 0 := by rw [Fin.val_rev]; omega
    rcases hj with h | h <;> rw [h, show s₂ 0 = 0 by simp [s₂]] <;> ring
  have hl : d ≤ L := by omega
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin]
  rw [sum_rev (fun j : Fin L ↦ s₂ (d - j.val)),
    sum_rev (fun j : Fin L ↦ s₂ (d - j.val) ^ 2), sum_sq_edge hl,
    sum_descending s₂ (by simp [s₂]) hl, sum_s₂]
  ring

end IntervalTrial
