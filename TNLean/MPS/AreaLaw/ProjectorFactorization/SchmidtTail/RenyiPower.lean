/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rényi bounds through order one

Suppose the surprisal at the atom `pᵢ` is at most `H - g log Tᵢ`, where
`Tᵢ` is the cumulative mass starting at `i`. Write `S` for the Shannon entropy
and `s = 1 - α`. We prove
`0 ≤ ∑ pᵢ^α - 1 - s S ≤ exp(s H)/(1-s g) - 1 - s (H+g)` whenever
`s g < 1`. Comparing the increments after subtracting the linear part
preserves the entropy at order one.

Project strengthening of the Rényi stage in Hastings, arXiv:0705.2024v4,
lines 392–410.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace Entropy

variable {s H g x y : ℝ}

private theorem exp_remainder_mono (s : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    exp (s * x) - 1 - s * x ≤ exp (s * y) - 1 - s * y := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (s * y - s * x)) (exp_pos (s * x)).le
  rw [← exp_add, add_sub_cancel] at hh
  have hv : 0 ≤ (exp (s * x) - 1) * (s * (y - x)) := by
    rcases le_total 0 s with h | h
    · exact mul_nonneg (sub_nonneg.mpr (one_le_exp (mul_nonneg h hx)))
        (mul_nonneg h (sub_nonneg.mpr hxy))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg h hx)))
        (mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hxy))
  linarith only [hh, hv]

private def remainderIntegral (s H g t : ℝ) :=
  exp (s * H) / (1 - s * g) * t ^ (1 - s * g) -
    (1 + s * (H + g)) * t - s * g * negMulLog t

private theorem remainderIntegral_deriv (hs : s * g < 1) (H : ℝ) (hx : 0 < x) :
    HasDerivAt (remainderIntegral s H g)
      (exp (s * (H - g * log x)) - 1 - s * (H - g * log x)) x := by
  have h₁ := (hasDerivAt_rpow_const (p := 1 - s * g) (Or.inl hx.ne')).const_mul
    (exp (s * H) / (1 - s * g))
  have h₂ := (hasDerivAt_id' x).const_mul (1 + s * (H + g))
  have h₃ := (hasDerivAt_negMulLog hx.ne').const_mul (s * g)
  have h := (h₁.sub h₂).sub h₃
  rw [← mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr hs).ne', rpow_def_of_pos hx, ← exp_add,
    show s * H + log x * (1 - s * g - 1) = s * (H - g * log x) by ring] at h
  convert h using 1
  · funext t
    simp only [Pi.sub_apply, remainderIntegral]
  · ring

private theorem remainderIntegral_step (hs : s * g < 1) (hg : 0 ≤ g)
    (hy : 0 < y) (hxy : x ≤ y) (hx : 0 ≤ x)
    {X : ℝ} (hX : 0 ≤ X) (hb : X ≤ H - g * log y) :
    (y - x) * (exp (s * X) - 1 - s * X) ≤
      remainderIntegral s H g y - remainderIntegral s H g x := by
  let B := exp (s * X) - 1 - s * X
  let f (t : ℝ) := remainderIntegral s H g t - B * t
  have hm : MonotoneOn f (Set.Icc 0 y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦
      exp (s * (H - g * log t)) - 1 - s * (H - g * log t) - B) (convex_Icc _ _)
    · have h₁ := continuous_rpow_const (sub_nonneg.mpr hs.le)
      exact ((((continuous_const.mul h₁).sub (continuous_const.mul continuous_id)).sub
        (continuous_const.mul continuous_negMulLog)).sub
        (continuous_const.mul continuous_id)).continuousOn
    · rw [interior_Icc]
      intro t ht
      simpa only [f, Pi.sub_def, mul_one] using
        ((remainderIntegral_deriv hs H ht.1).sub
          ((hasDerivAt_id' t).const_mul B)).hasDerivWithinAt (s := Set.Ioo 0 y)
    · rw [interior_Icc]
      intro t ht
      exact sub_nonneg.mpr (exp_remainder_mono s hX
        (hb.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (log_le_log ht.1 ht.2.le) hg) _)))
  have h := hm ⟨hx, hxy⟩ ⟨hy.le, le_rfl⟩ hxy
  unfold f B at h
  linarith only [h]

variable {n : ℕ} {p : ℕ → ℝ}

/-- An exponential tilt of surprisal written as a power sum. -/
theorem rpow_one_sub_eq_mul_exp (hp : 0 ≤ x) (hs : s < 1) :
    x ^ (1 - s) = x * exp (s * (-log x)) := by
  rcases hp.eq_or_lt with he | hx
  · rw [← he, zero_rpow (sub_pos.mpr hs).ne', zero_mul]
  rw [rpow_def_of_pos hx, show log x * (1 - s) = log x + s * (-log x) by ring,
    exp_add, exp_log hx]

/-- Jensen's lower bound, also valid for a tilt of either sign. -/
theorem exp_entropy_le_sum_rpow (hp : ∀ i, 0 ≤ p i) (hn : ∑ i ∈ range n, p i = 1)
    (hs : s < 1) :
    exp (s * ∑ i ∈ range n, negMulLog (p i)) ≤ ∑ i ∈ range n, p i ^ (1 - s) := by
  let S := ∑ i ∈ range n, negMulLog (p i)
  calc
    _ = ∑ i ∈ range n, exp (s * S) * (s * negMulLog (p i) + (1 - s * S) * p i) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hn]
      change exp (s * S) = exp (s * S) * (s * S + (1 - s * S) * 1)
      ring
    _ ≤ _ := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [rpow_one_sub_eq_mul_exp (hp i) hs]
      have he := mul_le_mul_of_nonneg_left (add_one_le_exp (s * (-log (p i)) - s * S))
        (exp_pos (s * S)).le
      rw [← exp_add, add_sub_cancel] at he
      rw [show negMulLog (p i) = -p i * log (p i) from rfl]
      linarith only [mul_le_mul_of_nonneg_left he (hp i)]

/-- **Tilt with the first derivative subtracted.** The error term vanishes
to second order at zero, uniformly in the number of atoms. -/
theorem sum_rpow_sub_le_of_quantile (hp : ∀ i, 0 ≤ p i) (hn : ∑ i ∈ range n, p i = 1)
    (hg : 0 ≤ g) (hs : s < 1) (hsg : s * g < 1)
    (ht : ∀ i < n, 0 < p i → -log (p i) ≤ H - g * log (1 - ∑ j ∈ range i, p j)) :
    (∑ i ∈ range n, p i ^ (1 - s)) - 1 - s * (∑ i ∈ range n, negMulLog (p i)) ≤
      exp (s * H) / (1 - s * g) - 1 - s * (H + g) := by
  let T (k : ℕ) := 1 - ∑ j ∈ range k, p j
  let G (k : ℕ) := remainderIntegral s H g (T k)
  have he (i : ℕ) : T i - T (i + 1) = p i := by simp [T, sum_range_succ]
  have hi (k : ℕ) (hk : k ≤ n) : 0 ≤ T k := sub_nonneg.mpr
    ((sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ ↦ hp i)).trans_eq hn)
  have hb (i : ℕ) (hi' : i < n) :
      p i ^ (1 - s) - p i - s * negMulLog (p i) ≤ G i - G (i + 1) := by
    rw [rpow_one_sub_eq_mul_exp (hp i) hs]
    rcases (hp i).eq_or_lt with h | h
    · have he' : T i = T (i + 1) := sub_eq_zero.mp ((he i).trans h.symm)
      simp [G, ← h, he']
    have hl : p i ≤ 1 := (single_le_sum (f := p) (fun j _ ↦ hp j)
      (mem_range.mpr hi')).trans_eq hn
    have hle : T (i + 1) < T i := sub_pos.mp ((he i).symm ▸ h)
    have hT := hi (i + 1) hi'
    have h₁ := remainderIntegral_step hsg hg (hT.trans_lt hle) hle.le hT
      (neg_nonneg.mpr (log_nonpos h.le hl)) (ht i hi' h)
    rw [he] at h₁
    refine le_trans (le_of_eq ?_) h₁
    unfold negMulLog
    ring
  calc
    _ = ∑ i ∈ range n, (p i ^ (1 - s) - p i - s * negMulLog (p i)) := by
      rw [sum_sub_distrib, sum_sub_distrib, hn, ← mul_sum]
    _ ≤ ∑ i ∈ range n, (G i - G (i + 1)) := sum_le_sum fun i hi' ↦ hb i (mem_range.mp hi')
    _ = _ := by
      simp_rw [← neg_sub (G (_ + 1)) (G _)]
      rw [sum_neg_distrib, sum_range_sub]
      have hT : T n = 0 := by simp [T, hn]
      have hT' : T 0 = 1 := by simp [T]
      simp only [G, hT, hT', remainderIntegral, zero_rpow (sub_pos.mpr hsg).ne',
        one_rpow, mul_zero, mul_one, negMulLog_zero, negMulLog_one]
      ring

/-- Bounding the normalized logarithm retains the cancellation of the
entropy. Its error depends on the difference `H + g - S`. -/
theorem log_tilt_sub_le {M S : ℝ} (hm : 0 < M)
    (hH : 0 ≤ H) (hd : S ≤ H + g) (hs : s * g < 1) (hl : -(1 / 2) ≤ s * H)
    (h : M - 1 - s * S ≤ exp (s * H) / (1 - s * g) - 1 - s * (H + g)) :
    log M - s * S ≤ s ^ 2 * (g ^ 2 / (1 - s * g) + 2 * (H + g - S) * H) := by
  let D := H + g - S
  have hd' : 0 ≤ D := sub_nonneg.mpr hd
  have hx : 0 < 1 - s * g := sub_pos.mpr hs
  have hu : M * exp (-(s * H)) ≤ 1 / (1 - s * g) - s * D * exp (-(s * H)) := by
    have h₁ : M ≤ exp (s * H) / (1 - s * g) - s * D := by unfold D; linarith only [h]
    refine (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans_eq ?_
    rw [sub_mul, div_mul_eq_mul_div, ← exp_add, add_neg_cancel, exp_zero]
  have hb := (log_le_sub_one_of_pos (mul_pos hm (exp_pos _))).trans (sub_le_sub hu le_rfl)
  rw [log_mul hm.ne' (exp_pos _).ne', log_exp] at hb
  have hy : s * D * (1 - exp (-(s * H))) ≤ 2 * s ^ 2 * D * H := by
    rcases le_total 0 s with h₀ | h₀
    · have hb' : 1 - exp (-(s * H)) ≤ s * H := by linarith only [add_one_le_exp (-(s * H))]
      linarith only [mul_le_mul_of_nonneg_left hb' (mul_nonneg h₀ hd'),
        mul_nonneg (mul_nonneg (sq_nonneg s) hd') hH]
    · have h1 : 1 / 2 ≤ exp (s * H) := by linarith only [add_one_le_exp (s * H), hl]
      have h2 := mul_le_mul_of_nonneg_right h1
        (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h₀ hH))
      have hb' : 2 * (s * H) ≤ 1 - exp (-(s * H)) := by
        rw [exp_neg, le_sub_comm, inv_le_iff_one_le_mul₀ (exp_pos _)]
        linarith only [h2, add_one_le_exp (s * H)]
      linarith only [mul_le_mul_of_nonpos_left hb' (mul_nonpos_of_nonpos_of_nonneg h₀ hd')]
  have he : 1 / (1 - s * g) - 1 - s * g = s ^ 2 * (g ^ 2 / (1 - s * g)) := by
    field_simp
    ring
  unfold D at hb hy
  linarith only [hb, hy, he]

/-- An explicit estimate through the entropy order. On a fixed-width
strip around one the loss is at most linear in the displacement and in
`H` when the excess `H + g - S` and the tail scale `g` are bounded. -/
theorem renyi_sub_entropy_le_of_quantile (hp : ∀ i, 0 ≤ p i) (hn : ∑ i ∈ range n, p i = 1)
    (hg : 0 ≤ g) (hH : 0 ≤ H) (hs : s < 1) (hs₀ : s ≠ 0)
    (hsg : s * g < 1) (hl : -(1 / 2) ≤ s * H)
    (hd : ∑ i ∈ range n, negMulLog (p i) ≤ H + g)
    (ht : ∀ i < n, 0 < p i → -log (p i) ≤ H - g * log (1 - ∑ j ∈ range i, p j)) :
    let S := ∑ i ∈ range n, negMulLog (p i)
    |s⁻¹ * log (∑ i ∈ range n, p i ^ (1 - s)) - S| ≤
      |s| * (g ^ 2 / (1 - s * g) + 2 * (H + g - S) * H) := by
  intro S
  let M := ∑ i ∈ range n, p i ^ (1 - s)
  have hm := exp_entropy_le_sum_rpow hp hn hs
  have hm' : 0 < M := (exp_pos _).trans_le hm
  have h₁ : 0 ≤ log M - s * S := sub_nonneg.mpr ((le_log_iff_exp_le hm').mpr hm)
  have h₂ := log_tilt_sub_le hm' hH hd hsg hl
    (sum_rpow_sub_le_of_quantile hp hn hg hs hsg ht)
  refine le_of_mul_le_mul_left ?_ (abs_pos.mpr hs₀)
  rw [← abs_mul, mul_sub, mul_inv_cancel_left₀ hs₀, abs_of_nonneg h₁, ← mul_assoc,
    ← sq, sq_abs]
  exact h₂

/-- Throughout the full summability range the loss is logarithmic in
the distance to the critical order. -/
theorem renyi_le_of_quantile (hp : ∀ i, 0 ≤ p i) (hn : ∑ i ∈ range n, p i = 1)
    (hg : 0 ≤ g) (hs : s < 1) (hs₀ : 0 < s) (hsg : s * g < 1)
    (hd : ∑ i ∈ range n, negMulLog (p i) ≤ H + g)
    (ht : ∀ i < n, 0 < p i → -log (p i) ≤ H - g * log (1 - ∑ j ∈ range i, p j)) :
    s⁻¹ * log (∑ i ∈ range n, p i ^ (1 - s)) ≤ H - log (1 - s * g) / s := by
  have hm := (exp_pos _).trans_le (exp_entropy_le_sum_rpow hp hn hs)
  have ht' := sum_rpow_sub_le_of_quantile hp hn hg hs hsg ht
  have hb := log_le_log hm (show _ ≤ exp (s * H) / (1 - s * g) by
    linarith only [ht', mul_le_mul_of_nonneg_left hd hs₀.le])
  rw [log_div (exp_pos _).ne' (sub_pos.mpr hsg).ne', log_exp] at hb
  rw [← div_eq_inv_mul, div_le_iff₀ hs₀, sub_mul, div_mul_cancel₀ _ hs₀.ne', mul_comm H]
  exact hb

end Entropy
