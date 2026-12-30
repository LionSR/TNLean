/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.OmissionLower
public import TNLean.MPS.Examples.PVBS.WState.OmissionUpper

/-!
# Optimal W gap through second order near full range

For `d≥1` omitted sites the correction to `N−3d` is
`(8d²−2)/(3N) + O(d³/N²)`, uniformly. The constant term `−2`
matters for bounded omissions. This is a finite-volume project result.
-/

@[expose] public section

noncomputable section

open Filter ManyBody
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N d : ℕ} [NeZero N]

/-- Uniform second-order formula, exact for one omitted site. -/
theorem maximumGap_omission_error (hd : 0 < d) (hn : 4 * d ≤ N) :
    |N * (maximumGap N 1 (N - d) - (N - 3 * (d : ℝ))) - (8 * (d : ℝ) ^ 2 - 2) / 3| ≤
      10 * meanDeficit d * ((d : ℝ) / ((N : ℝ) - d)) := by
  have hL : N - d < N := by omega
  have hl : 3 * (N - (N - d)) ≤ N - d := by omega
  have h₀ := maximumGap_omission_lower hL (by omega)
  have h₁ := maximumGap_omission_upper hL hl
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hp : 0 < (N : ℝ) - d := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hm : 0 ≤ meanDeficit d := by unfold meanDeficit; nlinarith
  have he : N * (maximumGap N 1 (N - d) - (N - 3 * (d : ℝ))) - (8 * (d : ℝ) ^ 2 - 2) / 3 =
      N * (maximumGap N 1 (N - d) - longGap N (N - d)) - 2 * meanDeficit d := by
    unfold longGap meanDeficit
    rw [Nat.cast_sub (show d ≤ N by omega)]
    field_simp
    ring
  have he' : (N : ℝ) - (N - d : ℕ) = d := by
    rw [Nat.cast_sub (show d ≤ N by omega), sub_sub_cancel]
  rw [he', Nat.cast_sub (show d ≤ N by omega)] at h₀ h₁
  rw [he, abs_le]
  constructor
  · have ht : (d : ℝ) / N + d / (6 * ((N : ℝ) - d)) ≤ 5 * ((d : ℝ) / (N - (d : ℝ))) := by
      have hs : (d : ℝ) / N ≤ d / ((N : ℝ) - d) := by gcongr; linarith
      have hu : 0 ≤ (d : ℝ) / ((N : ℝ) - d) := by positivity
      rw [div_mul_eq_div_div_swap]
      linarith
    linarith only [h₀, mul_le_mul_of_nonneg_left ht hm]
  rw [mul_div_assoc] at h₁
  linarith only [h₁]

variable {ι : Type*} {l : Filter ι} {M B : ι → ℕ} [∀ i, NeZero (M i)]

private theorem eventually_omissions (ht : Tendsto (fun i ↦ (B i : ℝ) / M i) l (𝓝 0)) :
    ∀ᶠ i in l, 4 * B i ≤ M i := by
  filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with i hi
  have hn := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos (M i))
  have hb := (div_le_iff₀ hn).mp hi
  exact_mod_cast (show 4 * (B i : ℝ) ≤ M i by linarith)

/-- Second-order limits under any nonnegative rescaling for which the
constant and quadratic coefficients converge. -/
theorem tendsto_maximumGap_omission_scaled {r : ι → ℝ} {a b : ℝ}
    (hd : ∀ᶠ i in l, 0 < B i) (ht : Tendsto (fun i ↦ (B i : ℝ) / M i) l (𝓝 0))
    (hr : ∀ᶠ i in l, 0 ≤ r i) (ha : Tendsto r l (𝓝 a))
    (hb : Tendsto (fun i ↦ r i * (B i : ℝ) ^ 2) l (𝓝 b)) :
    Tendsto (fun i ↦ r i * (M i * (maximumGap (M i) 1 (M i - B i) -
        (M i - 3 * (B i : ℝ))))) l (𝓝 ((8 * b - 2 * a) / 3)) := by
  have hx : Tendsto (fun i ↦ (B i : ℝ) / ((M i : ℝ) - B i)) l (𝓝 0) := by
    have hu := ht.div (ht.const_sub 1) (by norm_num)
    rw [zero_div] at hu
    refine hu.congr' (Eventually.of_forall fun i ↦ ?_)
    have := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos (M i))
    simp only [Pi.div_apply]
    rw [← div_self this.ne', ← sub_div, div_div_div_cancel_right₀ this.ne']
  have hc := ((hb.const_mul 8).sub (ha.const_mul 2)).div_const 3
  have he := ((((hb.sub ha).div_const 3).const_mul 10).mul hx)
  rw [mul_zero] at he
  have hineq := eventually_omissions ht
  have hu := hc.add he
  have hl := hc.sub he
  rw [add_zero] at hu
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [hd, hineq, hr] with i hi hn hr
    have hs := abs_le.mp (maximumGap_omission_error hi hn)
    have h₀ := mul_le_mul_of_nonneg_left hs.1 hr
    have h₁ := mul_le_mul_of_nonneg_left hs.2 hr
    unfold meanDeficit at h₀ h₁
    linarith only [h₀, h₁]

/-- The discrete constant in the second-order term survives for fixed
positive omission count. -/
theorem tendsto_maximumGap_omission_fixed (hd : 0 < d) (hm : Tendsto M l atTop) :
    Tendsto (fun i ↦ M i * (maximumGap (M i) 1 (M i - d) -
        (M i - 3 * (d : ℝ)))) l (𝓝 ((8 * (d : ℝ) ^ 2 - 2) / 3)) := by
  simpa only [one_mul, mul_one] using tendsto_maximumGap_omission_scaled (B := fun _ ↦ d)
    (Eventually.of_forall fun _ ↦ hd)
    ((tendsto_natCast_atTop_atTop.comp hm).const_div_atTop (d : ℝ))
    (Eventually.of_forall fun _ ↦ zero_le_one) tendsto_const_nhds tendsto_const_nhds

/-- Universal coefficient for diverging sublinear omission count. -/
theorem tendsto_maximumGap_omission (hd : Tendsto B l atTop)
    (ht : Tendsto (fun i ↦ (B i : ℝ) / M i) l (𝓝 0)) :
    Tendsto (fun i ↦ M i * (maximumGap (M i) 1 (M i - B i) -
        (M i - 3 * (B i : ℝ))) / (B i : ℝ) ^ 2) l (𝓝 (8 / 3)) := by
  have hp := hd.eventually (eventually_gt_atTop 0)
  have hr : Tendsto (fun i ↦ ((B i : ℝ) ^ 2)⁻¹) l (𝓝 0) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hd).inv_tendsto_atTop.pow 2
  have hb : Tendsto (fun i ↦ ((B i : ℝ) ^ 2)⁻¹ * (B i : ℝ) ^ 2) l (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp] with i hi
    exact (inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hi.ne'))).symm
  have hu := tendsto_maximumGap_omission_scaled hp ht (Eventually.of_forall fun _ ↦ by positivity)
    hr hb
  rw [mul_one, mul_zero, sub_zero] at hu
  exact hu.congr' (Eventually.of_forall fun i ↦ by simp only [div_eq_inv_mul])

/-- Linear loss of three units per omission, even when the count has
no limit. -/
theorem tendsto_gap_loss (hd : ∀ᶠ i in l, 0 < B i)
    (ht : Tendsto (fun i ↦ (B i : ℝ) / M i) l (𝓝 0)) :
    Tendsto (fun i ↦ (M i - maximumGap (M i) 1 (M i - B i)) / (B i : ℝ)) l (𝓝 3) := by
  have hl := (ht.const_mul 4).const_sub 3
  have hu := (ht.const_mul 2).const_sub 3
  rw [mul_zero, sub_zero] at hl hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  all_goals
    filter_upwards [hd, eventually_omissions ht] with i hi hn
    have hp : 0 < (B i : ℝ) := Nat.cast_pos.mpr hi
    have hm := (Nat.cast_pos (α := ℝ)).mpr (NeZero.pos (M i))
    have hs := maximumGap_long (N := M i) (L := M i - B i) (by omega) (by omega)
    simp only [Set.mem_Icc, Nat.cast_sub (show B i ≤ M i by omega), sub_sub_cancel] at hs
    obtain ⟨h₀, h₁⟩ := hs
    field_simp at h₀ h₁ ⊢
    linarith only [h₀, h₁]

end MPSTensor.WState
