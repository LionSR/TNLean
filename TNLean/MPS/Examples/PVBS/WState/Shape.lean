/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.RangeComparison
public import TNLean.MPS.Examples.PVBS.WStateCubicScaling

/-!
# The macroscopic W gap as a function of the interaction fraction

Take the upper envelope of finite optima divided by the volume, at
all aspect ratios up to `x`. Integer blocking and shortening together
bound the cost of a multiplicative change in the argument. This yields
a continuous envelope without assuming a thermodynamic limit. All
results in this file are project results.
-/

@[expose] public section

noncomputable section

open Filter Real
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L n k : ℕ} [NeZero N] [NeZero n] {x y : ℝ}


/-- Upper envelope of attainable W gaps per site for interaction
fraction at most `x`. We include zero even if the class is empty. -/
def gapShape (x : ℝ) : ℝ :=
  sSup {d : ℝ | d = 0 ∨ ∃ (n : ℕ) (_ : NeZero n) (k : ℕ),
    2 ≤ k ∧ k ≤ n ∧ (k : ℝ) / n ≤ x ∧ d = maximumGap n 1 k / n}

theorem gapShape_le {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (n : ℕ) [NeZero n] (k : ℕ), 2 ≤ k → k ≤ n → (k : ℝ) / n ≤ x → maximumGap n 1 k / n ≤ b) :
    gapShape x ≤ b := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro d (rfl | ⟨n, hn, k, hk, hu, ht, rfl⟩)
  · exact hb
  exact h n k hk hu ht

private theorem cubic_density (hk : 2 ≤ k) (hu : k ≤ n) :
    maximumGap n 1 k / n ≤ ((k : ℝ) / n) ^ 3 := by
  have hn := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos n)
  refine (div_le_div_of_nonneg_right (maximumGap_cubic hk hu).2 hn.le).trans_eq ?_
  rw [div_pow, div_div, pow_succ (n : ℝ) 2]

private theorem shape_bdd (x : ℝ) :
    BddAbove {d : ℝ | d = 0 ∨ ∃ (n : ℕ) (_ : NeZero n) (k : ℕ),
      2 ≤ k ∧ k ≤ n ∧ (k : ℝ) / n ≤ x ∧ d = maximumGap n 1 k / n} := by
  refine ⟨1, ?_⟩
  rintro d (rfl | ⟨n, hn, k, hk, hu, _, rfl⟩)
  · exact zero_le_one
  exact (cubic_density hk hu).trans (pow_le_one₀ (by positivity)
    ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hu)))

theorem gapShape_nonneg (x : ℝ) : 0 ≤ gapShape x := le_csSup (shape_bdd x) (Or.inl rfl)

theorem gapShape_le_one (x : ℝ) : gapShape x ≤ 1 :=
  gapShape_le zero_le_one fun _ _ _ hk hu _ ↦ (cubic_density hk hu).trans
    (pow_le_one₀ (by positivity)
      ((div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr hu)))

theorem le_gapShape (hk : 2 ≤ k) (hu : k ≤ n) (h : (k : ℝ) / n ≤ x) :
    maximumGap n 1 k / n ≤ gapShape x :=
  le_csSup (shape_bdd x) (.inr ⟨n, inferInstance, k, hk, hu, h, rfl⟩)

theorem gapShape_mono : Monotone gapShape := fun _ y h ↦
  gapShape_le (gapShape_nonneg y) fun _ _ _ hk hu ht ↦ le_gapShape hk hu (ht.trans h)

/-- Cubic control up to the origin. -/
theorem gapShape_le_cube (hx : 0 ≤ x) : gapShape x ≤ x ^ 3 :=
  gapShape_le (by positivity) fun _ _ _ hk hu ht ↦ (cubic_density hk hu).trans
    (pow_le_pow_left₀ (by positivity) ht _)

@[simp] theorem gapShape_zero : gapShape 0 = 0 :=
  le_antisymm (by simpa using gapShape_le_cube (x := 0) le_rfl) (gapShape_nonneg _)

@[simp] theorem gapShape_one : gapShape 1 = 1 := by
  refine le_antisymm (gapShape_le_one _) ?_
  simpa [maximumGap_full (show 1 ≤ 2 by decide)] using
    le_gapShape (n := 2) le_rfl le_rfl (x := 1) (by norm_num)

/-- In density units balanced blocking has no prefactor. -/
theorem density_blocks (hk : 2 ≤ k) (hu : k ≤ n) (hL : L ≤ N)
    (hfit : BalancedIntervals.Fits N n k L) :
    maximumGap n 1 k / n ≤ maximumGap N 1 L / N := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos N)
  rw [le_div_iff₀' hp]
  convert maximumGap_blocks hk hu hL hfit using 1
  ring

private theorem aspect_mul (hk : 2 ≤ k) (hu : k ≤ n) (ht : (k : ℝ) / n ≤ y)
    (hy : 0 < y) (q p : ℕ) (hp : 0 < p) (hpq : p ≤ q) (h : (p : ℝ) / q ≤ x) :
    maximumGap n 1 k / n ≤ gapShape (y * x) + 4 * √(2 * (1 - (p : ℝ) / q)) := by
  have hq := hp.trans_le hpq
  have : NeZero q := ⟨hq.ne'⟩
  have hkn : k * q ≤ n * q := Nat.mul_le_mul_right q hu
  have hkq : 2 ≤ k * q := hk.trans (Nat.le_mul_of_pos_right _ hq)
  have hkp : 2 ≤ k * p := hk.trans (Nat.le_mul_of_pos_right _ hp)
  have hl : k * p ≤ k * q := Nat.mul_le_mul_left _ hpq
  have he := density_blocks hk hu hkn (Or.inl ⟨dvd_mul_right _ _, by ring_nf; exact le_rfl⟩)
  have hr : (↑(k * p) : ℝ) / ↑(n * q) ≤ y * x := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
    exact mul_le_mul ht h (by positivity) hy.le
  refine he.trans (le_trans ?_ (add_le_add (le_gapShape hkp (hl.trans hkn) hr) le_rfl))
  have hn : 0 < n := by omega
  rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity), mul_right_comm]
  have he' : 2 * ((↑(k * q) : ℝ) - ↑(k * p)) / ↑(k * q) = 2 * (1 - (p : ℝ) / q) := by
    rw [Nat.cast_mul, Nat.cast_mul]
    have hk' : 0 < k := by omega
    field_simp
  rw [← he']
  exact maximumGap_shortening hl hkq hkn

/-- **Multiplicative modulus.** Blocking the ring by larger and larger
integer factors makes rounding at the shorter range negligible. -/
theorem gapShape_mul (hy : 0 < y) (hx : 0 < x) (hx' : x ≤ 1) :
    gapShape y ≤ gapShape (y * x) + 4 * √(2 * (1 - x)) := by
  apply gapShape_le (add_nonneg (gapShape_nonneg _) (by positivity))
  intro n hn k hk hu ht
  have hq : Tendsto (fun q : ℕ ↦ (⌊x * q⌋₊ : ℝ) / q) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx.le).comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun q : ℕ ↦ gapShape (y * x) +
      4 * √(2 * (1 - (⌊x * q⌋₊ : ℝ) / q))) atTop
      (𝓝 (gapShape (y * x) + 4 * √(2 * (1 - x)))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hq)).sqrt)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 1, hq.eventually (lt_mem_nhds hx)] with q hq' hp
  have hqp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq'
  have h₁ := Nat.floor_le (mul_nonneg hx.le hqp.le)
  have h₂ : 0 < (⌊x * q⌋₊ : ℝ) := (div_pos_iff_of_pos_right hqp).mp hp
  exact aspect_mul hk hu ht hy q _ (Nat.cast_pos.mp h₂)
    (Nat.cast_le.mp (h₁.trans (mul_le_of_le_one_left hqp.le hx'))) ((div_le_iff₀ hqp).mpr h₁)

/-- The envelope majorizes every finite optimum, even at zero range. -/
theorem density_le_gapShape (hL : L ≤ N) :
    maximumGap N 1 L / N ≤ gapShape ((L : ℝ) / N) := by
  by_cases hl : 2 ≤ L
  · exact le_gapShape hl hL le_rfl
  by_cases h : L = N
  · subst L
    rw [maximumGap_full (NeZero.pos N), div_self (Nat.cast_ne_zero.mpr (NeZero.ne N)), gapShape_one]
  have hz : maximumGap N 1 L ≤ 0 := by
    apply maximumGap_le (NeZero.pos N) hL le_rfl
    intro δ hd
    by_cases he : L = 0
    · simpa [he] using hd.le_range (NeZero.pos N) hL
    have hp := hd.1.trans_le (hd.le_maximumGap (NeZero.pos N) hL)
    have := (maximumGap_pos_iff (by decide : 0 < 1) (by omega : 1 < N) hL).mp hp
    omega
  exact (div_nonpos_of_nonpos_of_nonneg hz (Nat.cast_nonneg _)).trans (gapShape_nonneg _)

private theorem sq_change (hy : 0 < y) (h : x ≤ y) :
    (gapShape y - gapShape x) ^ 2 * y ≤ 32 * (y - x) := by
  have hp := sub_nonneg.mpr (gapShape_mono h)
  by_cases hx : x ≤ 0
  · have h₁ : gapShape y - gapShape x ≤ 1 :=
      (sub_le_self _ (gapShape_nonneg x)).trans (gapShape_le_one _)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ hp h₁ (n := 2)) hy.le
    linarith
  have hl := gapShape_mul hy (div_pos (lt_of_not_ge hx) hy) ((div_le_one hy).mpr h)
  rw [mul_div_cancel₀ _ hy.ne'] at hl
  have hu := pow_le_pow_left₀ hp (sub_le_iff_le_add'.mpr hl) 2
  rw [mul_pow, sq_sqrt (by nlinarith [(div_le_one hy).mpr h] : 0 ≤ 2 * (1 - x / y))] at hu
  refine (mul_le_mul_of_nonneg_right hu hy.le).trans_eq ?_
  field_simp
  ring

private theorem change (h : x ≤ y) :
    (gapShape y - gapShape x) ^ 7 ≤ (32 * (y - x)) ^ 3 := by
  have hp := sub_nonneg.mpr (gapShape_mono h)
  rcases le_or_gt y 0 with hy | hy
  · have he := gapShape_mono hy
    rw [gapShape_zero] at he
    rw [show gapShape y - gapShape x = 0 by linarith only [he, hp, gapShape_nonneg x], zero_pow
      (by decide : 7 ≠ 0)]
    have := sub_nonneg.mpr h
    positivity
  have hu := (sub_le_self _ (gapShape_nonneg x)).trans (gapShape_le_cube hy.le)
  calc
    _ = ((gapShape y - gapShape x) ^ 2) ^ 3 * (gapShape y - gapShape x) := by ring
    _ ≤ ((gapShape y - gapShape x) ^ 2) ^ 3 * y ^ 3 := by gcongr
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (sq_change hy h) _

/-- A global Hölder modulus of exponent `3/7`, combining the cubic cost
at the origin with the square-root modulus at positive fractions. -/
theorem gapShape_modulus (x y : ℝ) :
    dist (gapShape x) (gapShape y) ^ 7 ≤ (32 * dist x y) ^ 3 := by
  rcases le_total y x with h | h
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (gapShape_mono h))]
    exact change h
  rw [dist_comm, dist_comm x y, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr (gapShape_mono h))]
  exact change h

theorem uniformContinuous_gapShape : UniformContinuous gapShape := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε he
  refine ⟨min 1 (ε ^ 7) / 32, by positivity, fun {x y} hd ↦ ?_⟩
  have hs : 32 * dist x y < min 1 (ε ^ 7) := (lt_div_iff₀' (by norm_num)).mp hd
  have hu : (32 * dist x y) ^ 3 ≤ 32 * dist x y :=
    pow_le_of_le_one (by positivity) (hs.le.trans (min_le_left _ _)) (by decide)
  exact lt_of_pow_lt_pow_left₀ _ he.le
    ((gapShape_modulus x y).trans_lt (hu.trans_lt (hs.trans_le (min_le_right _ _))))

theorem continuous_gapShape : Continuous gapShape := uniformContinuous_gapShape.continuous

end MPSTensor.WState
