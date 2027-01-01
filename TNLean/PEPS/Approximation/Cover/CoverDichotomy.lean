/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.CommonMultiples

/-!
# Competing levels and convergence on all sizes

At each fixed multiplier the spectral estimate allows two alternatives.
The proposed level and the ground level agree to exponential accuracy,
with the same estimate for the tests, or the cover has a substantially
lower energy. This file proves the consequences for sequences. In
particular, only *doubling* has to be checked for lower competing levels.
-/

@[expose] public section

open Filter Topology

namespace TNLean.PEPS.TorusCover

variable {X : Type*} [PseudoMetricSpace X] {E : ℕ → ℝ} {f : ℕ → X} {a p : ℝ}

/-- The threshold a is independent of the multiplier. The error rate
and the size above which it holds may depend on the multiplier. -/
def CoverBounds (E : ℕ → ℝ) (f : ℕ → X) (a : ℝ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ n in atTop,
    a ≤ (k : ℝ) ^ 2 * E n - E (k * n) ∨
      |(k : ℝ) ^ 2 * E n - E (k * n)| ≤ r ^ n ∧ dist (f n) (f (k * n)) ≤ r ^ n

/-- A single limit with a geometric bound on the full sequence. -/
def ExponentialLimit (f : ℕ → X) : Prop :=
  ∃ x r, 0 ≤ r ∧ r < (1 : ℝ) ∧ Tendsto f atTop (𝓝 x) ∧
    ∀ᶠ n in atTop, dist (f n) x ≤ 2 * r ^ n

private theorem CoverBounds.double (h : CoverBounds E f a) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ n in atTop,
      a ≤ 4 * E n - E (2 * n) ∨
        |4 * E n - E (2 * n)| ≤ r ^ n ∧ dist (f n) (f (2 * n)) ≤ r ^ n := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num] using h 2 le_rfl

/-- Energy cannot be appreciably below the thermodynamic prediction. -/
theorem CoverBounds.lower (h : CoverBounds E f a) (ha : 0 < a)
    (hlim : Tendsto (fun n ↦ E n / (n : ℝ) ^ 2) atTop (𝓝 p)) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ n : ℕ in atTop, p * (n : ℝ) ^ 2 ≤ E n + r ^ n := by
  obtain ⟨r, h0, h1, hs⟩ := h.double
  refine ⟨r, h0, h1, energy_lower h0 h1 hlim ?_⟩
  filter_upwards [hs] with n hn
  rcases hn with hn | ⟨hn, _⟩
  · linarith [pow_nonneg h0 n]
  · linarith [(abs_le.mp hn).1]

private theorem scaled_limit {k : ℕ} (hk : 2 ≤ k)
    (he : Tendsto (fun n ↦ E n - p * (n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (k : ℝ) ^ 2 * E n - E (k * n)) atTop (𝓝 0) := by
  have hm : Tendsto (fun n ↦ k * n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ ↦ Nat.le_mul_of_pos_left _ (by omega)) tendsto_id
  have hh := (he.const_mul ((k : ℝ) ^ 2)).sub (he.comp hm)
  rw [mul_zero, sub_zero] at hh
  refine hh.congr' (Eventually.of_forall fun n ↦ ?_)
  simp only [Function.comp_apply, Nat.cast_mul]
  ring

variable [CompleteSpace X]

/-- A mismatch for an unbounded sequence of multipliers is harmless.
Compare each pair of fixed bases only after many doublings. -/
theorem CoverBounds.of_doubling (h : CoverBounds E f a) (ha : 0 < a)
    (hlim : Tendsto (fun n ↦ E n / (n : ℝ) ^ 2) atTop (𝓝 p))
    (hd : ∀ᶠ n in atTop, 4 * E n - E (2 * n) < a) :
    ExponentialLimit f ∧
      ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ n in atTop, |E n - p * (n : ℝ) ^ 2| ≤ r ^ n := by
  obtain ⟨r, h0, h1, hs⟩ := h.double
  have h₂ := (hs.and hd).mono fun n hn ↦ hn.1.resolve_left hn.2.not_ge
  have h₃ := energy_control h0 h1 hlim (h₂.mono fun _ hn ↦ hn.1)
  refine ⟨?_, r, h0, h1, h₃⟩
  have he : Tendsto (fun n ↦ E n - p * (n : ℝ) ^ 2) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [Real.dist_eq, sub_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1) (Eventually.of_forall fun _ ↦ abs_nonneg _) h₃
  have hm (k : ℕ) (hk : 2 ≤ k) :
      Tendsto (fun n ↦ dist (f n) (f (k * n))) atTop (𝓝 0) := by
    obtain ⟨s, h0', h1', hs'⟩ := h k hk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0' h1') (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    filter_upwards [hs', (scaled_limit hk he).eventually (gt_mem_nhds ha)] with n hle hlt
    exact (hle.resolve_left hlt.not_ge).2
  obtain ⟨x, hx, hrate⟩ := common_limit h0 h1 (h₂.mono fun _ hn ↦ hn.2) hm
  exact ⟨x, r, h0, h1, hx, hrate⟩

/-- Eventual *total* excess below any fixed b with 4b < a suffices.
For a frustration-free family one can take b = 0. -/
theorem CoverBounds.of_small_excess (h : CoverBounds E f a) (ha : 0 < a)
    (hlim : Tendsto (fun n ↦ E n / (n : ℝ) ^ 2) atTop (𝓝 p))
    {b : ℝ} (hb : 4 * b < a)
    (he : ∀ᶠ n in atTop, E n - p * (n : ℝ) ^ 2 ≤ b) : ExponentialLimit f := by
  obtain ⟨r, h0, h1, hs⟩ := h.lower ha hlim
  have hm : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun _ ↦ Nat.le_mul_of_pos_left _ (by decide)) tendsto_id
  have hr := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp hm
  refine (h.of_doubling ha hlim ?_).1
  filter_upwards [he, hm.eventually hs, hr.eventually (gt_mem_nhds (sub_pos.mpr hb))]
    with n hn h₂ h₃
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat] at h₂ h₃
  linarith

/-- Failure of full-sequence exponential convergence forces arbitrarily
large squares with a drop of at least a upon doubling. -/
theorem CoverBounds.obstruction (h : CoverBounds E f a) (ha : 0 < a)
    (hlim : Tendsto (fun n ↦ E n / (n : ℝ) ^ 2) atTop (𝓝 p)) (hf : ¬ ExponentialLimit f) :
    ∃ᶠ n in atTop, a ≤ 4 * E n - E (2 * n) := by
  by_contra h'
  exact hf (h.of_doubling ha hlim ((not_frequently.mp h').mono fun _ ↦ lt_of_not_ge)).1

end TNLean.PEPS.TorusCover
