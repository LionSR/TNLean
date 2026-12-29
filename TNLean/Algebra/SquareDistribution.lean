/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# From continuous averages to proportions below a threshold

If a sequence has the distribution of a positive multiple of the
square of a uniform variable on the centred unit interval, the exact
limiting fraction below any threshold in its support is a square root.
This includes both endpoints without assumptions on the initial terms.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

namespace Real

private def below (a y : ℝ) : ℝ := if y ≤ a then 1 else 0

private theorem integral_below_sq {c t : ℝ} (hc : 0 < c) (ht : t ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun u ↦ below (c * (t / 2) ^ 2) (c * u ^ 2)) volume
      (-(1 / 2 : ℝ)) (1 / 2) ∧
    (∫ u : ℝ in -(1 / 2)..1 / 2, below (c * (t / 2) ^ 2) (c * u ^ 2)) = t := by
  have he : (fun u : ℝ ↦ below (c * (t / 2) ^ 2) (c * u ^ 2)) =
      (Icc (-(t / 2)) (t / 2)).indicator 1 := by
    funext u
    simp only [below, mul_le_mul_iff_right₀ hc, sq_le_sq,
      abs_of_nonneg (div_nonneg ht.1 zero_le_two), abs_le,
      indicator_apply, mem_Icc, Pi.one_apply]
  have hsub : Icc (-(t / 2)) (t / 2) ⊆ Icc (-(1 / 2 : ℝ)) (1 / 2) :=
    Icc_subset_Icc (by linarith [ht.2]) (by linarith [ht.2])
  rw [he, intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
  constructor
  · exact (integrableOn_const (C := (1 : ℝ))).indicator measurableSet_Icc
  · rw [integral_indicator_one measurableSet_Icc, Measure.real, Measure.restrict_apply
      measurableSet_Icc, inter_eq_self_of_subset_left hsub]
    change volume.real (Icc (-(t / 2)) (t / 2)) = t
    rw [Real.volume_real_Icc, max_eq_left (by linarith [ht.1])]
    ring

private def fraction (z : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, below a (z k)

private theorem fraction_between {c : ℝ} (hc : 0 < c) {z : ℕ → ℝ}
    (hz : ∀ f : ℝ → ℝ, Continuous f → Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (z k))
      atTop (𝓝 (∫ u : ℝ in -(1 / 2)..1 / 2, f (c * u ^ 2))))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ v : ℕ → ℝ, ∃ l ∈ Icc a b, Tendsto v atTop (𝓝 l) ∧
      ∀ n, fraction z (c * (a / 2) ^ 2) n ≤ v n ∧ v n ≤ fraction z (c * (b / 2) ^ 2) n := by
  let A := c * (a / 2) ^ 2
  let B := c * (b / 2) ^ 2
  have hlt : A < B := by unfold A B; gcongr
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_Ici isClosed_Iic (Ici_disjoint_Iic.mpr hlt.not_ge)
  have hlo (y : ℝ) : below A y ≤ f y := by
    unfold below
    split
    · exact (hf₁ (by assumption)).symm.le
    · exact (hf y).1
  have hhi (y : ℝ) : f y ≤ below B y := by
    unfold below
    split
    · exact (hf y).2
    · next h => exact (hf₀ (le_of_not_ge h)).le
  refine ⟨_, _, ?_, hz f f.continuous, fun n ↦
    ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hlo (z k)) (by positivity),
     mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hhi (z k)) (by positivity)⟩⟩
  obtain ⟨h₁, e₁⟩ := integral_below_sq hc ⟨ha, hab.le.trans hb⟩
  obtain ⟨h₂, e₂⟩ := integral_below_sq hc ⟨ha.trans hab.le, hb⟩
  have hi : IntervalIntegrable (fun u ↦ f (c * u ^ 2)) volume (-(1 / 2 : ℝ)) (1 / 2) :=
    (show Continuous (fun u ↦ f (c * u ^ 2)) by fun_prop).intervalIntegrable _ _
  exact ⟨e₁.ge.trans (intervalIntegral.integral_mono_on (by norm_num) h₁ hi (fun _ _ ↦ hlo _)),
    (intervalIntegral.integral_mono_on (by norm_num) hi h₂ (fun _ _ ↦ hhi _)).trans e₂.le⟩

/-- Quantiles of a limiting squared uniform law. Thresholds at the two
endpoints correspond to densities zero and one. -/
theorem tendsto_fraction_le_of_average_sq {c : ℝ} (hc : 0 < c) {z : ℕ → ℝ}
    (hz : ∀ f : ℝ → ℝ, Continuous f → Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (z k))
      atTop (𝓝 (∫ u : ℝ in -(1 / 2)..1 / 2, f (c * u ^ 2))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
      ((Finset.range n).filter fun k ↦ z k ≤ c * (t / 2) ^ 2).card)
      atTop (𝓝 t) := by
  suffices Tendsto (fraction z (c * (t / 2) ^ 2)) atTop (𝓝 t) by
    unfold fraction at this
    simpa only [below, Finset.sum_boole] using this
  rw [tendsto_order]
  constructor
  · intro y hy
    by_cases hy₀ : y < 0
    · exact Eventually.of_forall fun n ↦ hy₀.trans_le (by
        simp only [fraction, below, Finset.sum_boole]; positivity)
    obtain ⟨a, hya, hat⟩ := exists_between hy
    obtain ⟨v, l, hl, hv, he⟩ := fraction_between hc hz (by linarith) hat ht.2
    exact (hv.eventually_const_lt (hya.trans_le hl.1)).mono fun n hn ↦ hn.trans_le (he n).2
  · intro y hy
    by_cases hy₁ : 1 < y
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply lt_of_le_of_lt _ hy₁
      simp only [fraction, below, Finset.sum_boole, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < n),
        mul_one, Nat.cast_le]
      exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
    obtain ⟨b, htb, hby⟩ := exists_between hy
    obtain ⟨v, l, hl, hv, he⟩ := fraction_between hc hz ht.1 htb (by linarith)
    exact (hv.eventually_lt_const (hl.2.trans_lt hby)).mono fun n hn ↦ (he n).1.trans_lt hn

end Real
