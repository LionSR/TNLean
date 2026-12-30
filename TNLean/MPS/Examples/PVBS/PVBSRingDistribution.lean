/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSRingApproximation
public import TNLean.Algebra.CircleAverages
public import Mathlib.NumberTheory.Real.Irrational
import TNLean.Algebra.SquareDistribution
import TNLean.Algebra.CycleDirichlet
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Distribution of the finite-size correction on PVBS rings

For any fixed irrational phase in turns, the scaled gap correction at
bulk modulus `r` has the limiting distribution of
`2π² (2r / (1 + r²)) U²` for `U` uniform on `[-1/2, 1/2]`. For `r = 1`
this describes the gap itself on the inverse-square scale. Arbitrarily
small coefficients and a positive mean are compatible.
-/

@[expose] public section

open Filter Real
open scoped Topology

namespace MPSTensor

/-- The residual phase of a ring is its distance from an integer
winding, in radians. -/
theorem abs_arg_pvbsCriticalPhase_pow (x : ℝ) (n : ℕ) :
    |(pvbsCriticalPhase x ^ n).arg| = 2 * π * ‖n • (x : UnitAddCircle)‖ := by
  obtain ⟨k, hk⟩ := exists_arg_pvbsCriticalPhase_pow x n
  have h := Complex.abs_arg_le_pi (pvbsCriticalPhase x ^ n)
  rw [hk, abs_mul, abs_of_pos two_pi_pos] at h ⊢
  have h₁ : ((k : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨k, by simp [zsmul_eq_mul]⟩
  have h₂ : ((n * x - k : ℝ) : UnitAddCircle) = n • (x : UnitAddCircle) := by
    rw [AddCircle.coe_sub, h₁, sub_zero, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  rw [← h₂, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr]
  rw [abs_one]
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [h]

/-- Away from exact phase resonances, the radial parameter rescales
the critical gap after subtraction of the bulk energy. -/
theorem pvbsRingGap_radial_identity {r : ℝ} (hr : 0 ≤ r) {x : ℝ} {n : ℕ} (hn : 0 < n)
    (h : pvbsCriticalPhase x ^ n ≠ 1) :
    pvbsRingGap (r * pvbsCriticalPhase x) n - (r - 1) ^ 2 / (1 + r ^ 2) =
      2 * r / (1 + r ^ 2) * pvbsRingGap (pvbsCriticalPhase x) n := by
  have he : ‖(r : ℂ) * pvbsCriticalPhase x‖ = r := by
    rw [norm_mul, norm_pvbsCriticalPhase, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
  have hne : ((r : ℂ) * pvbsCriticalPhase x) ^ n ≠ 1 := by
    intro hz
    have hr' := he.symm.trans (Complex.norm_eq_one_of_pow_eq_one hz hn.ne')
    rw [hr', Complex.ofReal_one, one_mul] at hz
    exact h hz
  rw [pvbsRingGap, ite_eq_right hne, he, pvbsRingGap, ite_eq_right h, norm_pvbsCriticalPhase,
    pvbsBulkGap_eq_one_sub]
  rcases hr.eq_or_lt with hz | hpos
  · simp [← hz]
  rw [mul_pow, ← Complex.ofReal_pow, Complex.arg_ofReal_mul (pow_pos hpos n)]
  ring

private theorem critical_ne_one {x : ℝ} (hx : Irrational x) {n : ℕ} (hn : 0 < n) :
    pvbsCriticalPhase x ^ n ≠ 1 := by
  rw [Ne, pvbsCriticalPhase_pow_eq_one_iff x hn]
  rintro ⟨m, hm⟩
  exact hx.ne_rational m n (by simpa using hm)

/-- Error in the squared-distance law before taking the distributional
limit. The bound is uniform over all nonresonant phases. -/
theorem pvbsRingGap_scaled_error {x : ℝ} {n : ℕ} (hn : 0 < n)
    (h : pvbsCriticalPhase x ^ n ≠ 1) :
    let a := 2 * π ^ 2 * ‖n • (x : UnitAddCircle)‖ ^ 2
    let b := (n : ℝ) ^ 2 * pvbsRingGap (pvbsCriticalPhase x) n
    0 ≤ a - b ∧ a - b ≤ (π ^ 2 / n) ^ 2 / 24 := by
  have ha : 2 * π ^ 2 * ‖n • (x : UnitAddCircle)‖ ^ 2 =
      (pvbsCriticalPhase x ^ n).arg ^ 2 / 2 := by
    rw [← sq_abs (pvbsCriticalPhase x ^ n).arg, abs_arg_pvbsCriticalPhase_pow]
    ring
  dsimp only
  rw [ha, pvbsRingGap, ite_eq_right h, norm_pvbsCriticalPhase,
    show 2 * (1 : ℝ) / (1 + 1 ^ 2) = 1 by norm_num, one_mul]
  obtain ⟨hl, hu⟩ := Real.one_sub_cos_scaled_error (pvbsCriticalPhase x ^ n).arg
    (Nat.cast_pos.mpr hn)
  refine ⟨hl, hu.trans ?_⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_arg_le_pi (pvbsCriticalPhase x ^ n)) 2
  rw [sq_abs] at hsq
  gcongr

private theorem critical_coefficient_le (z : UnitAddCircle) :
    2 * π ^ 2 * ‖z‖ ^ 2 ≤ π ^ 2 / 2 := by
  have ha := AddCircle.norm_le_half_period 1 (x := z) one_ne_zero
  rw [abs_one] at ha
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    (by positivity : 0 ≤ 2 * π ^ 2)).trans_eq (by ring)

private theorem critical_observable_error {x : ℝ} (hx : Irrational x)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ f ((n : ℝ) ^ 2 * pvbsRingGap (pvbsCriticalPhase x) n) -
      f (2 * π ^ 2 * ‖n • (x : UnitAddCircle)‖ ^ 2)) atTop (𝓝 0) := by
  have hu := (isCompact_Icc (a := 0) (b := π ^ 2 / 2)).uniformContinuousOn_of_continuous
    hf.continuousOn
  have ht : Tendsto (fun n : ℕ ↦ (π ^ 2 / n) ^ 2 / 24) atTop (𝓝 0) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (π ^ 2)
    simpa using (h.pow 2).div_const 24
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds hδ)] with n hn hnδ
  have hn' : 0 < n := by omega
  obtain ⟨hl, hb⟩ := pvbsRingGap_scaled_error hn' (critical_ne_one hx hn')
  have hle := critical_coefficient_le (n • (x : UnitAddCircle))
  rw [dist_zero_right, ← dist_eq_norm]
  apply hd _ ⟨mul_nonneg (sq_nonneg _) (pvbsRingGap_pos _ hn).le, (sub_nonneg.mp hl).trans hle⟩
    _ ⟨by positivity, hle⟩
  rw [dist_comm, Real.dist_eq, abs_of_nonneg hl]
  exact hb.trans_lt hnδ

/-- The empirical distribution of the inverse-square coefficient for
any critical ring with an irrational phase. The test function can be
any continuous real observable. -/
theorem tendsto_average_pvbsRingGap_critical {x : ℝ} (hx : Irrational x)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      f ((k : ℝ) ^ 2 * pvbsRingGap (pvbsCriticalPhase x) k))
      atTop (𝓝 (∫ u : ℝ in -(1 / 2)..1 / 2, f (2 * π ^ 2 * u ^ 2))) := by
  let F : UnitAddCircle → ℝ := fun z ↦ f (2 * π ^ 2 * ‖z‖ ^ 2)
  have hF : Continuous F := by unfold F; fun_prop
  have horder : addOrderOf (x : UnitAddCircle) = 0 := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact hx
  have ht := AddCircle.tendsto_average_rotation horder hF
  have hi : (∫ u : ℝ in -(1 / 2)..1 / 2, f (2 * π ^ 2 * u ^ 2)) =
      ∫ z, F z ∂AddCircle.haarAddCircle := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← UnitAddCircle.intervalIntegral_preimage (-(1 / 2)) F,
      show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by norm_num)] at hu
    have ha : |u| ≤ |(1 : ℝ)| / 2 := by rw [abs_one]; exact abs_le.mpr hu
    dsimp only [F]
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr ha, sq_abs]
  rw [hi]
  refine tendsto_of_sub_tendsto_zero _ ht ?_
  simpa only [F, Finset.sum_sub_distrib, mul_sub, Pi.sub_def] using
    (critical_observable_error hx hf).cesaro

/-- Distribution of the finite-size correction at any modulus. Its
entire phase dependence is averaged by the uniform winding variable.
The spectral band velocity rescales the limiting law. -/
theorem tendsto_average_pvbsRingGap_correction {r x : ℝ} (hr : 0 ≤ r) (hx : Irrational x)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      f ((k : ℝ) ^ 2 * (pvbsRingGap (r * pvbsCriticalPhase x) k - (r - 1) ^ 2 / (1 + r ^ 2))))
      atTop (𝓝 (∫ u : ℝ in -(1 / 2)..1 / 2, f (2 * r / (1 + r ^ 2) * (2 * π ^ 2 * u ^ 2)))) := by
  have ht := tendsto_average_pvbsRingGap_critical hx
    (f := fun y ↦ f (2 * r / (1 + r ^ 2) * y)) (by fun_prop)
  refine ht.congr (fun n ↦ ?_)
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp
  rw [pvbsRingGap_radial_identity hr hk (critical_ne_one hx hk), mul_left_comm]

/-- All limiting moments at criticality, including the mean `π²/6`
at order one. -/
theorem tendsto_average_pvbsRingGap_moment {x : ℝ} (hx : Irrational x) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
      ((k : ℝ) ^ 2 * pvbsRingGap (pvbsCriticalPhase x) k) ^ m)
      atTop (𝓝 ((π ^ 2 / 2) ^ m / (2 * (m : ℝ) + 1))) := by
  have hi : (∫ u : ℝ in -(1 / 2)..1 / 2, (2 * π ^ 2 * u ^ 2) ^ m) =
      (π ^ 2 / 2) ^ m / (2 * (m : ℝ) + 1) := by
    simp_rw [mul_pow (2 * π ^ 2), ← pow_mul]
    rw [intervalIntegral.integral_const_mul, integral_pow, pow_succ _ (2 * m),
      pow_succ _ (2 * m), pow_mul, pow_mul, neg_sq]
    push_cast
    rw [show π ^ 2 / 2 = 2 * π ^ 2 * (1 / 2) ^ 2 by ring, mul_pow (2 * π ^ 2)]
    ring
  rw [← hi]
  exact tendsto_average_pvbsRingGap_critical hx (continuous_id'.pow m)

/-- For `0 ≤ t ≤ 1` the fraction of lengths with
`k² Δₖ ≤ t² π² / 2` tends to `t`. -/
theorem tendsto_fraction_pvbsRingGap {x t : ℝ} (hx : Irrational x) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ((Finset.range n).filter fun k : ℕ ↦
      (k : ℝ) ^ 2 * pvbsRingGap (pvbsCriticalPhase x) k ≤ t ^ 2 * π ^ 2 / 2).card)
      atTop (𝓝 t) := by
  rw [show t ^ 2 * π ^ 2 / 2 = 2 * π ^ 2 * (t / 2) ^ 2 by ring]
  exact Real.tendsto_fraction_le_of_average_sq (by positivity : 0 < 2 * π ^ 2)
    (z := fun k : ℕ ↦ (k : ℝ) ^ 2 * pvbsRingGap (pvbsCriticalPhase x) k)
    (fun _ ↦ tendsto_average_pvbsRingGap_critical hx) ht

/-- The exact set of subsequential limits of the scaled critical gaps
at every irrational phase. -/
theorem mapClusterPt_pvbsRingGap_iff {x y : ℝ} (hx : Irrational x) :
    MapClusterPt y atTop (fun k : ℕ ↦
      (k : ℝ) ^ 2 * pvbsRingGap (pvbsCriticalPhase x) k) ↔ y ∈ Set.Icc 0 (π ^ 2 / 2) := by
  constructor
  · intro h
    apply isClosed_Icc.mem_of_mapClusterPt h
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : 0 < n := by omega
    obtain ⟨hl, _⟩ := pvbsRingGap_scaled_error hn' (critical_ne_one hx hn')
    exact ⟨mul_nonneg (sq_nonneg _) (pvbsRingGap_pos _ hn).le, (sub_nonneg.mp hl).trans
      (critical_coefficient_le _)⟩
  intro hy
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨t, hts, ht, hyt⟩ := mem_nhds_iff.mp hs
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_continuous_zero_one_of_isClosed
    ht.isClosed_compl isClosed_singleton (Set.disjoint_singleton_right.mpr (not_not.mpr hyt))
  have he : f y = 1 := hf₁ rfl
  have hi : 0 < ∫ u : ℝ in -(1 / 2)..1 / 2, f (2 * π ^ 2 * u ^ 2) := by
    have hc : Continuous (fun u : ℝ ↦ 2 * π ^ 2 * u ^ 2) := by fun_prop
    have hym : y ∈ Set.Icc (2 * π ^ 2 * (0 : ℝ) ^ 2) (2 * π ^ 2 * (1 / 2) ^ 2) := by
      constructor <;> linarith only [hy.1, hy.2]
    obtain ⟨u, hu, h⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hc.continuousOn hym
    exact intervalIntegral.integral_pos (by norm_num) (f.continuous.comp hc).continuousOn
      (fun _ _ ↦ (hf _).1) ⟨u, ⟨by linarith [hu.1], hu.2⟩, by simpa only [h, he] using
        (show (0 : ℝ) < 1 by norm_num)⟩
  intro h
  have hz : Tendsto (fun k : ℕ ↦ f ((k : ℝ) ^ 2 * pvbsRingGap (pvbsCriticalPhase x) k))
      atTop (𝓝 0) :=
    tendsto_nhds_of_eventually_eq (h.mono fun _ hk ↦ hf₀ (fun h' ↦ hk (hts h')))
  have ht' := tendsto_average_pvbsRingGap_critical hx f.continuous
  exact hi.ne' (tendsto_nhds_unique ht' hz.cesaro)

end MPSTensor
