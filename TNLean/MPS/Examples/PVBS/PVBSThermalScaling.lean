/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSPressure
public import TNLean.Algebra.FermiCosine
import TNLean.MPS.Examples.PVBS.PVBSPeriodicDispersion

/-!
# Low-temperature scaling of the single-species PVBS pressure

With `v = 2r/(1+r²)`, `u = βv` and activation factor `z = exp(-β(1-v))`,
the scaled pressure `√u p/z` has error at most `π⁴√π/(48u)` relative to
the continuum expression `fermiPressure z / z`. The corresponding
finite-volume expressions incur at most another `√u/N`, even in the
activated regime. Subtract the open boundary zero mode before scaling.
-/

@[expose] public section

noncomputable section

open Filter Real ManyBody
open scoped Topology

namespace MPSTensor

variable {β r : ℝ} {N : ℕ}

/-- Inverse temperature times half the bandwidth. Its square root is
the thermal length near the bottom of the band. -/
def pvbsThermalScale (r β : ℝ) : ℝ := β * (2 * r / (1 + r ^ 2))

theorem pvbsActivity_pos (r β : ℝ) : 0 < pvbsActivity r β := exp_pos _

/-- **Uniform crossover estimate.** The error is bounded even after
dividing out the activation factor. -/
theorem pvbsPressure_fermi_error (hu : 0 < pvbsThermalScale r β) :
    let u := pvbsThermalScale r β
    let z := pvbsActivity r β
    |√u * pvbsPressure r β / z - fermiPressure z / z| ≤ π ^ 4 * √π / 48 / u := by
  intro u z
  have hz := pvbsActivity_pos r β
  have he := fermiPressure_cosine_error hz.le (sqrt_pos.mpr hu)
  rw [sq_sqrt hu.le] at he
  have hi (t : ℝ) : log (1 + z * exp (-(u * (1 - cos (π * t))))) =
      pvbsModePressure r β t := by
    unfold z u pvbsActivity pvbsThermalScale pvbsModePressure
    rw [← exp_add]
    congr 3
    ring
  unfold z u at hi
  simp_rw [hi] at he
  rw [div_sub_div_same, abs_div, abs_of_pos hz, div_le_iff₀ hz, div_mul_eq_mul_div,
    le_div_iff₀ hu, mul_comm]
  exact he

private theorem finite_error (hu : 0 < pvbsThermalScale r β) (hN : 2 ≤ N)
    (x : ℝ) (hx : |x - N * pvbsPressure r β| ≤ pvbsActivity r β) :
    let u := pvbsThermalScale r β
    let z := pvbsActivity r β
    |√u * (x / N) / z - fermiPressure z / z| ≤ √u / N + π ^ 4 * √π / 48 / u := by
  intro u z
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hz : 0 < z := pvbsActivity_pos r β
  refine (abs_sub_le _ (√u * pvbsPressure r β / z) _).trans
    (add_le_add ?_ (pvbsPressure_fermi_error hu))
  rw [div_sub_div_same, ← mul_sub, div_sub' hn.ne', abs_div, abs_mul, abs_div, abs_of_pos hn,
    abs_of_pos hz, abs_of_nonneg (sqrt_nonneg _)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hx hn.le) (sqrt_nonneg u)) hz.le).trans_eq (by field_simp; rfl)

/-- **Joint finite-size and temperature estimate.** The two errors
are additive, with constants independent of the hopping and phase. -/
theorem pvbs_finite_fermi_error [NeZero N] (q : ℂ) (hN : 2 ≤ N)
    (hβ : 0 ≤ β) (hu : 0 < pvbsThermalScale ‖q‖ β) :
    let u := pvbsThermalScale ‖q‖ β
    let z := pvbsActivity ‖q‖ β
    let O := gibbsTrace (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian β
    let R := gibbsTrace (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian β
    |√u * ((log O - log 2) / N) / z - fermiPressure z / z| ≤ √u / N + π ^ 4 * √π / 48 / u ∧
    |√u * (log R / N) / z - fermiPressure z / z| ≤ √u / N + π ^ 4 * √π / 48 / u :=
  let h := pvbs_pressure_errors_le_activity q hN hβ
  ⟨finite_error hu hN _ h.1, finite_error hu hN _ h.2⟩

variable {ι : Type*} {l : Filter ι} {z : ℝ}

/-- Bulk crossover for any convergent activity, including zero. -/
theorem tendsto_pvbsPressure_fermi {a b : ι → ℝ}
    (hu : Tendsto (fun i ↦ pvbsThermalScale (a i) (b i)) l atTop) (hz : 0 ≤ z)
    (ha : Tendsto (fun i ↦ pvbsActivity (a i) (b i)) l (𝓝 z)) :
    Tendsto (fun i ↦ √(pvbsThermalScale (a i) (b i)) * pvbsPressure (a i) (b i) /
      pvbsActivity (a i) (b i)) l (𝓝 (fermiPressureRatio z)) := by
  refine (tendsto_fermiPressureRatio (fun i ↦ pvbsActivity_pos (a i) (b i)) hz ha).congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    (hu.const_div_atTop (π ^ 4 * √π / 48))
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with i hi
  rw [dist_comm, Real.dist_eq]
  exact pvbsPressure_fermi_error hi

/-- Finite-volume crossover whenever the thermal length is negligible
compared with the system size. No restriction on the boundary phase or
rate of decay of the activation factor is needed. -/
theorem tendsto_pvbs_finite_fermi {n : ι → ℕ} [∀ i, NeZero (n i)] (hn : Tendsto n l atTop)
    {q : ι → ℂ} {b : ι → ℝ} (hb : ∀ᶠ i in l, 0 ≤ b i)
    (hu : Tendsto (fun i ↦ pvbsThermalScale ‖q i‖ (b i)) l atTop)
    (hs : Tendsto (fun i ↦ √(pvbsThermalScale ‖q i‖ (b i)) / n i) l (𝓝 0))
    (hz : 0 ≤ z) (ha : Tendsto (fun i ↦ pvbsActivity ‖q i‖ (b i)) l (𝓝 z)) :
    Tendsto (fun i ↦ √(pvbsThermalScale ‖q i‖ (b i)) *
      ((log (gibbsTrace (parentChainInteraction (pvbsTensor (q i)) 2 (n i)).hamiltonian (b i)) -
        log 2) / n i) / pvbsActivity ‖q i‖ (b i)) l (𝓝 (fermiPressureRatio z)) ∧
    Tendsto (fun i ↦ √(pvbsThermalScale ‖q i‖ (b i)) *
      (log (gibbsTrace (parentRingInteraction (pvbsTensor (q i)) 2 (n i)).hamiltonian (b i)) /
        n i) / pvbsActivity ‖q i‖ (b i)) l (𝓝 (fermiPressureRatio z)) := by
  have h := tendsto_fermiPressureRatio (fun i ↦ pvbsActivity_pos ‖q i‖ (b i)) hz ha
  have he := hs.add (hu.const_div_atTop (π ^ 4 * √π / 48))
  rw [zero_add] at he
  have hf := (hn.eventually (eventually_ge_atTop 2)).and
    (hb.and (hu.eventually (eventually_gt_atTop 0)))
  constructor <;> apply h.congr_dist <;>
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ he <;>
    filter_upwards [hf] with i hi <;> rw [dist_comm, Real.dist_eq]
  · exact (pvbs_finite_fermi_error (q i) hi.1 hi.2.1 hi.2.2).1
  · exact (pvbs_finite_fermi_error (q i) hi.1 hi.2.1 hi.2.2).2

/-- The gapless pressure vanishes as `1 / √β` with the full
Fermi–Dirac prefactor. -/
theorem tendsto_pvbsPressure_critical :
    Tendsto (fun β ↦ √β * pvbsPressure 1 β) atTop (𝓝 (fermiPressure 1)) := by
  have h := tendsto_pvbsPressure_fermi (a := fun _ : ℝ ↦ 1) (b := id) (l := atTop)
    (by norm_num [pvbsThermalScale]; exact tendsto_id) zero_le_one
    (by norm_num [pvbsActivity])
  norm_num [pvbsThermalScale, pvbsActivity, fermiPressureRatio] at h
  exact h

/-- At positive hopping away from criticality, the pressure has both
the activated exponential and the inverse-square-root prefactor. -/
theorem tendsto_pvbsPressure_gapped (hr : 0 < r) (hne : r ≠ 1) :
    Tendsto (fun β ↦ √(pvbsThermalScale r β) * pvbsPressure r β /
      exp (-β * ((r - 1) ^ 2 / (1 + r ^ 2)))) atTop (𝓝 (1 / √(2 * π))) := by
  have hm : 0 < 1 - 2 * r / (1 + r ^ 2) := by
    rw [← pvbsBulkGap_eq_one_sub]
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
  have hh : Tendsto (fun β ↦ pvbsActivity r β) atTop (𝓝 0) := by
    unfold pvbsActivity
    simp_rw [neg_mul]
    exact tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr (tendsto_id.atTop_mul_const hm))
  have h := tendsto_pvbsPressure_fermi (a := fun _ : ℝ ↦ r) (b := id) (l := atTop)
    (tendsto_id.atTop_mul_const (by positivity)) le_rfl hh
  simpa only [pvbsBulkGap_eq_one_sub, pvbsActivity, id_eq, fermiPressureRatio, ite_true] using h

/-- At zero hopping the band is flat, and the formula is elementary. -/
theorem pvbsPressure_zero (β : ℝ) : pvbsPressure 0 β = log (1 + exp (-β)) := by
  simp [pvbsPressure, pvbsModePressure]

end MPSTensor
