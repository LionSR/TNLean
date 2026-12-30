/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSThermal
public import TNLean.Algebra.AntitoneGrid

/-!
# Uniform thermodynamic pressure of the single-species PVBS model

For either boundary condition the error in the total log partition
function is at most `log 2`. This holds even if the temperature and the
complex hopping vary arbitrarily with volume. The open estimate is
one-sided and retains the two endpoint values of the integrand.
-/

@[expose] public section

noncomputable section

open Filter Real ManyBody ManyBody.Fermion
open scoped ComplexOrder Topology

namespace MPSTensor

variable {N : ℕ} {r β : ℝ}

/-- Logarithmic contribution of one fermion with momentum `π t`. -/
def pvbsModePressure (r β t : ℝ) : ℝ :=
  log (1 + exp (-β * (1 - 2 * r / (1 + r ^ 2) * cos (π * t))))

/-- Limiting log partition function per site. -/
def pvbsPressure (r β : ℝ) : ℝ := ∫ t : ℝ in 0..1, pvbsModePressure r β t

theorem continuous_pvbsModePressure (r β : ℝ) : Continuous (pvbsModePressure r β) := by
  unfold pvbsModePressure
  exact Continuous.log (by fun_prop) (fun _ ↦ by positivity)

theorem pvbsModePressure_bounds (hr : 0 ≤ r) (hβ : 0 ≤ β) (t : ℝ) :
    0 ≤ pvbsModePressure r β t ∧ pvbsModePressure r β t ≤ log 2 := by
  have hv : 2 * r / (1 + r ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [sq_nonneg (r - 1)]
  have hE : 0 ≤ 1 - 2 * r / (1 + r ^ 2) * cos (π * t) :=
    sub_nonneg.mpr ((mul_le_of_le_one_right (by positivity) (cos_le_one _)).trans hv)
  unfold pvbsModePressure
  refine ⟨log_nonneg (le_add_of_nonneg_right (exp_pos _).le),
    log_le_log (by positivity) ?_⟩
  linarith only [exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hE)]

theorem antitoneOn_pvbsModePressure (hr : 0 ≤ r) (hβ : 0 ≤ β) :
    AntitoneOn (pvbsModePressure r β) (Set.Icc 0 1) := by
  intro s hs t ht h
  have hc := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hs.1)
    (mul_le_of_le_one_right pi_pos.le ht.2) (mul_le_mul_of_nonneg_left h pi_pos.le)
  exact log_le_log (by positivity) (add_le_add_right (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * r / (1 + r ^ 2))) 1)
        (neg_nonpos.mpr hβ))) 1)

/-- The log partition function consists of the boundary zero mode
and a sum over the interior grid. -/
theorem log_gibbsTrace_parentChainInteraction_pvbs (q : ℂ) (hN : 2 ≤ N) (β : ℝ) :
    log (gibbsTrace (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian β) =
      log 2 + ∑ i : Fin (N - 1), pvbsModePressure ‖q‖ β (((i.val : ℝ) + 1) / N) := by
  rw [gibbsTrace_parentChainInteraction_pvbs q hN, modeProduct,
    log_mul (by norm_num) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity),
    log_prod (fun _ _ ↦ by positivity)]
  simp [pvbsModePressure, pvbsOpenDispersion, mul_div_assoc]

/-- Open boundary correction, with both endpoint terms. -/
theorem pvbs_open_pressure_bounds (q : ℂ) (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    let d := log (gibbsTrace (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian β) -
      N * pvbsPressure ‖q‖ β
    log 2 - pvbsModePressure ‖q‖ β 0 ≤ d ∧ d ≤ log 2 - pvbsModePressure ‖q‖ β 1 := by
  have h := (antitoneOn_pvbsModePressure (norm_nonneg q) hβ).sum_interior_grid_bounds
    (show 0 < N by omega)
  dsimp only [pvbsPressure]
  rw [log_gibbsTrace_parentChainInteraction_pvbs q hN]
  constructor <;> linarith only [h.1, h.2]

/-- Uniform finite-size bound on the open total pressure. -/
theorem pvbs_open_pressure_error (q : ℂ) (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    let d := log (gibbsTrace (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian β) -
      N * pvbsPressure ‖q‖ β
    0 ≤ d ∧ d ≤ log 2 :=
  let h := pvbs_open_pressure_bounds q hN hβ
  ⟨le_trans (sub_nonneg.mpr (pvbsModePressure_bounds (norm_nonneg q) hβ 0).2) h.1,
    h.2.trans (sub_le_self _ (pvbsModePressure_bounds (norm_nonneg q) hβ 1).1)⟩

/-- The periodic correction is at most the variation of the integrand.
It vanishes for a flat band or at infinite temperature. -/
theorem pvbs_ring_pressure_variation [NeZero N] (q : ℂ) (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    |log (gibbsTrace (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian β) -
      N * pvbsPressure ‖q‖ β| ≤ pvbsModePressure ‖q‖ β 0 - pvbsModePressure ‖q‖ β 1 := by
  have h := pvbs_gibbsTrace_shifted q hN hβ
  have hO := gibbsTrace_pos
    (posSemidef_hamiltonian_parentChainInteraction (pvbsTensor q) 2 N).isHermitian β
  have hR := gibbsTrace_pos
    (posSemidef_hamiltonian_parentRingInteraction (pvbsTensor q) 2 N).isHermitian β
  have hl := log_le_log (mul_pos (add_pos zero_lt_one (exp_pos _)) hO) h.1
  have hu := log_le_log (mul_pos zero_lt_two hR) h.2
  rw [log_mul (by positivity) hO.ne', log_mul (by norm_num) hR.ne'] at hl
  rw [log_mul (by norm_num) hR.ne', log_mul (by positivity) hO.ne'] at hu
  have he := pvbs_open_pressure_bounds q hN hβ
  simp only [pvbsModePressure, mul_zero, mul_one, cos_zero, cos_pi, mul_neg_one, sub_neg_eq_add]
    at he ⊢
  exact abs_le.mpr ⟨by linarith only [hl, he.1], by linarith only [hu, he.2]⟩

/-- Uniform finite-size bound on the periodic total pressure, including
all hopping phases and both ground-space multiplicities. -/
theorem pvbs_ring_pressure_error [NeZero N] (q : ℂ) (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    |log (gibbsTrace (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian β) -
      N * pvbsPressure ‖q‖ β| ≤ log 2 := by
  refine (pvbs_ring_pressure_variation q hN hβ).trans ?_
  exact (sub_le_self _ (pvbsModePressure_bounds (norm_nonneg q) hβ 1).1).trans
    (pvbsModePressure_bounds (norm_nonneg q) hβ 0).2

/-- The activation factor at the bottom of the band. -/
def pvbsActivity (r β : ℝ) : ℝ := exp (-β * (1 - 2 * r / (1 + r ^ 2)))

/-- After removing the open zero mode, both finite-size errors carry
the activation factor, uniformly down to zero temperature. -/
theorem pvbs_pressure_errors_le_activity [NeZero N] (q : ℂ) (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) :
    |log (gibbsTrace (parentChainInteraction (pvbsTensor q) 2 N).hamiltonian β) - log 2 -
      N * pvbsPressure ‖q‖ β| ≤ pvbsActivity ‖q‖ β ∧
    |log (gibbsTrace (parentRingInteraction (pvbsTensor q) 2 N).hamiltonian β) -
      N * pvbsPressure ‖q‖ β| ≤ pvbsActivity ‖q‖ β := by
  have hp : pvbsModePressure ‖q‖ β 0 ≤ pvbsActivity ‖q‖ β := by
    simp only [pvbsModePressure, mul_zero, cos_zero, mul_one, pvbsActivity]
    exact (log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  have ht := (pvbsModePressure_bounds (norm_nonneg q) hβ 1).1
  have ho := pvbs_open_pressure_bounds q hN hβ
  refine ⟨le_trans (abs_le.mpr ⟨?_, ?_⟩) hp,
    (pvbs_ring_pressure_variation q hN hβ).trans ((sub_le_self _ ht).trans hp)⟩
  · linarith only [ho.1]
  · linarith only [ho.2, ht, (pvbsModePressure_bounds (norm_nonneg q) hβ 0).1]

private theorem tendsto_pressure_aux {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (x y : ℕ → ℝ) (h : ∀ i, 2 ≤ n i → |x i - n i * y i| ≤ log 2) :
    Tendsto (fun i ↦ x i / n i - y i) atTop (𝓝 0) := by
  have h0 := (tendsto_natCast_atTop_atTop.comp hn).const_div_atTop (log 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ h0
  filter_upwards [hn.eventually (eventually_ge_atTop 2)] with i hi
  have hp : 0 < (n i : ℝ) := Nat.cast_pos.mpr (by omega)
  change |x i / n i - y i| ≤ log 2 / n i
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (h i hi) hp.le

/-- Both pressures per site approach the bulk formula along *any*
sequence of complex hoppings and temperatures, with volume tending
to infinity. The parameters need not converge. -/
theorem tendsto_pvbs_pressure_errors {n : ℕ → ℕ} [∀ i, NeZero (n i)] (hn : Tendsto n atTop atTop)
    (q : ℕ → ℂ) {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) :
    Tendsto (fun i ↦ log (gibbsTrace
      (parentChainInteraction (pvbsTensor (q i)) 2 (n i)).hamiltonian (b i)) / n i -
        pvbsPressure ‖q i‖ (b i)) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ log (gibbsTrace
      (parentRingInteraction (pvbsTensor (q i)) 2 (n i)).hamiltonian (b i)) / n i -
        pvbsPressure ‖q i‖ (b i)) atTop (𝓝 0) := by
  constructor
  · apply tendsto_pressure_aux hn
    intro i hi
    have h := pvbs_open_pressure_error (q i) hi (hb i)
    exact (abs_of_nonneg h.1).trans_le h.2
  · exact tendsto_pressure_aux hn _ _ (fun i hi ↦ pvbs_ring_pressure_error (q i) hi (hb i))

/-- Thermodynamic limit in either geometry. The phase of the hopping
does not enter the limiting pressure. -/
theorem tendsto_pvbs_pressure {n : ℕ → ℕ} [∀ i, NeZero (n i)] (hn : Tendsto n atTop atTop)
    (q : ℂ) (hβ : 0 ≤ β) :
    Tendsto (fun i ↦ log (gibbsTrace
      (parentChainInteraction (pvbsTensor q) 2 (n i)).hamiltonian β) / n i)
        atTop (𝓝 (pvbsPressure ‖q‖ β)) ∧
    Tendsto (fun i ↦ log (gibbsTrace
      (parentRingInteraction (pvbsTensor q) 2 (n i)).hamiltonian β) / n i)
        atTop (𝓝 (pvbsPressure ‖q‖ β)) := by
  have h := tendsto_pvbs_pressure_errors hn (fun _ ↦ q) (b := fun _ ↦ β) (fun _ ↦ hβ)
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [norm_zero] using h.1.norm),
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [norm_zero] using h.2.norm)⟩

end MPSTensor
