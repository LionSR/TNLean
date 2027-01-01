/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Spectral.Filter.PositiveReplacement
public import QICLean.ManyBody.Dynamics.HeisenbergEvolution
import QICLean.Spectral.Filter.KernelLocality
import QICLean.Spectral.Filter.FilterLocality

/-!
# Comparing filters with different generators

Cut the Hamiltonian first, then apply the filter. This order gives
exactly the same local matrix in every sufficiently large volume.
The estimate integrates a bound on the difference of two evolutions.
-/

@[expose] public section

open Matrix ManyBody SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace TNLean.PEPS.TorusConstraints

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {H K A : Matrix ι ι ℂ} {δ J E Δ e ε c : ℝ}

open MeasureTheory

/-- View the difference as a single real-kernel integral. -/
theorem filter_difference (hδ : 0 < δ) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (A : Matrix ι ι ℂ) :
    filterIntegral 1 δ H A - filterIntegral 1 δ K A =
      ∫ t : ℝ, spectralKernel 1 δ t •
        (heisenbergEvolution H t A - heisenbergEvolution K t A) := by
  unfold filterIntegral
  rw [← integral_sub (integrable_filterIntegrand le_rfl hδ hH A)
    (integrable_filterIntegrand le_rfl hδ hK A)]
  simp only [Complex.coe_smul, heisenbergEvolution, smul_sub]

/-- Uniform comparison, independent of matrix dimension and of the cut.
Only the velocity and the frequency cutoff enter the constants. -/
theorem two_filters (hδ : 0 < δ) {v : ℝ} (hv : 0 < v) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H K A : Matrix ι ι ℂ} {m : ℝ},
        H.IsHermitian → K.IsHermitian → 0 ≤ m →
        (∀ t : ℝ, ‖heisenbergEvolution H t A - heisenbergEvolution K t A‖ ≤
          2 * ‖A‖ * Real.exp (v * |t| - m)) →
        ‖filterIntegral 1 δ H A - filterIntegral 1 δ K A‖ ≤
          C * ‖A‖ * Real.exp (-(c * Real.sqrt m)) := by
  have hC₀ : 0 ≤ kernelDecayConst δ := by
    have h := abs_spectralKernel_le_exp le_rfl hδ 0
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) (Real.exp_pos _)
  obtain ⟨C, c, hC, hc, key⟩ := exists_norm_map_integral_smul_le
    (kernelExponent_pos (p := 1) le_rfl) (kernelExponent_le_one 1)
    hC₀ (kernelDecayRate_pos (p := 1) le_rfl hδ) hv
  refine ⟨4 * C, c, by positivity, hc, ?_⟩
  intro ι _ _ H K A m hH hK hm hp
  have hb (t : ℝ) : ‖heisenbergEvolution H t A - heisenbergEvolution K t A‖ ≤
      2 * ‖A‖ := by
    refine (norm_sub_le _ _).trans_eq ?_
    rw [heisenbergEvolution, heisenbergEvolution, norm_hermitianUnitaryPath_conj hH hH,
      norm_hermitianUnitaryPath_conj hK hK, two_mul]
  rw [filter_difference hδ hH hK]
  have h := key (abs_spectralKernel_le_exp le_rfl hδ)
    (fun t ↦ heisenbergEvolution H t A - heisenbergEvolution K t A)
    (ContinuousLinearMap.id ℝ _) (K := 2 * ‖A‖) (by positivity) hm hb hp
  refine h.trans_eq ?_
  rw [kernelExponent_one, ← Real.sqrt_eq_rpow]
  ring

end TNLean.PEPS.TorusConstraints
