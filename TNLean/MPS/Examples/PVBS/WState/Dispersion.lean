/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Fourier
public import TNLean.MPS.Examples.PVBS.WState.Reward

/-!
# Dispersion of the quadratic window reward

At every nonzero momentum the Fourier loss dominates the excess
reward of the uniform mode over the vacuum. This handles the one
sector in which no other particle is available to pin.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing IntervalDispersion
open scoped ComplexOrder MatrixOrder Real

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

local notation "R" => windowReward N L
local notation "H" => LocalInteraction.hamiltonian (Interaction.translationInvariant N R)
local notation "P" => stateProjection (Fin N) 1
local notation "w" => vacuumWeight N L
local notation "δ" => loss L (frequency N L)

private theorem profile_symbol (hL : 2 ≤ L) (t : ℝ) :
    (∑ i : Fin L, ∑ j : Fin L, ((profile i * profile j : ℝ) : ℂ) *
      Complex.exp ((-(t * (coord j - coord i)) : ℝ) * Complex.I)) =
        ((mass L ^ 2 - loss L t : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg, Complex.ofReal_re, mass_sq_sub_loss hL t]
  · simp only [Complex.im_sum, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg, mul_neg, sum_neg_distrib, sum_sin_eq_zero, Complex.ofReal_im, neg_zero]

/-- Exact one-particle dispersion of the reward, relative to its vacuum value. -/
theorem siteMatrix_windowReward_wave (hL : 2 ≤ L) (hN : L ≤ N) (m : Fin N) :
    siteMatrix H *ᵥ pvbsSiteWave N m =
      ((N * w + δ - loss L (ringMomentum m) : ℝ) : ℂ) • pvbsSiteWave N m := by
  rw [siteMatrix_translationInvariant_wave hN (windowReward_weight N L)]
  have hs (i j : Fin L) : siteMatrix R i j = (profile i * profile j : ℝ) :=
    windowReward_singleDown N i j
  simp only [windowReward_vacuum, hs, profile_symbol hL]
  congr 1
  have he : ((L * w : ℝ) : ℂ) = ((mass L ^ 2 - δ : ℝ) : ℂ) :=
    congrArg Complex.ofReal (vacuumWeight_mul N hL)
  push_cast at he ⊢
  linear_combination -he

theorem windowReward_mul_stateProjection (hL : 2 ≤ L) (hN : L ≤ N) :
    H * P = (N * w + δ) • P := by
  apply mul_stateProjection_one_of_siteMatrix
    (weight_translationInvariant hN (windowReward_weight N L))
  have he := siteMatrix_windowReward_wave hL hN 0
  have hz : pvbsSiteWave N 0 = fun _ ↦ 1 := by funext x; simp [pvbsSiteWave]
  funext x
  simpa [hz, ringMomentum, loss] using congrFun he x

/-- On the one-particle block only the uniform wave can improve
on the vacuum value. -/
theorem numberSector_one_windowReward_le (hL : 2 ≤ L) (hN : L ≤ N) :
    numberSector H 1 ≤ numberSector ((N * w) • (1 : Matrix _ _ ℂ) + δ • P) 1 := by
  have hh := (nonneg_iff_posSemidef.mp (windowReward_bounds hL hN).1).isHermitian
  refine numberSector_one_le_of_waves (Interaction.isHermitian_hamiltonian
    (Interaction.isHermitian_translationInvariant_term hh))
    (p := fun m ↦ N * w + δ - loss L (ringMomentum m)) (siteMatrix_windowReward_wave hL hN)
    ?_ (fun m hm ↦ ?_)
  · simp [loss, ringMomentum]
  exact sub_le_iff_le_add.mpr (add_le_add_right (loss_frequency_le_momentum hL hN hm) _)

end MPSTensor.WState
