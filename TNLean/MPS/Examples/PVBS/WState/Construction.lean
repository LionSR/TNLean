/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Dispersion
public import TNLean.MPS.Examples.PVBS.WState.Comparison
public import TNLean.MPS.Examples.PVBS.DickeMaximum
public import TNLean.MPS.Examples.PVBS.DickeRewardCriterion

/-!
# An asymptotically optimal W interaction at arbitrary range

The complement of the local reward is a positive contraction on
a single length-`L` window. The sum of its translates selects the
uniform one-particle line with a gap of at least `Γ π² / (N+5L)²`,
where `Γ` is the positive eigenvalue of the squared-distance kernel.
This is a project result.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion Fin.CommRing IntervalDispersion
open scoped ComplexOrder MatrixOrder Real

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

local notation "R" => windowReward N L
local notation "H" => LocalInteraction.hamiltonian (Interaction.translationInvariant N R)
local notation "P" => stateProjection (Fin N) 1
local notation "w" => vacuumWeight N L
local notation "δ" => loss L (frequency N L)

/-- Sharp reward comparison. The vacuum saturates the scalar part. -/
theorem hamiltonian_windowReward_le (hL : 2 ≤ L) (hN : L ≤ N) :
    H ≤ (N * w) • (1 : Matrix _ _ ℂ) + δ • P := by
  exact le_of_numberSector_reward (weight_translationInvariant hN (windowReward_weight N L))
    (numberSector_one_windowReward_le hL hN)
    (fun _ _ h ↦ numberSector_windowReward_le hL hN h)

/-- Explicit repeated contraction selecting the W line, with a gap
achieved against the vacuum. -/
theorem realizesGap_windowReward (hL : 2 ≤ L) (hN : L ≤ N) :
    (Interaction.translationInvariant N (1 - R)).RealizesGap (amplitude (Fin N) 1)
      ((N : ℝ) - (N * w + δ)) δ := by
  exact realizesGap_of_reward (by omega) hN (loss_frequency_pos hL hN)
    (windowReward_bounds hL hN) (windowReward_mul_stateProjection hL hN)
    (hamiltonian_windowReward_le hL hN)

/-- Finite lower bound for arbitrary ranges and ring lengths,
with the optimal leading coefficient at sublinear range. -/
theorem maximumGap_lower (hL : 2 ≤ L) (hN : L ≤ N) :
    stiffness L * (π / ((N : ℝ) + 5 * L)) ^ 2 ≤ maximumGap N 1 L :=
  (loss_frequency_lower hL hN).trans
    ((admitsGap_of_translationInvariant hN (loss_frequency_pos hL hN)
      (realizesGap_windowReward hL hN)).le_maximumGap (by omega) hN)

end MPSTensor.WState
