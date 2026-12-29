/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.SineComparison
public import TNLean.MPS.Examples.PVBS.WState.UniformDispersion
public import TNLean.Algebra.IntervalUniform
public import TNLean.MPS.Examples.PVBS.DickeMaximum

/-!
# Uniform W construction with an unshifted sine

At any interaction length `2 ≤ L ≤ N` a vacuum weight given by
the squared normalized Fourier sum at frequency `π/N` suffices.
Every particle number is controlled at this weight, with the
vacuum realizing the separation. This is a project result.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke IntervalDispersion Real

variable {N L : ℕ} [NeZero N]

local notation "w" => uniformWeight N L
local notation "R" => layerReward (Fin L) (singleProfile w)

/-- A positive contraction with a gap equal to the explicit
difference between the W and vacuum energies. -/
theorem realizesGap_uniform (hL : 2 ≤ L) (hN : L ≤ N) :
    (Interaction.translationInvariant N (1 - R)).RealizesGap
      (amplitude (Fin N) 1) ((N : ℝ) - (N * w + uniformGap N L)) (uniformGap N L) := by
  have hl : 0 < L := by omega
  have hw : w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨uniformWeight_nonneg _ _, (uniformWeight_lt_one hL hN).le⟩
  refine realizesGap_of_reward (NeZero.pos N) hN (uniformGap_pos hL hN)
    (layerReward_bounds (singleProfile_mem hw))
    (layerReward_mul_stateProjection hN (windowScore_single_one hN _)) ?_
  exact le_of_numberSector_reward (weight_translationInvariant hN (layerReward_weight _))
    (numberSector_single_one_le_of_wave hl hN hw (fun _ ↦ norm_windowWave_sq_le hl hN))
    (fun _ _ h ↦ numberSector_uniform_le hN hw.2 h)

/-- Lower bound without a boundary shift, any system size. -/
theorem uniformGap_le_maximumGap (hL : 2 ≤ L) (hN : L ≤ N) :
    uniformGap N L ≤ maximumGap N 1 L :=
  (admitsGap_of_translationInvariant hN (uniformGap_pos hL hN) (realizesGap_uniform hL hN))
    |>.le_maximumGap (by omega) hN

/-- Lower bound directly in terms of the second and fourth
displacement moments. -/
theorem maximumGap_uniform_lower (hL : 2 ≤ L) (hN : L ≤ N) :
    π ^ 2 / 12 * (1 - 1 / (L : ℝ) ^ 2) *
      (1 - (2 * (L : ℝ) ^ 2 - 3) * (π / N) ^ 2 / 60) * ((L : ℝ) ^ 3 / (N : ℝ) ^ 2) ≤
      maximumGap N 1 L := by
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine le_trans (le_of_eq ?_) ((uniformGap_lower (by omega) hN).trans
    (uniformGap_le_maximumGap hL hN))
  unfold variance
  field_simp

end MPSTensor.WState
