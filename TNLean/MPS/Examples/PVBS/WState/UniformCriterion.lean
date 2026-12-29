/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.UniformProfile

/-!
# Reducing a long-window W construction to the pair sector

The one-particle and high-occupation tests give two explicit lower
thresholds for the vacuum weight. Above both, the only remaining
test is on the two-particle sector. This is a project result.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

/-- Sufficient conditions for a gap equal to the energy difference
between the vacuum and the W state. -/
theorem realizesGap_single_of_pair {w : ℝ} (hp : 0 < L) (hL : L ≤ N)
    (hw : 0 ≤ w) (hw' : w < 1)
    (ht : ((N : ℝ) - L) ^ 2 ≤ (L : ℝ) ^ 2 * w)
    (hs : 3 * ((N : ℝ) - L) ≤ 2 * (N * w))
    (hpair : numberSector
      (Interaction.translationInvariant N (layerReward (Fin L) (singleProfile w))).hamiltonian 2 ≤
      (N * w) • (1 : Matrix _ _ ℂ)) :
    (Interaction.translationInvariant N (1 - layerReward (Fin L) (singleProfile w))).RealizesGap
      (amplitude (Fin N) 1) ((N : ℝ) - (N * w + L * (1 - w))) (L * (1 - w)) := by
  have hm := singleProfile_mem (w := w) ⟨hw, hw'.le⟩
  refine realizesGap_of_reward (NeZero.pos N) hL
    (mul_pos (Nat.cast_pos.mpr hp) (sub_pos.mpr hw')) (layerReward_bounds hm)
    (layerReward_mul_stateProjection hL (windowScore_single_one hL w)) ?_
  refine le_of_numberSector_reward
    (weight_translationInvariant hL (layerReward_weight _))
    (numberSector_single_one_le hp hL ⟨hw, hw'.le⟩ ht) fun j _ hj ↦ ?_
  by_cases he : j = 2
  · exact he ▸ hpair
  refine numberSector_layerReward_le hL hm fun σ hσ ↦ ?_
  rcases show weight σ = 0 ∨ 3 ≤ weight σ by omega with h | h
  · exact (windowScore_single_zero hL w σ h).le
  have hk : 3 ≤ (weight σ : ℝ) := by exact_mod_cast h
  have hd : 0 ≤ (N : ℝ) - L := sub_nonneg.mpr (Nat.cast_le.mpr hL)
  refine windowScore_single_le hL hw'.le σ (by omega) ?_
  linarith only [mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ (weight σ : ℝ) - 1),
    mul_le_mul_of_nonneg_left hk hd]

end MPSTensor.WState
