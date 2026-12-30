/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.UniformCriterion

/-!
# A W interaction for windows longer than half the ring

Reward the local W line fully and the local vacuum by twice the
omitted fraction. Two or more particles have enough weight outside
each contributing window to bound their total reward by the vacuum
value. The Fourier sum on the omitted interval controls the remaining
one-particle excitations. These are finite-volume project bounds.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ}

/-- Gap between the uniform wave and the vacuum for long windows. -/
def longGap (N L : ℕ) : ℝ := L * (2 * (L : ℝ) / N - 1)

variable [NeZero N]

local notation "d" => ((N : ℝ) - L)

theorem longGap_pos (hl : N < 2 * L) : 0 < longGap N L := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  exact mul_pos (Nat.cast_pos.mpr (show 0 < L by omega)) (sub_pos.mpr
    ((one_lt_div hn).mpr (by exact_mod_cast hl)))

/-- A positive contraction on each long window realizes the gap
`L(2L/N-1)`. The vacuum is a competing eigenstate at this separation. -/
theorem realizesGap_long (hl : N < 2 * L) (hL : L ≤ N) :
    (Interaction.translationInvariant N
      (1 - layerReward (Fin L) (singleProfile (2 * d / N)))).RealizesGap
        (amplitude (Fin N) 1) ((N : ℝ) - (2 * d + longGap N L)) (longGap N L) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h : (N : ℝ) < 2 * L := by exact_mod_cast hl
  have hd : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr hL)
  let w : ℝ := 2 * d / N
  have h0 : 0 ≤ w := div_nonneg (by linarith) hn.le
  have h1 : w < 1 := (div_lt_one hn).mpr (by linarith)
  have hw : N * w = 2 * d := mul_div_cancel₀ _ hn.ne'
  have hg : longGap N L = L * (1 - w) := by
    unfold longGap w
    field_simp
    ring
  rw [hg, show 2 * d + L * (1 - w) = N * w + L * (1 - w) by rw [hw]]
  refine realizesGap_single_of_pair (by omega) hL h0 h1 ?_ (by rw [hw]; linarith) ?_
  · have ht : d * N ≤ L * (2 * (L : ℝ)) :=
      mul_le_mul (by linarith) h.le hn.le (by linarith)
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ht hd]
  refine numberSector_layerReward_le hL (singleProfile_mem ⟨h0, h1.le⟩) fun σ hσ ↦
    windowScore_single_le hL h1.le σ hσ.ge ?_
  rw [hσ, hw]
  push_cast
  linarith

end MPSTensor.WState
