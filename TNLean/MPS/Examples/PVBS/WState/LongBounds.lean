/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.LongWindows
public import TNLean.MPS.Examples.PVBS.DickeEdgeBounds

/-!
# Optimal W gap at nearly full range

For `d=N-L` omitted sites the optimal gap is `N-3d+O(d²/N)`.
We bound the remainder with explicit constants, retaining equality
in the unsimplified comparison at `d=0` and `d=1`. These are
finite-volume project bounds.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

/-- The long-window construction is effective above half range. -/
theorem maximumGap_long_lower (hL : L ≤ N) :
    longGap N L ≤ maximumGap N 1 L := by
  rcases le_or_gt (2 * L) N with hl | hl
  · have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr ((div_le_one hn).mpr (by exact_mod_cast hl)))).trans
        (maximumGap_nonneg _ _ _)
  exact (admitsGap_of_translationInvariant hL (longGap_pos hl)
    (realizesGap_long hl hL)).le_maximumGap (NeZero.pos N) hL

/-- Exact difference of the rational upper and constructive lower
bounds. At most one omitted site makes it zero. -/
theorem maximumGap_long_error (hN : 2 ≤ N) (hL : L ≤ N) :
    let d := (N : ℝ) - L
    maximumGap N 1 L - longGap N L ∈
      Set.Icc 0 (2 * L * d * (d - 1) / (N * (N + d - 1))) := by
  intro d
  have hn : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have hl : (L : ℝ) ≤ N := by exact_mod_cast hL
  refine ⟨sub_nonneg.mpr (maximumGap_long_lower hL),
    (sub_le_sub_right (maximumGap_le_rational hN hL) _).trans_eq ?_⟩
  unfold longGap d
  rw [show (N : ℝ) + (N - (L : ℝ)) - 1 = 2 * N - L - 1 by ring]
  have hp : 0 < 2 * (N : ℝ) - L - 1 := by linarith
  have hp' : 0 < (N : ℝ) := by linarith
  field_simp
  ring

/-- Uniform first-order expansion with a two-sided second-order
remainder. -/
theorem maximumGap_long (hN : 2 ≤ N) (hL : L ≤ N) :
    let d := (N : ℝ) - L
    maximumGap N 1 L - (N - 3 * d) ∈ Set.Icc (2 * d ^ 2 / N) (4 * d ^ 2 / N) := by
  intro d
  have hn : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have hd : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr hL)
  constructor
  · rw [le_sub_iff_add_le]
    refine le_trans (le_of_eq ?_) (maximumGap_long_lower hL)
    unfold d longGap
    field_simp
    ring
  refine (sub_le_sub_right (maximumGap_le_rational hN hL) _).trans ?_
  have hl : (L : ℝ) ≤ N := by exact_mod_cast hL
  have hv : 0 < 2 * (N : ℝ) - L - 1 := by linarith
  field_simp
  have hu : 0 ≤ (N : ℝ) - 2 * d + 2 * d ^ 2 := by
    nlinarith only [hn, sq_nonneg (d - 1 / 2)]
  have ht := mul_nonneg hd hu
  unfold d at *
  linarith only [ht]

end MPSTensor.WState
