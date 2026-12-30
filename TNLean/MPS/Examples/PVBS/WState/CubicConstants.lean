/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.CubicMinimum
public import TNLean.MPS.Examples.PVBS.WState.UniformBounds
public import TNLean.MPS.Examples.PVBS.WStateBlocking

/-!
# Sharp universal lower coefficient for W gaps

For every system size and interaction length at least two, the
normalized optimum is smallest on the eighteen-site ring with
nearest-neighbour interactions. This is a project extremal result.
-/

@[expose] public section

noncomputable section

open Real

namespace MPSTensor.WState

variable {N i a b : ℕ}

open Dicke

variable {L : ℕ} [NeZero N]

/-- The discrete bound at any longer range strictly exceeds the
worst nearest-neighbour coefficient. -/
theorem maximumGap_cubic_strict (hL : 3 ≤ L) (hN : L ≤ N) :
    cubicMinimum * ((L : ℝ) ^ 3 / (N : ℝ) ^ 2) < maximumGap N 1 L := by
  have hl : 3 ≤ (L : ℝ) := by exact_mod_cast hL
  have hp : 0 < (L : ℝ) := by linarith
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hs : 1 / (L : ℝ) ^ 2 ≤ 1 / 9 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  refine lt_of_lt_of_le ?_ (maximumGap_cubic_discrete (by omega) hN)
  exact mul_lt_mul_of_pos_right (by linarith only [hs, cubicMinimum_bounds.2]) (by positivity)

/-- Optimal coefficient of `L³/N²`, including the unique equality case. -/
theorem maximumGap_cubic_lower (hL : 2 ≤ L) (hN : L ≤ N) :
    cubicMinimum * ((L : ℝ) ^ 3 / (N : ℝ) ^ 2) ≤ maximumGap N 1 L ∧
      (maximumGap N 1 L = cubicMinimum * ((L : ℝ) ^ 3 / (N : ℝ) ^ 2) ↔ N = 18 ∧ L = 2) := by
  rcases hL.eq_or_lt with h | h
  · subst L
    have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    obtain ⟨hl, he⟩ := cubicMinimum_le_optimalGap hN
    rw [maximumGap_two hN, and_iff_left rfl, ← he]
    push_cast
    constructor
    · field_simp
      linarith only [hl]
    field_simp
    norm_num
  have hs := maximumGap_cubic_strict h hN
  exact ⟨hs.le, iff_of_false hs.ne' (fun he ↦ h.ne he.2.symm)⟩

end MPSTensor.WState
