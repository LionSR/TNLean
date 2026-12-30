/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WStateOptimalGap

/-!
# Ratios for the optimal contact interaction

The positive two-particle wave determines a finite scalar recursion
with the same boundary relation at the two ends. We work on the
occupied part of the relative coordinate, indexed from zero.
These are project results.
-/

@[expose] public section

noncomputable section

open Real

namespace MPSTensor.WState

variable {N i a b : ℕ}

/-- Relative wave at separation `i+1` for the optimum on the ring. -/
def contactWave (N i : ℕ) : ℝ :=
  cos (((N : ℝ) / 2 - (i + 1 : ℝ)) * optimalAngle N)

/-- Ratio of two consecutive positive values of the relative wave. -/
def contactRatio (N i : ℕ) : ℝ := contactWave N (i + 1) / contactWave N i

theorem contactWave_pos (hi : i + 2 ≤ N) : 0 < contactWave N i := by
  have hn : 2 ≤ N := by omega
  have h := (optimalAngle_spec hn).1
  have hθ : optimalAngle N ∈ Set.Icc 0 (π / (N - 1 : ℝ)) :=
    ⟨(by positivity : 0 ≤ π / (N : ℝ)).trans h.1, h.2⟩
  simpa [contactWave, relativeWave] using
    relativeWave_pos hθ (⟨i + 1, by omega⟩ : Fin N) (by simp)

theorem contactRatio_pos (hi : i + 3 ≤ N) : 0 < contactRatio N i :=
  div_pos (contactWave_pos (by omega)) (contactWave_pos (by omega))

theorem contactRatio_zero (hN : 3 ≤ N) :
    contactRatio N 0 = 2 - 3 * optimalGap N / 2 := by
  have hq := (optimalAngle_spec (show 2 ≤ N by omega)).2
  let t := optimalAngle N
  let x := ((N : ℝ) / 2 - 1) * t
  have hs : cos (x + t) + optimalGap N / 2 * cos x = 0 := by
    rw [show x + t = N / 2 * t by unfold x; ring]
    exact hq
  have he : contactWave N 0 = cos x := by simp [contactWave, x, t]
  have he' : contactWave N 1 = cos (x - t) := by
    unfold contactWave x t
    push_cast
    congr 1
    ring
  rw [contactRatio, div_eq_iff (contactWave_pos (by omega : 0 + 2 ≤ N)).ne', he, he', cos_sub]
  rw [cos_add] at hs
  have hg : optimalGap N = 1 - cos t := rfl
  rw [hg] at hs ⊢
  linarith only [hs]

theorem contactRatio_succ (hi : i + 4 ≤ N) :
    contactRatio N (i + 1) = 2 - 2 * optimalGap N - 1 / contactRatio N i := by
  have hv : contactWave N (i + 2) + contactWave N i =
      (2 - 2 * optimalGap N) * contactWave N (i + 1) := by
    let t := optimalAngle N
    let x := ((N : ℝ) / 2 - (i + 2 : ℝ)) * t
    have he : contactWave N (i + 1) = cos x := by
      unfold contactWave x t
      push_cast
      congr 1
      ring
    have he₀ : contactWave N i = cos (x + t) := by
      unfold contactWave x t
      congr 1
      ring
    have he₁ : contactWave N (i + 2) = cos (x - t) := by
      unfold contactWave x t
      push_cast
      congr 1
      ring
    rw [he₀, he₁, he, cos_add, cos_sub, show optimalGap N = 1 - cos t from rfl]
    ring
  rw [contactRatio, contactRatio, one_div, inv_div, eq_sub_iff_add_eq, ← add_div,
    div_eq_iff (contactWave_pos (by omega : i + 1 + 2 ≤ N)).ne']
  exact hv

theorem contactRatio_end (hN : 3 ≤ N) :
    contactRatio N (N - 3) * contactRatio N 0 = 1 := by
  have h (x y : ℕ) (hxy : x + y + 2 = N) : contactWave N x = contactWave N y := by
    have he : (x : ℝ) + y + 2 = N := by exact_mod_cast hxy
    rw [contactWave, contactWave, ← cos_neg]
    congr 1
    rw [← he]
    ring
  have h₀ := contactWave_pos (N := N) (i := 0) (by omega)
  have h₁ := contactWave_pos (N := N) (i := 1) (by omega)
  rw [contactRatio, contactRatio, h (N - 3 + 1) 0 (by omega), h (N - 3) 1 (by omega)]
  field_simp

end MPSTensor.WState
