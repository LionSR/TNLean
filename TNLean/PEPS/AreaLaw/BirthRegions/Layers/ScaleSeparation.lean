/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.BirthRegions.Layers.DyadicScales
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith

/-!
# Uniform separation of the three dyadic scales

The fixed exponents give an explicit threshold for any prescribed gap
between the fine-cell, layer-cell, and belt-pitch indices. Consequently,
any fixed multiplicative factor can be inserted between successive sides
at all sufficiently large scales. The threshold precedes the domain and cut.

Source: Section 11, `prop:two-families`, lines 200–207 of OpenAI,
*A two-dimensional area law from a global spectral gap* (September 24, 2026),
with the fixed values in `geometry:exponents`, lines 70–78.
Independently proved from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.AreaLaw.Geometry

/-- The fine and pitch indices are separated from the layer index by any
prescribed gap above an explicit uniform threshold.
Source: area-law Section 11, `prop:two-families`, lines 200–207,
and `geometry:exponents`, lines 70–78. -/
theorem dyadicScale_index_gaps (d k : ℕ) (hk : 10000000 * d ≤ k) :
    fineScaleIndex k + d ≤ k ∧ k + d ≤ pitchScaleIndex k := by
  have hd : d ≤ k := by omega
  have hk' : (10000000 : ℝ) * (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hf : fineScaleIndex k ≤ k - d := by
    unfold fineScaleIndex
    apply Nat.floor_le_of_le
    rw [Nat.cast_sub hd]
    norm_num [Exponents.zeta, Exponents.geometryDelta]
    linarith
  refine ⟨by omega, ?_⟩
  unfold pitchScaleIndex
  apply Nat.le_floor
  norm_num [Exponents.geometryDelta, Nat.cast_add]
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- Every prescribed dyadic factor separates the three cell sides above
the explicit index threshold.
Source: area-law Section 11, `prop:two-families`, lines 200–207. -/
theorem dyadicScale_side_ratios (d k : ℕ) (hk : 10000000 * d ≤ k) :
    (2 : ℕ) ^ d * 2 ^ fineScaleIndex k ≤ 2 ^ k ∧
      (2 : ℕ) ^ d * 2 ^ k ≤ 2 ^ pitchScaleIndex k := by
  obtain ⟨hf, hp⟩ := dyadicScale_index_gaps d k hk
  constructor
  · rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

end TNLean.PEPS.AreaLaw.Geometry
