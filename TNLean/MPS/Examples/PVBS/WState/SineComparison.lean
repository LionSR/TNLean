/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Comparison
public import TNLean.MPS.Examples.PVBS.WState.SineRows
public import TNLean.MPS.Examples.PVBS.WState.UniformProfile

/-!
# Higher particle numbers for the uniform reward

The unshifted sine test controls every particle sector other than
one with the vacuum weight given by the squared half-frequency
transform of the window. This is a project result.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke IntervalDispersion Real

variable {N L : ℕ} [NeZero N]

local notation "w" => uniformWeight N L

/-- All non-target particle counts satisfy the vacuum bound. -/
theorem numberSector_uniform_le (hL : L ≤ N) (hw : w ≤ 1) {k : ℕ} (hk : k ≠ 1) :
    numberSector (Interaction.translationInvariant N
      (layerReward (Fin L) (singleProfile w))).hamiltonian k ≤ (N * w) • 1 := by
  have ha := singleProfile_mem (show w ∈ Set.Icc (0 : ℝ) 1 from ⟨uniformWeight_nonneg N L, hw⟩)
  refine numberSector_le_of_windowCosts hL hk (uniformWeight_nonneg N L)
    (layerReward_bounds ha).1 (layerReward_entry_nonneg (fun i ↦ (ha i).1))
    (layerReward_weight _) ?_ ?_ (pinnedTest (cutSine N) hL) (sineCost hL)
    (pinnedTest_pos (fun r _ ↦ cutSine_pos N r) hL) (fun _ ↦ sum_sineCost_nonneg hL)
    (fun σ x i hi ↦ by simp [sineCost, hi]) ?_
  · simp [layerReward, singleProfile, (weight_eq_zero_iff _).mpr rfl]
  · intro σ h τ
    simp [layerReward, singleProfile, show weight σ ≠ 0 by omega, show weight σ ≠ 1 by omega]
  intro a σ h i hi
  have he (j : Fin L) : layerReward (Fin L) (singleProfile w)
      (singleDown i) (singleDown j) = (((L : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp [layerReward, weight_singleDown, singleProfile]
  simp only [he, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re,
    sum_cutSine hi h, sineCost_singleDown hi, le_refl]

end MPSTensor.WState
