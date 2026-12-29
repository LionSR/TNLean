/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.Reward
public import TNLean.MPS.Examples.PVBS.WState.Costs
import TNLean.Algebra.PositiveVectorSum

/-!
# A common bound for all sectors except one particle

A separate positive test vector for each translated term bounds
its reward by the vacuum weight minus the assigned diagonal cost.
Cancellation of the costs controls all particle sectors at once.
This is a project result.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing IntervalDispersion
open scoped ComplexOrder MatrixOrder Real

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

local notation "R" => windowReward N L

private theorem reward_row_le (hL : 2 ≤ L) (hN : L ≤ N)
    (a : Fin N) (σ : Fin N → Fin 2) (hk : weight σ ≠ 1) :
    ((placeAlong (X := fun _ ↦ Fin 2) (ringWindow hN a) R *ᵥ
      fun τ ↦ (pinnedTest hN a τ : ℂ)) σ).re ≤
      (vacuumWeight N L - windowCost hN a σ) * pinnedTest hN a σ := by
  rcases (show weight (σ ∘ ringWindow hN a) = 0 ∨ weight (σ ∘ ringWindow hN a) = 1 ∨
      2 ≤ weight (σ ∘ ringWindow hN a) by omega) with h | h | h
  · have hv := (weight_eq_zero_iff _).mp h
    rw [placeAlong_vacuum (windowReward_weight N L) hv, windowReward_vacuum,
      ← Complex.ofReal_mul, Complex.ofReal_re, windowCost_vacuum hv, sub_zero]
  · obtain ⟨i, hi⟩ := (weight_eq_one_iff _).mp h
    rw [placeAlong_singleDown (windowReward_weight N L) hi, windowCost_singleDown hi,
      sub_sub_cancel]
    simp only [windowReward_singleDown, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.ofReal_re, sum_pinnedTest hL hi hk, le_refl]
  rw [placeAlong_mulVec_apply]
  simp only [windowReward_vanishes N h, zero_mul, sum_const_zero, Complex.zero_re]
  exact mul_nonneg (sub_nonneg.mpr (windowCost_le hL hN _ _)) (pinnedTest_pos hL hN _ _).le

/-- **All higher sectors.** In the vacuum and every sector with
at least two particles the total reward is at most the vacuum value. -/
theorem numberSector_windowReward_le (hL : 2 ≤ L) (hN : L ≤ N) {k : ℕ} (hk : k ≠ 1) :
    numberSector (Interaction.translationInvariant N R).hamiltonian k ≤
      (N * vacuumWeight N L) • 1 := by
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hN]
  refine Matrix.sum_submatrix_le_of_positive_vectors _
    (fun σ ↦ (occupied σ).card = k) (pinnedTest hN)
    (fun a σ ↦ vacuumWeight N L - windowCost hN a σ) ?_ ?_ (pinnedTest_pos hL hN) ?_ ?_
  · intro a
    exact isHermitian_placeAlong (X := fun _ ↦ Fin 2) (ringWindow hN a)
      (nonneg_iff_posSemidef.mp (windowReward_bounds hL hN).1).isHermitian
  · intro a σ τ
    rw [placeAlong_apply]
    split
    · exact windowReward_entry_nonneg hL hN _ _
    exact le_rfl
  · intro a σ hσ
    exact reward_row_le hL hN a σ (fun h ↦ hk (hσ.symm.trans h))
  · intro σ _
    rw [sum_sub_distrib, sum_windowCost hL hN, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_zero]

end MPSTensor.WState
