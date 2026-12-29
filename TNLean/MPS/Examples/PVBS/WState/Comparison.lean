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
its reward by the vacuum weight minus the assigned cost. Summing
the costs controls all particle sectors at once. This is a project
criterion for general number-conserving rewards supported in the
vacuum and one-particle sectors.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke IntervalDispersion Real

variable {N L : ℕ} [NeZero N]

/-- A total cost of at least zero per particle and a half-vacuum
budget per blocked offset suffice. The only row inequalities needed
are for singly occupied windows. -/
theorem numberSector_le_of_windowCosts {k : ℕ} {w : ℝ}
    {A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ}
    (hN : L ≤ N) (hk : k ≠ 1) (hw : 0 ≤ w) (hp : 0 ≤ A)
    (hn : ∀ σ τ, 0 ≤ A σ τ) (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (hv : A 0 0 = w) (hz : ∀ {σ}, 2 ≤ weight σ → ∀ τ, A σ τ = 0)
    (f : Fin N → (Fin N → Fin 2) → ℝ)
    (c : (Fin N → Fin 2) → Fin N → Fin L → ℝ)
    (hf : ∀ a σ, 0 < f a σ)
    (hc : ∀ σ, weight σ ≠ 1 → ∀ x, 0 ≤ ∑ i, c σ x i)
    (hb : ∀ σ x i, i ∉ singleOffsets hN σ x → c σ x i ≤ w / 2)
    (hs : ∀ a σ, weight σ ≠ 1 → ∀ i, σ ∘ ringWindow hN a = singleDown i →
      (∑ j, A (singleDown i) (singleDown j) *
        (f a (Function.extend (ringWindow hN a) (singleDown j) σ) : ℂ)).re ≤
        (w - c σ (ringWindow hN a i) i) * f a σ) :
    numberSector (Interaction.translationInvariant N A).hamiltonian k ≤ (N * w) • 1 := by
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hN]
  refine Matrix.sum_submatrix_le_of_positive_vectors _
    (fun σ ↦ (occupied σ).card = k) f
    (fun a σ ↦ w - windowCost hN a σ (c σ)) ?_ ?_ hf ?_ ?_
  · intro a
    exact isHermitian_placeAlong (X := fun _ ↦ Fin 2) (ringWindow hN a)
      (nonneg_iff_posSemidef.mp hp).isHermitian
  · intro a σ τ
    rw [placeAlong_apply]
    split
    · exact hn _ _
    exact le_rfl
  · intro a σ hσ
    rcases (show weight (σ ∘ ringWindow hN a) = 0 ∨ weight (σ ∘ ringWindow hN a) = 1 ∨
        2 ≤ weight (σ ∘ ringWindow hN a) by omega) with h | h | h
    · have he := (weight_eq_zero_iff _).mp h
      rw [placeAlong_vacuum hA he, hv, ← Complex.ofReal_mul, Complex.ofReal_re,
        windowCost_vacuum he, sub_zero]
    · obtain ⟨i, hi⟩ := (weight_eq_one_iff _).mp h
      rw [placeAlong_singleDown hA hi, windowCost_singleDown hi]
      exact hs a σ (fun h ↦ hk (hσ.symm.trans h)) i hi
    rw [placeAlong_mulVec_apply]
    simp only [hz h, zero_mul, sum_const_zero, Complex.zero_re]
    exact mul_nonneg (sub_nonneg.mpr (windowCost_le hw h (hb σ))) (hf a σ).le
  intro σ hσ
  rw [sum_sub_distrib, sum_windowCost, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact sub_le_self _ (sum_nonneg fun x _ ↦ hc σ (fun h ↦ hk (hσ.symm.trans h)) x)

/-- **All higher sectors.** In the vacuum and every sector with
at least two particles the total reward is at most the vacuum value. -/
theorem numberSector_windowReward_le (hL : 2 ≤ L) (hN : L ≤ N) {k : ℕ} (hk : k ≠ 1) :
    numberSector (Interaction.translationInvariant N (windowReward N L)).hamiltonian k ≤
      (N * vacuumWeight N L) • 1 := by
  refine numberSector_le_of_windowCosts hN hk (vacuumWeight_mem hL hN).1
    (windowReward_bounds hL hN).1 (windowReward_entry_nonneg hL hN)
    (windowReward_weight N L) (windowReward_vacuum N L) (windowReward_vanishes N)
    (pinnedTest (fun r ↦ sin (phase N L r)) hN)
    (fun σ x i ↦ vacuumWeight N L -
      tilted (frequency N L) (drift N L (pinnedOffset σ x)) i)
    (pinnedTest_pos (fun _ ↦ sin_phase_pos hL) hN) ?_
    (fun σ x i _ ↦ cost_le_half hL hN (pinnedOffset_mem σ x) i) ?_
  · exact fun σ _ x ↦ (sum_cost_eq_zero hL N (drift N L (pinnedOffset σ x))).ge
  intro a σ h i hi
  simp only [windowReward_singleDown, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_re, sum_pinnedTest hL hi h, sub_sub_cancel, le_refl]

end MPSTensor.WState
