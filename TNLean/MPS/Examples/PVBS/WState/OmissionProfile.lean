/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.OmissionRows

/-!
# A positive perturbation of the separating-window trial

Add a fraction of the number of common omissions to the separating
count. The missing part of the deficit sum can then be charged to
the positive perturbation in the test function. This gives a project
lower bound with the same leading correction as the variational trial.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

variable {α w : ℝ}

local notation "d" => ((N : ℝ) - L)
local notation "D" => meanDeficit d

/-- A translate missing both sites contributes with the smaller
weight `α` in this pair function. -/
def omissionTest (hL : L ≤ N) (α : ℝ) (x y : Fin N) : ℝ :=
  separatingCount hL x y + α * jointlyMissed hL x y

theorem omissionTest_comm (hL : L ≤ N) (α : ℝ) (x y : Fin N) :
    omissionTest hL α x y = omissionTest hL α y x := by
  rw [omissionTest, omissionTest, jointlyMissed_comm, separatingCount_comm]

theorem omissionTest_eq (hL : L ≤ N) (α : ℝ) (x y : Fin N) :
    omissionTest hL α x y = d - (1 - α) * jointlyMissed hL x y := by
  unfold omissionTest
  linarith only [separatingCount_add hL x y]

theorem omissionTest_pos (hL : L < N) (hα : 0 < α) (x y : Fin N) :
    0 < omissionTest hL.le α x y := by
  unfold omissionTest
  rcases (jointlyMissed_nonneg hL.le x y).eq_or_lt with h | h
  · linarith only [separatingCount_add hL.le x y, (Nat.cast_lt.mpr hL : (L : ℝ) < N),
      h, congrArg (α * ·) h]
  exact add_pos_of_nonneg_of_pos (separatingCount_nonneg _ _ _) (mul_pos hα h)

/-- The contribution with the exterior particle at `y`. -/
theorem pairAverage_omissionTest_le (hL : L < N) (hn : N ≤ 2 * L) (hα : α ≤ 1)
    (x y : Fin N) :
    pairAverage hL.le (omissionTest hL.le α) x y ≤
      (d - (1 - α) * D / L) * separatingCount hL.le x y +
        ((1 - α) * d ^ 2 / (6 * L)) * jointlyMissed hL.le x y := by
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold pairAverage
  simp only [omissionTest_eq, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have h := mul_le_mul_of_nonneg_left (sum_windowDeficit_sdiff_ge hL hn x y)
    (sub_nonneg.mpr hα)
  unfold windowDeficit separatingCount at h
  unfold separatingCount
  field_simp
  linarith only [h]

/-- Sufficient scalar conditions on the vacuum and pair weights
for the two-particle reward to stay below the vacuum value. -/
theorem numberSector_omissionTest_le (hL : L < N) (hn : N ≤ 2 * L)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (he : N * w = 2 * (d - (1 - α) * D / L))
    (ht : 2 * ((1 - α) * d ^ 2 / (6 * L)) + w * d ≤ N * w * α) :
    numberSector
      (Interaction.translationInvariant N (layerReward (Fin L) (singleProfile w))).hamiltonian 2 ≤
        (N * w) • (1 : Matrix _ _ ℂ) := by
  refine numberSector_single_pair_le hL.le hw (omissionTest_comm _ α)
    (fun _ _ _ ↦ omissionTest_pos hL hα.1 _ _) fun x y _ ↦ ?_
  have hy := pairAverage_omissionTest_le hL hn hα.2 y x
  rw [separatingCount_comm, jointlyMissed_comm] at hy
  have hf : omissionTest hL.le α x y ≤ d := by
    rw [omissionTest_eq]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr hα.2) (jointlyMissed_nonneg _ _ _))
  have hj := jointlyMissed_nonneg hL.le x y
  refine (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hw.1) hj)
    (pairAverage_omissionTest_le hL hn hα.2 x y)) hy).trans ?_
  unfold omissionTest
  linarith only [mul_le_mul_of_nonneg_right ht hj,
    congrArg (· * separatingCount hL.le x y) he]

end MPSTensor.WState
