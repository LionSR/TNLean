/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.GeneralPairTrial
public import TNLean.Algebra.IntervalMeanBound

/-!
# Pair trial from the number of separating windows

Assign a pair the number of windows that see its first particle but
miss its second. This is symmetric, vanishes at a collision and is
nearly constant on long windows. The exact squared norm and integrated
deficit give a necessary scalar inequality with only the uniform
one-particle score still free.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

local notation "d" => ((N : ℝ) - L)
local notation "D" => meanDeficit d

/-- Exact normalization of the separating-window trial. -/
theorem sum_sq_omissionTrial (hL : L ≤ N) (hn : N ≤ 2 * L) :
    2 * ∑ σ, pairAmplitude (separatingCount hL) σ ^ 2 =
      (N : ℝ) * (d * (d * L - D)) := by
  simp only [sq (pairAmplitude _ _)]
  rw [sum_pairAmplitude_mul _ (separatingCount_self hL), sum_comm]
  simp only [pairAmplitude_pairConfig_of_self (separatingCount_comm hL)
    (separatingCount_self hL), ← sq, sum_sq_separatingCount hL hn,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The total one-particle reward with one particle pinned outside.
The error depends on the exact integrated overlap deficit. -/
theorem sum_omissionTrial_lower (hL : L ≤ N) (hn : N ≤ 2 * L)
    {X : Matrix (Fin L) (Fin L) ℂ} (hp : 0 ≤ X) (hu : X ≤ 1) (y : Fin N)
    {r : ℝ} (hr : 0 ≤ r) :
    d * (r * d ^ 2 * L - (r * d ^ 2 + d * r ^ 2) * (L - X.realForm (fun _ ↦ 1))) -
      (2 * r * d + d ^ 2) * (d * D) ≤
      r * ∑ a ∈ missingStarts hL y,
        X.realForm (fun i ↦ separatingCount hL (ringWindow hL a i) y) := by
  have hd : 0 ≤ d := sub_nonneg.mpr (Nat.cast_le.mpr hL)
  have he (x : Fin N) : d - jointlyMissed hL x y = separatingCount hL x y :=
    sub_eq_of_eq_add (separatingCount_add hL x y).symm
  have h (a : Fin N) := realForm_near_const_le hp hu
    (u := fun i ↦ jointlyMissed hL (ringWindow hL a i) y) hd hr
    (fun i ↦ ⟨jointlyMissed_nonneg _ _ _, jointlyMissed_le _ _ _⟩)
  have ht := sum_le_sum (s := missingStarts hL y) fun a _ ↦ h a
  simp only [he, Fintype.card_fin, sum_sub_distrib, sum_const, nsmul_eq_mul,
    card_missingStarts, Nat.cast_sub hL, ← mul_sum] at ht
  rw [← sum_windowDeficit hL hn y, mul_sub d]
  exact ht

/-- A necessary constraint for the optimized score. The parameter
`s≤L` is the unnormalized reward on a uniform particle in a window. -/
theorem exists_omission_bound {δ : ℝ} (h : AdmitsGap N 1 L δ)
    (hL : L < N) (hn : N ≤ 2 * L) :
    ∃ s : ℝ, s ≤ L ∧
      4 * L * d * (d * L - 2 * D) - 16 * d ^ 2 * D -
          L * d * (4 * d + L) * (L - s) ≤
        2 * N * (s - δ) * (d * L - D) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hd : 0 < d := sub_pos.mpr (Nat.cast_lt.mpr hL)
  obtain ⟨X, hx, hu, ht⟩ := exists_pair_contraction h hL.le
  refine ⟨X.realForm (fun _ ↦ 1), ?_, ?_⟩
  · simpa [realForm_one] using realForm_mono hu (fun _ ↦ 1)
  have hr : 0 ≤ (L : ℝ) / 4 := by positivity
  have h₀ := sum_le_sum (s := univ) fun y _ ↦ sum_omissionTrial_lower hL.le hn hx hu y hr
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h₀
  have h₁ := ht _ (separatingCount_comm hL.le) (separatingCount_self hL.le)
  have h₂ := sum_sq_omissionTrial hL.le hn
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N : ℝ) * L * d)
  linarith only [mul_le_mul_of_nonneg_left h₀ hp.le, mul_le_mul_of_nonneg_left h₁ hr,
    congrArg (fun u ↦ u * N * (X.realForm (fun _ ↦ 1) - δ) * L) h₂]

end MPSTensor.WState
