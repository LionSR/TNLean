/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.PairTrial
public import TNLean.MPS.ParentHamiltonian.Interaction.RingOmissionCounts

/-!
# Necessary inequalities for arbitrary pair profiles

Keep only the local one-particle block in a general two-particle
trial. The vacuum test eliminates the unknown energy. A single
contraction works simultaneously for every symmetric pair kernel.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

variable {δ : ℝ}

private theorem reward_pair_lower (hL : L ≤ N)
    {A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ}
    (hp : 0 ≤ A) (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    ∑ y, ∑ a ∈ missingStarts hL y,
        (siteMatrix A).realForm (fun i ↦ f (ringWindow hL a i) y) ≤
      (Interaction.translationInvariant N A).hamiltonian.realForm (pairAmplitude f) := by
  have ha := (Complex.nonneg_iff.mp ((nonneg_iff_posSemidef.mp hp).diag_nonneg (i := 0))).1
  simp only [missingStarts, sum_filter]
  rw [sum_comm, Interaction.hamiltonian_translationInvariant_of_le _ hL, realForm_sum]
  refine sum_le_sum fun a _ ↦ ?_
  apply le_trans _ (realForm_mono (placeAlong_truncateReward_le (ringWindow hL a) hp hA) _)
  rw [← sum_filter, show univ.filter (fun x ↦ x ∉ windowSites hL a) =
    (univ.map (ringWindow hL a))ᶜ by ext; simp [windowSites]]
  have he := realForm_truncated_pair (ringWindow hL a) f hf hz hA
  dsimp only at he
  have h₀ : 0 ≤ (A 0 0).re * (∑ x ∈ (univ.map (ringWindow hL a))ᶜ,
      ∑ y ∈ (univ.map (ringWindow hL a))ᶜ, f x y ^ 2) :=
    mul_nonneg ha (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith only [he, h₀]

/-- A single contraction controls every pair trial, independently of
the local vacuum entry. -/
theorem exists_pair_contraction (h : AdmitsGap N 1 L δ) (hL : L ≤ N) :
    ∃ X : Matrix (Fin L) (Fin L) ℂ, 0 ≤ X ∧ X ≤ 1 ∧
      ∀ f : Fin N → Fin N → ℝ, (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
        L * (∑ y, ∑ a ∈ missingStarts hL y, X.realForm (fun i ↦ f (ringWindow hL a i) y)) ≤
        N * (X.realForm (fun _ ↦ 1) - δ) * ∑ σ, pairAmplitude f σ ^ 2 := by
  obtain ⟨A, hp, hA, hx, hy, hw, hb⟩ := exists_reward_constraints h hL
  refine ⟨siteMatrix A, hx, hy, fun f hf hz ↦ ?_⟩
  have hi := (reward_pair_lower hL hp hA f hf hz).trans (realForm_mono hb _)
  rw [realForm_add, realForm_smul, realForm_smul, realForm_one,
    realForm_stateProjection_pairAmplitude, mul_zero, add_zero] at hi
  refine (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) L)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr (Nat.cast_le.mpr hL :
    (L : ℝ) ≤ N))]

end MPSTensor.WState
