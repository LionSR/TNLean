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

Keep both the local vacuum and one-particle blocks in the
two-particle trial. The vacuum test then eliminates the unknown
energy. A single contraction works simultaneously for every
symmetric pair kernel. These are project bounds.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

variable {δ : ℝ}

/-- Sum of the squared amplitudes for a pair straddling a window,
with the second site outside. -/
def boundaryMass (hL : L ≤ N) (f : Fin N → Fin N → ℝ) : ℝ :=
  ∑ y, ∑ a ∈ missingStarts hL y, ∑ i, f (ringWindow hL a i) y ^ 2

omit [NeZero N] in
theorem boundaryMass_nonneg (hL : L ≤ N) (f : Fin N → Fin N → ℝ) :
    0 ≤ boundaryMass hL f :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem boundaryMass_le (hL : L ≤ N) (f : Fin N → Fin N → ℝ) :
    boundaryMass hL f ≤ ((N : ℝ) - L) * (∑ y, ∑ x, f x y ^ 2) := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  have he : ((N : ℝ) - L) * (∑ x, f x y ^ 2) =
      ∑ _a ∈ missingStarts hL y, ∑ x, f x y ^ 2 := by
    rw [sum_const, nsmul_eq_mul, card_missingStarts, Nat.cast_sub hL]
  rw [he]
  refine sum_le_sum fun a _ ↦ ?_
  rw [← sum_add_sum_compl (windowSites hL a), windowSites, sum_map]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)

omit [NeZero N] in
theorem sum_sq_pairAmplitude (f : Fin N → Fin N → ℝ)
    (hf : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    2 * ∑ σ, pairAmplitude f σ ^ 2 = ∑ y, ∑ x, f x y ^ 2 := by
  simp only [sq (pairAmplitude _ _)]
  rw [sum_pairAmplitude_mul f hz, sum_comm]
  simp only [pairAmplitude_pairConfig_of_self hf hz, sq]

private theorem reward_pair_lower (hL : L ≤ N)
    {A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ}
    (hp : 0 ≤ A) (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0)
    (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    (A 0 0).re * (((N : ℝ) - L) * (∑ y, ∑ x, f x y ^ 2) - boundaryMass hL f) +
      2 * (∑ y, ∑ a ∈ missingStarts hL y,
        (siteMatrix A).realForm (fun i ↦ f (ringWindow hL a i) y)) ≤
      2 * (Interaction.translationInvariant N A).hamiltonian.realForm (pairAmplitude f) := by
  have ht : ((N : ℝ) - L) * (∑ y, ∑ x, f x y ^ 2) =
      ∑ y, ∑ _a ∈ missingStarts hL y, ∑ x, f x y ^ 2 := by
    simp only [sum_const, nsmul_eq_mul, card_missingStarts, Nat.cast_sub hL, ← mul_sum]
  rw [ht, boundaryMass, Interaction.hamiltonian_translationInvariant_of_le _ hL, realForm_sum]
  simp only [← sum_sub_distrib, Finset.mul_sum, ← sum_add_distrib]
  simp only [missingStarts, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun a _ ↦ ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (realForm_mono (placeAlong_truncateReward_le (ringWindow hL a) hp hA) _) (by norm_num))
  rw [← sum_filter, show univ.filter (fun x ↦ x ∉ windowSites hL a) =
    (univ.map (ringWindow hL a))ᶜ by ext; simp [windowSites]]
  rw [realForm_truncated_pair _ f hf hz hA]
  simp only [sum_add_distrib, ← Finset.mul_sum]
  apply le_of_eq
  congr 2
  rw [sum_comm (f := fun x y ↦ f x y ^ 2)]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_add_sum_compl (windowSites hL a), windowSites, sum_map, add_sub_cancel_left]

/-- Retaining the exact mass of pairs split by the boundary improves
the standard estimate when the window occupies a finite fraction of
the circumference. -/
theorem exists_pair_contraction_boundary (h : AdmitsGap N 1 L δ) (hL : L ≤ N) :
    ∃ X : Matrix (Fin L) (Fin L) ℂ, 0 ≤ X ∧ X ≤ 1 ∧ δ ≤ X.realForm (fun _ ↦ 1) ∧
      ∀ f : Fin N → Fin N → ℝ, (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
        2 * L * (∑ y, ∑ a ∈ missingStarts hL y, X.realForm (fun i ↦ f (ringWindow hL a i) y)) ≤
        (X.realForm (fun _ ↦ 1) - δ) * (L * (∑ y, ∑ x, f x y ^ 2) + boundaryMass hL f) := by
  obtain ⟨A, hp, hA, hx, hy, hw, hb⟩ := exists_reward_constraints h hL
  have ha := (Complex.nonneg_iff.mp ((nonneg_iff_posSemidef.mp hp).diag_nonneg (i := 0))).1
  refine ⟨siteMatrix A, hx, hy, (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) ha)).trans hw, fun f hf hz ↦ ?_⟩
  have hi := (reward_pair_lower hL hp hA f hf hz).trans
    (mul_le_mul_of_nonneg_left (realForm_mono hb _) (by norm_num))
  rw [realForm_add, realForm_smul, realForm_smul, realForm_one,
    realForm_stateProjection_pairAmplitude, mul_zero, add_zero, mul_left_comm 2,
    sum_sq_pairAmplitude f hf hz] at hi
  linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) L),
    mul_le_mul_of_nonneg_right hw (boundaryMass_nonneg hL f)]

/-- A single contraction controls every pair trial, independently of
the local vacuum entry. -/
theorem exists_pair_contraction (h : AdmitsGap N 1 L δ) (hL : L ≤ N) :
    ∃ X : Matrix (Fin L) (Fin L) ℂ, 0 ≤ X ∧ X ≤ 1 ∧
      ∀ f : Fin N → Fin N → ℝ, (∀ i j, f i j = f j i) → (∀ i, f i i = 0) →
        L * (∑ y, ∑ a ∈ missingStarts hL y, X.realForm (fun i ↦ f (ringWindow hL a i) y)) ≤
        N * (X.realForm (fun _ ↦ 1) - δ) * ∑ σ, pairAmplitude f σ ^ 2 := by
  obtain ⟨X, hx, hy, hs, ht⟩ := exists_pair_contraction_boundary h hL
  refine ⟨X, hx, hy, fun f hf hz ↦ ?_⟩
  have hb := ht f hf hz
  have hu := boundaryMass_le hL f
  rw [← sum_sq_pairAmplitude f hf hz] at hb hu
  linarith only [hb, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs)]

end MPSTensor.WState
