/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.PairRestriction
public import TNLean.MPS.Examples.PVBS.WState.ExteriorGram

/-!
# Trial reward of a delocalized pair

The trial expectation has three contributions. The vacuum and one
excitation in the window give explicit coefficients. Dropping the
nonnegative contribution from two inside gives a bound for an
arbitrary local positive contraction.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing IntervalDispersion
open scoped ComplexOrder MatrixOrder Real

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

open Real

private theorem sum_pairs_split {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (F : V → V → ℝ) (h : ∀ x y, F x y = F y x)
    (hz : ∀ x ∈ S, ∀ y ∈ S, F x y = 0) :
    ∑ x, ∑ y, F x y =
      (∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, F x y) + 2 * ∑ y ∈ Sᶜ, ∑ x ∈ S, F x y := by
  have ho : (∑ x ∈ S, ∑ y ∈ S, F x y) = 0 :=
    sum_eq_zero fun i hi ↦ sum_eq_zero (hz i hi)
  have he : (∑ x ∈ Sᶜ, ∑ y ∈ S, F x y) = ∑ x ∈ Sᶜ, ∑ y ∈ S, F y x :=
    sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ h _ _
  simp_rw [← sum_add_sum_compl S (fun y ↦ F _ y), sum_add_distrib]
  rw [← sum_add_sum_compl S (fun x ↦ ∑ y ∈ S, F x y),
    ← sum_add_sum_compl S (fun x ↦ ∑ y ∈ Sᶜ, F x y), ho, he,
    sum_comm (s := S) (t := Sᶜ)]
  ring

variable {A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℂ}

omit [NeZero N] in
/-- Pair trial formula for an arbitrary symmetric kernel, after
truncating to the first two local weights. -/
theorem realForm_truncated_pair (e : Fin L ↪ Fin N) (f : Fin N → Fin N → ℝ)
    (hf : ∀ i j, f i j = f j i) (hzero : ∀ i, f i i = 0)
    (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) :
    let T := placeAlong (X := fun _ ↦ Fin 2) e (truncateReward A)
    let S := univ.map e
    2 * T.realForm (pairAmplitude f) =
      (A 0 0).re * (∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, f x y ^ 2) +
      2 * ∑ y ∈ Sᶜ, (siteMatrix A).realForm (fun i ↦ f (e i) y) := by
  intro T S
  let ψ := fun σ ↦ (pairAmplitude f σ : ℂ)
  let F (x y : Fin N) := f x y * ((T *ᵥ ψ) (pairConfig x y)).re
  have hs (x y : Fin N) : F x y = F y x := by
    unfold F
    rw [pairConfig_comm, hf]
  have hz (x : Fin N) (hx : x ∈ S) (y : Fin N) (hy : y ∈ S) : F x y = 0 := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hy
    by_cases h : i = j
    · simp [F, h, hzero]
    unfold F T
    rw [placeAlong_pairConfig_two _ _ h, Complex.zero_re, mul_zero]
  rw [realForm_rows, sum_pairAmplitude_mul f hzero, sum_pairs_split S F hs hz]
  congr 1
  · simp only [mul_sum]
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
    have hv : truncateReward A 0 0 = A 0 0 := by
      simp [truncateReward, (weight_eq_zero_iff (V := Fin L) 0).mpr rfl]
    unfold F T
    rw [placeAlong_vacuum (truncateReward_weight hA) (pairConfig_restrict_zero hx hy), hv]
    simp only [ψ, pairAmplitude_pairConfig_of_self hf hzero, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  congr 1
  refine sum_congr rfl fun y hy ↦ ?_
  rw [show S = _ from rfl, sum_map, realForm_rows]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold F T
  rw [placeAlong_pairConfig_one hA i hy, mulVec, dotProduct]
  simp only [ψ, pairAmplitude_pairConfig_of_self hf hzero]

local notation "θ" => (π / (N : ℝ))
local notation "u" => oddMass L θ
local notation "v" => evenMass L θ

/-- Lower bound on the pair reward per window, with both particles
in the window contributing a nonnegative remainder. -/
theorem realForm_pair_lower (h : 2 ≤ N) (hN : L ≤ N) (a : Fin N)
    (hp : 0 ≤ A) (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) :
    (N / 4 * ((N : ℝ) - 2 * L) + u * v) * (A 0 0).re +
      (N / 2 - u) * (siteMatrix A).realForm (evenWave θ) +
      (N / 2 - v) * (siteMatrix A).realForm (oddWave θ) ≤
        (placeAlong (X := fun _ ↦ Fin 2) (ringWindow hN a) A).realForm (sineTrial N) := by
  apply le_trans _ (realForm_mono (placeAlong_truncateReward_le (ringWindow hN a) hp hA) _)
  have he := realForm_truncated_pair (ringWindow hN a) pairSine pairSine_comm pairSine_self hA
  dsimp only at he
  rw [exterior_pairSine_sq h hN, exterior_realForm h hN] at he
  unfold sineTrial
  linarith

/-- Integrated bound for the complete translated reward. -/
theorem realForm_translationInvariant_pair_lower (h : 2 ≤ N) (hN : L ≤ N)
    (hp : 0 ≤ A) (hA : ∀ σ τ, weight σ ≠ weight τ → A σ τ = 0) :
    (N : ℝ) * ((N / 4 * ((N : ℝ) - 2 * L) + u * v) * (A 0 0).re +
      (N / 2 - u) * (siteMatrix A).realForm (evenWave θ) +
      (N / 2 - v) * (siteMatrix A).realForm (oddWave θ)) ≤
        (Interaction.translationInvariant N A).hamiltonian.realForm (sineTrial N) := by
  rw [Interaction.hamiltonian_translationInvariant_of_le _ hN, realForm_sum]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    sum_le_sum (s := univ) fun a _ ↦ realForm_pair_lower h hN a hp hA

end MPSTensor.WState
