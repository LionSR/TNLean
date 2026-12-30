/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.SinePair

/-!
# The exact exterior Gram matrix of the trial pair

Fix one particle outside a window and vary the other in the
window. The translated sine waves all have a common choice of
sign. Subtracting the inside translates from a complete family
gives both the exterior Gram matrix and the empty-window weight.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing IntervalDispersion
open scoped ComplexOrder MatrixOrder Real

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

open Real

local notation "t" => (π / (N : ℝ))
local notation "u" => oddMass L t
local notation "v" => evenMass L t

private theorem pairSine_of_outside (hN : L ≤ N) {a y : Fin N}
    (hy : y ∈ (univ.map (ringWindow hN a))ᶜ) (i : Fin L) :
    pairSine (ringWindow hN a i) y = -sin (t * (i.val - ((y - a).val : ℝ))) := by
  have ho : ∀ k, ringWindow hN a k ≠ y := fun k he ↦
    (mem_compl.mp hy) (mem_map.mpr ⟨k, mem_univ _, he⟩)
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [pairSine, val_ringWindow_sub hN ho, Nat.cast_add, Nat.cast_sub (y - a).isLt.le,
    show t * (N - ((y - a).val : ℝ) + i.val) = t * (i.val - ((y - a).val : ℝ)) + π by
      field_simp; ring, sin_add_pi]

/-- Two orthogonal components with explicit finite-volume coefficients. -/
theorem exterior_pairSine_gram (h : 2 ≤ N) (hN : L ≤ N) (a : Fin N) (i j : Fin L) :
    ∑ y ∈ (univ.map (ringWindow hN a))ᶜ,
      pairSine (ringWindow hN a i) y * pairSine (ringWindow hN a j) y =
      (N / 2 - u) * (evenWave t i * evenWave t j) +
        (N / 2 - v) * (oddWave t i * oddWave t j) := by
  let F (y : Fin N) :=
    sin (t * (i.val - (y.val : ℝ))) * sin (t * (j.val - (y.val : ℝ)))
  let S := univ.map (ringWindow hN a)
  have h₁ : ∑ y, F (y - a) = N / 2 *
      (evenWave t i * evenWave t j + oddWave t i * oddWave t j) := by
    refine (Equiv.sum_comp (Equiv.subRight a) F).trans ?_
    unfold F
    rw [sum_sin_mul_sin h, ← coord_sub i j, mul_sub, cos_sub]
    rfl
  have h₂ : ∑ y ∈ S, F (y - a) = u * (evenWave t i * evenWave t j) +
      v * (oddWave t i * oddWave t j) := by
    rw [show S = _ from rfl, sum_map]
    simp only [ringWindow_apply, add_sub_cancel_left, F, Fin.val_castLE]
    exact sum_sin_sub_mul_sin_sub i j t
  rw [← sum_add_sum_compl S] at h₁
  refine Eq.trans (b := ∑ y ∈ Sᶜ, F (y - a)) (sum_congr rfl fun y hy ↦ ?_) (by linarith)
  rw [pairSine_of_outside hN hy, pairSine_of_outside hN hy, neg_mul_neg]

/-- Exterior sum of one-body expectations. -/
theorem exterior_realForm (h : 2 ≤ N) (hN : L ≤ N) (a : Fin N) (X : Matrix (Fin L) (Fin L) ℂ) :
    (∑ y ∈ (univ.map (ringWindow hN a))ᶜ,
      X.realForm (fun i ↦ pairSine (ringWindow hN a i) y)) =
      (N / 2 - u) * X.realForm (evenWave t) + (N / 2 - v) * X.realForm (oddWave t) := by
  simp only [realForm_eq_sum, mul_sum, ← sum_add_distrib]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← sum_mul, exterior_pairSine_gram h hN]
  ring

/-- Exact weight of the pairs that miss the entire window.
The product term accounts for the double-counted pairs inside. -/
theorem exterior_pairSine_sq (h : 2 ≤ N) (hN : L ≤ N) (a : Fin N) :
    (∑ x ∈ (univ.map (ringWindow hN a))ᶜ, ∑ y ∈ (univ.map (ringWindow hN a))ᶜ,
      pairSine x y ^ 2) = N / 2 * ((N : ℝ) - 2 * L) + 2 * u * v := by
  let S := univ.map (ringWindow hN a)
  have he : ∑ y ∈ Sᶜ, ∑ x ∈ S, pairSine x y ^ 2 = (N / 2 - u) * v + (N / 2 - v) * u := by
    simpa only [S, sum_map, realForm_one, evenMass, oddMass] using
      exterior_realForm h hN a 1
  have hv : ∑ y ∈ Sᶜ, ∑ x, pairSine x y ^ 2 = ((N : ℝ) - L) * (N / 2) := by
    simp_rw [show ∀ y : Fin N, (∑ x, pairSine x y ^ 2) = N / 2 by
      intro y; simp_rw [pairSine_comm _ y]; exact sum_pairSine_sq h y]
    rw [sum_const, nsmul_eq_mul, card_compl, card_map, card_univ, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_sub hN]
  simp_rw [← sum_add_sum_compl S (fun x ↦ pairSine x _ ^ 2)] at hv
  rw [sum_add_distrib, he, sum_comm] at hv
  change ∑ x ∈ Sᶜ, ∑ y ∈ Sᶜ, pairSine x y ^ 2 = _
  linarith only [hv, congrArg ((N : ℝ) * ·) (oddMass_add_evenMass L t)]

end MPSTensor.WState
