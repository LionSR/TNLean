/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.SingleOffsets

/-!
# Unshifted sine test at a pinned particle

The ratios in an isolated window are weighted by the unshifted
sine of the distance to a fixed particle outside. On the offsets
where the particle cannot be isolated, each window is charged half
the vacuum reward. The total charge per particle is nonnegative.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke IntervalDispersion Real

variable {N L : ℕ} [NeZero N]

variable {σ : Fin N → Fin 2} {a : Fin N} {i : Fin L} {hL : L ≤ N}

/-- The sine test is evaluated only away from the pin. Give unused
coordinates a positive value as well. -/
def cutSine (N : ℕ) (r : ℝ) : ℝ :=
  if r ∈ Set.Ioo (0 : ℝ) N then sin (π / N * r) else 1

theorem cutSine_pos (N : ℕ) (r : ℝ) : 0 < cutSine N r := by
  unfold cutSine
  split
  · next hr =>
    have hN := hr.1.trans hr.2
    apply sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hr.1)
    rw [div_mul_eq_mul_div, div_lt_iff₀ hN]
    exact mul_lt_mul_of_pos_left hr.2 pi_pos
  exact one_pos

local notation "t" => (π / (N : ℝ))
local notation "w" => uniformWeight N L

/-- Mean positive test value for a uniform move of a particle at
offset `i`, relative to its current value. -/
theorem sum_cutSine (hσ : σ ∘ ringWindow hL a = singleDown i) (hk : weight σ ≠ 1) :
    (∑ j, (L : ℝ)⁻¹ * pinnedTest (cutSine N) hL a
      (Function.extend (ringWindow hL a) (singleDown j) σ)) =
        sineRatio L t (pinnedOffset σ (ringWindow hL a i)) i.val *
          pinnedTest (cutSine N) hL a σ := by
  let r := pinnedOffset σ (ringWindow hL a i)
  have hr : i.val + 1 ≤ r ∧ r + L ≤ N + (i.val : ℝ) := pinnedOffset_window hσ hk
  have hi : (i.val : ℝ) < L := Nat.cast_lt.mpr i.isLt
  have hri : r ∈ Set.Ioo (0 : ℝ) N := ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],
    by linarith⟩
  have he (j : Fin L) : pinnedTest (cutSine N) hL a
        (Function.extend (ringWindow hL a) (singleDown j) σ) =
      sin (t * (r - i.val + j.val)) := by
    have h := pinnedOffset_sub hσ hk j
    rw [coord_sub] at h
    have hj : r - i.val + j.val ∈ Set.Ioo (0 : ℝ) N := by
      constructor
      · linarith [Nat.cast_nonneg (α := ℝ) j.val]
      linarith [Nat.cast_lt (α := ℝ) |>.mpr j.isLt]
    rw [pinnedTest_apply (restrict_extend _ _ _), cutSine, show
      pinnedOffset (Function.extend (ringWindow hL a) (singleDown j) σ) (ringWindow hL a j) =
        r - i.val + j.val by unfold r; linarith only [h], ite_eq_left hj]
  have hs : 0 < sin (t * r) := by
    simpa only [cutSine, ite_eq_left hri] using cutSine_pos N r
  rw [← Finset.mul_sum, sum_congr rfl (fun j _ ↦ he j), pinnedTest_apply hσ,
    show cutSine N (pinnedOffset σ (ringWindow hL a i)) = sin (t * r) from ite_eq_left hri]
  unfold sineRatio
  change _ = _ / (L * sin (t * r)) * sin (t * r)
  rw [← div_div, div_mul_cancel₀ _ hs.ne']
  exact (div_eq_inv_mul _ _).symm

/-- Charge half the vacuum weight on blocked offsets and the full
deficit of the test function on allowed offsets. -/
def sineCost (hL : L ≤ N) (σ : Fin N → Fin 2) (x : Fin N) (i : Fin L) : ℝ :=
  w / 2 + if i ∈ singleOffsets hL σ x then
    w / 2 - sineRatio L t (pinnedOffset σ x) i.val else 0

theorem sum_sineCost_nonneg (hL : L ≤ N) (hk : weight σ ≠ 1) (x : Fin N) :
    0 ≤ ∑ i, sineCost hL σ x i := by
  unfold sineCost
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_sub_distrib,
    sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  linarith only [sum_sineRatio_singleOffsets hL hk x]

theorem sineCost_singleDown (hσ : σ ∘ ringWindow hL a = singleDown i) :
    w - sineCost hL σ (ringWindow hL a i) i =
      sineRatio L t (pinnedOffset σ (ringWindow hL a i)) i.val := by
  rw [sineCost, ite_eq_left ((ringWindow_mem_singleOffsets hL).mpr hσ)]
  ring

end MPSTensor.WState
