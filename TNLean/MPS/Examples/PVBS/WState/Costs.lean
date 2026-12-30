/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.SingleOffsets

/-!
# Charging isolated particles across the ring

For an isolatable particle we assign a signed cost at every window
offset, including offsets at which some other particle is also
present. A nonnegative total suffices. A multiply occupied window has
at most two charges to pay, each at most half the vacuum reward.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing
open scoped ComplexOrder MatrixOrder

namespace MPSTensor.WState

open Dicke IntervalDispersion Real

variable {N L : ℕ} [NeZero N]

variable {a : Fin N} {i : Fin L} {σ : Fin N → Fin 2} {hN : L ≤ N}
  {c : Fin N → Fin L → ℝ} {w : ℝ}

/-- Only particles that occur alone in some window are charged. -/
def offsetCost (hN : L ≤ N) (σ : Fin N → Fin 2) (c : Fin N → Fin L → ℝ)
    (x : Fin N) (i : Fin L) : ℝ :=
  if WindowIsolated hN (occupied σ) x then c x i else 0

/-- Sum of the assigned costs in one window. -/
def windowCost (hN : L ≤ N) (a : Fin N) (σ : Fin N → Fin 2) (c : Fin N → Fin L → ℝ) : ℝ :=
  ∑ i, offsetCost hN σ c (ringWindow hN a i) i

/-- Reorder by particle. -/
theorem sum_windowCost (hN : L ≤ N) (σ : Fin N → Fin 2) (c : Fin N → Fin L → ℝ) :
    ∑ a, windowCost hN a σ c =
      ∑ x with WindowIsolated hN (occupied σ) x, ∑ i, c x i := by
  rw [show ∑ a, windowCost hN a σ c = _ from sum_ringWindow_offsets hN (offsetCost hN σ c)]
  rw [sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : WindowIsolated hN (occupied σ) x <;> simp [offsetCost, h]

/-- A multiply occupied window can pay the assigned costs. -/
theorem windowCost_le (hw : 0 ≤ w) (ha : 2 ≤ weight (σ ∘ ringWindow hN a))
    (hc : ∀ x i, i ∉ singleOffsets hN σ x → c x i ≤ w / 2) :
    windowCost hN a σ c ≤ w := by
  let S := univ.filter (fun i ↦ WindowIsolated hN (occupied σ) (ringWindow hN a i))
  have hs : S.card ≤ 2 := card_windowIsolated_le_two hN (occupied σ) a
  have hu (i : Fin L) : i ∉ singleOffsets hN σ (ringWindow hN a i) := by
    intro h
    rw [(ringWindow_mem_singleOffsets hN).mp h, weight_singleDown] at ha
    omega
  simp only [windowCost, offsetCost, ← sum_filter]
  refine (sum_le_card_nsmul _ _ (w / 2) (fun i _ ↦ hc _ i (hu i))).trans ?_
  rw [nsmul_eq_mul]
  change (S.card : ℝ) * _ ≤ _
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hs)
    (by positivity : 0 ≤ w / 2)).trans_eq (by push_cast; ring)

omit [NeZero N] in
private theorem offsetCost_zero (h : σ (ringWindow hN a i) = 0) :
    offsetCost hN σ c (ringWindow hN a i) i = 0 := by
  rw [offsetCost, ite_eq_right]
  intro hs
  simpa [-ringWindow_apply, occupied, h] using hs.1

omit [NeZero N] in
theorem windowCost_vacuum (h : σ ∘ ringWindow hN a = 0) : windowCost hN a σ c = 0 :=
  sum_eq_zero fun i _ ↦ offsetCost_zero (congrFun h i)

theorem windowCost_singleDown (h : σ ∘ ringWindow hN a = singleDown i) :
    windowCost hN a σ c = c (ringWindow hN a i) i := by
  have he (j : Fin L) : σ (ringWindow hN a j) = if j = i then 1 else 0 := congrFun h j
  have hi := windowIsolated_of_mem_singleOffsets ((ringWindow_mem_singleOffsets hN).mpr h)
  rw [windowCost, sum_eq_single i]
  · rw [offsetCost, ite_eq_left hi]
  · exact fun j _ hj ↦ offsetCost_zero (by rw [he, ite_eq_right hj])
  simp

end MPSTensor.WState
