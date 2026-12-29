/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.WState.PinnedWindows

/-!
# Charging isolated particles across the ring

For an isolated particle we assign a signed cost at every window
offset, including offsets at which some other particle is also
present. The total is exactly zero. There are at most two charges
to pay in any window and each costs at most half the vacuum reward.
-/

@[expose] public section

noncomputable section

open Matrix Finset ManyBody ManyBody.Fermion SpinChain Fin.CommRing IntervalDispersion
open scoped ComplexOrder MatrixOrder Real

namespace MPSTensor.WState

open Dicke

variable {N L : ℕ} [NeZero N]

/-- Window share of the row deficit of each isolatable particle. -/
def offsetCost (hN : L ≤ N) (σ : Fin N → Fin 2) (x : Fin N) (i : Fin L) : ℝ :=
  if WindowIsolated hN (occupied σ) x then
    vacuumWeight N L - tilted (frequency N L) (drift N L (pinnedOffset σ x)) i
  else 0

/-- Sum of the assigned costs in one window. -/
def windowCost (hN : L ≤ N) (a : Fin N) (σ : Fin N → Fin 2) : ℝ :=
  ∑ i, offsetCost hN σ (ringWindow hN a i) i

/-- Exact cancellation, without any assumptions on the particle count. -/
theorem sum_windowCost (hL : 2 ≤ L) (hN : L ≤ N) (σ : Fin N → Fin 2) :
    ∑ a, windowCost hN a σ = 0 := by
  rw [show ∑ a, windowCost hN a σ = _ from sum_ringWindow_offsets hN (offsetCost hN σ)]
  refine sum_eq_zero fun x _ ↦ ?_
  by_cases h : WindowIsolated hN (occupied σ) x
  · simpa only [offsetCost, ite_eq_left h] using
      sum_cost_eq_zero hL N (drift N L (pinnedOffset σ x))
  simp [offsetCost, h]

/-- Even on a multiply occupied window the vacuum credit pays all costs. -/
theorem windowCost_le (hL : 2 ≤ L) (hN : L ≤ N) (a : Fin N) (σ : Fin N → Fin 2) :
    windowCost hN a σ ≤ vacuumWeight N L := by
  let S := univ.filter (fun i ↦ WindowIsolated hN (occupied σ) (ringWindow hN a i))
  have hc : S.card ≤ 2 := card_windowIsolated_le_two hN (occupied σ) a
  have hv := (vacuumWeight_mem hL hN).1
  simp only [windowCost, offsetCost, ← sum_filter]
  refine (sum_le_card_nsmul _ _ (vacuumWeight N L / 2)
    (fun i _ ↦ cost_le_half hL hN (pinnedOffset_mem σ _) i)).trans ?_
  rw [nsmul_eq_mul]
  change (S.card : ℝ) * _ ≤ _
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc)
    (by positivity : 0 ≤ vacuumWeight N L / 2)).trans_eq (by push_cast; ring)

variable {a : Fin N} {i : Fin L} {σ : Fin N → Fin 2} {hN : L ≤ N}

private theorem offsetCost_zero (h : σ (ringWindow hN a i) = 0) :
    offsetCost hN σ (ringWindow hN a i) i = 0 := by
  rw [offsetCost, ite_eq_right]
  intro hs
  simpa [-ringWindow_apply, occupied, h] using hs.1

theorem windowCost_vacuum (h : σ ∘ ringWindow hN a = 0) : windowCost hN a σ = 0 :=
  sum_eq_zero fun i _ ↦ offsetCost_zero (congrFun h i)

theorem windowCost_singleDown (h : σ ∘ ringWindow hN a = singleDown i) :
    windowCost hN a σ = vacuumWeight N L -
      tilted (frequency N L) (drift N L (pinnedOffset σ (ringWindow hN a i))) i := by
  have he (j : Fin L) : σ (ringWindow hN a j) = if j = i then 1 else 0 := congrFun h j
  have hi : WindowIsolated hN (occupied σ) (ringWindow hN a i) := by
    refine ⟨by simp [-ringWindow_apply, occupied, he], a, i, rfl, fun j hj ↦ ?_⟩
    simpa [-ringWindow_apply, occupied, he] using hj
  rw [windowCost, sum_eq_single i]
  · rw [offsetCost, ite_eq_left hi]
  · exact fun j _ hj ↦ offsetCost_zero (by rw [he, ite_eq_right hj])
  simp

end MPSTensor.WState
