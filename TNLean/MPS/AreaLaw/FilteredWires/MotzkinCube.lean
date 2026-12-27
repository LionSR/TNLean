/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.MotzkinCoordinates
public import TNLean.MPS.AreaLaw.FilteredWires.Inverse
public import TNLean.MPS.AreaLaw.FilteredWires.Box

/-!
# Log Schmidt rank in the physical three-dimensional box

For the central cube the unfiltered minor has size `s^(R³)`. The cost
of the inverse list is controlled by the same six boundary strips.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real ManyBody
open scoped Matrix

namespace TNLean.MPS.AreaLaw.FilteredWires.Motzkin

open Gate Box

private theorem card_middle (R : ℕ) : (side (3 * R) R R).card = R := by
  refine card_eq_of_bijective (fun i (h : i < R) ↦ ⟨R + i, by omega⟩) ?_ ?_ ?_
  · intro j hj
    rw [side, mem_interval] at hj
    exact ⟨j.val - R, by omega, Fin.ext (by dsimp; omega)⟩
  · intro i hi
    rw [side, mem_interval]
    dsimp
    omega
  · intro i j _ _ h
    exact Nat.add_left_cancel (congrArg Fin.val h)

/-- The log rank lower bound after a physical circuit and any nonzero
rescaling, including normalization. The spin basis `e` is any enumeration
of the `2s+1` letters. There is no smallness hypothesis for this bound. -/
theorem cube_log_rank {q s R r d : ℕ} (e : Fin q ≃ Letter s) (hs : 2 ≤ s)
    {t : ℝ} (ht : 0 < t)
    {l : List (Gate (Columns (3 * R) (3 * R)) (3 * R) q)} (hl : Box.Circuit l r d)
    (hu : ∀ h ∈ l, IsUnit h.matrix) {a : ℂ} (ha : a ≠ 0) :
    let D := cube (3 * R) (3 * R) (3 * R) R R R R
    let ψ := regroup (wires q D) fun _ ↦ state e (3 * R) t
    let k : ℕ := (2 * r + 1) ^ 3 * (6 * r * d)
    (R : ℝ) ^ 3 * log s - k * log q * R ^ 2 ≤
      log (schmidtRank (a • (circuit D l *ᵥ ψ)) : ℝ) := by
  intro D ψ k
  have hq : 1 ≤ q := by
    have h := (e.symm none).isLt
    omega
  have hc : (side (3 * R) R R ×ˢ side (3 * R) R R).card = R ^ 2 := by
    rw [card_product, card_middle, sq]
  have hr : s ^ (R ^ 3) ≤ schmidtRank ψ := rank_physical e hc ht
  have h := log_rank_inverse ψ ha (circuit_inverse D hu)
    (pow_pos (by omega : 0 < s) _) hr
    (inverse_rank D hq (k := k) (R := R) (hl.surface R R R R))
  simpa only [Nat.cast_pow, log_pow] using h

end TNLean.MPS.AreaLaw.FilteredWires.Motzkin

end
