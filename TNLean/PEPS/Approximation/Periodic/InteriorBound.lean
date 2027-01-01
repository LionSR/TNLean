/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.Interior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Full trace-norm cost of the boundary

The guaranteed interior occupies `(m-r+1)²` of the `(m+r+2)²`
regular phases. Every other phase is an honest density matrix and
contributes at most two to the distance.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace TNLean.PEPS.Approximation.Periodic

namespace Window

variable {W : Type} {r m q : ℕ}

private theorem ratio (a b m : ℝ) (hab : a ≤ b) (hm : 0 < m) (hmb : m ≤ b) :
    2 * (1 - a ^ 2 / b ^ 2) ≤ 4 * (b - a) / m := by
  have hb := hm.trans_le hmb
  calc
    _ ≤ 4 * (b - a) / b := by
      field_simp
      nlinarith [sq_nonneg (b - a)]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hm hmb

theorem boundary_cost (hr : 0 < r) (hm : r ≤ m) :
    2 * (1 - (Fintype.card (Offset r m) : ℝ) / Fintype.card (Point (period r m))) ≤
      (8 * (r : ℝ) + 4) / m := by
  have h : m - r + 1 + (2 * r + 1) = period r m := by unfold period; omega
  have hb : m ≤ period r m := by unfold period; omega
  simp only [Offset, Point, ManyBody.SquareLatticeVertex, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_pow, ← sq]
  refine (ratio ((m - r + 1 : ℕ) : ℝ) _ _ (Nat.cast_le.mpr (by omega))
    (Nat.cast_pos.mpr (hr.trans_le hm)) (Nat.cast_le.mpr hb)).trans ?_
  have he := congrArg (fun k : ℕ ↦ (k : ℝ)) h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at he
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  push_cast at *
  linarith

variable [Fintype W] [DecidableEq W] (hq : 2 ≤ q) (w : W ↪ Point r)
    (ψ : Ket (Point m) q)

/-- It suffices that the average of the interior marginals is accurate.
No individual interior placement needs to be accurate. -/
theorem limit_error (hr : 0 < r) (hm : r ≤ m)
    (hψ : ‖ψ‖ = 1) (ρ : Density W q) (hρ : traceNorm ρ = 1) :
    traceNorm (limit hq w ψ - ρ) ≤
      traceNorm (interior w ψ hm - ρ) + (8 * (r : ℝ) + 4) / m := by
  let : NeZero (period r m) := ⟨(period_pos _ _).ne'⟩
  rw [limit_eq]
  have he := traceNorm_expect_subset (good hr hm) (regular hq w ψ)
    (traceNorm_regular hq w ψ hψ) ρ hρ
  simp only [regular_good] at he
  exact he.trans (add_le_add le_rfl (boundary_cost hr hm))

end Window

end TNLean.PEPS.Approximation.Periodic
