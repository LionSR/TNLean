/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.Diagonal
import TNLean.MPS.Transfer.Primitivity.Growth.UnitGrowth
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Consecutive increments of one

A proper word space at the proposed extremal length leaves fewer
than `D - 2` extra dimensions beyond strict growth. Among `D - 2`
disjoint intervals of length `D + 1`, one must therefore grow by a
single dimension at every step.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Long

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

open Pencil

variable {B : (End F V)ˣ} {D : ℕ}

/-- A strictly increasing sequence with fewer than `b` excess steps
has a block of `l` consecutive unit increments among its first `l*b` steps. -/
theorem unit_increments (d : ℕ → ℕ) (l b : ℕ)
    (hs : ∀ i < l * b, d i < d (i + 1))
    (he : d (l * b) < d 0 + (l + 1) * b) :
    ∃ a, a + l ≤ l * b ∧ ∀ j < l, d (a + j + 1) = d (a + j) + 1 := by
  have grow (i j : ℕ) (hij : i ≤ j) (hj : j ≤ l * b) : d i + j ≤ d j + i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have := hs j (by omega)
      specialize ih (by omega)
      omega
  suffices ∃ a, a + l ≤ l * b ∧ d (a + l) ≤ d a + l by
    obtain ⟨a, ha, hv⟩ := this
    refine ⟨a, ha, fun j hj ↦ ?_⟩
    have := grow a (a + j) (by omega) (by omega)
    have := grow (a + j + 1) (a + l) (by omega) ha
    have := hs (a + j) (by omega)
    omega
  by_contra! hc
  have bad (k : ℕ) (hk : k ≤ b) : d 0 + (l + 1) * k ≤ d (l * k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      specialize ih (by omega)
      have h := hc (l * k) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk)
      rw [Nat.mul_succ, Nat.mul_succ]
      omega
  exact he.not_ge (bad b le_rfl)

/-- Before the companion length there are `D + 1` consecutive
one-dimensional increments followed by at least one further strict step. -/
theorem increments (h : Failure S D N) (hb : B.val ∈ S) :
    ∃ a, (∀ j < D + 1,
      finrank F (S ^ (a + j + 1) : Submodule F (End F V)) =
        finrank F (S ^ (a + j) : Submodule F (End F V)) + 1) ∧
      finrank F (S ^ (a + (D + 1)) : Submodule F (End F V)) <
        finrank F (S ^ (a + (D + 1) + 1) : Submodule F (End F V)) := by
  let d := fun i : ℕ ↦ finrank F (S ^ i : Submodule F (End F V))
  have hd := h.pos
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by have := h.two; omega)
  have hz : d 0 = 1 := by
    dsimp only [d]
    rw [pow_zero, Submodule.one_eq_span, finrank_span_singleton one_ne_zero]
  have he : finrank F (End F V) = D * D := by rw [h.dim, finrank_linearMap]
  have hl : (D + 1) * (D - 2) + 3 = D * (D - 1) + 1 := by
    obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 + D - 1 = D + 1 by omega, show 2 + D - 2 = D by omega]
    ring
  have hs (i : ℕ) (hi : i ≤ (D + 1) * (D - 2)) : d i < d (i + 1) := by
    apply finrank_lt_of_isUnit hb B.isUnit h.active h.full
    intro hi'
    rcases i.eq_zero_or_pos with rfl | hp
    · unfold d at hz
      rw [hi', finrank_top, he] at hz
      nlinarith
    exact h.proper (Wielandt.submodule_pow_eq_top_of_le hp hi' (by omega))
  have ht : d ((D + 1) * (D - 2)) < d 0 + (D + 1 + 1) * (D - 2) := by
    by_contra! hc
    apply h.proper
    apply full_of_intermediate hb B.isUnit h.active h.full
      (show (D + 1) * (D - 2) ≤ D * (D - 1) + 1 by omega)
    rw [he]
    have eq : (D + 1 + 1) * (D - 2) + 4 = D * D := by
      obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hd
      rw [show 2 + D - 2 = D by omega]
      ring
    change _ ≤ d _ + _
    omega
  obtain ⟨a, ha, hg⟩ := unit_increments d (D + 1) (D - 2) (fun i hi ↦ hs i hi.le) ht
  exact ⟨a, hg, hs _ ha⟩

end MPSTensor.WordGrowth.Long
