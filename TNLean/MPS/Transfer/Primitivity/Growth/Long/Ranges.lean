/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Positions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# First nonzero return

Before a product returns to the image of a relative letter, successive
translated ranges form a direct sum. In particular a return must occur
by one quarter of the dimension.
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

open Regular Pencil

variable {B : (End F V)ˣ} {D i j k m : ℕ}

/-- A pair at its first nonvanishing positive separation. -/
structure First (S : Submodule F (End F V)) (B : (End F V)ˣ) (X : End F V)
    (D N m : ℕ) : Prop extends Pair S B X D N where
  pos_m : 0 < m
  live : atPos B X m * X ≠ 0
  before : ∀ i, 0 < i → i < m → atPos B X i * X = 0

omit [Module.Finite F V] in
/-- Every nearer pair vanishes, at arbitrary translated positions. -/
theorem vanish_between (hz : ∀ i, 0 < i → i < m → atPos B X i * X = 0)
    (hi : i < j) (hj : j < i + m) : atPos B X j * atPos B X i = 0 := by
  rw [← Nat.add_sub_of_le hi.le, pair_add, hz _ (by omega) (by omega), map_zero]

/-- Counting the direct sum of the translated ranges. -/
theorem Pair.pack [CharZero F] (p : Pair S B X D N)
    (hz : ∀ i, 0 < i → i < m → atPos B X i * X = 0) : m * finrank F (range X) ≤ D := by
  have aux (j : ℕ) (hj : j ≤ m) : ∃ U : Submodule F V,
      finrank F U = j * finrank F (range X) ∧
      ∀ i, j ≤ i → i < m → U ≤ ker (atPos B X i) := by
    induction j with
    | zero => exact ⟨⊥, by simp, fun _ _ _ ↦ bot_le⟩
    | succ j ih =>
      obtain ⟨U, hu, hs⟩ := ih (by omega)
      have hd := (p.transverse j).symm.mono_left (hs j le_rfl hj)
      refine ⟨U ⊔ range (atPos B X j), ?_, ?_⟩
      · have he := Submodule.finrank_sup_add_finrank_inf_eq U (range (atPos B X j))
        rw [hd.eq_bot, finrank_bot, add_zero, hu, atPos_rank, ← Nat.succ_mul] at he
        exact he
      intro i hi hi'
      refine sup_le (hs i (by omega) hi') ?_
      rintro _ ⟨v, rfl⟩
      exact mem_ker.mpr (LinearMap.congr_fun (vanish_between hz hi (by omega)) v)
  obtain ⟨U, hu, _⟩ := aux m le_rfl
  rw [← hu, p.dim]
  exact Submodule.finrank_le _

/-- A first return always exists. -/
theorem Pair.first [CharZero F] (p : Pair S B X D N) : ∃ m, First S B X D N m := by
  classical
  have hh : ∃ i, 0 < i ∧ atPos B X i * X ≠ 0 := by
    by_contra! h
    have hl := p.pack (m := D + 1) fun i hi _ ↦ h i hi
    exact (Nat.not_succ_le_self D) ((Nat.le_mul_of_pos_right _ (by
      have := p.high
      omega)).trans hl)
  obtain ⟨hm, ht⟩ := Nat.find_spec hh
  exact ⟨_, p, hm, ht, fun i hi hi' ↦ by
    by_contra hn
    exact Nat.find_min hh hi' ⟨hi, hn⟩⟩

namespace First

variable (h : First S B X D N m)
include h

omit [Module.Finite F V] in
/-- Adjacent letters cannot give the first return. -/
theorem two_le : 2 ≤ m := by
  have := h.pos_m
  by_contra! hc
  exact h.live (by rw [show m = 1 by omega]; exact h.adjacent)

/-- At least four copies of the return length fit into the dimension. -/
theorem four [CharZero F] : 4 * m ≤ D := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ h.high).trans (h.pack h.before)

/-- The return is early enough for the minimal dimension formula. -/
theorem small [CharZero F] : m + 2 < D := by
  have := h.four
  have := h.two_le
  omega

end First

end MPSTensor.WordGrowth.Long
