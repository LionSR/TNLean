/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Layers
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Deterministic propagation along the reference orbit

For an eigenvector with nonzero relative eigenvalue, the next `m−1`
positions annihilate the input. If the first return always produces
another such eigenvector, every position is determined. This cannot
occur for a letter space with a full power.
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

variable {v : V} {a b : F}

omit [Module.Finite F V] in
/-- Among three eigenvalues one avoids any two specified values. -/
theorem choose_value (h : HasThree X) (a b : F) :
    ∃ t : F, X.HasEigenvalue t ∧ t ≠ a ∧ t ≠ b := by
  obtain ⟨u, v, w, hu, hv, hw, huv, hvw, huw⟩ := h
  by_cases hua : u = a
  · subst a
    by_cases hvb : v = b
    · subst b
      exact ⟨w, hw, huw.symm, hvw.symm⟩
    exact ⟨v, hv, huv.symm, hvb⟩
  by_cases hub : u = b
  · subst b
    by_cases hva : v = a
    · subst a
      exact ⟨w, hw, hvw.symm, huw.symm⟩
    exact ⟨v, hv, hva, huv.symm⟩
  exact ⟨u, hu, hua, hub⟩

namespace First

variable (h : First S B X D N m)
include h

omit [Module.Finite F V] in
/-- All intervening positions vanish on a nonzero eigenspace. -/
theorem gap (hv : X v = a • v) (ha : a ≠ 0) (hi : 0 < i) (hi' : i < m) :
    atPos B X i v = 0 := by
  have he := LinearMap.congr_fun (h.before i hi hi') v
  rw [mul_apply_eq_comp, hv, map_smul, LinearMap.zero_apply] at he
  exact (smul_eq_zero.mp he).resolve_left ha

/-- No input is a simultaneous eigenvector for all positions. -/
theorem no_trajectory [IsAlgClosed F] (hn : v ≠ 0)
    (ht : ∀ i : ℕ, ∃ t : F, atPos B X i v = t • v) : False := by
  have hd : 2 ≤ finrank F V := by rw [← h.dim]; have := h.pos; omega
  apply no_orbit (B := B) hd h.full hn
  intro j
  obtain ⟨t, hv⟩ := ht j
  apply determined h.span
  refine ⟨t, ?_⟩
  rw [mul_apply_eq_comp, ← atPos_apply, hv, map_smul, map_smul]

/-- Some nonzero relative eigenspace fails to return to itself up to
a scalar at the first possible separation. -/
theorem no_cycle [IsAlgClosed F]
    (hs : ∀ (u : V) (t : F), u ≠ 0 → t ≠ 0 → X u = t • u →
      ∃ r : F, r ≠ 0 ∧ atPos B X m u = r • u) : False := by
  obtain ⟨a, ha, hn, _⟩ := choose_value h.three 0 0
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hall (j : ℕ) (u : V) (t : F) (hu : u ≠ 0) (ht : t ≠ 0) (he : X u = t • u) :
      ∃ r : F, atPos B X j u = r • u := by
    induction j using Nat.strong_induction_on generalizing u t with
    | ind j ih =>
      by_cases hj : j = 0
      · exact ⟨t, by rw [hj, atPos_zero, he]⟩
      by_cases hj' : j < m
      · exact ⟨0, by rw [h.gap he ht (by omega) hj', zero_smul]⟩
      obtain ⟨r, hr, hh⟩ := hs u t hu ht he
      have hi := ((End.isUnit_iff _).mp (B.isUnit.pow m)).1
      have hne : (B.val ^ m) u ≠ 0 := fun heq ↦ hu (hi (by rw [heq, map_zero]))
      have hm : X ((B.val ^ m) u) = r • (B.val ^ m) u := by
        rw [← atPos_apply, hh, map_smul]
      have hp := h.pos_m
      obtain ⟨s, heq⟩ := ih (j - m) (by omega) _ r hne hr hm
      refine ⟨s, hi ?_⟩
      rw [map_smul, ← heq, show atPos B X j = (turn B ^ m) (atPos B X (j - m)) by
        rw [← atPos_add, Nat.add_sub_of_le (by omega)]]
      exact atPos_apply B _ _ u
  exact h.no_trajectory hv.2 fun i ↦ hall i v a hv.2 hn hv.apply_eq_smul

/-- A right scalar factor at the first return would instead produce
an input annihilated at all positive positions. -/
theorem no_tail [IsAlgClosed F] (he : atPos B X m * X = b • atPos B X m) : False := by
  have hb : b ≠ 0 := fun hz ↦ h.live (by rw [he, hz, zero_smul])
  obtain ⟨a, ha, hn, hn'⟩ := choose_value h.three 0 b
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  have hs (j : ℕ) : atPos B X (j + m) * atPos B X j = b • atPos B X (j + m) := by
    rw [pair_add, he, map_smul, atPos_add]
  have hall (j : ℕ) (hj : 0 < j) : atPos B X j v = 0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases lt_trichotomy j m with hl | rfl | hl
      · exact h.gap hv.apply_eq_smul hn hj hl
      · have hh := LinearMap.congr_fun he v
        rw [mul_apply_eq_comp, hv.apply_eq_smul, map_smul, LinearMap.smul_apply] at hh
        exact (smul_eq_zero.mp (show (a - b) • atPos B X j v = 0 by
          rw [sub_smul, sub_eq_zero.mpr hh])).resolve_left (sub_ne_zero.mpr hn')
      have hm := h.pos_m
      have hh := LinearMap.congr_fun (hs (j - m)) v
      rw [Nat.sub_add_cancel hl.le, mul_apply_eq_comp, ih _ (by omega) (by omega), map_zero,
        LinearMap.smul_apply] at hh
      exact (smul_eq_zero.mp hh.symm).resolve_left hb
  apply h.no_trajectory hv.2
  intro j
  by_cases hj : j = 0
  · exact ⟨a, by rw [hj, atPos_zero, hv.apply_eq_smul]⟩
  exact ⟨0, by rw [hall j (by omega), zero_smul]⟩

end First

end MPSTensor.WordGrowth.Long
