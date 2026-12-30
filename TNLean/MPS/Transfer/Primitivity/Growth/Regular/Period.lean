/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Symmetry
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Rank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Finite periods from high-rank modes

A cyclic subspace of the commutator image in which all eigenvectors
have corank at most one is fixed by the `D`th power of conjugation.
Its preimage under the difference is fixed as well.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Regular

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

omit [Module.Finite F V] in
/-- The difference of two powers takes values in the image of
the corresponding first-order difference. -/
theorem pow_sub_mem (X : End F V) (v : V) (μ : F) (n : ℕ) :
    (X ^ n) v - μ ^ n • v ∈ range (X - μ • 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := (range (X - μ • 1)).add_mem
      (mem_range_self _ ((X ^ n) v)) ((range (X - μ • 1)).smul_mem μ ih)
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, smul_sub,
      sub_add_sub_cancel, smul_smul, ← pow_succ', ← mul_apply_eq_comp, ← pow_succ'] at hh
    exact hh

variable [IsAlgClosed F]

/-- An invariant subspace with root-of-unity eigenvalues and no
generalized eigenvectors is periodic. -/
theorem periodic_of_modes {U : Submodule F V} (hs : ∀ w ∈ U, X w ∈ U)
    (hm : ∀ (μ : F) v, v ∈ U → v ≠ 0 → X v = μ • v →
      μ ^ n = 1 ∧ v ∉ range (X - μ • 1)) (w : V) (hw : w ∈ U) : (X ^ n) w = w := by
  let A := X ^ n - 1
  let W := U.map A
  have ha : W ≤ U := by
    rintro _ ⟨z, hz, rfl⟩
    change (X ^ n) z - z ∈ U
    apply U.sub_mem _ hz
    exact orbit_le hz hs (pow_mem_orbit _ _ _)
  have hh (z : V) (hz : z ∈ W) : X z ∈ W := by
    obtain ⟨y, hy, rfl⟩ := hz
    refine ⟨X y, hs y hy, ?_⟩
    change (X ^ n) (X y) - X y = X ((X ^ n) y - y)
    rw [map_sub, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']
  have ht : W = ⊥ := by
    by_contra h
    obtain ⟨μ, z, hz, hne, he⟩ := eigen_mem h hh
    obtain ⟨hμ, hr⟩ := hm μ z (ha hz) hne he
    obtain ⟨y, _, rfl⟩ := hz
    apply hr
    have hl := pow_sub_mem X y μ n
    rw [hμ, one_smul] at hl
    exact hl
  have hz : A w ∈ W := Submodule.mem_map_of_mem hw
  rw [ht] at hz
  exact sub_eq_zero.mp hz

variable [CharZero F] {B : (End F V)ˣ}

/-- When every eigenmode in the orbit of a difference has corank at
most one, the original operator returns after `D` steps. -/
theorem periodic_of_rank (hd : 0 < finrank F V) (hb : IsRegular B.val)
    (ht : trace F V B.val = 0)
    (hr : ∀ (μ : F) Y, Y ∈ orbit (turn B) (diff B X) → Y ≠ 0 → turn B Y = μ • Y →
      finrank F V - 1 ≤ finrank F (range Y)) :
    (turn B ^ finrank F V) X = X := by
  let U := orbit (turn B) (diff B X)
  have hper (Z : End F V) (hz : Z ∈ U) : (turn B ^ finrank F V) Z = Z :=
    periodic_of_modes (U := U) (fun _ H ↦ apply_mem_orbit H)
      (fun μ Y hy hn he ↦ eigenmode hd hb ht hn he (hr μ Y hy hn he)) Z hz
  have hi : U ≤ range (diff B) := by
    refine orbit_le (mem_range_self _ _) ?_
    rintro _ ⟨Z, rfl⟩
    exact ⟨turn B Z, diff_turn _ _⟩
  let Y := (turn B ^ finrank F V) X - X
  have hy : Y ∈ U := by
    suffices h : ∀ n : ℕ, (turn B ^ n) X - X ∈ U from h _
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp,
        ← sub_add_sub_cancel (turn B ((turn B ^ n) X)) (turn B X) X, ← map_sub]
      exact U.add_mem (apply_mem_orbit ih) (mem_orbit _ _)
  have he : turn B Y = (1 : F) • Y := by
    have hh := hper (diff B X) (mem_orbit _ _)
    rw [diff_apply, map_sub, ← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp] at hh
    unfold Y
    rw [one_smul, map_sub]
    rw [sub_eq_iff_eq_add.mp hh]
    abel
  apply sub_eq_zero.mp
  by_contra h
  exact (eigenmode hd hb ht h he (hr 1 Y hy h he)).2 (by rw [one_smul]; exact hi hy)

end MPSTensor.WordGrowth.Regular
