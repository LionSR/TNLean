/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Graded.Threshold
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Transporting a cyclic resolution to endomorphisms

This interface allows computations with matrix products and projections
in the original algebra. The well-ordered alphabet and the observation
spaces of the dimension argument remain internal to the proof.

Project result.
-/

@[expose] public section

noncomputable section

open Module LinearMap Wielandt

namespace MPSTensor.WordGrowth.Graded

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {m n : ℕ} {S : Submodule F (End F V)}

/-- Exact-length stabilization expressed in any presentation of the algebra.
This also avoids any restriction on the cardinality of a generating alphabet. -/
theorem pow_eq_range_of_equiv {B : Type*} [Ring B] [Algebra F B]
    (e : B ≃ₐ[F] End F V) (T : Submodule F B) (P : ℕ → End F B)
    (hm : 0 < m) (hp : ∀ j, P (j + m) = P j) (hu : P 0 1 = 1)
    (hs : ∀ {i} {X}, X ∈ T ^ i → ∀ j Y, P (i + j) (X * Y) = X * P j Y)
    (ho : ∀ {i j}, i < j → j < i + m → ∀ {X}, X ∈ T ^ i → P j X = 0)
    (he : ∃ N, ∀ j ≥ N, T ^ j = range (P j))
    (hd : 0 < finrank F V) (hn : bound (finrank F V) m ≤ n) :
    T ^ n = range (P n) := by
  let S := T.map e.toLinearMap
  let R (j : ℕ) := e.toLinearMap.comp ((P j).comp e.symm.toLinearMap)
  have ha (j : ℕ) (Y : B) : R j (e Y) = e (P j Y) := by simp [R]
  have hb (j : ℕ) : (T ^ j).map e.toLinearMap = S ^ j :=
    Submodule.map_pow T e.toAlgHom j
  have hc (j : ℕ) : (range (P j)).map e.toLinearMap = range (R j) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
      exact ⟨e X, ha j X⟩
    · rintro _ ⟨Y, rfl⟩
      exact ⟨_, mem_range_self _ (e.symm Y), rfl⟩
  suffices hex : ∃ r : Resolution S m, r.proj = R by
    obtain ⟨r, hr⟩ := hex
    apply Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
    rw [hb, hc, r.pow_eq_range hd hn, hr]
  · refine ⟨⟨R, hm, fun j ↦ by simp only [R, hp], ?_, ?_, ?_, ?_⟩, rfl⟩
    · simpa only [map_one, hu] using ha 0 1
    · intro i X hx j Y
      rw [← hb] at hx
      obtain ⟨X, hx, rfl⟩ := hx
      obtain ⟨Y, rfl⟩ := e.surjective Y
      change R (i + j) (e X * e Y) = e X * R j (e Y)
      rw [← map_mul, ha, ha, hs hx, map_mul]
    · intro i j hij hj X hx
      rw [← hb] at hx
      obtain ⟨X, hx, rfl⟩ := hx
      change R j (e X) = 0
      rw [ha, ho hij hj hx, map_zero]
    · obtain ⟨N, hN⟩ := he
      exact ⟨N, fun j hj ↦ by rw [← hb, hN j hj, hc]⟩

end MPSTensor.WordGrowth.Graded
