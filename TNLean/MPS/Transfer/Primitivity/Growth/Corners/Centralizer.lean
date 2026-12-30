/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Simplicity
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Idempotents in the normalizer of a simple algebra

Every idempotent normalizing the algebra by commutators either
belongs to the algebra or commutes with it. Moreover, products
between nonzero elements of these two algebras cannot vanish.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Corners

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

variable {A : Subalgebra F (End F V)} {L : Submodule F (End F V)} {P : End F V}

/-- The commutant of the operator algebra. -/
abbrev commutant (A : Subalgebra F (End F V)) : Subalgebra F (End F V) :=
  Subalgebra.centralizer F (A : Set (End F V))

omit [Module.Finite F V] in
/-- Multiplication across the two spaces commutes. -/
theorem swap (hx : X ∈ A) (hy : Y ∈ commutant A) : X * Y = Y * X :=
  (Subalgebra.mem_centralizer_iff F).mp hy X hx

variable [IsAlgClosed F] [CharZero F]
variable (he : L ^ N = ⊤) (hl : L ≤ lieNormalizer A.toSubmodule)
include he hl

/-- Nonzero factors on opposite sides have nonzero product. -/
theorem mul_nonzero (hx : X ∈ A) (hy : Y ∈ commutant A) (hx' : X ≠ 0) (hy' : Y ≠ 0) :
    X * Y ≠ 0 := by
  intro h
  let I := A.toSubmodule ⊓ ker (mulRight F Y)
  have hi : IdealIn I A := by
    refine ⟨inf_le_left, fun U hu V hv ↦ ⟨A.mul_mem hu hv.1, ?_⟩,
      fun U hu V hv ↦ ⟨A.mul_mem hu.1 hv, ?_⟩⟩
    · change U * V * Y = 0
      rw [mul_assoc, show V * Y = 0 from hv.2, mul_zero]
    change U * V * Y = 0
    rw [mul_assoc, swap hv hy, ← mul_assoc, show U * Y = 0 from hu.2, zero_mul]
  have hxI : X ∈ I := ⟨hx, h⟩
  have h1 : 1 ∈ I := by
    rw [hi.eq he hl (fun hh ↦ hx' (show X ∈ (⊥ : Submodule F (End F V)) from hh ▸ hxI))]
    exact A.one_mem
  exact hy' ((one_mul Y).symm.trans h1.2)

/-- A normalizing idempotent lies entirely on one side. -/
theorem idempotent_choice (hp : P ∈ lieNormalizer A.toSubmodule) (hP : P * P = P) :
    P ∈ A ∨ P ∈ commutant A := by
  by_cases hc : P ∈ commutant A
  · exact .inr hc
  rw [commutant, Subalgebra.mem_centralizer_iff] at hc
  push Not at hc
  obtain ⟨X, hx, hn⟩ := hc
  let I := A.toSubmodule ⊓ A.toSubmodule.comap (mulRight F P)
  have hi : IdealIn I A := by
    refine ⟨inf_le_left, fun U hu V hv ↦ ⟨A.mul_mem hu hv.1, ?_⟩,
      fun U hu V hv ↦ ⟨A.mul_mem hu.1 hv, ?_⟩⟩
    · change U * V * P ∈ A
      rw [mul_assoc]
      exact A.mul_mem hu hv.2
    change U * V * P ∈ A
    have hh := A.sub_mem (A.mul_mem (show U * P ∈ A from hu.2) hv)
      (A.mul_mem hu.1 (hp V hv))
    rwa [mul_sub, ← mul_assoc, sub_sub_cancel, ← mul_assoc] at hh
  let Z := P * X - X * P
  have hz : Z ∈ A := hp X hx
  have him : Z ∈ I := by
    refine ⟨hz, ?_⟩
    change Z * P ∈ A.toSubmodule
    apply (A.toSubmodule.smul_mem_iff (two_ne_zero : (2 : F) ≠ 0)).mp
    have hs : P * Z + Z * P = Z := by
      unfold Z
      rw [mul_sub, sub_mul, ← mul_assoc P P, hP, mul_assoc X P, hP, ← mul_assoc,
        sub_add_sub_cancel]
    rw [two_smul, show Z * P + Z * P = Z - (P * Z - Z * P) by
      conv => rhs; lhs; rw [← hs]
      abel]
    exact A.sub_mem hz (hp Z hz)
  have hnI : I ≠ ⊥ := fun hh ↦ hn (sub_eq_zero.mp (show
    Z ∈ (⊥ : Submodule F (End F V)) from hh ▸ him)).symm
  have h1 : 1 ∈ I := by rw [hi.eq he hl hnI]; exact A.one_mem
  exact .inl (by simpa using (show 1 * P ∈ A from h1.2))

end MPSTensor.WordGrowth.Corners
