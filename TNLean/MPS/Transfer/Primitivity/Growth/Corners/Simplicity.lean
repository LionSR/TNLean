/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Radical
import TNLean.MPS.Transfer.Primitivity.Growth.Corank.TracePairing
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Short
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# An algebra normalized by generators is simple

The restriction of the trace form to a two-sided ideal is still
nondegenerate. Representing the trace by an element of the ideal
gives its identity, a central idempotent. Every such idempotent
commutes with all the generators.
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

variable {A : Subalgebra F (End F V)} {I L : Submodule F (End F V)} {P : End F V}

/-- Two-sided ideal expressed in the ambient space of endomorphisms. -/
structure IdealIn (I : Submodule F (End F V)) (A : Subalgebra F (End F V)) : Prop where
  le : I ≤ A.toSubmodule
  left : ∀ X ∈ A, ∀ Y ∈ I, X * Y ∈ I
  right : ∀ X ∈ I, ∀ Y ∈ A, X * Y ∈ I

omit [Module.Finite F V] in
/-- Nondegeneracy on the algebra implies nondegeneracy on its ideals. -/
theorem IdealIn.nondegenerate (hi : IdealIn I A) (hr : radical A = ⊥)
    (hx : X ∈ I) (ht : ∀ Y ∈ I, trace F V (X * Y) = 0) : X = 0 := by
  have hzero (Y : End F V) (hy : Y ∈ I) : X * Y = 0 := by
    have hm : X * Y ∈ radical A :=
      ⟨A.mul_mem (hi.le hx) (hi.le hy), fun Z hz ↦ by rw [mul_assoc, ht _ (hi.right _ hy _ hz)]⟩
    exact (hr ▸ hm : X * Y ∈ (⊥ : Submodule F (End F V)))
  suffices X ∈ radical A from (hr ▸ this : X ∈ (⊥ : Submodule F (End F V)))
  refine ⟨hi.le hx, fun Y hy ↦ ?_⟩
  have hn : IsNilpotent (X * Y) := ⟨2, by
    rw [pow_two, ← mul_assoc, mul_assoc X Y X, hzero _ (hi.left _ hy _ hx), zero_mul]⟩
  exact (isNilpotent_trace_of_isNilpotent hn).eq_zero

private theorem represent (hi : IdealIn I A) (hr : radical A = ⊥) :
    ∃ P ∈ I, ∀ Y ∈ I, trace F V (P * Y) = trace F V Y := by
  let f : I →ₗ[F] Dual F I := I.subtype.dualMap.comp (Corank.tracePair.comp I.subtype)
  have hf : Function.Injective f := by
    apply ker_eq_bot.mp
    refine ker_eq_bot'.mpr fun P hp ↦ Subtype.ext ?_
    exact hi.nondegenerate hr P.property fun Y hy ↦ LinearMap.congr_fun hp ⟨Y, hy⟩
  obtain ⟨P, hp⟩ := (injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hf ((trace F V).comp I.subtype)
  exact ⟨P.val, P.property, fun Y hy ↦ LinearMap.congr_fun hp ⟨Y, hy⟩⟩

/-- Every ideal of a trace-nondegenerate algebra has its own unit. -/
theorem IdealIn.unit (hi : IdealIn I A) (hr : radical A = ⊥) :
    ∃ P ∈ I, ∀ Y ∈ I, P * Y = Y ∧ Y * P = Y := by
  obtain ⟨P, hp, ht⟩ := represent hi hr
  refine ⟨P, hp, fun Y hy ↦ ⟨?_, ?_⟩⟩
  · refine sub_eq_zero.mp (hi.nondegenerate hr (I.sub_mem (hi.left P (hi.le hp) Y hy) hy)
      fun Z hz ↦ ?_)
    rw [sub_mul, map_sub, mul_assoc, ht _ (hi.right Y hy Z (hi.le hz)), sub_self]
  · refine sub_eq_zero.mp (hi.nondegenerate hr (I.sub_mem (hi.right Y hy P (hi.le hp)) hy)
      fun Z hz ↦ ?_)
    rw [sub_mul, map_sub, mul_assoc, trace_mul_comm F Y, mul_assoc,
      ht _ (hi.right Z hz Y (hi.le hy)), trace_mul_comm F Z Y, sub_self]

omit [Module.Finite F V] in
/-- A central idempotent commutes with any infinitesimal normalizer. -/
theorem commute_of_central_idempotent (hp : P ∈ A) (he : P * P = P)
    (hc : ∀ Y ∈ A, P * Y = Y * P) (hx : X ∈ lieNormalizer A.toSubmodule) :
    Commute P X := by
  let Z := X * P - P * X
  have hh : P * Z = Z * P := hc _ (hx P hp)
  have hz : Z * P = 0 := by
    rw [← he, ← mul_assoc, ← hh]
    unfold Z
    rw [mul_sub, sub_mul, ← mul_assoc P X P, mul_assoc (P * X), he, ← mul_assoc P P, he, sub_self]
  have hs : Z * P + P * Z = Z := by
    unfold Z
    rw [sub_mul, mul_sub, mul_assoc X P, he, ← mul_assoc P P, he, ← mul_assoc, sub_add_sub_cancel]
  rw [hh, hz, add_zero] at hs
  exact (sub_eq_zero.mp hs.symm).symm

/-- A nonzero two-sided ideal of the normalized algebra is the
entire algebra. -/
theorem IdealIn.eq [IsAlgClosed F] [CharZero F] (hi : IdealIn I A)
    (he : L ^ N = ⊤) (hl : L ≤ lieNormalizer A.toSubmodule) (hn : I ≠ ⊥) :
    I = A.toSubmodule := by
  obtain ⟨P, hp, hu⟩ := hi.unit (radical_eq_bot he hl)
  have hc (Y : End F V) (hy : Y ∈ A) : P * Y = Y * P := by
    rw [← (hu _ (hi.right _ hp _ hy)).2, mul_assoc]
    exact (hu _ (hi.left _ hy _ hp)).1
  obtain ⟨a, ha⟩ := Regular.scalar_of_commute (X := P) he (fun _ hx ↦
    commute_of_central_idempotent (hi.le hp) (hu _ hp).1 hc (hl hx))
  have hne : a ≠ 0 := by
    intro hz
    obtain ⟨Y, hy, hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact hy' (by rw [← (hu Y hy).1, ha, hz, zero_smul, zero_mul])
  rw [ha] at hp
  have h1 : 1 ∈ I := (I.smul_mem_iff hne).mp hp
  exact le_antisymm hi.le fun Y hy ↦ by simpa using hi.right _ h1 Y hy

end MPSTensor.WordGrowth.Corners
