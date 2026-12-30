/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Injection
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# One quadratic relation in the two-letter space

Under separation, the three length-two products containing a fixed
reference unit span everything. Completing the product in that
relation gives two shifted letters whose product is a scalar
multiple of the square of the reference.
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

open Regular

variable {B : (End F V)ˣ} {D : ℕ}

/-- Two independent directions span a plane. -/
theorem plane (hd : finrank F S = 2) (hx : X ∈ S) (hn : X ≠ 0) (hy : Y ∈ S)
    (hi : ∀ a : F, Y ≠ a • X) {Z : End F V} (hz : Z ∈ S) :
    ∃ a b : F, Z = a • X + b • Y := by
  have hne : Y ∉ Submodule.span F {X} := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    exact hi a ha.symm
  have he : Submodule.span F {X} ⊔ Submodule.span F {Y} = S := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)) ?_
    rw [Submodule.finrank_sup_span_singleton hne, finrank_span_singleton hn, hd]
  obtain ⟨_, ha, _, hb, rfl⟩ := Submodule.mem_sup.mp (he.ge hz)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hb
  exact ⟨a, b, rfl⟩

/-- An independent letter extends the left shift by one dimension
whenever right and left shifts differ. -/
theorem outside (hd : finrank F S = 2) (hb : B.val ∈ S) (hx : X ∈ S)
    (hi : ∀ a : F, X ≠ a • B.val) (hs : Separates S B.val B.val 1) :
    X * B.val ∉ S.map (mulLeft F B.val) := by
  have : Nontrivial (End F V) := nontrivial_of_ne X (0 • B.val) (hi 0)
  intro hc
  apply hs
  rw [pow_one]
  rintro _ ⟨Y, hy, rfl⟩
  obtain ⟨a, b, rfl⟩ := plane hd hb B.isUnit.ne_zero hx hi hy
  rw [mulRight_apply, add_mul, smul_mul_assoc, smul_mul_assoc]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a
    (show B.val * B.val ∈ S.map (mulLeft F B.val) from Submodule.mem_map_of_mem hb))
    (Submodule.smul_mem _ b hc)

variable [IsAlgClosed F] (h : Separated S B D N)

include h

/-- There are only two independent letters. -/
theorem two : finrank F S = 2 := by
  have hd := h.pos
  have he := early h (n := 1) (by omega)
  rwa [pow_one] at he

/-- The last quadratic product factors after shifting both letters. -/
theorem factor (hx : X ∈ S) (hi : ∀ a : F, X ≠ a • B.val) :
    ∃ a b c : F, (X - a • B.val) * (X - b • B.val) = c • (B.val * B.val) := by
  have hd := h.pos
  have : Nontrivial (End F V) := nontrivial_of_ne X (0 • B.val) (hi 0)
  have hh := Nat.mul_le_mul (show 5 ≤ D from hd) (show 4 ≤ D - 1 by omega)
  have ho := outside (two h) h.letter hx hi (h.shift 1 (by decide) (by omega))
  have he : S.map (mulLeft F B.val) ⊔ Submodule.span F {X * B.val} = S ^ 2 := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [sq]
      apply sup_le _ ((Submodule.span_singleton_le_iff_mem _ _).mpr
        (Submodule.mul_mem_mul hx h.letter))
      rintro _ ⟨Y, hy, rfl⟩
      exact Submodule.mul_mem_mul h.letter hy
    rw [Submodule.finrank_sup_span_singleton ho, finrank_map_mulLeft _ B.isUnit,
      early h (by omega), two h]
  obtain ⟨_, ⟨Y, hy, rfl⟩, _, hb, heq⟩ := Submodule.mem_sup.mp
    (he.ge (show X * X ∈ S ^ 2 by rw [sq]; exact Submodule.mul_mem_mul hx hx))
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨c, a, rfl⟩ := plane (two h) h.letter B.isUnit.ne_zero hx hi hy
  refine ⟨a, b, c + a * b, ?_⟩
  rw [mulLeft_apply, mul_add, mul_smul_comm, mul_smul_comm] at heq
  rw [sub_mul, mul_sub, mul_sub, ← heq, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, add_smul]
  abel

end MPSTensor.WordGrowth.Long
