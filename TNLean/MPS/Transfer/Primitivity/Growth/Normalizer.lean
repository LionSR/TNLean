/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Generic
import TNLean.MPS.Transfer.Primitivity.Growth.MaxRank
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Lie normalizer of an invariant power

Suppose the subspace `T` is invariant under conjugation by every unit
of `S`. The Lie normalizer of `T` then contains `B⁻¹ S` for each such
unit `B`. This is a purely algebraic differentiation argument. Moreover
the Lie normalizer inherits any full power of `S`.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

/-- Invariance under conjugation by all invertible one-letter combinations.
The inclusion of subspaces is automatically an equality. -/
def IsNormalizedBy (T S : Submodule F (End F V)) : Prop :=
  ∀ B ∈ S, IsUnit B → T.map (mulRight F B) ≤ T.map (mulLeft F B)

/-- The Lie normalizer of a subspace, including all scalars. -/
def lieNormalizer (T : Submodule F (End F V)) : Submodule F (End F V) where
  carrier := {X | ∀ Y ∈ T, X * Y - Y * X ∈ T}
  zero_mem' _ _ := by simp
  add_mem' := by
    intro X Y hx hy Z hz
    rw [add_mul, mul_add, add_sub_add_comm]
    exact T.add_mem (hx Z hz) (hy Z hz)
  smul_mem' := by
    intro c X hx Y hy
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact T.smul_mem _ (hx Y hy)

omit [Module.Finite F V] in
/-- The scalar identity belongs to every Lie normalizer. -/
theorem one_mem_lieNormalizer (T : Submodule F (End F V)) :
    1 ∈ lieNormalizer T := fun Z _ ↦ by simp

omit [Module.Finite F V] in
/-- The normalizer is closed under commutators. -/
theorem commutator_mem_lieNormalizer (hx : X ∈ lieNormalizer T) (hy : Y ∈ lieNormalizer T) :
    X * Y - Y * X ∈ lieNormalizer T := by
  intro Z hz
  have h := T.sub_mem (hx _ (hy _ hz)) (hy _ (hx _ hz))
  convert h using 1
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

/-- For an invertible letter, conjugation preserves the subspace in
both directions. -/
theorem IsNormalizedBy.eq (h : IsNormalizedBy T S) (hx : X ∈ S) (hu : IsUnit X) :
    T.map (mulRight F X) = T.map (mulLeft F X) := by
  apply Submodule.eq_of_le_of_finrank_le (h X hx hu)
  have hr := finrank_range_of_inj (f := (mulRight F X).comp T.subtype)
    (fun _ _ he ↦ Subtype.ext (hu.mul_right_cancel he))
  rw [range_comp, Submodule.range_subtype] at hr
  rw [hr, finrank_map_mulLeft T hu]

variable {B : (End F V)ˣ}

omit [Module.Finite F V] in
/-- Conjugation by the inverse of a letter preserves a normalized space. -/
theorem IsNormalizedBy.conj_inv (h : IsNormalizedBy T S) (hb : B.val ∈ S) (hx : X ∈ T) :
    (B⁻¹).val * X * B.val ∈ T := by
  obtain ⟨Z, hz, he⟩ := h _ hb B.isUnit (Submodule.mem_map_of_mem (f := mulRight F B.val) hx)
  rw [mulLeft_apply, mulRight_apply] at he
  rwa [mul_assoc, ← he, ← mul_assoc, Units.inv_mul, one_mul]

/-- Conjugation by a letter preserves a normalized space. -/
theorem IsNormalizedBy.conj (h : IsNormalizedBy T S) (hb : B.val ∈ S) (hx : X ∈ T) :
    B.val * X * (B⁻¹).val ∈ T := by
  have hm := Submodule.mem_map_of_mem (f := mulLeft F B.val) hx
  rw [← h.eq hb B.isUnit] at hm
  obtain ⟨Z, hz, he⟩ := hm
  rw [mulLeft_apply, mulRight_apply] at he
  rwa [← he, mul_assoc, Units.mul_inv, mul_one]

/-- The Lie normalizer inherits conjugation invariance. -/
theorem IsNormalizedBy.lie_conj (h : IsNormalizedBy T S) (hb : B.val ∈ S)
    (hx : X ∈ lieNormalizer T) :
    (B⁻¹).val * X * B.val ∈ lieNormalizer T := by
  intro Z hz
  have hm := h.conj_inv hb (hx _ (h.conj hb hz))
  simpa only [mul_sub, sub_mul, mul_assoc, Units.inv_mul, Units.mul_inv,
    Units.inv_mul_cancel_left, mul_one, one_mul] using hm

/-- An algebraic derivative of conjugation invariance, valid in
arbitrary characteristic over an infinite field. -/
theorem IsNormalizedBy.relative_mem [Infinite F] (h : IsNormalizedBy T S)
    (hb : B.val ∈ S) (hx : X ∈ S) : (B⁻¹).val * X ∈ lieNormalizer T := by
  intro Z hz
  let Y := (B⁻¹).val * X
  let L := (mulLeft F Y).comp T.subtype
  by_contra hc
  have he : Y * Z - Z * Y ∉ range T.subtype := by rwa [Submodule.range_subtype]
  obtain ⟨t, ht⟩ := ((finite_mem_range_pencil T.subtype_injective L he).union
    (finite_not_isUnit isUnit_one Y)).exists_notMem
  have hu : IsUnit (t • (1 : End F V) - Y) := not_not.mp fun h ↦ ht (.inr h)
  have heq : B.val * (t • 1 - Y) = t • B.val - X := by
    unfold Y
    rw [mul_sub, mul_smul_comm, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
  have hv := B.isUnit.mul hu
  rw [heq] at hv
  have hm := h _ (S.sub_mem (S.smul_mem t hb) hx) hv
    (Submodule.mem_map_of_mem (f := mulRight F (t • B.val - X)) (h.conj hb hz))
  obtain ⟨U, huT, hu'⟩ := hm
  rw [mulLeft_apply, mulRight_apply, ← heq, mul_assoc, mul_assoc, mul_assoc,
    ← mul_assoc (B⁻¹).val, Units.inv_mul, one_mul] at hu'
  have hh := B.isUnit.mul_left_cancel hu'
  refine ht (.inl ⟨⟨U - Z, T.sub_mem huT hz⟩, ?_⟩)
  change t • (U - Z) - Y * (U - Z) = Y * Z - Z * Y
  rw [← show (t • (1 : End F V) - Y) * (U - Z) = t • (U - Z) - Y * (U - Z)
    by rw [sub_mul, smul_mul_assoc, one_mul], mul_sub, hh, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  abel

/-- Every full power of the letter space gives a full power of the Lie
normalizer. In particular the latter generates all operators. -/
theorem IsNormalizedBy.lie_pow_eq_top [Infinite F] (h : IsNormalizedBy T S) (hb : B.val ∈ S)
    (he : S ^ N = ⊤) : lieNormalizer T ^ N = ⊤ := by
  let L := lieNormalizer T
  have hh (n : ℕ) (Y : End F V) (hy : Y ∈ L ^ n) : (B⁻¹).val * Y * B.val ∈ L ^ n := by
    induction n generalizing Y with
    | zero =>
      rw [pow_zero, Submodule.one_eq_span] at hy ⊢
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact Submodule.mem_span_singleton.mpr ⟨t, by simp⟩
    | succ n ih =>
      rw [pow_succ] at hy ⊢
      refine Submodule.mul_induction_on hy (C := fun Y ↦ (B⁻¹).val * Y * B.val ∈ L ^ n * L)
        (fun X hx Y hy ↦ ?_) (fun _ _ h₁ h₂ ↦ by
          rw [mul_add, add_mul]; exact Submodule.add_mem _ h₁ h₂)
      simpa only [mul_assoc, Units.mul_inv_cancel_left] using
        Submodule.mul_mem_mul (ih X hx) (h.lie_conj hb hy)
  have hm (n : ℕ) (Y : End F V) (hy : Y ∈ S ^ n) : (B⁻¹).val ^ n * Y ∈ L ^ n := by
    induction n generalizing Y with
    | zero =>
      simpa only [pow_zero, one_mul] using hy
    | succ n ih =>
      rw [pow_succ] at hy ⊢
      refine Submodule.mul_induction_on hy (C := fun Y ↦ (B⁻¹).val ^ (n + 1) * Y ∈ L ^ n * L)
        (fun X hx Y hy ↦ ?_) (fun _ _ h₁ h₂ ↦ by
          rw [mul_add]; exact Submodule.add_mem _ h₁ h₂)
      rw [pow_succ']
      simpa only [mul_assoc, Units.mul_inv_cancel_left] using
        Submodule.mul_mem_mul (hh n _ (ih X hx)) (h.relative_mem hb hy)
  apply top_unique
  intro Y _
  have hu := hm N (B.val ^ N * Y) (by rw [he]; exact Submodule.mem_top)
  rwa [← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    inv_pow, Units.inv_mul, one_mul] at hu

end MPSTensor.WordGrowth
