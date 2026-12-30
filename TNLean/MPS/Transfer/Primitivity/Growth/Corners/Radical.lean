/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Normalizer
public import Mathlib.LinearAlgebra.Trace
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.TracePowers
import TNLean.MPS.Transfer.Primitivity.Growth.Columns
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Nondegeneracy on an algebra invariant under commutators

A multiplicatively closed linear space of nilpotents kills a common
nonzero vector. Apply this to the trace radical of a unital algebra.
When a generating space normalizes the algebra under commutators,
the common kernel is invariant under all operators and hence is the
whole vector space.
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

variable {A : Subalgebra F (End F V)} {L : Submodule F (End F V)}

/-- Any multiplicatively closed space of nilpotent operators on a
nontrivial finite-dimensional vector space has a common kernel vector. -/
theorem common_kernel [Nontrivial V] (hm : S * S ≤ S)
    (hn : ∀ X ∈ S, IsNilpotent X) : ∃ v : V, v ≠ 0 ∧ ∀ X ∈ S, X v = 0 := by
  let U (v : V) := S.map (applyₗ v)
  let s := {d : ℕ | ∃ v : V, v ≠ 0 ∧ finrank F (U v) = d}
  have hh : s.Nonempty := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨_, v, hv, rfl⟩
  obtain ⟨v, hv, hd⟩ := Nat.sInf_mem hh
  refine ⟨v, hv, fun X hx ↦ ?_⟩
  by_contra hc
  have he : U (X v) = U v := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨Y, hy, rfl⟩
      exact ⟨_, hm (Submodule.mul_mem_mul hy hx), rfl⟩
    rw [hd]
    exact Nat.sInf_le (show finrank F (U (X v)) ∈ s from ⟨_, hc, rfl⟩)
  obtain ⟨Y, hy, hY⟩ := (show X v ∈ U (X v) by rw [he]; exact ⟨X, hx, rfl⟩)
  apply hc
  apply (End.isUnit_iff _).mp (hn Y hy).isUnit_one_sub |>.1
  rw [map_zero, LinearMap.sub_apply, one_apply_eq_self]
  exact sub_eq_zero.mpr hY.symm

/-- The radical of the trace pairing restricted to the algebra. -/
def radical (A : Subalgebra F (End F V)) : Submodule F (End F V) where
  carrier := {X | X ∈ A ∧ ∀ Y ∈ A, trace F V (X * Y) = 0}
  zero_mem' := ⟨A.zero_mem, by simp⟩
  add_mem' := fun {X Y} hx hy ↦ ⟨A.add_mem hx.1 hy.1, fun Z hz ↦ by
    rw [add_mul, map_add, hx.2 Z hz, hy.2 Z hz, add_zero]⟩
  smul_mem' := fun t X hx ↦ ⟨A.smul_mem hx.1 t, fun Z hz ↦ by
    rw [smul_mul_assoc, map_smul, hx.2 Z hz, smul_zero]⟩

omit [Module.Finite F V] in
/-- It is closed under right multiplication by the algebra. -/
theorem radical_mul (hx : X ∈ radical A) (hy : Y ∈ A) : X * Y ∈ radical A :=
  ⟨A.mul_mem hx.1 hy, fun Z hz ↦ by rw [mul_assoc, hx.2 _ (A.mul_mem hy hz)]⟩

omit [Module.Finite F V] in
/-- Cyclicity of trace carries the action by commutators to the radical. -/
theorem normalizes_radical (hl : L ≤ lieNormalizer A.toSubmodule) :
    L ≤ lieNormalizer (radical A) := by
  intro X hx Y hy
  refine ⟨hl hx _ hy.1, fun Z hz ↦ ?_⟩
  have ht := hy.2 _ (hl hx Z hz)
  rw [mul_sub, map_sub] at ht
  rw [sub_mul, map_sub, ← trace_mul_cycle F Y Z X, mul_assoc, mul_assoc]
  exact sub_eq_zero.mpr (sub_eq_zero.mp ht).symm

/-- Irreducible commutator action forces a nondegenerate trace
pairing on every invariant unital algebra. -/
theorem radical_eq_bot [CharZero F] (he : L ^ N = ⊤) (hl : L ≤ lieNormalizer A.toSubmodule) :
    radical A = ⊥ := by
  cases subsingleton_or_nontrivial V
  · exact Subsingleton.elim _ _
  obtain ⟨v, hv, hV⟩ := common_kernel (S := radical A)
    (Submodule.mul_le.mpr fun _ hx _ hy ↦ radical_mul hx hy.1) (fun X hx ↦ by
      apply Regular.nilpotent_of_traces
      rintro (_ | n) hn
      · omega
      rw [pow_succ']
      exact hx.2 _ (A.pow_mem hx.1 n))
  let U := ⨅ X : radical A, ker X.val
  have hv' : v ∈ U := (Submodule.mem_iInf _).mpr fun X ↦ mem_ker.mpr (hV X.val X.property)
  have hu : U = ⊤ := by
    refine eq_top_of_invariant he (fun hh ↦ hv (show v ∈ (⊥ : Submodule F V) from hh ▸ hv')) ?_
    intro Y hy w hw
    have hzero (X : End F V) (hx : X ∈ radical A) : X w = 0 :=
      mem_ker.mp ((Submodule.mem_iInf _).mp hw ⟨X, hx⟩)
    refine (Submodule.mem_iInf _).mpr fun X ↦ mem_ker.mpr ?_
    have hh := hzero _ (normalizes_radical hl hy X.val X.property)
    rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hzero X.val X.property,
      map_zero, zero_sub, neg_eq_zero] at hh
    exact hh
  exact bot_unique fun X hx ↦ show X = 0 from ker_eq_top.mp
    (top_unique (hu.ge.trans (iInf_le _ (⟨X, hx⟩ : radical A))))

end MPSTensor.WordGrowth.Corners
