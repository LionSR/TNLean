/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.TracePowers
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Rank
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Rank loss in the intersection of a centralizer and the commutator image

A centralizing commutator has vanishing power traces. For a traceless
unit it must lose at least two dimensions. Otherwise its nilpotent
flag forces the unit to have a single eigenvalue.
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

variable {P : End F V}

omit [Module.Finite F V] in
/-- A commuting operator killing the kernel of a nilpotent is nilpotent. -/
theorem nilpotent_of_kills (hn : IsNilpotent P) (hc : Commute P X) (hk : ker P ≤ ker X) :
    IsNilpotent X := by
  have h (n : ℕ) : ker (P ^ n) ≤ ker (X ^ n) := by
    induction n with
    | zero => rw [pow_zero, pow_zero]
    | succ n ih =>
      intro z hz
      rw [pow_succ, mem_ker, mul_apply_eq_comp] at hz
      have h' := mem_ker.mp (ih (mem_ker.mpr hz))
      rw [pow_succ', mem_ker, mul_apply_eq_comp]
      apply mem_ker.mp
      apply hk
      rw [mem_ker, ← mul_apply_eq_comp, (hc.pow_right n).eq, mul_apply_eq_comp, h']
  obtain ⟨n, he⟩ := hn
  exact ⟨n, ker_eq_top.mp (top_unique ((ker_eq_top.mpr he).ge.trans (h n)))⟩

/-- A traceless unit cannot commute with a nilpotent of nullity one. -/
theorem rank_loss_of_nilpotent [CharZero F] [IsAlgClosed F] (hd : 0 < finrank F V)
    (hx : IsUnit X) (ht : trace F V X = 0) (hc : Commute P X) (hn : IsNilpotent P) :
    finrank F (range P) < finrank F V - 1 := by
  by_contra! h
  have hr : finrank F (ker P) ≤ 1 := by
    have := P.finrank_range_add_finrank_ker
    omega
  have hu : ker P ≠ ⊥ := by
    intro he
    obtain ⟨n, hn⟩ := hn
    have hu := (isUnit_iff_ker_eq_bot _).mpr he
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hd
    exact (hu.pow n).ne_zero hn
  obtain ⟨μ, v, hv, hv', he⟩ := eigen_mem (X := X) hu fun z hz ↦ by
    rw [mem_ker, ← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, mem_ker.mp hz, map_zero]
  have heq : ker P = Submodule.span F {v} :=
    (Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      (hr.trans_eq (finrank_span_singleton hv').symm)).symm
  have hnil : IsNilpotent (X - μ • 1) := by
    refine nilpotent_of_kills hn ?_ ?_
    · change P * (X - μ • 1) = (X - μ • 1) * P
      rw [mul_sub, sub_mul, hc.eq, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    rw [heq, Submodule.span_singleton_le_iff_mem, mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, one_apply_eq_self, he, sub_self]
  have hz := (isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [map_sub, ht, zero_sub, neg_eq_zero, map_smul, trace_one, smul_eq_mul] at hz
  have hμ := (mul_eq_zero.mp hz).resolve_right (Nat.cast_ne_zero.mpr hd.ne')
  apply hv'
  apply (End.isUnit_iff _).mp hx |>.1
  rw [he, hμ, zero_smul, map_zero]

/-- A commuting element of the commutator image is nilpotent. -/
theorem nilpotent_of_commutator [CharZero F] (hc : Commute P X)
    (hp : P ∈ range (sylvester (F := F) X X)) : IsNilpotent P := by
  obtain ⟨Y, hy⟩ := hp
  apply nilpotent_of_traces
  rintro (_ | n) hn
  · omega
  rw [pow_succ, show P ^ n * P = P ^ n * (X * Y - Y * X) from congrArg (P ^ n * ·) hy.symm,
    mul_sub, map_sub, ← mul_assoc, (hc.pow_left n).eq, ← mul_assoc,
    trace_mul_cycle F (P ^ n) Y X, sub_self]

end MPSTensor.WordGrowth.Regular
