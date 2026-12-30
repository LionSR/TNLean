/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.Quadratic
public import TNLean.MPS.Transfer.Primitivity.Growth.Normalizer
import TNLean.MPS.Transfer.Primitivity.Growth.UnitGrowth
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Algebra.CharZero.Infinite

/-!
# A relative letter with three distinct eigenvalues

A relative letter space consisting entirely of diagonalizable
operators with at most two eigenvalues each is a unital algebra.
A normalized positive word power is stable under this algebra on
the right, so the next power cannot grow. The existence of a
normalized power by the companion length rules out this case.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Pencil

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

open Regular

variable {B : (End F V)ˣ} {D : ℕ}

private theorem center_trace [CharZero F] (hd : 0 < finrank F V) (h1 : 1 ∈ T)
    (hx : X ∈ T) : ∃ a : F, X - a • 1 ∈ T ∧ trace F V (X - a • 1) = 0 := by
  refine ⟨trace F V X / (finrank F V : F), T.sub_mem hx (T.smul_mem _ h1), ?_⟩
  rw [map_sub, map_smul, smul_eq_mul, trace_one,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne'), sub_self]

/-- Two eigenvalues at most, pointwise, force closure under products. -/
theorem mul_le_of_two [IsAlgClosed F] [CharZero F] (hd : 0 < finrank F V)
    (h1 : 1 ∈ T) (hs : ∀ Z ∈ T, Diagonal Z ∧ ¬HasThree Z) : T * T ≤ T := by
  apply Submodule.mul_le.mpr
  intro X hx Y hy
  obtain ⟨a, hx', ha⟩ := center_trace hd h1 hx
  obtain ⟨b, hy', hb⟩ := center_trace hd h1 hy
  by_cases hn : X - a • 1 = 0
  · rw [sub_eq_zero.mp hn, smul_mul_assoc, one_mul]
    exact T.smul_mem _ hy
  obtain ⟨t, ht⟩ := proportional hs hx' hn ha hy' hb
  obtain ⟨u, v, hv⟩ := (hs X hx).1.quadratic (hs X hx).2
  have hh : X * X ∈ T := hv.symm ▸ T.add_mem (T.smul_mem u hx) (T.smul_mem v h1)
  rw [sub_eq_iff_eq_add.mp ht, mul_add, mul_smul_comm, mul_sub, mul_smul_comm, mul_one,
    mul_smul_comm, mul_one]
  exact T.add_mem (T.smul_mem _ (T.sub_mem hh (T.smul_mem _ hx))) (T.smul_mem _ hx)

/-- A normalized positive power is full if the first divided layer
is closed under products. In fact only normalization by the reference
unit is needed. -/
theorem full_of_relative_algebra (hb : B.val ∈ S) (hn : 0 < n) (hN : 0 < N)
    (he : S ^ N = ⊤) (hs : ¬ Separates S B.val B.val n)
    (ha : layer S B 1 * layer S B 1 ≤ layer S B 1) : S ^ n = ⊤ := by
  let U := layer S B 1
  have hl : S * U ≤ S := by
    refine Submodule.mul_le.mpr fun X hx Y hy ↦ ?_
    have hu : (B⁻¹).val * X ∈ U := mem_one.mpr (by rwa [Units.mul_inv_cancel_left])
    have hm := mem_one.mp (ha (Submodule.mul_mem_mul hu hy))
    rwa [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul] at hm
  have hh : S ^ n * U ≤ S ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [pow_succ, mul_assoc]
    exact Submodule.mul_le.mpr fun _ hx _ hy ↦ Submodule.mul_mem_mul hx (hl hy)
  have hsub : S ^ (n + 1) ≤ (S ^ n).map (mulLeft F B.val) := by
    rw [pow_succ]
    refine Submodule.mul_le.mpr fun X hx Y hy ↦ ?_
    obtain ⟨A, hA, heq⟩ := not_not.mp hs (Submodule.mem_map_of_mem (f := mulRight F B.val) hx)
    have hu : (B⁻¹).val * Y ∈ U := mem_one.mpr (by rwa [Units.mul_inv_cancel_left])
    refine ⟨_, hh (Submodule.mul_mem_mul hA hu), ?_⟩
    rw [mulLeft_apply, ← mul_assoc, ← mulLeft_apply (R := F) B.val A, heq,
      mulRight_apply, mul_assoc, Units.mul_inv_cancel_left]
  by_contra hc
  have ht := Submodule.finrank_mono hsub
  rw [finrank_map_mulLeft _ B.isUnit] at ht
  exact (finrank_lt_of_isUnit hb B.isUnit hN he hc).not_ge ht

/-- Failure forces a relative letter with three or more eigenvalues
for every choice of reference unit. -/
theorem Failure.exists_three [IsAlgClosed F] [CharZero F]
    (h : Failure S D N) (hb : B.val ∈ S) : ∃ X ∈ layer S B 1, HasThree X := by
  by_contra! hc
  have ha := mul_le_of_two (show 0 < finrank F V from (Nat.lt_of_lt_of_le (by decide) h.two))
    (identity_mem hb 1) (fun X hx ↦ ⟨h.diagonal hb hx, hc X hx⟩)
  obtain ⟨n, hn, hk, hs⟩ := exists_normalized_power hb B.isUnit
    (k := D * (D - 1) + 1) (by rw [h.dim])
  have he := full_of_relative_algebra hb hn h.active h.full (not_not.mpr (hs _ hb B.isUnit)) ha
  exact h.proper (Wielandt.submodule_pow_eq_top_of_le hn he hk)

end MPSTensor.WordGrowth.Pencil
