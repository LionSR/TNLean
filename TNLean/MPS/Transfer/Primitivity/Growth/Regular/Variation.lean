/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Short
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Derivative
import TNLean.MPS.Transfer.Primitivity.Growth.Generic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Variation rules out a family of short orbits

A common separator persists off a finite set on every line through
it. If every such unit had scalar `D`th power, a sum of `D` translates
of the relative letter would be scalar. Subtracting the mean turns
it into a cyclic vector *inside* the difference space. Its full orbit
would then already fit in the layer of the same length, contrary to
separation.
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

variable {B : (End F V)ˣ} {D : ℕ}

namespace Separated

variable (h : Separated S B D N)

include h

private theorem no_mean [CharZero F] (hx : X ∈ layer S B 1) (hn : diff B X ≠ 0)
    (a : F) (ha : (∑ i ∈ Finset.range D, (turn B ^ i) X) = a • 1) : False := by
  let W := orbit (turn B) (diff B X)
  let t := finrank F W
  have ht : 0 < t := Nat.pos_of_ne_zero (fun hh ↦ hn (show
    diff B X ∈ (⊥ : Submodule F (End F V)) by
      rw [← Submodule.finrank_eq_zero.mp (show finrank F W = 0 from hh)]; exact mem_orbit _ _))
  have hM := h.orbit_le_max X
  have hc (i : ℕ) : X - (turn B ^ i) X ∈ W := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hsub := W.sub_mem ih (pow_mem_orbit (turn B) (diff B X) i)
      rwa [diff_apply, map_sub, ← mul_apply_eq_comp, ← pow_succ, sub_sub_sub_cancel_right]
        at hsub
  have hm := W.sum_mem (t := Finset.range D) fun i _ ↦ hc i
  rw [Finset.sum_sub_distrib, ha, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul F]
    at hm
  have hd := h.pos
  have hd' : (D : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let c := (D : F)⁻¹ * a
  let Y := X - c • 1
  have hy : Y ∈ W := by
    have hh := W.smul_mem (D : F)⁻¹ hm
    rwa [smul_sub, inv_smul_smul₀ hd', smul_smul] at hh
  have hY : Y ∈ layer S B 1 := Submodule.sub_mem _ hx
    (Submodule.smul_mem _ c (identity_mem h.letter 1))
  have hw : orbit (turn B) Y = W := by
    apply le_antisymm (orbit_le hy fun _ hv ↦ apply_mem_orbit hv)
    apply orbit_le _ (fun _ hv ↦ apply_mem_orbit hv)
    have hh : diff B Y = diff B X := by
      have hu := (diff_eq_zero B (X := 1)).mpr (Commute.one_left _)
      rw [show Y = X - c • 1 from rfl, map_sub, map_smul, hu, smul_zero, sub_zero]
    rw [← hh, diff_apply]
    exact Submodule.sub_mem _ (apply_mem_orbit (mem_orbit _ _)) (mem_orbit _ _)
  apply flag_not_le (h.shift t ht hM)
  rw [h.flag_eq_orbit hx (show finrank F W = t from rfl)]
  change W ≤ _
  rw [← hw, ← initial_eq_orbit (show finrank F (orbit (turn B) Y) = t by rw [hw])]
  exact initial_le.mpr fun i hi ↦ layer_mono h.letter hi (h.translate hY i)

private theorem many [Infinite F] (hy : Y ∈ S) (hz : ∀ A ∈ S, trace F V A = 0) :
    {t : F | ∃ C : (End F V)ˣ, C.val = t • B.val + Y ∧ Separated S C D N}.Infinite := by
  let s := Finset.Icc 1 (D * (D - 1))
  let bad (i : ℕ) := {t : F | IsUnit (t • B.val - -Y) ∧
    ¬ Separates S (t • B.val - -Y) (t • B.val - -Y) i}
  have hs : (⋃ i ∈ s, bad i).Finite :=
    s.finite_toSet.biUnion (t := bad) fun i hi ↦ finite_lose_shift _ B.isUnit
      (h.shift i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  refine (hs.union (finite_not_isUnit B.isUnit (-Y))).infinite_compl.mono ?_
  intro t ht
  have hu : IsUnit (t • B.val - -Y) := not_not.mp fun hh ↦ ht (.inr hh)
  have hm : t • B.val - -Y ∈ S := S.sub_mem (S.smul_mem _ h.letter) (S.neg_mem hy)
  refine ⟨hu.unit, sub_neg_eq_add _ _, h.dim, h.pos, h.active, h.full, hm, hz _ hm,
    h.vanish, fun i hi hi' hc ↦ ?_⟩
  exact ht (.inl (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨hi, hi'⟩, hu, fun hs ↦ hs hc⟩))

/-- Some common separator has a relative letter whose difference
generates the entire commutator space. -/
theorem exists_long [CharZero F] [IsAlgClosed F] (hz : ∀ A ∈ S, trace F V A = 0) :
    ∃ C : (End F V)ˣ, Separated S C D N ∧ ∃ X ∈ layer S C 1,
      finrank F (orbit (turn C) (diff C X)) = D * (D - 1) := by
  by_contra! hc
  have hp (C : (End F V)ˣ) (hC : Separated S C D N) := hC.power_scalar (hc C hC)
  obtain ⟨X, hx, hn⟩ := h.exists_start
  have hd := h.pos
  have hm := sum_mem_of_pencil (B := B) (X := X) (S := Submodule.span F {1})
    (show 0 < D by omega) ((h.many (mem_one.mp hx) hz).mono (by
      rintro t ⟨C, he, hC⟩
      obtain ⟨c, hpow⟩ := hp C hC
      rw [Set.mem_ofPred_eq, ← he, hpow]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  obtain ⟨b, hb⟩ := hp B h
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (h.dim ▸ by omega)
  have hb' : b ≠ 0 := by
    intro hh
    exact (B.isUnit.pow D).ne_zero (by rw [hb, hh, zero_smul])
  apply h.no_mean hx hn (b⁻¹ * a)
  rw [← smul_smul, ha, hb, smul_mul_assoc, one_mul, inv_smul_smul₀ hb']

end Separated

end MPSTensor.WordGrowth.Regular
