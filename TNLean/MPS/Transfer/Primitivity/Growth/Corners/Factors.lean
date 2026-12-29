/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Letters
import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Opposite
import TNLean.MPS.Transfer.Primitivity.Growth.UnitGrowth
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Growth in a pair of commuting algebras

When each shifted letter space lies on one side, the divided words
are products of two nested spaces. Until saturation, at least one
factor grows at each step. This gives an additive bound in the two
dimensions. Three projections on each side then rule out any proper
nonscalar normalized algebra under failure of the companion bound.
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

open Regular Pencil

variable {A : Subalgebra F (End F V)} {B : (End F V)ˣ} {D j : ℕ}

omit [Module.Finite F V] in
/-- Dimension is unchanged on dividing by the reference power. -/
theorem dim_layer (S : Submodule F (End F V)) (B : (End F V)ˣ) (n : ℕ) :
    finrank F (layer S B n) = finrank F (S ^ n : Submodule F (End F V)) := by
  rw [← finrank_map_mulLeft _ (B.isUnit.pow n)]
  apply congrArg fun T : Submodule F (End F V) ↦ finrank F T
  apply le_antisymm
  · rintro _ ⟨X, hx, rfl⟩
    exact mem_layer.mp hx
  intro X hx
  refine ⟨_, divide_mem hx B, ?_⟩
  rw [mulLeft_apply, ← mul_assoc, ← Units.val_pow_eq_pow_val,
    ← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv, one_mul]

section
omit [Module.Finite F V]

private theorem one_side (he : S ^ N = ⊤) (B : (End F V)ˣ)
    (hs : ∀ i, letters S B i ≤ A.toSubmodule) : A.toSubmodule = ⊤ := by
  have hh (i : ℕ) : layer S B i ≤ A.toSubmodule := by
    induction i with
    | zero => rw [layer_zero]; exact Submodule.one_le.mpr A.one_mem
    | succ i ih =>
      rw [layer_succ]
      exact Submodule.mul_le.mpr fun _ hx _ hy ↦ A.mul_mem (hs i hx) (ih hy)
  exact top_unique ((layer_eq_top (B := B) |>.mpr he).ge.trans (hh N))

private theorem grow {U W : Submodule F (End F V)} (h1 : 1 ∈ W) (hu : U ≤ A.toSubmodule)
    (hw : W ≤ A.toSubmodule) : U ≤ W * U ∧ W * U ≤ A.toSubmodule := by
  refine ⟨fun X hx ↦ ?_, Submodule.mul_le.mpr fun _ hx _ hy ↦ A.mul_mem (hw hx) (hu hy)⟩
  simpa using Submodule.mul_mem_mul h1 hx

private theorem exchange {U W : Submodule F (End F V)} (hu : U ≤ A.toSubmodule)
    (hw : W ≤ (commutant A).toSubmodule) : W * U = U * W := by
  apply le_antisymm
  · refine Submodule.mul_le.mpr fun X hx Y hy ↦ ?_
    rw [← swap (A := A) (hu hy) (hw hx)]
    exact Submodule.mul_mem_mul hy hx
  refine Submodule.mul_le.mpr fun X hx Y hy ↦ ?_
  rw [swap (A := A) (hu hx) (hw hy)]
  exact Submodule.mul_mem_mul hy hx

end

/-- At cost one per step, split a divided word space into its
two ordered subproducts. -/
theorem factor_growth [Nontrivial V] (hb : B.val ∈ S) (hn : 0 < N) (he : S ^ N = ⊤)
    (hs : ∀ i, letters S B i ≤ A.toSubmodule ∨ letters S B i ≤ (commutant A).toSubmodule)
    (hp : S ^ j ≠ ⊤) :
    ∃ U ≤ A.toSubmodule, ∃ W ≤ (commutant A).toSubmodule,
      layer S B j = U * W ∧ j + 2 ≤ finrank F U + finrank F W := by
  induction j with
  | zero =>
    refine ⟨1, Submodule.one_le.mpr A.one_mem, 1, Submodule.one_le.mpr (commutant A).one_mem,
      by simp [layer_zero], ?_⟩
    rw [Submodule.one_eq_span, finrank_span_singleton (one_ne_zero (α := End F V))]
  | succ j ih =>
    have hj : S ^ j ≠ ⊤ := fun hj ↦ hp (layer_eq_top (B := B) |>.mp
      (top_unique ((layer_eq_top.mpr hj).ge.trans (layer_step hb _))))
    obtain ⟨U, hu, W, hw, hf, hd⟩ := ih hj
    have hh : layer S B (j + 1) ≠ layer S B j := by
      intro hh
      have hr := congrArg (fun T : Submodule F (End F V) ↦ finrank F T) hh
      rw [dim_layer, dim_layer] at hr
      exact (finrank_lt_of_isUnit hb B.isUnit hn he hj).ne hr.symm
    rw [layer_succ, hf, ← mul_assoc] at hh ⊢
    rcases hs j with ha | hc
    · obtain ⟨hl, hle⟩ := grow (one_mem_letters hb j) hu ha
      have hl' := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl
        (fun H ↦ hh (congrArg (· * W) H.symm)))
      exact ⟨_, hle, W, hw, rfl, by omega⟩
    rw [exchange hu hc, mul_assoc] at hh ⊢
    obtain ⟨hl, hle⟩ := grow (one_mem_letters hb j) hw hc
    have hl' := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hl
      (fun H ↦ hh (congrArg (U * ·) H.symm)))
    exact ⟨U, hu, _, hle, rfl, by omega⟩

/-- Under failure, an algebra invariant under commutators with the
Lie normalizer of a normalized space is scalar or full. -/
theorem algebra_dichotomy [CharZero F] [IsAlgClosed F] (h : Failure S D N)
    (ht : IsNormalizedBy T S) (hl : lieNormalizer T ≤ lieNormalizer A.toSubmodule) :
    A.toSubmodule = ⊤ ∨ (commutant A).toSubmodule = ⊤ := by
  by_contra! hc
  obtain ⟨B, hb⟩ := h.exists_unit
  have hs := letters_side h hb ht hl
  obtain ⟨i, hi⟩ : ∃ i, letters S B i ≤ A.toSubmodule := by
    by_contra! h'
    exact hc.2 (one_side h.full B fun i ↦ (hs i).resolve_left (h' i))
  obtain ⟨j, hj⟩ : ∃ j, letters S B j ≤ (commutant A).toSubmodule := by
    by_contra! h'
    exact hc.1 (one_side h.full B fun j ↦ (hs j).resolve_right (h' j))
  obtain ⟨p⟩ := letters_split h hb hi
  obtain ⟨q⟩ := letters_split h hb hj
  have hbnd := capacity (ht.lie_pow_eq_top hb h.full) hl p q
  have hd := h.pos
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (h.dim ▸ by omega)
  obtain ⟨U, hu, W, hw, _, hle⟩ := factor_growth hb h.active h.full hs h.proper
  have hu' := Submodule.finrank_mono hu
  have hw' := Submodule.finrank_mono hw
  rw [← h.dim] at hbnd
  have hm : D * (D - 1) + D = D * D := by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (by nlinarith)]
  nlinarith

end MPSTensor.WordGrowth.Corners
