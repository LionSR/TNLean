/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.Diagonal
public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Variation
public import TNLean.MPS.Transfer.Primitivity.Growth.NullityOne
import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Block
import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Factors
import TNLean.MPS.Transfer.Primitivity.Growth.Corners.Reach
import TNLean.MPS.Transfer.Primitivity.Growth.Pencil.SmallDimension
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The only possible obstruction at the companion length

If the word space is still proper, every normalized subspace has
full Lie normalizer. Thus the companion power is exactly the trace
hyperplane and separation holds at every earlier positive length.
In particular the cyclic orbit reduction applies unconditionally
to any failure.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth

variable {F V W Z : Type*} [Field F]
variable [AddCommGroup V] [Module F V] [Module.Finite F V]
variable [AddCommGroup W] [Module F W]
variable [AddCommGroup Z] [Module F Z]

open Corners Regular

variable {S T : Submodule F (End F V)} {X Y : End F V} {n N : ℕ}

namespace Pencil.Failure

variable [CharZero F] [IsAlgClosed F] {D : ℕ} (h : Failure S D N)

include h

/-- At failure every normalized subspace has full Lie normalizer. -/
theorem normalizer (ht : IsNormalizedBy T S) : lieNormalizer T = ⊤ := by
  obtain ⟨B, hb⟩ := h.exists_unit
  have he := ht.lie_pow_eq_top hb h.full
  obtain ⟨X, hx, hX⟩ := h.exists_three hb
  obtain ⟨s⟩ := split_of_three (h.diagonal hb hx) hX (Pencil.relative_powers ht hb hx)
  exact s.lie_full he ((algebra_dichotomy h ht s.normalizes_algebra).resolve_right
    (s.nonscalar he))

/-- Positive normalized powers contain every traceless operator. -/
theorem trace_le (hn : 0 < n) (ht : IsNormalizedBy (S ^ n) S) :
    ker (trace F V) ≤ S ^ n := by
  have hp : (S ^ n) ^ N = ⊤ := by
    rw [← pow_mul]
    exact Wielandt.submodule_pow_eq_top_of_le h.active h.full (Nat.le_mul_of_pos_left _ hn)
  exact trace_ker_le_of_lieNormalizer_eq_top h.two hp (h.normalizer ht)

/-- No earlier positive length can be normalized. -/
theorem earlier (hn : 0 < n) (hm : n ≤ D * (D - 1)) : ¬ IsNormalizedBy (S ^ n) S := by
  intro ht
  obtain ⟨B, hb⟩ := h.exists_unit
  exact h.proper (Wielandt.submodule_pow_eq_top_of_le (Nat.succ_pos n)
    (full_succ_of_trace_ker_le hb B.isUnit h.active h.full (h.trace_le hn ht))
    (Nat.succ_le_succ hm))

/-- The companion power is normalized. -/
theorem normalized : IsNormalizedBy (S ^ (D * (D - 1) + 1)) S := by
  obtain ⟨B, hb⟩ := h.exists_unit
  obtain ⟨j, hj, hk, ht⟩ := exists_normalized_power hb B.isUnit
    (k := D * (D - 1) + 1) (by rw [h.dim])
  rcases hk.eq_or_lt with he | he
  · rw [← he]; exact ht
  exact (h.earlier hj (Nat.le_of_lt_succ he) ht).elim

/-- The companion power of a putative counterexample has codimension
one and is precisely the space of traceless operators. -/
theorem hyperplane : S ^ (D * (D - 1) + 1) = ker (trace F V) := by
  have hl := h.trace_le (Nat.succ_pos _) h.normalized
  apply le_antisymm _ hl
  intro X hx
  apply mem_ker.mpr
  by_contra ht
  apply h.proper
  apply top_unique
  intro Y _
  apply Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ (trace F V Y / trace F V X) hx) |>.mp
  apply hl
  rw [mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ht, sub_self]

/-- The orbit of a single difference must fill the entire
commutator image. -/
theorem cyclic_difference :
    ∃ B : (End F V)ˣ, Separated S B D N ∧ ∃ X ∈ layer S B 1,
      finrank F (orbit (turn B) (diff B X)) = D * (D - 1) := by
  obtain ⟨A, ha⟩ := h.exists_unit
  let s := Finset.Icc 1 (D * (D - 1))
  have hs (j : ℕ) (hj : j ∈ s) : ∃ B ∈ S, IsUnit B ∧ Separates S B B j := by
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hj
    by_contra! hc
    exact h.earlier h₁ h₂ fun B hb hu ↦ not_not.mp (hc B hb hu)
  obtain ⟨B, hb, hu, hh⟩ := exists_common_separator ha A.isUnit s hs
  have hsep : Separated S hu.unit D N :=
    ⟨h.dim, le_trans (by decide) h.six, h.active, h.full, hb, h.traceless hb, h.hyperplane.le,
      fun j hj hj' ↦ hh j (Finset.mem_Icc.mpr ⟨hj, hj'⟩)⟩
  exact hsep.exists_long fun _ ↦ h.traceless

end Pencil.Failure

end MPSTensor.WordGrowth
