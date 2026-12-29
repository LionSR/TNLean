/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Regular.Flag
import TNLean.MPS.Transfer.Primitivity.Growth.Regular.TracePowers
import TNLean.MPS.Transfer.Primitivity.Growth.Corank.TracePairing
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# An orbit is short or fills the commutator image

With the trace pairing twisted by the reference power, the orthogonal
complement of an invariant flag space is exactly the inverse image of
the complementary flag space under the difference map. Thus the latter
space is invariant as well. If it is nonzero it contains the initial
letter difference, hence the orbit.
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

variable {B : (End F V)ˣ} {i j t D : ℕ}

omit [Module.Finite F V] in
/-- Conjugation commutes with multiplication by a reference power. -/
theorem turn_mul_pow (B : (End F V)ˣ) (n : ℕ) (Y : End F V) :
    turn B (B.val ^ n * Y) = B.val ^ n * turn B Y := by
  have h := diff_mul_pow B n Y
  rwa [diff_apply, diff_apply, mul_sub, sub_left_inj] at h

/-- Each iterate maps a conjugation-invariant subspace onto itself. -/
theorem preimage_turn (hs : ∀ Y ∈ S, turn B Y ∈ S) (hy : Y ∈ S) (n : ℕ) :
    ∃ Z ∈ S, (turn B ^ n) Z = Y := by
  induction n generalizing Y with
  | zero => exact ⟨Y, hy, by simp⟩
  | succ n ih =>
    have he : turn B (turn B⁻¹ Y) = Y := by simpa using turn_inverse B⁻¹ Y
    obtain ⟨Z, hz, hZ⟩ := ih (mem_of_apply_mem (turn_injective B) hs (by rw [he]; exact hy))
    exact ⟨Z, hz, by rw [pow_succ', mul_apply_eq_comp, hZ, he]⟩

namespace Separated

variable (h : Separated S B D N)

include h

private theorem orthogonal (he : t + j = D * (D - 1))
    (hs : ∀ Y ∈ flag S B t, turn B Y ∈ flag S B t)
    (hy : Y ∈ flag S B t) (hx : diff B X ∈ flag S B j) :
    trace F V (B.val ^ (D * (D - 1) + 1) * Y * X) = 0 := by
  let k := D * (D - 1) + 1
  obtain ⟨Z, hz, heq⟩ := hx
  have ht : trace F V (B.val ^ k * Y * Z) = 0 := by
    obtain ⟨A, ha, hA⟩ := preimage_turn hs hy j
    have hm := product_mem (flag_le h.letter t ha) hz
    rw [hA, show t + 1 + j = k by unfold k; omega] at hm
    rw [mul_assoc]
    exact mem_ker.mp (h.vanish (mem_layer.mp hm))
  suffices trace F V (B.val ^ k * Y * (Z - X)) = 0 by
    rw [mul_sub, map_sub, ht, zero_sub, neg_eq_zero] at this
    exact this
  have hc : turn B⁻¹ (Z - X) = Z - X := by
    have hh : turn B (Z - X) = Z - X := sub_eq_zero.mp (by
      rw [← diff_apply, map_sub, heq, sub_self])
    exact (congrArg (turn B⁻¹) hh).symm.trans (turn_inverse B _)
  obtain ⟨A, _, rfl⟩ := hy
  rw [← diff_mul_pow, diff_apply, sub_mul, map_sub, trace_turn, hc, sub_self]

private theorem invariant (he : t + j = D * (D - 1)) [Infinite F]
    (hs : ∀ Y ∈ flag S B t, turn B Y ∈ flag S B t) :
    ∀ Y ∈ flag S B j, turn B Y ∈ flag S B j := by
  let U := (flag S B j).comap (diff B)
  let W := U ⊔ U.map (turn B)
  let k := D * (D - 1) + 1
  let T := (flag S B t).map (mulLeft F (B.val ^ k))
  have hl : finrank F T + finrank F W ≤ finrank F (End F V) := by
    apply Corank.finrank_add_le_of_trace_mul_eq_zero
    rintro _ ⟨Y, hy, rfl⟩ _ hx
    obtain ⟨A, ha, _, ⟨C, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨R, hr, hR⟩ := preimage_turn hs hy 1
    rw [pow_one] at hR
    rw [mulLeft_apply, mul_add, map_add, h.orthogonal he hs hy ha, zero_add, ← hR,
      ← turn_mul_pow, trace_turn, turn_inverse]
    exact h.orthogonal he hs hr hc
  have hu : finrank F T + finrank F U = finrank F (End F V) := by
    unfold T U
    rw [finrank_map_mulLeft _ (B.isUnit.pow k), Corank.finrank_comap,
      inf_eq_left.mpr (show flag S B j ≤ _ from map_le_range),
      h.dimension (by omega), h.dimension (by omega),
      ← (diff B).finrank_range_add_finrank_ker, ← h.last, h.dimension le_rfl, ← add_assoc, he]
  have hw : W = U := (Submodule.eq_of_le_of_finrank_le
    (show U ≤ W from le_sup_left) (by omega)).symm
  rintro _ ⟨X, hx, rfl⟩
  rw [← diff_turn]
  have hX : X ∈ U := Submodule.mem_map_of_mem hx
  exact (show U.map (turn B) ≤ U from
    (show U.map (turn B) ≤ W from le_sup_right).trans hw.le) (Submodule.mem_map_of_mem hX)

/-- A proper orbit of a letter difference has at most half the
dimension of the commutator image. -/
theorem dichotomy [Infinite F] (hx : X ∈ layer S B 1)
    (ht : finrank F (orbit (turn B) (diff B X)) = t) :
    2 * t ≤ D * (D - 1) ∨ t = D * (D - 1) := by
  have hm := h.orbit_le_max X
  by_cases hc : t = D * (D - 1)
  · exact Or.inr hc
  let j := D * (D - 1) - t
  have he : t + j = D * (D - 1) := by unfold j; omega
  have hi := h.invariant he (by
    rw [h.flag_eq_orbit hx ht]
    exact fun _ hw ↦ apply_mem_orbit hw)
  have hl := orbit_le (X := turn B)
    (flag_mono h.letter (show 1 ≤ j by omega) (Submodule.mem_map_of_mem hx)) hi
  have hh := Submodule.finrank_mono hl
  rw [ht, h.dimension (by omega)] at hh
  exact Or.inl (by omega)

end Separated

end MPSTensor.WordGrowth.Regular
