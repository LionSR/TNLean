/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Words
public import TNLean.MPS.Transfer.Primitivity.Growth.Long.Window
import Mathlib.Algebra.CharZero.Infinite

/-!
# Scalar identities from the first return

Test the same homogeneous relation at every translate. The nonzero
terminal evaluation cancels from each identity, leaving just the
scalar constraints on the sites.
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

open Regular Pencil

variable {B : (End F V)ˣ} {D i j k m : ℕ}

namespace First

variable {a : ℕ} {f g : ℕ → End F V →ₗ[F] F}
  (h : First S B X D N m) (p : ProductRule S a (D + 1) f g)
include h p

/-- A first return and a product functional give the scalar constraints on
`D + 1` positions. -/
theorem window [IsAlgClosed F] [CharZero F] :
    ∃ (c : F) (b : ℕ → F), Window (fun i ↦ g i B.val) (fun i ↦ g i (B.val * X)) D m c b := by
  obtain ⟨c, b, hc, hr⟩ := h.relation
  have hx := mem_one.mp h.mem
  refine ⟨c, b, h.two_le, h.four, hc, ?_, ?_, ?_⟩
  · intro i hi hi' hz
    obtain ⟨Y, hy, hn⟩ := p.letter i (by omega)
    obtain ⟨a, b, rfl⟩ := h.span Y hy
    apply hn
    rw [map_add, map_smul, map_smul, hi', hz, smul_zero, smul_zero, add_zero]
  · intro i j hj hj' hi
    obtain ⟨Z, hz, hn⟩ := p.live i (by omega)
    have he := p.insert_two h.letter hx hz hj (by omega)
    rw [h.short_word hj hj', zero_mul, map_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hn
  · intro i hi
    obtain ⟨Z, hz, hn⟩ := p.live i (by omega)
    apply mul_right_cancel₀ hn
    rw [← p.insert_two h.letter hx hz h.pos_m (by omega), hr, add_mul, smul_mul_assoc,
      Finset.sum_mul, map_add, map_smul, smul_eq_mul, map_sum, add_mul, mul_assoc c,
      Finset.sum_mul]
    congr 1
    · rw [← p.power h.letter hz (j := m + 1) (by omega), Nat.add_assoc i m]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc (b j),
      p.insert_one h.letter hx hz (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (by omega)]

end First

end MPSTensor.WordGrowth.Long
