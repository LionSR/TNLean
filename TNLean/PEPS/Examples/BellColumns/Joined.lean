/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Terms
import QICLean.Algebra.Matrix.MatrixAux

/-!
# A connected choice of boundary terms

Couple neighbouring bottom rungs and attach one column to the side
spins at each height. Taking a connected graph on the bottom face
connects all columns. These contacts are positive and kill the same
singlet vector, so they preserve the lower bound on the full gap.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

namespace BellColumns

-- Both sides of the cut have grid and side registers.
set_option synthInstance.maxSize 256

variable {I : Type} [Fintype I] [DecidableEq I] (n : ℕ) (E : Finset (I × I)) (i₀ : I)

/-- The bottom edges and the heights of the transverse attachments. -/
abbrev Bond := ↥E ⊕ Fin (n + 1)

/-- Project onto simultaneous occupation of both ends of a bond. On the
side, the end is occupied if either of the two side spins is excited. -/
def attachment (b : Bond n E) : Matrix (Total I n) (Total I n) ℂ :=
  diagonal fun p ↦ match b with
    | .inl e => if p.1 (e.val.1, 0) ≠ hole ∧ p.1 (e.val.2, 0) ≠ hole then 1 else 0
    | .inr k => if p.1 (i₀, k.succ) ≠ hole ∧ (p.2.1 k ∨ p.2.2 k) then 1 else 0

/-- The interaction on the two sides of the physical cut. -/
def contact (b : Bond n E) := decode I n * attachment n E i₀ b * (decode I n)ᴴ

private theorem contact_ground (b : Bond n E) :
    (contact n E i₀ b).PosSemidef ∧ contact n E i₀ b *ᵥ ground I n = 0 := by
  constructor
  · apply PosSemidef.mul_mul_conjTranspose_same
    apply posSemidef_diagonal_iff.mpr
    intro x
    cases b <;> simp only <;> split <;> simp
  · rw [contact, ← mulVec_mulVec, adjoint_ground, ← mulVec_mulVec]
    suffices attachment n E i₀ b *ᵥ Pi.single (vacuum I n) 1 = 0 by rw [this, mulVec_zero]
    cases b <;> simp [attachment, vacuum]

/-- A model with interactions along both the vertical and horizontal directions. -/
def joined := physical I n + ∑ b, contact n E i₀ b

/-- All the original terms, including the noncommuting pin and link, plus
the interactions which join the columns. -/
def joinedTerm : Term I n ⊕ Bond n E → Matrix (Inside I n × Outside I n)
    (Inside I n × Outside I n) ℂ := Sum.elim physicalTerm (contact n E i₀)

theorem sum_joinedTerm : ∑ j, joinedTerm n E i₀ j = joined n E i₀ := by
  rw [Fintype.sum_sum_type]
  simp only [joinedTerm, Sum.elim_inl, Sum.elim_inr, sum_physicalTerm, joined]

theorem joined_frustration_free :
    ‖WithLp.toLp 2 (ground I n)‖ = 1 ∧ ∀ j, (joinedTerm n E i₀ j).PosSemidef ∧
      joinedTerm n E i₀ j *ᵥ ground I n = 0 := by
  refine ⟨ground_norm I n, ?_⟩
  rintro (j | b)
  · exact (frustration_free I n).2 j
  · exact contact_ground n E i₀ b

/-- Uniform gap, with no assumptions on the graph of the bottom face. -/
theorem joined_gap : IsGapped (joined n E i₀) 0 1 ∧ groundSpace (joined n E i₀) 0 =
    Submodule.span ℂ {WithLp.toLp 2 (ground I n)} := by
  obtain ⟨hg, hs⟩ := physical_gap I n
  have hp : (physical I n).PosSemidef := (full_pos I n).mul_mul_conjTranspose_same _
  have hle : physical I n ≤ joined n E i₀ :=
    le_add_of_nonneg_right (posSemidef_sum _ fun b _ ↦ (contact_ground n E i₀ b).1).nonneg
  have hk : groundSpace (physical I n) 0 ≤ groundSpace (joined n E i₀) 0 := by
    rw [hs, Submodule.span_singleton_le_iff_mem, mem_groundSpace_iff_mulVec,
      Complex.ofReal_zero, zero_smul, ← sum_joinedTerm, sum_mulVec]
    exact sum_eq_zero fun j _ ↦ ((joined_frustration_free n E i₀).2 j).2
  exact ⟨hg.of_le hp hle hk, (groundSpace_zero_eq_of_le hp hle hk).trans hs⟩

/-- Removing the additional bonds and the original crossing terms gives
the same interior operator. -/
theorem joined_sub_crossing :
    joined n E i₀ - (decode I n * crossing I n * (decode I n)ᴴ + ∑ b, contact n E i₀ b) =
      regional I n ⊗ₖ (1 : Matrix (Outside I n) (Outside I n) ℂ) := by
  rw [joined, add_sub_add_right_eq_sub, physical_sub_crossing]

/-- The singlet vector satisfies the regional equation in the original
inside and outside registers. -/
theorem regional_ground (I : Type) [Fintype I] [DecidableEq I] :
    (regional I n ⊗ₖ (1 : Matrix (Outside I n) (Outside I n) ℂ)) *ᵥ ground I n = 0 := by
  have h : (crossing I n).PosSemidef :=
    ((posSemidef_sum _ fun i _ ↦ ((pinTerm_pos i).add
      (guardTerm_pos _)).add (hop_posSemidef _ _ _)).kronecker PosSemidef.one).add
      (PosSemidef.one.kronecker (posSemidef_sum _ fun _ _ ↦ Slow.field_pos _))
  refine ((regional_pos I n).kronecker
    (PosSemidef.one (n := Outside I n))).mulVec_eq_zero_left
    (h.mul_mul_conjTranspose_same (decode I n)) _ ?_
  rw [← physical_sub_crossing, sub_add_cancel, ← sum_physicalTerm, sum_mulVec]
  exact sum_eq_zero fun j _ ↦ ((frustration_free I n).2 j).2

end BellColumns
