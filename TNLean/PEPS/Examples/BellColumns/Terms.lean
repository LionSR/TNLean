/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Cut
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Frustration freeness and noncommuting terms

Enumerate the local summands before and after decoding the crossing
singlets. The bottom pin does not commute with the first vertical hop.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped Kronecker ComplexOrder

noncomputable section

namespace BellColumns

-- The product indices include several spaces of functions on the grid.
set_option synthInstance.maxSize 256

/-- Pins, guards, hops, the first side spin, exchanges and transverse pairs. -/
abbrev Term (I : Type) (n : ℕ) :=
  I ⊕ Grid I (n + 1) ⊕ Grid I n ⊕ Unit ⊕ Fin n ⊕ Fin (n + 1)

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

/-- Interactions written in the rung basis. -/
def term : Term I n → Matrix (Total I n) (Total I n) ℂ
  | .inl i => pinTerm i ⊗ₖ 1
  | .inr (.inl a) => guardTerm a ⊗ₖ 1
  | .inr (.inr (.inl (i, k))) => link i k ⊗ₖ 1
  | .inr (.inr (.inr (.inl _))) => 1 ⊗ₖ (Slow.pin n ⊗ₖ 1)
  | .inr (.inr (.inr (.inr (.inl k)))) => 1 ⊗ₖ (Slow.exchange k ⊗ₖ 1)
  | .inr (.inr (.inr (.inr (.inr k)))) => 1 ⊗ₖ Slow.field k

/-- The same interactions with the two halves of each cut pair separated. -/
def physicalTerm (j : Term I n) := decode I n * term j * (decode I n)ᴴ

theorem term_pos (j : Term I n) : (term j).PosSemidef := by
  rcases j with i | a | ⟨i, k⟩ | u | k | k
  · exact (pinTerm_pos i).kronecker PosSemidef.one
  · exact (guardTerm_pos a).kronecker PosSemidef.one
  · exact (hop_posSemidef _ _ _).kronecker PosSemidef.one
  · exact PosSemidef.one.kronecker ((Slow.pin_posSemidef n).kronecker PosSemidef.one)
  · exact PosSemidef.one.kronecker ((Slow.exchange_posSemidef k).kronecker PosSemidef.one)
  · exact PosSemidef.one.kronecker (Slow.field_pos k)

theorem sum_term (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    ∑ j : Term I n, term j = full I n := by
  ext x y
  simp only [Term, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, term,
    Matrix.sum_apply, Matrix.add_apply, kroneckerMap_apply, full, pinned, bulk, Slow.coupled,
    Slow.H, sum_mul, mul_sum, mul_add, add_mul, add_assoc]

theorem sum_physicalTerm (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    ∑ j : Term I n, physicalTerm j = physical I n := by
  simp only [physicalTerm, ← Matrix.sum_mul, ← Matrix.mul_sum, sum_term, physical]

/-- In the physical cut basis the nonzero ground vector minimizes each
term separately at energy zero. -/
theorem frustration_free (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    ground I n ≠ 0 ∧ ∀ j : Term I n,
      (physicalTerm j).PosSemidef ∧ physicalTerm j *ᵥ ground I n = 0 := by
  have h := adjoint_ground I n
  refine ⟨fun hz ↦ ?_, fun j ↦ ⟨(term_pos j).mul_mul_conjTranspose_same _, ?_⟩⟩
  · rw [hz, mulVec_zero] at h
    simpa using congrFun h (vacuum I n)
  · rw [physicalTerm, ← mulVec_mulVec, h, ← mulVec_mulVec]
    have hz := full_mulVec_zero I n
    rw [← sum_term] at hz
    rw [PosSemidef.mulVec_eq_zero_of_sum_mulVec_eq_zero term_pos hz j, mulVec_zero]

private theorem pin_link_ne (i : I) (n : ℕ) :
    ¬ Commute (pinTerm i) (link i (0 : Fin (n + 1))) := by
  let u : Grid I (n + 1) := (i, 0)
  let v : Grid I (n + 1) := (i, (0 : Fin (n + 1)).succ)
  let y : Board I (n + 1) := fun a ↦ if a = v then (0, 2) else hole
  let x := y ∘ Equiv.swap u v
  have hy : y u = hole := by simp [y, u, v]
  have hv : y v ≠ hole := by simp [y, hole]
  have hx : x u ≠ hole := by simpa [x] using hv
  have hne : x ≠ y := fun h ↦ hx (h ▸ hy)
  have hhop : link i (0 : Fin (n + 1)) x y = -2 := by
    change hop hole u v x y = _
    rw [hop_apply, ite_eq_left ⟨hy, hv⟩, ite_eq_right hne, ite_eq_left (rfl : x = _), zero_sub]
  intro he
  have heq := congrArg (fun M ↦ M x y) he.eq
  rw [pinTerm, diagonal_mul, mul_diagonal, hhop, ite_eq_right hx, ite_eq_left hy] at heq
  norm_num at heq

/-- The bottom pin and the first hop in any column fail to commute, even
in the physical tensor factors. -/
theorem not_commute (i : I) (n : ℕ) :
    ¬ Commute (physicalTerm (n := n) (.inl i))
      (physicalTerm (.inr (.inr (.inl (i, 0))))) := by
  intro h
  have hi : (decode I n)ᴴ * decode I n = 1 := (decode_unitary I n).1
  have he := congrArg (fun M ↦ (decode I n)ᴴ * M * decode I n) h.eq
  have hc (A : Matrix (Total I n) (Total I n) ℂ) :
      (decode I n)ᴴ * (decode I n * A) = A := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
  simp only [physicalTerm, term, Matrix.mul_assoc, hi, hc, Matrix.mul_one,
    ← mul_kronecker_mul] at he
  apply pin_link_ne i n
  apply Matrix.ext
  intro x y
  have hxy := congrArg (fun M ↦ M (x, Slow.empty n) (y, Slow.empty n)) he
  simpa using hxy

end BellColumns
