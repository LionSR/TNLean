/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Cyclic currents with repeated charges

A bond label has a charge in `ZMod q` and the group acts by the corresponding
character. Repetition of labels within a charge sector is allowed. Distinct
charges suffice to separate the group matrices, also at composite order.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace TNLean.PEPS.ColouredCurrent

/-- The cyclic group in multiplicative notation. -/
abbrev Cyclic (q : ℕ) := Multiplicative (ZMod q)

variable {q : ℕ} [NeZero q] {V : Type*} [Fintype V] [DecidableEq V]
  (a : V → ZMod q)

/-- A charge character evaluated on a twist. -/
def phase (g : Cyclic q) (x : ZMod q) : ℂ := ZMod.stdAddChar (g.toAdd * x)

@[simp] theorem phase_zero (g : Cyclic q) : phase g 0 = 1 := by simp [phase]

@[simp] theorem phase_one (x : ZMod q) : phase 1 x = 1 := by simp [phase]

theorem phase_add (g : Cyclic q) (x y : ZMod q) :
    phase g (x + y) = phase g x * phase g y := by
  rw [phase, mul_add, AddChar.map_add_eq_mul, phase, phase]

theorem phase_inv (g : Cyclic q) (x : ZMod q) : phase g⁻¹ x = phase g (-x) := by
  change ZMod.stdAddChar (-g.toAdd * x) = _
  rw [neg_mul, phase, mul_neg]

theorem prod_phase {ι : Type*} (g : Cyclic q) (s : Finset ι) (x : ι → ZMod q) :
    (∏ i ∈ s, phase g (x i)) = phase g (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, phase_add, ih]

theorem sum_phase (x : ZMod q) :
    (∑ g : Cyclic q, phase g x) = if x = 0 then (q : ℂ) else 0 := by
  rw [← Equiv.sum_comp (Multiplicative.ofAdd (α := ZMod q)) (fun g ↦ phase g x)]
  simpa [phase, ZMod.card] using AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar q)

/-- Bond action with multiplicities prescribed by the fibers of `a`. -/
def bondRep : Cyclic q →* Matrix V V ℂ where
  toFun g := diagonal fun v ↦ phase g (a v)
  map_one' := by simp
  map_mul' g h := by
    rw [diagonal_mul_diagonal]
    apply congrArg diagonal
    funext v
    change ZMod.stdAddChar ((g.toAdd + h.toAdd) * a v) = _
    rw [add_mul, AddChar.map_add_eq_mul]
    rfl

@[simp] theorem bondRep_apply (g : Cyclic q) :
    bondRep a g = diagonal fun v ↦ phase g (a v) := rfl

/-- The diagonal action satisfies the unitary hypothesis of the bare average. -/
theorem bondRep_mem_unitary (g : Cyclic q) :
    bondRep a g ∈ unitary (Matrix V V ℂ) := by
  rw [bondRep_apply, diagonal_mem_unitary, Unitary.mem_iff]
  constructor <;> ext v <;> simp [phase, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj]

theorem phase_orthogonality (g h : Cyclic q) :
    (∑ x : ZMod q, phase g x * phase h (-x)) = if g = h then (q : ℂ) else 0 := by
  have he (x : ZMod q) : phase g x * phase h (-x) =
      ZMod.stdAddChar (x * (g.toAdd - h.toAdd)) := by
    rw [phase, phase, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [he, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),
    sub_eq_zero, EmbeddingLike.apply_eq_iff_eq, ZMod.card]
  split_ifs <;> simp_all

/-- If all charges occur then the group matrices are linearly independent. -/
theorem linearIndependent_bondRep (ha : Function.Surjective a) :
    LinearIndependent ℂ (fun g ↦ bondRep a g) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc h
  have he (x : ZMod q) : (∑ g, c g * phase g x) = 0 := by
    obtain ⟨v, rfl⟩ := ha x
    simpa [Matrix.sum_apply] using congrArg (fun A : Matrix V V ℂ ↦ A v v) hc
  have hs : (∑ x, (∑ g, c g * phase g x) * phase h (-x)) = 0 := by simp [he]
  simp only [Finset.sum_mul, mul_assoc] at hs
  rw [Finset.sum_comm] at hs
  simp only [← Finset.mul_sum, phase_orthogonality, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hs
  exact (mul_eq_zero.mp hs).resolve_right (by exact_mod_cast (NeZero.ne q))

end TNLean.PEPS.ColouredCurrent
