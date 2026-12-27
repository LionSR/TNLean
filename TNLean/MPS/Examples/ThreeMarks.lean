/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.Integrality.Intervention
public import TNLean.MPS.Operator.Fusion.DensityOperatorSymmetry
import TNLean.MPS.Operator.Periodic.OperatorCyclicSum

/-!
# A third local mark can distinguish equal two-mark tables

The bottom layer projects each site onto zero. The ordinary product
is scalar on the virtual bond. Transposing the top bond then leaves all
two-mark traces unchanged. Three physical exchanges detect the order.
-/

@[expose] public section

noncomputable section

open MPTensor MPSTensor Matrix
open scoped Matrix Kronecker

namespace MPOTensor.ThreeMarks

/-- The three visible letters after sending the lower output to state one. -/
def hits (i : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 0 then single 0 1 1 else if i = 1 then single 1 0 1 else single 0 0 1

/-- Only physical inputs zero and one are used. -/
def upper : MPOTensor 3 2 := fun p =>
  if p.2 = 1 then hits p.1 else if p = (0, 0) then 1 else 0

/-- The second upper layer transposes each letter on the virtual bond. -/
def other : MPOTensor 3 2 := bondTranspose upper

/-- Only the all-zero configuration survives on a ring. -/
def lower : MPOTensor 3 1 := onSite (single 0 0 1)

theorem injective : Kraus.IsInjective upper ∧ Kraus.IsInjective other ∧
    Kraus.IsInjective lower := by
  have hu : Kraus.IsInjective upper := by
    rw [Kraus.isInjective_iff_injective_traceMap]
    intro X Y h
    have h₀ := congrFun h (0, 0)
    have h₁ := congrFun h (0, 1)
    have h₂ := congrFun h (1, 1)
    have h₃ := congrFun h (2, 1)
    simp [upper, hits, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.single_apply] at h₀ h₁ h₂ h₃
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hu, ?_, ?_⟩
  · rw [Kraus.isInjective_iff_injective_traceMap]
    intro X Y h
    apply Matrix.transpose_injective
    apply (Kraus.isInjective_iff_injective_traceMap upper).mp hu
    funext p
    have e := congrFun h p
    change ((upper p)ᵀ * X).trace = ((upper p)ᵀ * Y).trace at e
    rw [← Matrix.trace_transpose, ← Matrix.trace_transpose ((upper p)ᵀ * Y),
      transpose_mul, transpose_mul, transpose_transpose, trace_mul_comm Xᵀ, trace_mul_comm Yᵀ] at e
    exact e
  · rw [Kraus.isInjective_iff_injective_traceMap]
    intro X Y h
    ext i j
    simpa [lower, onSite, trace, Subsingleton.elim i 0, Subsingleton.elim j 0] using
      congrFun h (0, 0)

private theorem stack_apply (A : MPOTensor 3 2)
    (h : ∀ i, A (i, 0) = if i = 0 then 1 else 0) (p : Fin 3 × Fin 3) :
    mulTensor A lower p = if p = (0, 0) then 1 else 0 := by
  obtain ⟨i, j⟩ := p
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [lower, onSite, Fin.sum_univ_three, single_apply, hi, hj, eq_comm, h]

private theorem marked (p : ProbeIndex 3) :
    MPSTensor.tensorProduct other lower p = (MPSTensor.tensorProduct upper lower p)ᵀ := by
  ext a b
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [Subsingleton.elim a b]
  rw [transpose_apply]
  obtain ⟨a, c⟩ := p
  simp only [tensorProduct_apply]
  rfl

/-- The unmarked product is the same nonzero projection letter at 00,
with all other letters zero. -/
theorem same_stack :
    (∀ p, mulTensor upper lower p = if p = (0, 0) then 1 else 0) ∧
    (∀ p, mulTensor other lower p = if p = (0, 0) then 1 else 0) := by
  have h₁ := stack_apply upper (by intro i; simp [upper])
  have h₂ := stack_apply other (by intro i; by_cases he : i = 0 <;>
    simp [other, bondTranspose, upper, he])
  exact ⟨h₁, h₂⟩

/-- The responses coincide for every choice and separation of two marks. -/
theorem two_marks : separatedTable upper lower = separatedTable other lower := by
  obtain ⟨h, h', hB⟩ := injective
  rw [separatedTable_eq_iff _ _ _ _ h hB h' hB]
  have ⟨h₁, h₂⟩ := same_stack
  have he (p q : ProbeIndex 3) :
      (MPSTensor.tensorProduct upper lower p * MPSTensor.tensorProduct upper lower q).trace =
        (MPSTensor.tensorProduct other lower p * MPSTensor.tensorProduct other lower q).trace := by
    rw [marked, marked, ← Matrix.transpose_mul, trace_transpose, trace_mul_comm]
  constructor
  · ext p q
    simp only [interventionTable, separatedTable_apply, Kraus.evalWord_nil,
      Matrix.mul_one, he]
  · intro t
    ext p q
    simp only [interventionTable, separatedTable_apply, Kraus.evalWord_cons,
      Kraus.evalWord_nil, Matrix.mul_one, h₁, h₂]
    split <;> simp [he]

/-- A Hermitian local intervention swapping physical zero and one and
annihilating physical two. -/
def exchange : Matrix (Fin 3) (Fin 3) ℂ := single 1 0 1 + single 0 1 1

theorem hermitian : exchange.IsHermitian := by
  rw [Matrix.IsHermitian]
  simp [exchange, add_comm]

private theorem response (A : MPOTensor 3 2) :
    (mpo A 3 * mpo (onSite exchange) 3 * mpo lower 3) id 0 =
      (A (0, 1) * A (1, 1) * A (2, 1)).trace := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single 0 fun z hz => ?_]
  · have h₀ : mpo lower 3 0 0 = 1 := by
      rw [mpo_apply_of_bondOne]
      simp [lower, onSite]
    rw [h₀, mul_one, Matrix.mul_apply, Fintype.sum_eq_single 1 fun z hz => ?_]
    · have h₁ : mpo (onSite exchange) 3 1 0 = 1 := by
        rw [mpo_apply_of_bondOne]
        simp [onSite, exchange]
      rw [h₁, mul_one]
      simp [mpo_apply, mpoMatrixEntry, List.ofFn_succ, evalWord_cons, Matrix.mul_assoc]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      have he : z i ≠ 1 := hi
      rw [mpo_apply_of_bondOne, Finset.prod_eq_zero (Finset.mem_univ i) ?_, mul_zero]
      simp [onSite, exchange, Ne.symm he]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    have he : z i ≠ 0 := hi
    rw [mpo_apply_of_bondOne, Finset.prod_eq_zero (Finset.mem_univ i) ?_, mul_zero]
    simp [lower, onSite, Ne.symm he]

/-- With one exchange at each of the three sites and input 000, the amplitude
of 012 distinguishes the two stacks. -/
theorem three_marks :
    (mpo upper 3 * mpo (onSite exchange) 3 * mpo lower 3) id 0 = 1 ∧
    (mpo other 3 * mpo (onSite exchange) 3 * mpo lower 3) id 0 = 0 := by
  rw [response, response]
  simp [other, bondTranspose, upper, hits, Matrix.trace]

end MPOTensor.ThreeMarks
