/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Fibonacci.FibonacciBoundary
public import TNLean.MPS.Examples.Ising.IsingFusion
public import TNLean.MPS.Examples.KramersWannier.KramersWannierAction
public import TNLean.MPS.FundamentalTheorem.OperatorProduct.FusionRing
import TNLean.MPS.FundamentalTheorem.Compression.IrreducibleTensor
import TNLean.MPS.Examples.Fibonacci.FibonacciUnit

/-!
# Kramers–Wannier, Fibonacci and Ising operators have no matrix product inverse

Physical instances of the theorems on products of matrix product operators and states with several
blocks (`TNLean/MPS/FundamentalTheorem/OperatorProduct/`). Inverses are allowed any bond dimension
and need not belong to a fusion algebra.

* An invertible matrix product operator preserves the number of blocks of a state. The
  Kramers–Wannier operator takes the paramagnetic state, one block, to the ferromagnetic state
  `|0…0⟩ + |1…1⟩`, two blocks; so it has no inverse, and no invertible matrix product operator
  relates the two states.
* In a fusion algebra an operator is invertible, relative to the unit, only if its product with
  every block is a single block. The rules `τ × τ = 1 + τ` and `σ × σ = 1 + ψ` exclude this for the
  Fibonacci and the Ising operator. The Fibonacci operator does have an inverse at each length,
  `O_τ - O_1`; the coefficient `-1` is not a multiplicity of blocks, so no tensor generates it.

## Main results

* `KWExample.exists_mpo_kwTensor_mul_mpo_ne_one`,
  `KWExample.exists_mpo_mulVec_plusState_ne_ghzState`.
* `FibonacciCompression.mpo_fibTau_mul_sub`, `FibonacciCompression.not_exists_mpo_inverse_fibTau`.
* `IsingTwist.not_exists_mpo_inverse_isingSigma`.
-/

@[expose] public section

open MPTensor MPSTensor MPOTensor

open scoped Matrix

namespace KWExample

private theorem nonempty_reduction_plusTensor :
    Nonempty (MultiBlockCompression plusTensor Finset.univ fun _ : Unit => plusTensor) :=
  (nonempty_multiBlockCompression_iff fun _ _ => .of_bondDim_one ⟨0, one_ne_zero⟩).2
    fun w _ => by simp

/-- The two product states `|0…0⟩` and `|1…1⟩` as a family. -/
private abbrev ghzBlock : (s : Fin 2) → MPSTensor 2 (PlusD s) := ![ghz0, ghz1]

private theorem ghzBlock_apply (s i : Fin 2) : ghzBlock s i = if i = s then 1 else 0 := by
  fin_cases s <;> fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [ghzBlock, ghz0, ghz1]

private theorem isAdmissible_ghzBlock (s : Fin 2) : IsAdmissible (ghzBlock s) :=
  .of_bondDim_one ⟨s, by rw [ghzBlock_apply, ite_eq_left rfl]; exact one_ne_zero⟩

private theorem evalWord_ghzBlock (s : Fin 2) (w : List (Fin 2)) :
    Kraus.evalWord (ghzBlock s) w = if ∀ x ∈ w, x = s then 1 else 0 := by
  induction w with
  | nil => simp [Kraus.evalWord]
  | cons i w ih => rw [Kraus.evalWord, ih, ghzBlock_apply]; by_cases hi : i = s <;> simp [hi]

private theorem isAdmissible_plusTarget (s : Fin 2) : IsAdmissible (plusTarget s) := by
  have := (isAdmissible_ghzBlock s).smul (two_ne_zero (α := ℂ))
  fin_cases s <;> exact this

/-- **The Kramers–Wannier operator has no matrix product inverse.** It takes the paramagnetic
state, which has one block, to a multiple of `|0…0⟩ + |1…1⟩`, which has two. -/
theorem exists_mpo_kwTensor_mul_mpo_ne_one {D : ℕ} (N : MPOTensor 2 D) :
    ∃ L, 0 < L ∧ mpo kwTensor L * mpo N L ≠ 1 := by
  by_contra! h
  obtain ⟨σ, -⟩ := exists_equiv_action_of_mpo_mul_mpo_eq_one (A := plusTensor) (A' := kwPlus)
    (fun L hL => mul_eq_one_comm.1 (h L hL)) (fun _ => .of_bondDim_one ⟨0, one_ne_zero⟩)
    isAdmissible_plusTarget nonempty_reduction_plusTensor ⟨plusCompression⟩
    fun L _ => mpo_mulVec_mpv _ _ L
  simpa using Fintype.card_congr σ

/-- **No invertible matrix product operator orders the paramagnet.** If a matrix product operator
`M` has a matrix product inverse, of any bond dimension, then at some length it does not take
`∑_s |s⟩` to `|0…0⟩ + |1…1⟩`. -/
theorem exists_mpo_mulVec_plusState_ne_ghzState {D D' : ℕ} {M : MPOTensor 2 D}
    {N : MPOTensor 2 D'} (hNM : ∀ L, 0 < L → mpo N L * mpo M L = 1) :
    ∃ L, 0 < L ∧ mpo M L *ᵥ plusState L ≠ ghzState L := by
  by_contra! h
  have hghz : Nonempty (MultiBlockCompression ghz Finset.univ ghzBlock) :=
    (nonempty_multiBlockCompression_iff fun s _ => isAdmissible_ghzBlock s).2 fun w _ => by
      rw [ghz_evalWord, Matrix.trace_diagonal]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [evalWord_ghzBlock]
      split_ifs <;> simp
  obtain ⟨σ, -⟩ := exists_equiv_action_of_mpo_mul_mpo_eq_one (A := plusTensor) (A' := ghz) hNM
    (fun _ => .of_bondDim_one ⟨0, one_ne_zero⟩) isAdmissible_ghzBlock
    nonempty_reduction_plusTensor hghz fun L hL => by
      rw [mpv_plusTensor_eq_plusState, mpv_ghz_eq_ghzState, h L hL]
  simpa using Fintype.card_congr σ

end KWExample

namespace FibonacciCompression

/-- At each length the Fibonacci operator is invertible relative to the unit of the algebra, with
inverse `O_τ - O_1`. -/
theorem mpo_fibTau_mul_sub {L : ℕ} (hL : 0 < L) :
    mpo fibTau L * (mpo fibTau L - mpo fibOne L) = mpo fibOne L := by
  rw [Matrix.mul_sub, fibonacci_fusion_rule L hL, fibTau_mul_fibOne L hL, add_sub_cancel_right]

/-- **The Fibonacci operator has no matrix product inverse.** No matrix product operator `M`, of
any bond dimension, satisfies `O_τ M = M O_τ = O_1` at every positive length. -/
theorem not_exists_mpo_inverse_fibTau : ¬ ∃ (D : ℕ) (M : MPOTensor 2 D), ∀ L, 0 < L →
    mpo fibTau L * mpo M L = mpo fibOne L ∧ mpo M L * mpo fibTau L = mpo fibOne L := by
  rintro ⟨D, M, h⟩
  have hO : ∀ a, IsAdmissible (fibBlock a)
    | 0 => .of_isNormal fibOneMPS_isNormal (by decide)
    | 1 => .of_isNormal fibTauMPS_isNormal (by decide)
  have h' : ∀ L, 0 < L → mpo (fibBlock 1) L * mpo M L = mpo (fibBlock 0) L ∧
      mpo M L * mpo (fibBlock 1) L = mpo (fibBlock 0) L := fun L hL => h L hL
  have := isMPOFusionAlgebra_fibBlock.sum_eq_one_of_mpo_mul_mpo_eq hO isFusionUnit_fibNim
    (fun L hL => (h' L hL).1) (fun L hL => (h' L hL).2) 1
  revert this
  decide

end FibonacciCompression

namespace IsingTwist

/-- **The Ising duality operator has no matrix product inverse.** No matrix product operator `M`,
of any bond dimension, satisfies `O_σ M = M O_σ = O_1` at every positive length. -/
theorem not_exists_mpo_inverse_isingSigma : ¬ ∃ (D : ℕ) (M : MPOTensor 10 D), ∀ L, 0 < L →
    mpo (isingBlock 2) L * mpo M L = mpo isingOne L ∧
      mpo M L * mpo (isingBlock 2) L = mpo isingOne L := by
  rintro ⟨D, M, h⟩
  have hO : ∀ a, IsAdmissible (isingBlock a)
    | 0 => .of_isNormal isingOne_isNormal (by decide)
    | 1 => .of_isNormal isingPsi_isNormal (by decide)
    | 2 => (IsAdmissible.of_isNormal isingSigma_isNormal (by decide)).smul (by simp)
  have := isMPOFusionAlgebra_ising.sum_eq_one_of_mpo_mul_mpo_eq hO isFusionUnit_isingFusion
    (a := 2) (fun L hL => (h L hL).1) (fun L hL => (h L hL).2) 2
  revert this
  decide

end IsingTwist
