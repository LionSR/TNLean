/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Fibonacci.PairStackRanks
public import TNLean.MPS.Operator.Product.BlockOp
public import QICLean.Kraus.WordSpan

/-!
# Why blocking cannot remove the Fibonacci right cap

The path projection belongs to every positive word span and acts on the left
as an identity. Consequently the original letters belong to every such span.
Their fixed input and output dimensions therefore persist after blocking.

## References

* Bultinck et al., arXiv:1511.08090, §3.2, (19)–(21), for local decomposition,
  and Appendix D.1.1 for the Fibonacci data.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker
open MPOTensor GoldenInt

namespace FibonacciCompression.PairStack

open MPTensor Kraus

/-- Every single letter is a linear combination of blocks of any positive length. -/
theorem letter_mem (n k : ℕ) (h : Fin 4 × Fin 4) :
    stack n h ∈ wordSpan (stack n) (k + 1) := by
  induction k with
  | zero =>
    rw [wordSpan_one]
    exact Submodule.subset_span ⟨h, rfl⟩
  | succ k ih =>
    have hp : proj n ∈ wordSpan (stack n) 1 := by
      rw [wordSpan_one, ← sum_unit]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
        Submodule.subset_span ⟨(site a 0, site b 0), rfl⟩
    rw [Nat.add_comm (k + 1), wordSpan_add, ← proj_mul n h]
    exact Submodule.mul_mem_mul hp ih

/-- The path projection can be synthesized from blocks of any positive length. -/
theorem proj_mem (n k : ℕ) : proj n ∈ wordSpan (stack n) (k + 1) := by
  rw [← sum_unit]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦ letter_mem n k _

private theorem in_span {n k : ℕ} (S : Submodule ℂ (Matrix (Bond n) (Bond n) ℂ))
    (h : ∀ h, blockOp (stack n) (k + 1) h ∈ S) (j : Fin 4 × Fin 4) : stack n j ∈ S := by
  have hs : wordSpan (stack n) (k + 1) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    exact h (fun i ↦ (w i).1, fun i ↦ (w i).2)
  exact hs (letter_mem n k j)

/-- Positive blocking preserves exactly which right boundary vectors are invisible. -/
theorem inputKernel_blockOp (n k : ℕ) :
    inputKernel (blockOp (stack n) (k + 1)) = inputKernel (stack n) := by
  ext x
  rw [mem_inputKernel, mem_inputKernel]
  constructor
  · intro h j
    exact in_span (n := n) (k := k) (LinearMap.ker ((Matrix.mulVecBilin ℂ ℂ).flip x)) h j
  · rintro h ⟨σ, τ⟩
    rw [blockOp_apply, List.ofFn_succ', List.concat_eq_append, Kraus.evalWord_append]
    rw [← Matrix.mulVec_mulVec]
    simp [h]

/-- Positive blocking also preserves the full span of the outputs. -/
theorem outputSpace_blockOp (n k : ℕ) :
    outputSpace (blockOp (stack n) (k + 1)) = outputSpace (stack n) := by
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨σ, τ⟩
    rw [blockOp_succ_apply, Matrix.mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans (le_iSup
      (fun h ↦ LinearMap.range (stack n h).mulVecLin) (σ 0, τ 0))
  · refine iSup_le fun j ↦ ?_
    rintro _ ⟨x, rfl⟩
    apply in_span (k := k) ((outputSpace (blockOp (stack n) (k + 1))).comap
      ((Matrix.mulVecBilin ℂ ℂ).flip x)) _ j
    exact fun h ↦ Submodule.mem_iSup_of_mem h ⟨x, rfl⟩

/-- No fixed input with only as many dimensions as paths suffices after
any positive blocking if there are at least two layers. -/
theorem blocked_input_gt (n k : ℕ) :
    Fintype.card (Path (n + 1)) < inputDim (blockOp (stack (n + 1)) (k + 1)) := by
  rw [card_path, inputDim, inputKernel_blockOp, ← inputDim]
  cases n with
  | zero => rw [inputDim_two]; decide
  | succ n =>
    rw [inputDim_three_add, two_mul]
    exact Nat.lt_add_of_pos_right (Nat.fib_pos.mpr (by omega))

/-- Even arbitrary rectangular input and output maps cannot realize all
blocked matrices on a path-sized space. In particular this excludes a
simultaneous similarity to a path block with a zero summand. -/
theorem no_blocked_factor (n k : ℕ) {κ : Type*} [Fintype κ]
    (hκ : Fintype.card κ ≤ Fintype.card (Path (n + 1)))
    (L : Matrix (Bond (n + 1)) κ ℂ) (R : Matrix κ (Bond (n + 1)) ℂ)
    (B : MPTensor ((Fin (k + 1) → Fin 4) × (Fin (k + 1) → Fin 4)) κ) :
    ¬ ∀ h, blockOp (stack (n + 1)) (k + 1) h = L * B h * R := by
  intro H
  apply (blocked_input_gt n k).not_ge
  refine le_trans (inputDim_le _ R.mulVecLin ?_) ((Module.finrank_pi ℂ).le.trans hκ)
  intro x hx
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  rw [mem_inputKernel]
  intro h
  rw [H, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

/-- A blocked letter always fails to commute with the projector once two or
more layers have been stacked. -/
theorem exists_not_commute (n k : ℕ) :
    ∃ h, ¬ Commute (proj (n + 1)) (blockOp (stack (n + 1)) (k + 1) h) := by
  by_contra! H
  let M := blockOp (stack (n + 1)) (k + 1)
  apply no_blocked_factor n k le_rfl (embed _) (restrict _)
    (fun h ↦ restrict _ * M h * embed _)
  intro h
  have hl : proj (n + 1) * M h = M h := by
    obtain ⟨σ, τ⟩ := h
    unfold M
    rw [blockOp_succ_apply, ← Matrix.mul_assoc, proj_mul]
  have hr : M h * proj (n + 1) = M h := (H h).eq.symm.trans hl
  change M h = embed _ * (restrict _ * M h * embed _) * restrict _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, embed_restrict, hl,
    Matrix.mul_assoc, embed_restrict, hr]

end FibonacciCompression.PairStack
