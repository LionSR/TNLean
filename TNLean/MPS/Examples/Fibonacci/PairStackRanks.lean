/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Fibonacci.PairStackCap
public import TNLean.MPS.Examples.Fibonacci.PairStackCertificates

/-!
# Exact fixed-input dimensions of Fibonacci stacks

The unit register reads the path coordinates directly. The τ register adds
the image of the off-path coordinates under its path rows. Two layers add
three dimensions. From three layers on, the off-path coordinates supply a
second full copy of the path space.

## References

* Bultinck et al., arXiv:1511.08090, Appendix D.1.1, for the tensor data.
* The rank calculation is given in `docs/new-results/open-boundaries-and-stacking.md`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Kronecker
open MPOTensor GoldenInt

namespace FibonacciCompression.PairStack

open MPTensor LinearMap Module

private theorem restrict_apply (n : ℕ) (x : Bond n → ℂ) (p : Path n) :
    (restrict n *ᵥ x) p = x p.val := by
  rw [restrict, Matrix.submatrix_mulVec_equiv]
  simp

/-- The common kernel is obtained by examining just two sums of letters. -/
theorem mem_kernel_iff (n : ℕ) (x : Bond n → ℂ) :
    x ∈ inputKernel (stack n) ↔
      ∀ p : Path n, x p.val = 0 ∧ (weight n *ᵥ x) p.val = 0 := by
  rw [mem_inputKernel]
  constructor
  · intro H p
    have h₀ : proj n *ᵥ x = 0 := by
      rw [← sum_unit]
      simp only [Matrix.sum_mulVec, H, Finset.sum_const_zero]
    have h₁ : (proj n * weight n) *ᵥ x = 0 := by
      rw [← sum_tau]
      simp only [Matrix.sum_mulVec, H, Finset.sum_const_zero]
    rw [← Matrix.mulVec_mulVec] at h₁
    exact ⟨by simpa [proj, Matrix.mulVec_diagonal, p.property] using congrFun h₀ p.val,
      by simpa [proj, Matrix.mulVec_diagonal, p.property] using congrFun h₁ p.val⟩
  · rintro H ⟨i, j⟩
    obtain ⟨⟨a, r⟩, rfl⟩ := fibSiteEquiv.symm.surjective i
    obtain ⟨⟨b, t⟩, rfl⟩ := fibSiteEquiv.symm.surjective j
    change stack n (site a r, site b t) *ᵥ x = 0
    funext p
    by_cases h : compatible n p = true ∧ r = t ∧ top n p = a ∧ bottom n p = b
    · have he : stack n (site a r, site b t) p = register n r p := by
        funext q
        rw [stack_entry, ite_eq_left h]
      change (stack n _ p) ⬝ᵥ x = 0
      rw [he]
      change (register n r *ᵥ x) p = 0
      obtain ⟨hz, hw⟩ := H ⟨p, h.1⟩
      unfold register
      split
      · rw [Matrix.one_mulVec]
        exact hz
      · exact hw
    · simp [Matrix.mulVec, dotProduct, stack_entry, h]

private theorem kernel_eq (n : ℕ) :
    inputKernel (stack n) = ker (restrict n).mulVecLin ⊓
      ker (restrict n * weight n).mulVecLin := by
  ext x
  simp only [mem_kernel_iff, Submodule.mem_inf, mem_ker, Matrix.mulVecLin_apply,
    ← Matrix.mulVec_mulVec, funext_iff, restrict_apply, Pi.zero_apply, forall_and]

/-- Rank of the off-path block, viewed as the image of the inputs vanishing on paths. -/
def offPathRank (n : ℕ) : ℕ :=
  finrank ℂ ((ker (restrict n).mulVecLin).map (restrict n * weight n).mulVecLin)

/-- Exact decomposition of the input dimension into the path count and the
additional rank visible through the last τ edge. -/
theorem inputDim_eq_add (n : ℕ) :
    inputDim (stack n) = Nat.fib (n + 4) + offPathRank n := by
  have hr : (restrict n).rank = Nat.fib (n + 4) := by
    rw [← card_path]
    refine le_antisymm (Matrix.rank_le_card_height _) ?_
    have h := Matrix.rank_mul_le_left (restrict n) (embed n)
    rwa [restrict_embed, Matrix.rank_one] at h
  have hm : offPathRank n + finrank ℂ (inputKernel (stack n)) =
      finrank ℂ (ker (restrict n).mulVecLin) := by
    rw [kernel_eq, offPathRank, ← Nat.cast_inj (R := Cardinal), Nat.cast_add,
      Submodule.finrank_eq_rank, Submodule.finrank_eq_rank, Submodule.finrank_eq_rank]
    exact LinearMap.rank_map_add_rank_inf_ker _ _
  have hq := (inputKernel (stack n)).finrank_quotient_add_finrank
  have h := (restrict n).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, hr] at h
  unfold inputDim
  apply Nat.add_right_cancel (m := finrank ℂ (inputKernel (stack n)))
  rw [hq, Nat.add_assoc, hm, h]

private theorem lower {n : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {r : κ → Path n}
    (h : OffPathDual r) : Nat.fib (n + 4) + Fintype.card κ ≤ inputDim (stack n) := by
  let R := restrict n
  let A := (weight n).submatrix (fun i ↦ (r i).val) id
  obtain ⟨K, hk, hak⟩ := h
  have hrk : R * K = 0 := by
    rw [show R = restrict n from rfl, restrict, Matrix.one_submatrix_mul]
    ext p i
    exact hk p i
  change A * K = 1 at hak
  let E := embed n
  have hre : R * E = 1 := restrict_embed n
  have hinv : (R.fromRows A) * ((E - K * (A * E)).fromCols K) = 1 := by
    rw [Matrix.fromRows_mul_fromCols, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc R K, ← Matrix.mul_assoc A K, hrk, hre, hak, Matrix.zero_mul,
      Matrix.one_mul, sub_self, sub_zero, Matrix.fromBlocks_one]
  have hle := Matrix.rank_mul_le_left (R.fromRows A) ((E - K * (A * E)).fromCols K)
  rw [hinv, Matrix.rank_one, Fintype.card_sum, card_path] at hle
  refine hle.trans (rank_le_inputDim _ _ ?_)
  intro x hx
  have hz := (mem_kernel_iff n x).mp hx
  rw [mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec]
  funext i
  cases i with
  | inl p =>
    change (restrict n *ᵥ x) p = 0
    rw [restrict_apply]
    exact (hz p).1
  | inr i => exact (hz (r i)).2

/-- One layer has no off-path columns. -/
theorem inputDim_one : inputDim (stack 0) = 3 := by
  refine le_antisymm ?_ ?_
  · have h := (inputKernel (stack 0)).finrank_quotient_add_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at h
    exact (Nat.le_add_right _ _).trans_eq h
  · rw [inputDim_eq_add]
    exact Nat.le_add_right (Nat.fib (0 + 4)) _

/-- Two layers retain eight of the nine input dimensions. -/
theorem inputDim_two : inputDim (stack 1) = 8 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hx, hz⟩ := invisible_two
    have hn : Nontrivial (inputKernel (stack 1)) :=
      ⟨⟨⟨x, (mem_kernel_iff _ _).mpr hz⟩, 0, fun e ↦ hx (congrArg Subtype.val e)⟩⟩
    have hp := (Module.finrank_pos_iff (R := ℂ) (M := inputKernel (stack 1))).mpr hn
    have h := (inputKernel (stack 1)).finrank_quotient_add_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at h
    unfold inputDim
    norm_num at h
    omega
  · obtain ⟨r, h⟩ := dual_two
    exact lower h

/-- At depth `n + 3`, the minimal fixed input has twice the path dimension. -/
theorem inputDim_three_add (n : ℕ) :
    inputDim (stack (n + 2)) = 2 * Nat.fib (n + 6) := by
  refine le_antisymm ?_ ?_
  · have h : offPathRank (n + 2) ≤ finrank ℂ (Path (n + 2) → ℂ) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi, card_path] at h
    rw [inputDim_eq_add, two_mul]
    exact Nat.add_le_add_left h _
  · have h := lower (dual_all n)
    rw [card_path] at h
    rwa [two_mul]

end FibonacciCompression.PairStack
