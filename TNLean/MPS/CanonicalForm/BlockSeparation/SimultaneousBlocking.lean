/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.Transfer.Irreducible.CommonBlockingPeriod
import TNLean.MPS.Transfer.Irreducible.PhysicalReindexTransport

/-!
# Simultaneous block injectivity of a basis of normal tensors

A basis of normal tensors is stable under blocking, and the tuples of its words of one common
positive length span the full product of the matrix algebras. For a tensor in canonical form with
bond dimension `D` every length at least `max 1 (D² + 2D - 3)` works. This sharpens
Proposition `propblockinj` of arXiv:1606.00608.

## Main statements

* `MPSTensor.IsBasisOfNormalTensors.block`: stability under blocking.
* `MPSTensor.IsBasisOfNormalTensors.exists_positive_wordTupleSpanTop`: the common length.
* `MPTensor.IsCanonicalForm.exists_bnt_biCF_of_blockInjectivityBound_le` for all large blocks.
* `MPTensor.IsCanonicalForm.exists_bnt_biCF_after_blocking_le_three_bondDim_pow_five`: Proposition
  `propblockinj`.

## References

* arXiv:1606.00608, lines 227--231, 271--274 and 317--345.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {D : ℕ}

/-- Positive physical blocking preserves a basis of normal tensors.

If \((A_j)_{j=1}^g\) is a basis of normal tensors for \(A\) and \(p>0\),
then \((A_j^{[p]})_{j=1}^g\) is a basis of normal tensors for \(A^{[p]}\).
The closed-chain coefficients at blocked length \(N\) are the original
coefficients at length \(Np\), and the same configuration equivalence carries
eventual linear independence to the blocked alphabet.

This is a derived transport lemma. Its source context is the blocking
construction at arXiv:1606.00608, lines 227--231, and the basis-of-normal-
tensors definition at lines 271--274. -/
theorem IsBasisOfNormalTensors.block {α : Type*} [Fintype α]
    {g : ℕ} {dim : Fin g → ℕ}
    {A : MPTensor α (Fin D)} {B : (j : Fin g) → MPTensor α (Fin (dim j))}
    (hBNT : IsBasisOfNormalTensors A (fun j ↦ ⟨dim j, B j⟩))
    {p : ℕ} (hp : 0 < p) :
    IsBasisOfNormalTensors (Kraus.block A p)
      (fun j ↦ ⟨dim j, Kraus.block (B j) p⟩) := by
  classical
  refine
    { blocks_normal := fun j ↦ (hBNT.blocks_normal j).block p hp
      spans_mpv := ?_
      eventually_li := ?_ }
  · intro N hN
    obtain ⟨c, hc⟩ := hBNT.spans_mpv (N * p) (Nat.mul_pos hN hp)
    refine ⟨c, fun σ ↦ ?_⟩
    simp only [mpv_block_eq_mpv_blockConfig]
    exact hc _
  · obtain ⟨N₀, hLI⟩ := hBNT.eventually_li
    refine ⟨N₀, fun N hN ↦ ?_⟩
    let e := Kraus.blockConfigEquiv α N p
    apply linearIndependent_mpvState_of_configEquiv e
      (fun j ↦ Kraus.block (B j) p) B
    · intro j σ
      simpa [e] using mpv_block_eq_mpv_blockConfig (B j) p (e.symm σ)
    · exact hLI (N * p) (lt_of_lt_of_le hN (Nat.le_mul_of_pos_right N hp))

/-- A basis of normal tensors has one common positive word length at which the tuples of words span
the full product matrix algebra.

Source: arXiv:1606.00608, BNT definition at lines 271--274 and block
injectivity at lines 317--345. -/
theorem IsBasisOfNormalTensors.exists_positive_wordTupleSpanTop
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {g : ℕ} {dim : Fin g → ℕ}
    {A : MPTensor α β} {B : (j : Fin g) → MPTensor α (Fin (dim j))}
    (hBNT : IsBasisOfNormalTensors A (fun j => ⟨dim j, B j⟩)) :
    ∃ L : ℕ, 0 < L ∧ WordTupleSpanTop B L :=
  exists_positive_wordTupleSpanTop_of_isNormal (fun j ↦ (hBNT.blocks_normal j).isNormal)
    hBNT.blocks_dim_pos hBNT.blocks_not_gaugePhaseEquiv

variable {α : Type*} [Fintype α]

/-- The representative dimensions in literal CPSV canonical-form data sum to at most
the ambient bond dimension. -/
theorem _root_.MPTensor.CanonicalFormData.sum_representative_dim_le
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) :
    ∑ j : Fin data.phaseClasses.g,
      data.dim (data.representativeIndex j) ≤ D := by
  classical
  have hinj : Function.Injective data.representativeIndex :=
    mpvPhaseClassData_repr_injective data.blocks
  rw [← Finset.sum_image hinj.injOn]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans data.total_dim_le

/-- Distinct representatives span the whole product algebra from the positive
Shitov bound in the ambient dimension onwards. -/
theorem _root_.MPTensor.CanonicalFormData.wordTupleSpanTop_of_blockInjectivityBound_le
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {n : ℕ}
    (hn : blockInjectivityBound D ≤ n) :
    WordTupleSpanTop (fun j ↦ data.blocks (data.representativeIndex j)) n := by
  have hBNT := data.isBasisOfNormalTensors_representatives
  exact wordTupleSpanTop_of_isNormal_of_sum_le _ (fun j ↦ (hBNT.blocks_normal j).isNormal)
    hBNT.blocks_dim_pos hBNT.blocks_not_gaugePhaseEquiv data.sum_representative_dim_le hn

/-- One basis of normal tensors is block-injective for every blocking length above
the quadratic threshold. This strengthens arXiv:1606.00608, lines 317--345. -/
theorem _root_.MPTensor.IsCanonicalForm.exists_bnt_biCF_of_blockInjectivityBound_le
    {A : MPTensor α (Fin D)} (hA : IsCanonicalForm A) :
    ∃ g : ℕ, ∃ dim : Fin g → ℕ, ∃ B : (j : Fin g) → MPTensor α (Fin (dim j)),
      IsBasisOfNormalTensors A (fun j ↦ ⟨dim j, B j⟩) ∧
      ∀ L ≥ blockInjectivityBound D, WordTupleSpanTop (fun j ↦ Kraus.block (B j) L) 1 := by
  obtain ⟨data⟩ := hA
  exact ⟨_, _, _, data.isBasisOfNormalTensors_representatives, fun _ hL ↦
    wordTupleSpanTop_block_one _ (data.wordTupleSpanTop_of_blockInjectivityBound_le hL)⟩

/-- **CPSV16 Proposition `propblockinj`.** A tensor in literal CPSV canonical form has a
basis of normal tensors that becomes simultaneously block-injective after blocking a
positive number `L ≤ 3 * D ^ 5` of sites.

The conclusion is the one-letter span of the full product algebra of the chosen BNT.

Source: arXiv:1606.00608, lines 317--345. -/
theorem _root_.MPTensor.IsCanonicalForm.exists_bnt_biCF_after_blocking_le_three_bondDim_pow_five
    {A : MPTensor α (Fin D)} [NeZero D] (hA : IsCanonicalForm A) :
    ∃ g : ℕ, ∃ dim : Fin g → ℕ,
      ∃ B : (j : Fin g) → MPTensor α (Fin (dim j)),
        IsBasisOfNormalTensors A (fun j => ⟨dim j, B j⟩) ∧
        ∃ L : ℕ, 0 < L ∧ L ≤ 3 * D ^ 5 ∧
          WordTupleSpanTop (fun j => Kraus.block (B j) L) 1 := by
  obtain ⟨g, dim, B, hBNT, hSpan⟩ := hA.exists_bnt_biCF_of_blockInjectivityBound_le
  exact ⟨g, dim, B, hBNT, _, blockInjectivityBound_pos D,
    Nat.le_of_succ_le (blockInjectivityBound_succ_le_three_mul_pow_five (NeZero.pos D)),
    hSpan _ le_rfl⟩

end MPSTensor
