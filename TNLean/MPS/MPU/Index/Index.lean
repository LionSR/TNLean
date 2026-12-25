/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Simple.AdjointSimpleContraction
public import TNLean.MPS.MPU.Simple.CanonicalFormBlocking
public import TNLean.MPS.MPU.Index.SourceIndexValue
import TNLean.MPS.MPU.Simple.SourceFactorsPhysicalAdjoint
import TNLean.MPS.MPU.Simple.SourceVCompleteNetwork
import TNLean.MPS.CanonicalForm.SimpleMPU.SimpleBlocking

/-!
# The index of a canonical-form-II matrix product unitary

For a positive simple blocking, the two source ranks satisfy
$r_k\ell_k=d^{2k}$. The source rank-growth bounds therefore imply that
$\frac12(\log_2 r_k-\log_2\ell_k)$ is independent of the blocking length.
The resulting index is also independent of the recorded canonical-form-II
presentation of the same tensor.

**Scope restriction (canonical representatives):** the tensor is already in
canonical form II. No equality of indices across a change of the ambient bond
dimension is asserted. The distinction from an arbitrary unreduced tensor is
recorded in `docs/paper-gaps/mpu_canonical_form_full_support.tex`.

**Local fix (rank-product exponent):** the source prints $d^k$ in the
rank-product calculation; the physical dimension after blocking is $d^k$, so
the product is $d^{2k}$. See
`docs/paper-gaps/mpu_blocking_rank_product_exponent.tex`.

## Main definitions

* `MPOTensor.IsMPUCanonicalFormII.index`: the base-two logarithmic MPU index.

## Main statements

* `MPOTensor.IsMPUCanonicalFormII.sourceIndexValue_eq_index`: every positive
  simple block computes the index.
* `MPOTensor.IsMPUCanonicalFormII.index_eq`: the recorded canonical-form-II
  presentation does not affect the value.
* `MPOTensor.IsMPUCanonicalFormII.index_blockOp`: positive blocking
  preserves the index.
* `MPOTensor.IsMPUCanonicalFormII.index_physicalAdjointTensor`: physical
  adjunction reverses its sign.

## References

Cirac--Pérez-García--Schuch--Verstraete, arXiv:1703.09188,
Definition `def:index` and Proposition `index-well-defined`, lines 681--704.
-/

@[expose] public section

namespace MPOTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}

/-- The source-rank product of a positive simple block is the square of its
physical cardinality. Source: arXiv:1703.09188, `ThmFund1` and the proof of
`index-well-defined`, lines 697--704. -/
theorem IsMPUCanonicalFormII.rightRank_mul_leftRank_blockOp
    (hU : IsMPUCanonicalFormII U) {k : ℕ} (hk : 0 < k)
    (hS : IsMPUSimple (U.blockOp k)) :
    r[U.blockOp k] * ℓ[U.blockOp k] = Fintype.card α ^ (2 * k) := by
  have hprod : r[U.blockOp k] * ℓ[U.blockOp k] =
      Fintype.card (Fin k → α) * Fintype.card (Fin k → α) :=
    ((hU.blockOp k hk).isMPUSimple_tfae.out 1 2).mp hS
  simpa only [Fintype.card_fun, Fintype.card_fin, ← pow_two, ← pow_mul, Nat.mul_comm k 2]
    using hprod

private theorem sourceIndexValue_blockOp_eq_of_le
    (hU : IsMPUCanonicalFormII U) {k₀ k : ℕ}
    (hk₀ : 0 < k₀) (hk : 0 < k) (hle : k₀ ≤ k)
    (hS₀ : IsMPUSimple (U.blockOp k₀)) (hS : IsMPUSimple (U.blockOp k)) :
    sourceIndexValue (U.blockOp k) =
      sourceIndexValue (U.blockOp k₀) := by
  have := hU.nonempty_phys
  exact sourceIndexValue_blockOp_eq_of_products U hle
    (Fintype.card_pos (α := α))
    (hU.rightRank_mul_leftRank_blockOp hk₀ hS₀)
    (hU.rightRank_mul_leftRank_blockOp hk hS)

/-- Any two positive simple blocks give the same logarithmic source-index
value. No rank-product equality is supplied as a hypothesis.
Source: arXiv:1703.09188, Proposition `index-well-defined`, lines 690--704. -/
theorem IsMPUCanonicalFormII.sourceIndexValue_blockOp_eq
    (hU : IsMPUCanonicalFormII U) {k₀ k : ℕ}
    (hk₀ : 0 < k₀) (hk : 0 < k)
    (hS₀ : IsMPUSimple (U.blockOp k₀))
    (hS : IsMPUSimple (U.blockOp k)) :
    sourceIndexValue (U.blockOp k) =
      sourceIndexValue (U.blockOp k₀) := by
  exact (le_total k₀ k).elim
    (fun hle => sourceIndexValue_blockOp_eq_of_le hU hk₀ hk hle hS₀ hS)
    (fun hle => (sourceIndexValue_blockOp_eq_of_le hU hk hk₀ hle hS hS₀).symm)

/-- Both source ranks of a positive simple block are positive.
Source: arXiv:1703.09188, `ThmFund1` and `def:index`, lines 681--688. -/
theorem IsMPUCanonicalFormII.sourceRanks_blockOp_pos
    (hU : IsMPUCanonicalFormII U) {k : ℕ} (hk : 0 < k)
    (hS : IsMPUSimple (U.blockOp k)) :
    0 < r[U.blockOp k] ∧ 0 < ℓ[U.blockOp k] := by
  have := hU.nonempty_phys
  exact ⟨Nat.pos_of_mul_pos_right ((hU.rightRank_mul_leftRank_blockOp hk hS).symm ▸
    Nat.pow_pos (Fintype.card_pos (α := α))),
    Nat.pos_of_mul_pos_left ((hU.rightRank_mul_leftRank_blockOp hk hS).symm ▸
    Nat.pow_pos (Fintype.card_pos (α := α)))⟩

/-- The MPU index is computed from any positive simple block as
$\frac12(\log_2 r-\log_2\ell)$.
Source: arXiv:1703.09188, Definition `def:index`, lines 681--688. -/
noncomputable def IsMPUCanonicalFormII.index (hU : IsMPUCanonicalFormII U) : ℝ :=
  sourceIndexValue (U.blockOp hU.exists_sourceV_blockOp_isIsometry.choose)

/-- Every positive simple block computes the index, independently of its
length. Source: arXiv:1703.09188, Proposition `index-well-defined`, lines 690--704. -/
theorem IsMPUCanonicalFormII.sourceIndexValue_eq_index (hU : IsMPUCanonicalFormII U)
    {k : ℕ} (hk : 0 < k) (hS : IsMPUSimple (U.blockOp k)) :
    sourceIndexValue (U.blockOp k) = hU.index := by
  exact let hp := hU.exists_sourceV_blockOp_isIsometry.choose_spec
    hU.sourceIndexValue_blockOp_eq hp.1 hk hp.2.2.1 hS

/-- The index is the half-difference of the base-two logarithms of the two
source ranks of any positive simple block. Rank positivity follows from the
canonical form and simplicity, and is not an additional hypothesis.
Source: arXiv:1703.09188, `def:index` and `index-well-defined`, lines 681--704. -/
theorem IsMPUCanonicalFormII.index_eq_logb_of_isMPUSimple_blockOp
    (hU : IsMPUCanonicalFormII U) {k : ℕ} (hk : 0 < k)
    (hS : IsMPUSimple (U.blockOp k)) :
    hU.index = (1 / 2 : ℝ) * (Real.logb 2 r[U.blockOp k] -
      Real.logb 2 ℓ[U.blockOp k]) :=
  (hU.sourceIndexValue_eq_index hk hS).symm

/-- Two canonical-form-II presentations of the same tensor give the same
index. This follows by computing both values at one simple block.
Source: arXiv:1703.09188, `def:index` and `index-well-defined`, lines 681--704. -/
theorem IsMPUCanonicalFormII.index_eq (hU hV : IsMPUCanonicalFormII U) :
    hU.index = hV.index := by
  exact let hp := hU.exists_sourceV_blockOp_isIsometry.choose_spec
    (hU.sourceIndexValue_eq_index hp.1 hp.2.2.1).symm.trans
      (hV.sourceIndexValue_eq_index hp.1 hp.2.2.1)

/-- Positive physical blocking preserves the index.
Source: arXiv:1703.09188, Proposition `index-well-defined`, lines 690--704. -/
theorem IsMPUCanonicalFormII.index_blockOp (hU : IsMPUCanonicalFormII U)
    (p : ℕ) (hp : 0 < p) : (hU.blockOp p hp).index = hU.index := by
  obtain ⟨k, hk, _, hS, _⟩ :=
    (hU.blockOp p hp).exists_sourceV_blockOp_isIsometry
  have hS' : IsMPUSimple (U.blockOp (p * k)) := by
    simpa only [reindexPhysical_nestedBlockEquiv_blockOp_blockOp U (rfl : p * k = p * k)] using
      hS.reindexPhysical (MPSTensor.nestedBlockEquiv α (rfl : p * k = p * k))
  rw [(hU.blockOp p hp).index_eq_logb_of_isMPUSimple_blockOp hk hS,
    hU.index_eq_logb_of_isMPUSimple_blockOp (Nat.mul_pos hp hk) hS',
    ← reindexPhysical_nestedBlockEquiv_blockOp_blockOp U (rfl : p * k = p * k),
    rightRank_reindexPhysical, leftRank_reindexPhysical]

/-- The right-rank expression for the index at any positive simple block.
Source: arXiv:1703.09188, the formulas following `def:index`, lines 686--688. -/
theorem IsMPUCanonicalFormII.index_eq_logb_rightRank_div
    (hU : IsMPUCanonicalFormII U) {k : ℕ} (hk : 0 < k)
    (hS : IsMPUSimple (U.blockOp k)) :
    hU.index = Real.logb 2 ((r[U.blockOp k] : ℝ) / (Fintype.card α ^ k : ℕ)) := by
  have := hU.nonempty_phys
  have hpos := hU.sourceRanks_blockOp_pos hk hS
  refine (hU.sourceIndexValue_eq_index hk hS).symm.trans ?_
  exact sourceIndexValue_eq_logb_rightRank_div _ hpos.1 hpos.2
    (Nat.pow_pos (Fintype.card_pos (α := α)))
    (by
      rw [hU.rightRank_mul_leftRank_blockOp hk hS, ← pow_mul, Nat.mul_comm k 2])

/-- The left-rank expression for the index at any positive simple block.
Source: arXiv:1703.09188, the formulas following `def:index`, lines 686--688. -/
theorem IsMPUCanonicalFormII.index_eq_neg_logb_leftRank_div
    (hU : IsMPUCanonicalFormII U) {k : ℕ} (hk : 0 < k)
    (hS : IsMPUSimple (U.blockOp k)) :
    hU.index = -Real.logb 2 ((ℓ[U.blockOp k] : ℝ) / (Fintype.card α ^ k : ℕ)) := by
  have := hU.nonempty_phys
  have hpos := hU.sourceRanks_blockOp_pos hk hS
  refine (hU.sourceIndexValue_eq_index hk hS).symm.trans ?_
  exact sourceIndexValue_eq_neg_logb_leftRank_div _ hpos.1 hpos.2
    (Nat.pow_pos (Fintype.card_pos (α := α)))
    (by
      rw [hU.rightRank_mul_leftRank_blockOp hk hS, ← pow_mul, Nat.mul_comm k 2])

/-- Physical adjunction reverses the sign of the index.
Source: arXiv:1703.09188, `def:index` and the time-reversal discussion,
lines 1196--1207. -/
theorem IsMPUCanonicalFormII.index_physicalAdjointTensor
    (hU : IsMPUCanonicalFormII U) : hU.physicalAdjointTensor.index = -hU.index := by
  obtain ⟨k, hk, _, hS, _⟩ := hU.exists_sourceV_blockOp_isIsometry
  have hSad := (hU.blockOp k hk).isMPUSimple_physicalAdjointTensor hS
  rw [hU.index_eq_neg_logb_leftRank_div hk hS, neg_neg,
    hU.physicalAdjointTensor.index_eq_logb_rightRank_div hk
      (by simpa only [physicalAdjointTensor_blockOp] using hSad),
    ← physicalAdjointTensor_blockOp, rightRank_physicalAdjointTensor]

end MPOTensor
