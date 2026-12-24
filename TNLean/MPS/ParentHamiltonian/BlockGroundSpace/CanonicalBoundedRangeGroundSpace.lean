/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
public import TNLean.MPS.ParentHamiltonian.Commuting.Defs
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.CanonicalBlockGroundSpaceAtInjectivityLength
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockedGroundSpaceTransport
import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockGroundSpaceAtInjectivityLength
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace

/-!
# Uniform interaction range for canonical tensors on short rings

For a canonical tensor of positive bond dimension \(D\), the distinct normal
representatives have a simultaneous injectivity length \(S\) satisfying
\(S+1\leq 3D^5\). Consequently every parent interaction of range
\(3D^5\leq L\leq N\) has the ground space spanned by their periodic
matrix product vectors. The equality includes the ring \(N=L=3D^5\).

The local terms may be arbitrary positive operators with the prescribed
parent kernels. Repeated copies and the ambient reconstruction of the
canonical tensor require no additional assumptions.

The estimate follows from the blocking argument of arXiv:1606.00608,
lines 317--345. Its ground-space consequence is the block-injective
intersection and periodic closure theorem of arXiv:2011.12127,
Section IV.C, lines 2114--2129.

The two parent-Hamiltonian statements of arXiv:1606.00608, line 527, follow:

* `MPTensor.IsCanonicalForm.exists_bnt_hasParentHamiltonianGroundSpaceSpanning`:
  an interaction of range at most \(3D^5\), with nonzero local terms, whose kernel on
  every longer periodic chain of the original lattice is the span of the vectors of a basis
  of normal tensors.
* `MPTensor.IsCanonicalForm.exists_bnt_blocked_hasNearestNeighborParentHamiltonian`:
  after blocking at most \(3D^5\) sites, a nearest-neighbor parent Hamiltonian.
-/

@[expose] public section

open MPTensor

open scoped BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} [NeZero D]

set_option linter.style.longLine false in
omit [DecidableEq α] in
/-- The distinct normal representatives of a canonical tensor have a
positive simultaneous injectivity length \(S\) for which the parent
interaction range \(S+1\) is at most \(3D^5\).

Source: arXiv:1606.00608, lines 317--345; the additional site is that of
the intersection argument in arXiv:2011.12127, lines 2087--2094. -/
theorem
    _root_.MPTensor.CanonicalFormData.exists_positive_wordTupleSpanTop_succ_le_three_bondDim_pow_five
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) :
    ∃ S : ℕ, 0 < S ∧ S + 1 ≤ 3 * D ^ 5 ∧
      WordTupleSpanTop (fun j ↦ data.blocks (data.representativeIndex j)) S := by
  classical
  have hBNT := data.isBasisOfNormalTensors_representatives
  exact exists_wordTupleSpanTop_succ_le_three_mul_pow_five _
    (fun j ↦ (hBNT.blocks_normal j).isNormal) (fun j ↦ data.dim_pos _)
    hBNT.blocks_not_gaugePhaseEquiv (NeZero.pos D) data.sum_representative_dim_le

variable [Nonempty α]

/-- Every canonical parent interaction of range \(L\geq 3D^5\) has
precisely the periodic BNT span as its kernel on every ring \(N\geq L\).
This includes \(N=L=3D^5\). Source: arXiv:1606.00608, lines 317--345,
and arXiv:2011.12127, Section IV.C, lines 2114--2129. -/
theorem _root_.MPTensor.CanonicalFormData.ker_parentHamiltonian_eq_of_three_bondDim_pow_five_le
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {L N : ℕ}
    (hL : 3 * D ^ 5 ≤ L) (hLN : L ≤ N) :
    haveI : NeZero N := ⟨by
      obtain ⟨S, hS, hBound, -⟩ :=
        data.exists_positive_wordTupleSpanTop_succ_le_three_bondDim_pow_five
      omega⟩;
    LinearMap.ker (Matrix.toLin' (parentRingInteraction A L N).hamiltonian) =
      bntMPSVectorSpan (fun j ↦ data.blocks (data.representativeIndex j)) N := by
  obtain ⟨S, hS, hBound, hSpan⟩ :=
    data.exists_positive_wordTupleSpanTop_succ_le_three_bondDim_pow_five
  exact data.ker_parentHamiltonian_eq_of_wordTupleSpanTop hS hSpan (hBound.trans hL) hLN

/-- A nontrivial physical alphabet has enough words at the uniform range
\(3D^5\) to leave a nonzero local orthogonal complement. -/
private theorem sq_lt_pow_three_mul_pow_five
    {s K : ℕ} (hs : 1 < s) (hK : 0 < K) :
    K ^ 2 < s ^ (3 * K ^ 5) := by
  have hBinary : K ^ 2 < 2 ^ (2 * K) :=
    (by omega : K ^ 2 < 2 * K ^ 2 + 1).trans_le (Nat.two_mul_sq_add_one_le_two_pow_two_mul K)
  have hKlePow : K ≤ K ^ 5 := Nat.le_self_pow (by omega) K
  exact hBinary.trans_le ((Nat.pow_le_pow_left (by omega) (2 * K)).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

omit [Nonempty α] in
/-- **CPSV16 original-lattice parent-Hamiltonian range bound.**

For a tensor in literal CPSV canonical form over a nontrivial physical
alphabet, there are a basis of normal tensors and a positive interaction
range \(L\leq 3D^5\) with \(D^2<d^L\) such that, on every original periodic
chain of length \(N>L\), the parent-Hamiltonian kernel is exactly the span of
the BNT matrix product vectors.

`HasParentHamiltonianGroundSpaceSpanning` unfolds precisely to Definition
3.9's spanning clause: the kernel/BNT-span equality for every \(N>L\). The
separate conclusion \(D^2<d^L\) supplies the preceding construction condition
from source line 515 and therefore makes the local orthogonal-complement
projector nonzero.

**Local fix (physical-dimension boundary):** The parent-Hamiltonian claim in
arXiv:1606.00608, line 527, leaves implicit the feasibility condition already
imposed at line 515. When \(D>0\), the inequality \(D^2<d^L\) is possible for
some positive \(L\) exactly when \(1<d\). The theorem states this boundary
explicitly. See `docs/paper-gaps/cpsv16_parent_hamiltonian_range_short_ring.tex`.

Source: arXiv:1606.00608, Definition 3.9 and the first sentence of line 527,
lines 511--527; the kernel identity is arXiv:quant-ph/0608197, Theorem 12, in the
form of arXiv:2011.12127, Section IV.C, lines 2114--2129. -/
theorem _root_.MPTensor.IsCanonicalForm.exists_bnt_hasParentHamiltonianGroundSpaceSpanning
    {A : MPTensor α (Fin D)} (hd : 1 < Fintype.card α) (hA : IsCanonicalForm A) :
    ∃ g : ℕ, ∃ dim : Fin g → ℕ,
      ∃ B : (j : Fin g) → MPTensor α (Fin (dim j)), ∃ L : ℕ,
        IsBasisOfNormalTensors A (fun j => ⟨dim j, B j⟩) ∧
        0 < L ∧ D ^ 2 < Fintype.card α ^ L ∧ L ≤ 3 * D ^ 5 ∧
        HasParentHamiltonianGroundSpaceSpanning A L B := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let data := Classical.choice hA
  exact ⟨_, _, fun j ↦ data.blocks (data.representativeIndex j), 3 * D ^ 5,
    data.isBasisOfNormalTensors_representatives,
    Nat.mul_pos three_pos (Nat.pow_pos (NeZero.pos D)),
    sq_lt_pow_three_mul_pow_five hd (NeZero.pos D), le_rfl,
    fun _ hN ↦ data.ker_parentHamiltonian_eq_of_three_bondDim_pow_five_le le_rfl hN.le⟩

omit [NeZero D] in
/-- The positive-length local space of a blocked literal CPSV canonical form is
the sum of the local spaces of its blocked distinct BNT representatives.

This is the unblocked statement on \(pL\) sites, transported by grouping the sites.
Source: arXiv:1606.00608, equation `II_CF1`, lines 237--244, and the BNT
regrouping in equations `eq:II_ABasicTensors` and `decBSV`, lines 265--301. -/
theorem _root_.MPTensor.CanonicalFormData.groundSpace_block_eq_iSup_representatives
    {d : ℕ} {A : MPSTensor d D} (data : CanonicalFormData A)
    {p L : ℕ} (hp : 0 < p) (hL : 0 < L) :
    groundSpace (Kraus.block A p) L =
      ⨆ j : Fin data.phaseClasses.g,
        groundSpace (Kraus.block (data.blocks (data.representativeIndex j)) p) L := by
  have hmap {D' : ℕ} (B : MPSTensor d D') :=
    map_groundSpace_blockTensor_map B p L
  apply Submodule.map_injective_of_injective
    (WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin p → Fin d) L)).symm.injective
  apply Submodule.map_injective_of_injective
    (blockedConfigLinearIsometryEquiv (α := Fin d) L p).toLinearEquiv.injective
  refine (hmap A).trans ?_
  rw [data.groundSpace_eq_iSup_representatives (Nat.mul_pos hL hp)]
  simp only [Submodule.map_iSup]
  exact iSup_congr fun j ↦ (hmap _).symm

/-- **CPSV16 blocked nearest-neighbor parent Hamiltonian.**

For a tensor in literal CPSV canonical form, some blocking length
\(1 \le p \le 3D^5\) makes the actual blocked tensor's range-two periodic parent
Hamiltonian have ground space spanned by the blocked distinct BNT vectors for
every blocked-chain length \(N>2\). The blocked tensors themselves form a BNT
of the blocked ambient tensor, as required by Definition 3.9.

This is the blocked-lattice statement in arXiv:1606.00608, line 527, using
Proposition `propblockinj` (lines 342--345) and Definition 3.9
(lines 511--525). The original-lattice statement is
`MPTensor.IsCanonicalForm.exists_bnt_hasParentHamiltonianGroundSpaceSpanning`. -/
theorem _root_.MPTensor.IsCanonicalForm.exists_bnt_blocked_hasNearestNeighborParentHamiltonian
    {d : ℕ} {A : MPSTensor d D} (hA : IsCanonicalForm A) :
    ∃ g : ℕ, ∃ dim : Fin g → ℕ,
      ∃ B : (j : Fin g) → MPSTensor d (dim j),
      IsBasisOfNormalTensors A (fun j => ⟨dim j, B j⟩) ∧
      ∃ p, 0 < p ∧ p ≤ 3 * D ^ 5 ∧
        IsBasisOfNormalTensors (Kraus.block A p)
          (fun j => ⟨dim j, Kraus.block (B j) p⟩) ∧
        HasParentHamiltonianGroundSpaceSpanning
          (Kraus.block A p) 2
          (fun j => Kraus.block (B j) p) := by
  let data := Classical.choice hA
  let B := fun j : Fin data.phaseClasses.g ↦ data.blocks (data.representativeIndex j)
  have hBNT : IsBasisOfNormalTensors A
      (fun j => ⟨data.dim (data.representativeIndex j), B j⟩) :=
    data.isBasisOfNormalTensors_representatives
  obtain ⟨p, hp, hpBound, hSpan⟩ :=
    data.exists_positive_wordTupleSpanTop_succ_le_three_bondDim_pow_five
  refine ⟨_, _, B, hBNT, p, hp, by omega, hBNT.block hp, fun N hN ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  by_cases hd : d = 0
  · subst d
    ext ψ
    have hψ : ψ = 0 := funext fun σ ↦ Fin.elim0 (σ ⟨0, by omega⟩ ⟨0, hp⟩)
    subst ψ
    simp
  · have : NeZero d := ⟨hd⟩
    have : ∀ j, NeZero (data.dim (data.representativeIndex j)) := fun j ↦
      ⟨(hBNT.blocks_normal j).bondDim_ne_zero⟩
    let C := fun j ↦ Kraus.block (B j) p
    have hLocal : groundSpace (Kraus.block A p) 2 =
        groundSpace (toTensorFromBlocks (α := Fin p → Fin d) (fun _ ↦ 1) C) 2 :=
      (data.groundSpace_block_eq_iSup_representatives hp two_pos).trans
        (groundSpace_toTensorFromBlocks_eq_iSup (fun _ ↦ 1) C (by simp) 2).symm
    rw [ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace _ (by omega) hN.le,
      chainGroundSpace_eq_of_groundSpace_eq hLocal]
    exact chainGroundSpace_toTensorFromBlocks_eq_of_wordTupleSpanTop
      (fun _ ↦ 1) C (by simp) one_pos (wordTupleSpanTop_block_one B hSpan) le_rfl hN.le

/-- A canonical tensor admits a basis of normal tensors and a positive
interaction range \(R\leq 3D^5\) such that, at every larger range
\(R\leq L\leq N\), every collection of positive local parent terms has
exactly the periodic BNT span as its kernel. In particular, the minimal
ring \(N=L=R\) is included.

This combines the blocking estimate of arXiv:1606.00608, lines 317--345,
with the block-injective ground-space theorem of arXiv:2011.12127,
Section IV.C, lines 2114--2129. -/
theorem _root_.MPTensor.IsCanonicalForm.exists_bnt_ker_sum_eq_of_bounded_range
    {A : MPTensor α (Fin D)} (hA : IsCanonicalForm A) :
    ∃ (g : ℕ) (dim : Fin g → ℕ) (B : (j : Fin g) → MPTensor α (Fin (dim j))) (R : ℕ),
      IsBasisOfNormalTensors A (fun j ↦ ⟨dim j, B j⟩) ∧
      0 < R ∧ R ≤ 3 * D ^ 5 ∧
      ∀ {L N : ℕ} [NeZero N], R ≤ L → L ≤ N →
        ∀ H : Fin N → EuclideanSpace ℂ (Fin N → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → α),
          (∀ i, (H i).IsPositive) →
          (∀ i, LinearMap.ker (H i) =
            LinearMap.ker (Matrix.toEuclideanLin ((parentRingInteraction A L N).term i))) →
          LinearMap.ker (∑ i, H i) = (bntMPSVectorSpan B N).map
            (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm.toLinearMap := by
  let data := Classical.choice hA
  obtain ⟨S, hS, hBound, hSpan⟩ :=
    data.exists_positive_wordTupleSpanTop_succ_le_three_bondDim_pow_five
  refine ⟨data.phaseClasses.g, (fun j ↦ data.dim (data.representativeIndex j)),
    (fun j ↦ data.blocks (data.representativeIndex j)), S + 1,
    data.isBasisOfNormalTensors_representatives, by omega, hBound, ?_⟩
  exact fun {_L _N} _ hL hLN H hH hker ↦
    data.ker_sum_eq_of_wordTupleSpanTop hS hSpan hL hLN H hH hker

end MPSTensor
