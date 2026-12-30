/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
public import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
public import TNLean.MPS.ParentHamiltonian.Commuting.Defs
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.CanonicalBlockGroundSpaceAtInjectivityLength
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockedGroundSpaceTransport
import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockGroundSpaceAtInjectivityLength
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace

/-!
# Uniform interaction range for canonical tensors on short rings

For a canonical tensor of bond dimension \(D\), the distinct normal
representatives have simultaneous injectivity length
\(Q(D)=D(D-1)+1\). Consequently every parent interaction of range
\(Q(D)+1\leq L\leq N\) has the ground space spanned by their periodic
matrix product vectors. The equality includes the ring \(N=L=Q(D)+1\).

The local terms may be arbitrary positive operators with the prescribed
parent kernels. Repeated copies and the ambient reconstruction of the
canonical tensor require no additional assumptions.

The estimate sharpens the blocking bound of arXiv:1606.00608,
lines 317--345. Its ground-space consequence is the block-injective
intersection and periodic closure theorem of arXiv:2011.12127,
Section IV.C, lines 2114--2129.

The two parent-Hamiltonian statements of arXiv:1606.00608, line 527, follow:

* `MPTensor.IsCanonicalForm.exists_bnt_hasParentHamiltonianGroundSpaceSpanning`:
  an interaction of range at most \(Q(D)+1\), with nonzero local terms, whose kernel on
  every longer periodic chain of the original lattice is the span of the vectors of a basis
  of normal tensors.
* `MPTensor.IsCanonicalForm.exists_bnt_blocked_hasNearestNeighborParentHamiltonian`:
  after blocking at most \(Q(D)\) sites, a nearest-neighbor parent Hamiltonian.
-/

@[expose] public section

open MPTensor

open scoped BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- Every canonical parent interaction of range \(L\geq Q(D)+1\) has
precisely the periodic BNT span as its kernel on every ring \(N\geq L\).
This includes \(N=L=Q(D)+1\). Source: arXiv:1606.00608, lines 317--345,
and arXiv:2011.12127, Section IV.C, lines 2114--2129. -/
theorem _root_.MPTensor.CanonicalFormData.ker_parentHamiltonian_eq_of_blockInjectivityBound_lt
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {L N : ℕ} [NeZero N]
    (hL : blockInjectivityBound D < L) (hLN : L ≤ N) :
    LinearMap.ker (Matrix.toLin' (parentRingInteraction A L N).hamiltonian) =
      bntMPSVectorSpan (fun j ↦ data.blocks (data.representativeIndex j)) N := by
  exact data.ker_parentHamiltonian_eq_of_wordTupleSpanTop (blockInjectivityBound_pos D)
    (data.wordTupleSpanTop_of_blockInjectivityBound_le le_rfl) hL hLN

/-- A nontrivial physical alphabet has enough words at the uniform range
\(Q(D)+1\) to leave a nonzero local orthogonal complement. -/
private theorem sq_lt_pow_blockInjectivityBound_succ
    {s K : ℕ} (hs : 1 < s) :
    K ^ 2 < s ^ (blockInjectivityBound K + 1) := by
  have hRange : 2 * K ≤ blockInjectivityBound K + 1 := by
    by_cases h : K ≤ 1
    · have := blockInjectivityBound_pos K
      omega
    have h₂ : 2 * K ≤ K ^ 2 := by nlinarith
    nlinarith [blockInjectivityBound_add K]
  calc
    K ^ 2 < (2 ^ K) ^ 2 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
    _ = 2 ^ (2 * K) := by rw [← pow_mul, Nat.mul_comm K]
    _ ≤ s ^ (blockInjectivityBound K + 1) :=
      (Nat.pow_le_pow_left hs _).trans (Nat.pow_le_pow_right (by omega) hRange)

/-- **CPSV16 original-lattice parent-Hamiltonian range bound.**

For a tensor in literal CPSV canonical form over a nontrivial physical
alphabet, there are a basis of normal tensors and a positive interaction
range \(L\leq Q(D)+1\) with \(D^2<d^L\) such that, on every original periodic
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
        0 < L ∧ D ^ 2 < Fintype.card α ^ L ∧ L ≤ blockInjectivityBound D + 1 ∧
        HasParentHamiltonianGroundSpaceSpanning A L B := by
  let data := Classical.choice hA
  exact ⟨_, _, fun j ↦ data.blocks (data.representativeIndex j), blockInjectivityBound D + 1,
    data.isBasisOfNormalTensors_representatives,
    Nat.succ_pos _,
    sq_lt_pow_blockInjectivityBound_succ hd, le_rfl,
    fun _ _ hN ↦ data.ker_parentHamiltonian_eq_of_blockInjectivityBound_lt
      (Nat.lt_succ_self _) hN.le⟩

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
\(1 \le p \le Q(D)\) makes the actual blocked tensor's range-two periodic parent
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
      ∃ p, 0 < p ∧ p ≤ blockInjectivityBound D ∧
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
  let p := blockInjectivityBound D
  have hp : 0 < p := blockInjectivityBound_pos D
  have hSpan := data.wordTupleSpanTop_of_blockInjectivityBound_le le_rfl
  refine ⟨_, _, B, hBNT, p, hp, le_rfl, hBNT.block hp, fun N _ hN ↦ ?_⟩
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
    rw [ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace _ hN.le,
      chainGroundSpace_eq_of_groundSpace_eq hLocal]
    exact chainGroundSpace_toTensorFromBlocks_eq_of_wordTupleSpanTop
      (fun _ ↦ 1) C (by simp) one_pos (wordTupleSpanTop_block_one B hSpan) le_rfl hN.le

/-- A canonical tensor admits a basis of normal tensors and a positive
interaction range \(R\leq Q(D)+1\) such that, at every larger range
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
      0 < R ∧ R ≤ blockInjectivityBound D + 1 ∧
      ∀ {L N : ℕ} [NeZero N], R ≤ L → L ≤ N →
        ∀ H : Fin N → EuclideanSpace ℂ (Fin N → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → α),
          (∀ i, (H i).IsPositive) →
          (∀ i, LinearMap.ker (H i) =
            LinearMap.ker (Matrix.toEuclideanLin ((parentRingInteraction A L N).term i))) →
          LinearMap.ker (∑ i, H i) = (bntMPSVectorSpan B N).map
            (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm.toLinearMap := by
  let data := Classical.choice hA
  refine ⟨_, _, _, blockInjectivityBound D + 1,
    data.isBasisOfNormalTensors_representatives, Nat.succ_pos _, le_rfl, ?_⟩
  exact fun {_L _N} _ hL hLN H hH hker ↦
    data.ker_sum_eq_of_wordTupleSpanTop (blockInjectivityBound_pos D)
      (data.wordTupleSpanTop_of_blockInjectivityBound_le le_rfl) hL hLN H hH hker

end MPSTensor
