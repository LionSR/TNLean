/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockDiagonalChainGroundSpace
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BNTBlockIntersection

/-!
# Block-diagonal propagation for parent-Hamiltonian local spaces

This file combines the normalized BNT block-separation hypotheses with the
one-step identity from arXiv:quant-ph/0608197
\[
  \mathbb C^d\otimes S_M\cap S_M\otimes\mathbb C^d=S_{M+1},
  \qquad S_M=\bigvee_jG_M(A_j),
\]
as used in Theorem 12 of arXiv:quant-ph/0608197. The separate periodic
step is the comparison obtained when closing the boundaries with block-diagonal
boundary conditions, as in arXiv:2011.12127, Section IV.C.

**Scope restriction (doubly normalized specialization):** at the PGVWC07
source length bound, the unital hypothesis `hUnital`
(\(\sum_a A^j_a(A^j_a)^\dagger=1\)) is the source identity, while the
left-canonical hypothesis `hLeft` additionally specializes the source dual
fixed-point equation \(\sum_a (A^j_a)^\dagger\Lambda_j A^j_a=\Lambda_j\) to
\(\Lambda_j=1\). Documented in
`docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`.

## Boundary-decomposition consequence for block-diagonal chain spaces

This file contains the boundary-decomposition consequence of the
block-diagonal chain-space comparison.

**Scope restriction (periodic-boundary comparison):** the theorem below whose
hypothesis is a blockwise periodic decomposition (`hBoundary`) takes the
periodic-boundary upgrade of arXiv:quant-ph/0608197, Theorem 12, proof lines
1446--1456 (and arXiv:2011.12127, Section IV.C, lines 2126--2128) as an
explicit assumption rather than deriving it. Documented in
`docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`; the
source-range conclusion without this assumption is the global-cut theorem in
`BNTBlockDiagonalBoundaryClosing`.
-/

open MPTensor

section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Finite-length block injectivity gives the inclusion into the sum of local
block ground spaces: \(\mathcal G_{N,L}(B)\subseteq\bigvee_j G_N(A_j)\). Assumes
each block is injective at \(L_0>0\), the blocks are separated normalized BNT
blocks, and \(M-1\ge(L_0+1)+(r-1)((L_0+1)+((L_0+1)+(L_0+1)))\). This is the
inclusion used in Theorem 12 of arXiv:quant-ph/0608197 (proof lines
1430--1456). The periodic-boundary upgrade is proved by the global change-of-cut
theorem in `BNTBlockDiagonalBoundaryClosing`. -/
theorem chainGroundSpace_toTensorFromBlocks_le_iSup_groundSpace_of_ge_of_bnt_directSum_unital_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμ : ∀ k : Fin r, μ k ≠ 0)
    {L₀ L N : ℕ}
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    [Nonempty α] (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N)
    (hRange :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) + 1 ≤ L) :
    chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ≤
      ⨆ j : Fin r, groundSpace (A j) N := by
  classical
  apply chainGroundSpace_toTensorFromBlocks_le_iSup_groundSpace
    (μ := μ) (A := A) hμ hN hL hLN
  intro M hM
  have hMpos : 0 < M := lt_of_lt_of_le hL hM
  have hbound :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤
        M - 1 := by
    omega
  have hstep :=
    pgvwc07_iSup_restriction_intersection_of_ge_of_bnt_directSum_unital_c1
      (L₀ := L₀) A hIrr hLeft hOverlap hBlocks hBlk hL₀
      hUnital (n := M - 1) hbound
  have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hMpos)
  rw [← hM1]
  simpa [Nat.add_assoc] using hstep

omit [DecidableEq α] in
/-- In the PGVWC07 source range, every block-diagonal periodic vector belongs
to the sum of the open-boundary block spaces.
For \(r\ge2\), injectivity at the common length \(L_0>0\), and
\(L\ge3(r-1)(L_0+1)+1\), the one-step intersection identity propagates the local
constraints to the full chain. This is arXiv:quant-ph/0608197, Theorem 12,
proof lines 1424--1452. -/
theorem
    chainGroundSpace_toTensorFromBlocks_le_iSup_groundSpace_of_ge_of_bnt_directSum_unital_c1_pgvwc07
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hr : 2 ≤ r) (hμ : ∀ k : Fin r, μ k ≠ 0)
    {L₀ L N : ℕ}
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    [Nonempty α] (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N)
    (hRange :
      (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) + 1 ≤ L) :
    chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ≤
      ⨆ j : Fin r, groundSpace (A j) N := by
  classical
  apply chainGroundSpace_toTensorFromBlocks_le_iSup_groundSpace
    (μ := μ) (A := A) hμ hN hL hLN
  intro M hM
  have hMpos : 0 < M := lt_of_lt_of_le hL hM
  have hbound :
      (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) ≤ M - 1 := by
    omega
  have hstep :=
    pgvwc07_iSup_restriction_intersection_of_ge_of_bnt_directSum_unital_c1_pgvwc07
      (L₀ := L₀) A hr hIrr hLeft hOverlap hBlocks hBlk hL₀
      hUnital (n := M - 1) hbound
  have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel (Nat.succ_le_iff.mpr hMpos)
  rw [← hM1]
  simpa [Nat.add_assoc] using hstep

omit [DecidableEq α] in
/-- Finite-length block injectivity gives the open-boundary inclusion into
\(S_N\), and \(S_N\) is an internal direct sum of local block ground spaces.

Here \(S_N=\bigvee_jG_N(A_j)\) is the open-boundary span. The proof uses only the
span-based one-step intersection identity and the block-separation independence,
both independent of the boundary-condition comparison at boundary-crossing
windows. The periodic-boundary upgrade replacing \(S_N\) by
\(\sum_j\mathcal G_{N,L}(A_j)\) is the separate comparison of
arXiv:quant-ph/0608197, Theorem 12, proof lines 1446--1456, and
arXiv:2011.12127, Section IV.C, lines 2126--2128. It is proved by the global
change-of-cut theorem in `BNTBlockDiagonalBoundaryClosing`. -/
theorem chainGroundSpace_toTensorFromBlocks_le_iSup_and_iSupIndep_of_bnt_unital_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμ : ∀ k : Fin r, μ k ≠ 0)
    {L₀ L N : ℕ}
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    [Nonempty α] (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N)
    (hRange :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) + 1 ≤ L) :
    chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ≤
        ⨆ j : Fin r, groundSpace (A j) N ∧
      iSupIndep (fun j : Fin r => groundSpace (A j) N) := by
  classical
  refine ⟨?_, ?_⟩
  · exact
      chainGroundSpace_toTensorFromBlocks_le_iSup_groundSpace_of_ge_of_bnt_directSum_unital_c1
        μ A hμ hIrr hLeft hOverlap hBlocks hBlk hL₀ hUnital hN hL hLN hRange
  · exact groundSpace_iSupIndep_of_ge_of_bnt_directSum_unital_c1
      A hIrr hLeft hOverlap hBlocks hBlk hL₀ hUnital (by omega)

omit [DecidableEq α] in
/-- Open-boundary block decomposition for vectors satisfying the block-diagonal
periodic constraints. Under the normalized BNT block-separation hypotheses, every
\(\psi\in\mathcal G_{N,L}(B)\) has a unique decomposition
\(\psi=\sum_j\psi_j\) with \(\psi_j\in G_N(A_j)\). The periodic-boundary upgrade
to \(\mathcal G_{N,L}(A_j)\) is proved by the global change-of-cut theorem in
`BNTBlockDiagonalBoundaryClosing`. -/
theorem exists_unique_sum_groundSpace_of_chainGroundSpace_toTensorFromBlocks_of_bnt_unital_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμ : ∀ k : Fin r, μ k ≠ 0)
    {L₀ L N : ℕ}
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    [Nonempty α] (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N)
    (hRange :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) + 1 ≤ L)
    {ψ : NSiteSpace α N}
    (hψ : ψ ∈ chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N) :
    ∃ φ : (j : Fin r) → NSiteSpace α N,
      (∀ j, φ j ∈ groundSpace (A j) N) ∧
        ψ = ∑ j, φ j ∧
          ∀ φ' : (j : Fin r) → NSiteSpace α N,
            (∀ j, φ' j ∈ groundSpace (A j) N) →
              ψ = ∑ j, φ' j → φ' = φ := by
  classical
  obtain ⟨hLe, hIndep⟩ :=
    chainGroundSpace_toTensorFromBlocks_le_iSup_and_iSupIndep_of_bnt_unital_c1
      μ A hμ hIrr hLeft hOverlap hBlocks hBlk hL₀ hUnital hN hL hLN hRange
  obtain ⟨φ, hφ, hφsum⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp
      (fun j : Fin r => groundSpace (A j) N) ψ).mp (hLe hψ)
  have hψφ : ψ = ∑ j : Fin r, φ j := by
    simpa [Finsupp.sum_fintype] using hφsum.symm
  refine ⟨φ, hφ, hψφ, fun φ' hφ' hψφ' => funext fun j => ?_⟩
  exact (iSupIndep_iff_finsetSum_eq_imp_eq _).mp hIndep Finset.univ φ' φ
    (fun i _ => ⟨hφ' i, hφ i⟩) (hψφ'.symm.trans hψφ) j (Finset.mem_univ j)

omit [DecidableEq α] in
/-- Block-diagonal boundary conditions for a vector satisfying the block-diagonal
periodic constraints. Under the normalized BNT block-separation hypotheses, every
\(\psi\in\mathcal G_{N,L}(B)\) can be represented by block-diagonal boundary
conditions \(\psi=\Gamma_N^B(\bigoplus_jX_j)\) with each component
\(\Gamma_N^{A_j}(\mu_j^NX_j)\in G_N(A_j)\). The periodic-boundary upgrade to
\(\mathcal G_{N,L}(A_j)\) is proved by the global change-of-cut theorem in
`BNTBlockDiagonalBoundaryClosing`. -/
theorem
    exists_blockDiagonal_boundary_of_chainGroundSpace_toTensorFromBlocks_of_bnt_unital_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμ : ∀ k : Fin r, μ k ≠ 0)
    {L₀ L N : ℕ}
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    [Nonempty α] (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N)
    (hRange :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) + 1 ≤ L)
    {ψ : NSiteSpace α N}
    (hψ : ψ ∈ chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N) :
    ∃ X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
      ψ = groundSpaceMap (toTensorFromBlocks (μ := μ) A) N
        ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' X)) ∧
      ∀ j : Fin r,
        groundSpaceMap (A j) N ((μ j) ^ N • X j) ∈ groundSpace (A j) N := by
  classical
  have hOpen : ψ ∈ ⨆ j : Fin r, groundSpace (A j) N :=
    chainGroundSpace_toTensorFromBlocks_le_iSup_groundSpace_of_ge_of_bnt_directSum_unital_c1
      μ A hμ hIrr hLeft hOverlap hBlocks hBlk hL₀ hUnital hN hL hLN hRange hψ
  exact BlockSumGroundSpace.exists_blockDiagonal_boundary_of_mem_iSup_groundSpace
    μ A hμ hOpen

omit [DecidableEq α] in
/-- In the PGVWC07 source range, a block-diagonal periodic vector has
block-diagonal open-boundary matrices.
For \(r\ge2\) and \(L\ge3(r-1)(L_0+1)+1\), every vector in the periodic chain
space of \(\bigoplus_j\mu_jA_j\) is a sum of vectors in the open-boundary spaces
\(G_N(A_j)\). Choosing boundary matrices for these summands gives a single
block-diagonal boundary matrix, as in arXiv:quant-ph/0608197, Theorem 12,
proof lines 1424--1452. -/
theorem
    exists_blockDiagonal_boundary_of_chainGroundSpace_toTensorFromBlocks_of_bnt_unital_c1_pgvwc07
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hr : 2 ≤ r) (hμ : ∀ k : Fin r, μ k ≠ 0)
    {L₀ L N : ℕ}
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    [Nonempty α] (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N)
    (hRange :
      (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) + 1 ≤ L)
    {ψ : NSiteSpace α N}
    (hψ : ψ ∈ chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N) :
    ∃ X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
      ψ = groundSpaceMap (toTensorFromBlocks (μ := μ) A) N
        ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' X)) ∧
      ∀ j : Fin r,
        groundSpaceMap (A j) N ((μ j) ^ N • X j) ∈ groundSpace (A j) N := by
  classical
  have hOpen : ψ ∈ ⨆ j : Fin r, groundSpace (A j) N :=
    chainGroundSpace_toTensorFromBlocks_le_iSup_groundSpace_of_ge_of_bnt_directSum_unital_c1_pgvwc07
      μ A hr hμ hIrr hLeft hOverlap hBlocks hBlk hL₀ hUnital hN hL hLN hRange hψ
  exact BlockSumGroundSpace.exists_blockDiagonal_boundary_of_mem_iSup_groundSpace
    μ A hμ hOpen

omit [DecidableEq α] in
/-- Finite-length block injectivity gives the two established inclusions:
\(\bigvee_j\mathcal G_{N,L}(A_j)\subseteq\mathcal G_{N,L}(B)\subseteq\bigvee_j G_N(A_j)\),
with the right-hand sum internal. The periodic-boundary upgrade replacing
\(\bigvee_j G_N(A_j)\) by \(\sum_j\mathcal G_{N,L}(A_j)\) is proved by the
global change-of-cut theorem in `BNTBlockDiagonalBoundaryClosing`. -/
theorem chainGroundSpace_toTensorFromBlocks_two_inclusions_and_iSupIndep_of_bnt_unital_c1
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμ : ∀ k : Fin r, μ k ≠ 0)
    {L₀ L N : ℕ}
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    [Nonempty α] (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N)
    (hRange :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) + 1 ≤ L) :
    (⨆ j : Fin r, chainGroundSpace (A j) L N) ≤
        chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ∧
      chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ≤
        ⨆ j : Fin r, groundSpace (A j) N ∧
      iSupIndep (fun j : Fin r => groundSpace (A j) N) := by
  classical
  refine ⟨?_, ?_⟩
  · exact iSup_chainGroundSpace_block_le_toTensorFromBlocks μ A hμ hN hLN
  · exact chainGroundSpace_toTensorFromBlocks_le_iSup_and_iSupIndep_of_bnt_unital_c1
      μ A hμ hIrr hLeft hOverlap hBlocks hBlk hL₀ hUnital hN hL hLN hRange

omit [DecidableEq α] [Fintype α] in
/-- Boundary decomposition implies the reverse block-diagonal chain inclusion.

Let
\[
  B=\bigoplus_j\mu_jA_j.
\]
If every \(\psi\in\mathcal G_{N,L}(B)\) admits a decomposition
\[
  \psi=\sum_j\psi_j,
  \qquad
  \psi_j\in\mathcal G_{N,L}(A_j),
\]
then
\[
  \mathcal G_{N,L}(B)\subseteq\bigvee_j\mathcal G_{N,L}(A_j).
\] -/
theorem chainGroundSpace_toTensorFromBlocks_le_iSup_of_boundary_decomposition
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L N : ℕ}
    (hBoundary : ∀ ψ : NSiteSpace α N,
      ψ ∈ chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N →
        ∃ φ : (j : Fin r) → NSiteSpace α N,
          (∀ j, φ j ∈ chainGroundSpace (A j) L N) ∧
            ψ = ∑ j, φ j) :
    chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ≤
      ⨆ j : Fin r, chainGroundSpace (A j) L N := by
  classical
  intro ψ hψ
  rcases hBoundary ψ hψ with ⟨φ, hφ, rfl⟩
  exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j (hφ j)

omit [DecidableEq α] [Fintype α] in
/-- Cyclic restriction preserves the block-diagonal boundary-condition
decomposition.

Let \(B=\bigoplus_j\mu_jA_j\). For block-diagonal boundary conditions
\(\bigoplus_jX_j\), every cyclic window satisfies
\[
  R_{i,\tau}\!\left(\Gamma_N^B\!\left(\bigoplus_jX_j\right)\right)
    =
  \sum_j R_{i,\tau}\!\left(\Gamma_N^{A_j}(\mu_j^NX_j)\right).
\]
This is the cyclic-window form of the block-diagonal boundary-condition
identity used in Theorem 12 of arXiv:quant-ph/0608197, proof lines
1430--1434. -/
theorem cyclicRestrictₗ_groundSpaceMap_toTensorFromBlocks_blockDiagonal_eq_sum [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L N : ℕ} (hN : 0 < N) (i : Fin N) (τ : Fin N → α)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ) :
    cyclicRestrictₗ hN L i τ
        (groundSpaceMap (toTensorFromBlocks (μ := μ) A) N
          ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' X))) =
      ∑ j : Fin r,
        cyclicRestrictₗ hN L i τ
          (groundSpaceMap (A j) N ((μ j) ^ N • X j)) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  rw [BlockSumGroundSpace.groundSpaceMap_toTensorFromBlocks_eq_sum_blockDiagonal]
  exact map_sum (cyclicRestrictₗ hN L i τ)
    (fun j : Fin r => groundSpaceMap (A j) N ((μ j) ^ N • X j)) Finset.univ

omit [DecidableEq α] [Fintype α] in
/-- A block-diagonal boundary condition satisfying the periodic local constraints
has its local block sum in the direct sum of the block local spaces.

Let \(B=\bigoplus_j\mu_jA_j\). If
\[
  \psi=\Gamma_N^B\!\left(\bigoplus_jX_j\right)
\]
and \(\psi\in\mathcal G_{N,L}(B)\), then each length-\(L\) local constraint of
\(\psi\) gives
\[
  \sum_j R_{i,\tau}\!\left(\Gamma_N^{A_j}(\mu_j^NX_j)\right)
    \in \bigvee_j G_L(A_j).
\]
This is the direct-sum local constraint obtained before the source's blockwise
extraction step
\[
  A^j_{i_{m+1}}C^j_{i_1}=D^j_{i_{m+1}}A^j_{i_1}
\]
in Theorem 12 of Perez-Garcia, Verstraete, Wolf, and Cirac (2007).
It does not yet identify the individual
summands with vectors in the corresponding \(G_L(A_j)\). -/
theorem blockDiagonal_boundary_cyclicRestrict_sum_mem_iSup_groundSpace [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j : Fin r, μ j ≠ 0)
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    {ψ : NSiteSpace α N}
    (hψ : ψ ∈ chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hψX :
      ψ = groundSpaceMap (toTensorFromBlocks (μ := μ) A) N
        ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' X)))
    (i : Fin N) (τ : Fin N → α) :
    (∑ j : Fin r,
        cyclicRestrictₗ hN L i τ
          (groundSpaceMap (A j) N ((μ j) ^ N • X j))) ∈
      ⨆ j : Fin r, groundSpace (A j) L := by
  have : Fintype α := Fintype.ofFinite α
  classical
  have hLocal :
      cyclicRestrictₗ hN L i τ ψ ∈
        groundSpace (toTensorFromBlocks (μ := μ) A) L := by
    rw [chainGroundSpace, dite_eq_left ⟨hN, hLN⟩] at hψ
    let S : Submodule ℂ (NSiteSpace α L) :=
      groundSpace (toTensorFromBlocks (μ := μ) A) L
    change cyclicRestrictₗ hN L i τ ψ ∈ S
    change ψ ∈
      ⨅ (i : Fin N) (τ : Fin N → α), S.comap (cyclicRestrictₗ hN L i τ) at hψ
    have hAtI :
        ψ ∈ ⨅ τ : Fin N → α, S.comap (cyclicRestrictₗ hN L i τ) :=
      (Submodule.mem_iInf (p := fun i : Fin N =>
        ⨅ τ : Fin N → α, S.comap (cyclicRestrictₗ hN L i τ))).mp hψ i
    exact (Submodule.mem_iInf
      (p := fun τ : Fin N → α => S.comap (cyclicRestrictₗ hN L i τ))).mp hAtI τ
  have hSum :
      (∑ j : Fin r,
          cyclicRestrictₗ hN L i τ
            (groundSpaceMap (A j) N ((μ j) ^ N • X j))) ∈
        groundSpace (toTensorFromBlocks (μ := μ) A) L := by
    rw [← cyclicRestrictₗ_groundSpaceMap_toTensorFromBlocks_blockDiagonal_eq_sum
      μ A hN i τ X]
    rw [← hψX]
    exact hLocal
  simpa [groundSpace_toTensorFromBlocks_eq_iSup μ A hμ L] using hSum

omit [DecidableEq α] [Fintype α] in
/-- Cyclic windows not crossing the chosen cut already satisfy the block local
constraint.

For a block \(A_j\) and boundary matrix \(X_j\), if the cyclic window beginning
at \(i\) stays inside the linear interval \(\{0,\ldots,N-1\}\), then
\[
  R_{i,\tau}\!\left(\Gamma_N^{A_j}(\mu_j^NX_j)\right)\in G_L(A_j).
\]
The boundary matrix remains outside the window, so the restricted vector is
\[
  \Gamma_L^{A_j}(A_{\mathrm{right}}\mu_j^NX_jA_{\mathrm{left}}).
\]
If the cyclic window crosses the chosen cut, the boundary matrix lies between
the two pieces of the window after trace rotation.  The block-diagonal
periodic-boundary input is the matrix identity
\[
  A^j_{i_{m+1}}C^j_{i_1}=D^j_{i_{m+1}}A^j_{i_1}
\]
from Theorem 12 of Perez-Garcia, Verstraete, Wolf, and Cirac (2007). -/
theorem blockDiagonal_boundary_cyclicRestrict_component_mem_groundSpace_of_nonwrapping [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (j : Fin r) (i : Fin N) (τ : Fin N → α)
    (hi : i.val + L ≤ N) :
    cyclicRestrictₗ hN L i τ
        (groundSpaceMap (A j) N ((μ j) ^ N • X j)) ∈
      groundSpace (A j) L := by
  have : Fintype α := Fintype.ofFinite α
  rw [cyclicRestrictₗ_eq_contiguousRestrictₗ hN hLN hi]
  exact contiguousRestrictₗ_groundSpaceMap_mem_groundSpace (A := A j) (s := i.val)
    (L := L) (N := N) (by omega) τ ((μ j) ^ N • X j)

omit [DecidableEq α] [Fintype α] in
/-- Componentwise periodicity is reduced to the cyclic windows crossing the
chosen cut.

Let \(B=\bigoplus_j\mu_jA_j\), and fix block-diagonal boundary conditions
\(X_j\). For a block component
\[
  \Gamma_N^{A_j}(\mu_j^NX_j),
\]
membership in \(\mathcal G_{N,L}(A_j)\) means that every cyclic
length-\(L\) window lies in \(G_L(A_j)\). If a window beginning at \(i\)
satisfies \(i+L\le N\), this is already the preceding non-crossing-window
case.
Thus it remains only to prove the same membership for the windows satisfying
\[
  N<i+L.
\]

In the notation of arXiv:quant-ph/0608197, Theorem 12, these are the
boundary-crossing windows controlled by the comparison
\[
  A^j_{i_{m+1}}C^j_{i_1}=D^j_{i_{m+1}}A^j_{i_1}.
\]
This theorem records the reduction; it assumes the crossing-window membership
rather than proving the displayed comparison. -/
theorem blockDiagonal_boundary_component_chainGroundSpace_of_crossing_windows [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hCrossing : ∀ (j : Fin r) (i : Fin N) (τ : Fin N → α),
      N < i.val + L →
        cyclicRestrictₗ hN L i τ
            (groundSpaceMap (A j) N ((μ j) ^ N • X j)) ∈
          groundSpace (A j) L) :
    ∀ j : Fin r,
      groundSpaceMap (A j) N ((μ j) ^ N • X j) ∈ chainGroundSpace (A j) L N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro j
  rw [chainGroundSpace, dite_eq_left ⟨hN, hLN⟩]
  simp only [Submodule.mem_iInf, Submodule.mem_comap]
  intro i τ
  by_cases hi : i.val + L ≤ N
  · exact blockDiagonal_boundary_cyclicRestrict_component_mem_groundSpace_of_nonwrapping
      μ A hN hLN X j i τ hi
  · exact hCrossing j i τ (Nat.lt_of_not_ge hi)

omit [DecidableEq α] [Fintype α] in
/-- A block-diagonal boundary representation whose component vectors satisfy the
periodic block constraints lies in the blockwise periodic chain sum.

Let \(B=\bigoplus_j\mu_jA_j\). If a boundary condition for \(B\) is block
diagonal, say \(X=\bigoplus_jX_j\), and every component
\[
  \Gamma_N^{A_j}(\mu_j^NX_j)
\]
belongs to \(\mathcal G_{N,L}(A_j)\), then
\[
  \Gamma_N^B(X)\in\bigvee_j\mathcal G_{N,L}(A_j).
\]
This is the block-diagonal boundary-condition reduction preceding the step of
inverting and re-growing tensors described in arXiv:2011.12127, lines
2126--2128; this theorem assumes the periodic constraint for each block rather
than deriving it. -/
theorem groundSpaceMap_toTensorFromBlocks_blockDiagonal_mem_iSup_chainGroundSpace [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L N : ℕ}
    (X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : ∀ j : Fin r,
      groundSpaceMap (A j) N ((μ j) ^ N • X j) ∈ chainGroundSpace (A j) L N) :
    groundSpaceMap (toTensorFromBlocks (μ := μ) A) N
        ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' X)) ∈
      ⨆ j : Fin r, chainGroundSpace (A j) L N := by
  have : Fintype α := Fintype.ofFinite α
  classical
  rw [BlockSumGroundSpace.groundSpaceMap_toTensorFromBlocks_eq_sum_blockDiagonal]
  exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j (hX j)

omit [DecidableEq α] [Fintype α] in
/-- Block-diagonal boundary conditions plus periodic constraints for each block
give the reverse inclusion for the block-diagonal periodic chain.

Let \(B=\bigoplus_j\mu_jA_j\). Suppose every
\(\psi\in\mathcal G_{N,L}(B)\) has a block-diagonal boundary representation
\[
  \psi=\Gamma_N^B\!\left(\bigoplus_jX_j\right)
\]
whose \(j\)-th single-block vector
\[
  \Gamma_N^{A_j}(\mu_j^NX_j)
\]
lies in \(\mathcal G_{N,L}(A_j)\). Then
\[
  \mathcal G_{N,L}(B)\subseteq\bigvee_j\mathcal G_{N,L}(A_j).
\]
The source periodic-boundary comparison is to prove the displayed periodic
constraint for each block from the block-diagonal boundary conditions. In
Theorem 12 of arXiv:quant-ph/0608197, this is the comparison
\[
  A^j_{i_{m+1}}C^j_{i_1}=D^j_{i_{m+1}}A^j_{i_1}.
\]
The review arXiv:2011.12127 describes the same step as closing the boundaries
after inverting and re-growing tensors with block-diagonal boundary conditions
(arXiv:2011.12127, lines 2126--2128). -/
theorem chainGroundSpace_toTensorFromBlocks_le_iSup_of_blockDiagonal_boundary_groundSpaceMap
    [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {L N : ℕ}
    (hBoundary : ∀ ψ : NSiteSpace α N,
      ψ ∈ chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N →
        ∃ X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
          ψ = groundSpaceMap (toTensorFromBlocks (μ := μ) A) N
            ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' X)) ∧
          ∀ j : Fin r,
            groundSpaceMap (A j) N ((μ j) ^ N • X j) ∈ chainGroundSpace (A j) L N) :
    chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ≤
      ⨆ j : Fin r, chainGroundSpace (A j) L N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro ψ hψ
  rcases hBoundary ψ hψ with ⟨X, hψX, hX⟩
  rw [hψX]
  exact groundSpaceMap_toTensorFromBlocks_blockDiagonal_mem_iSup_chainGroundSpace μ A X hX

omit [DecidableEq α] in
/-- Block-diagonal boundary representation gives the periodic block-chain equality in
the finite injectivity range.

Let
\[
  B=\bigoplus_j\mu_jA_j.
\]
Assume the normalized BNT block-separation hypotheses and the finite injectivity
range. Suppose that every vector in \(\mathcal G_{N,L}(B)\) has a
block-diagonal boundary representation
\[
  \psi=\Gamma_N^B\!\left(\bigoplus_jX_j\right)
\]
whose \(j\)-th single-block vector
\[
  \Gamma_N^{A_j}(\mu_j^NX_j)
\]
belongs to \(\mathcal G_{N,L}(A_j)\). Then
\[
  \mathcal G_{N,L}(B)=\bigvee_j\mathcal G_{N,L}(A_j),
\]
and the sum \(\bigvee_jG_N(A_j)\) is internal.

The source periodic-boundary step is to obtain the displayed block-diagonal
boundary representation and the periodic constraints for each block from the
inverting-and-re-growing argument in Perez-Garcia, Verstraete, Wolf, and Cirac
(arXiv:quant-ph/0608197) and Cirac, Perez-Garcia, Schuch, and Verstraete
(arXiv:2011.12127), with block-diagonal boundary conditions.

**Explicit hypothesis (periodic-boundary comparison):** The block-diagonal boundary
representation whose block components already satisfy the periodic constraints
\(\Gamma_N^{A_j}(\mu_j^NX_j)\in\mathcal G_{N,L}(A_j)\) is the explicit hypothesis
`hBoundary` here. The span-based open-boundary version of this representation is
proved (its components lie in \(G_N(A_j)\)); the periodic-boundary upgrade is the
boundary-condition comparison of arXiv:quant-ph/0608197, Theorem 12, proof lines
1446--1456, and arXiv:2011.12127, Section IV.C, lines 2126--2128. It is supplied
by the global change-of-cut theorem in `BNTBlockDiagonalBoundaryClosing`; this
theorem retains it as an explicit hypothesis for reuse. -/
theorem chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_of_bnt_c1_blockBoundary
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμ : ∀ k : Fin r, μ k ≠ 0)
    {L₀ L N : ℕ}
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    [Nonempty α] (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N)
    (hRange :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) + 1 ≤ L)
    (hBoundary : ∀ ψ : NSiteSpace α N,
      ψ ∈ chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N →
        ∃ X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
          ψ = groundSpaceMap (toTensorFromBlocks (μ := μ) A) N
            ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' X)) ∧
          ∀ j : Fin r,
            groundSpaceMap (A j) N ((μ j) ^ N • X j) ∈ chainGroundSpace (A j) L N) :
    chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N =
        ⨆ j : Fin r, chainGroundSpace (A j) L N ∧
      iSupIndep (fun j : Fin r => groundSpace (A j) N) := by
  classical
  have hClose :
      chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ≤
        ⨆ j : Fin r, chainGroundSpace (A j) L N :=
    chainGroundSpace_toTensorFromBlocks_le_iSup_of_blockDiagonal_boundary_groundSpaceMap
      μ A hBoundary
  refine ⟨?_, ?_⟩
  · exact
      chainGroundSpace_toTensorFromBlocks_eq_iSup_chainGroundSpace_of_boundary_closing
        μ A hμ hN hLN hClose
  · exact
      (chainGroundSpace_toTensorFromBlocks_le_iSup_and_iSupIndep_of_bnt_unital_c1
        μ A hμ hIrr hLeft hOverlap hBlocks hBlk hL₀ hUnital hN hL hLN hRange).2

end MPSTensor

end

section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- Conditional block-diagonal chain equality in the finite injectivity range.

Let
\[
  B=\bigoplus_j\mu_jA_j.
\]
Under the normalized BNT block-separation hypotheses and the finite injectivity
range, suppose that every vector in \(\mathcal G_{N,L}(B)\) can be written
\[
  \psi=\sum_j\psi_j,
  \qquad
  \psi_j\in\mathcal G_{N,L}(A_j).
\]
Then
\[
  \mathcal G_{N,L}(B)=\bigvee_j\mathcal G_{N,L}(A_j),
\]
and the sum \(\bigvee_jG_N(A_j)\) is internal. -/
theorem chainGroundSpace_toTensorFromBlocks_eq_iSup_and_iSupIndep_of_bnt_c1_boundary_decomposition
    {r : ℕ} {dim : Fin r → ℕ} [∀ k, NeZero (dim k)]
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hμ : ∀ k : Fin r, μ k ≠ 0)
    {L₀ L N : ℕ}
    (hIrr : ∀ k, Kraus.IsIrreducibleFamily (A k))
    (hLeft : ∀ k, ∑ i : α, (A k i)ᴴ * (A k i) = 1)
    (hOverlap : ∀ k, Filter.Tendsto (fun N => mpvOverlap (A k) (A k) N)
      Filter.atTop (nhds (1 : ℂ)))
    (hBlocks : BlocksNotGaugePhaseEquiv A)
    (hBlk : ∀ k : Fin r, Kraus.IsNBlkInjective (A k) L₀)
    (hL₀ : 0 < L₀)
    (hUnital : ∀ j : Fin r, ∑ a : α, A j a * (A j a)ᴴ = 1)
    [Nonempty α] (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N)
    (hRange :
      (L₀ + 1) + (r - 1) * ((L₀ + 1) + ((L₀ + 1) + (L₀ + 1))) + 1 ≤ L)
    (hBoundary : ∀ ψ : NSiteSpace α N,
      ψ ∈ chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N →
        ∃ φ : (j : Fin r) → NSiteSpace α N,
          (∀ j, φ j ∈ chainGroundSpace (A j) L N) ∧
            ψ = ∑ j, φ j) :
    chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N =
        ⨆ j : Fin r, chainGroundSpace (A j) L N ∧
      iSupIndep (fun j : Fin r => groundSpace (A j) N) := by
  classical
  have hClose :
      chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ≤
        ⨆ j : Fin r, chainGroundSpace (A j) L N :=
    chainGroundSpace_toTensorFromBlocks_le_iSup_of_boundary_decomposition μ A hBoundary
  refine ⟨?_, ?_⟩
  · exact
      chainGroundSpace_toTensorFromBlocks_eq_iSup_chainGroundSpace_of_boundary_closing
        μ A hμ hN hLN hClose
  · exact
      (chainGroundSpace_toTensorFromBlocks_le_iSup_and_iSupIndep_of_bnt_unital_c1
        μ A hμ hIrr hLeft hOverlap hBlocks hBlk hL₀ hUnital hN hL hLN hRange).2

end MPSTensor

end
