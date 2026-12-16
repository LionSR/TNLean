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
as used in Theorem 12 of arXiv:quant-ph/0608197, together with the non-wrapping
window and block-diagonal boundary-reduction helpers used by the global
change-of-cut theorem in `BNTBlockDiagonalBoundaryClosing`.

**Scope restriction (doubly normalized specialization):** in
`chainGroundSpace_toTensorFromBlocks_le_iSup_groundSpace_of_ge_of_bnt_directSum_unital_c1_pgvwc07`
and `exists_blockDiagonal_boundary_of_chainGroundSpace_toTensorFromBlocks_of_bnt_unital_c1_pgvwc07`,
at the PGVWC07 source length bound the unital hypothesis `hUnital`
(\(\sum_a A^j_a(A^j_a)^\dagger=1\)) is the source identity, while the
left-canonical hypothesis `hLeft` additionally specializes the source dual
fixed-point equation \(\sum_a (A^j_a)^\dagger\Lambda_j A^j_a=\Lambda_j\) to
\(\Lambda_j=1\). Documented in
`docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`.
-/

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α]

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
\] -/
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
\(X_j\). For a block component \(\Gamma_N^{A_j}(\mu_j^NX_j)\), membership in
\(\mathcal G_{N,L}(A_j)\) means that every cyclic length-\(L\) window lies in
\(G_L(A_j)\). Windows with \(i+L\le N\) are handled by the non-wrapping lemma,
so it remains only to verify the windows with \(N<i+L\). -/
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
\(\Gamma_N^{A_j}(\mu_j^NX_j)\) belongs to \(\mathcal G_{N,L}(A_j)\), then
\[
  \Gamma_N^B(X)\in\bigvee_j\mathcal G_{N,L}(A_j).
\] -/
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
\(\psi=\Gamma_N^B(\bigoplus_jX_j)\) whose \(j\)-th single-block vector
\(\Gamma_N^{A_j}(\mu_j^NX_j)\) lies in \(\mathcal G_{N,L}(A_j)\). Then
\[
  \mathcal G_{N,L}(B)\subseteq\bigvee_j\mathcal G_{N,L}(A_j).
\] -/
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

end MPSTensor
