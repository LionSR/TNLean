/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace

/-!
# Chain constraints for block-diagonal tensors

This file combines the local block-diagonal ground-space identity with the
abstract cyclic-to-open propagation step used in the parent-Hamiltonian proof
of PGVWC07, Theorem 12.

It also contains the following results.

* `MPSTensor.chainGroundSpace_le_of_local_le_restriction_intersection_submodules`: cyclic
  constraints and propagated subspaces.
-/

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

section CyclicSubmoduleIteration

/-!
## Cyclic constraints and propagated subspaces

The cyclic-local propagation step for the block-diagonal parent Hamiltonian: if
the local ground space \(G_L(A)\) lies in \(S_L\) and the subspaces propagate by
\(\mathbb C^d\otimes S_m\cap S_m\otimes\mathbb C^d = S_{m+1}\), then the cyclic
chain ground space \(\mathcal G_{N,L}(A)\) lies in \(S_N\). This is the
cyclic-local part of PGVWC07, Theorem 12, before the periodic-boundary
comparison.
-/

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [DecidableEq α] [Fintype α] in
/-- Periodic local constraints land in a propagated sequence of subspaces.

If \(G_L(A)\subseteq S_L\) and the subspaces \(S_m\) satisfy
\[
  \mathbb C^d\otimes S_m \cap S_m\otimes \mathbb C^d = S_{m+1}
\]
for all \(m\ge L\), then \(\mathcal G_{N,L}(A)\subseteq S_N\).  This is the
cyclic-local part of the proof of PGVWC07, Theorem 12, before the
periodic-boundary comparison. -/
theorem chainGroundSpace_le_of_local_le_restriction_intersection_submodules [Finite α]
    (A : MPTensor α (Fin D)) (S : (M : ℕ) → Submodule ℂ (NSiteSpace α M))
    {L N : ℕ} (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N) [Nonempty α]
    (hlocal : groundSpace A L ≤ S L)
    (hstep : ∀ M : ℕ, L ≤ M →
      ((⨅ b : α, (S M).comap (restrictLastₗ b)) ⊓
        (⨅ a : α, (S M).comap (restrictFirstₗ a))) = S (M + 1)) :
    chainGroundSpace A L N ≤ S N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro ψ hψ
  rw [chainGroundSpace, dite_eq_left ⟨hN, hLN⟩] at hψ
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ
  apply contiguous_mem_of_restriction_intersection_submodules S hL hLN hstep
  intro s hs τ
  rw [← cyclicRestrictₗ_eq_contiguousRestrictₗ hN hLN
    (show (⟨s, by omega⟩ : Fin N).val + L ≤ N from hs)]
  exact hlocal (hψ ⟨s, by omega⟩ τ)

end CyclicSubmoduleIteration

section BlockDiagonalChainGroundSpace

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] [Fintype α] in
/-- The periodic chain ground space of a single block is contained in the
periodic chain ground space of the block-diagonal tensor.

For every cyclic window, the local identity
\[
  G_L\!\left(\bigoplus_k\mu_kA_k\right)=\bigvee_kG_L(A_k)
\]
sends \(G_L(A_j)\) into the local ground space of the block-diagonal tensor. -/
theorem chainGroundSpace_block_le_toTensorFromBlocks [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {j : Fin r} (hμj : μ j ≠ 0)
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N) :
    chainGroundSpace (A j) L N ≤
      chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N := by
  have : Fintype α := Fintype.ofFinite α
  classical
  intro ψ hψ
  rw [chainGroundSpace, dite_eq_left ⟨hN, hLN⟩] at hψ ⊢
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ ⊢
  intro i τ
  have hlocal : groundSpace (A j) L ≤
      groundSpace (toTensorFromBlocks (μ := μ) A) L := by
    exact groundSpace_block_le_toTensorFromBlocks μ A hμj L
  exact hlocal (hψ i τ)

omit [DecidableEq α] [Fintype α] in
/-- The sum of the blockwise periodic chain ground spaces is contained in the
periodic chain ground space of the block-diagonal tensor. -/
theorem iSup_chainGroundSpace_block_le_toTensorFromBlocks [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j : Fin r, μ j ≠ 0)
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N) :
    (⨆ j : Fin r, chainGroundSpace (A j) L N) ≤
      chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact iSup_le fun j =>
    chainGroundSpace_block_le_toTensorFromBlocks μ A (hμ j) hN hLN

/-- The block MPS vectors have zero energy for the block-diagonal parent
Hamiltonian.

Let \(B=\bigoplus_j\mu_jA_j\), with every \(\mu_j\ne0\). Since every
\(V^{(N)}(A_j)\) satisfies the cyclic \(A_j\)-constraints, and the local
spaces \(G_L(A_j)\) are contained in \(G_L(B)\), the span of the block MPS
vectors is contained in the kernel of the \(B\)-parent Hamiltonian. This is only
the easy inclusion in the parent-Hamiltonian ground-space spanning equation;
the reverse inclusion is the periodic-boundary comparison. -/
theorem bntMPSVectorSpan_le_ker_parentHamiltonian_toTensorFromBlocks
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j : Fin r, μ j ≠ 0)
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    bntMPSVectorSpan A N ≤
      LinearMap.ker
        (Matrix.toLin'
          (parentRingInteraction
            (toTensorFromBlocks (μ := μ) A) L N).hamiltonian) := by
  rw [bntMPSVectorSpan]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  have : NeZero N := ⟨by omega⟩
  refine LinearMap.mem_ker.mpr ?_
  rw [Matrix.toLin'_apply, ManyBody.Interaction.hamiltonian, Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact ManyBody.Interaction.mem_zeroSpace_iff.mp
    (toLp_mem_zeroSpace_parentRingInteraction_of_mem_chainGroundSpace
      (toTensorFromBlocks (μ := μ) A) hN hLN
      ((chainGroundSpace_block_le_toTensorFromBlocks μ A (hμ j) hN hLN)
        (mpv_mem_chainGroundSpace (A j) L N hN hLN))) i

omit [DecidableEq α] [Fintype α] in
/-- Boundary-condition equality for the block-diagonal periodic chain.

Let \(B=\bigoplus_j\mu_jA_j\). If closing the periodic boundary with
block-diagonal boundary conditions gives
\[
  \mathcal G_{N,L}(B)\subseteq\bigvee_j\mathcal G_{N,L}(A_j),
\]
then the already proved blockwise inclusion gives
\[
  \mathcal G_{N,L}(B)=\bigvee_j\mathcal G_{N,L}(A_j).
\]
This states the boundary-condition comparison for the block-diagonal periodic
chain as a single hypothesis; it does not prove that hypothesis. See
`docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`. -/
theorem chainGroundSpace_toTensorFromBlocks_eq_iSup_chainGroundSpace_of_boundary_closing [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j : Fin r, μ j ≠ 0)
    {L N : ℕ} (hN : 0 < N) (hLN : L ≤ N)
    (hClose :
      chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ≤
        ⨆ j : Fin r, chainGroundSpace (A j) L N) :
    chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N =
      ⨆ j : Fin r, chainGroundSpace (A j) L N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  exact le_antisymm hClose (iSup_chainGroundSpace_block_le_toTensorFromBlocks μ A hμ hN hLN)

omit [DecidableEq α] [Fintype α] in
/-- Periodic local constraints for a block-diagonal tensor propagate to the
linear sum of the block ground spaces.

Let \(B=\bigoplus_j\mu_jA_j\), with every \(\mu_j\ne0\), and set
\[
  S_M:=\bigvee_jG_M(A_j).
\]
If the sequence \(S_M\) satisfies
\[
  \mathbb C^d\otimes S_M\cap S_M\otimes\mathbb C^d=S_{M+1}
\]
for all \(M\ge L\), then
\[
  \mathcal G_{N,L}(B)\subseteq S_N.
\]
This is the conditional propagation step in the proof of PGVWC07,
Theorem 12: the one-step identities propagate cyclic local constraints to
\(S_N\). The later source step is the boundary-condition comparison for
block-diagonal boundary conditions, replacing \(S_N\) by the periodic
block-chain sum. -/
theorem chainGroundSpace_toTensorFromBlocks_le_iSup_groundSpace [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j : Fin r, μ j ≠ 0)
    {L N : ℕ} (hN : 0 < N) (hL : 0 < L) (hLN : L ≤ N) [Nonempty α]
    (hstep : ∀ M : ℕ, L ≤ M →
      ((⨅ b : α,
          (⨆ j : Fin r, groundSpace (A j) M).comap (restrictLastₗ b)) ⊓
        (⨅ a : α,
          (⨆ j : Fin r, groundSpace (A j) M).comap (restrictFirstₗ a))) =
        ⨆ j : Fin r, groundSpace (A j) (M + 1)) :
    chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ≤
      ⨆ j : Fin r, groundSpace (A j) N := by
  have : Fintype α := Fintype.ofFinite α
  classical
  let S : (M : ℕ) → Submodule ℂ (NSiteSpace α M) :=
    fun M => ⨆ j : Fin r, groundSpace (A j) M
  apply chainGroundSpace_le_of_local_le_restriction_intersection_submodules
    (A := toTensorFromBlocks (μ := μ) A) (S := S) hN hL hLN
  · rw [groundSpace_toTensorFromBlocks_eq_iSup μ A hμ L]
  · intro M hM
    exact hstep M hM

end BlockDiagonalChainGroundSpace

end MPSTensor
