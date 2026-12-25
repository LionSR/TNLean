/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace

/-!
# Chain constraints for block-diagonal tensors

## Main results

* `MPSTensor.chainGroundSpace_le_of_local_le_restriction_intersection_submodules`: cyclic
  local constraints land in every propagated sequence of subspaces, the abstract
  cyclic-to-open step of PGVWC07, Theorem 12.
* `MPSTensor.bntMPSVectorSpan_le_ker_parentHamiltonian_toTensorFromBlocks`: the periodic
  vectors of the blocks have zero energy.
-/

@[expose] public section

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

variable {α : Type*} {D : ℕ}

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
    {L N : ℕ} (hL : 0 < L) (hLN : L ≤ N) [Nonempty α]
    (hlocal : groundSpace A L ≤ S L)
    (hstep : ∀ M : ℕ, L ≤ M →
      ((⨅ b : α, (S M).comap (restrictLastₗ b)) ⊓
        (⨅ a : α, (S M).comap (restrictFirstₗ a))) = S (M + 1)) :
    chainGroundSpace A L N ≤ S N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro ψ hψ
  rw [chainGroundSpace, ite_eq_left hLN] at hψ
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ
  apply contiguous_mem_of_restriction_intersection_submodules S hL hLN hstep
  intro s hs τ
  rw [← cyclicRestrictₗ_eq_contiguousRestrictₗ (show (⟨s, by omega⟩ : Fin N).val + L ≤ N from hs)]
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
    {L N : ℕ} (hLN : L ≤ N) :
    chainGroundSpace (A j) L N ≤
      chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N := by
  have : Fintype α := Fintype.ofFinite α
  classical
  intro ψ hψ
  rw [chainGroundSpace, ite_eq_left hLN] at hψ ⊢
  simp only [Submodule.mem_iInf, Submodule.mem_comap] at hψ ⊢
  intro i τ
  have hlocal : groundSpace (A j) L ≤
      groundSpace (toTensorFromBlocks (μ := μ) A) L := by
    exact groundSpace_block_le_toTensorFromBlocks μ A hμj L
  exact hlocal (hψ i τ)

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
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply, ManyBody.LocalInteraction.hamiltonian,
    Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact ManyBody.Interaction.mem_zeroSpace_iff.mp
    (toLp_mem_zeroSpace_parentRingInteraction_of_mem_chainGroundSpace
      (toTensorFromBlocks (μ := μ) A) hN hLN
      ((chainGroundSpace_block_le_toTensorFromBlocks μ A (hμ j) hLN)
        (mpv_mem_chainGroundSpace (A j) L N hLN))) i

end BlockDiagonalChainGroundSpace

end MPSTensor
