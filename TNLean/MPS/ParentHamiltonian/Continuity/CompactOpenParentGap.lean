/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.ParentInteraction.PhysicalDeformation
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.Algebra.HasGapAboveKernel
import TNLean.MPS.ParentHamiltonian.Gap.BlockParentGap
import TNLean.MPS.ParentHamiltonian.Continuity.OpenGapContinuity
import TNLean.MPS.ParentHamiltonian.Continuity.OpenParentInteractionGap
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockGroundSpaceContinuity
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceMapContinuity
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Compact uniform gaps for open multiblock parent Hamiltonians

A simultaneous word span at a positive length \(S\) gives a pointwise
open-chain gap at each range \(R\geq S+1\). The parent projections depend
continuously on the block tensors, and the kernel of the open Hamiltonian on
\(N\) sites has the dimension \(\sum_jD_j^2\) at every parameter. The
stability of the gap of translates of a projection then makes the constant
uniform on a compact parameter set.

Nonzero block weights do not alter the local spaces, and no continuity of
the weights is needed.

Source: arXiv:1010.3732, Appendix A, lines 2475--2580, for the finite-window
compactness argument; Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2 and
Section 6, for the pointwise open-chain gap. The open finite-range coefficient
is a derivation recorded in
`docs/paper-gaps/knabe88_finite_range_coefficient.tex`.

**Scope restriction (sufficient interaction range):** The supplied-span
theorems assume \(R\geq S+1\); this does not restrict the source definition of
a parent interaction. The unrestricted shorter-range assertion and its counterexample
are recorded in `docs/paper-gaps/cpgsv21_short_range_parent_gap.tex`.

It also contains the following results.

* `MPSTensor.exists_uniform_block_openParentInteraction_gap_of_compact`: compact
  open-chain gaps for positive parent interactions.
-/

@[expose] public section

open MPTensor

open scoped Topology ComplexOrder

namespace MPSTensor

section CompactOpenParentGap

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A compact continuous family of simultaneously injective blocks has one
positive canonical open-chain gap uniform in the parameter and every chain
length containing the interaction. Nonzero block weights need not be
continuous. Source: arXiv:1010.3732, Appendix A, lines 2475--2580, for
compactness; Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2 and Section 6,
for the pointwise open-chain gap. -/
theorem
    exists_uniform_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_compact_all_lengths
    {X : Type*} [TopologicalSpace X] {r : ℕ} {dim : Fin r → ℕ}
    [∀ j, NeZero (dim j)]
    (μ : X → Fin r → ℂ) (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ x j, μ x j ≠ 0) (hA : ∀ j, Continuous fun x ↦ A x j)
    {S R : ℕ} (hS : 0 < S) (hSpan : ∀ x, WordTupleSpanTop (A x) S)
    (hR : S + 1 ≤ R) {K : Set X} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ N : ℕ, R ≤ N → HasGapAboveKernel
      (parentChainInteraction (toTensorFromBlocks (μ := μ x) (A x)) R N).hamiltonian δ := by
  have hSpanN (N : ℕ) (hN : R ≤ N) (x : X) : WordTupleSpanTop (A x) N :=
    wordTupleSpanTop_of_ge (A x) hS (hSpan x) (by omega)
  refine ManyBody.Interaction.exists_uniform_hasGapAboveKernel_chainTranslates hK
    (fun x _ ↦ isStarProjection_toMatrix'_parentInteraction _ R)
    (continuous_toMatrix'_parentInteraction_family_of_groundProjection _ R
      (continuous_map_groundSpace_toTensorFromBlocks_starProjection_family μ A hμ hA R
        (hSpanN R le_rfl))).continuousOn (by omega) (fun N hN x _ y _ ↦ ?_)
    fun x _ ↦ exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
      (μ x) (A x) (hμ x) hS (hSpan x) hR
  -- Each kernel is the injective image of the fixed space of block boundary matrices.
  have hdim (x : X) := (congrArg (fun V : Submodule ℂ _ ↦ Module.finrank ℂ V)
    (((ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_of_wordTupleSpanTop
      (μ x) (A x) (hμ x) hS (hSpan x) hR hN).trans
        (map_groundSpace_toTensorFromBlocks_eq_iSup (μ x) (A x) (hμ x) N)).trans
          (range_blockGroundSpaceMapES (A x) N).symm)).trans
    (LinearMap.finrank_range_of_inj
      (blockGroundSpaceMapES_injective_of_wordTupleSpanTop (A x) (hSpanN N hN x)))
  exact (hdim x).trans (hdim y).symm

end CompactOpenParentGap

section CompactOpenParentInteractionGap

variable {α : Type*} [Fintype α] [DecidableEq α]

/-!
## Compact open-chain gaps for positive parent interactions

A compact continuous family of simultaneously injective blocks has a common
positive canonical open-chain gap at each range strictly larger than the
simultaneous injectivity length. Continuous positive interactions with the
same local kernels inherit this gap. The local lower comparison constant is
uniform on the compact set; a pointwise upper comparison identifies the open
kernels. Nonzero block weights need not vary continuously.

For pairwise inequivalent normalized normal blocks, the dimension bound
supplies the simultaneous injectivity length, so no such length is assumed.

Source: arXiv:1010.3732, Appendix A, lines 2475--2580, for compactness and
positive interactions; arXiv:2011.12127, lines 2170--2172, for local positive
comparison; Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2 and Section 6,
for the open-chain gap.
-/

/-- Continuous positive parent interactions for a compact family of several
simultaneously injective blocks have a gap uniform in the parameter and all
admissible open-chain lengths: every eigenvalue of the Hamiltonian of the open-chain translates
is `0` or at least the gap. Nonzero weights need not be continuous.
Source: arXiv:1010.3732, Appendix A; Nachtergaele,
arXiv:cond-mat/9410110, Theorem 1.2 and Section 6. -/
theorem exists_uniform_block_openParentInteraction_gap_of_compact
    {X : Type*} [TopologicalSpace X] {r : ℕ} {dim : Fin r → ℕ}
    [∀ j, NeZero (dim j)]
    (μ : X → Fin r → ℂ) (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ x j, μ x j ≠ 0) (hA : ∀ j, Continuous fun x => A x j)
    {S R : ℕ} (hS : 0 < S) (hSpan : ∀ x, WordTupleSpanTop (A x) S)
    (hR : S + 1 ≤ R)
    (H : X → Matrix (Fin R → α) (Fin R → α) ℂ) (hH : Continuous H)
    (hParent : ∀ x, IsParentInteraction
      (toTensorFromBlocks (μ := μ x) (A x)) R (Matrix.toEuclideanLin (H x)))
    {K : Set X} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ N : ℕ, R ≤ N → HasGapAboveKernel
      (ManyBody.Interaction.chainTranslates R N (H x)).hamiltonian δ := by
  have hSpanR (x : X) : WordTupleSpanTop (A x) R :=
    wordTupleSpanTop_of_ge (A x) hS (hSpan x) (by omega)
  obtain ⟨γ, hγ, hGap⟩ :=
    exists_uniform_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_compact_all_lengths
      μ A hμ hA hS hSpan hR hK
  exact exists_uniform_hamiltonian_chainTranslates_gap_of_compact_canonical_gap
    (fun x => toTensorFromBlocks (μ := μ x) (A x))
    (continuous_map_groundSpace_toTensorFromBlocks_starProjection_family μ A hμ hA R hSpanR)
    H hH hParent hK hγ hGap

end CompactOpenParentInteractionGap

end MPSTensor
