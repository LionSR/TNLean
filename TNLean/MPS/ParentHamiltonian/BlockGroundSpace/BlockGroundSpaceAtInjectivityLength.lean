/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.GroundSpace.BoundaryOverlap
import Mathlib.GroupTheory.OrderOfElement
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.PGVWC07CutRank
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockDiagonalChainGroundSpace
import TNLean.MPS.ParentHamiltonian.Commuting.Defs
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
import TNLean.MPS.Tensor.GroundSpace.BoundaryClosingTraceReconstruction
import TNLean.MPS.Tensor.GroundSpace.CyclicTranslation
import TNLean.MPS.Tensor.GroundSpace.UniqueGroundState
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
import TNLean.MPS.CanonicalForm.BlockSeparation.Selectors
import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockWordSpanNormalization
import QICLean.Spectral.Gap.WeightedPositiveKernel

/-!
# Cyclic propagation of boundary intertwiners

A boundary matrix which intertwines adjacent cyclic cuts commutes with every
word extending once around the cycle. This is the algebraic propagation step
of the periodic closure argument in the proof of Theorem 10 ("Uniqueness
with TI and PBC") of PGVWC07, arXiv:quant-ph/0608197, lines 1272--1289. The
proof of Theorem 12 invokes the same argument for several blocks (lines 1454--1455).

## Periodic closure from simultaneous block injectivity

A simultaneous word span at length \(S>0\) identifies the periodic ground space
at every interaction range \(L\geq S+1\) and chain length \(N\geq L\). Boundary
matrices at adjacent cyclic cuts intertwine with each one-site tensor. After
one circuit, these matrices commute with all length-\(N\) words and are scalar
within each block.

This is the block-diagonal closure argument in arXiv:2011.12127, Section IV.C,
lines 2126--2129, using the full-ring closure alternative at lines 2078--2079.

## Periodic ground spaces at the simultaneous injectivity length

Suppose the block words span the full product matrix algebra at a positive
length \(S\). For every interaction range \(S+1\leq L\leq N\), the periodic
local constraints have ground space equal to the span of the component MPS
vectors. In particular, the result includes the minimal ring \(N=S+1\).

This is the block-injective closure statement of CPGSV21,
arXiv:2011.12127, Section IV.C, lines 2114--2129. Its interaction range is
specified by the preceding intersection argument, lines 2044--2094; the
simultaneous injectivity length need not equal an individual block's C1 length.
-/

open MPTensor

section

namespace MPSTensor

variable {α : Type*}

/-- Propagating adjacent boundary intertwiners around one full cycle gives
commutation with every matrix word of that length. -/
theorem boundary_commutes_evalWord_of_cyclic_intertwining
    {D N : ℕ} [NeZero N] (A : MPTensor α (Fin D))
    (Y : Fin N → Matrix (Fin D) (Fin D) ℂ) (s : Fin N)
    (hStep : ∀ i a, Y i * A a = A a * Y (s + i))
    (ω : Fin N → α) (i : Fin N) :
    Y i * Kraus.evalWord A (List.ofFn ω) =
      Kraus.evalWord A (List.ofFn ω) * Y i := by
  have hcycle : N • s = 0 := by simpa using (card_nsmul_eq_zero (x := s))
  have hpath := boundary_witness_product_of_adjacent_overlaps
    (A := A) (fun r : Fin (N + 1) ↦ Y (r.val • s + i)) ω ω
    (fun r : Fin N ↦ by
      simpa [succ_nsmul, add_assoc, add_comm, add_left_comm] using
        hStep (r.val • s + i) (ω r))
  simpa [hcycle] using hpath

end MPSTensor

end

section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {dim : Fin r → ℕ}

omit [DecidableEq α] [Fintype α] in
/-- Comparing open-boundary decompositions before and after moving the cut
gives a blockwise boundary intertwiner.

Suppose translating the cut of

\[
  \sum_j \Gamma_{K+S}^{A_j}(X_j)
\]

by \(K\) sites gives

\[
  \sum_j \Gamma_{K+S}^{A_j}(Y_j).
\]

If the simultaneous block words of length \(K\) span the product matrix
algebra, then every word \(A^j_\alpha\) of length \(S\) satisfies

\[
  X_j A^j_\alpha=A^j_\alpha Y_j.
\]

This is the global-cut form of the boundary comparison used in
arXiv:quant-ph/0608197, Theorem 12, proof lines 1454--1456, following the
single-block change-of-cut argument in proof lines 1276--1289. -/
theorem block_boundary_intertwines_of_cyclicTranslate_sum_groundSpaceMap_eq
    {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {K S : ℕ} (hS : 0 < S) (hSpan : WordTupleSpanTop A K)
    (X Y : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hEq :
      cyclicTranslateState (⟨K, by omega⟩ : Fin (K + S))
          (∑ j : Fin r, groundSpaceMap (A j) (K + S) (X j)) =
        ∑ j : Fin r, groundSpaceMap (A j) (K + S) (Y j)) :
    ∀ (ω : Fin S → α) (j : Fin r),
      X j * Kraus.evalWord (A j) (List.ofFn ω) =
        Kraus.evalWord (A j) (List.ofFn ω) * Y j := by
  classical
  intro ω
  apply block_matrices_eq_of_wordTupleSpanTop_trace A hSpan
    (fun j ↦ X j * Kraus.evalWord (A j) (List.ofFn ω))
    (fun j ↦ Kraus.evalWord (A j) (List.ofFn ω) * Y j)
  intro β
  have hcoeff := congrFun hEq (Fin.append β ω)
  change
    (∑ j : Fin r, groundSpaceMap (A j) (K + S) (X j))
        (cyclicTranslateCfg (⟨K, by omega⟩ : Fin (K + S)) (Fin.append β ω)) =
      (∑ j : Fin r, groundSpaceMap (A j) (K + S) (Y j)) (Fin.append β ω)
    at hcoeff
  simp only [Finset.sum_apply, groundSpaceMap_apply] at hcoeff
  rw [cyclicTranslateCfg_fin_append hS β ω] at hcoeff
  have hswap :
      List.ofFn ((Fin.append ω β) ∘ Fin.cast (Nat.add_comm K S)) =
        List.ofFn ω ++ List.ofFn β := by
    rw [← List.ofFn_fin_append]
    exact (List.ofFn_congr (Nat.add_comm S K) (Fin.append ω β)).symm
  rw [hswap, List.ofFn_fin_append] at hcoeff
  simp_rw [Kraus.evalWord_append] at hcoeff
  calc
    (∑ j : Fin r,
        Matrix.trace
          ((X j * Kraus.evalWord (A j) (List.ofFn ω)) *
            Kraus.evalWord (A j) (List.ofFn β))) =
        ∑ j : Fin r,
          Matrix.trace
            ((Kraus.evalWord (A j) (List.ofFn ω) *
                Kraus.evalWord (A j) (List.ofFn β)) * X j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_assoc]
      exact Matrix.trace_mul_comm _ _
    _ =
        ∑ j : Fin r,
          Matrix.trace
            ((Kraus.evalWord (A j) (List.ofFn β) *
                Kraus.evalWord (A j) (List.ofFn ω)) * Y j) := hcoeff
    _ =
        ∑ j : Fin r,
          Matrix.trace
            ((Kraus.evalWord (A j) (List.ofFn ω) * Y j) *
              Kraus.evalWord (A j) (List.ofFn β)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_assoc]
      exact Matrix.trace_mul_comm _ _

omit [DecidableEq α] [Fintype α] in
/-- Length-indexed form of the global-cut comparison, with the chain length
kept as a separate variable. This is the change-of-cut comparison in
arXiv:quant-ph/0608197, Theorem 12, proof lines 1454--1456. -/
theorem block_boundary_intertwines_of_cyclicTranslate_sum_groundSpaceMap_eq_of_add_eq [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {N K S : ℕ} (hKS : K + S = N) (hS : 0 < S)
    (hSpan : WordTupleSpanTop A K)
    (X Y : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hEq :
      cyclicTranslateState (⟨K, by omega⟩ : Fin N)
          (∑ j : Fin r, groundSpaceMap (A j) N (X j)) =
        ∑ j : Fin r, groundSpaceMap (A j) N (Y j)) :
    ∀ (ω : Fin S → α) (j : Fin r),
      X j * Kraus.evalWord (A j) (List.ofFn ω) =
        Kraus.evalWord (A j) (List.ofFn ω) * Y j := by
  classical
  have : Fintype α := Fintype.ofFinite α
  subst N
  exact block_boundary_intertwines_of_cyclicTranslate_sum_groundSpaceMap_eq
    A hS hSpan X Y hEq

omit [DecidableEq α] [Fintype α] in
/-- Simultaneous injectivity on the complementary \(N-1\) sites closes a family
of open-boundary representations at every cyclic cut. This is the cyclic
closure step of arXiv:2011.12127, Section IV.C, lines 2126--2129. -/
theorem mem_bntMPSVectorSpan_of_cyclic_openBoundary [Finite α]
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) {N : ℕ} (hN : 2 ≤ N)
    (hSpan : WordTupleSpanTop A (N - 1)) (ψ : NSiteSpace α N)
    (hBoundary : ∀ i : Fin N,
      ∃ X : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
        cyclicTranslateState i ψ = ∑ j, groundSpaceMap (A j) N (X j)) :
    ψ ∈ bntMPSVectorSpan A N := by
  have : Fintype α := Fintype.ofFinite α
  classical
  let : NeZero N := ⟨by omega⟩
  choose X hX using hBoundary
  let s : Fin N := ⟨N - 1, by omega⟩
  have hStep : ∀ (i : Fin N) (a : α) (j : Fin r),
      X i j * A j a = A j a * X (s + i) j := by
    intro i a j
    have h := block_boundary_intertwines_of_cyclicTranslate_sum_groundSpaceMap_eq_of_add_eq
      A (by omega : N - 1 + 1 = N) (by omega : 0 < 1) hSpan (X i) (X (s + i))
      (by rw [← hX i, ← hX (s + i), cyclicTranslateState_add]) (fun _ ↦ a) j
    simpa using h
  have hzero : ψ = ∑ j, groundSpaceMap (A j) N (X 0 j) := by
    rw [← hX 0]
    ext σ
    change ψ σ = ψ (cyclicTranslateCfg 0 σ)
    congr 1
    funext k
    simp [cyclicTranslateCfg]
  rw [hzero, ← iSup_mpvSubmodule_eq_bntMPSVectorSpan]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.mem_iSup_of_mem j ?_
  apply groundSpaceMap_mem_mpvSubmodule_of_isNBlkInjective_of_long_word_commutes
    (isNBlkInjective_of_wordTupleSpanTop A hSpan j) (by omega : 0 < N - 1)
    (by omega : N - 1 ≤ N)
  intro ω
  exact boundary_commutes_evalWord_of_cyclic_intertwining
    (A j) (fun i ↦ X i j) s (fun i a ↦ hStep i a j) ω 0

/-- The periodic parent kernel is the span of the block MPS vectors once the
interaction range exceeds a simultaneous injectivity length. Trace-preserving
normalization supplies the open-chain intersection property. This is the
normalized form of arXiv:2011.12127, Section IV.C, lines 2126--2129. -/
theorem ker_parentHamiltonian_toTensorFromBlocks_eq_of_wordTupleSpanTop_of_tracePreserving
    [Nonempty α] (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (hTP : ∀ j, ∑ a, (A j a)ᴴ * A j a = 1)
    {S L N : ℕ} (hS : 0 < S) (hSpan : WordTupleSpanTop A S)
    (hSL : S + 1 ≤ L) (hLN : L ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker
        (Matrix.toLin'
          (parentRingInteraction (toTensorFromBlocks (μ := μ) A) L N).hamiltonian) =
      bntMPSVectorSpan A N := by
  have hSpans : ∀ n ≥ S, WordTupleSpanTop A n := fun n hn ↦
    wordTupleSpanTop_of_ge_of_tracePreserving A hSpan hTP hn
  have hOpen : chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N ≤
      groundSpace (toTensorFromBlocks (μ := μ) A) N := by
    intro φ hφ
    apply contiguous_mem_groundSpace_toTensorFromBlocks μ A hμ hTP hSpans hSL hLN
    intro k hk τ
    rw [chainGroundSpace, ite_eq_left hLN] at hφ
    simp only [Submodule.mem_iInf, Submodule.mem_comap] at hφ
    rw [← cyclicRestrictₗ_eq_contiguousRestrictₗ
      (show (⟨k, by omega⟩ : Fin N).val + L ≤ N from hk)]
    exact hφ ⟨k, by omega⟩ τ
  refine le_antisymm ?_
    (bntMPSVectorSpan_le_ker_parentHamiltonian_toTensorFromBlocks μ A hμ (by omega) hLN)
  intro ψ hψ
  apply mem_bntMPSVectorSpan_of_cyclic_openBoundary A (by omega)
    (hSpans (N - 1) (by omega)) ψ
  intro i
  have hcyclic := cyclicTranslateState_mem_chainGroundSpace
    (toTensorFromBlocks (μ := μ) A) hLN i
    (ker_hamiltonian_parentRingInteraction_le_chainGroundSpace _ (by omega) hLN hψ)
  obtain ⟨X, hX⟩ := hOpen hcyclic
  refine ⟨fun j ↦ (μ j) ^ N • Matrix.finSigmaDiagonalBlock X j, ?_⟩
  rw [← hX]
  exact BlockSumGroundSpace.groundSpaceMap_toTensorFromBlocks_eq_sum_diagonalBlock μ A N X

end MPSTensor

end

section

open scoped BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {dim : Fin r → ℕ} [Nonempty α]
    [∀ j, NeZero (dim j)]

omit [DecidableEq α] [Fintype α] [Nonempty α] in
/-- The one-step intersection property of a block sum: with
\(\mathcal S_m=\bigvee_jG_m(A_j)\) and a simultaneous word span at length \(n>0\),
\[
  \mathbb C^d\otimes\mathcal S_{n+1}\cap\mathcal S_{n+1}\otimes\mathbb C^d
    =\mathcal S_{n+2}.
\]
No normalization of the blocks is assumed: primitive normalization preserves every local
space. Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 12, proof lines 1430--1452. -/
theorem iSup_groundSpace_eq_restriction_intersection_of_wordTupleSpanTop [Finite α]
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {n : ℕ} (hn : 0 < n) (hSpan : WordTupleSpanTop A n) :
    ((⨅ b, (⨆ j, groundSpace (A j) (n + 1)).comap (restrictLastₗ b)) ⊓
      (⨅ a, (⨆ j, groundSpace (A j) (n + 1)).comap (restrictFirstₗ a))) =
      ⨆ j, groundSpace (A j) (n + 2) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  obtain ⟨B, ρ, hP, _hρ, hSpanB, hGS, _hBNT⟩ :=
    exists_hasComplementaryFixedPointGap_family_of_wordTupleSpanTop A hn hSpan
  simp only [hGS]
  exact iSup_groundSpace_eq_restriction_intersection_of_tracePreserving B hSpanB
    fun j ↦ (hP j).norm

omit [DecidableEq α] [Fintype α] in
/-- The periodic local constraints have exactly the span of the component
MPS vectors as their ground space once the interaction range exceeds the
supplied simultaneous injectivity length. Source: CPGSV21,
arXiv:2011.12127, Section IV.C, lines 2126--2129. The interaction range on
\(S+1\) sites is that of the normal-tensor theorem at lines 2087--2094; the
closure argument at lines 2078--2079 allows larger interactions. -/
theorem chainGroundSpace_toTensorFromBlocks_eq_of_wordTupleSpanTop [Finite α]
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S L N : ℕ}
    (hS : 0 < S) (hSpan : WordTupleSpanTop A S)
    (hSL : S + 1 ≤ L) (hLN : L ≤ N) :
    chainGroundSpace (toTensorFromBlocks (μ := μ) A) L N =
      bntMPSVectorSpan A N := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨B, ρ, hP, _hρ, hSpanB, hHam, hBNT⟩ :=
    exists_hasComplementaryFixedPointGap_family_parentHamiltonian_eq_of_wordTupleSpanTop
      μ A hμ hS hSpan
  have : NeZero N := ⟨by omega⟩
  rw [← ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace _ (by omega) hLN,
    parentRingInteraction_eq_of_parentInteraction_eq (hHam L) N, hBNT]
  exact ker_parentHamiltonian_toTensorFromBlocks_eq_of_wordTupleSpanTop_of_tracePreserving
    μ B hμ (fun j ↦ (hP j).norm) hS hSpanB hSL hLN

/-- The canonical periodic parent Hamiltonian has precisely the component
MPS span as its kernel, including at the minimal ring length \(S+1\).
Source: CPGSV21, arXiv:2011.12127, Section IV.C, lines 2126--2129. -/
theorem ker_parentHamiltonian_toTensorFromBlocks_eq_of_wordTupleSpanTop
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S L N : ℕ}
    (hS : 0 < S) (hSpan : WordTupleSpanTop A S)
    (hSL : S + 1 ≤ L) (hLN : L ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker
      (Matrix.toLin'
        (parentRingInteraction (toTensorFromBlocks (μ := μ) A) L N).hamiltonian) =
      bntMPSVectorSpan A N := by
  rw [ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace _ (by omega) hLN]
  exact chainGroundSpace_toTensorFromBlocks_eq_of_wordTupleSpanTop μ A hμ hS hSpan hSL hLN

/-- The ground-space spanning clause of arXiv:1606.00608, Definition 3.9, for a
weighted block sum at every interaction range exceeding a supplied simultaneous
injectivity length. At \(S=1\) this is the nearest-neighbor statement. -/
theorem hasParentHamiltonianGroundSpaceSpanning_toTensorFromBlocks_of_wordTupleSpanTop
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S L : ℕ}
    (hS : 0 < S) (hSpan : WordTupleSpanTop A S) (hSL : S + 1 ≤ L) :
    HasParentHamiltonianGroundSpaceSpanning (toTensorFromBlocks (μ := μ) A) L A :=
  fun _ hN ↦ ker_parentHamiltonian_toTensorFromBlocks_eq_of_wordTupleSpanTop
    μ A hμ hS hSpan hSL hN.le

open scoped Matrix ComplexOrder in
/-- **PGVWC07, Theorem 12** (`2blocks.2`). For pairwise inequivalent blocks in the source
normalization (unital, with a positive definite fixed point of the dual map, irreducible),
each injective at length \(L_0\), every interaction range exceeding
\(\max(L_0,3(b-1)(L_0+1))\) has the span of the block MPS vectors as the kernel of its
parent Hamiltonian, on every ring at least as long as the interaction range.

The source states the range \(3(b-1)(L_0+1)+1\) for \(b\ge2\) blocks, where it exceeds
\(L_0\), and asks for \(N\ge L+L_0\) sites; the maximum also covers a single block.
Source: arXiv:quant-ph/0608197, lines 1424--1456. -/
theorem ker_parentHamiltonian_toTensorFromBlocks_eq_of_isNBlkInjective
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (hUnital : ∀ j, ∑ a, A j a * (A j a)ᴴ = 1)
    (hDual : ∀ j, ∃ Λ : Matrix (Fin (dim j)) (Fin (dim j)) ℂ, Λ.PosDef ∧
      Kraus.mapLM (ι := α) (n := Fin (dim j)) (fun a ↦ (A j a)ᴴ) Λ = Λ)
    (hIrr : ∀ j, Kraus.IsIrreducibleFamily (A j))
    {L₀ L N : ℕ} (hL₀ : 0 < L₀) (hC1 : ∀ j, Kraus.IsNBlkInjective (A j) L₀)
    (hDistinct : BlocksNotGaugePhaseEquiv A)
    (hRange : max L₀ (3 * (r - 1) * (L₀ + 1)) + 1 ≤ L) (hLN : L ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker
      (Matrix.toLin'
        (parentRingInteraction (toTensorFromBlocks (μ := μ) A) L N).hamiltonian) =
      bntMPSVectorSpan A N :=
  ker_parentHamiltonian_toTensorFromBlocks_eq_of_wordTupleSpanTop μ A hμ
    (lt_of_lt_of_le hL₀ (le_max_left _ _))
    (wordTupleSpanTop_of_ge_of_isNBlkInjective A (fun j ↦ NeZero.pos (dim j)) hUnital hDual
      hIrr hL₀ hC1 hDistinct le_rfl) hRange hLN

/-- Any positive local terms with the prescribed parent kernels have the
same periodic ground space. The terms need not be orthogonal projections.
Source: CPGSV21, arXiv:2011.12127, the parent-Hamiltonian definition at
lines 1995--2007 and the block-injective conclusion at lines 2126--2129. -/
theorem ker_sum_eq_bntMPSVectorSpan_of_wordTupleSpanTop
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S L N : ℕ}
    (hS : 0 < S) (hSpan : WordTupleSpanTop A S)
    (hSL : S + 1 ≤ L) (hLN : L ≤ N)
    (H : Fin N → EuclideanSpace ℂ (Fin N → α) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → α))
    (hH : ∀ i, (H i).IsPositive)
    (hker : haveI : NeZero N := ⟨by omega⟩; ∀ i, LinearMap.ker (H i) = LinearMap.ker
      (Matrix.toEuclideanLin ((parentRingInteraction (toTensorFromBlocks μ A) L N).term i))) :
    LinearMap.ker (∑ i, H i) = (bntMPSVectorSpan A N).map
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α N)).symm.toLinearMap := by
  have : NeZero N := ⟨by omega⟩
  have hEq : LinearMap.ker (∑ i, H i) = LinearMap.ker
      (Matrix.toEuclideanLin (parentRingInteraction (toTensorFromBlocks μ A) L N).hamiltonian) := by
    rw [ManyBody.Interaction.hamiltonian, map_sum, WeightedPositiveKernel.ker_sum_eq_iInf hH,
      WeightedPositiveKernel.ker_sum_eq_iInf (fun i ↦ Matrix.isPositive_toEuclideanLin_iff.mpr
        (posSemidef_parentRingInteraction_term _ _ i))]
    simp only [hker]
  rw [hEq, ← ManyBody.groundSpace_zero,
    groundSpace_hamiltonian_parentRingInteraction_eq_map_ker,
    ker_parentHamiltonian_toTensorFromBlocks_eq_of_wordTupleSpanTop μ A hμ hS hSpan hSL hLN]

end MPSTensor

end
