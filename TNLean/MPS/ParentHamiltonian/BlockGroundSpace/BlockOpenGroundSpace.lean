/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.Tensor.GroundSpace.CyclicWindow
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BlockIntersectionBoundaryDecomposition
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian

/-!
# Open-chain ground spaces for a direct sum of blocks

Suppose the tuples of words of a positive length \(S\) of finitely many blocks span the
product of the full matrix algebras. The sum of the boundary-condition spaces of the
blocks then has the intersection property, and iterating it identifies the kernel of the
open-chain parent Hamiltonian of every range \(R\ge S+1\), on every chain of \(N\ge R\)
sites, with the boundary-condition space of the weighted direct sum.

The argument is the open-segment part of PGVWC07, arXiv:quant-ph/0608197, Theorem 12, proof
lines 1430--1454, and of arXiv:2011.12127, Section IV.C, lines 2114--2129; it is the
finite-volume ground-space input in Nachtergaele, arXiv:cond-mat/9410110, equations
(3.12)--(3.16). No normalization of the blocks is used: the word span itself supplies
matrices \(R_b\) with \(\sum_bR_bA_b=\mathbb 1\).

## Main results

* `MPSTensor.iSup_groundSpace_eq_restriction_intersection_of_wordTupleSpanTop`: the one-step
  intersection property.
* `MPSTensor.contiguous_mem_groundSpace_toTensorFromBlocks`: local constraints on all windows
  determine the boundary-condition space.
* `MPSTensor.ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_of_wordTupleSpanTop`:
  the kernel of the open-chain parent Hamiltonian.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} {r : ℕ} {dim : Fin r → ℕ}

/-- The letters of a tensor whose words of a positive length span the full matrix algebra
have a common left inverse: there are matrices \(R_b\) with \(\sum_bR_bA_b=\mathbb 1\). -/
theorem exists_sum_mul_eq_one_of_isNBlkInjective [Fintype α] {D S : ℕ}
    (A : MPTensor α (Fin D)) (hS : 0 < S) (hA : Kraus.IsNBlkInjective A S) :
    ∃ R : α → Matrix (Fin D) (Fin D) ℂ, ∑ b, R b * A b = 1 := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.mpr hS
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    (hA.span_eq_top ▸ Submodule.mem_top :
      (1 : Matrix (Fin D) (Fin D) ℂ) ∈
        Submodule.span ℂ (Set.range fun w : Fin (n + 1) → α ↦ Kraus.evalWord A (List.ofFn w)))
  refine ⟨fun b ↦ ∑ w : Fin n → α,
    c (Fin.snoc w b) • Kraus.evalWord A (List.ofFn w), ?_⟩
  rw [← hc, ← (Fin.snocEquiv fun _ ↦ α).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  change _ = c (Fin.snoc w b) • Kraus.evalWord A (List.ofFn (Fin.snoc w b : Fin (n + 1) → α))
  rw [List.ofFn_succ', List.concat_eq_append, Kraus.evalWord_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Kraus.evalWord_cons, Kraus.evalWord_nil,
    Matrix.mul_one, Matrix.smul_mul]

/-- The one-step intersection property of a block sum: with
\(\mathcal S_m=\bigvee_jG_m(A_j)\) and a simultaneous word span at length \(n>0\),
\[
  \mathbb C^d\otimes\mathcal S_{n+1}\cap\mathcal S_{n+1}\otimes\mathbb C^d
    =\mathcal S_{n+2}.
\]
The compatibility relation \(A^j_bC^j_a=D^j_bA^j_a\) of the two boundary matrices, multiplied
by a left inverse \(R^j_b\) of the letters and summed over \(b\), gives
\(C^j_a=(\sum_bR^j_bD^j_b)A^j_a\).
Source: PGVWC07, arXiv:quant-ph/0608197, Theorem 12, proof lines 1430--1452.

**Local fix (missing adjoint):** in the source normalization the printed
\(E=\sum_aC_aA_a\) must read \(\sum_aC_aA_a^\dagger\); see
`docs/paper-gaps/cpgsv21_block_diagonal_parent_ground_space.tex`. -/
theorem iSup_groundSpace_eq_restriction_intersection_of_wordTupleSpanTop [Finite α]
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {n : ℕ} (hn : 0 < n) (hSpan : WordTupleSpanTop A n) :
    ((⨅ b, (⨆ j, groundSpace (A j) (n + 1)).comap (restrictLastₗ b)) ⊓
      (⨅ a, (⨆ j, groundSpace (A j) (n + 1)).comap (restrictFirstₗ a))) =
      ⨆ j, groundSpace (A j) (n + 2) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  refine le_antisymm (fun ψ hψ ↦ ?_) (iSup_le fun j ↦ le_inf ?_ ?_)
  · obtain ⟨C, Dmat, hψ', hCoeff⟩ := pgvwc07_trace_decompositions_of_iSup_restrictions A ψ
      (fun b ↦ (Submodule.mem_iInf _).mp hψ.1 b) (fun a ↦ (Submodule.mem_iInf _).mp hψ.2 a)
    have hCompat := pgvwc07_blockwise_compatibility_of_trace_decomposition
      A hSpan C Dmat hCoeff
    choose R hR using fun j ↦ exists_sum_mul_eq_one_of_isNBlkInjective (A j) hn
      (isNBlkInjective_of_wordTupleSpanTop A hSpan j)
    rw [hψ']
    refine pgvwc07_sum_leftBoundaryComponents_mem_iSup_groundSpace A C
      (fun j ↦ ∑ b, R j b * Dmat j b) n fun j a b ↦ ?_
    calc A j b * C j a = A j b * ((∑ b', R j b' * A j b') * C j a) := by rw [hR, one_mul]
      _ = A j b * (∑ b', R j b' * Dmat j b') * A j a := by
        simp_rw [Finset.sum_mul, Matrix.mul_assoc, hCompat, ← Matrix.mul_assoc,
          ← Finset.sum_mul, Matrix.mul_assoc]
  · exact le_iInf fun b ψ hψ ↦ Submodule.mem_iSup_of_mem j
      (groundSpace_inLeftGround (A j) (n + 1) hψ b)
  · exact le_iInf fun a ψ hψ ↦ Submodule.mem_iSup_of_mem j
      (groundSpace_inRightGround (A j) (n + 1) hψ a)

/-- Contiguous local constraints determine the full boundary-condition space of a weighted
direct sum whose word tuples of length \(S>0\) span the full product algebra, for every
interaction range at least \(S+1\). This is the open-segment iteration in PGVWC07,
Theorem 12, lines 1430--1454. -/
theorem contiguous_mem_groundSpace_toTensorFromBlocks [Finite α]
    [Nonempty α] (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S L N : ℕ} (hS : 0 < S) (hSpan : WordTupleSpanTop A S)
    (hL : S + 1 ≤ L) (hLN : L ≤ N) {ψ : NSiteSpace α N}
    (hwindow : ∀ s : ℕ, s + L ≤ N → ∀ τ : Fin N → α,
      contiguousRestrictₗ s L τ ψ ∈
        groundSpace (toTensorFromBlocks (μ := μ) A) L) :
    ψ ∈ groundSpace (toTensorFromBlocks (μ := μ) A) N := by
  have : Fintype α := Fintype.ofFinite α
  classical
  apply contiguous_mem_of_restriction_intersection_submodules
    (fun M ↦ groundSpace (toTensorFromBlocks (μ := μ) A) M)
    (by omega : 0 < L) hLN ?_ hwindow
  rintro (_ | n) hM
  · omega
  · simpa only [groundSpace_toTensorFromBlocks_eq_iSup μ A hμ] using
      iSup_groundSpace_eq_restriction_intersection_of_wordTupleSpanTop A (by omega)
        (wordTupleSpanTop_of_ge A hS hSpan (by omega : S ≤ n))

/-- At every range exceeding a simultaneous injectivity length \(S>0\) of the blocks, the
kernel of the Hamiltonian of the parent interaction on the open chain is the full
boundary-condition space of the weighted direct sum. The blocks need no normalization.
Source: PGVWC07, Theorem 12, proof lines 1430--1454; arXiv:2011.12127, Section IV.C,
lines 2114--2129; Nachtergaele, arXiv:cond-mat/9410110, equations (3.12)--(3.16). -/
theorem ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_of_wordTupleSpanTop
    [Fintype α] [DecidableEq α]
    [Nonempty α] (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S R N : ℕ} (hS : 0 < S)
    (hSpan : WordTupleSpanTop A S) (hR : S + 1 ≤ R) (hRN : R ≤ N) :
    LinearMap.ker (Matrix.toEuclideanLin
      (parentChainInteraction (toTensorFromBlocks μ A) R N).hamiltonian) =
      ((groundSpace (toTensorFromBlocks μ A) N).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap) := by
  apply le_antisymm ?_ (map_groundSpace_le_ker_hamiltonian_parentChainInteraction _ R N)
  exact fun v hv ↦ (mem_map_groundSpace_iff _ N v).mpr
    (contiguous_mem_groundSpace_toTensorFromBlocks μ A hμ hS hSpan hR hRN fun s hs τ ↦
      contiguousRestrictₗ_mem_groundSpace_of_mem_ker_hamiltonian_parentChainInteraction _ hv
        s hs τ)

end MPSTensor
