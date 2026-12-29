/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Analysis.Matrix.Order

/-!
# Cut rank of a translation-invariant canonical form

**Source.** Pérez-García, Verstraete, Wolf, Cirac 2007 (arXiv:quant-ph/0608197),
`Papers/quant-ph_0608197/MPSarchive.tex` lines 1320–1326 (the state of a canonical form is
the sum of the weighted block states), lines 1346–1349 (the direct-sum lemma), and the proof
of the W-state corollary, lines 2187–2225: cutting a periodic canonical form with condition
C1 in each block into two pieces, each of length at least \(3(b-1)(L_0+1)\), the reduced
state of one piece has rank at least \(\sum_j D_j^2\).

**Formalized here.** The rank inequality of the claim at lines 2193–2204, in the form: if the
functions of the first piece obtained by fixing the second piece lie in a subspace \(V\),
then \(\sum_j D_j^2\le\dim V\). The simultaneous product span of the blocks that it assumes
holds at every length at least \(\max(L_0, 3(b-1)(L_0+1))\) by the direct-sum lemma,
`MPSTensor.wordTupleSpanTop_of_ge_of_isNBlkInjective`.

## Main results

* `MPSTensor.blockTracePairing_range_le_of_forall_mem` — simultaneous spanning on one side
  places the entire block trace-pairing image in the cut row space.
* `MPSTensor.sq_dim_le_finrank_of_forall_mem` — the one-block lower bound
  \(D_j^2\le\dim V\), requiring individual injectivity on the short side only.
* `MPSTensor.sum_sq_dim_le_finrank_of_forall_mem` — the cut-rank lower bound
  \(\sum_j D_j^2\le\dim V\).

## References

- [arXiv:quant-ph/0608197](https://arxiv.org/abs/quant-ph/0608197) -- Pérez-García,
  Verstraete, Wolf, Cirac, *Matrix Product State Representations*
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace MPSTensor

variable {α : Type*}

/-- The linear map sending a tuple of block matrices \(\Delta\) to the function
\(\sigma\mapsto\sum_k\operatorname{tr}(\Delta_kA^k_\sigma)\) on words of length \(R\). -/
noncomputable def blockTracePairing {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (R : ℕ) :
    ((k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ) →ₗ[ℂ]
      ((Fin R → α) → ℂ) where
  toFun Δ σ := ∑ k, Matrix.trace (Δ k * Kraus.evalWord (A k) (List.ofFn σ))
  map_add' Δ Δ' := by
    funext σ
    simp [Matrix.add_mul, Matrix.trace_add, Finset.sum_add_distrib]
  map_smul' c Δ := by
    funext σ
    simp [Matrix.trace_smul, Finset.mul_sum]

/-- Linear map from a complementary word tuple to the corresponding weighted
local state. It is defined on arbitrary tuples of boundary matrices. -/
noncomputable def weightedBlockBoundary {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (c : Fin r → ℂ) (R : ℕ) :
    ((j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ) →ₗ[ℂ] NSiteSpace α R :=
  LinearMap.lsum ℂ (fun j ↦ Matrix (Fin (dim j)) (Fin (dim j)) ℂ) ℂ
    (fun j ↦ c j • groundSpaceMap (A j) R)

/-- An isolated boundary in the complementary word span produces a local
vector in any subspace containing the cut columns. Only the selected block's
coefficient needs to be nonzero. This also works for periodic blocks. -/
theorem groundSpaceMap_mem_of_mem_span_wordTuple {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (c : Fin r → ℂ)
    {R S : ℕ} (V : Submodule ℂ (NSiteSpace α R))
    (hV : ∀ τ : Fin S → α,
      (fun σ : Fin R → α ↦ ∑ k, c k *
        Matrix.trace (Kraus.evalWord (A k) (List.ofFn σ) *
          Kraus.evalWord (A k) (List.ofFn τ))) ∈ V)
    (j : Fin r) (hc : c j ≠ 0) (X : Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hX : Pi.single j X ∈ Submodule.span ℂ (Set.range (wordTuple A S))) :
    groundSpaceMap (A j) R X ∈ V := by
  let T := weightedBlockBoundary A c R
  have hle : Submodule.span ℂ (Set.range (wordTuple A S)) ≤ V.comap T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨τ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    convert hV τ using 1
    funext σ
    simp [T, weightedBlockBoundary, LinearMap.lsum_apply, wordTuple]
  have h := Submodule.mem_comap.mp (hle hX)
  dsimp only [T, weightedBlockBoundary] at h
  rw [LinearMap.lsum_piSingle, LinearMap.smul_apply] at h
  exact (V.smul_mem_iff hc).mp h

/-- The long side of a cut suffices to express every block trace pairing as a
linear combination of rows of the cut matrix. This is the spanning step in the
W-state argument of arXiv:quant-ph/0608197, lines 2193--2204; it does not require
simultaneous injectivity on the short side. -/
theorem blockTracePairing_range_le_of_forall_mem {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (c : Fin r → ℂ) (hc : ∀ k, c k ≠ 0)
    {R R' : ℕ} (hR' : WordTupleSpanTop A R')
    (V : Submodule ℂ ((Fin R → α) → ℂ))
    (hV : ∀ τ : Fin R' → α,
      (fun σ : Fin R → α => ∑ k, c k *
        Matrix.trace (Kraus.evalWord (A k) (List.ofFn σ) *
          Kraus.evalWord (A k) (List.ofFn τ))) ∈ V) :
    LinearMap.range (blockTracePairing A R) ≤ V := by
  rintro _ ⟨X, rfl⟩
  have h : blockTracePairing A R X = ∑ j, groundSpaceMap (A j) R (X j) := by
    funext σ
    rw [Finset.sum_apply]
    change ∑ j, Matrix.trace (X j * Kraus.evalWord (A j) (List.ofFn σ)) = _
    simp_rw [groundSpaceMap_apply]
    exact Finset.sum_congr rfl fun j _ ↦ Matrix.trace_mul_comm _ _
  rw [h]
  exact V.sum_mem fun j _ ↦ groundSpaceMap_mem_of_mem_span_wordTuple A c V hV j (hc j)
    (X j) (by rw [hR']; exact Submodule.mem_top)

/-- Source: arXiv:quant-ph/0608197, proof of the W-state corollary, lines 2193–2222 (the
claim that the vectors \(|\Phi_{\alpha,\beta}\rangle\) and \(|\Psi_{\alpha,\beta}\rangle\),
\((\alpha,\beta)\in S\), are linearly independent, so that the reduced state of the first
\(R\) sites has rank at least \(\sum_jD_j^2\)).

Let the block words of lengths \(R\) and \(R'\) span the product of the block matrix
algebras, and let \(c_k\ne0\). If, for every word \(\tau\) of length \(R'\), the function
\(\sigma\mapsto\sum_kc_k\operatorname{tr}(A^k_\sigma A^k_\tau)\) of words of length \(R\) lies
in a subspace \(V\), then \(\sum_kD_k^2\le\dim V\). The span hypotheses are the source's
direct-sum lemma and condition C1 by blocks, supplied by
`wordTupleSpanTop_of_ge_of_isNBlkInjective`. -/
theorem sum_sq_dim_le_finrank_of_forall_mem [Finite α] {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (c : Fin r → ℂ) (hc : ∀ k, c k ≠ 0)
    {R R' : ℕ} (hR : WordTupleSpanTop A R) (hR' : WordTupleSpanTop A R')
    (V : Submodule ℂ ((Fin R → α) → ℂ))
    (hV : ∀ τ : Fin R' → α,
      (fun σ : Fin R → α => ∑ k, c k *
        Matrix.trace (Kraus.evalWord (A k) (List.ofFn σ) *
          Kraus.evalWord (A k) (List.ofFn τ))) ∈ V) :
    ∑ k, dim k ^ 2 ≤ Module.finrank ℂ V := by
  have : Fintype α := Fintype.ofFinite α
  classical
  set Ψ := blockTracePairing A R
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro Δ hΔ
    funext k
    exact block_matrices_eq_zero_of_wordTupleSpanTop_trace A hR Δ
      (fun σ => congrFun (LinearMap.mem_ker.mp hΔ) σ) k
  have hrange : LinearMap.range Ψ ≤ V :=
    blockTracePairing_range_le_of_forall_mem A c hc hR' V hV
  calc ∑ k, dim k ^ 2
      = Module.finrank ℂ ((k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ) := by
        rw [Module.finrank_pi_fintype]
        simp [Module.finrank_matrix, sq]
    _ = Module.finrank ℂ (LinearMap.range Ψ) := (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank ℂ V := Submodule.finrank_mono hrange

/-- A single block gives a cut-rank lower bound when only that block is injective
on the short side and all blocks span simultaneously on the long side.

This refines the two-sided simultaneous-spanning argument of
arXiv:quant-ph/0608197, lines 2193--2204. In contrast to the sum-of-squares bound,
only \(D_j^2\) dimensions must survive on the short side. -/
theorem sq_dim_le_finrank_of_forall_mem [Finite α] {r : ℕ} {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (c : Fin r → ℂ) (hc : ∀ k, c k ≠ 0)
    (j : Fin r) {R R' : ℕ} (hR : Kraus.IsNBlkInjective (A j) R)
    (hR' : WordTupleSpanTop A R')
    (V : Submodule ℂ ((Fin R → α) → ℂ))
    (hV : ∀ τ : Fin R' → α,
      (fun σ : Fin R → α => ∑ k, c k *
        Matrix.trace (Kraus.evalWord (A k) (List.ofFn σ) *
          Kraus.evalWord (A k) (List.ofFn τ))) ∈ V) :
    dim j ^ 2 ≤ Module.finrank ℂ V := by
  rw [← groundSpace_finrank_eq_of_isNBlkInjective hR]
  apply Submodule.finrank_mono
  rintro _ ⟨X, rfl⟩
  exact groundSpaceMap_mem_of_mem_span_wordTuple A c V hV j (hc j) X
    (by rw [hR']; exact Submodule.mem_top)

end MPSTensor
