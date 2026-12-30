/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import QICLean.Algebra.Matrix.TraceFormDuality

/-!
# Boundary decompositions for block intersections

When the word tuples of finitely many blocks span the product of the full matrix algebras,
the local ground spaces of the blocks are independent, and trace pairings with the words
determine the boundary matrix of every block.

## References

* arXiv:quant-ph/0608197, Theorem 12, proof lines 1430--1452.
* [Cirac--Perez-Garcia--Schuch--Verstraete 2021], Section IV.C.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*}

/-- It suffices to isolate each block's own words, even if they do not span its
full matrix algebra. This version applies to genuinely periodic tensors. -/
theorem groundSpace_iSupIndep_of_mem_span_wordTuple
    {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) {n : ℕ}
    (hSpan : ∀ (j : Fin r) (σ : Fin n → α),
      Pi.single j (wordTuple A n σ j) ∈ Submodule.span ℂ (Set.range (wordTuple A n))) :
    iSupIndep fun j : Fin r ↦ groundSpace (A j) n := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s φ hφ hsum j hj
  choose! X hX using fun i hi ↦ LinearMap.mem_range.mp (hφ i hi)
  let T := Matrix.piTraceForm (fun i : Fin r ↦ Fin (dim i)) (fun i ↦ if i ∈ s then X i else 0)
  have hle : Submodule.span ℂ (Set.range (wordTuple A n)) ≤ LinearMap.ker T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    dsimp only [T]
    rw [Matrix.piTraceForm_apply]
    rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [hi]]
    refine Eq.trans ?_ ((Finset.sum_apply w s φ).symm.trans (congrFun hsum w))
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_left hi, Matrix.trace_mul_comm, ← hX i hi, groundSpaceMap_apply]
    rfl
  funext σ
  have h := LinearMap.mem_ker.mp (hle (hSpan j σ))
  dsimp only [T] at h
  rw [Matrix.piTraceForm_apply, Finset.sum_eq_single j] at h
  · rw [Pi.single_eq_same, ite_eq_left hj, Matrix.trace_mul_comm] at h
    rw [← hX j hj, groundSpaceMap_apply]
    exact h
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

/-- A common product span makes the local block spaces an internal direct sum.

Suppose
\[
  \operatorname{span}\{(A^1_w,\ldots,A^r_w): |w|=n\}
  =
  \prod_j M_{D_j}(\mathbb C).
\]
If \(\phi_j\in G_n(A^j)\) and \(\sum_j\phi_j=0\), write
\[
  \phi_j(\sigma)=\operatorname{tr}(A^j_\sigma X_j).
\]
Then, for every word \(w\) of length \(n\),
\[
  \sum_j\operatorname{tr}(X_jA^j_w)=0.
\]
The product span and nondegeneracy of the product trace pairing force
\(X_j=0\) for every \(j\), hence \(\phi_j=0\). -/
theorem groundSpace_iSupIndep_of_wordTupleSpanTop
    {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {n : ℕ} (hSpan : WordTupleSpanTop A n) :
    iSupIndep fun j : Fin r => groundSpace (A j) n := by
  exact groundSpace_iSupIndep_of_mem_span_wordTuple A
    fun _ _ ↦ by rw [hSpan]; exact Submodule.mem_top

/-- Equality of block matrices from equality of their trace pairings against a
common word family.

If the blockwise word tuples of length \(n\) span the product matrix algebra,
and if, for every length-\(n\) word \(w\),
\[
  \sum_j\operatorname{tr}(X_jA^j_w)
  =
  \sum_j\operatorname{tr}(Y_jA^j_w)
\]
then \(X_j=Y_j\) for every block \(j\). -/
theorem block_matrices_eq_of_wordTupleSpanTop_trace
    {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {n : ℕ} (hSpan : WordTupleSpanTop A n)
    (X Y : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hTrace : ∀ w : Fin n → α,
      (∑ j : Fin r, Matrix.trace (X j * Kraus.evalWord (A j) (List.ofFn w))) =
      (∑ j : Fin r, Matrix.trace (Y j * Kraus.evalWord (A j) (List.ofFn w)))) :
    ∀ j : Fin r, X j = Y j := by
  intro j
  have hzero := block_matrices_eq_zero_of_wordTupleSpanTop_trace A hSpan
    (fun k => X k - Y k) (by
      intro w
      simpa [Matrix.sub_mul, Matrix.trace_sub, Finset.sum_sub_distrib, sub_eq_zero]
        using sub_eq_zero.mpr (hTrace w)) j
  exact sub_eq_zero.mp hzero

end MPSTensor
