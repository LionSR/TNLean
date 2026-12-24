/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.LinearAlgebra.DFinsupp
public import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty
public import TNLean.MPS.Tensor.Physical.Blocking
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge

/-!
# Boundary decompositions for block intersections

The left-boundary trace decomposition, direct-sum independence, and the blockwise
compatibility \(A_bC_a=D_bA_a\) of the two boundary matrices, used in the block-diagonal
parent-Hamiltonian intersection argument.

## References

* arXiv:quant-ph/0608197, Theorem 12, proof lines 1430--1452.
* [Cirac--Perez-Garcia--Schuch--Verstraete 2021], Section IV.C.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The left-boundary summand in the source block-diagonal intersection proof:
\[
  \sigma\longmapsto
  \operatorname{tr}(A_{\sigma_{n+2}} C_{\sigma_1}
    A_{\sigma_2}\cdots A_{\sigma_{n+1}}).
\]
-/
noncomputable def pgvwc07LeftBoundaryComponent
    (A : MPTensor α (Fin D)) (C : α → Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    NSiteSpace α (n + 2) :=
  fun σ => Matrix.trace
    (A (σ (Fin.last (n + 1))) * C (σ 0) *
      Kraus.evalWord A (List.ofFn (Fin.tail (Fin.init σ))))

omit [DecidableEq α] [Fintype α] in
/-- Fixing the first physical index in the source left-boundary summand gives the
usual ground-space parametrization with boundary matrix \(C_a\). -/
theorem restrictFirst_pgvwc07LeftBoundaryComponent [Finite α]
    (A : MPTensor α (Fin D)) (C : α → Matrix (Fin D) (Fin D) ℂ)
    (n : ℕ) (a : α) :
    restrictFirst (pgvwc07LeftBoundaryComponent A C n) a =
      groundSpaceMap A (n + 1) (C a) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext σ
  have hσ :
      σ = Fin.snoc (Fin.init σ) (σ (Fin.last n)) := by
    exact (Fin.snoc_init_self σ).symm
  have hinit :
      (Fin.init (Fin.cons a σ : Fin (n + 2) → α) : Fin (n + 1) → α) =
        (Fin.cons a (Fin.init σ : Fin n → α) : Fin (n + 1) → α) := by
    ext k
    cases k using Fin.cases with
    | zero => simp [Fin.init, Fin.cons]
    | succ k => simp [Fin.init, Fin.cons]
  have htail :
      (Fin.tail
        (Fin.init (Fin.cons a σ : Fin (n + 2) → α) : Fin (n + 1) → α) :
          Fin n → α) =
        (Fin.init σ : Fin n → α) := by
    rw [hinit]
    exact @Fin.tail_cons n (fun _ => α) a (Fin.init σ : Fin n → α)
  have hlast :
      (Fin.cons a σ : Fin (n + 2) → α) (Fin.last (n + 1)) = σ (Fin.last n) := by
    change (Fin.cons a σ : Fin (n + 2) → α) (Fin.succ (Fin.last n)) =
      σ (Fin.last n)
    rw [Fin.cons_succ]
  have hfirst : (Fin.cons a σ : Fin (n + 2) → α) 0 = a := by
    rw [Fin.cons_zero]
  simp only [restrictFirst_apply, pgvwc07LeftBoundaryComponent, groundSpaceMap_apply,
    htail, hlast, hfirst]
  rw [hσ, evalWord_ofFn_snoc]
  simp only [Fin.snoc_last, Fin.init_snoc]
  calc
    Matrix.trace (A (σ (Fin.last n)) * C a * Kraus.evalWord A (List.ofFn (Fin.init σ)))
        = Matrix.trace ((A (σ (Fin.last n)) * C a) *
            Kraus.evalWord A (List.ofFn (Fin.init σ))) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (Kraus.evalWord A (List.ofFn (Fin.init σ)) *
        (A (σ (Fin.last n)) * C a)) := by rw [Matrix.trace_mul_comm]
    _ = Matrix.trace (Kraus.evalWord A (List.ofFn (Fin.init σ)) *
        A (σ (Fin.last n)) * C a) := by rw [Matrix.mul_assoc]

omit [DecidableEq α] [Fintype α] in
/-- Boundary form of a ground-space vector after fixing the final physical index. -/
theorem groundSpaceMap_snoc_trace_boundary [Finite α]
    (A : MPTensor α (Fin D)) {n : ℕ} (X : Matrix (Fin D) (Fin D) ℂ)
    (w : Fin n → α) (b : α) :
    groundSpaceMap A (n + 1) X (Fin.snoc w b) =
      Matrix.trace ((A b * X) * Kraus.evalWord A (List.ofFn w)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  simp only [groundSpaceMap_apply, evalWord_ofFn_snoc]
  calc
    Matrix.trace (Kraus.evalWord A (List.ofFn w) * A b * X)
        = Matrix.trace (Kraus.evalWord A (List.ofFn w) * (A b * X)) := by
            rw [Matrix.mul_assoc]
    _ = Matrix.trace ((A b * X) * Kraus.evalWord A (List.ofFn w)) := by
            rw [Matrix.trace_mul_comm]

omit [DecidableEq α] [Fintype α] in
/-- Boundary form of a ground-space vector after fixing the initial physical index. -/
theorem groundSpaceMap_cons_trace_boundary [Finite α]
    (A : MPTensor α (Fin D)) {n : ℕ} (X : Matrix (Fin D) (Fin D) ℂ)
    (a : α) (w : Fin n → α) :
    groundSpaceMap A (n + 1) X (Fin.cons a w) =
      Matrix.trace ((X * A a) * Kraus.evalWord A (List.ofFn w)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  simp only [groundSpaceMap_apply, evalWord_ofFn_cons]
  calc
    Matrix.trace (A a * Kraus.evalWord A (List.ofFn w) * X)
        = Matrix.trace ((A a * Kraus.evalWord A (List.ofFn w)) * X) := by
            rw [Matrix.mul_assoc]
    _ = Matrix.trace (X * (A a * Kraus.evalWord A (List.ofFn w))) := by
            rw [Matrix.trace_mul_comm]
    _ = Matrix.trace ((X * A a) * Kraus.evalWord A (List.ofFn w)) := by
            rw [Matrix.mul_assoc]

omit [DecidableEq α] [Fintype α] in
/-- The left-boundary summand is a ground-space vector once the boundary
identity \(A_bC_a=A_bEA_a\) holds. -/
theorem pgvwc07LeftBoundaryComponent_eq_groundSpaceMap [Finite α]
    (A : MPTensor α (Fin D)) (C : α → Matrix (Fin D) (Fin D) ℂ)
    (E : Matrix (Fin D) (Fin D) ℂ) (n : ℕ)
    (hACE : ∀ a b : α, A b * C a = A b * E * A a) :
    pgvwc07LeftBoundaryComponent A C n = groundSpaceMap A (n + 2) E := by
  classical
  have : Fintype α := Fintype.ofFinite α
  ext σ
  let M := Kraus.evalWord A (List.ofFn (Fin.tail (Fin.init σ)))
  let a := σ 0
  let b := σ (Fin.last (n + 1))
  have hEvalInit :
      Kraus.evalWord A (List.ofFn (Fin.init σ)) = A a * M := by
    have hinit : Fin.cons a (Fin.tail (Fin.init σ)) = Fin.init σ := by
      dsimp [a]
      exact Fin.cons_self_tail (Fin.init σ)
    rw [← hinit]
    exact evalWord_ofFn_cons A a (Fin.tail (Fin.init σ))
  have hEval :
      Kraus.evalWord A (List.ofFn σ) = (A a * M) * A b := by
    have hσ : Fin.snoc (Fin.init σ) b = σ := by
      simp [b]
    rw [← hσ]
    calc
      Kraus.evalWord A (List.ofFn (Fin.snoc (Fin.init σ) b))
          = Kraus.evalWord A (List.ofFn (Fin.init σ)) * A b :=
              evalWord_ofFn_snoc A (Fin.init σ) b
      _ = (A a * M) * A b := by rw [hEvalInit]
  change Matrix.trace (A b * C a * M) =
    Matrix.trace (Kraus.evalWord A (List.ofFn σ) * E)
  rw [hEval]
  calc
    Matrix.trace (A b * C a * M)
        = Matrix.trace ((A b * E * A a) * M) := by
            rw [hACE a b]
    _ = Matrix.trace ((A b * E) * (A a * M)) := by
            rw [Matrix.mul_assoc]
    _ = Matrix.trace ((A a * M) * (A b * E)) := by
            rw [Matrix.trace_mul_comm]
    _ = Matrix.trace (((A a * M) * A b) * E) := by
            rw [← Matrix.mul_assoc]

omit [DecidableEq α] [Fintype α] in
/-- The left-boundary summand belongs to \(G_{n+2}(A)\) once the
boundary identity \(A_bC_a=A_bEA_a\) holds. -/
theorem pgvwc07LeftBoundaryComponent_mem_groundSpace [Finite α]
    (A : MPTensor α (Fin D)) (C : α → Matrix (Fin D) (Fin D) ℂ)
    (E : Matrix (Fin D) (Fin D) ℂ) (n : ℕ)
    (hACE : ∀ a b : α, A b * C a = A b * E * A a) :
    pgvwc07LeftBoundaryComponent A C n ∈ groundSpace A (n + 2) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [pgvwc07LeftBoundaryComponent_eq_groundSpaceMap A C E n hACE]
  rw [groundSpace, LinearMap.mem_range]
  exact ⟨E, rfl⟩

omit [DecidableEq α] [Fintype α] in
/-- A finite sum of source left-boundary summands lies in the supremum of the
corresponding block ground spaces. -/
theorem pgvwc07_sum_leftBoundaryComponents_mem_iSup_groundSpace [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (C : (j : Fin r) → α → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (E : (j : Fin r) → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (n : ℕ)
    (hACE : ∀ j : Fin r, ∀ a b : α,
      A j b * C j a = A j b * E j * A j a) :
    (∑ j : Fin r, pgvwc07LeftBoundaryComponent (A j) (C j) n) ∈
      ⨆ j : Fin r, groundSpace (A j) (n + 2) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.mem_iSup_of_mem j
    (pgvwc07LeftBoundaryComponent_mem_groundSpace (A j) (C j) (E j) n (hACE j))

omit [DecidableEq α] [Fintype α] in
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
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s φ hφ hsum j hj
  have hMatrix : ∀ i : Fin r, i ∈ s →
      ∃ X : Matrix (Fin (dim i)) (Fin (dim i)) ℂ,
        groundSpaceMap (A i) n X = φ i := by
    intro i hi
    simpa [groundSpace] using hφ i hi
  let X : (i : Fin r) → Matrix (Fin (dim i)) (Fin (dim i)) ℂ :=
    fun i => if hi : i ∈ s then Classical.choose (hMatrix i hi) else 0
  have hX : ∀ i : Fin r, ∀ hi : i ∈ s, groundSpaceMap (A i) n (X i) = φ i := by
    intro i hi
    dsimp [X]
    rw [dite_eq_left hi]
    exact Classical.choose_spec (hMatrix i hi)
  have hsum_all : (∑ i : Fin r, groundSpaceMap (A i) n (X i)) = 0 := by
    calc
      (∑ i : Fin r, groundSpaceMap (A i) n (X i))
          = s.sum (fun i => groundSpaceMap (A i) n (X i)) := by
              symm
              apply Finset.sum_subset (Finset.subset_univ s)
              intro i _ hi
              simp [X, hi]
      _ = s.sum φ := by
              exact Finset.sum_congr rfl fun i hi => hX i hi
      _ = 0 := by simpa using hsum
  have hTraceEval : ∀ w : Fin n → α,
      (∑ i : Fin r, Matrix.trace (Kraus.evalWord (A i) (List.ofFn w) * X i)) = 0 := by
    intro w
    simpa [groundSpaceMap_apply] using congrFun hsum_all w
  have hTrace : ∀ w : Fin n → α,
      (∑ i : Fin r, Matrix.trace (X i * Kraus.evalWord (A i) (List.ofFn w))) = 0 := by
    intro w
    calc
      (∑ i : Fin r, Matrix.trace (X i * Kraus.evalWord (A i) (List.ofFn w)))
          = ∑ i : Fin r, Matrix.trace (Kraus.evalWord (A i) (List.ofFn w) * X i) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              exact Matrix.trace_mul_comm (X i) (Kraus.evalWord (A i) (List.ofFn w))
      _ = 0 := hTraceEval w
  have hXzero : X j = 0 :=
    block_matrices_eq_zero_of_wordTupleSpanTop_trace A hSpan X hTrace j
  calc
    φ j = groundSpaceMap (A j) n (X j) := (hX j hj).symm
    _ = 0 := by simp [hXzero]

omit [DecidableEq α] [Fintype α] in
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

omit [DecidableEq α] [Fintype α] in
/-- Boundary-matrix compatibility from equality of the two coefficient
decompositions in the source block-diagonal intersection proof.

For fixed physical indices \(a,b\), the coefficient comparison in
Theorem 12 of arXiv:quant-ph/0608197 gives
\[
  \sum_j \operatorname{tr}\!\left(
    A^j_b C^j_a A^j_{i_2}\cdots A^j_{i_m}\right)
  =
  \sum_j \operatorname{tr}\!\left(
    D^j_b A^j_a A^j_{i_2}\cdots A^j_{i_m}\right)
\]
for every middle word.  Under the common word-span condition, this implies
\[
  A^j_b C^j_a=D^j_b A^j_a
\]
for every block \(j\).
-/
theorem pgvwc07_blockwise_compatibility_of_trace_decomposition [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {m : ℕ} (hSpan : WordTupleSpanTop A m)
    (C Dmat : (j : Fin r) → α → Matrix (Fin (dim j)) (Fin (dim j)) ℂ)
    (hCoeff : ∀ a b : α, ∀ w : Fin m → α,
      (∑ j : Fin r, Matrix.trace ((A j b * C j a) * Kraus.evalWord (A j) (List.ofFn w))) =
      (∑ j : Fin r, Matrix.trace ((Dmat j b * A j a) * Kraus.evalWord (A j) (List.ofFn w)))) :
    ∀ j : Fin r, ∀ a b : α, A j b * C j a = Dmat j b * A j a := by
  classical
  have : Fintype α := Fintype.ofFinite α
  intro j a b
  exact block_matrices_eq_of_wordTupleSpanTop_trace A hSpan
    (fun k => A k b * C k a) (fun k => Dmat k b * A k a) (hCoeff a b) j

omit [DecidableEq α] [Fintype α] in
/-- The two block-ground-space restrictions produce boundary matrices \(C^j_a\)
and \(D^j_b\) with the left-boundary expansion
\[
  \psi=\sum_j \alpha_j,\qquad
  \alpha_j(i_1,\ldots,i_{n+2})
  =
  \operatorname{tr}(A^j_{i_{n+2}} C^j_{i_1}
    A^j_{i_2}\cdots A^j_{i_{n+1}}),
\]
and whose trace decompositions agree:
\[
  \sum_j\operatorname{tr}(A^j_b C^j_a A^j_w)
  =
  \sum_j\operatorname{tr}(D^j_b A^j_a A^j_w).
\]
This is the corresponding step in arXiv:quant-ph/0608197, Theorem 12,
proof lines 1442--1452. -/
theorem pgvwc07_trace_decompositions_of_iSup_restrictions [Finite α]
    {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    {n : ℕ} (ψ : NSiteSpace α (n + 2))
    (hLeft : ∀ b : α,
      restrictLast ψ b ∈ ⨆ j : Fin r, groundSpace (A j) (n + 1))
    (hRight : ∀ a : α,
      restrictFirst ψ a ∈ ⨆ j : Fin r, groundSpace (A j) (n + 1)) :
    ∃ C : (j : Fin r) → α → Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
    ∃ Dmat : (j : Fin r) → α → Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
      ψ = ∑ j : Fin r, pgvwc07LeftBoundaryComponent (A j) (C j) n ∧
      ∀ a b : α, ∀ w : Fin n → α,
        (∑ j : Fin r,
          Matrix.trace ((A j b * C j a) * Kraus.evalWord (A j) (List.ofFn w))) =
        (∑ j : Fin r,
          Matrix.trace ((Dmat j b * A j a) * Kraus.evalWord (A j) (List.ofFn w))) := by
  have : Fintype α := Fintype.ofFinite α
  classical
  have hRightDecomp : ∀ a : α,
      ∃ φ : (j : Fin r) → NSiteSpace α (n + 1),
        (∀ j : Fin r, φ j ∈ groundSpace (A j) (n + 1)) ∧
          restrictFirst ψ a = ∑ j : Fin r, φ j := by
    intro a
    obtain ⟨φ, hφmem, hφsum⟩ :=
      (Submodule.mem_iSup_iff_exists_finsupp
        (fun j : Fin r => groundSpace (A j) (n + 1)) (restrictFirst ψ a)).mp
        (hRight a)
    refine ⟨fun j => φ j, hφmem, ?_⟩
    simpa [Finsupp.sum_fintype] using hφsum.symm
  choose φ hφmem hφsum using hRightDecomp
  have hRightMatrix : ∀ j : Fin r, ∀ a : α,
      ∃ C : Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
        φ a j = groundSpaceMap (A j) (n + 1) C := by
    intro j a
    have hmem := hφmem a j
    rw [groundSpace, LinearMap.mem_range] at hmem
    rcases hmem with ⟨C, hC⟩
    exact ⟨C, hC.symm⟩
  choose C hC using hRightMatrix
  have hLeftDecomp : ∀ b : α,
      ∃ χ : (j : Fin r) → NSiteSpace α (n + 1),
        (∀ j : Fin r, χ j ∈ groundSpace (A j) (n + 1)) ∧
          restrictLast ψ b = ∑ j : Fin r, χ j := by
    intro b
    obtain ⟨χ, hχmem, hχsum⟩ :=
      (Submodule.mem_iSup_iff_exists_finsupp
        (fun j : Fin r => groundSpace (A j) (n + 1)) (restrictLast ψ b)).mp
        (hLeft b)
    refine ⟨fun j => χ j, hχmem, ?_⟩
    simpa [Finsupp.sum_fintype] using hχsum.symm
  choose χ hχmem hχsum using hLeftDecomp
  have hLeftMatrix : ∀ j : Fin r, ∀ b : α,
      ∃ Dmat : Matrix (Fin (dim j)) (Fin (dim j)) ℂ,
        χ b j = groundSpaceMap (A j) (n + 1) Dmat := by
    intro j b
    have hmem := hχmem b j
    rw [groundSpace, LinearMap.mem_range] at hmem
    rcases hmem with ⟨Dmat, hDmat⟩
    exact ⟨Dmat, hDmat.symm⟩
  choose Dmat hDmat using hLeftMatrix
  have hψ :
      ψ = ∑ j : Fin r, pgvwc07LeftBoundaryComponent (A j) (C j) n := by
    apply eq_of_forall_restrictFirst_eq
    intro a
    calc
      restrictFirst ψ a = ∑ j : Fin r, φ a j := hφsum a
      _ = ∑ j : Fin r, groundSpaceMap (A j) (n + 1) (C j a) := by
            refine Finset.sum_congr rfl ?_
            intro j _
            exact hC j a
      _ = ∑ j : Fin r, restrictFirst
            (pgvwc07LeftBoundaryComponent (A j) (C j) n) a := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [restrictFirst_pgvwc07LeftBoundaryComponent]
      _ = restrictFirst
            (∑ j : Fin r, pgvwc07LeftBoundaryComponent (A j) (C j) n) a := by
            ext σ
            simp [restrictFirst_apply]
  have hCoeff : ∀ a b : α, ∀ w : Fin n → α,
      (∑ j : Fin r,
        Matrix.trace ((A j b * C j a) * Kraus.evalWord (A j) (List.ofFn w))) =
      (∑ j : Fin r,
        Matrix.trace ((Dmat j b * A j a) * Kraus.evalWord (A j) (List.ofFn w))) := by
    intro a b w
    have hRightEval :
        ψ (Fin.cons a (Fin.snoc w b)) =
          ∑ j : Fin r,
            Matrix.trace ((A j b * C j a) * Kraus.evalWord (A j) (List.ofFn w)) := by
      calc
        ψ (Fin.cons a (Fin.snoc w b))
            = restrictFirst ψ a (Fin.snoc w b) := by rfl
        _ = (∑ j : Fin r, φ a j) (Fin.snoc w b) := by
              exact congrFun (hφsum a) (Fin.snoc w b)
        _ = ∑ j : Fin r, φ a j (Fin.snoc w b) := by simp
        _ = ∑ j : Fin r,
            Matrix.trace ((A j b * C j a) * Kraus.evalWord (A j) (List.ofFn w)) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [hC j a]
              exact groundSpaceMap_snoc_trace_boundary (A j) (C j a) w b
    have hLeftEval :
        ψ (Fin.snoc (Fin.cons a w) b) =
          ∑ j : Fin r,
            Matrix.trace ((Dmat j b * A j a) * Kraus.evalWord (A j) (List.ofFn w)) := by
      calc
        ψ (Fin.snoc (Fin.cons a w) b)
            = restrictLast ψ b (Fin.cons a w) := by rfl
        _ = (∑ j : Fin r, χ b j) (Fin.cons a w) := by
              exact congrFun (hχsum b) (Fin.cons a w)
        _ = ∑ j : Fin r, χ b j (Fin.cons a w) := by simp
        _ = ∑ j : Fin r,
            Matrix.trace ((Dmat j b * A j a) * Kraus.evalWord (A j) (List.ofFn w)) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              rw [hDmat j b]
              exact groundSpaceMap_cons_trace_boundary (A j) (Dmat j b) a w
    calc
      (∑ j : Fin r,
        Matrix.trace ((A j b * C j a) * Kraus.evalWord (A j) (List.ofFn w)))
          = ψ (Fin.cons a (Fin.snoc w b)) := hRightEval.symm
      _ = ψ (Fin.snoc (Fin.cons a w) b) := by
            rw [Fin.cons_snoc_eq_snoc_cons]
      _ = ∑ j : Fin r,
        Matrix.trace ((Dmat j b * A j a) * Kraus.evalWord (A j) (List.ofFn w)) := hLeftEval
  exact ⟨C, Dmat, hψ, hCoeff⟩

end MPSTensor
