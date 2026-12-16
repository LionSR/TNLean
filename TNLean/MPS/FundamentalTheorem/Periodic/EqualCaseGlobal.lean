/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Tensor.DirectSum.GaugeEquiv
import TNLean.MPS.Tensor.DirectSum.SectorDecomposition
import TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.StateVectorDecomposition
import TNLean.MPS.CanonicalForm.Periodic.Overlap.Dichotomy
import TNLean.MPS.FundamentalTheorem.Periodic.ProportionalOverlap
import TNLean.MPS.FundamentalTheorem.Periodic.RepeatedBlocks
import TNLean.MPS.FundamentalTheorem.Sectors.WeightEquiv

/-!
# Global assembly of the equal-case multiplicity gauge

The equal-case fundamental theorem closes by collecting the blockwise data into
two global matrices on the bond space of the assembled tensor: the
multiplicity gauge, which is the scalar acting by a root of unity on each
multiplicity copy, and the similarity, which permutes the matched copies and
applies the blockwise similarity inside each of them.

This module supplies the linear algebra of that assembly. For trace-preserving
blocks the global similarity is unitary.

## Main declarations

* `MPSTensor.blockScalarMatrix`
* `MPSTensor.permMatrixOfEquiv`
* `MPSTensor.toTensorFromBlocks_conj_of_matched_blocks_smul`
* `MPSTensor.toTensorFromBlocks_conj_of_matched_blocks`

## References

* De las Cuevas, Cirac, Schuch, Perez-Garcia,
  *Irreducible forms of Matrix Product States: Theory and Applications*,
  arXiv:1708.00029, theorem `thm:bdequal`, lines 689--690.
-/

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α]

/-! ## Block-scalar matrices on flattened bond coordinates -/

section BlockScalar

variable {r : ℕ}

/-- The matrix acting on the flattened bond space of a block-diagonal tensor by
the scalar `z k` on the bond space of the `k`-th block.

In the notation of arXiv:1708.00029, line 653, this is the matrix
`⊕_k z_k 1_{D_k}`. -/
noncomputable def blockScalarMatrix (dim : Fin r → ℕ) (z : Fin r → ℂ) :
    Matrix (Fin (∑ k : Fin r, dim k)) (Fin (∑ k : Fin r, dim k)) ℂ :=
  Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
    (Matrix.blockDiagonal' fun k => z k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ))

variable {dim : Fin r → ℕ}

theorem blockScalarMatrix_mul (z w : Fin r → ℂ) :
    blockScalarMatrix dim z * blockScalarMatrix dim w =
      blockScalarMatrix dim (fun k => z k * w k) := by
  classical
  have hmul := map_mul (Matrix.reindexAlgEquiv ℂ ℂ
      (finSigmaFinEquiv (m := r) (n := dim)))
    (Matrix.blockDiagonal' fun k => z k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ))
    (Matrix.blockDiagonal' fun k => w k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ))
  simp only [Matrix.coe_reindexAlgEquiv] at hmul
  have hfun : (fun k : Fin r =>
      (z k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) *
        (w k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ))) =
      fun k : Fin r => (z k * w k) • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ) := by
    funext k
    simp [smul_smul, mul_comm]
  rw [blockScalarMatrix, blockScalarMatrix, blockScalarMatrix, ← hmul,
    ← Matrix.blockDiagonal'_mul, hfun]

@[simp] theorem blockScalarMatrix_one :
    blockScalarMatrix dim (fun _ => (1 : ℂ)) = 1 := by
  classical
  have h := map_one (Matrix.reindexAlgEquiv ℂ ℂ
    (finSigmaFinEquiv (m := r) (n := dim)))
  simp only [Matrix.coe_reindexAlgEquiv] at h
  rw [blockScalarMatrix, ← h]
  congr 1
  have hfun : (fun k : Fin r => (1 : ℂ) • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) =
      fun k : Fin r => (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ) := by
    funext k; simp
  rw [hfun]
  exact Matrix.blockDiagonal'_one

theorem blockScalarMatrix_pow (z : Fin r → ℂ) (n : ℕ) :
    blockScalarMatrix dim z ^ n = blockScalarMatrix dim (fun k => z k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, blockScalarMatrix_mul]
    simp [pow_succ]

/-- Multiplying a block-diagonal tensor on the left by a block-scalar matrix
rescales the block weights. -/
theorem blockScalarMatrix_mul_toTensorFromBlocks {α : Type*}
    (z μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k))) (i : α) :
    blockScalarMatrix dim z * toTensorFromBlocks (μ := μ) A i =
      toTensorFromBlocks (μ := fun k => z k * μ k) A i := by
  classical
  have hmul := map_mul (Matrix.reindexAlgEquiv ℂ ℂ
      (finSigmaFinEquiv (m := r) (n := dim)))
    (Matrix.blockDiagonal' fun k => z k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ))
    (Matrix.blockDiagonal' fun k => μ k • A k i)
  simp only [Matrix.coe_reindexAlgEquiv] at hmul
  change blockScalarMatrix dim z *
      Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
        (Matrix.blockDiagonal' fun k => μ k • A k i) = _
  have hfun : (fun k : Fin r =>
      (z k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) * (μ k • A k i)) =
      fun k : Fin r => (z k * μ k) • A k i := by
    funext k
    simp [smul_smul, mul_comm]
  rw [blockScalarMatrix, ← hmul, ← Matrix.blockDiagonal'_mul, hfun]
  rfl

omit [Fintype α] in
/-- Multiplying a block-diagonal tensor on the right by a block-scalar matrix
rescales the block weights in the same way. -/
theorem toTensorFromBlocks_mul_blockScalarMatrix
    (z μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k))) (i : α) :
    toTensorFromBlocks (μ := μ) A i * blockScalarMatrix dim z =
      toTensorFromBlocks (μ := fun k => z k * μ k) A i := by
  classical
  have hmul := map_mul (Matrix.reindexAlgEquiv ℂ ℂ
      (finSigmaFinEquiv (m := r) (n := dim)))
    (Matrix.blockDiagonal' fun k => μ k • A k i)
    (Matrix.blockDiagonal' fun k => z k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ))
  simp only [Matrix.coe_reindexAlgEquiv] at hmul
  change Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
        (Matrix.blockDiagonal' fun k => μ k • A k i) * blockScalarMatrix dim z = _
  have hfun : (fun k : Fin r =>
      (μ k • A k i) * (z k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ))) =
      fun k : Fin r => (z k * μ k) • A k i := by
    funext k
    simp [smul_smul]
  rw [blockScalarMatrix, ← hmul, ← Matrix.blockDiagonal'_mul, hfun]
  rfl

end BlockScalar

/-! ## Permutation matrices of index equivalences -/

section PermMatrix

variable {m n : Type*} [DecidableEq m]

/-- The matrix of an index equivalence `E : n ≃ m`, sending the `t`-th basis
vector to the `E t`-th one. -/
def permMatrixOfEquiv (E : n ≃ m) : Matrix m n ℂ :=
  fun x t => if x = E t then 1 else 0

theorem permMatrixOfEquiv_mul [Fintype n] {p : Type*} (E : n ≃ m) (M : Matrix n p ℂ) :
    permMatrixOfEquiv E * M = M.submatrix E.symm id := by
  ext x u
  rw [Matrix.mul_apply]
  simp only [permMatrixOfEquiv, Matrix.submatrix_apply, id]
  rw [Finset.sum_eq_single (E.symm x)]
  · simp
  · intro t _ ht
    have : ¬ x = E t := fun h => ht (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_permMatrixOfEquiv_transpose [Fintype n] {p : Type*} (E : n ≃ m)
    (M : Matrix p n ℂ) :
    M * (permMatrixOfEquiv E)ᵀ = M.submatrix id E.symm := by
  ext u y
  rw [Matrix.mul_apply]
  simp only [permMatrixOfEquiv, Matrix.transpose_apply, Matrix.submatrix_apply, id]
  rw [Finset.sum_eq_single (E.symm y)]
  · simp
  · intro t _ ht
    have : ¬ y = E t := fun h => ht (by rw [h, Equiv.symm_apply_apply])
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMatrixOfEquiv_mul_transpose [Fintype n] (E : n ≃ m) :
    permMatrixOfEquiv E * (permMatrixOfEquiv E)ᵀ = 1 := by
  rw [permMatrixOfEquiv_mul]
  ext x y
  simp only [Matrix.submatrix_apply, id, Matrix.transpose_apply, permMatrixOfEquiv,
    Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · have h' : ¬ y = x := fun hh => h hh.symm
    have h1 : (if y = E (E.symm x) then (1 : ℂ) else 0) = 0 := by simp [h']
    have h2 : (if x = y then (1 : ℂ) else 0) = 0 := by simp [h]
    rw [h1, h2]

theorem permMatrixOfEquiv_transpose_mul [Fintype m] [DecidableEq n] (E : n ≃ m) :
    (permMatrixOfEquiv E)ᵀ * permMatrixOfEquiv E = 1 := by
  ext t u
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, permMatrixOfEquiv, Matrix.one_apply]
  rw [Finset.sum_eq_single (E t)]
  · by_cases h : t = u
    · subst h; simp
    · have : ¬ E t = E u := fun hh => h (E.injective hh)
      simp [this, h]
  · intro x _ hx
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Reindexing a square matrix along an equivalence is conjugation by the
corresponding permutation matrix. -/
theorem reindex_eq_permMatrixOfEquiv_conj [Fintype n] (E : n ≃ m) (M : Matrix n n ℂ) :
    Matrix.reindex E E M =
      permMatrixOfEquiv E * M * (permMatrixOfEquiv E)ᵀ := by
  rw [permMatrixOfEquiv_mul, mul_permMatrixOfEquiv_transpose]
  ext x y
  simp [Matrix.submatrix_apply]

end PermMatrix

/-! ## Conjugation between matched block-diagonal tensors -/

omit [Fintype α] in
/-- **Global similarity between matched block-diagonal tensors, for every
rescaling of the weights.**

If the blocks of two block-diagonal tensors are matched by an equivalence of
their index sets, with matching bond dimensions, and every matched pair of
weighted blocks is related by a similarity, then the two assembled tensors are
related by a single invertible matrix between their bond spaces. The same
matrix still relates the two tensors after the weights of matched blocks are
multiplied by a common scalar `c k`.

The matrix is the composition of the permutation of the matched blocks with the
direct sum of the blockwise similarities, which is the matrix
`Y = ⊕_j T_j ⊗ Y_j` of arXiv:1708.00029, line 690; it does not depend on the
weights. If each blockwise similarity is unitary, its global inverse is the
conjugate transpose. -/
theorem toTensorFromBlocks_conj_of_matched_blocks_smul
    {r r' : ℕ} {dim : Fin r → ℕ} {dim' : Fin r' → ℕ}
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (μ' : Fin r' → ℂ) (B : (t : Fin r') → MPTensor α (Fin (dim' t)))
    (e : Fin r ≃ Fin r') (hd : ∀ k, dim k = dim' (e k))
    (X : (t : Fin r') → GL (Fin (dim' t)) ℂ)
    (hrel : ∀ (k : Fin r) (i : α),
      Matrix.reindex (finCongr (hd k)) (finCongr (hd k)) (μ k • A k i) =
        μ' (e k) • ((X (e k) : Matrix (Fin (dim' (e k))) (Fin (dim' (e k))) ℂ) *
          B (e k) i *
          (((X (e k))⁻¹ : GL (Fin (dim' (e k))) ℂ) :
            Matrix (Fin (dim' (e k))) (Fin (dim' (e k))) ℂ))) :
    ∃ (Y : Matrix (Fin (∑ k : Fin r, dim k)) (Fin (∑ t : Fin r', dim' t)) ℂ)
      (Y' : Matrix (Fin (∑ t : Fin r', dim' t)) (Fin (∑ k : Fin r, dim k)) ℂ),
      Y * Y' = 1 ∧ Y' * Y = 1 ∧
      ((∀ t, (X t : Matrix (Fin (dim' t)) (Fin (dim' t)) ℂ) ∈
        Matrix.unitaryGroup (Fin (dim' t)) ℂ) → Y' = Yᴴ) ∧
      ∀ (c : Fin r → ℂ) (i : α),
        toTensorFromBlocks (μ := fun k => c k * μ k) A i =
          Y * toTensorFromBlocks (μ := fun t => c (e.symm t) * μ' t) B i * Y' := by
  classical
  -- The conjugated `B`-family, still indexed by the `B`-side blocks.
  set B' : (t : Fin r') → MPTensor α (Fin (dim' t)) := fun t i =>
    (X t : Matrix (Fin (dim' t)) (Fin (dim' t)) ℂ) * B t i *
      (((X t)⁻¹ : GL (Fin (dim' t)) ℂ) : Matrix (Fin (dim' t)) (Fin (dim' t)) ℂ)
    with hB'
  -- The index permutation between the two flattened bond spaces.
  set E : Fin (∑ t : Fin r', dim' t) ≃ Fin (∑ k : Fin r, dim k) :=
    blockDimEquiv e hd with hE
  set G : Matrix (Fin (∑ t : Fin r', dim' t)) (Fin (∑ t : Fin r', dim' t)) ℂ :=
    (globalGaugeOfBlocks X : Matrix (Fin (∑ t : Fin r', dim' t))
      (Fin (∑ t : Fin r', dim' t)) ℂ) with hG
  set G' : Matrix (Fin (∑ t : Fin r', dim' t)) (Fin (∑ t : Fin r', dim' t)) ℂ :=
    (((globalGaugeOfBlocks X)⁻¹ : GL (Fin (∑ t : Fin r', dim' t)) ℂ) :
      Matrix (Fin (∑ t : Fin r', dim' t)) (Fin (∑ t : Fin r', dim' t)) ℂ) with hG'
  have hGG' : G * G' = 1 := by
    rw [hG, hG']
    simp
  have hG'G : G' * G = 1 := by
    rw [hG, hG']
    simp
  refine ⟨permMatrixOfEquiv E * G, G' * (permMatrixOfEquiv E)ᵀ, ?_, ?_, ?_, ?_⟩
  · calc permMatrixOfEquiv E * G * (G' * (permMatrixOfEquiv E)ᵀ)
        = permMatrixOfEquiv E * (G * G') * (permMatrixOfEquiv E)ᵀ := by
          simp [Matrix.mul_assoc]
    _ = 1 := by rw [hGG']; simp [permMatrixOfEquiv_mul_transpose]
  · calc G' * (permMatrixOfEquiv E)ᵀ * (permMatrixOfEquiv E * G)
        = G' * ((permMatrixOfEquiv E)ᵀ * permMatrixOfEquiv E) * G := by
          simp [Matrix.mul_assoc]
    _ = 1 := by rw [permMatrixOfEquiv_transpose_mul]; simp [hG'G]
  · intro hX
    have hGX : G ∈ Matrix.unitaryGroup (Fin (∑ t : Fin r', dim' t)) ℂ := by
      let U : (t : Fin r') → Matrix.unitaryGroup (Fin (dim' t)) ℂ :=
        fun t => ⟨(X t : Matrix (Fin (dim' t)) (Fin (dim' t)) ℂ), hX t⟩
      have heq : X = fun t => unitaryGL (U t) := by
        funext t
        apply Units.ext
        rfl
      rw [hG, heq]
      exact globalGaugeOfBlocks_unitaryGL_mem _
    have hGGstar : G * Gᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hGX
    have hGadj : G' = Gᴴ := by
      calc
        G' = G' * (G * Gᴴ) := by rw [hGGstar, Matrix.mul_one]
        _ = Gᴴ := by rw [← Matrix.mul_assoc, hG'G, Matrix.one_mul]
    have hEadj : (permMatrixOfEquiv E)ᴴ = (permMatrixOfEquiv E)ᵀ := by
      ext i j
      simp [permMatrixOfEquiv, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    rw [Matrix.conjTranspose_mul, hGadj, hEadj]
  · intro c i
    have hconj := toTensorFromBlocks_eq_globalGaugeOfBlocks_conj (α := α)
      (μ := fun t => c (e.symm t) * μ' t) (A := B) (B := B') X (fun t i => rfl)
    have hblocks : ∀ (k : Fin r) (i : α),
        (c k * μ k) • A k i =
          Matrix.reindex (finCongr (hd k)).symm (finCongr (hd k)).symm
            ((c (e.symm (e k)) * μ' (e k)) • B' (e k) i) := by
      intro k i
      have h := congrArg (fun M => c k • M) (hrel k i)
      simp only [Equiv.symm_apply_apply]
      rw [hB', mul_smul, mul_smul, ← h]
      ext x y
      simp
    have hreindex := toTensorFromBlocks_eq_reindex_of_equiv (α := α)
      (fun k => c k * μ k) A (fun t => c (e.symm t) * μ' t) B' e hd hblocks
    rw [hreindex i, hconj i, reindex_eq_permMatrixOfEquiv_conj]
    simp only [Matrix.mul_assoc]
    rfl

omit [Fintype α] in
/-- **Global similarity between matched block-diagonal tensors.**

This is `toTensorFromBlocks_conj_of_matched_blocks_smul` with the weights left
unchanged: the matrix `Y = ⊕_j T_j ⊗ Y_j` of arXiv:1708.00029, line 690,
relates the two assembled tensors. -/
theorem toTensorFromBlocks_conj_of_matched_blocks [Finite α]
    {r r' : ℕ} {dim : Fin r → ℕ} {dim' : Fin r' → ℕ}
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (μ' : Fin r' → ℂ) (B : (t : Fin r') → MPTensor α (Fin (dim' t)))
    (e : Fin r ≃ Fin r') (hd : ∀ k, dim k = dim' (e k))
    (X : (t : Fin r') → GL (Fin (dim' t)) ℂ)
    (hrel : ∀ (k : Fin r) (i : α),
      Matrix.reindex (finCongr (hd k)) (finCongr (hd k)) (μ k • A k i) =
        μ' (e k) • ((X (e k) : Matrix (Fin (dim' (e k))) (Fin (dim' (e k))) ℂ) *
          B (e k) i *
          (((X (e k))⁻¹ : GL (Fin (dim' (e k))) ℂ) :
            Matrix (Fin (dim' (e k))) (Fin (dim' (e k))) ℂ))) :
    ∃ (Y : Matrix (Fin (∑ k : Fin r, dim k)) (Fin (∑ t : Fin r', dim' t)) ℂ)
      (Y' : Matrix (Fin (∑ t : Fin r', dim' t)) (Fin (∑ k : Fin r, dim k)) ℂ),
      Y * Y' = 1 ∧ Y' * Y = 1 ∧
      ((∀ t, (X t : Matrix (Fin (dim' t)) (Fin (dim' t)) ℂ) ∈
        Matrix.unitaryGroup (Fin (dim' t)) ℂ) → Y' = Yᴴ) ∧
      ∀ i : α,
        toTensorFromBlocks (μ := μ) A i =
          Y * toTensorFromBlocks (μ := μ') B i * Y' := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨Y, Y', hYY', hY'Y, hunit, hconj⟩ :=
    toTensorFromBlocks_conj_of_matched_blocks_smul μ A μ' B e hd X hrel
  refine ⟨Y, Y', hYY', hY'Y, hunit, fun i => ?_⟩
  simpa only [one_mul] using hconj (fun _ => 1) i

/-! ## Transport of blockwise data along equal bond dimensions -/

section Transport

omit [Fintype α] in
/-- Reindexing the matrices of a tensor along an equality of bond dimensions is
the transport of the tensor itself. -/
theorem reindex_finCongr_apply_eq_cast {n m : ℕ} (h : n = m) (A : MPTensor α (Fin n)) (i : α) :
    Matrix.reindex (finCongr h) (finCongr h) (A i) =
      (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) h) A) i := by
  subst h
  ext x y
  simp

omit [Fintype α] in
/-- A weighted conjugated block is transported along an equality of bond
dimensions by reindexing. -/
theorem reindex_smul_conj_eq {n m : ℕ} (h : n = m)
    (c c' : ℂ) (A : MPTensor α (Fin n)) (A' : MPTensor α (Fin m))
    (Xg : GL (Fin n) ℂ) (Xg' : GL (Fin m) ℂ)
    (hc : c = c') (hA : A ≍ A') (hX : Xg ≍ Xg') (i : α) :
    Matrix.reindex (finCongr h) (finCongr h)
        (c • ((Xg : Matrix (Fin n) (Fin n) ℂ) * A i *
          ((Xg⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))) =
      c' • ((Xg' : Matrix (Fin m) (Fin m) ℂ) * A' i *
        ((Xg'⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) := by
  subst h
  subst hc
  rw [eq_of_heq hA, eq_of_heq hX]
  ext x y
  simp

theorem reindex_trans_finCongr {n m k : ℕ} (h₁ : n = m) (h₂ : m = k)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.reindex (finCongr h₂) (finCongr h₂)
        (Matrix.reindex (finCongr h₁) (finCongr h₁) M) =
      Matrix.reindex (finCongr (h₁.trans h₂)) (finCongr (h₁.trans h₂)) M := by
  subst h₁
  subst h₂
  rfl

omit [Fintype α] in
@[simp] theorem matched_block_gauge_apply {Q : SectorDecomposition α}
    (Xblock : (k : Fin Q.basisCount) → GL (Fin (Q.basisDim k)) ℂ)
    (t : Fin Q.totalCopies) :
    matched_block_gauge (Q := Q) Xblock t = Xblock (Q.flatIndexEquiv.symm t).1 := rfl

end Transport

/-- The scalar attached to each flattened multiplicity copy by a blockwise
family of multiplicity scalars.

This flattens `(j, q) ↦ z_{j,q}`, so that the block-scalar matrix built from it
is the direct sum `⊕_j Z_j ⊗ 1_{D_j}` with `Z_j` the diagonal matrix of the
`z_{j,q}`, as at arXiv:1708.00029, line 653. -/
noncomputable def SectorDecomposition.flatCopyScalar {α : Type*} (P : SectorDecomposition α)
    (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ) : Fin P.totalCopies → ℂ :=
  fun s => z (P.flatIndexEquiv.symm s).1 (P.flatIndexEquiv.symm s).2

/-- A block-scalar matrix commutes with every block-diagonal gauge.

This is why the multiplicity gauge `Z = ⊕_j Z_j ⊗ 1_{D_j}` of
arXiv:1708.00029, line 653 survives the blockwise normalizing similarity of
lines 313--332 unchanged: it acts by a scalar on the bond space of each
multiplicity copy, and the normalization is block-diagonal. -/
theorem blockScalarMatrix_globalGaugeOfBlocks_comm {r : ℕ} {dim : Fin r → ℕ}
    (z : Fin r → ℂ) (X : (k : Fin r) → GL (Fin (dim k)) ℂ) :
    blockScalarMatrix dim z *
        (globalGaugeOfBlocks X : Matrix (Fin (∑ k : Fin r, dim k))
          (Fin (∑ k : Fin r, dim k)) ℂ) =
      (globalGaugeOfBlocks X : Matrix (Fin (∑ k : Fin r, dim k))
          (Fin (∑ k : Fin r, dim k)) ℂ) * blockScalarMatrix dim z := by
  classical
  have hX : (globalGaugeOfBlocks X : Matrix (Fin (∑ k : Fin r, dim k))
      (Fin (∑ k : Fin r, dim k)) ℂ) =
      Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
        (Matrix.blockDiagonal' fun k =>
          (X k : Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) := by
    have hblock :
        Matrix.blockDiagonal'
            ((↑((MulEquiv.piUnits).symm X)) :
              (k : Fin r) → Matrix (Fin (dim k)) (Fin (dim k)) ℂ) =
          Matrix.blockDiagonal' fun k =>
            (X k : Matrix (Fin (dim k)) (Fin (dim k)) ℂ) := by
      apply congrArg Matrix.blockDiagonal'
      funext k
      exact MulEquiv.val_piUnits_symm_apply X k
    simpa [globalGaugeOfBlocks, blockDiagonalGL] using
      congrArg (Matrix.reindex (finSigmaFinEquiv (m := r) (n := dim))
        finSigmaFinEquiv) hblock
  have hmul₁ := map_mul (Matrix.reindexAlgEquiv ℂ ℂ
      (finSigmaFinEquiv (m := r) (n := dim)))
    (Matrix.blockDiagonal' fun k => z k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ))
    (Matrix.blockDiagonal' fun k => (X k : Matrix (Fin (dim k)) (Fin (dim k)) ℂ))
  have hmul₂ := map_mul (Matrix.reindexAlgEquiv ℂ ℂ
      (finSigmaFinEquiv (m := r) (n := dim)))
    (Matrix.blockDiagonal' fun k => (X k : Matrix (Fin (dim k)) (Fin (dim k)) ℂ))
    (Matrix.blockDiagonal' fun k => z k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ))
  simp only [Matrix.coe_reindexAlgEquiv] at hmul₁ hmul₂
  have hfun : (fun k : Fin r =>
      (z k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) *
        (X k : Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) =
      fun k : Fin r =>
        (X k : Matrix (Fin (dim k)) (Fin (dim k)) ℂ) *
          (z k • (1 : Matrix (Fin (dim k)) (Fin (dim k)) ℂ)) := by
    funext k
    simp
  rw [hX, blockScalarMatrix, ← hmul₁, ← hmul₂, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul, hfun]

omit [Fintype α] in
/-- The multiplicity gauge does not change the generated matrix-product
vectors: on a copy whose period divides the length it contributes the factor
one, and on a copy whose period does not divide the length the block generates
the zero vector.

Source: arXiv:1708.00029, theorem `thm:bdequal`, lines 655 and 661--663. -/
theorem sameMPV₂Pos_blockScalarMatrix_mul_toTensor
    (P : SectorDecomposition α)
    (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ)
    (period : Fin P.basisCount → ℕ)
    (hzm : ∀ j q, z j q ^ period j = 1)
    (hZero : ∀ (j : Fin P.basisCount) (N : ℕ) (σ : Fin N → α),
      ¬ period j ∣ N → mpv (P.basis j) σ = 0) :
    SameMPV₂Pos P.toTensor
      (fun i => blockScalarMatrix P.flatDim (P.flatCopyScalar z) * P.toTensor i) := by
  classical
  intro N _hN σ
  have hfun :
      (fun i => blockScalarMatrix P.flatDim (P.flatCopyScalar z) * P.toTensor i) =
        toTensorFromBlocks (α := α)
          (μ := fun s => P.flatCopyScalar z s * P.flatWeight s) P.flatBasis :=
    funext fun i =>
      blockScalarMatrix_mul_toTensorFromBlocks _ P.flatWeight P.flatBasis i
  rw [hfun]
  change mpv (toTensorFromBlocks (μ := P.flatWeight) P.flatBasis) σ = _
  rw [mpv_toTensorFromBlocks_eq_sum, mpv_toTensorFromBlocks_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hdvd : period (P.flatIndexEquiv.symm s).1 ∣ N
  · obtain ⟨c, hc⟩ := hdvd
    have hz1 : P.flatCopyScalar z s ^ N = 1 := by
      rw [SectorDecomposition.flatCopyScalar, hc, pow_mul, hzm, one_pow]
    rw [mul_pow, hz1, one_mul]
  · have hzero : mpv (P.flatBasis s) σ = 0 := hZero _ N σ hdvd
    rw [hzero]
    simp

/-! ## Coefficient extraction and blockwise multiplicity gauge -/

/-- **Coefficient extraction in the equal case.**

Two multiplicity-bearing decompositions whose bases of periodic tensors are
matched by a bijection up to nonzero scalars, and whose assembled tensors
generate the same matrix-product vector at every positive length, have
multiplicity power sums that agree at every sufficiently large length divisible
by the corresponding period, once the phase carried by the matching is undone.

This is the step
`tr(R_j^N) = tr(S_j^N)` of arXiv:1708.00029, theorem `thm:bdequal`,
lines 672--680. The matched-basis phase is kept explicit: the identity relates
the multiplicity power sum of one decomposition to the *rescaled* power sum of
the other, which is what the source means by absorbing the phase into `S_j` at
lines 667--671. The lengths that the period does not divide drop out because
the corresponding basis vector vanishes there (lines 660--661), and the
surviving vectors are independent by the consequence of proposition
`equal-or-orthogonal-generalized` recorded at lines 677--679.

The matching scalars are only assumed nonzero, which is all the argument uses.
In the intended application they are the unit-modulus scalars of the
repeated-block relation, supplied by
`HetRepeatedBlocks.exists_unit_phase_power_mpv`. -/
theorem SectorDecomposition.coeff_eq_of_sameMPV_of_matched_basis
    {P Q : SectorDecomposition α}
    (periodP : Fin P.basisCount → ℕ)
    (hPerP : ∀ j, IsPeriodic (periodP j) (P.basis j))
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (perm : Fin P.basisCount ≃ Fin Q.basisCount)
    (ζ : Fin P.basisCount → ℂ) (hζ : ∀ j, ζ j ≠ 0)
    (hBasis : ∀ (j : Fin P.basisCount) (N : ℕ) (σ : Fin N → α),
      mpv (P.basis j) σ = ζ j ^ N * mpv (Q.basis (perm j)) σ)
    (hSame : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ j : Fin P.basisCount, periodP j ∣ N →
      P.coeff N j = (ζ j)⁻¹ ^ N * Q.coeff N (perm j) := by
  obtain ⟨N₁, hN₁⟩ :=
    periodicBasis_nonzero_subfamily_eventuallyLinearlyIndependent
      P.basis periodP hPerP
      (fun i j hij hdim hrep => hNonRepP i j hij ⟨hdim, hrep⟩)
  refine ⟨max N₁ 1, fun N hN j hj => ?_⟩
  have hN₁' : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : 0 < N := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hN)
  -- The matched basis vectors differ by the reciprocal phase power.
  have hState : ∀ j : Fin P.basisCount,
      mpvState (Q.basis (perm j)) N
        = ((ζ j)⁻¹ ^ N) • mpvState (P.basis j) N := by
    intro j
    ext σ
    simp only [mpvState_apply, PiLp.smul_apply, smul_eq_mul, hBasis j N σ]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (hζ j), one_pow, one_mul]
  -- Both expansions run over the same basis, so their difference vanishes.
  have hSum : ∑ j : Fin P.basisCount,
      (P.coeff N j - (ζ j)⁻¹ ^ N * Q.coeff N (perm j)) •
        mpvState (P.basis j) N = 0 := by
    have hP : mpvState P.toTensor N
        = ∑ j : Fin P.basisCount, P.coeff N j • mpvState (P.basis j) N :=
      P.mpvState_toTensor_eq_sum_coeff N
    have hQ : mpvState Q.toTensor N
        = ∑ j : Fin P.basisCount,
            ((ζ j)⁻¹ ^ N * Q.coeff N (perm j)) • mpvState (P.basis j) N := by
      rw [Q.mpvState_toTensor_eq_sum_coeff N,
        ← Equiv.sum_comp perm
          (fun k => Q.coeff N k • mpvState (Q.basis k) N)]
      exact Finset.sum_congr rfl fun j _ => by
        rw [hState j, smul_smul, mul_comm]
    have hEq : mpvState P.toTensor N = mpvState Q.toTensor N := by
      ext σ
      simpa using hSame N hNpos σ
    rw [hP, hQ] at hEq
    have hSplit : ∑ j : Fin P.basisCount,
        (P.coeff N j • mpvState (P.basis j) N
          - ((ζ j)⁻¹ ^ N * Q.coeff N (perm j)) •
            mpvState (P.basis j) N) = 0 := by
      rw [Finset.sum_sub_distrib, hEq, sub_self]
    simpa [sub_smul] using hSplit
  -- Off-period basis vectors vanish, so only the divisible indices survive.
  have hFilter : ∀ x : Fin P.basisCount,
      x ∈ Finset.univ.filter (fun x => periodP x ∣ N) ↔ periodP x ∣ N := by
    intro x; simp
  have hDrop : ∑ x ∈ Finset.univ.filter (fun x => periodP x ∣ N),
      (P.coeff N x - (ζ x)⁻¹ ^ N * Q.coeff N (perm x)) •
        mpvState (P.basis x) N = 0 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    · exact hSum
    · intro x _ hx
      have hnd : ¬ periodP x ∣ N := by simpa using hx
      have hzero : mpvState (P.basis x) N = 0 := by
        ext σ
        simpa using
          pgvwc07_stateVector_eq_zero_of_not_dvd (P.basis x) (hPerP x) hnd σ
      rw [hzero, smul_zero]
  have hSubtype : ∑ k : {x : Fin P.basisCount // periodP x ∣ N},
      (P.coeff N ↑k - (ζ ↑k)⁻¹ ^ N * Q.coeff N (perm ↑k)) •
        mpvState (P.basis ↑k) N = 0 :=
    (Finset.sum_subtype (Finset.univ.filter (fun x => periodP x ∣ N)) hFilter
      (fun x => (P.coeff N x - (ζ x)⁻¹ ^ N * Q.coeff N (perm x)) •
        mpvState (P.basis x) N)).symm.trans hDrop
  exact sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (hN₁ N hN₁')
      (fun k => P.coeff N ↑k - (ζ ↑k)⁻¹ ^ N * Q.coeff N (perm ↑k)) hSubtype ⟨j, hj⟩)

/-- **Blockwise multiplicity gauge in the equal case.**

Under the hypotheses of the coefficient extraction, each block of the first
decomposition has the same multiplicity as its matched block in the second, and
the two multiplicity families agree after a reordering and after multiplication
by a diagonal matrix whose entries are roots of unity of order the block's
period.

This is the conclusion of arXiv:1708.00029, theorem `thm:bdequal`, lines
681--688: the equality of multiplicity power sums along the multiples of the
period recovers the multiplicity entries up to a permutation and up to a
period-th root of unity, and collecting those roots of unity into a diagonal
matrix gives the relation `Z_j R_j = T_j S_j T_j^†`.

The phase carried by the matched bases is kept explicit as the factor `ζ j`
multiplying the multiplicity entries of the first decomposition. This is the
source's "the phase can be absorbed in `S_j`" of lines 667--671, written here on
the other side of the relation: the roots-of-unity property of the diagonal
matrix holds against the *rescaled* multiplicities, and the rescaling factor is
in general different from one even when the period is one, as the block pair
`B = e^{iθ} A` with period one shows. -/
theorem equalCase_blockwise_zgauge
    {P Q : SectorDecomposition α}
    (periodP : Fin P.basisCount → ℕ)
    (hPerP : ∀ j, IsPeriodic (periodP j) (P.basis j))
    (hNonRepP : ∀ i j, i ≠ j → ¬ HetRepeatedBlocks (P.basis i) (P.basis j))
    (perm : Fin P.basisCount ≃ Fin Q.basisCount)
    (ζ : Fin P.basisCount → ℂ) (hζ : ∀ j, ζ j ≠ 0)
    (hBasis : ∀ (j : Fin P.basisCount) (N : ℕ) (σ : Fin N → α),
      mpv (P.basis j) σ = ζ j ^ N * mpv (Q.basis (perm j)) σ)
    (hSame : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∀ j : Fin P.basisCount,
      ∃ (_hCopies : P.copies j = Q.copies (perm j))
        (τ : Fin (P.copies j) ≃ Fin (Q.copies (perm j)))
        (Z : Matrix (Fin (P.copies j)) (Fin (P.copies j)) ℂ),
        Z ^ periodP j = 1 ∧
        Z * Matrix.diagonal (fun q => ζ j * P.weight j q)
          = Matrix.diagonal (fun q => Q.weight (perm j) (τ q)) := by
  obtain ⟨N₀, hN₀⟩ :=
    SectorDecomposition.coeff_eq_of_sameMPV_of_matched_basis
      periodP hPerP hNonRepP perm ζ hζ hBasis hSame
  intro j
  have hm : 0 < periodP j := (hPerP j).period_pos
  have hCoeff : ∀ n > N₀,
      P.coeff (periodP j * n) j
        = (ζ j)⁻¹ ^ (periodP j * n) * Q.coeff (periodP j * n) (perm j) := by
    intro n hn
    exact hN₀ (periodP j * n)
      (le_trans (le_of_lt hn) (Nat.le_mul_of_pos_left n hm)) j ⟨n, rfl⟩
  obtain ⟨hCopies, τ, hτ⟩ :=
    matched_sector_weight_pow_equiv_of_period_multiple j (perm j) (periodP j)
      (ζ j)⁻¹ (inv_ne_zero (hζ j)) hCoeff
  have hpow : ∀ q, Q.weight (perm j) (τ q) ^ periodP j
      = (ζ j * P.weight j q) ^ periodP j := fun q => by
    simpa [inv_inv] using hτ q
  obtain ⟨Z, hZpow, hZmul⟩ :=
    zgauge_construction (periodP j)
      (fun q => Q.weight (perm j) (τ q)) (fun q => ζ j * P.weight j q)
      hpow (fun q => mul_ne_zero (hζ j) (P.weight_ne_zero j q))
  exact ⟨hCopies, τ, Z, hZpow, hZmul⟩

/-! ## The global multiplicity gauge in the equal case -/

/-- **Global multiplicity gauge and similarity in the equal case.**

Given the blockwise data of the equal-case fundamental theorem — a bijection of
the two bases of periodic tensors, matched bond dimensions, blockwise
similarities carrying unit-modulus scalars, a reordering of the multiplicity
copies, and multiplicity ratios that are roots of unity of a common order —
this assembles the two global matrices of arXiv:1708.00029, line 653: the
multiplicity gauge `Z = ⊕_j Z_j ⊗ 1_{D_j}`, which commutes with every matrix of
the first assembled tensor, and the similarity `Y = ⊕_j T_j ⊗ Y_j` carrying the
gauged first tensor to the second.

The unit-modulus scalar of each matched pair is carried explicitly by the
hypothesis relating the multiplicity entries: the ratio that becomes a root of
unity is the one between the multiplicity entries of the second tensor and the
*rescaled* multiplicity entries of the first, exactly as at
arXiv:1708.00029, lines 667--671 and 681--688. Unitary blockwise
similarities give a unitary global similarity, as used at lines 747--756. -/
theorem equalCase_global_zgauge_of_blockwise
    {P Q : SectorDecomposition α}
    (perm : Fin P.basisCount ≃ Fin Q.basisCount)
    (hDim : ∀ j, P.basisDim j = Q.basisDim (perm j))
    (τ : (j : Fin P.basisCount) → Fin (P.copies j) ≃ Fin (Q.copies (perm j)))
    (ξ : Fin P.basisCount → ℂ)
    (Yb : (k : Fin Q.basisCount) → GL (Fin (Q.basisDim k)) ℂ)
    (hConj : ∀ (j : Fin P.basisCount) (i : α),
      (cast (congr_arg (fun n ↦ MPTensor α (Fin n)) (hDim j)) (P.basis j)) i =
        ξ j • ((Yb (perm j) :
            Matrix (Fin (Q.basisDim (perm j))) (Fin (Q.basisDim (perm j))) ℂ) *
          Q.basis (perm j) i *
          (((Yb (perm j))⁻¹ : GL (Fin (Q.basisDim (perm j))) ℂ) :
            Matrix (Fin (Q.basisDim (perm j))) (Fin (Q.basisDim (perm j))) ℂ)))
    (z : (j : Fin P.basisCount) → Fin (P.copies j) → ℂ)
    (hz : ∀ j q, z j q * (ξ j * P.weight j q) = Q.weight (perm j) (τ j q))
    (period : Fin P.basisCount → ℕ)
    (hPer : ∀ j, IsPeriodic (period j) (P.basis j))
    (hzm : ∀ j q, z j q ^ period j = 1)
    (L : ℕ) (hLdvd : ∀ j, period j ∣ L) :
    ∃ (Y : Matrix (Fin P.totalDim) (Fin Q.totalDim) ℂ)
      (Y' : Matrix (Fin Q.totalDim) (Fin P.totalDim) ℂ),
      Y * Y' = 1 ∧ Y' * Y = 1 ∧
      ((∀ k, (Yb k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) ∈
        Matrix.unitaryGroup (Fin (Q.basisDim k)) ℂ) → Y' = Yᴴ) ∧
      blockScalarMatrix P.flatDim (P.flatCopyScalar z) ^ L = 1 ∧
      (∀ i : α,
        blockScalarMatrix P.flatDim (P.flatCopyScalar z) * P.toTensor i =
          P.toTensor i * blockScalarMatrix P.flatDim (P.flatCopyScalar z)) ∧
      (∀ i : α,
        blockScalarMatrix P.flatDim (P.flatCopyScalar z) * P.toTensor i =
          Y * Q.toTensor i * Y') ∧
      SameMPV₂Pos P.toTensor
        (fun i => blockScalarMatrix P.flatDim (P.flatCopyScalar z) * P.toTensor i) := by
  classical
  have hzL : ∀ j q, z j q ^ L = 1 := by
    intro j q
    obtain ⟨c, hc⟩ := hLdvd j
    rw [hc, pow_mul, hzm, one_pow]
  set zflat : Fin P.totalCopies → ℂ := P.flatCopyScalar z with hzflat
  set Z : Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ :=
    blockScalarMatrix P.flatDim zflat with hZ
  -- The gauged first tensor is the first tensor with rescaled multiplicities.
  have hZmul : ∀ i : α, Z * P.toTensor i =
      toTensorFromBlocks (α := α)
        (μ := fun s => zflat s * P.flatWeight s) P.flatBasis i := fun i =>
    blockScalarMatrix_mul_toTensorFromBlocks zflat P.flatWeight P.flatBasis i
  have hZmulr : ∀ i : α, P.toTensor i * Z =
      toTensorFromBlocks (α := α)
        (μ := fun s => zflat s * P.flatWeight s) P.flatBasis i := fun i =>
    toTensorFromBlocks_mul_blockScalarMatrix zflat P.flatWeight P.flatBasis i
  -- The matched flattened copy indices.
  set e : Fin P.totalCopies ≃ Fin Q.totalCopies :=
    SectorDecomposition.sectorFlatEquiv (P := Q) (Q := P) perm τ with he
  have hd : ∀ s, P.flatDim s = Q.flatDim (e s) := fun s =>
    (SectorDecomposition.flatDim_sectorFlatEquiv (P := Q) (Q := P) perm
      (fun j => (hDim j).symm) τ s).symm
  have hrel : ∀ (s : Fin P.totalCopies) (i : α),
      Matrix.reindex (finCongr (hd s)) (finCongr (hd s))
          ((zflat s * P.flatWeight s) • P.flatBasis s i) =
        Q.flatWeight (e s) •
          ((matched_block_gauge (Q := Q) Yb (e s) :
              Matrix (Fin (Q.flatDim (e s))) (Fin (Q.flatDim (e s))) ℂ) *
            Q.flatBasis (e s) i *
            (((matched_block_gauge (Q := Q) Yb (e s))⁻¹ :
                GL (Fin (Q.flatDim (e s))) ℂ) :
              Matrix (Fin (Q.flatDim (e s))) (Fin (Q.flatDim (e s))) ℂ)) := by
    intro s i
    set j : Fin P.basisCount := (P.flatIndexEquiv.symm s).1 with hj
    set q : Fin (P.copies j) := (P.flatIndexEquiv.symm s).2 with hq
    have ht : Q.flatIndexEquiv.symm (e s) = ⟨perm j, τ j q⟩ := by
      rw [he, SectorDecomposition.sectorFlatEquiv_apply, Equiv.symm_apply_apply]
    have hQd : Q.flatDim (e s) = Q.basisDim (perm j) :=
      congrArg (fun x : (k : Fin Q.basisCount) × Fin (Q.copies k) =>
        Q.basisDim x.1) ht
    have hQw : Q.flatWeight (e s) = Q.weight (perm j) (τ j q) :=
      congrArg (fun x : (k : Fin Q.basisCount) × Fin (Q.copies k) =>
        Q.weight x.1 x.2) ht
    have hQb : Q.flatBasis (e s) ≍ Q.basis (perm j) :=
      congr_arg_heq (fun x : (k : Fin Q.basisCount) × Fin (Q.copies k) =>
        Q.basis x.1) ht
    have hQx : matched_block_gauge (Q := Q) Yb (e s) ≍ Yb (perm j) :=
      congr_arg_heq (fun x : (k : Fin Q.basisCount) × Fin (Q.copies k) =>
        Yb x.1) ht
    refine (Matrix.reindex (finCongr hQd) (finCongr hQd)).injective ?_
    rw [reindex_trans_finCongr,
      reindex_smul_conj_eq hQd (Q.flatWeight (e s)) (Q.weight (perm j) (τ j q))
        (Q.flatBasis (e s)) (Q.basis (perm j))
        (matched_block_gauge (Q := Q) Yb (e s)) (Yb (perm j)) hQw hQb hQx i]
    have hsmul : Matrix.reindex (finCongr ((hd s).trans hQd))
          (finCongr ((hd s).trans hQd))
          ((zflat s * P.flatWeight s) • P.flatBasis s i) =
        (z j q * P.weight j q) •
          Matrix.reindex (finCongr (hDim j)) (finCongr (hDim j)) (P.basis j i) := by
      have hcong : (hd s).trans hQd = hDim j := rfl
      rw [hcong]
      rfl
    rw [hsmul, reindex_finCongr_apply_eq_cast, hConj j i, smul_smul]
    congr 1
    rw [← hz j q]
    ring
  obtain ⟨Y, Y', hYY', hY'Y, hUnitary, hconj⟩ :=
    toTensorFromBlocks_conj_of_matched_blocks (α := α)
      (fun s => zflat s * P.flatWeight s) P.flatBasis
      Q.flatWeight Q.flatBasis e hd (matched_block_gauge (Q := Q) Yb) hrel
  refine ⟨Y, Y', hYY', hY'Y, ?_, ?_, ?_, ?_, ?_⟩
  · intro hYb
    exact hUnitary (fun s => hYb (Q.flatIndexEquiv.symm s).1)
  · rw [hZ, blockScalarMatrix_pow]
    have hone : (fun s : Fin P.totalCopies => zflat s ^ L) = fun _ => (1 : ℂ) := by
      funext s
      exact hzL _ _
    rw [hone, blockScalarMatrix_one]
  · intro i; rw [hZmul i, hZmulr i]
  · intro i; rw [hZmul i]; exact hconj i
  · exact sameMPV₂Pos_blockScalarMatrix_mul_toTensor P z period hzm
      (fun j N σ h => pgvwc07_stateVector_eq_zero_of_not_dvd (P.basis j) (hPer j) h σ)

end MPSTensor
