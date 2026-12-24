/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Compression.RingEmbedding

/-!
# Deciding identities between sparse matrices over exact rings

The worked examples check identities between explicit matrices over an exact ring, such as the
golden or the Eisenstein integers, by kernel evaluation. Most entries of these matrices vanish,
and nearly all the time of the evaluation goes into multiplying by zero: one product of two
golden integers is more than twenty integer operations.

This file gives matrix products, Kronecker products, scalar multiples, word evaluations and the
bond-space products `mulTensorR` and `actTensorR` in a form that skips the vanishing factors, and
the tactic `decide_sparse`, which rewrites a goal into that form before calling
`decide +kernel`.

## Main definitions

* `Matrix.sparseMulEntry`: the product of two elements, skipped when one of them is zero or one.
* `Matrix.sparseDot`: the dot product of two vectors, skipping vanishing factors.
* `Matrix.sparseMul`, `Matrix.sparseSmul`, `Matrix.sparseKronecker`, `MPSTensor.sparseEvalWord`,
  `MPSTensor.sparseMulTensor`, `MPSTensor.sparseActTensor`: the corresponding matrix operations.
* `Matrix.tabulate`: a matrix whose entries are each evaluated only once; insert it around a
  matrix that is costly to evaluate and is used several times.
* `sparse_matrix_form [h₁, …]`: rewrite with the sparse forms and the given lemmas.
* `decide_sparse [h₁, …]`: the same, followed by `decide +kernel`.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace Matrix

section Defs

variable {R : Type*} [DecidableEq R] [Zero R] [One R] [Mul R]

/-- The product of two elements, multiplied out only when neither of them is zero or one. -/
def sparseMulEntry (a b : R) : R :=
  if a = 0 then 0 else if b = 0 then 0 else if a = 1 then b else if b = 1 then a else a * b

/-- The dot product of two vectors, evaluated only on indices where both entries are nonzero. -/
def sparseDot [Add R] : (n : ℕ) → (Fin n → R) → (Fin n → R) → R
  | 0, _, _ => 0
  | n + 1, f, g =>
    if f 0 = 0 then sparseDot n (fun i => f i.succ) (fun i => g i.succ)
    else if g 0 = 0 then sparseDot n (fun i => f i.succ) (fun i => g i.succ)
    else sparseMulEntry (f 0) (g 0) + sparseDot n (fun i => f i.succ) (fun i => g i.succ)

/-- The matrix product with entries evaluated by `Matrix.sparseDot`. -/
def sparseMul [Add R] {l o : Type*} {n : ℕ} (A : Matrix l (Fin n) R) (B : Matrix (Fin n) o R) :
    Matrix l o R :=
  fun i j => sparseDot n (A i) (fun k => B k j)

/-- The scalar multiple with entries evaluated by `Matrix.sparseMulEntry`. -/
def sparseSmul {l o : Type*} (c : R) (A : Matrix l o R) : Matrix l o R :=
  fun i j => sparseMulEntry c (A i j)

/-- The Kronecker product with entries evaluated by `Matrix.sparseMulEntry`. -/
def sparseKronecker {l m n o : Type*} (A : Matrix l m R) (B : Matrix n o R) :
    Matrix (l × n) (m × o) R :=
  fun i j => sparseMulEntry (A i.1 j.1) (B i.2 j.2)

end Defs

/-- The value of a function on `Fin n` at the index of value `k`, found by counting up from
zero. Equal indices written differently thus lead to the same term, which the kernel evaluates
only once. -/
def tabulateRow {R : Type*} [Zero R] : (n : ℕ) → (Fin n → R) → ℕ → R
  | 0, _, _ => 0
  | _ + 1, f, 0 => f 0
  | n + 1, f, k + 1 => tabulateRow n (fun i => f i.succ) k

/-- A matrix with its entries read through `Matrix.tabulateRow`, so that kernel evaluation
computes each entry only once. It equals the given matrix, `Matrix.tabulate_eq`. -/
def tabulate {R : Type*} [Zero R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    Matrix (Fin m) (Fin n) R :=
  fun i j => tabulateRow m (fun i => tabulateRow n (A i) j) i

theorem tabulateRow_eq {R : Type*} [Zero R] {n : ℕ} (f : Fin n → R) (i : Fin n) :
    tabulateRow n f i = f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (fun i => f i.succ) i

theorem tabulate_eq {R : Type*} [Zero R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    tabulate A = A := by
  ext i j
  exact (tabulateRow_eq (fun i => tabulateRow n (A i) j) i).trans (tabulateRow_eq (A i) j)

variable {R : Type*} [DecidableEq R] [NonAssocSemiring R]

theorem mul_eq_sparseMulEntry (a b : R) : a * b = sparseMulEntry a b := by
  unfold sparseMulEntry
  split_ifs with ha hb ha' hb'
  · rw [ha, zero_mul]
  · rw [hb, mul_zero]
  · rw [ha', one_mul]
  · rw [hb', mul_one]
  · rfl

/-- A finite sum of products is a sparse dot product. -/
theorem sum_mul_eq_sparseDot {n : ℕ} (f g : Fin n → R) :
    ∑ k, f k * g k = sparseDot n f g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_succ, ih, sparseDot, ← mul_eq_sparseMulEntry]
    split_ifs with hf hg
    · rw [hf, zero_mul, zero_add]
    · rw [hg, mul_zero, zero_add]
    · rfl

theorem mul_eq_sparseMul {l o : Type*} {n : ℕ} (A : Matrix l (Fin n) R)
    (B : Matrix (Fin n) o R) : A * B = sparseMul A B := by
  ext i j
  exact (Matrix.mul_apply ..).trans (sum_mul_eq_sparseDot _ _)

/-- The sparse form of a matrix product over an index type other than `Fin n`, for use as an
additional lemma of `decide_sparse`. -/
theorem mul_eq_sum_sparseMulEntry {l m o : Type*} [Fintype m] (A : Matrix l m R)
    (B : Matrix m o R) : A * B = Matrix.of fun i j => ∑ k, sparseMulEntry (A i k) (B k j) := by
  ext i j
  exact (Matrix.mul_apply ..).trans (Finset.sum_congr rfl fun _ _ => mul_eq_sparseMulEntry _ _)

theorem smul_eq_sparseSmul {l o : Type*} (c : R) (A : Matrix l o R) :
    c • A = sparseSmul c A := by
  ext i j
  exact mul_eq_sparseMulEntry _ _

theorem kronecker_eq_sparseKronecker {l m n o : Type*} (A : Matrix l m R) (B : Matrix n o R) :
    A ⊗ₖ B = sparseKronecker A B := by
  ext i j
  exact mul_eq_sparseMulEntry _ _

/-- A finite sum of scalar multiples of matrices has sparse dot products as entries. -/
theorem sum_smul_eq_sparse {l o : Type*} {n : ℕ} (c : Fin n → R) (A : Fin n → Matrix l o R) :
    ∑ k, c k • A k = of fun i j => sparseDot n c (fun k => A k i j) := by
  ext i j
  rw [Matrix.sum_apply]
  exact sum_mul_eq_sparseDot _ _

/-- A finite sum of Kronecker products has sparse dot products as entries. -/
theorem sum_kronecker_eq_sparse {l m o q : Type*} {n : ℕ} (A : Fin n → Matrix l m R)
    (B : Fin n → Matrix o q R) :
    ∑ k, A k ⊗ₖ B k =
      of fun i j => sparseDot n (fun k => A k i.1 j.1) (fun k => B k i.2 j.2) := by
  ext i j
  rw [Matrix.sum_apply]
  exact sum_mul_eq_sparseDot _ _

end Matrix

namespace MPSTensor

variable {R : Type*} [CommRing R] [DecidableEq R] {d D D₁ D₂ : ℕ}

/-- Word evaluation by sparse matrix products. -/
def sparseEvalWord {α : Type*} (A : α → Matrix (Fin D) (Fin D) R) :
    List α → Matrix (Fin D) (Fin D) R
  | [] => 1
  | i :: w => Matrix.sparseMul (A i) (sparseEvalWord A w)

/-- The bond-space product of two tensors with entries evaluated by `Matrix.sparseDot`. -/
def sparseMulTensor (M : Fin d × Fin d → Matrix (Fin D₁) (Fin D₁) R)
    (N : Fin d × Fin d → Matrix (Fin D₂) (Fin D₂) R) (ik : Fin d × Fin d) :
    Matrix (Fin (D₁ * D₂)) (Fin (D₁ * D₂)) R :=
  fun x y => Matrix.sparseDot d (fun j => M (ik.1, j) x.divNat y.divNat)
    (fun j => N (j, ik.2) x.modNat y.modNat)

/-- The bond-space action of a tensor on a state tensor with entries evaluated by
`Matrix.sparseDot`. -/
def sparseActTensor (M : Fin d × Fin d → Matrix (Fin D₁) (Fin D₁) R)
    (A : Fin d → Matrix (Fin D₂) (Fin D₂) R) (i : Fin d) :
    Matrix (Fin (D₁ * D₂)) (Fin (D₁ * D₂)) R :=
  fun x y => Matrix.sparseDot d (fun j => M (i, j) x.divNat y.divNat)
    (fun j => A j x.modNat y.modNat)

theorem evalWordR_eq_sparseEvalWord {α : Type*} (A : α → Matrix (Fin D) (Fin D) R)
    (w : List α) : evalWordR A w = sparseEvalWord A w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [evalWordR, sparseEvalWord, ih, Matrix.mul_eq_sparseMul]

theorem mulTensorR_eq_sparseMulTensor (M : Fin d × Fin d → Matrix (Fin D₁) (Fin D₁) R)
    (N : Fin d × Fin d → Matrix (Fin D₂) (Fin D₂) R) :
    mulTensorR M N = sparseMulTensor M N := by
  ext ik x y
  rw [sparseMulTensor, ← Matrix.sum_mul_eq_sparseDot, mulTensorR, Matrix.submatrix_apply,
    Matrix.sum_apply]
  rfl

theorem mulTensorR_apply_eq_sparseMulTensor (M : Fin d × Fin d → Matrix (Fin D₁) (Fin D₁) R)
    (N : Fin d × Fin d → Matrix (Fin D₂) (Fin D₂) R) (ik : Fin d × Fin d) :
    mulTensorR M N ik = sparseMulTensor M N ik := by
  rw [mulTensorR_eq_sparseMulTensor]

omit [DecidableEq R] in
/-- A letter of the bond-space product vanishes when each of its summands has a vanishing
factor. -/
theorem mulTensorR_eq_zero {M : Fin d × Fin d → Matrix (Fin D₁) (Fin D₁) R}
    {N : Fin d × Fin d → Matrix (Fin D₂) (Fin D₂) R} {i k : Fin d}
    (h : ∀ j, M (i, j) = 0 ∨ N (j, k) = 0) : mulTensorR M N (i, k) = 0 := by
  have hsum : ∑ j, M (i, j) ⊗ₖ N (j, k) = 0 := Finset.sum_eq_zero fun j _ => by
    rcases h j with h | h
    · rw [h, Matrix.zero_kronecker]
    · rw [h, Matrix.kronecker_zero]
  rw [mulTensorR, hsum, Matrix.submatrix_zero]
  rfl

theorem actTensorR_eq_sparseActTensor (M : Fin d × Fin d → Matrix (Fin D₁) (Fin D₁) R)
    (A : Fin d → Matrix (Fin D₂) (Fin D₂) R) :
    actTensorR M A = sparseActTensor M A := by
  ext i x y
  rw [sparseActTensor, ← Matrix.sum_mul_eq_sparseDot, actTensorR, Matrix.submatrix_apply,
    Matrix.sum_apply]
  rfl

theorem actTensorR_apply_eq_sparseActTensor (M : Fin d × Fin d → Matrix (Fin D₁) (Fin D₁) R)
    (A : Fin d → Matrix (Fin D₂) (Fin D₂) R) (i : Fin d) :
    actTensorR M A i = sparseActTensor M A i := by
  rw [actTensorR_eq_sparseActTensor]

end MPSTensor

/-- `sparse_matrix_form [h₁, …]` rewrites matrix products, Kronecker products, scalar multiples,
word evaluations and bond-space products in the goal into the forms that skip vanishing factors,
and quantifiers over pairs into successive ones, whose enumeration is faster. The optional lemmas
unfold definitions that hide such products. -/
macro "sparse_matrix_form" " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic|
    simp only [$hs,*, Sigma.forall, Prod.forall, ↓Matrix.sum_smul_eq_sparse,
      ↓Matrix.sum_kronecker_eq_sparse, Matrix.mul_eq_sparseMul, Matrix.sum_mul_eq_sparseDot,
      Matrix.smul_eq_sparseSmul, Matrix.kronecker_eq_sparseKronecker,
      MPSTensor.evalWordR_eq_sparseEvalWord, MPSTensor.mulTensorR_eq_sparseMulTensor,
      MPSTensor.mulTensorR_apply_eq_sparseMulTensor, MPSTensor.actTensorR_eq_sparseActTensor,
      MPSTensor.actTensorR_apply_eq_sparseActTensor])

/-- `decide_sparse [h₁, …]` decides an identity between explicit matrices over an exact ring by
kernel evaluation, after `sparse_matrix_form [h₁, …]`. -/
macro "decide_sparse" " [" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (sparse_matrix_form [$hs,*]; decide +kernel))

/-- `decide_sparse` without additional lemmas. -/
macro "decide_sparse" : tactic =>
  `(tactic| (sparse_matrix_form [Matrix.mul_eq_sparseMul]; decide +kernel))
