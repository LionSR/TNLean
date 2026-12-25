/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Matrix.DependentBlockDiagonal
public import TNLean.MPS.Tensor.Overlap
import TNLean.MPS.Tensor.Words.Basic
import TNLean.MPS.Tensor.Tactic
import QICLean.Algebra.Matrix.MatrixReindex
import QICLean.Algebra.Unitary.MatrixUnitaryBetween

/-!
# Direct sums of matrix product tensors

This file defines the block-diagonal tensor `toTensorFromBlocks` and proves its
word-evaluation and MPV expansions and `sameMPV₂Pos_of_coisometry_reconstruction`.
It does not depend on the gauge-equivalence theorems.

It also contains the following results.

* `MPSTensor.sum_blockInclusion_mul_conjTranspose`,
  `MPSTensor.blockInclusion_conjTranspose_mul_toTensorFromBlocks`: coordinate resolution of a
  dependent direct sum.
* `MPSTensor.exists_unitary_toTensorFromBlocks_of_resolution`: unitary assembly of a resolution of
  the bond space.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPTensor

universe u

/-- Build a block-diagonal tensor from raw block data: the letter `i` is the direct sum of the
letters `μ k • A k i`. -/
noncomputable def toTensorFromBlocks {α : Type u} {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k))) :
    MPTensor α (Fin (∑ k : Fin r, dim k)) := fun i =>
  (Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv)
    (Matrix.blockDiagonal' fun k => (μ k) • (A k i))

end MPTensor

namespace MPSTensor

section BlockAssembly

variable {d : ℕ}

/-- The coordinate inclusion of one dependent block into the flattened direct sum.

This is the coordinate inclusion underlying the block reconstruction in
arXiv:1606.00608, eq. `II_CF1`, lines 214--225. -/
noncomputable def blockInclusion {r : ℕ} (dim : Fin r → ℕ) (k : Fin r) :
    Matrix (Fin (∑ j : Fin r, dim j)) (Fin (dim k)) ℂ :=
  Matrix.reindex finSigmaFinEquiv (Equiv.refl _)
    (Matrix.sigmaBlockInclusion (fun j : Fin r => Fin (dim j)) k)

@[simp]
theorem blockInclusion_apply {r : ℕ} (dim : Fin r → ℕ) (k : Fin r)
    (x : Fin (∑ j : Fin r, dim j)) (y : Fin (dim k)) :
    blockInclusion dim k x y = if x = finSigmaFinEquiv ⟨k, y⟩ then 1 else 0 := by
  simp only [blockInclusion, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.refl_symm, Equiv.coe_refl, Matrix.sigmaBlockInclusion]
  by_cases h : x = finSigmaFinEquiv ⟨k, y⟩ <;>
    simp [h, Equiv.symm_apply_eq]

/-- A flattened dependent-block coordinate inclusion is an isometry. -/
theorem blockInclusion_conjTranspose_mul_self {r : ℕ} (dim : Fin r → ℕ) (k : Fin r) :
    (blockInclusion dim k)ᴴ * blockInclusion dim k = 1 := by
  let dim' := fun j : Fin r => Fin (dim j)
  let e : ((j : Fin r) × dim' j) ≃ Fin (∑ j, dim j) := finSigmaFinEquiv
  let E := Matrix.sigmaBlockInclusion dim' k
  change (Matrix.reindex e (Equiv.refl _) E)ᴴ *
      Matrix.reindex e (Equiv.refl _) E = 1
  rw [Matrix.conjTranspose_reindex]
  change Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) e Eᴴ *
      Matrix.reindexLinearEquiv ℂ ℂ e (Equiv.refl _) E = 1
  rw [Matrix.reindexLinearEquiv_mul ℂ ℂ (Equiv.refl _) e (Equiv.refl _),
    Matrix.sigmaBlockInclusion_isometry, Matrix.reindexLinearEquiv_one]

/-- Coordinate inclusions of distinct dependent blocks have orthogonal ranges. -/
theorem blockInclusion_conjTranspose_mul_eq_zero {r : ℕ} (dim : Fin r → ℕ)
    {k l : Fin r} (hkl : k ≠ l) :
    (blockInclusion dim k)ᴴ * blockInclusion dim l = 0 := by
  let dim' := fun j : Fin r => Fin (dim j)
  let e : ((j : Fin r) × dim' j) ≃ Fin (∑ j, dim j) := finSigmaFinEquiv
  let E := fun j => Matrix.sigmaBlockInclusion dim' j
  change (Matrix.reindex e (Equiv.refl _) (E k))ᴴ *
      Matrix.reindex e (Equiv.refl _) (E l) = 0
  rw [Matrix.conjTranspose_reindex]
  change Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) e (E k)ᴴ *
      Matrix.reindexLinearEquiv ℂ ℂ e (Equiv.refl _) (E l) = 0
  rw [Matrix.reindexLinearEquiv_mul ℂ ℂ (Equiv.refl _) e (Equiv.refl _),
    Matrix.sigmaBlockInclusion_conjTranspose_mul_of_ne dim' hkl,
    map_zero]

/-- A flattened dependent-block inclusion intertwines the assembled tensor with its
weighted block. This is the coordinate form of arXiv:1606.00608, eq. `II_CF1`,
lines 214--225. -/
theorem toTensorFromBlocks_mul_blockInclusion {α : Type*} {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    (k : Fin r) (i : α) :
    toTensorFromBlocks (α := α) μ A i * blockInclusion dim k =
      blockInclusion dim k * (μ k • A k i) := by
  let dim' := fun j : Fin r => Fin (dim j)
  let e : ((j : Fin r) × dim' j) ≃ Fin (∑ j, dim j) := finSigmaFinEquiv
  let E := Matrix.sigmaBlockInclusion dim' k
  let B := fun j : Fin r => μ j • A j i
  change Matrix.reindex e e (Matrix.blockDiagonal' B) *
      Matrix.reindex e (Equiv.refl _) E =
        Matrix.reindex e (Equiv.refl _) E * B k
  change Matrix.reindexLinearEquiv ℂ ℂ e e (Matrix.blockDiagonal' B) *
      Matrix.reindexLinearEquiv ℂ ℂ e (Equiv.refl _) E =
        Matrix.reindexLinearEquiv ℂ ℂ e (Equiv.refl _) E *
          Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) (Equiv.refl _) (B k)
  rw [Matrix.reindexLinearEquiv_mul ℂ ℂ e e (Equiv.refl _),
    Matrix.reindexLinearEquiv_mul ℂ ℂ e (Equiv.refl _) (Equiv.refl _),
    Matrix.blockDiagonal'_mul_sigmaBlockInclusion]

/-- Word evaluation of `toTensorFromBlocks` is the reindexed block diagonal of
the component word evaluations, with the scalar weight `μ k` contributing the
factor `(μ k) ^ w.length` on block `k`. -/
theorem evalWord_toTensorFromBlocks_eq_reindex_blockDiagonal {α : Type*}
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k))) (w : List α) :
    Kraus.evalWord (toTensorFromBlocks (α := α) (μ := μ) A) w =
      (Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv)
        (Matrix.blockDiagonal' fun k => (μ k) ^ w.length • Kraus.evalWord (A k) w) := by
  classical
  let γ := (k : Fin r) × Fin (dim k)
  let e : γ ≃ Fin (∑ k, dim k) := finSigmaFinEquiv
  let BD : α → Matrix γ γ ℂ := fun i => Matrix.blockDiagonal' (fun k => μ k • A k i)
  have hfun : (fun i : α => toTensorFromBlocks (α := α) (μ := μ) A i) =
      fun i => (Matrix.reindex e e) (BD i) := by
    funext i
    rfl
  calc
    Kraus.evalWord (toTensorFromBlocks (α := α) (μ := μ) A) w =
        (Matrix.reindex e e) (Kraus.evalWord BD w) := by
      simpa [toTensorFromBlocks, BD, e, hfun] using
        evalWord_reindex (e := e) (A := BD) w
    _ = (Matrix.reindex e e)
        (Matrix.blockDiagonal' fun k => (μ k) ^ w.length • Kraus.evalWord (A k) w) := by
      congr 1
      simpa [BD] using Kraus.evalWord_blockDiagonal'_smul (μ := μ) (A := A) w

/-- A tensor reconstructed through a coisometry has the same positive-length
closed-chain coefficients as the tensor on the retained space.

The positive-length restriction is necessary because the tensors may have
different bond dimensions, hence different length-zero traces. -/
theorem sameMPV₂Pos_of_coisometry_reconstruction
    {κ m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (T : MPTensor κ m) (B : MPTensor κ n) (U : Matrix n m ℂ)
    (hU : U * Uᴴ = 1)
    (hReconstruct : ∀ v, T v = Uᴴ * B v * U) :
    SameMPV₂Pos T B := by
  mpv_ext
  have hEval : ∀ (v : κ) (w : List κ),
      Kraus.evalWord T (v :: w) = Uᴴ * Kraus.evalWord B (v :: w) * U := by
    intro v w
    induction w generalizing v with
    | nil => simp [hReconstruct]
    | cons v' w ih =>
      change T v * Kraus.evalWord T (v' :: w) =
        Uᴴ * (B v * Kraus.evalWord B (v' :: w)) * U
      rw [hReconstruct v, ih v']
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hU, Matrix.one_mul]
  have hword : List.ofFn σ ≠ [] := by
    intro hzero
    have hlength := congrArg List.length hzero
    simp only [List.length_ofFn, List.length_nil] at hlength
    omega
  obtain ⟨v, w, hw⟩ := List.exists_cons_of_ne_nil hword
  simp only [mpv, coeff, hw]
  rw [hEval v w, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- The matrix product vectors of a weighted direct sum are the weighted sums of those of the
summands. -/
theorem mpv_blockDiagonal'_smul {α ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → Type*}
    [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)] (μ : ι → ℂ) (A : ∀ k, MPTensor α (n k))
    {N : ℕ} (σ : Fin N → α) :
    mpv (fun a ↦ Matrix.blockDiagonal' fun k ↦ μ k • A k a : MPTensor α (Σ k, n k)) σ =
      ∑ k, μ k ^ N * mpv (A k) σ := by
  simp [mpv, coeff, Kraus.evalWord_blockDiagonal'_smul, Matrix.trace_blockDiagonal',
    Matrix.trace_smul]

/-- MPV of `toTensorFromBlocks` expands as a sum over blocks. -/
theorem mpv_toTensorFromBlocks_eq_sum {α : Type*}
    {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : (k : Fin r) → MPTensor α (Fin (dim k)))
    {N : ℕ} (σ : Fin N → α) :
    mpv (toTensorFromBlocks (α := α) (μ := μ) A) σ =
      ∑ k : Fin r, (μ k) ^ N • mpv (A k) σ := by
  classical
  set w := List.ofFn σ with hw
  have hwlen : w.length = N := by simp [w]
  simp only [MPTensor.mpv, MPTensor.coeff, hw.symm, smul_eq_mul]
  rw [evalWord_toTensorFromBlocks_eq_reindex_blockDiagonal μ A w, Matrix.trace_reindex]
  rw [Matrix.trace_blockDiagonal']
  exact Finset.sum_congr rfl fun k _ => by simp [Matrix.trace_smul, hwlen]

/-- If a tensor has the same MPV family as a unit-weight block diagonal
assembly, then each MPV coefficient is the sum of the block coefficients. -/
theorem mpv_eq_sum_of_sameMPV_toTensorFromBlocks_one {α : Type*}
    {D r : ℕ} {dim : Fin r → ℕ}
    (T : MPTensor α (Fin D)) (blocks : (k : Fin r) → MPTensor α (Fin (dim k)))
    (hSame :
      SameMPV T (toTensorFromBlocks (α := α) (μ := fun _ : Fin r => (1 : ℂ)) blocks))
    {N : ℕ} (σ : Fin N → α) :
    mpv T σ = ∑ k : Fin r, mpv (blocks k) σ := by
  calc
    mpv T σ =
        mpv (toTensorFromBlocks (α := α) (μ := fun _ : Fin r => (1 : ℂ)) blocks) σ :=
      hSame N σ
    _ = ∑ k : Fin r, ((1 : ℂ) ^ N) • mpv (blocks k) σ := by
      rw [mpv_toTensorFromBlocks_eq_sum]
    _ = ∑ k : Fin r, mpv (blocks k) σ := by simp

/-- The overlap of two tensors with unit-weight block diagonal MPV
decompositions is the finite double sum of the overlaps of their blocks. -/
theorem mpvOverlap_eq_sum_of_sameMPV_toTensorFromBlocks_one
    {α : Type*} [Fintype α] {D₁ D₂ r : ℕ} {dimA dimB : Fin r → ℕ}
    (T₁ : MPTensor α (Fin D₁)) (T₂ : MPTensor α (Fin D₂))
    (blocksA : (k : Fin r) → MPTensor α (Fin (dimA k)))
    (blocksB : (k : Fin r) → MPTensor α (Fin (dimB k)))
    (hSameA :
      SameMPV T₁
        (toTensorFromBlocks (α := α) (μ := fun _ : Fin r => (1 : ℂ)) blocksA))
    (hSameB :
      SameMPV T₂
        (toTensorFromBlocks (α := α) (μ := fun _ : Fin r => (1 : ℂ)) blocksB))
    (N : ℕ) :
    mpvOverlap (α := α) T₁ T₂ N =
      ∑ u : Fin r, ∑ v : Fin r, mpvOverlap (α := α) (blocksA u) (blocksB v) N := by
  classical
  have hDecompA : ∀ σ : Fin N → α, mpv T₁ σ =
      ∑ u : Fin r, mpv (blocksA u) σ := by
    intro σ
    exact mpv_eq_sum_of_sameMPV_toTensorFromBlocks_one T₁ blocksA hSameA σ
  have hDecompB : ∀ σ : Fin N → α, mpv T₂ σ =
      ∑ v : Fin r, mpv (blocksB v) σ := by
    intro σ
    exact mpv_eq_sum_of_sameMPV_toTensorFromBlocks_one T₂ blocksB hSameB σ
  calc
    mpvOverlap (α := α) T₁ T₂ N =
        ∑ σ : Fin N → α, mpv T₁ σ * star (mpv T₂ σ) := rfl
    _ = ∑ σ : Fin N → α,
          (∑ u : Fin r, mpv (blocksA u) σ) *
            star (∑ v : Fin r, mpv (blocksB v) σ) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            rw [hDecompA σ, hDecompB σ]
    _ = ∑ σ : Fin N → α,
          ∑ u : Fin r, ∑ v : Fin r,
            mpv (blocksA u) σ * star (mpv (blocksB v) σ) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro u _
            rw [Finset.mul_sum]
    _ = ∑ u : Fin r, ∑ σ : Fin N → α,
          ∑ v : Fin r, mpv (blocksA u) σ * star (mpv (blocksB v) σ) := by
            rw [Finset.sum_comm]
    _ = ∑ u : Fin r, ∑ v : Fin r, ∑ σ : Fin N → α,
          mpv (blocksA u) σ * star (mpv (blocksB v) σ) := by
            refine Finset.sum_congr rfl ?_
            intro u _
            rw [Finset.sum_comm]
    _ = ∑ u : Fin r, ∑ v : Fin r,
          mpvOverlap (α := α) (blocksA u) (blocksB v) N := by
            simp [mpvOverlap]

end BlockAssembly

section BlockInclusionResolution

/-!
## Coordinate resolution of a dependent direct sum

The isometric inclusions of finitely many blocks resolve the identity, and
their adjoints intertwine a weighted block tensor with the selected block.
These exact matrix identities retain the coordinate maps needed when cyclic
sectors of different bond dimensions are assembled into one tensor.

Source: arXiv:1606.00608, equation `II_CF1`, lines 214--225.
-/

variable {d r : ℕ}

/-- The coordinate inclusions resolve the identity of a finite direct sum.
Source: arXiv:1606.00608, equation `II_CF1`, lines 214--225. -/
theorem sum_blockInclusion_mul_conjTranspose (dim : Fin r → ℕ) :
    ∑ j, blockInclusion dim j * (blockInclusion dim j)ᴴ = 1 := by
  let dim' := fun j : Fin r => Fin (dim j)
  let e : ((j : Fin r) × dim' j) ≃ Fin (∑ j, dim j) := finSigmaFinEquiv
  let E := fun j => Matrix.sigmaBlockInclusion dim' j
  have hDiag : Matrix.blockDiagonal' (fun j =>
      (1 : Matrix (dim' j) (dim' j) ℂ)) = 1 := Matrix.blockDiagonal'_one
  have hRaw : ∑ j, E j * (E j)ᴴ = 1 := by
    simpa only [Matrix.mul_one, hDiag, E] using
      (Matrix.blockDiagonal'_eq_sum_sigmaBlockInclusion
      (fun j => (1 : Matrix (dim' j) (dim' j) ℂ))).symm
  have hTerm (j : Fin r) :
      blockInclusion dim j * (blockInclusion dim j)ᴴ =
        Matrix.reindexLinearEquiv ℂ ℂ e e (E j * (E j)ᴴ) := by
    change Matrix.reindex e (Equiv.refl _) (E j) *
      (Matrix.reindex e (Equiv.refl _) (E j))ᴴ = _
    rw [Matrix.conjTranspose_reindex]
    exact Matrix.reindexLinearEquiv_mul ℂ ℂ e (Equiv.refl _) e (E j) (E j)ᴴ
  simp only [hTerm, ← map_sum, hRaw, Matrix.reindexLinearEquiv_one]

/-- The inclusion of the only block of a direct sum of one block is a coisometry. -/
theorem blockInclusion_one_mul_conjTranspose (D : ℕ) :
    blockInclusion (fun _ : Fin 1 => D) 0 * (blockInclusion (fun _ : Fin 1 => D) 0)ᴴ =
      (1 : Matrix (Fin (∑ _ : Fin 1, D)) (Fin (∑ _ : Fin 1, D)) ℂ) :=
  (Fin.sum_univ_one _).symm.trans (sum_blockInclusion_mul_conjTranspose fun _ : Fin 1 => D)

/-- A tensor is the compression of the direct sum whose only block is the tensor itself,
with weight one. Source: arXiv:1606.00608, equation `II_CF1`, lines 214--225. -/
theorem eq_blockInclusion_one_compression {α : Type*} {D : ℕ} (A : MPTensor α (Fin D)) (i : α) :
    A i = (blockInclusion (fun _ : Fin 1 => D) 0)ᴴ *
      toTensorFromBlocks (fun _ : Fin 1 => (1 : ℂ)) (fun _ : Fin 1 => A) i *
        blockInclusion (fun _ : Fin 1 => D) 0 := by
  rw [Matrix.mul_assoc, toTensorFromBlocks_mul_blockInclusion, one_smul, ← Matrix.mul_assoc,
    blockInclusion_conjTranspose_mul_self, Matrix.one_mul]

/-- The adjoint coordinate inclusion intertwines a weighted direct sum with
its selected block. Source: arXiv:1606.00608, equation `II_CF1`, lines 214--225. -/
theorem blockInclusion_conjTranspose_mul_toTensorFromBlocks {α : Type*}
    {dim : Fin r → ℕ} (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (k : Fin r) (i : α) :
    (blockInclusion dim k)ᴴ * toTensorFromBlocks (α := α) μ A i =
      (μ k • A k i) * (blockInclusion dim k)ᴴ := by
  let dim' := fun j : Fin r => Fin (dim j)
  let e : ((j : Fin r) × dim' j) ≃ Fin (∑ j, dim j) := finSigmaFinEquiv
  let E := Matrix.sigmaBlockInclusion dim' k
  let B := fun j : Fin r => μ j • A j i
  change (Matrix.reindex e (Equiv.refl _) E)ᴴ *
      Matrix.reindex e e (Matrix.blockDiagonal' B) =
        B k * (Matrix.reindex e (Equiv.refl _) E)ᴴ
  rw [Matrix.conjTranspose_reindex]
  change Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) e Eᴴ *
      Matrix.reindexLinearEquiv ℂ ℂ e e (Matrix.blockDiagonal' B) =
        Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) (Equiv.refl _) (B k) *
          Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) e Eᴴ
  rw [Matrix.reindexLinearEquiv_mul ℂ ℂ (Equiv.refl _) e e,
    Matrix.reindexLinearEquiv_mul ℂ ℂ (Equiv.refl _) (Equiv.refl _) e,
    Matrix.sigmaBlockInclusion_conjTranspose_mul_blockDiagonal']

/-- A unit-weight direct sum of trace-preserving tensors is trace preserving.
Source: arXiv:1708.00029, irreducible form II, lines 313--332. -/
theorem isLeftCanonical_toTensorFromBlocks_one {α : Type*} [Fintype α] {dim : Fin r → ℕ}
    (A : (k : Fin r) → MPTensor α (Fin (dim k))) (hA : ∀ k, IsLeftCanonical (A k)) :
    IsLeftCanonical (toTensorFromBlocks (fun _ ↦ 1) A) := by
  let φ := Matrix.reindexAlgEquiv ℂ ℂ (finSigmaFinEquiv (n := dim))
  change ∑ i, (φ (Matrix.blockDiagonal' fun k ↦ (1 : ℂ) • A k i))ᴴ *
    φ (Matrix.blockDiagonal' fun k ↦ (1 : ℂ) • A k i) = 1
  have hterm (i : α) : (φ (Matrix.blockDiagonal' fun k ↦ (1 : ℂ) • A k i))ᴴ *
      φ (Matrix.blockDiagonal' fun k ↦ (1 : ℂ) • A k i) =
        φ (Matrix.blockDiagonal'AddMonoidHom _ _ ℂ fun k ↦ (A k i)ᴴ * A k i) := by
    rw [Matrix.blockDiagonal'AddMonoidHom_apply, Matrix.blockDiagonal'_mul, map_mul,
      ← Matrix.blockDiagonal'_conjTranspose]
    simp only [one_smul]
    rfl
  simp only [hterm, ← map_sum]
  rw [show (∑ i, fun k ↦ (A k i)ᴴ * A k i) = 1 from funext fun k ↦ by
    rw [Finset.sum_apply]; exact hA k]
  exact (congrArg φ Matrix.blockDiagonal'_one).trans (map_one φ)

end BlockInclusionResolution

section BlockIsometryAssembly

/-!
## Unitary assembly of a resolution of the bond space

A family of column matrices whose range operators sum to the identity and whose
column counts sum to the ambient dimension concatenates to a unitary matrix.
If each column matrix intertwines a tensor with one block, this unitary identifies
the tensor with the direct sum of those blocks while retaining every inclusion.

This is the change of bond coordinates implicit in arXiv:1708.00029,
`lem:blocking-arbitrary`, lines 432–456, used before Theorem 4.1's phase construction.
-/

variable {D r : ℕ} {dim : Fin r → ℕ}

private theorem exists_unitary_with_columns (V : (a : Fin r) → Matrix (Fin D) (Fin (dim a)) ℂ)
    (hsum : ∑ a, V a * (V a)ᴴ = 1) (hdim : ∑ a, dim a = D) :
    ∃ U : Matrix (Fin D) (Fin (∑ a, dim a)) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ∀ x a y, U x (finSigmaFinEquiv ⟨a, y⟩) = V a x y := by
  let U : Matrix (Fin D) (Fin (∑ a, dim a)) ℂ :=
    fun x y ↦ V ((finSigmaFinEquiv (n := dim)).symm y).1 x ((finSigmaFinEquiv (n := dim)).symm y).2
  have hinv (s : (a : Fin r) × Fin (dim a)) :
      (finSigmaFinEquiv (n := dim)).symm (finSigmaFinEquiv s) = s :=
    (finSigmaFinEquiv (n := dim)).symm_apply_apply s
  have hU (x a y) : U x (finSigmaFinEquiv ⟨a, y⟩) = V a x y := by
    dsimp only [U]
    rw [hinv]
  have hco : U * Uᴴ = 1 := by
    rw [← hsum]
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply]
    rw [← Equiv.sum_comp (finSigmaFinEquiv (n := dim))]
    simp only [Fintype.sum_sigma, hU]
  refine ⟨U, hco, ?_, ?_⟩
  · exact (Matrix.IsCoisometry.isUnitaryBetween_of_card_eq U hco
      (by simpa using hdim.symm)).1
  · exact hU

private theorem mul_blockInclusion_apply (U : Matrix (Fin D) (Fin (∑ a, dim a)) ℂ)
    (a : Fin r) (x : Fin D) (y : Fin (dim a)) :
    (U * blockInclusion dim a) x y = U x (finSigmaFinEquiv ⟨a, y⟩) := by
  simp [Matrix.mul_apply, blockInclusion_apply]

/-- Assemble an identity resolution into a unitary block decomposition, preserving
its prescribed inclusions. The total column count prevents a proper coisometry.
Source: arXiv:1708.00029, `lem:blocking-arbitrary`, lines 432–456. -/
theorem exists_unitary_toTensorFromBlocks_of_resolution {α : Type*} [Finite α]
    (A : MPTensor α (Fin D)) (B : (a : Fin r) → MPTensor α (Fin (dim a)))
    (V : (a : Fin r) → Matrix (Fin D) (Fin (dim a)) ℂ)
    (hsum : ∑ a, V a * (V a)ᴴ = 1) (hdim : ∑ a, dim a = D)
    (hinter : ∀ a i, A i * V a = V a * B a i) :
    ∃ U : Matrix (Fin D) (Fin (∑ a, dim a)) ℂ,
      U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      (∀ a, U * blockInclusion dim a = V a) ∧
      ∀ i, A i = U * toTensorFromBlocks (fun _ ↦ 1) B i * Uᴴ := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨U, hco, hiso, hU⟩ := exists_unitary_with_columns V hsum hdim
  have hinc (a) : U * blockInclusion dim a = V a := by
    ext x y
    rw [mul_blockInclusion_apply, hU]
  refine ⟨U, hco, hiso, hinc, ?_⟩
  intro i
  have hi : A i * U = U * toTensorFromBlocks (fun _ ↦ 1) B i := by
    ext x y
    obtain ⟨⟨a, z⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    have he : (A i * U) * blockInclusion dim a =
        (U * toTensorFromBlocks (fun _ ↦ 1) B i) * blockInclusion dim a := by
      rw [Matrix.mul_assoc, hinc, hinter, Matrix.mul_assoc,
        toTensorFromBlocks_mul_blockInclusion, one_smul, ← Matrix.mul_assoc, hinc]
    simpa only [mul_blockInclusion_apply] using congrFun (congrFun he x) z
  calc
    A i = A i * (U * Uᴴ) := by rw [hco, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hi]

end BlockIsometryAssembly

end MPSTensor
