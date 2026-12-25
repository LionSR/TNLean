/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Correlation.StationaryPhysicalDensity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import QICLean.Algebra.Matrix.MatrixTracePairing
import QICLean.Channel.Irreducible.AdjointFamily
import QICLean.Channel.KrausMap.KrausMap
import QICLean.Channel.Schwarz.Closure
import QICLean.Kraus.Transfer
import TNLean.Algebra.PowerConvergence

/-!
# The spectrum of a block of an infinite chain and of a cut

Let the transfer map `E` of a tensor `A` have the simple eigenvalue `1`, all others being strictly
inside the unit disk, with `E R = R`, `E* L = L` and `tr (L R) = 1`. No gauge is fixed.

The block of `N` sites of the infinite chain has the density matrix with the entries
`tr (L A_s R A_t†)`. Its nonzero eigenvalues are those of a matrix of size `D²`, the matrix `F` of
the review, which converges to `(R L)ᵀ ⊗ R L`; in the limit the eigenvalues are the products of two
eigenvalues of `L R`.

The state `∑ (l A_s A_t r) |s⟩ ⊗ |t⟩` of an open chain, with boundary vectors `l` and `r`, is cut
between its two halves. The squares of its Schmidt coefficients are the eigenvalues of `Y X`, where
`X` and `Y` are the images of the boundary vectors under the powers of `E*` and `E`. After
normalization they converge to the eigenvalues of `R L`, which are those of `L R`.

The limits are stated for the matrices, and for all traces of powers of the density matrices.

## References

* [Cirac, Pérez-García, Schuch, Verstraete, *Matrix product states and projected entangled pair
  states*, arXiv:2011.12127, Section II.D, lines 430–443]
-/

@[expose] public section

open Filter Polynomial Topology
open scoped Kronecker Matrix ComplexOrder

namespace MPSTensor

variable {d D : ℕ}

/-- The density matrix of `N` consecutive sites of the infinite chain, with the left and right
fixed points `L` and `R` in an arbitrary gauge. For `R = 1` it is `stationaryBlockDensity`.
Source: CPGSV21, line 430. -/
noncomputable def chainBlockDensity (A : MPSTensor d D) (L R : Matrix (Fin D) (Fin D) ℂ) (N : ℕ) :
    Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  physicalMatrix (Kraus.block A N) * (Lᵀ ⊗ₖ R) * (physicalMatrix (Kraus.block A N))ᴴ

theorem chainBlockDensity_apply (A : MPSTensor d D) (L R : Matrix (Fin D) (Fin D) ℂ) (N : ℕ)
    (s t : Fin N → Fin d) :
    chainBlockDensity A L R N s t =
      (L * Kraus.evalWord A (List.ofFn s) * R * (Kraus.evalWord A (List.ofFn t))ᴴ).trace := by
  rw [chainBlockDensity, ← physicalMatrix_mul_left_right, physicalMatrix_mul_conjTranspose_apply]
  simp only [Kraus.block_apply]

theorem chainBlockDensity_one (A : MPSTensor d D) (L : Matrix (Fin D) (Fin D) ℂ) (N : ℕ) :
    chainBlockDensity A L 1 N = stationaryBlockDensity A L N := rfl

/-- The matrix of size `D²` with the nonzero eigenvalues of the density matrix of `N` sites; its
second factor is `E ^ N` with its indices rearranged. Source: CPGSV21, line 442, the matrix `F`. -/
noncomputable def chainBlockComparison (A : MPSTensor d D) (L R : Matrix (Fin D) (Fin D) ℂ)
    (N : ℕ) : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  (Lᵀ ⊗ₖ R) * Matrix.of fun a b ↦ (Kraus.mapLM A ^ N) (Matrix.single b.2 a.2 1) b.1 a.1

private lemma chainBlockComparison_eq (A : MPSTensor d D) (L R : Matrix (Fin D) (Fin D) ℂ)
    (N : ℕ) : chainBlockComparison A L R N =
      (Lᵀ ⊗ₖ R) * ((physicalMatrix (Kraus.block A N))ᴴ * physicalMatrix (Kraus.block A N)) := by
  rw [chainBlockComparison]
  congr 1
  ext a b
  rw [conjTranspose_physicalMatrix_mul_apply, Kraus.transferMap_block, Matrix.of_apply]

/-- The density matrix of `N` sites and the comparison matrix of size `D²` have the same nonzero
eigenvalues, with multiplicities. Source: CPGSV21, line 442. -/
theorem charpoly_chainBlockDensity (A : MPSTensor d D) (L R : Matrix (Fin D) (Fin D) ℂ) (N : ℕ) :
    X ^ (D * D) * (chainBlockDensity A L R N).charpoly =
      X ^ d ^ N * (chainBlockComparison A L R N).charpoly := by
  have h := Matrix.charpoly_mul_comm' (physicalMatrix (Kraus.block A N))
    ((Lᵀ ⊗ₖ R) * (physicalMatrix (Kraus.block A N))ᴴ)
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (Lᵀ ⊗ₖ R), ← chainBlockComparison_eq] at h
  simpa [chainBlockDensity, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] using h

private lemma trace_mul_pow_comm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℂ) (N : Matrix n m ℂ) (k : ℕ) :
    ((M * N) ^ (k + 1)).trace = ((N * M) ^ (k + 1)).trace := by
  have h (k : ℕ) : (M * N) ^ k * M = M * (N * M) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc M N M, ← Matrix.mul_assoc _ M,
        ih, Matrix.mul_assoc, ← pow_succ]
  rw [pow_succ, ← Matrix.mul_assoc, h, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

section Limit

variable (A : MPSTensor d D) {L R : Matrix (Fin D) (Fin D) ℂ}
  (hSimple : (Kraus.mapLM A).charpoly.rootMultiplicity 1 = 1)
  (hSpec : ∀ z : ℂ, Module.End.HasEigenvalue (Kraus.mapLM A) z → z ≠ 1 → ‖z‖ < 1)
  (hR : Kraus.mapLM A R = R) (hL : Kraus.mapLM (fun i ↦ (A i)ᴴ) L = L) (hLR : (L * R).trace = 1)

include hSimple hSpec hR hL hLR

/-- The powers of the transfer map converge to `X ↦ tr (L X) R`.
Source: CPGSV21, line 442. -/
theorem tendsto_mapLM_pow_of_simpleEigenvalue (X : Matrix (Fin D) (Fin D) ℂ) :
    Tendsto (fun N ↦ (Kraus.mapLM A ^ N) X) atTop (𝓝 ((L * X).trace • R)) := by
  let _ : NormedAddCommGroup (Matrix (Fin D) (Fin D) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix (Fin D) (Fin D) ℂ) := Matrix.normedSpace
  refine tendsto_pow_rankOne_of_simpleEigenvalue_one (Kraus.mapLM A) hSimple hSpec hR
    (φ := Matrix.traceLinearMap (Fin D) ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ L) ?_ hLR X
  ext1 Y
  change (L * Kraus.mapLM A Y).trace = (L * Y).trace
  rw [Kraus.trace_mul_mapLM_adjoint A rfl, hL]

/-- The powers of the dual transfer map converge to `X ↦ tr (X R) L`. -/
theorem tendsto_mapLM_conjTranspose_pow_of_simpleEigenvalue (X : Matrix (Fin D) (Fin D) ℂ) :
    Tendsto (fun N ↦ (Kraus.mapLM (fun i ↦ (A i)ᴴ) ^ N) X) atTop (𝓝 ((X * R).trace • L)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have h (Y : Matrix (Fin D) (Fin D) ℂ) : Y i j = (Y * Matrix.single j i 1).trace := by
    simp [Matrix.trace_mul_single]
  have key := (tendsto_mapLM_pow_of_simpleEigenvalue A hSimple hSpec hR hL hLR
    (Matrix.single j i 1)).const_mul X
  have ht := (continuous_id.matrix_trace.tendsto _).comp key
  refine (ht.congr fun N ↦ ?_).trans_eq ?_
  · refine .trans ?_ (h _).symm
    rw [← Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose, ← Matrix.traceAdjointMap_pow,
      Matrix.trace_traceAdjointMap_mul]
    rfl
  · congr 1
    rw [id, Matrix.mul_smul, Matrix.trace_smul, Matrix.smul_apply, h L, smul_eq_mul, smul_eq_mul,
      mul_comm]

/-- The Gram matrix of the matrices of a long block converges to `Rᵀ ⊗ L`. -/
theorem tendsto_conjTranspose_physicalMatrix_mul :
    Tendsto (fun N ↦ (physicalMatrix (Kraus.block A N))ᴴ * physicalMatrix (Kraus.block A N)) atTop
      (𝓝 (Rᵀ ⊗ₖ L)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  have h := ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp
    (tendsto_mapLM_pow_of_simpleEigenvalue A hSimple hSpec hR hL hLR
      (Matrix.single b.2 a.2 1))) b.1)) a.1)
  simp only [conjTranspose_physicalMatrix_mul_apply, Kraus.transferMap_block]
  simpa [Matrix.trace_mul_single, mul_comm] using h

/-- The comparison matrix of a long block converges to `(R L)ᵀ ⊗ R L`: the spectrum of a long block
of the infinite chain is that of `L R` for each of its two ends. Source: CPGSV21, line 442. -/
theorem tendsto_chainBlockComparison :
    Tendsto (chainBlockComparison A L R) atTop (𝓝 ((R * L)ᵀ ⊗ₖ (R * L))) := by
  have := (tendsto_conjTranspose_physicalMatrix_mul A hSimple hSpec hR hL hLR).const_mul (Lᵀ ⊗ₖ R)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul] at this
  exact this.congr fun N ↦ (chainBlockComparison_eq A L R N).symm

/-- All traces of powers of the density matrix of a long block converge to the squares of those of
`L R`. Source: CPGSV21, line 442. -/
theorem tendsto_trace_chainBlockDensity_pow (k : ℕ) :
    Tendsto (fun N ↦ ((chainBlockDensity A L R N) ^ (k + 1)).trace) atTop
      (𝓝 (((L * R) ^ (k + 1)).trace ^ 2)) := by
  have h := (continuous_id.matrix_trace.tendsto _).comp
    ((tendsto_chainBlockComparison A hSimple hSpec hR hL hLR).pow (k + 1))
  refine (h.congr fun N ↦ ?_).trans_eq ?_
  · change ((chainBlockComparison A L R N) ^ (k + 1)).trace = _
    rw [chainBlockComparison_eq, ← Matrix.mul_assoc, trace_mul_pow_comm, ← Matrix.mul_assoc,
      chainBlockDensity]
  · have hk (M N : Matrix (Fin D) (Fin D) ℂ) (n : ℕ) : (M ⊗ₖ N) ^ n = (M ^ n) ⊗ₖ (N ^ n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, ← pow_succ, ← pow_succ]
    rw [id, hk, Matrix.trace_kronecker, ← Matrix.transpose_pow, Matrix.trace_transpose,
      trace_mul_pow_comm R L, sq]

end Limit

/-! ### One cut of an open chain -/

/-- The coefficients `l A_s A_t r` of an open chain with the boundary vectors `l` and `r`, as a
matrix between the first `m` and the last `n` sites. -/
noncomputable def openCutMatrix (A : MPSTensor d D) (l r : Fin D → ℂ) (m n : ℕ) :
    Matrix (Fin m → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun s t ↦
    l ⬝ᵥ ((Kraus.evalWord A (List.ofFn s) * Kraus.evalWord A (List.ofFn t)) *ᵥ r)

/-- The product of the images of the two boundaries under the transfer map and its dual. -/
noncomputable def openCutComparison (A : MPSTensor d D) (l r : Fin D → ℂ) (m n : ℕ) :
    Matrix (Fin D) (Fin D) ℂ :=
  (Kraus.mapLM A ^ n) (Matrix.vecMulVec r (star r)) *
    (Kraus.mapLM (fun i ↦ (A i)ᴴ) ^ m) (Matrix.vecMulVec (star l) l)

private noncomputable def leftHalf (A : MPSTensor d D) (l : Fin D → ℂ) (m : ℕ) :
    Matrix (Fin m → Fin d) (Fin D) ℂ :=
  Matrix.of fun s ↦ l ᵥ* Kraus.block A m s

private noncomputable def rightHalf (A : MPSTensor d D) (r : Fin D → ℂ) (n : ℕ) :
    Matrix (Fin D) (Fin n → Fin d) ℂ :=
  Matrix.of fun α t ↦ (Kraus.block A n t *ᵥ r) α

private lemma openCutMatrix_eq (A : MPSTensor d D) (l r : Fin D → ℂ) (m n : ℕ) :
    openCutMatrix A l r m n = leftHalf A l m * rightHalf A r n := by
  ext s t
  rw [openCutMatrix, Matrix.of_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mul_apply]
  rfl

private lemma openCutComparison_eq (A : MPSTensor d D) (l r : Fin D → ℂ) (m n : ℕ) :
    openCutComparison A l r m n =
      (rightHalf A r n * (rightHalf A r n)ᴴ) * ((leftHalf A l m)ᴴ * leftHalf A l m) := by
  rw [openCutComparison]
  congr 1
  · rw [← Kraus.transferMap_block, Kraus.transferMap_apply]
    ext i j
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]
    rfl
  · rw [← Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose, ← Matrix.traceAdjointMap_pow,
      ← Kraus.transferMap_block, Kraus.traceAdjointMap_mapLM_eq_mapLM_conjTranspose,
      Kraus.transferMap_apply]
    ext i j
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      ← Matrix.star_vecMul]
    rfl

/-- The squares of the Schmidt coefficients of the open chain, the eigenvalues of the reduced
density matrix `ψ ψ†` of its first `m` sites, are the eigenvalues of the comparison matrix of size
`D`, up to zeros. Source: CPGSV21, line 443. -/
theorem charpoly_openCutMatrix_mul_conjTranspose (A : MPSTensor d D) (l r : Fin D → ℂ) (m n : ℕ) :
    X ^ D * (openCutMatrix A l r m n * (openCutMatrix A l r m n)ᴴ).charpoly =
      X ^ d ^ m * (openCutComparison A l r m n).charpoly := by
  have h := Matrix.charpoly_mul_comm' (leftHalf A l m)
    ((rightHalf A r n * (rightHalf A r n)ᴴ) * (leftHalf A l m)ᴴ)
  rw [Matrix.mul_assoc _ _ (leftHalf A l m), ← openCutComparison_eq] at h
  simpa [openCutMatrix_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h

section Limit

variable (A : MPSTensor d D) {L R : Matrix (Fin D) (Fin D) ℂ}
  (hSimple : (Kraus.mapLM A).charpoly.rootMultiplicity 1 = 1)
  (hSpec : ∀ z : ℂ, Module.End.HasEigenvalue (Kraus.mapLM A) z → z ≠ 1 → ‖z‖ < 1)
  (hR : Kraus.mapLM A R = R) (hL : Kraus.mapLM (fun i ↦ (A i)ᴴ) L = L) (hLR : (L * R).trace = 1)

include hSimple hSpec hR hL hLR

/-- The comparison matrix of a cut far from both ends converges to a multiple of `R L`.
Source: CPGSV21, line 443. -/
theorem tendsto_openCutComparison (l r : Fin D → ℂ) :
    Tendsto (fun p : ℕ × ℕ ↦ openCutComparison A l r p.1 p.2) atTop
      (𝓝 (((star r ⬝ᵥ (L *ᵥ r)) * (l ⬝ᵥ (R *ᵥ star l))) • (R * L))) := by
  rw [← prod_atTop_atTop_eq]
  have h1 := (tendsto_mapLM_pow_of_simpleEigenvalue A hSimple hSpec hR hL hLR
    (Matrix.vecMulVec r (star r))).comp (tendsto_snd (f := atTop (α := ℕ)))
  have h2 := (tendsto_mapLM_conjTranspose_pow_of_simpleEigenvalue A hSimple hSpec hR hL hLR
    (Matrix.vecMulVec (star l) l)).comp (tendsto_fst (g := atTop (α := ℕ)))
  refine (h1.mul h2).trans_eq ?_
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm (L *ᵥ r),
    dotProduct_comm (star l), ← Matrix.dotProduct_mulVec]

/-- **The Schmidt coefficients of a cut.** All moments of the normalized squares of the Schmidt
coefficients of the open chain converge to those of the eigenvalues of `L R`, if the boundary
vectors do not annihilate the fixed points. Source: CPGSV21, line 443. -/
theorem tendsto_trace_openCut_pow_div (l r : Fin D → ℂ) (hr : star r ⬝ᵥ (L *ᵥ r) ≠ 0)
    (hl : l ⬝ᵥ (R *ᵥ star l) ≠ 0) (k : ℕ) :
    Tendsto (fun p : ℕ × ℕ ↦
      ((openCutMatrix A l r p.1 p.2 * (openCutMatrix A l r p.1 p.2)ᴴ) ^ (k + 1)).trace /
        (openCutMatrix A l r p.1 p.2 * (openCutMatrix A l r p.1 p.2)ᴴ).trace ^ (k + 1)) atTop
      (𝓝 ((L * R) ^ (k + 1)).trace) := by
  have hE (p : ℕ × ℕ) (k : ℕ) :
      ((openCutMatrix A l r p.1 p.2 * (openCutMatrix A l r p.1 p.2)ᴴ) ^ (k + 1)).trace =
        ((openCutComparison A l r p.1 p.2) ^ (k + 1)).trace := by
    rw [openCutComparison_eq, ← Matrix.mul_assoc, trace_mul_pow_comm _ (leftHalf A l p.1),
      openCutMatrix_eq, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hlim := tendsto_openCutComparison A hSimple hSpec hR hL hLR l r
  have hp (k : ℕ) := (continuous_id.matrix_trace.tendsto _).comp (hlim.pow (k + 1))
  set c := (star r ⬝ᵥ (L *ᵥ r)) * (l ⬝ᵥ (R *ᵥ star l)) with hc
  have hc0 : c ≠ 0 := mul_ne_zero hr hl
  have h1 : ((c • (R * L)) ^ (0 + 1)).trace = c := by
    rw [zero_add, pow_one, Matrix.trace_smul, Matrix.trace_mul_comm, hLR, smul_eq_mul, mul_one]
  have := (hp k).div ((hp 0).pow (k + 1)) (by
    rw [id, h1]; exact pow_ne_zero _ hc0)
  refine (this.congr fun p ↦ ?_).trans_eq ?_
  · have h0 := hE p 0
    rw [zero_add, pow_one] at h0
    rw [hE, h0]
    simp
  · congr 1
    rw [id, id, h1, smul_pow, Matrix.trace_smul, smul_eq_mul,
      mul_div_cancel_left₀ _ (pow_ne_zero _ hc0), trace_mul_pow_comm]

end Limit

end MPSTensor
