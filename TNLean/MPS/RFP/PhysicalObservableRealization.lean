/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.BNTOrthogonality
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousLeftInverse

/-!
# Physical observables from simultaneous block injectivity

This file proves the multiplicity-one, unit-weight specialization of the
physical-observable realization used in the converse zero-correlation-length
argument of arXiv:1606.00608, lines 1250--1258. A simultaneous word span allows
one physical observable to select one BNT basis sector and one virtual matrix
unit on both sides of the inserted transfer map.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators

namespace MPSTensor

variable {d r : ℕ} {dim : Fin r → ℕ}

/-- A word of a direct-sum tensor is the direct sum of the corresponding block
words. -/
private theorem evalWord_directSumTensor
    (A : (k : Fin r) → MPSTensor d (dim k)) (w : List (Fin d)) :
    Kraus.evalWord (directSumTensor A) w =
      Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv
        (Matrix.blockDiagonal' fun k ↦ Kraus.evalWord (A k) w) := by
  have hDirect : directSumTensor A = toTensorFromBlocks (fun _ ↦ 1) A := by
    funext i
    simp [directSumTensor, toTensorFromBlocks]
  rw [hDirect, evalWord_toTensorFromBlocks_eq_reindex_blockDiagonal]
  simp

/-- A simultaneous length-`L` word span realizes a sector-supported virtual
matrix-unit map by a physical observable on `L` sites.

For the direct-sum tensor, the inserted transfer map sends the chosen input
entry in sector `j` to the chosen output entry in the same sector and vanishes
on every other sector pair. By linearity, these matrix-unit realizations give
the rank-one maps $|R_j)(l_j|$ and $|r_j)(L_j|$ in equations (1252) and (1256)
of arXiv:1606.00608.
-/
theorem WordTupleSpanTop.exists_physicalObservableTransfer_directSum_matrixUnit
    {A : (k : Fin r) → MPSTensor d (dim k)} {L : ℕ}
    (hSpan : WordTupleSpanTop A L)
    (j : Fin r) (a b c e : Fin (dim j)) :
    ∃ O : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ,
      ∀ X : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ,
        physicalObservableTransfer (directSumTensor A) L O X =
          Matrix.single
            (finSigmaFinEquiv ⟨j, a⟩) (finSigmaFinEquiv ⟨j, c⟩)
            (X (finSigmaFinEquiv ⟨j, b⟩) (finSigmaFinEquiv ⟨j, e⟩)) := by
  classical
  obtain ⟨C, hC⟩ := hSpan.exists_simultaneous_left_inverse
  let W : (Fin L → Fin d) →
      Matrix ((k : Fin r) × Fin (dim k)) ((k : Fin r) × Fin (dim k)) ℂ :=
    fun σ ↦ Matrix.blockDiagonal' (fun k ↦ Kraus.evalWord (A k) (List.ofFn σ))
  have hM (a b : Fin (dim j)) :
      (∑ σ : Fin L → Fin d, C ⟨j, a, b⟩ σ • W σ) =
        Matrix.single ⟨j, a⟩ ⟨j, b⟩ 1 := by
    ext ⟨k, x⟩ ⟨l, y⟩
    by_cases hkl : k = l
    · subst l
      simp only [Matrix.sum_apply, Matrix.smul_apply, W,
        Matrix.blockDiagonal'_apply_eq, smul_eq_mul]
      rw [hC]
      by_cases hjk : j = k
      · subst k
        by_cases hx : a = x <;> by_cases hy : b = y <;>
          simp [hx, hy]
      · simp [hjk]
    · have hnot : ¬ ((j = k ∧ HEq a x) ∧ j = l ∧ HEq b y) := by
        rintro ⟨⟨hjk, _⟩, hjl, _⟩
        exact hkl (hjk.symm.trans hjl)
      simp only [Matrix.sum_apply, Matrix.smul_apply, W]
      rw [Finset.sum_eq_zero]
      · simp [hnot]
      · intro σ _
        simp [Matrix.blockDiagonal'_apply_ne _ _ _ hkl]
  have hspan (a b : Fin (dim j)) :
      Matrix.single (finSigmaFinEquiv ⟨j, a⟩) (finSigmaFinEquiv ⟨j, b⟩) (1 : ℂ) ∈
        Submodule.span ℂ (Set.range fun σ : Fin L → Fin d ↦
          Kraus.evalWord (directSumTensor A) (List.ofFn σ)) := by
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨C ⟨j, a, b⟩, ?_⟩
    ext u v
    have h := congrArg
      (fun M ↦ M (finSigmaFinEquiv.symm u) (finSigmaFinEquiv.symm v)) (hM a b)
    simpa [Matrix.sum_apply, Matrix.smul_apply, evalWord_directSumTensor,
      Matrix.reindex_apply, W, Matrix.single_apply, Equiv.eq_symm_apply] using h
  obtain ⟨O, hO⟩ := exists_physicalObservableTransfer_mul_of_mem_span
    (directSumTensor A) L _ _ (hspan a b) (hspan c e)
  refine ⟨O, fun X ↦ ?_⟩
  rw [hO, Matrix.conjTranspose_single, star_one, Matrix.single_mul_mul_single]
  simp

/-- A physical observable can realize an arbitrary linear combination of
virtual matrix-unit maps supported on one BNT sector.

This is the linear extension of
`WordTupleSpanTop.exists_physicalObservableTransfer_directSum_matrixUnit`.
It is the sector-selection content of arXiv:1606.00608, lines 1250--1258. -/
theorem WordTupleSpanTop.exists_physicalObservableTransfer_directSum_sectorSupported
    {A : (k : Fin r) → MPSTensor d (dim k)} {L : ℕ}
    (hSpan : WordTupleSpanTop A L) (j : Fin r)
    (q : Fin (dim j) × Fin (dim j) × Fin (dim j) × Fin (dim j) → ℂ) :
    ∃ O : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ,
      ∀ X : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ,
        physicalObservableTransfer (directSumTensor A) L O X =
          ∑ z, q z • Matrix.single
            (finSigmaFinEquiv ⟨j, z.1⟩)
            (finSigmaFinEquiv ⟨j, z.2.2.1⟩)
            (X (finSigmaFinEquiv ⟨j, z.2.1⟩)
              (finSigmaFinEquiv ⟨j, z.2.2.2⟩)) := by
  classical
  have hUnit : ∀ z : Fin (dim j) × Fin (dim j) × Fin (dim j) × Fin (dim j),
      ∃ O : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ,
        ∀ X : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ,
          physicalObservableTransfer (directSumTensor A) L O X =
            Matrix.single
              (finSigmaFinEquiv ⟨j, z.1⟩)
              (finSigmaFinEquiv ⟨j, z.2.2.1⟩)
              (X (finSigmaFinEquiv ⟨j, z.2.1⟩)
                (finSigmaFinEquiv ⟨j, z.2.2.2⟩)) := by
    rintro ⟨a, b, c, e⟩
    exact hSpan.exists_physicalObservableTransfer_directSum_matrixUnit j a b c e
  choose O hO using hUnit
  refine ⟨∑ z, q z • O z, ?_⟩
  intro X
  rw [← physicalObservableTransferₗ_apply, map_sum]
  simp only [map_smul, physicalObservableTransferₗ_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [hO z X]

/-- In the multiplicity-one, unit-weight direct sum, the two virtual rank-one
insertions corresponding to equations (1252) and (1256) of arXiv:1606.00608
are physical observables supported on the common block-injective length.

The coefficient `R a c * l e b` is the matrix-entry expansion of
$|R)(l|$: it sends an input matrix `X` to
$\operatorname{tr}(lX)R$. The conclusion is supported only on the selected
sector `j`; all other diagonal and off-diagonal sector pairs vanish. -/
theorem WordTupleSpanTop.exists_physicalObservableTransfer_directSum_rankOne
    {A : (k : Fin r) → MPSTensor d (dim k)} {L : ℕ}
    (hSpan : WordTupleSpanTop A L) (j : Fin r)
    (R l : Matrix (Fin (dim j)) (Fin (dim j)) ℂ) :
    ∃ O : Matrix (Fin L → Fin d) (Fin L → Fin d) ℂ,
      ∀ X : Matrix (Fin (∑ k, dim k)) (Fin (∑ k, dim k)) ℂ,
        physicalObservableTransfer (directSumTensor A) L O X =
          ∑ z : Fin (dim j) × Fin (dim j) × Fin (dim j) × Fin (dim j),
            (R z.1 z.2.2.1 * l z.2.2.2 z.2.1) • Matrix.single
              (finSigmaFinEquiv ⟨j, z.1⟩)
              (finSigmaFinEquiv ⟨j, z.2.2.1⟩)
              (X (finSigmaFinEquiv ⟨j, z.2.1⟩)
                (finSigmaFinEquiv ⟨j, z.2.2.2⟩)) :=
  hSpan.exists_physicalObservableTransfer_directSum_sectorSupported j
    (fun z ↦ R z.1 z.2.2.1 * l z.2.2.2 z.2.1)

end MPSTensor
