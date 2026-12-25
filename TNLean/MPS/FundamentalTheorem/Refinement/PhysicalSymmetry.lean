/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.FundamentalTheorem.Periodic.EqualCase
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.FundamentalTheorem.Periodic.PhaseClassGrouping
import TNLean.MPS.FundamentalTheorem.Refinement.IsometryTensor
import TNLean.MPS.FundamentalTheorem.Periodic.PhaseClasses

/-!
# Physical symmetries of a block tensor in irreducible form

Let `A = ⊕_j μ_j A_j` be a weighted direct sum of periodic blocks, and let `u`
be a local unitary with `|V_N(A)⟩ = u^{⊗N} |V_N(A)⟩` for all `N`. The symmetry
corollary of arXiv:1708.00029 (lines 834--845) asserts a diagonal unitary `Z`
commuting with every `A^i` and generating the same vectors as `A`, and a
unitary `U`, such that
`∑_i u^{i',i} A^i = Z U A^{i'} U†` for every `i'` (equation `eq:symm`).

The proof applies the equal-case fundamental theorem (`thm:bdequal`,
lines 643--693) to `A` and its physical rotation. The blocks of both tensors
are first grouped into bases of periodic tensors without repetition; the
multiplicity gauge of the theorem is then transported back to the original
blocks, where it acts on each block by a root of unity whose order divides the
period of that block.

Repeated blocks are allowed: the corollary is stated for the block tensor
itself, not for a chosen basis of periodic tensors.

## Main declarations

* `MPSTensor.exists_unitary_matching_of_periodic_block_families`: two weighted
  periodic block sums with the same vectors agree up to a unitary similarity
  after multiplying the weights of the first by roots of unity.
* `MPSTensor.exists_diagonal_unitary_of_irreducibleForm_physical_symmetry`: the
  symmetry corollary, equation `eq:symm`.

## References

* De las Cuevas, Cirac, Schuch, Pérez-García, *Irreducible forms of Matrix
  Product States: Theory and Applications*, arXiv:1708.00029, irreducible
  form II, lines 313--332; `thm:bdequal`, lines 643--693; Section 4.2,
  lines 828--845.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators Matrix.Norms.Operator

namespace MPSTensor

/-- Physical mixing commutes with a weighted direct sum, letter by letter.
Source: arXiv:1708.00029, Section 4.2, lines 834--845. -/
theorem toTensorFromBlocks_sum_smul {α β : Type*} [Fintype α] {r : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (B : (k : Fin r) → MPTensor α (Fin (dim k)))
    (W : Matrix β α ℂ) (τ : β) :
    ∑ σ, W τ σ • toTensorFromBlocks μ B σ =
      toTensorFromBlocks μ (fun k τ ↦ ∑ σ, W τ σ • B k σ) τ := by
  classical
  ext x y
  simp only [toTensorFromBlocks, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  split_ifs with h
  · rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ smul_comm _ _ _
  · simp

/-- Unit-modulus block scalars define a unitary on the flattened bond space.
Source: arXiv:1708.00029, Section 4.2, lines 834--845. -/
theorem blockScalarMatrix_mem_unitaryGroup {r : ℕ} {dim : Fin r → ℕ}
    (z : Fin r → ℂ) (hz : ∀ k, ‖z k‖ = 1) :
    blockScalarMatrix dim z ∈ Matrix.unitaryGroup (Fin (∑ k, dim k)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, blockScalarMatrix, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  refine Matrix.diagonal_eq_one.mpr (funext fun x ↦ ?_)
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj', hz]
  norm_num

/-- Two weighted sums of left-canonical periodic blocks with the same vectors at
every positive length agree up to a unitary similarity, after multiplying each
weight of the first sum by a root of unity whose order divides the period of its
block. Repeated blocks are allowed in both sums.

The roots of unity are the multiplicity gauge `Z` of the equal-case
fundamental theorem, transported from a basis of periodic tensors back to the
original blocks. Source: arXiv:1708.00029, `thm:bdequal`, lines 643--693, with
the grouping `eq:bdnr`, lines 286--305, and the unitary gauge of line 625. -/
theorem exists_unitary_matching_of_periodic_block_families
    {α : Type*} [Fintype α] {r s : ℕ} {dim : Fin r → ℕ} {dim' : Fin s → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (μ : Fin r → ℂ) (hμ : ∀ j, μ j ≠ 0)
    (B : (k : Fin s) → MPTensor α (Fin (dim' k))) (ν : Fin s → ℂ) (hν : ∀ k, ν k ≠ 0)
    {periodA : Fin r → ℕ} {periodB : Fin s → ℕ}
    (hPerA : ∀ j, IsPeriodic (periodA j) (A j))
    (hPerB : ∀ k, IsPeriodic (periodB k) (B k))
    (hSame : SameMPV₂Pos (toTensorFromBlocks μ A) (toTensorFromBlocks ν B)) :
    ∃ (c : Fin r → ℂ) (W : Matrix (Fin (∑ j, dim j)) (Fin (∑ k, dim' k)) ℂ),
      (∀ j, c j ^ periodA j = 1) ∧ W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
      ∀ i, toTensorFromBlocks (fun j ↦ c j * μ j) A i =
        W * toTensorFromBlocks ν B i * Wᴴ := by
  let cA := mpvPhaseClassData A
  let cB := mpvPhaseClassData B
  obtain ⟨ξA, hξA, -, hSameP, YA, _, hYA, hYA', hYAu, -, hAz⟩ :=
    cA.exists_sectorDecomposition μ hμ fun j ↦ (hPerA j).isSpectrallyPeriodic
  obtain ⟨ξB, hξB, -, hSameQ, YB, _, hYB, hYB', hYBu, hBQ, -⟩ :=
    cB.exists_sectorDecomposition ν hν fun k ↦ (hPerB k).isSpectrallyPeriodic
  obtain rfl := hYAu fun j ↦ (hPerA j).leftCanonical
  obtain rfl := hYBu fun k ↦ (hPerB k).leftCanonical
  let Q := cB.toSectorDecomposition ν ξB hν hξB
  obtain ⟨_, _, z, Y, _, _, _, hY⟩ := fundamentalTheorem_periodic_equalCase_leftCanonical
    (cA.toSectorDecomposition μ ξA hμ hξA) Q (fun j ↦ hPerA (cA.repr j))
    (fun k ↦ hPerB (cB.repr k)) cA.not_hetRepeatedBlocks cB.not_hetRepeatedBlocks
    (hSameP.symm.trans (hSame.trans hSameQ))
  refine ⟨fun k ↦ z (cA.enumEquiv.symm k).1 (cA.enumEquiv.symm k).2, YA * Y * YBᴴ,
    fun k ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
  · obtain ⟨⟨j, q⟩, rfl⟩ := cA.enumEquiv.surjective k
    beta_reduce
    rw [Equiv.symm_apply_apply]
    exact (congrArg (z j q ^ ·) (cA.periodic_unitary_match hPerA j q).1).trans
      (hY.pow_period j q)
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc YBᴴ, hYB', Matrix.one_mul, ← Matrix.mul_assoc Y, hY.mul_inv,
      Matrix.one_mul, hYA]
  · simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc YAᴴ, hYA', Matrix.one_mul, ← Matrix.mul_assoc Yᴴ, hY.inv_mul,
      Matrix.one_mul, hYB]
  · have hQ : Q.toTensor i = YBᴴ * toTensorFromBlocks ν B i * YB := by
      rw [hBQ i]
      simp only [← Matrix.mul_assoc, hYB', Matrix.one_mul]
      rw [Matrix.mul_assoc, hYB', Matrix.mul_one]
    rw [hAz z i, hY.conj i, hQ]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **Physical symmetries of a periodic block tensor.** If a local unitary `u`
preserves the vectors of `A = ⊕_j μ_j A_j` at every positive length, then there
are roots of unity `z_j`, of order dividing the period of `A_j`, and a unitary
`U` with `∑_i u^{i',i} A^i = Z U A^{i'} U†` for `Z = ⊕_j z_j 1`. The matrix `Z`
commutes with every `A^i` and leaves the vectors of `A` unchanged.
Source: arXiv:1708.00029, Section 4.2, lines 834--845, equation `eq:symm`. -/
theorem exists_blockScalar_unitary_of_periodic_physical_symmetry
    {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (μ : Fin r → ℂ) (hμ : ∀ j, μ j ≠ 0)
    (period : Fin r → ℕ) (hPer : ∀ j, IsPeriodic (period j) (A j))
    (u : Matrix α α ℂ) (hu : u ∈ Matrix.unitaryGroup α ℂ)
    (hSym : SameMPV₂Pos (toTensorFromBlocks μ A)
      (fun i ↦ ∑ j, u i j • toTensorFromBlocks μ A j)) :
    ∃ (z : Fin r → ℂ) (U : Matrix (Fin (∑ j, dim j)) (Fin (∑ j, dim j)) ℂ),
      (∀ j, z j ^ period j = 1) ∧ U ∈ Matrix.unitaryGroup (Fin (∑ j, dim j)) ℂ ∧
      (∀ i, blockScalarMatrix dim z * toTensorFromBlocks μ A i =
        toTensorFromBlocks μ A i * blockScalarMatrix dim z) ∧
      SameMPV (toTensorFromBlocks μ A)
        (fun i ↦ blockScalarMatrix dim z * toTensorFromBlocks μ A i) ∧
      ∀ i, ∑ j, u i j • toTensorFromBlocks μ A j =
        blockScalarMatrix dim z * U * toTensorFromBlocks μ A i * Uᴴ := by
  classical
  let C : (k : Fin r) → MPTensor α (Fin (dim k)) := fun k i ↦ ∑ j, u i j • A k j
  have hLetters (i : α) : ∑ j, u i j • toTensorFromBlocks μ A j = toTensorFromBlocks μ C i :=
    toTensorFromBlocks_sum_smul μ A u i
  have hIso : uᴴ * u = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hu
  have hSame : SameMPV₂Pos (toTensorFromBlocks μ C) (toTensorFromBlocks μ A) := by
    have h := hSym.symm
    simp only [hLetters] at h
    exact h
  obtain ⟨c, U, hc, hUU, hU, hMatch⟩ :=
    exists_unitary_matching_of_periodic_block_families C μ hμ A μ hμ
      (fun j ↦ isPeriodic_kraus_isometry (A j) u hIso (hPer j)) hPer hSame
  have hcne (j : Fin r) : c j ≠ 0 := by
    rintro h
    have := hc j
    rw [h, zero_pow (hPer j).period_pos.ne'] at this
    exact zero_ne_one this
  let z : Fin r → ℂ := fun j ↦ (c j)⁻¹
  have hz (j : Fin r) : z j ^ period j = 1 := by
    simp only [z, inv_pow, hc, inv_one]
  refine ⟨z, U, hz, Matrix.mem_unitaryGroup_iff.mpr ?_, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose] using hUU
  · rw [blockScalarMatrix_mul_toTensorFromBlocks, toTensorFromBlocks_mul_blockScalarMatrix]
  · rw [show (fun i ↦ blockScalarMatrix dim z * toTensorFromBlocks μ A i) =
        toTensorFromBlocks (fun j ↦ z j * μ j) A from
      funext (blockScalarMatrix_mul_toTensorFromBlocks z μ A)]
    exact sameMPV_toTensorFromBlocks_of_pow_period_eq_one A μ
      (fun j ↦ (hPer j).isSpectrallyPeriodic) hz
  · have h := congrArg (blockScalarMatrix dim z * ·) (hMatch i)
    simp only [blockScalarMatrix_mul_toTensorFromBlocks] at h
    have hw : (fun j ↦ z j * (c j * μ j)) = μ := by
      funext j
      simp only [z, ← mul_assoc, inv_mul_cancel₀ (hcne j), one_mul]
    rw [hw] at h
    rw [hLetters, h]
    simp only [Matrix.mul_assoc]

/-- **Corollary (symmetries) of arXiv:1708.00029.** Let `A = ⊕_j μ_j A_j` be
a weighted direct sum of irreducible blocks with spectral radius one and
trace-preserving transfer maps, as in irreducible form II. If a local unitary
`u` satisfies `|V_N(A)⟩ = u^{⊗N} |V_N(A)⟩` for every positive `N`, then there
are periods `m_j` of the blocks, a unitary `Z = ⊕_j z_j 1` with `z_j^{m_j} = 1`,
`[A^i, Z] = 0` and `V(A) = V(ZA)`, and a unitary `U` such that
`∑_i u^{i',i} A^i = Z U A^{i'} U†` for every `i'`.

The periods of the blocks are derived, not assumed, and repeated blocks are
allowed. The diagonality of the fixed points in irreducible form II is not used.
Source: arXiv:1708.00029, Section 4.2, lines 834--845, equation `eq:symm`;
irreducible form II, lines 313--332. -/
theorem exists_diagonal_unitary_of_irreducibleForm_physical_symmetry
    {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {dim : Fin r → ℕ}
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (μ : Fin r → ℂ) (hμ : ∀ j, μ j ≠ 0)
    (hIrr : ∀ j, Kraus.IsIrreducibleFamily (A j))
    (hRad : ∀ j, spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin (dim j)) (Fin (dim j)) ℂ))
        (Kraus.mapLM (A j))) = 1)
    (hTP : ∀ j, IsLeftCanonical (A j))
    (u : Matrix α α ℂ) (hu : u ∈ Matrix.unitaryGroup α ℂ)
    (hSym : SameMPV₂Pos (toTensorFromBlocks μ A)
      (fun i ↦ ∑ j, u i j • toTensorFromBlocks μ A j)) :
    ∃ (period : Fin r → ℕ) (z : Fin r → ℂ)
      (U : Matrix (Fin (∑ j, dim j)) (Fin (∑ j, dim j)) ℂ),
      (∀ j, IsPeriodic (period j) (A j)) ∧ (∀ j, z j ^ period j = 1) ∧
      blockScalarMatrix dim z ∈ Matrix.unitaryGroup (Fin (∑ j, dim j)) ℂ ∧
      U ∈ Matrix.unitaryGroup (Fin (∑ j, dim j)) ℂ ∧
      (∀ i, blockScalarMatrix dim z * toTensorFromBlocks μ A i =
        toTensorFromBlocks μ A i * blockScalarMatrix dim z) ∧
      SameMPV (toTensorFromBlocks μ A)
        (fun i ↦ blockScalarMatrix dim z * toTensorFromBlocks μ A i) ∧
      ∀ i, ∑ j, u i j • toTensorFromBlocks μ A j =
        blockScalarMatrix dim z * U * toTensorFromBlocks μ A i * Uᴴ := by
  choose period hPer using fun j ↦
    exists_isSpectrallyPeriodic_of_irreducible_of_spectralRadius_one (hIrr j) (hRad j)
  have hPeriodic (j : Fin r) : IsPeriodic (period j) (A j) :=
    ⟨hIrr j, hTP j, (hPer j).period_pos, (hPer j).peripheral_eq⟩
  obtain ⟨z, U, hz, hU, hComm, hSame, hEq⟩ :=
    exists_blockScalar_unitary_of_periodic_physical_symmetry A μ hμ period hPeriodic u hu hSym
  exact ⟨period, z, U, hPeriodic, hz, blockScalarMatrix_mem_unitaryGroup z fun j ↦
    Complex.norm_eq_one_of_pow_eq_one (hz j) (hPer j).period_pos.ne', hU, hComm, hSame, hEq⟩

end MPSTensor
