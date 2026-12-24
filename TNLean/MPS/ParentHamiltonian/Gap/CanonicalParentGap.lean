/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.CanonicalBoundedRangeGroundSpace
import TNLean.MPS.ParentHamiltonian.Gap.BlockParentGap
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.CanonicalBlockGroundSpaceAtInjectivityLength
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.FiniteRangeKnabeGap

/-!
# Uniform gaps of the parent Hamiltonians of a canonical tensor

The distinct normal representatives of a canonical tensor have the same local spaces at every
positive length as the tensor itself, with its multiplicities and its ambient reconstruction. Its
parent interactions are therefore those of the block sum of the representatives, and the uniform
gaps on open chains and on rings carry over. A canonical tensor of bond dimension \(D\ge1\) has a
simultaneous injectivity length \(S\) with \(S+1\le3D^5\), which gives the gaps at every range
\(R\ge3D^5\).

Source: CPSV16, arXiv:1606.00608, equations `II_CF1`, `eq:II_ABasicTensors` and `decBSV`, lines
317--345; CPGSV21, arXiv:2011.12127, Section IV.C, lines 2114--2129 and 2183--2187; Nachtergaele,
arXiv:cond-mat/9410110, Theorem 1.2 and Section 6.

**Scope restriction (sufficient interaction range):** the gap theorem of arXiv:2011.12127, lines
2183--2187, is stated for all parent Hamiltonians without a range hypothesis. The statements here
assume \(R\ge S+1\) for a length \(S\) at which the words of the representatives span the product
of the matrix algebras, or \(R\ge3D^5\). The unrestricted assertion fails at some shorter ranges.
Documented in `docs/paper-gaps/cpgsv21_block_parent_interaction_range.tex` and
`docs/paper-gaps/cpgsv21_short_range_parent_gap.tex`.
-/

@[expose] public section

open MPTensor

open scoped ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [DecidableEq α] in
/-- The parent interaction of positive range of a canonical tensor is that of the block sum of its
distinct normal representatives. Source: CPSV16, arXiv:1606.00608, equations `II_CF1`,
`eq:II_ABasicTensors`, and `decBSV`. -/
theorem _root_.MPTensor.CanonicalFormData.parentInteraction_eq_representatives
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {R : ℕ} (hR : 0 < R) :
    parentInteraction A R = parentInteraction
      (toTensorFromBlocks (fun _ ↦ 1)
        (fun j ↦ data.blocks (data.representativeIndex j))) R := by
  simp only [parentInteraction, data.groundSpace_eq_toTensorFromBlocks_representatives hR]

variable [Nonempty α]

/-- At an interaction range \(R\ge S+1\), the kernel of the open-chain parent Hamiltonian of a
canonical tensor is its local space on the whole chain, including multiplicities and ambient
reconstruction. Source: CPGSV21, arXiv:2011.12127, Section IV.C, lines 2114--2129; CPSV16,
arXiv:1606.00608, equations `II_CF1` and `decBSV`. -/
theorem
    _root_.MPTensor.CanonicalFormData.ker_hamiltonian_parentChainInteraction_eq_of_wordTupleSpanTop
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {S R N : ℕ}
    (hS : 0 < S)
    (hSpan : WordTupleSpanTop
      (fun j ↦ data.blocks (data.representativeIndex j)) S)
    (hR : S + 1 ≤ R) (hRN : R ≤ N) :
    LinearMap.ker (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) =
      (groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap := by
  rw [parentChainInteraction, data.parentInteraction_eq_representatives (by omega : 0 < R),
    data.groundSpace_eq_toTensorFromBlocks_representatives (by omega : 0 < N)]
  exact ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_of_wordTupleSpanTop
    (fun _ ↦ 1) _ (by simp) hS hSpan hR hRN

/-- The parent Hamiltonians of a canonical tensor of range \(R\ge S+1\) have a positive gap uniform
over all open chains of length \(N\ge R\). Source: Nachtergaele, arXiv:cond-mat/9410110,
Theorem 1.2 and Section 6; CPGSV21, arXiv:2011.12127, Section IV.C, lines 2114--2129. -/
theorem _root_.MPTensor.CanonicalFormData.exists_parentChainInteraction_gap_of_wordTupleSpanTop
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {S R : ℕ}
    (hS : 0 < S)
    (hSpan : WordTupleSpanTop
      (fun j ↦ data.blocks (data.representativeIndex j)) S)
    (hR : S + 1 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, R ≤ N → ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) z →
        z = 0 ∨ (δ : ℂ) ≤ z := by
  have : ∀ j, NeZero (data.dim (data.representativeIndex j)) :=
    fun j ↦ ⟨(data.dim_pos (data.representativeIndex j)).ne'⟩
  simp only [parentChainInteraction, data.parentInteraction_eq_representatives (by omega : 0 < R)]
  exact exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
    (fun _ ↦ 1) _ (by simp) hS hSpan hR

/-- The parent Hamiltonians of a canonical tensor of range \(R\ge S+1\) have a positive gap uniform
over all rings. Multiplicities and ambient reconstruction remain part of the tensor.
Source: CPGSV21, arXiv:2011.12127, Section IV.C, lines 2114--2129 and 2183--2187. -/
theorem _root_.MPTensor.CanonicalFormData.exists_parentRingInteraction_gap_of_wordTupleSpanTop
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {S R : ℕ}
    (hS : 0 < S)
    (hSpan : WordTupleSpanTop
      (fun j ↦ data.blocks (data.representativeIndex j)) S)
    (hR : S + 1 ≤ R) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentRingInteraction A R N).hamiltonian) z →
        z = 0 ∨ (γ : ℂ) ≤ z :=
  exists_parentRingInteraction_gap_of_parentChainInteraction_gap A (by omega)
    (data.exists_parentChainInteraction_gap_of_wordTupleSpanTop hS hSpan hR)

variable [NeZero D]

/-- A canonical tensor of positive bond dimension \(D\) has a uniform gap on open chains at every
range \(R\ge3D^5\). Source: arXiv:1606.00608, lines 317--345; Nachtergaele,
arXiv:cond-mat/9410110, Theorem 1.2 and Section 6. -/
theorem
    _root_.MPTensor.IsCanonicalForm.exists_parentChainInteraction_gap_of_three_bondDim_pow_five_le
    {A : MPTensor α (Fin D)} (hA : IsCanonicalForm A) {R : ℕ}
    (hR : 3 * D ^ 5 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, R ≤ N → ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) z →
        z = 0 ∨ (δ : ℂ) ≤ z := by
  obtain ⟨data⟩ := hA
  obtain ⟨S, hS, hBound, hSpan⟩ :=
    data.exists_positive_wordTupleSpanTop_succ_le_three_bondDim_pow_five
  exact data.exists_parentChainInteraction_gap_of_wordTupleSpanTop hS hSpan (hBound.trans hR)

/-- A canonical tensor of positive bond dimension \(D\) has a uniform gap on rings at every range
\(R\ge3D^5\). Source: arXiv:1606.00608, lines 317--345, and arXiv:2011.12127, Section IV.C, lines
2114--2129 and 2183--2187. -/
theorem
    _root_.MPTensor.IsCanonicalForm.exists_parentRingInteraction_gap_of_three_bondDim_pow_five_le
    {A : MPTensor α (Fin D)} (hA : IsCanonicalForm A) {R : ℕ}
    (hR : 3 * D ^ 5 ≤ R) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentRingInteraction A R N).hamiltonian) z →
        z = 0 ∨ (γ : ℂ) ≤ z := by
  have : 0 < D ^ 5 := Nat.pow_pos (NeZero.pos D)
  exact exists_parentRingInteraction_gap_of_parentChainInteraction_gap A (by omega)
    (hA.exists_parentChainInteraction_gap_of_three_bondDim_pow_five_le hR)

end MPSTensor
