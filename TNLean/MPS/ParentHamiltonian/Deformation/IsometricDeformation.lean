/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Entropy.StrongSubadditivity.TripartiteDecorrelation
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.FunctionalCalculus.MatrixPolar
public import QICLean.Analysis.FunctionalCalculus.MatrixPolarUniqueness
public import QICLean.Analysis.FunctionalCalculus.LeftPolar
public import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking
public import TNLean.MPS.ParentHamiltonian.Deformation.PositivePhysicalDeformationGap
public import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousLeftInverse

/-!
# The isometric deformation of a jointly injective block tensor

The physical map \(P\) has one column for each matrix coordinate of each
block. Its left polar decomposition produces \(P=QW\), with \(Q>0\)
on the original physical space and \(WW^\dagger\) the projection onto
\(\operatorname{ran}P\). The positive factor is extended by the identity
outside this range. The blocks of \(W\) remain jointly injective, so the
affine deformation \(Q_\gamma W\) has a periodic parent gap uniform in
\(\gamma\in[0,1]\) and all chain lengths at least two.

Source: arXiv:1010.3732, eq. (1d-iso:polardec), lines 575--625,
and Appendix A. The one-site simultaneous span is the source's initial
blocking assumption.
-/

@[expose] public section

open MPTensor

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {dim : Fin r → ℕ}

/-- The joint physical map of the block tensor, with domain the direct sum
of the block matrix spaces. Source: arXiv:1010.3732, lines 575--584. -/
def blockPhysicalMatrix (A : (j : Fin r) → MPTensor α (Fin (dim j))) :
    Matrix α (BlockEntryIndex dim) ℂ :=
  fun i p => A p.1 i p.2.1 p.2.2

/-- The blocks of the partial isometry in the joint left polar decomposition.
Source: arXiv:1010.3732, eq. (1d-iso:polardec), lines 579--584. -/
noncomputable def leftPolarBlocks (A : (j : Fin r) → MPTensor α (Fin (dim j))) :
    (j : Fin r) → MPTensor α (Fin (dim j)) :=
  fun j i a b => Matrix.leftPolarIso (blockPhysicalMatrix A) i ⟨j, a, b⟩

/-- The joint positive physical factor of a block tensor, extended by the
identity outside the physical support. Source: arXiv:1010.3732, lines 579--584. -/
noncomputable def leftPolarPhysicalFactor (A : (j : Fin r) → MPTensor α (Fin (dim j))) :
    Matrix α α ℂ :=
  Matrix.leftPolarPos (blockPhysicalMatrix A)

/-- The physical factor constructed from the original tensor is positive
definite. Source: arXiv:1010.3732, lines 579--584. -/
theorem leftPolarPhysicalFactor_posDef (A : (j : Fin r) → MPTensor α (Fin (dim j))) :
    (leftPolarPhysicalFactor A).PosDef :=
  Matrix.posDef_leftPolarPos (blockPhysicalMatrix A)

/-- The original blocks are recovered from their joint isometric form by
the constructed positive physical factor.
Source: arXiv:1010.3732, eq. (1d-iso:polardec). -/
theorem rotatePhysical_leftPolarPhysicalFactor_leftPolarBlocks
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (j : Fin r) :
    rotatePhysical (leftPolarPhysicalFactor A) (leftPolarBlocks A j) = A j := by
  ext i a b
  simpa [rotatePhysical, leftPolarPhysicalFactor, leftPolarBlocks,
    Matrix.mul_apply, Matrix.sum_apply, blockPhysicalMatrix] using
      congrFun (congrFun (Matrix.leftPolarPos_mul_leftPolarIso (blockPhysicalMatrix A)) i)
        ⟨j, a, b⟩

/-- The joint left polar decomposition preserves simultaneous spanning at
every length. Source: arXiv:1010.3732, lines 589--597 and Appendix A. -/
theorem wordTupleSpanTop_leftPolarBlocks_iff
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (L : ℕ) :
    WordTupleSpanTop (leftPolarBlocks A) L ↔ WordTupleSpanTop A L := by
  simpa only [rotatePhysical_leftPolarPhysicalFactor_leftPolarBlocks] using
    (wordTupleSpanTop_rotatePhysical_iff (leftPolarPhysicalFactor A)
      (leftPolarPhysicalFactor_posDef A).isUnit (leftPolarBlocks A) L).symm

/-- The joint physical map of the left polar blocks is the partial isometry
in the left polar decomposition. Source: arXiv:1010.3732, lines 579--584. -/
theorem blockPhysicalMatrix_leftPolarBlocks
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) :
    blockPhysicalMatrix (leftPolarBlocks A) = Matrix.leftPolarIso (blockPhysicalMatrix A) := rfl

/-- The left polar blocks are coisometric on the physical support.
Source: arXiv:1010.3732, lines 579--584. -/
theorem blockPhysicalMatrix_leftPolarBlocks_mul_conjTranspose
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) :
    blockPhysicalMatrix (leftPolarBlocks A) * (blockPhysicalMatrix (leftPolarBlocks A))ᴴ =
      Matrix.polarSupport (blockPhysicalMatrix A)ᴴ := by
  exact Matrix.leftPolarIso_mul_conjTranspose (blockPhysicalMatrix A)

/-- The affine path from the joint isometric form to the original blocks.
Source: arXiv:1010.3732, lines 589--594. -/
noncomputable def isometricDeformationBlocks
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (γ : unitInterval) :
    (j : Fin r) → MPTensor α (Fin (dim j)) :=
  fun j => rotatePhysical (positivePhysicalDeformation (leftPolarPhysicalFactor A) γ)
    (leftPolarBlocks A j)

/-- The isometric deformation starts at the joint left polar isometry.
Source: arXiv:1010.3732, lines 589--594. -/
@[simp] theorem isometricDeformationBlocks_zero
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) :
    isometricDeformationBlocks A 0 = leftPolarBlocks A := by
  exact funext fun j => by simp [isometricDeformationBlocks]

/-- The isometric deformation ends at the original blocks, without a
supplied polar factor. Source: arXiv:1010.3732, lines 589--594. -/
@[simp] theorem isometricDeformationBlocks_one
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) :
    isometricDeformationBlocks A 1 = A := by
  exact funext fun j => by
    simp [isometricDeformationBlocks,
      rotatePhysical_leftPolarPhysicalFactor_leftPolarBlocks]

/-- The constructed isometric path is continuous at every block.
Source: arXiv:1010.3732, lines 589--594. -/
theorem continuous_isometricDeformationBlocks
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (j : Fin r) :
    Continuous fun γ : unitInterval => isometricDeformationBlocks A γ j := by
  exact continuous_rotatePhysical_family _ (fun _ => leftPolarBlocks A j)
    (continuous_positivePhysicalDeformation (leftPolarPhysicalFactor A)) continuous_const

/-- Simultaneous spanning persists throughout the constructed isometric
path. Source: arXiv:1010.3732, lines 594--597 and Appendix A. -/
theorem wordTupleSpanTop_isometricDeformationBlocks_iff
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (γ : unitInterval) (L : ℕ) :
    WordTupleSpanTop (isometricDeformationBlocks A γ) L ↔ WordTupleSpanTop A L := by
  exact (wordTupleSpanTop_rotatePhysical_iff
    (positivePhysicalDeformation (leftPolarPhysicalFactor A) γ)
    (positivePhysicalDeformation_isUnit _ (leftPolarPhysicalFactor_posDef A) γ)
    (leftPolarBlocks A) L).trans (wordTupleSpanTop_leftPolarBlocks_iff A L)

/-- The source's positive two-site interaction along the constructed
isometric path. Source: arXiv:1010.3732, lines 610--625. -/
noncomputable def isometricDeformationInteraction
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (γ : unitInterval) :
    Matrix (Fin 2 → α) (Fin 2 → α) ℂ :=
  positiveDeformedParentInteraction (leftPolarPhysicalFactor A)
    (toTensorFromBlocks (fun _ => 1) (leftPolarBlocks A)) γ

variable [Nonempty α] [∀ j, NeZero (dim j)]

omit [Nonempty α] [∀ j, NeZero (dim j)] in
/-- The positive interactions of the constructed isometric deformation
vary continuously.
Source: arXiv:1010.3732, lines 610--628. -/
theorem continuous_isometricDeformationInteraction
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) :
    Continuous (isometricDeformationInteraction A) := by
  exact continuous_deformedInteraction_positivePhysicalDeformation
    (leftPolarPhysicalFactor A) (leftPolarPhysicalFactor_posDef A) 2 _

omit [Nonempty α] [∀ j, NeZero (dim j)] in
/-- The constructed interaction is positive and its kernel is exactly the
two-site ground space along the constructed path.
Source: arXiv:1010.3732, lines 623--625. -/
theorem isParentInteraction_toEuclideanLin_isometricDeformationInteraction
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (γ : unitInterval) :
    IsParentInteraction (toTensorFromBlocks (fun _ => 1) (isometricDeformationBlocks A γ)) 2
      (Matrix.toEuclideanLin (isometricDeformationInteraction A γ)) := by
  change IsParentInteraction
    (toTensorFromBlocks (fun _ => 1) (fun j =>
      rotatePhysical (positivePhysicalDeformation (leftPolarPhysicalFactor A) γ)
        (leftPolarBlocks A j))) 2 _
  rw [← rotatePhysical_toTensorFromBlocks]
  exact isParentInteraction_toEuclideanLin_positiveDeformedParentInteraction
    (leftPolarPhysicalFactor A) (leftPolarPhysicalFactor_posDef A)
    (toTensorFromBlocks (fun _ => 1) (leftPolarBlocks A)) γ

/-- The canonical two-site parents of the constructed isometric path have
a positive gap uniform in the path parameter and every ring of length at
least two. The positive polar factor is derived from the original tensor.
Source: arXiv:1010.3732, lines 575--625 and Appendix A. -/
theorem exists_uniform_isometricDeformation_parent_gap
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (hSpan : WordTupleSpanTop A 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ∀ z : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (parentRingInteraction
          (toTensorFromBlocks (fun _ => 1) (isometricDeformationBlocks A γ)) 2 N).hamiltonian) z →
          z = 0 ∨ (δ : ℂ) ≤ z := by
  exact exists_uniform_hamiltonian_parentRingInteraction_gap_positivePhysicalDeformation
    (leftPolarBlocks A) ((wordTupleSpanTop_leftPolarBlocks_iff A 1).2 hSpan)
    (fun _ => 1) (by simp) (leftPolarPhysicalFactor A) (leftPolarPhysicalFactor_posDef A)

/-- The source's positive interactions along the constructed isometric
path have a gap uniform in the parameter and every ring of length at least
two. Source: arXiv:1010.3732, lines 575--625 and Appendix A. -/
theorem exists_uniform_isometricDeformation_interaction_gap
    (A : (j : Fin r) → MPTensor α (Fin (dim j))) (hSpan : WordTupleSpanTop A 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      ∀ z : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
        (ManyBody.Interaction.translationInvariant N
          (isometricDeformationInteraction A γ)).hamiltonian) z →
          z = 0 ∨ (δ : ℂ) ≤ z := by
  exact exists_uniform_positiveDeformedParentInteraction_gap
    (leftPolarBlocks A) ((wordTupleSpanTop_leftPolarBlocks_iff A 1).2 hSpan)
    (fun _ => 1) (by simp) (leftPolarPhysicalFactor A) (leftPolarPhysicalFactor_posDef A)

omit [DecidableEq α] [Nonempty α] in
omit [Fintype α] in
/-- Pairwise inequivalent normal blocks become simultaneously injective after blocking \(L>0\)
sites, with \(L+1\leq3\max(\sum_jD_j,1)^5\).
Source: arXiv:1606.00608, lines 317--345. -/
theorem exists_block_wordTupleSpanTop_one_of_isNormal [Finite α]
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hNormal : ∀ j, Kraus.IsNormal (A j)) (hDistinct : BlocksNotGaugePhaseEquiv A) :
    ∃ L : ℕ, 0 < L ∧ L + 1 ≤ 3 * (max (∑ j, dim j) 1) ^ 5 ∧
      WordTupleSpanTop (fun j => Kraus.block (A j) L) 1 := by
  obtain ⟨L, hL, hBound, hSpan⟩ := exists_wordTupleSpanTop_succ_le_three_mul_pow_five A hNormal
    (fun j ↦ NeZero.pos _) hDistinct (lt_max_of_lt_right one_pos) (le_max_left _ _)
  exact ⟨L, hL, hBound, wordTupleSpanTop_block_one A hSpan⟩

omit [∀ j, NeZero (dim j)] in
/-- Pairwise inequivalent normal blocks have a finite initial blocking
after which their constructed isometric deformation has a uniform positive
parent-Hamiltonian gap. The blocking length satisfies
\(L+1\leq3\max(\sum_jD_j,1)^5\).
Source: arXiv:1010.3732, lines 575--625 and Appendix A; the dimension bound
is the blocking estimate of arXiv:1606.00608, lines 317--345. -/
theorem exists_blocked_isometricDeformation_parent_gap_of_isNormalTensor
    (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hNormal : ∀ j, IsNormalTensor (A j)) (hDistinct : BlocksNotGaugePhaseEquiv A) :
    ∃ L : ℕ, 0 < L ∧ L + 1 ≤ 3 * (max (∑ j, dim j) 1) ^ 5 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
        haveI : NeZero N := ⟨by omega⟩;
        ∀ z : ℂ, Module.End.HasEigenvalue
          (Matrix.toEuclideanLin (parentRingInteraction
            (toTensorFromBlocks (fun _ => 1)
              (isometricDeformationBlocks (fun j => Kraus.block (A j) L) γ)) 2 N).hamiltonian) z →
            z = 0 ∨ (δ : ℂ) ≤ z := by
  let : ∀ j, NeZero (dim j) := fun j => ⟨(hNormal j).bondDim_ne_zero⟩
  obtain ⟨L, hL, hBound, hSpan⟩ :=
    exists_block_wordTupleSpanTop_one_of_isNormal A (fun j ↦ (hNormal j).isNormal) hDistinct
  exact ⟨L, hL, hBound, exists_uniform_isometricDeformation_parent_gap
    (fun j => Kraus.block (A j) L) hSpan⟩

end MPSTensor
