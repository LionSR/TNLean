/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Boundary.BoundaryClosedness
import TNLean.MPS.Operator.Boundary.BoundaryRepresentation
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedMPO
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.MixedEndpointGaugeAdjoint
import TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.BoundaryParentHamiltonian

/-!
# Periodic MPO–Hamiltonian commutation for arbitrary-alphabet joint mixed paths

This module extends the adjoint-closure and gauge-covariant dual-pair commutation
theory (`BoundaryParentHamiltonian`, `MixedEndpointGaugeAdjoint`) to the
block-injective arbitrary-alphabet mixed path (`JointMixedMPO`, `JointMixedPathGap`)
without any physical sector-separation assumption:

1. **Block-sum boundary compatibility:**
   `isBoundaryCompatible_toTensorFromBlocks_of_biorthogonalDecomposition` lifts
   per-block biorthogonal action decompositions to `IsBoundaryCompatible` for the
   unweighted block sum `toTensorFromBlocks (fun _ ↦ 1) B`, and
   `isBoundaryCompatible_jointMixedMPO_interpolation` applies this to `jointMixedMPO`
   along `jointMixedEndpointInterpolation A₀ A₁ γ` for every real parameter `γ : ℝ`.
2. **Union adjoint-closure commutation:** under union adjoint closure of the
   two-site boundary ranges of a `jointMixedMPO` family, both the literal canonical
   parent Hamiltonian `parentRingInteraction` (for all `γ : ℝ`) and the continuous
   extended periodic Hamiltonian of `jointMixedEndpointParentInteraction` (for all
   `γ ∈ [0, 1]`, via interior equality and continuity) commute with every periodic
   `mpo (J a) N` at every ring length `N ≥ 2`.
3. **Multi-block gauge-covariant dual-pair adjoint criterion:**
   `DualBlockEndpointGaugeData` generalizes `DualEndpointGaugeData` to block-permuting
   multiplicity matrices `M y x, M' x y`, proving
   `physicalAdjointTensor_jointMixedMPO_of_gauge` and
   `conjTranspose_mpoWithBoundary_jointMixedMPO_of_gauge`. This yields union adjoint
   closure and periodic MPO–Hamiltonian commutation for both the un-compressed and
   joint-polar-compressed (`jointPolarSupportMPO`) block-injective mixed paths.

**Scope restriction (explicit adjoint closure / slice-adjoint gauge data):**
as documented in `docs/paper-gaps/glm23_block_injective_mixed_path.tex` and
`docs/paper-gaps/glm23_mixed_path_parent_commutation.tex`, commutation of the
canonical parent Hamiltonian with `jointMixedMPO` requires adjoint closure of the
two-site boundary range (supplied here either directly or via
`DualBlockEndpointGaugeData`), which fails already for a single block without
adjoint closure.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, `REsubmission.tex`,
Section 5, lines 1240–1320, 1584–1631, and 1690–1777.
-/

open MPTensor ManyBody ManyBody.Interaction

open scoped Matrix BigOperators ComplexOrder

namespace MPSTensor.MPOSymmetry

section BlockBoundaryCompatibility

variable {d s χ : ℕ} {D : Fin s → ℕ} {M : Fin s → Fin s → ℕ}

/-- Per-block biorthogonal action decompositions lift to `IsBoundaryCompatible` for
the unweighted direct sum `toTensorFromBlocks (fun _ ↦ 1) B`, with a length-independent
block-diagonal output boundary. Source: GLM23, Appendix A (`eq:compatible`) and
Section 5, lines 1729–1771. -/
theorem isBoundaryCompatible_toTensorFromBlocks_of_biorthogonalDecomposition
    (T : MPOTensor d χ) (B : ∀ x : Fin s, MPSTensor d (D x))
    (V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ)
    (W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ)
    (hA : ∀ x : Fin s,
      IsBiorthogonalDecomposition (MPOTensor.actTensor T (B x))
        (fun q : (y : Fin s) × Fin (M x y) ↦ B q.1)
        (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2)) :
    MPOTensor.IsBoundaryCompatible T (toTensorFromBlocks (μ := fun _ ↦ 1) B) := by
  intro X Y
  let Zb : ∀ y : Fin s, Matrix (Fin (D y)) (Fin (D y)) ℂ := fun y ↦
    ∑ x : Fin s, ∑ μ : Fin (M x y),
      V x y μ * MPOTensor.productBoundary X (Matrix.finSigmaDiagonalBlocks Y x) * W x y μ
  refine ⟨(Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' Zb),
    fun L hL ↦ ?_⟩
  have hdiag (y : Fin s) :
      Matrix.finSigmaDiagonalBlocks
        ((Matrix.reindex finSigmaFinEquiv finSigmaFinEquiv) (Matrix.blockDiagonal' Zb)) y =
        Zb y := by
    ext a b
    simp [Matrix.finSigmaDiagonalBlocks, Matrix.finSigmaDiagonalBlock]
  have hsplit : (mpvWithBoundary (toTensorFromBlocks (μ := fun _ ↦ 1) B) Y :
      (Fin L → Fin d) → ℂ) =
      ∑ x : Fin s, (mpvWithBoundary (B x) (Matrix.finSigmaDiagonalBlocks Y x) :
        (Fin L → Fin d) → ℂ) := by
    funext w
    rw [mpvWithBoundary_toTensorFromBlocks_one, Finset.sum_apply]
  rw [hsplit, Matrix.mulVec_sum]
  have hterm (x : Fin s) :
      MPOTensor.mpoWithBoundary T X L *ᵥ
          (mpvWithBoundary (B x) (Matrix.finSigmaDiagonalBlocks Y x) : (Fin L → Fin d) → ℂ) =
        ∑ y : Fin s, ∑ μ : Fin (M x y),
          (mpvWithBoundary (B y)
            (V x y μ * MPOTensor.productBoundary X (Matrix.finSigmaDiagonalBlocks Y x) * W x y μ) :
            (Fin L → Fin d) → ℂ) := by
    rw [MPOTensor.mpoWithBoundary_mulVec_eq_sum_of_biorthogonalDecomposition
      T (B x) (fun q : (y : Fin s) × Fin (M x y) ↦ B q.1)
      (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2) (hA x) X _ hL, Fintype.sum_sigma]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  funext w
  rw [mpvWithBoundary_toTensorFromBlocks_one]
  simp only [Finset.sum_apply, hdiag]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hlin : (mpvWithBoundary (B y) (Zb y) : (Fin L → Fin d) → ℂ) =
      ∑ x : Fin s, ∑ μ : Fin (M x y),
        (mpvWithBoundary (B y)
          (V x y μ * MPOTensor.productBoundary X (Matrix.finSigmaDiagonalBlocks Y x) * W x y μ) :
          (Fin L → Fin d) → ℂ) := by
    simp only [Zb, mpvWithBoundary_eq_groundSpaceMap, map_sum]
  rw [hlin]
  simp only [Finset.sum_apply]

end BlockBoundaryCompatibility

section JointUnionCommutation

variable {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}

/-- `jointMixedMPO` is arbitrary-boundary compatible with the unweighted block sum of
`jointMixedEndpointInterpolation A₀ A₁ γ` at every real parameter `γ : ℝ`, with no
injectivity or sector-separation assumption. Source: GLM23, Section 5, lines 1729–1771. -/
theorem isBoundaryCompatible_jointMixedMPO_interpolation {χ₀ χ₁ : ℕ}
    {M : Fin s → Fin s → ℕ}
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (h₀ : ∀ x, IsBiorthogonalDecomposition (MPOTensor.actTensor T₀ (A₀ x))
      (fun q : (y : Fin s) × Fin (M x y) ↦ A₀ q.1)
      (fun q ↦ V₀ x q.1 q.2) (fun q ↦ W₀ x q.1 q.2))
    (h₁ : ∀ x, IsBiorthogonalDecomposition (MPOTensor.actTensor T₁ (A₁ x))
      (fun q : (y : Fin s) × Fin (M x y) ↦ A₁ q.1)
      (fun q ↦ V₁ x q.1 q.2) (fun q ↦ W₁ x q.1 q.2))
    (γ : ℝ) :
    MPOTensor.IsBoundaryCompatible
      (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁)
      (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ)) :=
  isBoundaryCompatible_toTensorFromBlocks_of_biorthogonalDecomposition
    (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁) (jointMixedEndpointInterpolation A₀ A₁ γ)
    (fun x y μ ↦ blockMixedMPOAnalysis (V₀ x y μ) (V₁ x y μ))
    (fun x y μ ↦ blockMixedMPOSynthesis (W₀ x y μ) (W₁ x y μ))
    (fun x ↦ isBiorthogonalDecomposition_jointMixedMPO_action
      T₀ T₁ A₀ A₁ V₀ V₁ W₀ W₁ x (h₀ x) (h₁ x) γ)

/-- Under union adjoint closure of the two-site boundary ranges of a `jointMixedMPO`
family, the literal canonical periodic parent Hamiltonian of
`toTensorFromBlocks (fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ)` commutes
with every periodic common operator `mpo (J a) N` for all `γ : ℝ` and all `N ≥ 2`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1240–1320 and 1690–1777. -/
theorem hamiltonian_jointMixed_parentRingInteraction_commute_mpo_of_union
    {ι : Type*} {χ₀ χ₁ : ι → ℕ} {M : ι → Fin s → Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (O₀ : ∀ a : ι, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : ι, MPOTensor d₁ (χ₁ a))
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (h₀ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (h₁ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (MPOTensor.mpoWithBoundary
          (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) X 2)ᴴ =
        MPOTensor.mpoWithBoundary
          (jointMixedMPO (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b)) Y 2)
    (γ : ℝ) (a : ι) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (parentRingInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ))
        2 N).hamiltonian
      (MPOTensor.mpo (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) N) := by
  have : NeZero N := ⟨by omega⟩
  rw [← MPOTensor.mpoWithBoundary_one]
  refine Commute.sum_left _ _ _ fun i _ ↦ ?_
  rw [translationInvariant_term_of_le _ hN i]
  exact MPOTensor.placeAlong_ringWindow_commute_mpoWithBoundary _ hN i _
    (fun X ↦
      MPOTensor.parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep
        (fun b ↦ isBoundaryCompatible_jointMixedMPO_interpolation
          (O₀ b) (O₁ b) A₀ A₁ (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b) (h₀ b) (h₁ b) γ)
        (by norm_num) hstar a X)
    (Subalgebra.one_mem _)

/-- Under union adjoint closure of the two-site boundary ranges of a `jointMixedMPO`
family, the continuous extended interaction `jointMixedEndpointParentInteraction A₀ A₁ γ`
commutes with every two-site boundary operator across the entire closed interval
`γ ∈ [0, 1]`. Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1690–1777. -/
theorem jointMixedEndpointParentInteraction_commute_mpoWithBoundary_of_union
    {ι : Type*} {χ₀ χ₁ : ι → ℕ} {M : ι → Fin s → Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (O₀ : ∀ a : ι, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : ι, MPOTensor d₁ (χ₁ a))
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (h₀ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (h₁ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (MPOTensor.mpoWithBoundary
          (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) X 2)ᴴ =
        MPOTensor.mpoWithBoundary
          (jointMixedMPO (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b)) Y 2)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (a : ι)
    (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ) :
    Commute (jointMixedEndpointParentInteraction A₀ A₁ γ)
      (MPOTensor.mpoWithBoundary
        (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) X 2) := by
  let B := MPOTensor.mpoWithBoundary
    (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) X 2
  have hf := continuous_jointMixedEndpointParentInteraction A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁
  have hclosed : IsClosed {t : ℝ | jointMixedEndpointParentInteraction A₀ A₁ t * B =
      B * jointMixedEndpointParentInteraction A₀ A₁ t} :=
    isClosed_eq (hf.matrix_mul continuous_const) (continuous_const.matrix_mul hf)
  rw [← closure_Ioo (zero_ne_one' ℝ)] at hγ
  refine closure_minimal (fun t ht ↦ ?_) hclosed hγ
  change jointMixedEndpointParentInteraction A₀ A₁ t * B =
    B * jointMixedEndpointParentInteraction A₀ A₁ t
  rw [jointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction A₀ A₁ ht]
  exact
    (MPOTensor.parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep
      (fun b ↦ isBoundaryCompatible_jointMixedMPO_interpolation
        (O₀ b) (O₁ b) A₀ A₁ (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b) (h₀ b) (h₁ b) t)
      (by norm_num) hstar a X).eq

/-- Under union adjoint closure of the two-site boundary ranges of a `jointMixedMPO`
family, the continuous extended periodic Hamiltonian of
`jointMixedEndpointParentInteraction A₀ A₁ γ` commutes with every periodic common
operator `mpo (J a) N` across `[0, 1]` and all ring lengths `N ≥ 2`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1240–1320 and 1690–1777. -/
theorem hamiltonian_jointMixedEndpointParentInteraction_commute_mpo_of_union
    {ι : Type*} {χ₀ χ₁ : ι → ℕ} {M : ι → Fin s → Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (O₀ : ∀ a : ι, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : ι, MPOTensor d₁ (χ₁ a))
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (h₀ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (h₁ : ∀ a x, IsBiorthogonalDecomposition (MPOTensor.actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hstar : ∀ a (X : Matrix (Fin (χ₀ a + χ₁ a)) (Fin (χ₀ a + χ₁ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ₀ b + χ₁ b)) (Fin (χ₀ b + χ₁ b)) ℂ,
        (MPOTensor.mpoWithBoundary
          (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) X 2)ᴴ =
        MPOTensor.mpoWithBoundary
          (jointMixedMPO (O₀ b) (O₁ b) (VA₀ b) (VA₁ b) (WA₀ b) (WA₁ b)) Y 2)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (a : ι) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian
      (MPOTensor.mpo (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) N) := by
  have : NeZero N := ⟨by omega⟩
  rw [← MPOTensor.mpoWithBoundary_one]
  refine Commute.sum_left _ _ _ fun i _ ↦ ?_
  rw [translationInvariant_term_of_le _ hN i]
  exact MPOTensor.placeAlong_ringWindow_commute_mpoWithBoundary _ hN i _
    (jointMixedEndpointParentInteraction_commute_mpoWithBoundary_of_union
      A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁ h₀ h₁ hstar hγ a)
    (Subalgebra.one_mem _)

end JointUnionCommutation

/-! ### Multi-block gauge-covariant dual-pair adjoint criterion for `jointMixedMPO` -/

section DualBlockGaugeAdjoint

open MPOTensor

variable {d₀ d₁ s χ₀ χ₀' χ₁ χ₁' : ℕ} {D₀ D₁ : Fin s → ℕ}
  {M M' : Fin s → Fin s → ℕ}

/-- Multi-block gauge-covariant slice-adjoint data witnessing that the physical
adjoint of `jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁` is bond-similar to
`jointMixedMPO T₀' T₁' V₀' V₁' W₀' W₁'`. Notice the transposed block indices
`(y, x)` versus `(x, y)`, which naturally accommodate non-involutive block
permutations (such as group actions with `g⁻¹` dual to `g`).
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1600–1631 and 1708–1724. -/
structure DualBlockEndpointGaugeData
    (T₀ : MPOTensor d₀ χ₀) (T₀' : MPOTensor d₀ χ₀')
    (T₁ : MPOTensor d₁ χ₁) (T₁' : MPOTensor d₁ χ₁')
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₀ y)) (Fin (χ₀' * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (V₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₁ y)) (Fin (χ₁' * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₀' * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ)
    (W₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₁' * D₁ x)) (Fin (D₁ y)) ℂ) where
  G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ
  H₀ : Matrix (Fin χ₀') (Fin χ₀) ℂ
  G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ
  H₁ : Matrix (Fin χ₁') (Fin χ₁) ℂ
  M₀ : ∀ y x, Matrix (Fin (M y x)) (Fin (M' x y)) ℂ
  N₀ : ∀ y x, Matrix (Fin (M y x)) (Fin (M' x y)) ℂ
  M₁ : ∀ y x, Matrix (Fin (M y x)) (Fin (M' x y)) ℂ
  N₁ : ∀ y x, Matrix (Fin (M y x)) (Fin (M' x y)) ℂ
  c : ℂ
  hc : c ≠ 0
  hGH₀ : G₀ * H₀ = 1
  hHG₀ : H₀ * G₀ = 1
  hGH₁ : G₁ * H₁ = 1
  hHG₁ : H₁ * G₁ = 1
  hT₀ : ∀ i j, physicalAdjointTensor T₀ (i, j) = G₀ * T₀' (i, j) * H₀
  hT₁ : ∀ i j, physicalAdjointTensor T₁ (i, j) = G₁ * T₁' (i, j) * H₁
  hW₀ : ∀ y x μ α r k, star (W₀ y x μ (finProdFinEquiv (α, r)) k) =
    ∑ ν : Fin (M' x y), M₀ y x μ ν *
      ∑ α', G₀ α α' * W₀' x y ν (finProdFinEquiv (α', k)) r
  hW₁ : ∀ y x μ α r k, star (W₁ y x μ (finProdFinEquiv (α, r)) k) =
    ∑ ν : Fin (M' x y), M₁ y x μ ν *
      ∑ α', G₁ α α' * W₁' x y ν (finProdFinEquiv (α', k)) r
  hV₀ : ∀ y x μ β l s', star (V₀ y x μ l (finProdFinEquiv (β, s'))) =
    ∑ ν : Fin (M' x y), N₀ y x μ ν *
      ∑ β', V₀' x y ν s' (finProdFinEquiv (β', l)) * H₀ β' β
  hV₁ : ∀ y x μ β l s', star (V₁ y x μ l (finProdFinEquiv (β, s'))) =
    ∑ ν : Fin (M' x y), N₁ y x μ ν *
      ∑ β', V₁' x y ν s' (finProdFinEquiv (β', l)) * H₁ β' β
  hMN₀₁ : ∀ y x, (M₀ y x)ᵀ * N₁ y x = c⁻¹ • (1 : Matrix (Fin (M' x y)) (Fin (M' x y)) ℂ)
  hMN₁₀ : ∀ y x, (M₁ y x)ᵀ * N₀ y x = c • (1 : Matrix (Fin (M' x y)) (Fin (M' x y)) ℂ)

/-- Joint polar compression preserves `DualBlockEndpointGaugeData` automatically, since
`jointPolarSupportMPO` is an isometric physical basis change commuting with virtual bond
similarities. -/
noncomputable def DualBlockEndpointGaugeData.jointPolar
    {T₀ : MPOTensor d₀ χ₀} {T₀' : MPOTensor d₀ χ₀'}
    {T₁ : MPOTensor d₁ χ₁} {T₁' : MPOTensor d₁ χ₁'}
    {V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ}
    {V₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₀ y)) (Fin (χ₀' * D₀ x)) ℂ}
    {V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ}
    {V₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₁ y)) (Fin (χ₁' * D₁ x)) ℂ}
    {W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ}
    {W₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₀' * D₀ x)) (Fin (D₀ y)) ℂ}
    {W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ}
    {W₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₁' * D₁ x)) (Fin (D₁ y)) ℂ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (g : DualBlockEndpointGaugeData T₀ T₀' T₁ T₁' V₀ V₀' V₁ V₁' W₀ W₀' W₁ W₁') :
    DualBlockEndpointGaugeData
      (jointPolarSupportMPO A₀ T₀) (jointPolarSupportMPO A₀ T₀')
      (jointPolarSupportMPO A₁ T₁) (jointPolarSupportMPO A₁ T₁')
      V₀ V₀' V₁ V₁' W₀ W₀' W₁ W₁' where
  G₀ := g.G₀
  H₀ := g.H₀
  G₁ := g.G₁
  H₁ := g.H₁
  M₀ := g.M₀
  N₀ := g.N₀
  M₁ := g.M₁
  N₁ := g.N₁
  c := g.c
  hc := g.hc
  hGH₀ := g.hGH₀
  hHG₀ := g.hHG₀
  hGH₁ := g.hGH₁
  hHG₁ := g.hHG₁
  hT₀ i j := by
    rw [jointPolarSupportMPO, jointPolarSupportMPO, physicalAdjointTensor_changePhysicalBasis]
    exact changePhysicalBasis_conj_bond _ g.G₀ g.H₀ g.hT₀ i j
  hT₁ i j := by
    rw [jointPolarSupportMPO, jointPolarSupportMPO, physicalAdjointTensor_changePhysicalBasis]
    exact changePhysicalBasis_conj_bond _ g.G₁ g.H₁ g.hT₁ i j
  hW₀ := g.hW₀
  hW₁ := g.hW₁
  hV₀ := g.hV₀
  hV₁ := g.hV₁
  hMN₀₁ := g.hMN₀₁
  hMN₁₀ := g.hMN₁₀

private theorem cross_sum_gauge_block {m m' n₀ n₁ n₀' n₁' : ℕ}
    (f : Fin m' → Fin n₀' → ℂ) (g : Fin m' → Fin n₁' → ℂ)
    (P : Matrix (Fin n₀) (Fin n₀') ℂ) (Q : Matrix (Fin n₁') (Fin n₁) ℂ)
    (M N : Matrix (Fin m) (Fin m') ℂ) (κ : ℂ)
    (hMN : Mᵀ * N = κ • (1 : Matrix (Fin m') (Fin m') ℂ))
    (α : Fin n₀) (β : Fin n₁) :
    ∑ μ : Fin m,
        (∑ ν : Fin m', M μ ν * ∑ α' : Fin n₀', P α α' * f ν α') *
        (∑ ν' : Fin m', N μ ν' * ∑ β' : Fin n₁', g ν' β' * Q β' β) =
      ∑ β' : Fin n₁', ∑ α' : Fin n₀',
        P α α' * (∑ ν : Fin m', f ν α' * g ν β') * (κ * Q β' β) := by
  calc
    ∑ μ : Fin m,
        (∑ ν : Fin m', M μ ν * ∑ α' : Fin n₀', P α α' * f ν α') *
        (∑ ν' : Fin m', N μ ν' * ∑ β' : Fin n₁', g ν' β' * Q β' β)
      = ∑ μ : Fin m, ∑ ν : Fin m', ∑ ν' : Fin m',
          (M μ ν * N μ ν') *
            ((∑ α' : Fin n₀', P α α' * f ν α') *
              (∑ β' : Fin n₁', g ν' β' * Q β' β)) := by
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν' _ ↦ by ring
    _ = ∑ ν : Fin m', ∑ ν' : Fin m',
          (∑ μ : Fin m, M μ ν * N μ ν') *
            ((∑ α' : Fin n₀', P α α' * f ν α') *
              (∑ β' : Fin n₁', g ν' β' * Q β' β)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν' _ ↦ by rw [← Finset.sum_mul]
    _ = ∑ ν : Fin m', κ *
          ((∑ α' : Fin n₀', P α α' * f ν α') *
            (∑ β' : Fin n₁', g ν β' * Q β' β)) := by
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.sum_eq_single ν]
        · have hdiag := congrFun (congrFun hMN ν) ν
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
            Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
          rw [hdiag]
        · intro ν' _ hν'
          have hoff := congrFun (congrFun hMN ν) ν'
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
            Matrix.one_apply_ne (Ne.symm hν'), smul_eq_mul, mul_zero] at hoff
          rw [hoff, zero_mul]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    _ = ∑ ν : Fin m', ∑ β' : Fin n₁', ∑ α' : Fin n₀',
          P α α' * (f ν α' * g ν β') * (κ * Q β' β) := by
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β' _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α' _ ↦ by ring
    _ = ∑ β' : Fin n₁', ∑ α' : Fin n₀',
          P α α' * (∑ ν : Fin m', f ν α' * g ν β') * (κ * Q β' β) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β' _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α' _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]

private theorem fromBlocks_conj_apply
    (G₀ : Matrix (Fin χ₀) (Fin χ₀') ℂ) (G₁ : Matrix (Fin χ₁) (Fin χ₁') ℂ)
    (H₀ : Matrix (Fin χ₀') (Fin χ₀) ℂ) (H₁ : Matrix (Fin χ₁') (Fin χ₁) ℂ)
    (c : ℂ) (B : Matrix (Fin χ₀' ⊕ Fin χ₁') (Fin χ₀' ⊕ Fin χ₁') ℂ)
    (α β : Fin χ₀ ⊕ Fin χ₁) :
    (Matrix.fromBlocks G₀ 0 0 (c • G₁) * B * Matrix.fromBlocks H₀ 0 0 (c⁻¹ • H₁)) α β =
      match α, β with
      | .inl α, .inl β => ∑ β', ∑ α', G₀ α α' * B (.inl α') (.inl β') * H₀ β' β
      | .inl α, .inr β => ∑ β', ∑ α', G₀ α α' * B (.inl α') (.inr β') * (c⁻¹ * H₁ β' β)
      | .inr α, .inl β => ∑ β', ∑ α', (c * G₁ α α') * B (.inr α') (.inl β') * H₀ β' β
      | .inr α, .inr β => ∑ β', ∑ α', (c * G₁ α α') * B (.inr α') (.inr β') * (c⁻¹ * H₁ β' β) := by
  have hmul :
      (Matrix.fromBlocks G₀ 0 0 (c • G₁) * B * Matrix.fromBlocks H₀ 0 0 (c⁻¹ • H₁)) α β =
        ∑ β' : Fin χ₀' ⊕ Fin χ₁', ∑ α' : Fin χ₀' ⊕ Fin χ₁',
          Matrix.fromBlocks G₀ 0 0 (c • G₁) α α' * B α' β' *
            Matrix.fromBlocks H₀ 0 0 (c⁻¹ • H₁) β' β := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [hmul]
  rcases α with α | α <;> rcases β with β | β <;>
    simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.smul_apply,
      smul_eq_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

/-- **Multi-block gauge-covariant physical-adjoint similarity for `jointMixedMPO`.**
Under `DualBlockEndpointGaugeData`, the physical adjoint of `jointMixedMPO` equals
the dual `jointMixedMPO` conjugated by `G₀ ⊕ (c • G₁)` and `H₀ ⊕ (c⁻¹ • H₁)`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1600–1631 and 1708–1724. -/
theorem physicalAdjointTensor_jointMixedMPO_of_gauge
    {T₀ : MPOTensor d₀ χ₀} {T₀' : MPOTensor d₀ χ₀'}
    {T₁ : MPOTensor d₁ χ₁} {T₁' : MPOTensor d₁ χ₁'}
    {V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ}
    {V₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₀ y)) (Fin (χ₀' * D₀ x)) ℂ}
    {V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ}
    {V₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₁ y)) (Fin (χ₁' * D₁ x)) ℂ}
    {W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ}
    {W₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₀' * D₀ x)) (Fin (D₀ y)) ℂ}
    {W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ}
    {W₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₁' * D₁ x)) (Fin (D₁ y)) ℂ}
    (g : DualBlockEndpointGaugeData T₀ T₀' T₁ T₁' V₀ V₀' V₁ V₁' W₀ W₀' W₁ W₁')
    (i j : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    physicalAdjointTensor (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁) (i, j) =
      mixedEndpointBondGauge g.G₀ g.G₁ g.c *
        jointMixedMPO T₀' T₁' V₀' V₁' W₀' W₁' (i, j) *
        mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ := by
  obtain ⟨p, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective i
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective j
  ext α β
  obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
  obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
  rw [mixedEndpointBondGauge, mixedEndpointBondGauge, jointMixedMPO_equivFin,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  simp only [physicalAdjointTensor_apply, jointMixedMPO_equivFin, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rw [fromBlocks_conj_apply]
  rcases α with α | α <;> rcases β with β | β
  · cases p with
    | inl p₀ =>
      cases q with
      | inl q₀ =>
        have ht := congrFun (congrFun (g.hT₀ p₀ q₀) α) β
        simpa only [jointMixedMPOLetter, physicalAdjointTensor_apply, Matrix.mul_apply,
          Finset.sum_mul] using ht
      | inr q => simp [jointMixedMPOLetter]
    | inr p => simp [jointMixedMPOLetter]
  · cases p with
    | inl p₀ => simp [jointMixedMPOLetter]
    | inr p =>
      cases p with
      | inl p₀₁ =>
        rcases p₀₁ with ⟨y, r, s'⟩
        cases q with
        | inl q₀ => simp [jointMixedMPOLetter]
        | inr q =>
          cases q with
          | inl q₀₁ =>
            rcases q₀₁ with ⟨x, k, l⟩
            simp only [jointMixedMPOLetter, star_sum]
            simp_rw [star_mul', g.hW₀, g.hV₁]
            exact cross_sum_gauge_block
              (fun ν α' ↦ W₀' x y ν (finProdFinEquiv (α', k)) r)
              (fun ν β' ↦ V₁' x y ν s' (finProdFinEquiv (β', l)))
              g.G₀ g.H₁ (g.M₀ y x) (g.N₁ y x) g.c⁻¹ (g.hMN₀₁ y x) α β
          | inr q => simp [jointMixedMPOLetter]
      | inr p => simp [jointMixedMPOLetter]
  · cases p with
    | inl p₀ => simp [jointMixedMPOLetter]
    | inr p =>
      cases p with
      | inl p₀₁ => simp [jointMixedMPOLetter]
      | inr p =>
        cases p with
        | inl p₁₀ =>
          rcases p₁₀ with ⟨y, r, s'⟩
          cases q with
          | inl q₀ => simp [jointMixedMPOLetter]
          | inr q =>
            cases q with
            | inl q₀₁ => simp [jointMixedMPOLetter]
            | inr q =>
              cases q with
              | inl q₁₀ =>
                rcases q₁₀ with ⟨x, k, l⟩
                simp only [jointMixedMPOLetter, star_sum]
                simp_rw [star_mul', g.hW₁, g.hV₀]
                refine (cross_sum_gauge_block
                  (fun ν α' ↦ W₁' x y ν (finProdFinEquiv (α', k)) r)
                  (fun ν β' ↦ V₀' x y ν s' (finProdFinEquiv (β', l)))
                  g.G₁ g.H₀ (g.M₁ y x) (g.N₀ y x) g.c (g.hMN₁₀ y x) α β).trans ?_
                refine Finset.sum_congr rfl fun β' _ ↦ Finset.sum_congr rfl fun α' _ ↦ by ring
              | inr q₁ => simp [jointMixedMPOLetter]
        | inr p₁ => simp [jointMixedMPOLetter]
  · cases p with
    | inl p₀ => simp [jointMixedMPOLetter]
    | inr p =>
      cases p with
      | inl p₀₁ => simp [jointMixedMPOLetter]
      | inr p =>
        cases p with
        | inl p₁₀ => simp [jointMixedMPOLetter]
        | inr p₁ =>
          cases q with
          | inl q₀ => simp [jointMixedMPOLetter]
          | inr q =>
            cases q with
            | inl q₀₁ => simp [jointMixedMPOLetter]
            | inr q =>
              cases q with
              | inl q₁₀ => simp [jointMixedMPOLetter]
              | inr q₁ =>
                have ht := congrFun (congrFun (g.hT₁ p₁ q₁) α) β
                simp only [jointMixedMPOLetter, physicalAdjointTensor_apply, Matrix.mul_apply,
                  Finset.sum_mul] at ht ⊢
                rw [ht]
                refine Finset.sum_congr rfl fun β' _ ↦ Finset.sum_congr rfl fun α' _ ↦ ?_
                have hcc : g.c * g.c⁻¹ = 1 := mul_inv_cancel₀ g.hc
                linear_combination (g.G₁ α α' * T₁' (p₁, q₁) α' β' * g.H₁ β' β) * hcc.symm

/-- Boundary transport of the physical adjoint of `jointMixedMPO` at every chain length
`N : ℕ` under `DualBlockEndpointGaugeData`. -/
theorem conjTranspose_mpoWithBoundary_jointMixedMPO_of_gauge
    {T₀ : MPOTensor d₀ χ₀} {T₀' : MPOTensor d₀ χ₀'}
    {T₁ : MPOTensor d₁ χ₁} {T₁' : MPOTensor d₁ χ₁'}
    {V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ}
    {V₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₀ y)) (Fin (χ₀' * D₀ x)) ℂ}
    {V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ}
    {V₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (D₁ y)) (Fin (χ₁' * D₁ x)) ℂ}
    {W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ}
    {W₀' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₀' * D₀ x)) (Fin (D₀ y)) ℂ}
    {W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ}
    {W₁' : ∀ x y, Fin (M' x y) → Matrix (Fin (χ₁' * D₁ x)) (Fin (D₁ y)) ℂ}
    (g : DualBlockEndpointGaugeData T₀ T₀' T₁ T₁' V₀ V₀' V₁ V₁' W₀ W₀' W₁ W₁')
    (X : Matrix (Fin (χ₀ + χ₁)) (Fin (χ₀ + χ₁)) ℂ) (N : ℕ) :
    (mpoWithBoundary (jointMixedMPO T₀ T₁ V₀ V₁ W₀ W₁) X N)ᴴ =
      mpoWithBoundary (jointMixedMPO T₀' T₁' V₀' V₁' W₀' W₁')
        (mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ * X.map (starRingEnd ℂ) *
          mixedEndpointBondGauge g.G₀ g.G₁ g.c) N := by
  have hGH : mixedEndpointBondGauge g.G₀ g.G₁ g.c *
      mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ = 1 :=
    mixedEndpointBondGauge_mul g.G₀ g.G₁ g.H₀ g.H₁ g.hc g.hGH₀ g.hGH₁
  have hHG : mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ *
      mixedEndpointBondGauge g.G₀ g.G₁ g.c = 1 := by
    simpa only [inv_inv] using
      mixedEndpointBondGauge_mul g.H₀ g.H₁ g.G₀ g.G₁ (inv_ne_zero g.hc) g.hHG₀ g.hHG₁
  rw [conjTranspose_mpoWithBoundary]
  refine mpoWithBoundary_eq_of_conj hHG hGH (fun i j ↦ ?_) _ N
  rw [physicalAdjointTensor_jointMixedMPO_of_gauge g i j]
  simp only [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  rw [Matrix.mul_assoc, hHG, Matrix.mul_one]

/-- Under a dual-label family of `DualBlockEndpointGaugeData`, the literal canonical
periodic parent Hamiltonian of `toTensorFromBlocks (fun _ ↦ 1)
(jointMixedEndpointInterpolation A₀ A₁ γ)` commutes with every periodic common MPO
for all `γ : ℝ` and all `N ≥ 2`. -/
theorem hamiltonian_jointMixed_parentRingInteraction_commute_mpo_of_dual_gauge
    {ι : Type*} {χ₀ χ₁ : ι → ℕ} {M : ι → Fin s → Fin s → ℕ}
    (dual : ι → ι)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (O₀ : ∀ a : ι, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : ι, MPOTensor d₁ (χ₁ a))
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (h₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (h₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hg : ∀ a : ι, DualBlockEndpointGaugeData
      (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
      (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a)))
    (γ : ℝ) (a : ι) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (parentRingInteraction
        (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation A₀ A₁ γ))
        2 N).hamiltonian
      (mpo (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) N) :=
  hamiltonian_jointMixed_parentRingInteraction_commute_mpo_of_union
    A₀ A₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁ h₀ h₁
    (fun b X ↦ ⟨dual b, _, conjTranspose_mpoWithBoundary_jointMixedMPO_of_gauge (hg b) X 2⟩)
    γ a hN

/-- Under a dual-label family of `DualBlockEndpointGaugeData`, the continuous extended
periodic Hamiltonian of `jointMixedEndpointParentInteraction A₀ A₁ γ` commutes with
every periodic common MPO across `[0, 1]` and all ring lengths `N ≥ 2`. -/
theorem hamiltonian_jointMixedEndpointParentInteraction_commute_mpo_of_dual_gauge
    {ι : Type*} {χ₀ χ₁ : ι → ℕ} {M : ι → Fin s → Fin s → ℕ}
    (dual : ι → ι)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (O₀ : ∀ a : ι, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : ι, MPOTensor d₁ (χ₁ a))
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (h₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (h₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hg : ∀ a : ι, DualBlockEndpointGaugeData
      (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
      (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a)))
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (a : ι) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N (jointMixedEndpointParentInteraction A₀ A₁ γ)).hamiltonian
      (mpo (jointMixedMPO (O₀ a) (O₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)) N) :=
  hamiltonian_jointMixedEndpointParentInteraction_commute_mpo_of_union
    A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ O₀ O₁ VA₀ VA₁ WA₀ WA₁ h₀ h₁
    (fun b X ↦ ⟨dual b, _, conjTranspose_mpoWithBoundary_jointMixedMPO_of_gauge (hg b) X 2⟩)
    hγ a hN

/-- **Joint-polar-compressed block-injective mixed path with periodic MPO–Hamiltonian
commutation.** Upgrading `jointPolar_mixedPath_action_fusion_groundSpace_and_uniform_gap`
with `DualBlockEndpointGaugeData` on the endpoint operators `(O₀, O₁)` supplies periodic
MPO–Hamiltonian commutation across `[0, 1]` and all `K ≥ 2` for both the continuous
extended Hamiltonian and the literal canonical parent Hamiltonian, with no physical
sector-separation assumption.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1240–1320, 1584–1631, 1690–1777. -/
theorem jointPolar_mixedPath_commute_mpo_of_dual_gauge
    {r : ℕ} {χ₀ χ₁ : Fin r → ℕ} {M : Fin r → Fin s → Fin s → ℕ}
    (dual : Fin r → Fin r)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (hg : ∀ a : Fin r, DualBlockEndpointGaugeData
      (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a))
      (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))) :
    let B₀ := jointPolarPosTensor A₀
    let B₁ := jointPolarPosTensor A₁
    let P₀ := fun a ↦ jointPolarSupportMPO A₀ (O₀ a)
    let P₁ := fun a ↦ jointPolarSupportMPO A₁ (O₁ a)
    let J := fun a ↦ jointMixedMPO (P₀ a) (P₁ a) (VA₀ a) (VA₁ a) (WA₀ a) (WA₁ a)
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (a : Fin r) (K : ℕ) (hK : 2 ≤ K),
      haveI : NeZero K := ⟨by omega⟩;
      Commute (translationInvariant K (jointMixedEndpointParentInteraction B₀ B₁ γ)).hamiltonian
        (mpo (J a) K)) ∧
    (∀ (γ : ℝ) (a : Fin r) (K : ℕ) (hK : 2 ≤ K),
      haveI : NeZero K := ⟨by omega⟩;
      Commute (parentRingInteraction
          (toTensorFromBlocks (μ := fun _ ↦ 1) (jointMixedEndpointInterpolation B₀ B₁ γ))
          2 K).hamiltonian
        (mpo (J a) K)) := by
  have hB₀ : ∀ a x, IsBiorthogonalDecomposition
      (actTensor (jointPolarSupportMPO A₀ (O₀ a)) (jointPolarPosTensor A₀ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ jointPolarPosTensor A₀ q.1)
      (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2) :=
    fun a x ↦ isBiorthogonalDecomposition_actTensor_jointPolarSupportMPO hSpan₀ (hA₀ a) x
  have hB₁ : ∀ a x, IsBiorthogonalDecomposition
      (actTensor (jointPolarSupportMPO A₁ (O₁ a)) (jointPolarPosTensor A₁ x))
      (fun q : (y : Fin s) × Fin (M a x y) ↦ jointPolarPosTensor A₁ q.1)
      (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2) :=
    fun a x ↦ isBiorthogonalDecomposition_actTensor_jointPolarSupportMPO hSpan₁ (hA₁ a) x
  refine ⟨fun γ hγ a K hK ↦ ?_, fun γ a K hK ↦ ?_⟩
  · exact hamiltonian_jointMixedEndpointParentInteraction_commute_mpo_of_dual_gauge
      dual (jointPolarPosTensor A₀) (jointPolarPosTensor A₁)
      (wordTupleSpanTop_jointPolarPosTensor A₀ hSpan₀)
      (wordTupleSpanTop_jointPolarPosTensor A₁ hSpan₁)
      hD₀ hD₁ (fun a ↦ jointPolarSupportMPO A₀ (O₀ a)) (fun a ↦ jointPolarSupportMPO A₁ (O₁ a))
      VA₀ VA₁ WA₀ WA₁ hB₀ hB₁ (fun a ↦ (hg a).jointPolar A₀ A₁) hγ a hK
  · exact hamiltonian_jointMixed_parentRingInteraction_commute_mpo_of_dual_gauge
      dual (jointPolarPosTensor A₀) (jointPolarPosTensor A₁)
      (fun a ↦ jointPolarSupportMPO A₀ (O₀ a)) (fun a ↦ jointPolarSupportMPO A₁ (O₁ a))
      VA₀ VA₁ WA₀ WA₁ hB₀ hB₁ (fun a ↦ (hg a).jointPolar A₀ A₁) γ a hK

end DualBlockGaugeAdjoint

end MPSTensor.MPOSymmetry
