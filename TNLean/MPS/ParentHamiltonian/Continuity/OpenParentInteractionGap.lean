/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.PhysicalDeformation
public import TNLean.Algebra.HasGapAboveKernel
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Spectral.Gap.PositiveComparisonGap

/-!
# Uniform open-chain gaps for positive parent interactions

Positive local parent interactions are comparable with the canonical parent
projection. Summing nonwrapping translates preserves the comparison, so the
canonical open-chain gap transfers to each fixed interaction. Compactness gives
a common lower comparison constant for continuous families. In particular,
for a fixed canonical tensor, compact families of positive local parent
interactions have one positive gap uniform in the parameter and chain length.

Source: CPGSV21, arXiv:2011.12127, lines 2170--2172; Nachtergaele,
arXiv:cond-mat/9410110, Theorem 1.2 and Section 6.

**Scope restriction (sufficient interaction range):** The canonical-tensor
consequences assume either \(R\geq S+1\) at a supplied simultaneous injectivity
length, or \(R>\max(1,D^2+2D-3)\).
The comparison theorems have no injectivity assumption.
The range restriction is documented in
`docs/paper-gaps/cpgsv21_block_parent_interaction_range.tex`.

The statements are for the open-chain translates of the matrix of a parent interaction
(`ManyBody.Interaction.chainTranslates`); each gap is stated above the kernel: every eigenvalue
of the Hamiltonian is `0` or at least the gap.
-/

@[expose] public section

open MPTensor

open scoped Topology ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

section Interaction

open scoped MatrixOrder
open ManyBody.Interaction (chainTranslates hamiltonian_chainTranslates_mono
  hamiltonian_chainTranslates_smul posSemidef_hamiltonian_chainTranslates)

/-- The Hamiltonian of the open-chain translates of a fixed positive parent interaction is
comparable in both directions to the Hamiltonian of the canonical parent interaction on the
open chain, with constants independent of the chain length.
Source: CPGSV21, arXiv:2011.12127, lines 2170--2172. -/
theorem IsParentInteraction.exists_pos_hamiltonian_chainTranslates_comparison
    {R : ℕ} {A : MPTensor α (Fin D)} {h : Matrix (Fin R → α) (Fin R → α) ℂ}
    (hh : IsParentInteraction A R (Matrix.toEuclideanLin h)) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ N : ℕ,
      (κ : ℂ) • (parentChainInteraction A R N).hamiltonian ≤
        (chainTranslates R N h).hamiltonian ∧
      (chainTranslates R N h).hamiltonian ≤
        (C : ℂ) • (parentChainInteraction A R N).hamiltonian := by
  obtain ⟨κ, C, hκ, hC, hLower, hUpper⟩ :=
    hh.exists_pos_comparison_toEuclideanLin_toMatrix'_parentInteraction
  rw [← map_smul, Matrix.toEuclideanLin_le_toEuclideanLin_iff] at hLower hUpper
  refine ⟨κ, C, hκ, hC, fun N ↦ ⟨?_, ?_⟩⟩
  · simpa only [hamiltonian_chainTranslates_smul] using hamiltonian_chainTranslates_mono hLower N
  · simpa only [hamiltonian_chainTranslates_smul] using hamiltonian_chainTranslates_mono hUpper N

/-- The Hamiltonians of the open-chain translates of a positive parent interaction and of the
canonical parent interaction on the open chain have identical kernels at every length.
Source: CPGSV21, arXiv:2011.12127, lines 2170--2172. -/
theorem IsParentInteraction.ker_hamiltonian_chainTranslates_eq_ker_parentChainInteraction
    {A : MPTensor α (Fin D)} {h : Matrix (Fin R → α) (Fin R → α) ℂ}
    (hh : IsParentInteraction A R (Matrix.toEuclideanLin h)) (N : ℕ) :
    LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
      LinearMap.ker (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) := by
  obtain ⟨κ, C, hκ, hC, hComparison⟩ := hh.exists_pos_hamiltonian_chainTranslates_comparison
  refine ((Matrix.isPositive_toEuclideanLin_iff.mpr
    (posSemidef_hamiltonian_parentChainInteraction A R N)).ker_eq_of_smul_le_of_le_smul
    (Matrix.isPositive_toEuclideanLin_iff.mpr
      (ManyBody.Interaction.posSemidef_hamiltonian_chainTranslates
        (Matrix.isPositive_toEuclideanLin_iff.mp hh.isPositive) N)) hκ zero_lt_one hC ?_ ?_).symm
  · rw [Complex.ofReal_one, one_smul, ← map_smul, Matrix.toEuclideanLin_le_toEuclideanLin_iff]
    exact (hComparison N).1
  · rw [Complex.ofReal_one, one_smul, ← map_smul, Matrix.toEuclideanLin_le_toEuclideanLin_iff]
    exact (hComparison N).2

/-- A compact continuous family of positive parent interactions, given by their matrices, bounds
the canonical parent projections below by one positive constant. Source:
arXiv:1010.3732, Appendix A; arXiv:2011.12127, lines 2170--2172. -/
theorem exists_uniform_pos_toMatrix'_parentInteraction_le_of_compact
    {X : Type*} [TopologicalSpace X] {R : ℕ}
    (A : X → MPTensor α (Fin D))
    (hProj : Continuous fun x => ((groundSpace (A x) R).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection)
    (H : X → Matrix (Fin R → α) (Fin R → α) ℂ)
    (hH : Continuous H) (hParent : ∀ x, IsParentInteraction (A x) R (Matrix.toEuclideanLin (H x)))
    {S : Set X} (hS : IsCompact S) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ S,
      (κ : ℂ) • LinearMap.toMatrix' (parentInteraction (A x) R) ≤ H x := by
  let e := (Matrix.toEuclideanCLM : Matrix (Fin R → α) (Fin R → α) ℂ ≃⋆ₐ[ℂ] _)
  have hH' : Continuous fun x ↦ e (H x) :=
    e.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp hH
  have hParent' : ∀ x, IsParentInteraction (A x) R (e (H x)).toLinearMap := hParent
  have hK : Continuous fun x ↦ (LinearMap.ker (e (H x)).toLinearMap).starProjection := by
    simpa only [(hParent' _).ker_eq] using hProj
  obtain ⟨κ, hκ, hGap⟩ :=
    ContinuousLinearMap.exists_uniform_norm_gap_of_compact (fun x ↦ e (H x)) hH' hK hS
  refine ⟨κ, hκ, fun x hx ↦ ?_⟩
  rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff, map_smul,
    toEuclideanLin_toMatrix'_parentInteraction]
  have h := (hParent' x).isPositive.smul_orthogonal_ker_projection_le_of_norm_gap
    (hGap x hx)
  rw [(hParent' x).ker_eq] at h
  exact h

/-- A supplied uniform gap of the Hamiltonians of the canonical parent interactions on the open
chain transfers to the open-chain translates of a compact continuous family of positive parent
interactions with continuous local ground projections. Each gap is stated above the kernel: every
eigenvalue is `0` or at least the gap. This proves the positive comparison step;
the canonical family gap is supplied. Source: CPGSV21, arXiv:2011.12127, lines 2170--2172;
arXiv:1010.3732, Appendix A, lines 2477--2480 and 2575--2578. -/
theorem exists_uniform_hamiltonian_chainTranslates_gap_of_compact_canonical_gap
    {X : Type*} [TopologicalSpace X] {R N₀ : ℕ}
    (A : X → MPTensor α (Fin D))
    (hProj : Continuous fun x ↦ ((groundSpace (A x) R).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap).starProjection)
    (H : X → Matrix (Fin R → α) (Fin R → α) ℂ) (hH : Continuous H)
    (hParent : ∀ x, IsParentInteraction (A x) R (Matrix.toEuclideanLin (H x)))
    {K : Set X} (hK : IsCompact K) {γ : ℝ} (hγ : 0 < γ)
    (hGap : ∀ x ∈ K, ∀ N : ℕ, N₀ ≤ N → HasGapAboveKernel
      (parentChainInteraction (A x) R N).hamiltonian γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ N : ℕ, N₀ ≤ N → HasGapAboveKernel
      (chainTranslates R N (H x)).hamiltonian δ := by
  obtain ⟨κ, hκ, hLower⟩ :=
    exists_uniform_pos_toMatrix'_parentInteraction_le_of_compact A hProj H hH hParent hK
  refine ⟨κ * γ, mul_pos hκ hγ, fun x hx N hN ↦ ?_⟩
  obtain ⟨_, C, _, hC, hComparison⟩ :=
    (hParent x).exists_pos_hamiltonian_chainTranslates_comparison
  exact ManyBody.forall_hasEigenvalue_of_smul_le_of_le_smul
    (posSemidef_hamiltonian_parentChainInteraction (A x) R N)
    (posSemidef_hamiltonian_chainTranslates
      (Matrix.isPositive_toEuclideanLin_iff.mp (hParent x).isPositive) N) hκ hC
    (by simpa only [hamiltonian_chainTranslates_smul] using
      hamiltonian_chainTranslates_mono (hLower x hx) N)
    (hComparison N).2 (hGap x hx N hN)

end Interaction

end MPSTensor
