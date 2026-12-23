/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.Continuity.CompactParentInteractionGap
import TNLean.MPS.ParentHamiltonian.Gap.CanonicalParentGap
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.CyclicWindowOpenHamiltonian
import QICLean.Analysis.TensorProduct.EuclideanFiberwiseMap
import QICLean.Spectral.Gap.PositiveComparisonGap
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian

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
length, or \(R\geq3D^5\). The comparison theorems have no injectivity assumption.
The range restriction is documented in
`docs/paper-gaps/cpgsv21_block_parent_interaction_range.tex`.

The statements are for the open-chain translates of the matrix of a parent interaction
(`ManyBody.Interaction.chainTranslates`); each gap is stated above the kernel: every eigenvalue
of the Hamiltonian is `0` or at least the gap.
-/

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

/-- A uniform gap of the Hamiltonian of the canonical parent interaction on the open chain
transfers to the open-chain translates of a fixed positive parent interaction. Each gap is stated
above the kernel: every eigenvalue is `0` or at least the gap.
Source: CPGSV21, arXiv:2011.12127, lines 2170--2172. -/
theorem IsParentInteraction.exists_hamiltonian_chainTranslates_uniform_gap_of_canonical_gap
    {R : ℕ} {A : MPTensor α (Fin D)} {h : Matrix (Fin R → α) (Fin R → α) ℂ}
    (hh : IsParentInteraction A R (Matrix.toEuclideanLin h)) {γ : ℝ} (hγ : 0 < γ)
    (hGap : ∀ N : ℕ, R ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) μ →
        μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, R ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨κ, C, hκ, hC, hComp⟩ := hh.exists_pos_hamiltonian_chainTranslates_comparison
  exact ⟨κ * γ, mul_pos hκ hγ, fun N hN ↦
    ManyBody.forall_hasEigenvalue_of_smul_le_of_le_smul
      (posSemidef_hamiltonian_parentChainInteraction A R N)
      (posSemidef_hamiltonian_chainTranslates
        (Matrix.isPositive_toEuclideanLin_iff.mp hh.isPositive) N)
      hκ hC (hComp N).1 (hComp N).2 (hGap N hN)⟩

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
    (hGap : ∀ x ∈ K, ∀ N : ℕ, N₀ ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction (A x) R N).hamiltonian) μ →
        μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ N : ℕ, N₀ ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (chainTranslates R N (H x)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  let e := (Matrix.toEuclideanCLM : Matrix (Fin R → α) (Fin R → α) ℂ ≃⋆ₐ[ℂ] _)
  have hE : Continuous fun x ↦ e (H x) :=
    e.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp hH
  have hKer : Continuous fun x ↦ (LinearMap.ker (e (H x)).toLinearMap).starProjection := by
    simpa only [e, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, (hParent _).ker_eq] using hProj
  obtain ⟨κ, hκ, hUniform⟩ :=
    ContinuousLinearMap.exists_uniform_norm_gap_of_compact (fun x ↦ e (H x)) hE hKer hK
  refine ⟨κ * γ, mul_pos hκ hγ, fun x hx N hN ↦ ?_⟩
  have hLocal : (κ : ℂ) • LinearMap.toMatrix' (parentInteraction (A x) R) ≤ H x := by
    rw [← Matrix.toEuclideanLin_le_toEuclideanLin_iff, map_smul,
      toEuclideanLin_toMatrix'_parentInteraction, ← (hParent x).ker_eq]
    exact (hParent x).isPositive.smul_orthogonal_ker_projection_le_of_norm_gap
      (hUniform x hx)
  obtain ⟨_, C, _, hC, hComparison⟩ :=
    (hParent x).exists_pos_hamiltonian_chainTranslates_comparison
  exact ManyBody.forall_hasEigenvalue_of_smul_le_of_le_smul
    (posSemidef_hamiltonian_parentChainInteraction (A x) R N)
    (posSemidef_hamiltonian_chainTranslates
      (Matrix.isPositive_toEuclideanLin_iff.mp (hParent x).isPositive) N) hκ hC
    (by simpa only [hamiltonian_chainTranslates_smul] using
      hamiltonian_chainTranslates_mono hLocal N)
    (hComparison N).2 (hGap x hx N hN)

/-- Every fixed positive parent interaction of a canonical tensor has a uniform
open-chain gap at an admissible simultaneous injectivity range: every eigenvalue of the
Hamiltonian of its open-chain translates is `0` or at least the gap.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2 and Section 6;
CPGSV21, arXiv:2011.12127, lines 2114--2129 and 2170--2172. -/
theorem _root_.MPTensor.CanonicalFormData.exists_openInteraction_uniform_gap_of_wordTupleSpanTop
    [Nonempty α] {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {S R : ℕ}
    (hS : 0 < S) (hSpan : WordTupleSpanTop
      (fun j ↦ data.blocks (data.representativeIndex j)) S) (hR : S + 1 ≤ R)
    {h : Matrix (Fin R → α) (Fin R → α) ℂ}
    (hh : IsParentInteraction A R (Matrix.toEuclideanLin h)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, R ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨γ, hγ, hGap⟩ := data.exists_parentChainInteraction_gap_of_wordTupleSpanTop
    hS hSpan hR
  exact hh.exists_hamiltonian_chainTranslates_uniform_gap_of_canonical_gap hγ hGap

/-- A compact continuous family of positive parent interactions for one fixed
canonical tensor has one positive open-chain gap uniform in the parameter and
all admissible lengths: every eigenvalue of each Hamiltonian is `0` or at least the gap.
The tensor and its simultaneous injectivity length are fixed. This is a consequence of the
local projector comparison in CPGSV21, arXiv:2011.12127, lines 2170--2172, and Nachtergaele's
finite-interval gap, arXiv:cond-mat/9410110, Theorem 1.2 and Section 6. -/
theorem _root_.MPTensor.CanonicalFormData.exists_uniform_openInteraction_gap_of_compact
    [Nonempty α] {X : Type*} [TopologicalSpace X]
    {A : MPTensor α (Fin D)} (data : CanonicalFormData A) {S R : ℕ}
    (hS : 0 < S) (hSpan : WordTupleSpanTop
      (fun j ↦ data.blocks (data.representativeIndex j)) S) (hR : S + 1 ≤ R)
    (H : X → Matrix (Fin R → α) (Fin R → α) ℂ) (hH : Continuous H)
    (hParent : ∀ x, IsParentInteraction A R (Matrix.toEuclideanLin (H x)))
    {K : Set X} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ N : ℕ, R ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (chainTranslates R N (H x)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨γ, hγ, hGap⟩ := data.exists_parentChainInteraction_gap_of_wordTupleSpanTop
    hS hSpan hR
  exact exists_uniform_hamiltonian_chainTranslates_gap_of_compact_canonical_gap
    (fun _ ↦ A) continuous_const H hH hParent hK hγ (fun _ _ N hN ↦ hGap N hN)

/-- At range \(R\geq3D^5\), a compact continuous family of positive parent
interactions for a fixed canonical tensor of positive bond dimension \(D\)
has one uniform open-chain gap for all chain lengths \(N\geq R\): every eigenvalue of each
Hamiltonian is `0` or at least the gap.
Source: arXiv:1606.00608, lines 317--345; the positive comparison is
CPGSV21, arXiv:2011.12127, lines 2170--2172. -/
theorem
    _root_.MPTensor.IsCanonicalForm.exists_uniform_openInteraction_gap_of_compact_of_bounded_range
    [Nonempty α] [NeZero D] {X : Type*} [TopologicalSpace X]
    {A : MPTensor α (Fin D)} (hA : IsCanonicalForm A) {R : ℕ} (hR : 3 * D ^ 5 ≤ R)
    (H : X → Matrix (Fin R → α) (Fin R → α) ℂ) (hH : Continuous H)
    (hParent : ∀ x, IsParentInteraction A R (Matrix.toEuclideanLin (H x)))
    {K : Set X} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ N : ℕ, R ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (chainTranslates R N (H x)).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  let data := Classical.choice hA
  obtain ⟨S, hS, hBound, hSpan⟩ :=
    data.exists_positive_wordTupleSpanTop_succ_le_three_bondDim_pow_five
  exact data.exists_uniform_openInteraction_gap_of_compact
    hS hSpan (hBound.trans hR) H hH hParent hK

end Interaction

end MPSTensor
