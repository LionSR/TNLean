/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.Spectral.Gap.PositiveComparisonGap
import TNLean.MPS.ParentHamiltonian.Gap.CanonicalParentGap

/-!
# Uniform gaps of positive parent interactions

A positive parent interaction of a tensor is any positive local operator with the prescribed local
kernel. Every fixed positive parent interaction is comparable to the canonical parent projection by
positive constants independent of the chain length. Cyclic translation and summation preserve the
comparison and give equal periodic kernels, so the canonical gap transfers to the interaction. The
gap constant may depend on the tensor, the range, and the interaction, but not on the chain length.

On open chains the local kernel may be arbitrary: it suffices that the kernels of the open-chain
Hamiltonians eventually agree with the local spaces of a tensor whose canonical parent Hamiltonians
have uniform gaps. On one sufficiently long interval, a positive multiple of the canonical
excitation projection is below the given Hamiltonian; the comparison extends to longer chains with
the usual window multiplicity, and the finitely many shorter chains have their own gaps.

## Main statements

* `IsParentInteraction.exists_uniform_gap_of_canonical_gap`: the transfer on rings.
* `MPTensor.CanonicalFormData.exists_parentInteraction_gap_of_wordTupleSpanTop`,
  `MPTensor.IsCanonicalForm.exists_parentInteraction_gap_of_three_bondDim_pow_five_le`:
  the gap on rings for a canonical tensor.
* `exists_toEuclideanLin_hamiltonian_chainTranslates_gap_of_canonical_gaps_of_eventual_kernel`:
  the transfer on open chains.
* `exists_hamiltonian_chainTranslates_gap_of_eventual_kernel`: the gap on open chains for a sum of
  normal blocks.

## References

* CPGSV21, arXiv:2011.12127, Section IV.C, lines 1996--1999, 2114--2129 and 2170--2187.
* CPSV16, arXiv:1606.00608, lines 317--345.
* Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2, lines 933--947, condition C1, and Section 6,
  lines 2593--2675.

**Scope restriction (sufficient interaction range):** the statements for canonical tensors assume a
range \(R\ge S+1\), for a supplied length \(S\) at which the words of the normal representatives
span the product of the matrix algebras, or \(R\ge3D^5\). The gap theorem of arXiv:2011.12127,
lines 2183--2187, is stated without a range hypothesis and fails at some shorter ranges. Documented
in `docs/paper-gaps/cpgsv21_block_parent_interaction_range.tex` and
`docs/paper-gaps/cpgsv21_short_range_parent_gap.tex`.
-/

open MPTensor

section ParentInteractionGap

section

open scoped ComplexOrder MatrixOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A fixed positive parent interaction admits comparison constants uniform
over every ring: its Hamiltonian is bounded below and above by multiples of the Hamiltonian of
the canonical parent interaction. Source: CPGSV21, Section IV.C,
arXiv:2011.12127, lines 2170--2172. -/
theorem IsParentInteraction.exists_pos_periodic_comparison
    {D R : ℕ} {A : MPTensor α (Fin D)} {h : Matrix (Fin R → α) (Fin R → α) ℂ}
    (hh : IsParentInteraction A R (Matrix.toEuclideanLin h)) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (N : ℕ) [NeZero N],
      (κ : ℂ) • (parentRingInteraction A R N).hamiltonian ≤
          (ManyBody.Interaction.translationInvariant N h).hamiltonian ∧
        (ManyBody.Interaction.translationInvariant N h).hamiltonian ≤
          (C : ℂ) • (parentRingInteraction A R N).hamiltonian := by
  obtain ⟨κ, C, hκ, hC, hLower, hUpper⟩ :=
    hh.exists_pos_comparison_toEuclideanLin_toMatrix'_parentInteraction
  rw [← map_smul, Matrix.toEuclideanLin_le_toEuclideanLin_iff] at hLower hUpper
  refine ⟨κ, C, hκ, hC, fun N _ ↦ ⟨?_, ?_⟩⟩
  · rw [← ManyBody.Interaction.hamiltonian_translationInvariant_smul]
    exact ManyBody.Interaction.hamiltonian_translationInvariant_mono hLower
  · rw [← ManyBody.Interaction.hamiltonian_translationInvariant_smul]
    exact ManyBody.Interaction.hamiltonian_translationInvariant_mono hUpper

/-- A uniform gap of the canonical parent Hamiltonians transfers to any fixed positive parent
interaction: every eigenvalue other than zero of its Hamiltonian on a ring is at least a
constant that may depend on the interaction but not on the volume.
Source: CPGSV21, Section IV.C, lines 2170--2172 and 2183--2187. -/
theorem IsParentInteraction.exists_uniform_gap_of_canonical_gap
    {D R : ℕ} {A : MPTensor α (Fin D)} {h : Matrix (Fin R → α) (Fin R → α) ℂ}
    (hh : IsParentInteraction A R (Matrix.toEuclideanLin h)) {γ : ℝ} (hγ : 0 < γ)
    (hGap : ∀ (N : ℕ) [NeZero N], ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentRingInteraction A R N).hamiltonian) μ →
        μ = 0 ∨ (γ : ℂ) ≤ μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (N : ℕ) [NeZero N], ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant N h).hamiltonian) μ →
        μ = 0 ∨ (δ : ℂ) ≤ μ := by
  obtain ⟨κ, C, hκ, hC, hComp⟩ := hh.exists_pos_periodic_comparison
  exact ⟨κ * γ, mul_pos hκ hγ, fun N _ ↦
    ManyBody.forall_hasEigenvalue_of_smul_le_of_le_smul
      (posSemidef_hamiltonian_parentRingInteraction A R N)
      (ManyBody.Interaction.posSemidef_hamiltonian_translationInvariant
        (Matrix.isPositive_toEuclideanLin_iff.mp hh.isPositive))
      hκ hC (hComp N).1 (hComp N).2 (hGap N)⟩

/-- Every fixed positive parent interaction of a canonical tensor, of range at least the supplied
simultaneous injectivity length plus one, has a uniform gap on rings.
Source: CPGSV21, Section IV.C, lines 2114--2129 and 2170--2187. -/
theorem _root_.MPTensor.CanonicalFormData.exists_parentInteraction_gap_of_wordTupleSpanTop
    {D : ℕ} [Nonempty α] {A : MPTensor α (Fin D)}
    (data : CanonicalFormData A) {S R : ℕ} (hS : 0 < S)
    (hSpan : WordTupleSpanTop
      (fun j ↦ data.blocks (data.representativeIndex j)) S)
    (hR : S + 1 ≤ R)
    {h : Matrix (Fin R → α) (Fin R → α) ℂ}
    (hh : IsParentInteraction A R (Matrix.toEuclideanLin h)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant N h).hamiltonian) μ →
        μ = 0 ∨ (γ : ℂ) ≤ μ :=
  have ⟨_, hγ, hGap⟩ := data.exists_parentRingInteraction_gap_of_wordTupleSpanTop hS hSpan hR
  hh.exists_uniform_gap_of_canonical_gap hγ hGap

/-- Every fixed positive parent interaction of a canonical tensor at range \(R\geq 3D^5\) has a
uniform gap on rings. Source: arXiv:1606.00608, lines 317--345, and arXiv:2011.12127,
Section IV.C, lines 2170--2187. -/
theorem _root_.MPTensor.IsCanonicalForm.exists_parentInteraction_gap_of_three_bondDim_pow_five_le
    {D : ℕ} [Nonempty α] [NeZero D] {A : MPTensor α (Fin D)} (hA : IsCanonicalForm A) {R : ℕ}
    (hR : 3 * D ^ 5 ≤ R) {h : Matrix (Fin R → α) (Fin R → α) ℂ}
    (hh : IsParentInteraction A R (Matrix.toEuclideanLin h)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (ManyBody.Interaction.translationInvariant N h).hamiltonian) μ →
        μ = 0 ∨ (γ : ℂ) ≤ μ :=
  have ⟨_, hγ, hGap⟩ := hA.exists_parentRingInteraction_gap_of_three_bondDim_pow_five_le hR
  hh.exists_uniform_gap_of_canonical_gap hγ hGap

end MPSTensor

end

end ParentInteractionGap

section OpenInteractionRangeComparison

open Filter
open scoped Topology ComplexOrder
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

section Interaction

open ManyBody.Interaction (chainTranslates posSemidef_hamiltonian_chainTranslates)

/-- Uniform canonical gaps at all sufficiently large ranges transfer to the open-chain translates
of any positive semidefinite local matrix whose open kernels eventually equal the same MPS
boundary spaces. The gaps are stated above the kernels: every eigenvalue is `0` or at least the
gap. The conclusion holds at every volume above the actual kernel; neither a local
parent-kernel identity nor an injectivity hypothesis is required. Source: Nachtergaele,
arXiv:cond-mat/9410110, Theorem 1.2, lines 933--947, condition C1, lines 1030--1041, and
Section 6, lines 2593--2675. This is a generic finite-window criterion; canonical gaps are
explicit inputs. -/
theorem exists_toEuclideanLin_hamiltonian_chainTranslates_gap_of_canonical_gaps_of_eventual_kernel
    (A : MPTensor α (Fin D)) {R₀ : ℕ}
    (hCanonical : ∀ W, R₀ ≤ W →
      (∀ N, W ≤ N → LinearMap.ker (Matrix.toEuclideanLin
        (parentChainInteraction A W N).hamiltonian) = ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ N, W ≤ N → ∀ μ : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (parentChainInteraction A W N).hamiltonian) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ)
    {R : ℕ} (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hh : h.PosSemidef)
    (hKernel : ∀ᶠ N : ℕ in atTop,
      LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
        ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ N, ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) μ → μ = 0 ∨ (γ : ℂ) ≤ μ := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hKernel
  let W := max R (max N₀ R₀)
  have hBounds : R ≤ W ∧ N₀ ≤ W ∧ R₀ ≤ W := by omega
  obtain ⟨hCanonicalKernel, δ, hδ, hCanonicalGap⟩ := hCanonical W hBounds.2.2
  obtain ⟨κ, hκ, hLocal⟩ :=
    LinearMap.IsPositive.exists_pos_smul_orthogonal_ker_projection_le
      (Matrix.isPositive_toEuclideanLin_iff.mpr (posSemidef_hamiltonian_chainTranslates hh W))
  rw [hN₀ W hBounds.2.1, ← toEuclideanLin_toMatrix'_parentInteraction, ← map_smul,
    Matrix.toEuclideanLin_le_toEuclideanLin_iff] at hLocal
  refine Nat.exists_pos_forall_of_eventually
    (P := fun N γ => ∀ μ : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) μ → μ = 0 ∨ (γ : ℂ) ≤ μ)
    (fun N γ η hle hgap => ManyBody.forall_hasEigenvalue_mono hle hgap)
    (fun N => ManyBody.exists_pos_forall_hasEigenvalue
      (posSemidef_hamiltonian_chainTranslates hh N))
    (M := W) (δ := κ * δ / (W - R + 1 : ℕ))
    (div_pos (mul_pos hκ hδ) (Nat.cast_pos.mpr (by omega))) ?_
  intro N hN
  exact toEuclideanLin_hamiltonian_chainTranslates_gap_of_long_gap_at_length
    A h hh hBounds.1 hκ hLocal
    (hN₀ N (hBounds.2.1.trans hN)) (hCanonicalKernel N hN) (hCanonicalGap N hN)

end Interaction

end MPSTensor

end OpenInteractionRangeComparison

section EventualKernelOpenGap

open scoped Topology ComplexOrder MatrixOrder
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {b : ℕ} {D : Fin b → ℕ} [Nonempty α]
    [∀ j, NeZero (D j)]

/-- For a sum of normal blocks, no two of them related by a gauge and a scalar, the eventual
open-chain kernel identity suffices for a uniform gap at all finite lengths: every eigenvalue of the
Hamiltonian of the open-chain translates is `0` or at least the gap. No condition is imposed on the
local kernel or on the range. Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2, lines
933--947; this is its finite-chain conclusion.

**Scope restriction (sums of normal blocks):** The source also permits more general periodic GVBS
presentations. This gap result concerns the given family of normal tensors; the eventual kernel
hypothesis on the interaction has its source scope within that family. See
`docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex`. -/
theorem exists_hamiltonian_chainTranslates_gap_of_eventual_kernel
    (μ : Fin b → ℂ) (A : (j : Fin b) → MPTensor α (Fin (D j)))
    (hμ : ∀ j, μ j ≠ 0) (hNormal : ∀ j, Kraus.IsNormal (A j))
    (hDistinct : BlocksNotGaugePhaseEquiv A) {R : ℕ}
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hh : h.PosSemidef)
    (hker : ∀ᶠ N : ℕ in Filter.atTop,
      LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
        ((groundSpace (toTensorFromBlocks (μ := μ) A) N).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, ∀ ν : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) ν → ν = 0 ∨ (γ : ℂ) ≤ ν := by
  obtain ⟨S, hS, hSpan⟩ :=
    exists_positive_wordTupleSpanTop_of_isNormal hNormal (fun j ↦ NeZero.pos _) hDistinct
  exact exists_toEuclideanLin_hamiltonian_chainTranslates_gap_of_canonical_gaps_of_eventual_kernel
    _ (R₀ := S + 1) (fun W hW ↦
      ⟨fun N hN ↦ ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_of_wordTupleSpanTop
          μ A hμ hS hSpan hW hN,
        exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
          μ A hμ hS hSpan hW⟩) h hh hker

end MPSTensor

end EventualKernelOpenGap
