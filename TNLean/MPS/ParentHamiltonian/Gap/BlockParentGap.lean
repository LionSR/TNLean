/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.Tensor.DirectSum.BlockAssembly
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.FiniteRangeKnabeGap
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.OpenRangeComparison
import TNLean.MPS.ParentHamiltonian.Gap.PrescribedOpenGap
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.Spectral.Gap.EigenvalueGap

/-!
# Uniform gaps of the parent Hamiltonians of a block sum

Let `A_1, …, A_r` be tensors whose tuples of words of some length `S ≥ 1` span the product of
the matrix algebras, and let `A = ⨁_j μ_j A_j` with nonzero coefficients. For every interaction
range `R ≥ S + 1` the parent Hamiltonians of `A` have a positive gap that does not depend on the
length of the chain, both on open chains and on rings.

At a sufficiently large even range `2p` the open-chain gap is at least `1/2`, by Nachtergaele's
martingale estimate. The range-`R` Hamiltonian on `2p` sites dominates a multiple of the parent
projection on `2p` sites, because both have the same kernel; summing over the windows gives the
gap at range `R` on all long chains, and the finitely many short chains have their own gaps. The
finite-range Knabe inequality passes from open chains to rings.

A family of normal tensors, no two of them related by a gauge and a scalar, has such a length `S`,
with explicit bounds; hence the corollaries for normal and for block-injective tensors.

## Main statements

* `exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop`,
  `exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop`: the gaps
  on open chains and on rings.
* `exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_isNBlkInjective`,
  `exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_isNormal`: rings, for blocks
  injective at length `L₀`, and for normal blocks at a range bounded in terms of the bond
  dimensions.
* `exists_hamiltonian_parentChainInteraction_gap_of_isNBlkInjective`: one tensor on open chains.

## References

* Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2, Theorem 2.1(ii) and Section 6.
* Cirac, Pérez-García, Schuch, Verstraete, arXiv:2011.12127, Section IV.C, lines 2114--2129 and
  2183--2187.
* Pérez-García, Verstraete, Wolf, Cirac, arXiv:quant-ph/0608197, Theorem 12 (`2blocks.2`),
  lines 1424--1458.

**Scope restriction (sufficient interaction range):** the gap theorem of arXiv:2011.12127, lines
2183--2187, is stated for all parent Hamiltonians without a range hypothesis, whereas the results
here assume `R ≥ S + 1`, the range of the intersection argument. The unrestricted assertion fails
at some shorter ranges. Documented in
`docs/paper-gaps/cpgsv21_block_parent_interaction_range.tex` and
`docs/paper-gaps/cpgsv21_short_range_parent_gap.tex`.
-/

@[expose] public section

open MPTensor Filter

open scoped ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {r : ℕ} {dim : Fin r → ℕ}
  [∀ j, NeZero (dim j)]

/-- **Uniform gap on open chains.** If the tuples of words of length `S ≥ 1` span the product of the
matrix algebras, the parent Hamiltonians of the block sum with range `R ≥ S + 1` have a positive
gap uniform over all open chains of length `N ≥ R`: every eigenvalue is `0` or at least the gap.

Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2 and Section 6; arXiv:2011.12127,
Section IV.C, lines 2114--2129. -/
theorem exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S R : ℕ} (hS : 0 < S)
    (hSpan : WordTupleSpanTop A S) (hR : S + 1 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, R ≤ N → ∀ z : ℂ, Module.End.HasEigenvalue (Matrix.toEuclideanLin
      (parentChainInteraction (toTensorFromBlocks (μ := μ) A) R N).hamiltonian) z →
        z = 0 ∨ (δ : ℂ) ≤ z := by
  let T := toTensorFromBlocks (μ := μ) A
  have hKernel : ∀ L N : ℕ, S + 1 ≤ L → L ≤ N →
      LinearMap.ker (Matrix.toEuclideanLin (parentChainInteraction T L N).hamiltonian) =
        (groundSpace T N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap :=
    fun L N ↦ ker_hamiltonian_parentChainInteraction_toTensorFromBlocks_eq_of_wordTupleSpanTop
      μ A hμ hS hSpan
  obtain ⟨p, hRp, hLong⟩ := ((eventually_ge_atTop R).and
    (eventually_toTensorFromBlocks_hamiltonian_parentChainInteraction_gap_ge_one_sub_of_isNormal
      μ A hμ (fun j ↦ ⟨S, hS, isNBlkInjective_of_wordTupleSpanTop A hSpan j⟩)
      (hSpan.blocksNotGaugePhaseEquiv fun _ ↦ NeZero.pos _) (η := 1 / 2) (by norm_num)
        (by norm_num))).exists
  obtain ⟨κ, C, hκ, -, hLocal, -⟩ :=
    exists_pos_toMatrix'_parentInteraction_hamiltonian_parentChainInteraction_comparison
      T (hKernel R (2 * p) hR (by omega))
  obtain ⟨δ, hδ, hGap⟩ := Nat.exists_pos_forall_of_eventually
    (P := fun N δ ↦ ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction T R N).hamiltonian) z →
        z = 0 ∨ (δ : ℂ) ≤ z)
    (fun N γ η hle hgap ↦ ManyBody.forall_hasEigenvalue_mono hle hgap)
    (fun N ↦ ManyBody.exists_pos_forall_hasEigenvalue
      (posSemidef_hamiltonian_parentChainInteraction T R N))
    (div_pos (mul_pos hκ (by norm_num : (0 : ℝ) < 1 - 1 / 2))
      (Nat.cast_pos.mpr (Nat.succ_pos (2 * p - R))))
    (fun N hN ↦ toEuclideanLin_hamiltonian_chainTranslates_gap_of_long_gap_at_length T _
      (posSemidef_toMatrix'_parentInteraction T R) (by omega) hκ hLocal
      (hKernel R N hR (by omega)) (hKernel (2 * p) N (by omega) hN) (hLong N hN))
  exact ⟨δ, hδ, fun N _ ↦ hGap N⟩

/-- **Uniform gap on rings.** If the tuples of words of length `S ≥ 1` span the product of the
matrix algebras, the parent Hamiltonians of the block sum with range `R ≥ S + 1` have a positive
gap uniform over all rings.

Source: arXiv:2011.12127, Section IV.C, lines 2114--2129 and 2183--2187. -/
theorem exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) {S R : ℕ} (hS : 0 < S)
    (hSpan : WordTupleSpanTop A S) (hR : S + 1 ≤ R) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin
        (parentRingInteraction (toTensorFromBlocks (μ := μ) A) R N).hamiltonian) z →
        z = 0 ∨ (γ : ℂ) ≤ z :=
  exists_parentRingInteraction_gap_of_parentChainInteraction_gap _ (by omega)
    (exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
      μ A hμ hS hSpan hR)

/-- **Block-injective tensors.** For tensors injective at length `L₀`, no two of them related by a
gauge and a scalar, the parent Hamiltonians of the block sum have a uniform gap on rings at every
range `R > max(L₀, 3(r-1)(L₀+1))`.

The range is that of quant-ph/0608197, Theorem 12 (`2blocks.2`), lines 1424--1458; the maximum also
covers a single block. The gap is that of arXiv:2011.12127, Section IV.C, lines 2183--2187. -/
theorem exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_isNBlkInjective
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (hDistinct : BlocksNotGaugePhaseEquiv A)
    {L₀ R : ℕ} (hL₀ : 0 < L₀) (hBlk : ∀ j, Kraus.IsNBlkInjective (A j) L₀)
    (hR : max L₀ (3 * (r - 1) * (L₀ + 1)) + 1 ≤ R) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin
        (parentRingInteraction (toTensorFromBlocks (μ := μ) A) R N).hamiltonian) z →
        z = 0 ∨ (γ : ℂ) ≤ z :=
  exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop μ A hμ
    (lt_max_of_lt_left hL₀)
    (wordTupleSpanTop_of_ge_of_isNBlkInjective A hL₀ hBlk hDistinct le_rfl) hR

/-- **Normal tensors.** For normal tensors of total bond dimension at most `K ≥ 1`, no two of them
related by a gauge and a scalar, the parent Hamiltonians of the block sum have a uniform gap on
rings at every range `R ≥ 3K⁵`.

Source: arXiv:2011.12127, Section IV.C, lines 2183--2187, with the injectivity length of
arXiv:1606.00608, lines 317--345. -/
theorem exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_isNormal
    (μ : Fin r → ℂ) (A : (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ j, μ j ≠ 0) (hNormal : ∀ j, Kraus.IsNormal (A j))
    (hDistinct : BlocksNotGaugePhaseEquiv A) {K R : ℕ} (hK : 0 < K) (hdim : ∑ j, dim j ≤ K)
    (hR : 3 * K ^ 5 ≤ R) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (N : ℕ) [NeZero N], ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin
        (parentRingInteraction (toTensorFromBlocks (μ := μ) A) R N).hamiltonian) z →
        z = 0 ∨ (γ : ℂ) ≤ z := by
  obtain ⟨S, hS, hSK, hSpan⟩ := exists_wordTupleSpanTop_succ_le_three_mul_pow_five A hNormal
    (fun j ↦ NeZero.pos _) hDistinct hK hdim
  exact exists_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
    μ A hμ hS hSpan (hSK.trans hR)

omit [Nonempty α] in
/-- **One tensor.** If the words of length `S ≥ 1` span the full matrix algebra, the parent
Hamiltonians with range `R ≥ S + 1` have a positive gap uniform over all open chains of length
`N ≥ R`. For an injective tensor this is the nearest-neighbour Hamiltonian. -/
theorem exists_hamiltonian_parentChainInteraction_gap_of_isNBlkInjective {D : ℕ} [NeZero D]
    {A : MPTensor α (Fin D)} {S R : ℕ} (hS : 0 < S) (hA : Kraus.IsNBlkInjective A S)
    (hR : S + 1 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, R ≤ N → ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) z →
        z = 0 ∨ (δ : ℂ) ≤ z := by
  have : Nonempty α := by
    by_contra hα
    have : IsEmpty (Fin S → α) := ⟨fun w ↦ hα ⟨w ⟨0, hS⟩⟩⟩
    have h := hA.span_eq_top
    rw [Set.range_eq_empty, Submodule.span_empty] at h
    exact bot_ne_top h
  have hGS : groundSpace (toTensorFromBlocks (fun _ : Fin 1 ↦ (1 : ℂ)) fun _ ↦ A) R =
      groundSpace A R := by
    rw [groundSpace_toTensorFromBlocks_eq_iSup _ _ fun _ ↦ one_ne_zero, iSup_unique]
  simpa only [parentChainInteraction, parentInteraction, hGS] using
    exists_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
      (fun _ ↦ 1) (fun _ : Fin 1 ↦ A) (fun _ ↦ one_ne_zero) hS
      (wordTupleSpanTop_const_of_isNBlkInjective hA) hR

omit [Nonempty α] in
/-- An injective tensor has a nearest-neighbour open window whose gap above the kernel satisfies
the strict Knabe inequality `1 < m γ`. -/
theorem exists_strict_window_of_isInjective {D : ℕ} [NeZero D] {A : MPTensor α (Fin D)}
    (hA : Kraus.IsInjective A) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ γ : ℝ, 1 < (m : ℝ) * γ ∧ ∀ z : ℂ, Module.End.HasEigenvalue
      (Matrix.toEuclideanLin (parentChainInteraction A 2 (m + 1)).hamiltonian) z →
        z = 0 ∨ (γ : ℂ) ≤ z := by
  obtain ⟨m, hm, γ, _, hnum, hGap⟩ := exists_strict_window_of_parentChainInteraction_gap A
    one_le_two (exists_hamiltonian_parentChainInteraction_gap_of_isNBlkInjective one_pos
      (Kraus.isNBlkInjective_one_of_isInjective hA) le_rfl)
  exact ⟨m, hm, γ, by norm_num at hnum; exact hnum, hGap⟩

end MPSTensor
