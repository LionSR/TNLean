/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Tensor.Gauge.WordTupleGauge
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import TNLean.Algebra.HasGapAboveKernel
import TNLean.MPS.ParentHamiltonian.Continuity.BlockPeriodicGroundSpaceContinuity
import TNLean.MPS.ParentHamiltonian.Continuity.CompactOpenParentGap
import TNLean.MPS.CanonicalForm.BlockSeparation.DirectSum
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.FiniteRangeKnabeGap
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace
import TNLean.MPS.ParentHamiltonian.Continuity.PeriodicShortGapContinuity
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.Spectral.Gap.EigenvalueGap

/-!
# Compact uniform gaps for several simultaneously injective blocks

At a fixed simultaneous injectivity length, the open chains of a compact
parameter set have a common positive gap. One finite-range Knabe window then
gives a common positive gap for all sufficiently long rings. Continuity of the
periodic block span treats the finitely many remaining lengths, giving a gap for
every ring containing the interaction.
A dimension bound supplies a common simultaneous injectivity length for
pairwise inequivalent normal blocks, and one block gives the two-site
interaction of a family of one-site injective tensors. The nonzero block weights do not enter
the local ground spaces and need not vary continuously.

This gives the compactness step of arXiv:1010.3732, Appendix A, through
finite-range Knabe windows. It applies to the source's two-site interaction
when the simultaneous injectivity length is one, as after the initial
blocking of the isometric deformation path.

**Scope restriction (common spanning length or sufficient range):**
arXiv:1010.3732, Appendix A, lines 2475--2580, treats a path of normal forms
with several blocks through Nachtergaele's estimate. The results here assume
one simultaneous spanning length \(S>0\) for the whole family and range
\(R\geq S+1\), or pairwise inequivalent normal blocks and range
\(R\geq3\max(\sum_jD_j,1)^5\). The source path satisfies the first
hypothesis with \(S=1\) after its initial blocking, which is proved in
`IsometricDeformation`; documented in
`docs/paper-gaps/spc11_uniform_gap_injective_scope.tex`.
-/

@[expose] public section

open MPTensor

open scoped Topology ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ} {dim : Fin r → ℕ}
    [∀ j, NeZero (dim j)]

/-- A compact continuous family of simultaneously injective block tensors has
one positive periodic parent-Hamiltonian gap at every sufficiently large
chain length. No finite-window gap or normalization is assumed.
Source: arXiv:1010.3732, Appendix A, lines 2475--2580. -/
theorem exists_uniform_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_compact
    {X : Type*} [TopologicalSpace X]
    (μ : X → Fin r → ℂ) (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ x j, μ x j ≠ 0) (hA : ∀ j, Continuous fun x => A x j)
    {S R : ℕ} (hS : 0 < S) (hSpan : ∀ x, WordTupleSpanTop (A x) S)
    (hR : S + 1 ≤ R) {K : Set X} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ x ∈ K, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      HasGapAboveKernel
        (parentRingInteraction (toTensorFromBlocks (μ := μ x) (A x)) R N).hamiltonian δ := by
  obtain ⟨γ, hγ, hOpen⟩ :=
    exists_uniform_hamiltonian_parentChainInteraction_toTensorFromBlocks_gap_of_compact_all_lengths
      μ A hμ hA hS hSpan hR hK
  obtain ⟨n, hn⟩ := exists_nat_gt (((R : ℝ) - 1) ^ 2 / γ)
  let m := max n R
  have hmR : R ≤ m := le_max_right n R
  have hnum : ((R : ℝ) - 1) ^ 2 < (m : ℝ) * γ := ((div_lt_iff₀ hγ).mp hn).trans_le
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left n R)) hγ.le)
  have hden : 0 < (m : ℝ) - R + 1 := by
    have : (R : ℝ) ≤ m := Nat.cast_le.mpr hmR
    linarith
  exact ⟨_, div_pos (sub_pos.mpr hnum) hden, 2 * m, fun x hx N _ hN ↦
    (hamiltonian_parentRingInteraction_gap_of_hamiltonian_parentChainInteraction_gap
      _ (by omega) hmR hnum (hOpen x hx _ (by omega))).2 N hN⟩

/-- A compact continuous family of simultaneously injective block tensors has
one positive periodic gap valid for every ring containing the parent interaction.
No finite-window gap or normalization is assumed.
Source: arXiv:1010.3732, Appendix A, lines 2475--2580. -/
theorem exists_uniform_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_all_lengths
    {X : Type*} [TopologicalSpace X]
    (μ : X → Fin r → ℂ) (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ x j, μ x j ≠ 0) (hA : ∀ j, Continuous fun x => A x j)
    {S R : ℕ} (hS : 0 < S) (hSpan : ∀ x, WordTupleSpanTop (A x) S)
    (hR : S + 1 ≤ R) {K : Set X} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ (N : ℕ) (hN : R ≤ N), haveI : NeZero N := ⟨by omega⟩;
      HasGapAboveKernel
        (parentRingInteraction (toTensorFromBlocks (μ := μ x) (A x)) R N).hamiltonian δ := by
  obtain ⟨δ₀, hδ₀, N₀, hlong⟩ :=
    exists_uniform_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_compact
      μ A hμ hA hS hSpan hR hK
  obtain ⟨δ, hδ, hgap⟩ := Nat.exists_pos_forall_of_eventually
    (P := fun N δ => ∀ hN : R ≤ N, ∀ x ∈ K, haveI : NeZero N := ⟨by omega⟩;
      HasGapAboveKernel
        (parentRingInteraction (toTensorFromBlocks (μ := μ x) (A x)) R N).hamiltonian δ)
    (fun N γ δ hle h hN x hx => ManyBody.forall_hasEigenvalue_mono hle (h hN x hx))
    (fun N => by
      by_cases hN : R ≤ N
      · have : NeZero N := ⟨by omega⟩
        exact
        (exists_uniform_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_of_wordTupleSpanTop
          μ A hμ hA hS hSpan hK hR hN).imp fun δ h ↦ ⟨h.1, fun _ ↦ h.2⟩
      · exact ⟨1, one_pos, fun h => (hN h).elim⟩)
    hδ₀ (fun N hN hN' x hx =>
      haveI : NeZero N := ⟨by omega⟩
      hlong x hx N hN)
  exact ⟨δ, hδ, fun x hx N hN => hgap N hN x hx⟩

omit [∀ j, NeZero (dim j)] in
/-- A compact continuous family of pairwise inequivalent normal blocks has a
positive periodic gap uniform in the parameter and every ring containing
an interaction of range at least \(3\max(\sum_jD_j,1)^5\).
A common simultaneous injectivity length is derived from the dimensions.
Source: arXiv:1010.3732, Appendix A, and arXiv:1606.00608, lines 317--345. -/
theorem exists_uniform_block_hamiltonian_parentRingInteraction_gap_of_compact_isNormalTensor
    {X : Type*} [TopologicalSpace X]
    (μ : X → Fin r → ℂ) (A : X → (j : Fin r) → MPTensor α (Fin (dim j)))
    (hμ : ∀ x j, μ x j ≠ 0) (hA : ∀ j, Continuous fun x => A x j)
    (hNormal : ∀ x j, IsNormalTensor (A x j))
    (hDistinct : ∀ x, BlocksNotGaugePhaseEquiv (A x)) {R : ℕ}
    (hR : 3 * (max (∑ j, dim j) 1) ^ 5 ≤ R) {K : Set X} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ (N : ℕ) (hN : R ≤ N),
      haveI : NeZero N := NeZero.of_gt (lt_of_lt_of_le
        (by positivity : 0 < 3 * (max (∑ j, dim j) 1) ^ 5) (hR.trans hN));
      HasGapAboveKernel
        (parentRingInteraction (toTensorFromBlocks (μ := μ x) (A x)) R N).hamiltonian δ := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  · let := hX
    exact ⟨1, one_pos, fun x => isEmptyElim x⟩
  let : ∀ j, NeZero (dim j) :=
    fun j => ⟨(hNormal (Classical.choice hX) j).bondDim_ne_zero⟩
  let cap := max (∑ j, dim j) 1
  have hCap : 0 < cap := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let S := 3 * cap ^ 5 - 1
  have hPow : 0 < cap ^ 5 := Nat.pow_pos hCap
  have hS : 0 < S := by dsimp only [S]; omega
  have hRcap : 3 * cap ^ 5 ≤ R := hR
  have hSpan (x : X) : WordTupleSpanTop (A x) S := by
    obtain ⟨L, hL, hBound, hSpanL⟩ := exists_wordTupleSpanTop_succ_le_three_mul_pow_five (A x)
      (fun j ↦ (hNormal x j).isNormal) (fun j ↦ NeZero.pos _) (hDistinct x) hCap (le_max_left _ _)
    exact wordTupleSpanTop_of_ge (A x) hL hSpanL (by dsimp only [S]; omega)
  exact exists_uniform_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_all_lengths
    μ A hμ hA hS hSpan (by dsimp only [S]; omega) hK

/-- A compact continuous family of one-site injective tensors has one positive gap valid on every
ring of at least two sites: the Hamiltonian of the two-site parent interaction is gapped above its
zero ground energy. Source: arXiv:1010.3732, Appendix A. -/
theorem exists_uniform_hamiltonian_parentRingInteraction_gap_of_compact_isInjective_all_lengths
    {X : Type*} [TopologicalSpace X] {D : ℕ} [NeZero D]
    (A : X → MPTensor α (Fin D)) (hA : Continuous A)
    (hInj : ∀ x, Kraus.IsInjective (A x)) {K : Set X} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      ManyBody.IsGapped (parentRingInteraction (A x) 2 N).hamiltonian 0 δ := by
  rcases isEmpty_or_nonempty α with hα | hα
  · refine ⟨1, one_pos, fun x _ ↦ absurd (hInj x).span_eq_top ?_⟩
    rw [Set.range_eq_empty, Submodule.span_empty]
    exact bot_ne_top
  obtain ⟨δ, hδ, hGap⟩ :=
    exists_uniform_hamiltonian_parentRingInteraction_toTensorFromBlocks_gap_all_lengths
      (fun _ _ ↦ 1) (fun x (_ : Fin 1) ↦ A x) (fun _ _ ↦ one_ne_zero) (fun _ ↦ hA) one_pos
      (fun x ↦ wordTupleSpanTop_const_of_isNBlkInjective
        (Kraus.isNBlkInjective_one_of_isInjective (hInj x))) le_rfl hK
  refine ⟨δ, hδ, fun x hx N hN ↦ ?_⟩
  have : NeZero N := ⟨by omega⟩
  have hGS : groundSpace (toTensorFromBlocks (fun _ : Fin 1 ↦ (1 : ℂ)) fun _ ↦ A x) 2 =
      groundSpace (A x) 2 := by
    rw [groundSpace_toTensorFromBlocks_eq_iSup _ _ fun _ ↦ one_ne_zero, iSup_unique]
  exact ManyBody.isGapped_zero_iff.mpr
    ⟨groundSpace_hamiltonian_parentRingInteraction_two_ne_bot (A x) (hInj x) hN, by
      simpa only [parentRingInteraction, parentInteraction, hGS] using hGap x hx N hN⟩

end MPSTensor
