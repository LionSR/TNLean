/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Algebra.Combinatorics.FinSum
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.CyclicWindowOpenHamiltonian
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.FixedAmbient
import QICLean.Spectral.Gap.EigenvalueGap
import QICLean.Spectral.Gap.IsometricCompressionGap
import QICLean.Spectral.Gap.WeightedPositiveKernel

/-!
# Zero padding of open-chain interactions into a cyclic family

The local terms of an open \(N\)-site chain can be indexed by a cyclic group
\(\mathbb Z/P\mathbb Z\), with \(P\ge N\), by setting every term beyond
the last nonwrapping start equal to zero. Their sum remains the original open
Hamiltonian. The padded terms are symmetric projections and commute at every
oriented cyclic separation of at least the interaction range.

This construction permits the cyclic finite-range Knabe inequality to be
applied to open chains. The resulting open-chain criterion is a consequence
of the finite-range coefficient derivation documented in
`docs/paper-gaps/knabe88_finite_range_coefficient.tex`; it is not the
nearest-neighbor periodic statement printed in Knabe (1988).
-/

open scoped BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The open parent interactions with starting position `k`, summed in the
original physical space. This sum is zero at a padded position. It is the
open-chain input of the finite-range Knabe comparison documented in
`docs/paper-gaps/knabe88_finite_range_coefficient.tex`. -/
noncomputable abbrev zeroPaddedOpenParentTerm
    (A : MPTensor α (Fin D)) (R N k : ℕ) :
    Matrix (Fin N → α) (Fin N → α) ℂ :=
  ((parentChainInteraction A R N).restrict fun i ↦ i.val = k).hamiltonian

/-- The Hamiltonian of the windows of the open chain that start at one position is the term of
that window, and vanishes when no window starts there. -/
theorem hamiltonian_restrict_parentChainInteraction_val_eq (A : MPTensor α (Fin D)) (R N k : ℕ) :
    ((parentChainInteraction A R N).restrict fun i ↦ i.val = k).hamiltonian =
      if h : k < N + 1 - R then (parentChainInteraction A R N).term ⟨k, h⟩ else 0 := by
  rw [ManyBody.Interaction.hamiltonian]
  split_ifs with h
  · refine (Finset.sum_eq_single_of_mem _ (Finset.mem_univ ⟨k, h⟩) fun i _ hi ↦ ?_).trans ?_
    · exact ManyBody.Interaction.restrict_term_of_neg fun hv ↦ hi (Fin.ext hv)
    · exact ManyBody.Interaction.restrict_term_of_pos rfl
  · exact Finset.sum_eq_zero fun i _ ↦
      ManyBody.Interaction.restrict_term_of_neg fun hv ↦ h (hv ▸ i.isLt)

/-- Every member of the zero-padded cyclic family of an open chain, the Hamiltonian of the
windows starting at one position, is an orthogonal projection, including the zero members. -/
theorem isStarProjection_hamiltonian_restrict_parentChainInteraction_val_eq
    (A : MPTensor α (Fin D)) (R N k : ℕ) :
    IsStarProjection ((parentChainInteraction A R N).restrict fun i ↦ i.val = k).hamiltonian := by
  rw [hamiltonian_restrict_parentChainInteraction_val_eq]
  split_ifs
  · exact isStarProjection_parentChainInteraction_term A R N _
  · exact .zero _

/-- The members of the zero-padded cyclic family of an open chain commute at every oriented
cyclic separation between \(R\) and \(P-R\), as required by the cyclic Knabe inequality. -/
theorem commute_hamiltonian_restrict_parentChainInteraction_of_oriented_separation
    {N P R e : ℕ} [NeZero P] (A : MPTensor α (Fin D))
    (hR : 0 < R) (heR : R ≤ e) (heP : e + R ≤ P) (s : ZMod P) :
    Commute ((parentChainInteraction A R N).restrict fun i ↦ i.val = s.val).hamiltonian
      ((parentChainInteraction A R N).restrict fun i ↦
        i.val = (s + (e : ZMod P)).val).hamiltonian := by
  have he : e < P := by omega
  have hval : (e : ZMod P).val = e := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt he]
  have hsep : s.val + R ≤ (s + (e : ZMod P)).val ∨
      (s + (e : ZMod P)).val + R ≤ s.val := by
    by_cases hwrap : s.val + e < P
    · left
      rw [ZMod.val_add, hval, Nat.mod_eq_of_lt hwrap]
      omega
    · right
      have h := ZMod.val_add_val_of_le (a := s) (b := (e : ZMod P)) (by omega)
      rw [hval] at h
      omega
  refine ManyBody.Interaction.commute_hamiltonian_restrict _ _ fun i j hi hj ↦ ?_
  rcases hsep with hsep | hsep
  · exact commute_parentChainInteraction_term_of_add_le A (by omega)
  · exact (commute_parentChainInteraction_term_of_add_le A (by omega)).symm

/-- If the cyclic period is at least the physical volume, summing the zero-padded cyclic family
gives the Hamiltonian of the parent interaction on the open chain. -/
theorem sum_hamiltonian_restrict_parentChainInteraction_val_eq
    {N P R : ℕ} [NeZero P] (A : MPTensor α (Fin D)) (hR : 0 < R) (hNP : N ≤ P) :
    ∑ s : ZMod P, ((parentChainInteraction A R N).restrict fun i ↦ i.val = s.val).hamiltonian =
      (parentChainInteraction A R N).hamiltonian := by
  rw [ManyBody.Interaction.sum_hamiltonian_restrict_eq_hamiltonian_restrict Finset.univ _
    (fun _ ↦ True) (fun i ↦ (i.val : ZMod P)) (fun _ _ ↦ Finset.mem_univ _) fun i n _ ↦ ?_]
  · exact Finset.sum_congr rfl fun i _ ↦ ManyBody.Interaction.restrict_term_of_pos trivial
  · have hi : i.val < P := by have := i.isLt; omega
    refine ⟨fun h ↦ ⟨trivial, ?_⟩, fun h ↦ ?_⟩
    · rw [h, ZMod.natCast_zmod_val]
    · rw [h.2, ZMod.val_natCast, Nat.mod_eq_of_lt hi]

end MPSTensor

/-! ### Norm-gap comparisons for parent Hamiltonians -/

section NormGapTransfer

open scoped ComplexOrder InnerProductSpace

namespace ManyBody

/-- The gap comparison for the positively weighted blocked sum in
Rozmán–Molnár–Schuch, arXiv:2607.19078v1, Lemma `block-obc`, lines 795–811. -/
theorem norm_gap_parentSum_of_weightedSum {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hw₁ : ∀ i, w i ≤ 1)
    {P : ι → E →ₗ[ℂ] E} (hP : ∀ i, (P i).IsPositive) {γ : ℝ}
    (hGap : ∀ v ∈ (LinearMap.ker (∑ i, (w i : ℂ) • P i))ᗮ,
      γ * ‖v‖ ≤ ‖(∑ i, (w i : ℂ) • P i) v‖) :
    ∀ v ∈ (LinearMap.ker (∑ i, P i))ᗮ, γ * ‖v‖ ≤ ‖(∑ i, P i) v‖ :=
  (WeightedPositiveKernel.isPositive_weighted_sum (fun i ↦ (hw i).le) hP).norm_gap_of_le_of_ker_eq
    (WeightedPositiveKernel.weighted_sum_le_sum hw₁ hP)
    (WeightedPositiveKernel.ker_weighted_sum_eq_sum hw hP) hGap

/-- The restriction to a reducing image in arXiv:2203.12563v3, Section 5,
lines 1695–1777 preserves the norm gap above the kernel. -/
theorem norm_gap_parentCompression_of_commute {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (U : E →ₗᵢ[ℂ] F) (H : F →ₗ[ℂ] F)
    (hComm : Commute (U.toLinearMap ∘ₗ U.toLinearMap.adjoint) H) {δ : ℝ}
    (hGap : ∀ w ∈ (LinearMap.ker H)ᗮ, δ * ‖w‖ ≤ ‖H w‖)
    (v : E) (hv : v ∈ (LinearMap.ker (U.compression H))ᗮ) :
    δ * ‖v‖ ≤ ‖U.compression H v‖ := by
  have h := hGap (U v) (U.map_mem_orthogonal_ker_compression_of_commute H hComm hv)
  rwa [← U.apply_compression_of_commute H hComm, U.norm_map, U.norm_map] at h

end ManyBody

end NormGapTransfer
