/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.BlockSum.ShortRangeGaplessCounterexample
public import TNLean.MPS.ParentHamiltonian.Gap.Swap.Spin
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.ParentHamiltonian.ParentInteraction.CyclicWindowPermutation

/-!
# The exact finite-size gap at the boundary of the parent range theorem

For the three product-state blocks `0`, `1` and `+`, the parent interaction
of range two is the singlet projection. The one-magnon eigenvalues giving
the counterexample to arXiv:2011.12127, Section IV.C, lines 2183–2187,
are the true gaps on the full Hilbert spaces. The comparison with the
scalar walk rules out smaller eigenvalues in every sector.

These are project results strengthening the counterexample in
`docs/paper-gaps/cpgsv21_short_range_parent_gap.tex`.
-/

@[expose] public section

noncomputable section

open Matrix ManyBody
open scoped BigOperators ComplexOrder

namespace MPSTensor

variable {N : ℕ} {δ : ℝ}

/-- On the ring the full ground space is symmetric and the normalized
cycle eigenvalue is a gap above it. -/
theorem isGapped_and_groundSpace_shortRangeHeisenberg_ring (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    IsGapped (parentRingInteraction shortRangeHeisenbergTensor 2 N).hamiltonian
        0 (ZMod.cycleFourierGap N) ∧
    ManyBody.groundSpace (parentRingInteraction shortRangeHeisenbergTensor 2 N).hamiltonian 0 =
      Swap.fixedSpace (Swap.spin (Fin 2) (Fin N)) Finset.univ := by
  cases N with
  | zero => omega
  | succ n =>
    refine Swap.isGapped_ring hN
      (posSemidef_hamiltonian_parentRingInteraction shortRangeHeisenbergTensor 2 (n + 1)) ?_
    intro x σ
    rw [toEuclideanLin_hamiltonian_parentRingInteraction_apply_of_singlet_parentInteraction
      shortRangeHeisenbergTensor
      toEuclideanLin_toMatrix'_parentInteraction_shortRangeHeisenbergTensor_two_apply hN]
    have hcyc (i : Fin (n + 1)) : cyclicForwardSite i 1 = i + 1 := by
      rw [← cyclicSuccessorEquiv_apply]
      apply (ZMod.finEquiv (n + 1)).injective
      rw [finEquiv_cyclicSuccessorEquiv, map_add, map_one]
    simp_rw [hcyc]

/-- On the open chain the full ground space is symmetric and the
Neumann eigenvalue is a gap above it. -/
theorem isGapped_and_groundSpace_shortRangeHeisenberg_open (hN : 2 ≤ N) :
    IsGapped (parentChainInteraction shortRangeHeisenbergTensor 2 N).hamiltonian
        0 (openCosineGap N) ∧
    ManyBody.groundSpace (parentChainInteraction shortRangeHeisenbergTensor 2 N).hamiltonian 0 =
      Swap.fixedSpace (Swap.spin (Fin 2) (Fin N)) Finset.univ := by
  rw [openCosineGap_eq_cycleFourierGap]
  cases N with
  | zero => omega
  | succ n =>
    refine Swap.isGapped_path
      (posSemidef_hamiltonian_parentChainInteraction shortRangeHeisenbergTensor 2 (n + 1)) ?_
    intro x σ
    rw [LocalInteraction.hamiltonian, map_sum]
    simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      toEuclideanLin_parentChainInteraction_term_apply_of_singlet_parentInteraction
        shortRangeHeisenbergTensor
        toEuclideanLin_toMatrix'_parentInteraction_shortRangeHeisenbergTensor_two_apply hN,
      ← Finset.sum_div]
    rfl

private theorem isGapped_iff_of_eigenvector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {g : ℝ} (hg : 0 < g) (hH : IsGapped H 0 g)
    {x : EuclideanSpace ℂ ι} (hx : x ≠ 0) (he : toEuclideanLin H x = (g : ℂ) • x) :
    IsGapped H 0 δ ↔ δ ≤ g := by
  refine ⟨fun h ↦ ?_, hH.mono⟩
  have hm : Module.End.HasEigenvalue (toEuclideanLin H) (g : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hx⟩
  exact Complex.real_le_real.mp
    (((isGapped_zero_iff.mp h).2 _ hm).resolve_left (Complex.ofReal_ne_zero.mpr hg.ne'))

/-- The exact periodic gap is `1 - cos (2π/N)` for every `N ≥ 2`. -/
theorem isGapped_shortRangeHeisenberg_ring_iff (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    IsGapped (parentRingInteraction shortRangeHeisenbergTensor 2 N).hamiltonian 0 δ ↔
      δ ≤ ZMod.cycleFourierGap N := by
  have : NeZero N := ⟨by omega⟩
  exact isGapped_iff_of_eigenvector (ZMod.cycleFourierGap_pos hN)
    (isGapped_and_groundSpace_shortRangeHeisenberg_ring hN).1
    (shortRangeHeisenbergMagnon_ne_zero N)
    (toEuclideanLin_hamiltonian_parentRingInteraction_shortRangeHeisenbergMagnon hN)

/-- The exact open-chain gap is `1 - cos (π/N)` for every `N ≥ 2`. -/
theorem isGapped_shortRangeHeisenberg_open_iff (hN : 2 ≤ N) :
    IsGapped (parentChainInteraction shortRangeHeisenbergTensor 2 N).hamiltonian 0 δ ↔
      δ ≤ openCosineGap N :=
  isGapped_iff_of_eigenvector (openCosineGap_pos hN)
    (isGapped_and_groundSpace_shortRangeHeisenberg_open hN).1
    (shortRangeHeisenbergOpenMagnon_ne_zero hN)
    (toEuclideanLin_hamiltonian_parentChainInteraction_shortRangeHeisenbergOpenMagnon hN)

end MPSTensor
