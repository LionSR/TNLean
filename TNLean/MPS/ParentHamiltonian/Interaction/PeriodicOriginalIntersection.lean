/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicOpenIntersection
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.CyclicWindowOpenHamiltonian
import QICLean.Analysis.TensorProduct.EuclideanFiberwiseMap
import QICLean.Spectral.Gap.PositiveComparisonGap
import QICLean.ManyBody.Hamiltonian.KernelGap
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport

/-!
# Original-chain intersections of a periodic tensor

Contiguous iteration of the one-step intersection of the open ground spaces
(`IsPeriodic.exists_eventually_groundSpace_restriction_intersection`) identifies
the kernels of the open parent Hamiltonians. No divisibility condition on the
original interval length is imposed.

**Scope restriction (periodic tensor presentation):** The statements concern
an explicitly supplied normalized periodic tensor. The passage from arbitrary
GVBS states to this tensor presentation is separate; see
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.

Source: Nachtergaele, arXiv:cond-mat/9410110, equations (3.10)--(3.11),
Lemma existenceinteraction, and Section 6, lines 2649--2675;
arXiv:1708.00029, Lemma bdcf, for the cyclic sector resolution.
-/

open scoped Matrix BigOperators ComplexOrder
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D m : ℕ}

/-! ### The open-chain translates -/

section ChainTranslates

open ManyBody.Interaction (chainTranslates)

/-- Beyond a derived interaction range, the kernel of the Hamiltonian of the parent interaction
on the open chain is exactly the original boundary-condition space, including the single-window
volume. Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma existenceinteraction and
equations (3.10)--(3.16). -/
theorem IsPeriodic.exists_ker_hamiltonian_parentChainInteraction_eq_map_groundSpace
    {A : MPTensor α (Fin D)} (hA : IsPeriodic m A) :
    ∃ R₀, 0 < R₀ ∧ ∀ R N, R₀ ≤ R → R ≤ N →
      LinearMap.ker (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) =
        ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  have : Nonempty α := by
    by_contra hα
    have : IsEmpty α := not_nonempty_iff.mp hα
    have : NeZero D := ⟨hA.bondDim_ne_zero⟩
    have hTP := hA.leftCanonical
    simp [MPTensor.IsLeftCanonical, Kraus.IsTP] at hTP
  obtain ⟨n₀, hstep⟩ := hA.exists_eventually_groundSpace_restriction_intersection
  refine ⟨n₀ + 1, by omega, fun R N hR hRN => ?_⟩
  apply le_antisymm ?_ (map_groundSpace_le_ker_hamiltonian_parentChainInteraction A R N)
  intro v hv
  apply (mem_map_groundSpace_iff A N v).mpr
  have hstep' : ∀ M, R ≤ M →
      ((⨅ b, (groundSpace A M).comap (restrictLastₗ b)) ⊓
        ⨅ a, (groundSpace A M).comap (restrictFirstₗ a)) = groundSpace A (M + 1) := by
    rintro (_ | n) hn
    · omega
    · simpa only [Nat.add_assoc] using hstep n (by omega)
  exact contiguous_mem_of_restriction_intersection_submodules
    (fun M => groundSpace A M) (by omega : 0 < R) hRN hstep' fun s hs τ ↦
      contiguousRestrictₗ_mem_groundSpace_of_mem_ker_hamiltonian_parentChainInteraction A hv
        s hs τ

/-- A periodic tensor admits a positive semidefinite local interaction, the matrix of the
canonical parent interaction, whose open-chain translates have the boundary spaces as kernels
at every volume at least its range. Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma
existenceinteraction and Theorem 1.1, in the explicit periodic tensor setting. -/
theorem IsPeriodic.exists_posSemidef_ker_hamiltonian_chainTranslates_eq_map_groundSpace
    {A : MPTensor α (Fin D)} (hA : IsPeriodic m A) :
    ∃ R : ℕ, 0 < R ∧ ∃ h : Matrix (Fin R → α) (Fin R → α) ℂ,
      h.PosSemidef ∧ ∀ N : ℕ, R ≤ N →
        LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
          ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  obtain ⟨R, hR, hKernel⟩ := hA.exists_ker_hamiltonian_parentChainInteraction_eq_map_groundSpace
  exact ⟨R, hR, LinearMap.toMatrix' (parentInteraction A R),
    posSemidef_toMatrix'_parentInteraction A R, fun N hN => hKernel R N le_rfl hN⟩

end ChainTranslates

end MPSTensor
