/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
public import TNLean.Algebra.HasGapAboveKernel
import QICLean.Analysis.Norm.MatrixToEuclidean
import TNLean.MPS.ParentHamiltonian.Gap.BlockParentGap
import TNLean.MPS.ParentHamiltonian.Gap.Comparison.OpenRangeComparison
import TNLean.MPS.ParentHamiltonian.Interaction.ParentInteractionGap
import QICLean.ManyBody.Hamiltonian.KernelGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.OpenHamiltonian
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.Tensor.GroundSpace.RingBoundaryCommutation

/-!
# Parent Hamiltonians whose range is the injectivity length

If the words of length `R` of a tensor span the full matrix algebra, the general theorems on
parent Hamiltonians concern the range `R + 1`. The range `R` suffices when the local ground spaces
have the intersection property
\((\mathcal G_R\otimes\mathcal H)\cap(\mathcal H\otimes\mathcal G_R)=\mathcal G_{R+1}\),
which for a given tensor is a finite check (arXiv:2011.12127, line 2095, for the AKLT tensor).

## Main results

* `MPSTensor.ker_hamiltonian_parentChainInteraction_eq_of_intersection`: the kernel on every
  open chain is the space of matrix product states with open boundaries.
* `MPSTensor.exists_hamiltonian_parentChainInteraction_gap_of_intersection`: one positive gap for
  all open chains.
-/

@[expose] public section

open MPTensor
open scoped MatrixOrder ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D R : ℕ} {A : MPTensor α (Fin D)}

/-- Let the words of length `R` span the matrix algebra and let the local ground spaces have the
intersection property at lengths `R`, `R + 1`. For every `N ≥ R` the kernel of the open-chain
parent Hamiltonian of range `R` is the space \(\{σ ↦ \operatorname{tr}(A^σ X)\}\). -/
theorem ker_hamiltonian_parentChainInteraction_eq_of_intersection (hR : 0 < R)
    (hA : Kraus.IsNBlkInjective A R)
    (hint : ∀ ψ : NSiteSpace α (R + 1), InLeftGround A R ψ → InRightGround A R ψ →
      ψ ∈ groundSpace A (R + 1)) {N : ℕ} (hN : R ≤ N) :
    LinearMap.ker (Matrix.toEuclideanLin (parentChainInteraction A R N).hamiltonian) =
      ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  refine le_antisymm ?_ (map_groundSpace_le_ker_hamiltonian_parentChainInteraction A R N)
  rcases hN.eq_or_lt with rfl | hN'
  · rw [hamiltonian_parentChainInteraction_self]
    exact fun v hv ↦ (toEuclideanLin_toMatrix'_parentInteraction_apply_eq_zero_iff A R v).1
      (LinearMap.mem_ker.1 hv)
  · intro v hv
    have hNpos : 0 < N := by omega
    rw [mem_map_groundSpace_iff]
    apply contiguous_mem_groundSpace_of_isNBlkInjective hA hR hN'
    intro s hs τ
    let i : Fin N := ⟨s, by omega⟩
    rw [← cyclicRestrictₗ_eq_contiguousRestrictₗ (i := i) hs]
    refine hint _ (fun j ↦ ?_) fun j ↦ ?_
    · rw [cyclicRestrictₗ_restrictLast]
      exact cyclicRestrictₗ_mem_groundSpace_of_mem_ker_hamiltonian_parentChainInteraction
        A hv i (by change s + R ≤ N; omega) _
    · rw [cyclicRestrictₗ_restrictFirst hNpos (by omega)]
      refine cyclicRestrictₗ_mem_groundSpace_of_mem_ker_hamiltonian_parentChainInteraction
        A hv _ ?_ _
      change (s + 1) % N + R ≤ N
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

/-- Under the same hypotheses the open-chain parent Hamiltonians of range `R` have one positive
gap for all lengths `N ≥ R`: on `R + 1` sites the Hamiltonian dominates a multiple of the parent
projection of range `R + 1`, whose open chains are gapped. -/
theorem exists_hamiltonian_parentChainInteraction_gap_of_intersection [NeZero D] (hR : 0 < R)
    (hA : Kraus.IsNBlkInjective A R)
    (hint : ∀ ψ : NSiteSpace α (R + 1), InLeftGround A R ψ → InRightGround A R ψ →
      ψ ∈ groundSpace A (R + 1)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, R ≤ N → HasGapAboveKernel
      (parentChainInteraction A R N).hamiltonian γ := by
  have hker := fun N (hN : R ≤ N) ↦
    ker_hamiltonian_parentChainInteraction_eq_of_intersection hR hA hint hN
  have hparent : IsParentInteraction A (R + 1)
      (Matrix.toEuclideanLin (parentChainInteraction A R (R + 1)).hamiltonian) :=
    ⟨Matrix.isPositive_toEuclideanLin_iff.mpr
      (posSemidef_hamiltonian_parentChainInteraction A R (R + 1)), hker _ (Nat.le_succ R)⟩
  obtain ⟨κ, -, hκ, -, hLower, -⟩ :=
    hparent.exists_pos_comparison_toEuclideanLin_toMatrix'_parentInteraction
  rw [← _root_.map_smul, Matrix.toEuclideanLin_le_toEuclideanLin_iff] at hLower
  obtain ⟨δ, hδ, hgap⟩ :=
    exists_hamiltonian_parentChainInteraction_gap_of_isNBlkInjective hR hA le_rfl
  obtain ⟨Δ, hΔ, hgapR⟩ := ManyBody.exists_pos_forall_hasEigenvalue
    (posSemidef_hamiltonian_parentChainInteraction A R R)
  refine ⟨min Δ (κ * δ / (R + 1 - R + 1 : ℕ)), by positivity, fun N hN ↦ ?_⟩
  rcases hN.eq_or_lt with rfl | hN'
  · exact fun μ hμ ↦ (hgapR μ hμ).imp_right
      (Complex.real_le_real.mpr (min_le_left _ _)).trans
  · exact fun μ hμ ↦ (toEuclideanLin_hamiltonian_chainTranslates_gap_of_long_gap_at_length A _
      (posSemidef_toMatrix'_parentInteraction A R) (Nat.le_succ R) hκ hLower (hker N hN)
      (ker_hamiltonian_parentChainInteraction_eq_map_groundSpace_of_isNBlkInjective hA hR hN')
      (hgap N hN') μ hμ).imp_right (Complex.real_le_real.mpr (min_le_right _ _)).trans
end MPSTensor
