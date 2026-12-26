/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Filtration.SpectatorTransport
public import TNLean.MPS.ParentHamiltonian.BoundaryMap.SpectatorBoundaryGram
public import TNLean.MPS.ParentHamiltonian.Gap.Filtration.GroupedProjections
import TNLean.MPS.ParentHamiltonian.Gap.Filtration.GroupedOpenGap
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Spectator transport for whole interval increments

The interval projector error in Nachtergaele's condition C3′ is unchanged
by adding free sites to the right, up to the norm contraction of the finite
fiber extension. Kernel identifications are supplied for the active volumes,
so the argument applies to block-diagonal tensors as well as primitive ones.
See arXiv:cond-mat/9410110, condition C3′, lines 1095--1107.

It also contains the following results.

* `MPSTensor.norm_starProjection_sub_comp`: `‖P_W - P_U P_V‖ = ‖P_V (P_U - P_W)‖` for `W ≤ V`.
* `MPSTensor.grouped_martingaleDifference_norm_le_of_projector_defect`: grouped C3 from
  whole-interval projector errors.
-/

@[expose] public section

section WholeIncrementSpectatorTransport

namespace MPSTensor

/-- Adjoint identity for the projector defect of two subspaces containing `W`:
when `W ≤ V`, `‖P_W - P_U P_V‖ = ‖P_V (P_U - P_W)‖`. -/
theorem norm_starProjection_sub_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {U V W : Submodule ℂ E} (hWV : W ≤ V) :
    ‖W.starProjection - U.starProjection.comp V.starProjection‖ =
      ‖V.starProjection.comp (U.starProjection - W.starProjection)‖ := by
  rw [ContinuousLinearMap.comp_sub, show V.starProjection.comp W.starProjection = W.starProjection
    from ContinuousLinearMap.ext fun x =>
      V.starProjection_eq_self_iff.mpr (hWV (W.starProjection_apply_mem x))]
  change ‖W.starProjection - U.starProjection * V.starProjection‖ =
    ‖V.starProjection * U.starProjection - W.starProjection‖
  rw [← norm_star (V.starProjection * U.starProjection - W.starProjection), star_sub, star_mul,
    (isSelfAdjoint_starProjection _).star_eq, (isSelfAdjoint_starProjection _).star_eq,
    (isSelfAdjoint_starProjection _).star_eq, norm_sub_rev]

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [DecidableEq α] in
/-- Reassociation transports any length-indexed subspace to the same subspace
in the equal ambient length. -/
theorem physicalReassocES_map_submodule
    (S : ∀ n, Submodule ℂ (EuclideanSpace ℂ (Fin n → α))) (K L Q : ℕ) :
    (S (K + (L + Q))).map
      (physicalReassocES K L Q).toLinearEquiv.toLinearMap =
      S (K + L + Q) := by
  suffices ∀ (n m : ℕ) (h : n = m),
      (S n).map (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        (Equiv.arrowCongr (finCongr h) (Equiv.refl α))).toLinearEquiv.toLinearMap =
      S m from this _ _ (Nat.add_assoc K L Q).symm
  rintro n m rfl
  change (S n).map LinearMap.id = S n
  exact Submodule.map_id _

/-- The reassociated right interval is the kernel of the parent interaction
on the full suffix window. -/
theorem range_reassocTailBoundaryMapES_eq_ker_hamiltonian_restrict_parentChainInteraction
    (A : MPTensor α (Fin D)) {K L Q : ℕ} (hR : 0 < L + Q) :
    (reassocTailBoundaryMapES A K L Q).range =
      LinearMap.ker
          (Matrix.toEuclideanLin
              ((parentChainInteraction A (L + Q) (K + L + Q)).restrict fun i ↦ K + L + Q - (L + Q) ≤
                  i.val ∧ i.val + (L + Q) ≤ K + L + Q).hamiltonian) := by
  rw [reassocTailBoundaryMapES, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp, range_tailBoundaryMapES,
    ← ker_hamiltonian_restrict_parentChainInteraction_eq_openChainTailGroundSpaceES A hR]
  exact physicalReassocES_map_submodule
    (fun n ↦ LinearMap.ker
        (Matrix.toEuclideanLin
            ((parentChainInteraction A (L + Q) n).restrict fun i ↦ n - (L + Q) ≤ i.val ∧ i.val +
                (L + Q) ≤ n).hamiltonian)) K L Q

/-- The active grouped martingale error is the three-interval projector
error, provided the two prefix kernels are their boundary-condition spaces.
This is the projector identity underlying Nachtergaele's condition C3-prime,
arXiv:cond-mat/9410110, lines 1095--1107. -/
theorem norm_suffixProjection_comp_prefixDifference_eq_projector_defect
    (A : MPTensor α (Fin D)) {K L Q : ℕ} (hR : 0 < L + Q)
    (hleft : LinearMap.ker
        (Matrix.toEuclideanLin (parentChainInteraction A (L + Q) (K + L)).hamiltonian) =
      ((groundSpace A (K + L)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap))
    (hfull : LinearMap.ker
        (Matrix.toEuclideanLin (parentChainInteraction A (L + Q) (K + L + Q)).hamiltonian) =
      ((groundSpace A (K + L + Q)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
    ‖LinearMap.toContinuousLinearMap
      ((LinearMap.ker
          (Matrix.toEuclideanLin
              ((parentChainInteraction A (L + Q) (K + L + Q)).restrict fun i ↦ K + L + Q - (L + Q) ≤
                  i.val ∧ i.val + (L + Q) ≤ K + L + Q).hamiltonian)).starProjection.toLinearMap.comp
        (openPrefixGroundProjectionES A (L + Q) (K + L + Q) (K + L) -
          openPrefixGroundProjectionES A (L + Q) (K + L + Q) (K + L + Q)))‖ =
      ‖((groundSpace A (K + L + Q)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap).starProjection -
        (leftBoundaryMapES A (K + L) Q).range.starProjection.comp
          (reassocTailBoundaryMapES A K L Q).range.starProjection‖ := by
  have hWV : ((groundSpace A (K + L + Q)).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
      (reassocTailBoundaryMapES A K L Q).range := by
    rw [← range_groundSpaceMapES,
      ← reassocTailBoundaryMapES_comp_tailVirtualMapES A K L Q]
    exact LinearMap.range_comp_le_range _ _
  simp only [openPrefixGroundProjectionES,
    ker_hamiltonian_prefix_parentChainInteraction_eq_range_leftBoundaryMapES A hleft,
    hamiltonian_prefix_parentChainInteraction_self_eq_hamiltonian_parentChainInteraction, hfull,
    ← range_reassocTailBoundaryMapES_eq_ker_hamiltonian_restrict_parentChainInteraction A hR]
  exact (norm_starProjection_sub_comp hWV).symm

end MPSTensor

end WholeIncrementSpectatorTransport

section GroupedProjectorEstimate

/-!
## Grouped C3 from whole-interval projector errors

An open-chain kernel identity identifies the prefix ground projections with
matrix-product boundary spaces. A bound on the three-interval projector error
then bounds the grouped martingale product after adjoining right spectators.
The first two grouped indices vanish identically.

This is the passage from Nachtergaele's projector estimate in Section 6 to
condition C3-prime, arXiv:cond-mat/9410110, lines 1095--1107.
-/

open scoped ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- A uniform three-interval projector error implies grouped C3 for the
range-\(2p\) parent Hamiltonian on every chain containing the \(M\) grouped windows. The
open-chain kernel identities are required
only from the interaction length onwards. This is Nachtergaele's condition
C3-prime with increment and overlap both equal to \(p\). -/
theorem grouped_martingaleDifference_norm_le_of_projector_defect
    (A : MPTensor α (Fin D)) {p N M : ℕ} (hp : 0 < p) (hMN : p * M ≤ N)
    (hKernel : ∀ n, 2 * p ≤ n →
      LinearMap.ker (Matrix.toEuclideanLin (parentChainInteraction A (2 * p) n).hamiltonian) =
          ((groundSpace A n).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hDefect : ∀ K : ℕ,
      ‖((groundSpace A (K + p + p)).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap).starProjection -
        (leftBoundaryMapES A (K + p) p).range.starProjection.comp
          (reassocTailBoundaryMapES A K p p).range.starProjection‖ ≤ ε) :
    ∀ n ∈ Finset.range M,
      ‖LinearMap.toContinuousLinearMap
        ((groupedIntervalGroundProjectionES A p N n).comp
          ((groupedNestedGroundProjectionsES A p N).martingaleDifference n))‖ ≤ ε := by
  apply grouped_martingaleDifference_norm_le_of_two_le A hp hε
  intro n hn2 hnM
  have hK : p * (n - 1) + p = p * n := by
    simpa only [Nat.mul_add, Nat.mul_one] using
      congrArg (p * ·) (Nat.sub_add_cancel (show 1 ≤ n by omega))
  have hactive := (norm_suffixProjection_comp_prefixDifference_eq_projector_defect
    A (K := p * (n - 1)) (L := p) (Q := p) (by omega)
    (by rw [← two_mul]
        exact hKernel (p * (n - 1) + p) (by rw [hK]; linarith only [Nat.mul_le_mul_left p hn2]))
    (by rw [← two_mul]
        exact hKernel (p * (n - 1) + p + p)
          (by rw [hK]; linarith only [Nat.mul_le_mul_left p hn2]))).trans_le
        (hDefect (p * (n - 1)))
  rw [← two_mul, hK] at hactive
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show p * n + p ≤ N from
    (Nat.mul_le_mul_left p hnM).trans hMN)
  rw [hr]
  simp only [groupedIntervalGroundProjectionES,
    FrustrationFree.NestedGroundProjections.martingaleDifference,
    groupedNestedGroundProjectionsES, Nat.mul_succ]
  exact (norm_suffixGroundProjection_comp_prefixDifference_le_active A
    (Nat.le_add_right (p * n) p)).trans hactive

end MPSTensor

end GroupedProjectorEstimate
