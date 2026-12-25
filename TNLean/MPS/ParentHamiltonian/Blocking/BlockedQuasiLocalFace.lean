/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.Separation
public import QICLean.Kraus.Blocking
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.PrimitiveQuasiLocalUniqueness
public import TNLean.QCA.State.BlockingStateTransport
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.MultiblockQuasiLocalSupport
import TNLean.MPS.ParentHamiltonian.Blocking.BlockedGroundSpaceProjection
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.BlockedQuasiLocalSupport
import TNLean.Algebra.InstanceShortcuts

/-!
# Supported states from an exact blocked primitive representation

Let \(L>0\). Suppose the MPS spaces of a tensor blocked in groups of
\(L\) sites are exactly the joint spaces of finitely many inequivalent
primitive tensors with faithful invariant matrices. Then all normalized
positive states supported in the original MPS intervals are convex
combinations of the corresponding blocked-sector states transported back
to the original lattice. Their pure states are precisely these transported
sector states. No translation invariance of a competing state is required.

The proof transports full interval support through blocking, applies the
primitive-family classification, and transports the resulting convex
combination. Purity is preserved because blocking identifies the entire
state spaces, not only their translation-invariant subsets.

**Scope restriction (exact blocked representation):** The classification
assumes the displayed equality of every blocked finite-chain space with the
joint primitive-sector space. The passage from a general GVBS presentation, and
from periodic tensors, to such a representation is described in
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.
The first two support-transport results require no primitive-sector hypothesis.

Source: Nachtergaele, arXiv:cond-mat/9410110, lines 825--836,
Theorem 1.1, lines 854--926, and Section 3.
-/

@[expose] public section

open MPTensor

open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators
open SpinChain
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {D L : ℕ} [NeZero L]

/-- Support on every nonempty original interval is equivalent to support
on every blocked interval under inverse transport of the state. This is valid
for arbitrary tensors and normalized positive states. Source: Nachtergaele,
arXiv:cond-mat/9410110, lines 825--836 and Section 3. -/
theorem groundSpace_support_blockTensor_iff
    (A : MPTensor α (Fin D)) (φ : QuasiLocalAlgebra α →L[ℂ] ℂ)
    (hφ : φ ∈ quasiLocalStateSpace α) :
    (∀ (a : ℤ) (N : ℕ), 0 < N → φ (quasiLocalIntervalObservable α a N
      (groundSpaceProjectionMatrix A N)) = 1) ↔
    (∀ (a : ℤ) (N : ℕ), 0 < N → (quasiLocalBlockingFunctional α L).symm φ
      (quasiLocalIntervalObservable (Fin L → α) a N
        (groundSpaceProjectionMatrix (Kraus.block A L) N)) = 1) :=
  (quasiLocalState_groundSpaceProjection_eq_one_iff_aligned A φ hφ
    (NeZero.pos L)).trans
    (groundSpace_support_blockTensor_iff_aligned_of_positive_lengths A L φ).symm

/-- An exact representation of all blocked MPS spaces preserves all
interval-support constraints after state transport. No primitivity or
translation invariance is assumed. Source: Nachtergaele,
arXiv:cond-mat/9410110, lines 825--836 and Section 3. -/
theorem groundSpace_support_blocked_representation_iff {D' : ℕ}
    (A : MPTensor α (Fin D)) (C : MPTensor (Fin L → α) (Fin D'))
    (hJoint : ∀ N, ((groundSpace (Kraus.block A L) N).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) = ((groundSpace C N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap))
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α) :
    (∀ (a : ℤ) (N : ℕ), 0 < N → φ (quasiLocalIntervalObservable α a N
      (groundSpaceProjectionMatrix A N)) = 1) ↔
    (∀ (a : ℤ) (N : ℕ), 0 < N → (quasiLocalBlockingFunctional α L).symm φ
      (quasiLocalIntervalObservable (Fin L → α) a N
        (groundSpaceProjectionMatrix C N)) = 1) := by
  simpa only [groundSpaceProjectionMatrix, hJoint] using
    (groundSpace_support_blockTensor_iff (L := L) A φ hφ)

variable {b : ℕ} {E : Fin b → ℕ} [∀ j, NeZero (E j)]

/-- Under an exact blocked primitive-sector representation, all original
supported states are convex combinations of the sector states transported
back to the original lattice. No translation invariance of the state is
assumed. Source: Nachtergaele, arXiv:cond-mat/9410110,
Theorem 1.1, lines 854--926, after the regrouping at lines 825--836. -/
theorem groundSpace_supported_iff_convex_combination_of_blocked_primitive_family
    (A : MPTensor α (Fin D)) (μ : Fin b → ℂ)
    (B : ∀ j, MPTensor (Fin L → α) (Fin (E j))) (hμ : ∀ j, μ j ≠ 0)
    (ρ : ∀ j, Matrix (Fin (E j)) (Fin (E j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv B)
    (hJoint : ∀ N, ((groundSpace (Kraus.block A L) N).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) =
      ((groundSpace (toTensorFromBlocks (μ := μ) B) N).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap))
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α) :
    (∀ (a : ℤ) (N : ℕ), 0 < N → φ (quasiLocalIntervalObservable α a N
      (groundSpaceProjectionMatrix A N)) = 1) ↔
      ∃ w : Fin b → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
        φ = ∑ j, w j • quasiLocalBlockingFunctional α L
          (quasiLocalExpectation (B j) (hP j).norm (hP j).fixedPoint_psd
            (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero) := by
  have hState : (quasiLocalBlockingFunctional α L).symm φ ∈
      quasiLocalStateSpace (Fin L → α) :=
    (quasiLocalBlockingFunctional_mem_stateSpace_iff α L
      ((quasiLocalBlockingFunctional α L).symm φ)).mp
        (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hφ)
  rw [groundSpace_support_blocked_representation_iff A
    (toTensorFromBlocks (μ := μ) B) hJoint φ hφ,
    groundSpace_supported_iff_convex_combination_of_hasComplementaryFixedPointGap
      μ B hμ ρ hP hρ hDistinct ((quasiLocalBlockingFunctional α L).symm φ) hState]
  simp only [← (quasiLocalBlockingFunctional α L).injective.eq_iff, map_sum,
    LinearMapClass.map_smul_of_tower (R := ℝ) (S := ℂ)
      (quasiLocalBlockingFunctional α L), ContinuousLinearEquiv.apply_symm_apply]

/-- Under an exact blocked primitive-sector representation, the pure
original supported states are precisely the transported sector states.
Purity is tested against all state decompositions. Source: Nachtergaele,
arXiv:cond-mat/9410110, Theorem 1.1 and lines 1469--1482. -/
theorem isPure_groundSpace_supported_iff_sector_of_blocked_primitive_family
    (A : MPTensor α (Fin D)) (μ : Fin b → ℂ)
    (B : ∀ j, MPTensor (Fin L → α) (Fin (E j))) (hμ : ∀ j, μ j ≠ 0)
    (ρ : ∀ j, Matrix (Fin (E j)) (Fin (E j)) ℂ)
    (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)) (hρ : ∀ j, (ρ j).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv B)
    (hJoint : ∀ N, ((groundSpace (Kraus.block A L) N).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) =
      ((groundSpace (toTensorFromBlocks (μ := μ) B) N).map (WithLp.linearEquiv 2 ℂ
          _).symm.toLinearMap))
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α) :
    ((∀ (a : ℤ) (N : ℕ), 0 < N → φ (quasiLocalIntervalObservable α a N
      (groundSpaceProjectionMatrix A N)) = 1) ∧ IsPureQuasiLocalState α φ) ↔
      ∃ j, φ = quasiLocalBlockingFunctional α L
        (quasiLocalExpectation (B j) (hP j).norm (hP j).fixedPoint_psd
          (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero) := by
  have hPure : IsPureQuasiLocalState α φ ↔
      IsPureQuasiLocalState (Fin L → α)
        ((quasiLocalBlockingFunctional α L).symm φ) := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (isPureQuasiLocalState_quasiLocalBlockingFunctional_iff α L
        ((quasiLocalBlockingFunctional α L).symm φ))
  rw [groundSpace_support_blocked_representation_iff A
    (toTensorFromBlocks (μ := μ) B) hJoint φ hφ, hPure,
    isPure_groundSpace_supported_iff_sector_of_hasComplementaryFixedPointGap
      μ B hμ ρ hP hρ hDistinct ((quasiLocalBlockingFunctional α L).symm φ)]
  simp only [← (quasiLocalBlockingFunctional α L).injective.eq_iff,
    ContinuousLinearEquiv.apply_symm_apply]
end MPSTensor
