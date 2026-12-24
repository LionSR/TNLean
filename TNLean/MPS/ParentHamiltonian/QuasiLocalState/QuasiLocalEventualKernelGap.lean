/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BulkObservable.MultiblockLocalCommutatorGap
public import TNLean.MPS.ParentHamiltonian.Interaction.ParentInteractionGap
public import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableQuasiLocalState
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.MultiblockQuasiLocalSupport
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalGroundStateSupport
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalParentGroundStateFace
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalOpenInteractionExpectation
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.PrimitiveQuasiLocalUniqueness
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockDiagonalNormalization
public import TNLean.MPS.CanonicalForm.BlockSeparation.SimultaneousBlocking
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BoundaryMatrix.BlockIntersectionBoundaryDecomposition
public import TNLean.MPS.Tensor.GroundSpace.ChainGroundSpace
public import TNLean.MPS.Tensor.BondReindex
public import TNLean.MPS.Transfer.Spectrum.GaugePhase
public import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockOpenGroundSpace
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalCommutatorLocality

/-!
# Finite-chain and quasi-local gaps from eventual kernel equality

A positive finite-range interaction whose sufficiently long open-chain kernels
are the joint MPS boundary-condition spaces has a uniform finite-chain gap: every
nonzero eigenvalue of its finite-chain Hamiltonians is at least one positive constant.
For a finite family of distinct primitive sectors, the same positive constant
bounds the literal infinite-volume commutator energy in every constructed
sector state. The two outer endpoints may diverge along any filter.

The commutator energy is real and nonnegative: choose a sufficiently large
positive finite-volume Hamiltonian with the exact joint kernel, apply sector
support, and identify its expectation with the fixed local commutator patch.
No equality of the original local kernel with an MPS space is assumed.

**Scope restriction (primitive sector family):** The gap statements concern
finitely many pairwise gauge-phase inequivalent primitive tensors with faithful
invariant matrices. The source permits general GVBS presentations;
see docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.
The interaction range is arbitrary and positive. Classification of pure
zero-energy states is a separate result.

Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.2, lines 933--947,
and Section 6, lines 2649--2675.
-/

@[expose] public section

open MPTensor

open Filter SpinChain

section QuasiLocalEventualKernelGap

open scoped Matrix ComplexOrder BigOperators Topology
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {b : ℕ} {D : Fin b → ℕ}
variable [∀ i, NeZero (D i)]
/-- One positive constant bounds every finite-chain gap above the kernel and the
local commutator expectation in every centered primitive sector.
The original interaction has arbitrary positive range, and only its eventual
global kernel is prescribed. Source: Nachtergaele, arXiv:cond-mat/9410110,
Theorem 1.2, lines 933--947, and Section 6, lines 2649--2675. -/
theorem exists_pos_multiblock_localCommutator_gap_of_eventual_kernel
    (μ : Fin b → ℂ) (A : ∀ i, MPTensor α (Fin (D i))) (hμ : ∀ i, μ i ≠ 0)
    (ρ : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℂ)
    (hP : ∀ i, Kraus.HasComplementaryFixedPointGap (A i) (ρ i)) (hρ : ∀ i, (ρ i).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv A) {R : ℕ} (hR : 0 < R)
    (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hh : h.PosSemidef)
    (hker : ∀ᶠ N : ℕ in atTop,
      LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
        ((groundSpace (toTensorFromBlocks (μ := μ) A) N).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) :
    ∃ γ : ℝ, 0 < γ ∧
      (∀ N : ℕ, ∀ z : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) z →
          z = 0 ∨ (γ : ℂ) ≤ z) ∧
      ∀ j : Fin b, ∀ {k : ℕ}
      (X : Matrix (Fin k → α) (Fin k → α) ℂ),
      0 < k → observableInsertionExpectation (A j) (ρ j) X = 0 →
        γ * (observableInsertionExpectation (A j) (ρ j) (Xᴴ * X)).re ≤
          (observableInsertionExpectation (A j) (ρ j) (localCommutatorObservable h X)).re := by
  obtain ⟨γ, hγ, hgap⟩ := exists_hamiltonian_chainTranslates_gap_of_eventual_kernel
    μ A hμ (fun j ↦ isNormal_of_hasComplementaryFixedPointGap_with_posDef (hP j) (hρ j))
    hDistinct h hh hker
  refine ⟨γ, hγ, hgap, ?_⟩
  intro j k X _ hcenter
  let N (n : ℕ) := (n + (R - 1) + k) + (R - 1 + n)
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => by dsimp [N]; omega) tendsto_id
  obtain ⟨ψ, hg, hu⟩ := (hP j).exists_eventually_unit_map_groundSpace (hρ j) N hN
  apply multiblock_localCommutator_gap_of_openInteraction_gap
    A ρ hP hρ hDistinct j h hh X hR hcenter ψ
  · filter_upwards [hN.eventually hker] with n hn
    rwa [map_groundSpace_toTensorFromBlocks_eq_iSup μ A hμ] at hn
  · exact Eventually.of_forall fun n => hgap (N n)
  · exact Eventually.of_forall hg
  · exact hu

/-- The same finite-chain constant bounds the local commutator patch in
each constructed quasi-local sector state, uniformly over positions and
centered observables. Source: Nachtergaele, arXiv:cond-mat/9410110,
Theorem 1.2, lines 933--947, and Section 6, lines 2649--2675. -/
theorem exists_pos_multiblock_quasiLocalCommutator_gap_of_eventual_kernel
    (μ : Fin b → ℂ) (A : ∀ i, MPTensor α (Fin (D i))) (hμ : ∀ i, μ i ≠ 0)
    (ρ : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℂ)
    (hP : ∀ i, Kraus.HasComplementaryFixedPointGap (A i) (ρ i)) (hρ : ∀ i, (ρ i).PosDef)
    (hDistinct : BlocksNotGaugePhaseEquiv A) {R : ℕ} (hR : 0 < R)
    (h : Matrix (Fin R → α) (Fin R → α) ℂ)
    (hh : h.PosSemidef)
    (hker : ∀ᶠ N : ℕ in atTop,
      LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
        ((groundSpace (toTensorFromBlocks (μ := μ) A) N).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) :
    let ω := fun j => quasiLocalExpectation (A j) (hP j).norm (hP j).fixedPoint_psd
      (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero
    ∃ γ : ℝ, 0 < γ ∧
      (∀ N : ℕ, ∀ z : ℂ, Module.End.HasEigenvalue
        (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) z →
          z = 0 ∨ (γ : ℂ) ≤ z) ∧
      ∀ (j : Fin b) (a : ℤ) {k : ℕ}
      (X : Matrix (Fin k → α) (Fin k → α) ℂ),
      0 < k → ω j (quasiLocalIntervalObservable α a k X) = 0 →
        γ * (ω j (star (quasiLocalIntervalObservable α a k X) *
          quasiLocalIntervalObservable α a k X)).re ≤
        (ω j (quasiLocalIntervalObservable α (a - ((R - 1 : ℕ) : ℤ))
          ((R - 1 + k) + (R - 1)) (localCommutatorObservable h X))).re := by
  dsimp only
  obtain ⟨γ, hγ, hfinite, hgap⟩ := exists_pos_multiblock_localCommutator_gap_of_eventual_kernel
    μ A hμ ρ hP hρ hDistinct hR h hh hker
  refine ⟨γ, hγ, hfinite, ?_⟩
  intro j a k X hk hcenter
  rw [quasiLocalExpectation_quasiLocalIntervalObservable] at hcenter
  rw [← map_star (quasiLocalIntervalObservable α a k) X, ← map_mul,
    quasiLocalExpectation_quasiLocalIntervalObservable,
    quasiLocalExpectation_quasiLocalIntervalObservable]
  exact hgap j X hk hcenter

end MPSTensor

end QuasiLocalEventualKernelGap
