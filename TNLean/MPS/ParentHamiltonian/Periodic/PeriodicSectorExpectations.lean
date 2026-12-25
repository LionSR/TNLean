/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.State.BlockingStateTransport
public import TNLean.MPS.CanonicalForm.BNT.Separation
public import QICLean.Kraus.BlockedConfiguration
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalParentGroundStateFace
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import TNLean.QCA.QuasiLocal.QuasiLocalTranslation
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableTranslationInvariance
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalCommutatorLocality
import TNLean.QCA.QuasiLocal.BlockingIntervalCoordinates
import TNLean.QCA.QuasiLocal.BlockingTranslation
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockFamilyPresentation
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalGroundStateSupport
import TNLean.MPS.ParentHamiltonian.Blocking.BlockedQuasiLocalFace

/-!
# Local expectations of periodic ground-state components

A normalized stationary MPS state on a chain of blocks becomes a state on the
original lattice by inverse blocking of observables. It is invariant under translations
by the block length. Aligned interval expectations are the original
blocked insertion formula. On an interval beginning inside a block, the
observable is first placed in a containing aligned interval and then reindexed
into block coordinates. This formula retains the position within a block.

The periodic-family ground-state classification therefore makes every pure
zero-energy state invariant under translation by a common multiple of the periods.
Neither one-site invariance nor minimality of the resulting period is asserted.

Source: Nachtergaele, arXiv:cond-mat/9410110, lines 825--836 (periodic states
and site grouping), Theorem 1.1, and Section 3, equations (3.1)--(3.2b).

**Scope restriction (tensor presentation):** The ground-state consequence
starts from supplied normalized periodic tensors and an eventual exact open
kernel. The passage from a general GVBS presentation to such tensors is described in
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.

It also contains the following results.

* `MPSTensor.exists_parentGroundStateFace_classification_of_periodic_family`:
  quasi-local ground states of finite periodic block families.
-/

@[expose] public section

open MPTensor

section PeriodicBlockFamilyGroundStates

/-!
## Quasi-local ground states of finite periodic block families

A finite weighted family of normalized periodic tensors, blocked by any positive
common multiple of the periods, admits an exact presentation of its blocked
boundary spaces by inequivalent primitive sectors with faithful invariant
matrices. If a positive
interaction of positive range has the original joint MPS space as its eventual
open-chain kernel, its entire zero-energy state face is the convex hull of the
primitive sector states transported to the original lattice. Its pure states
are exactly these transported states.

Periodicity derives the sector tensors, invariant matrices, and inequivalence.
The original family may be empty, in which case the state face is empty.
Competing states are not assumed translation invariant. No bound relating the
interaction range to an injectivity length is imposed. This result does not
assert existence of the interaction or a spectral gap.

Source: Nachtergaele, arXiv:cond-mat/9410110, Theorems 1.1--1.2,
lines 907--947, site grouping at lines 825--836, and Section 3;
DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary, lines 434--451.

**Scope restriction (periodic tensor families):** The theorem starts from an
explicit finite periodic MPS family. The passage from a general GVBS presentation
to such a family is described in
docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.
-/

open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators
open SpinChain
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {r R : ℕ} {dim : Fin r → ℕ}

private theorem sum_smul_mem_quasiLocalStateSpace {g : ℕ} {w : Fin g → ℝ}
    {ω : Fin g → (QuasiLocalAlgebra α →L[ℂ] ℂ)} (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j, w j = 1)
    (hω : ∀ j, ω j ∈ quasiLocalStateSpace α) : ∑ j, w j • ω j ∈ quasiLocalStateSpace α :=
  convex_quasiLocalStateSpace.sum_mem (fun j _ => hw j) hsum (fun j _ => hω j)

/-- A finite periodic family determines, after blocking by any positive common
multiple `L` of the periods, primitive faithful inequivalent sectors that
classify the whole zero-energy state face
and its pure states under the original eventual open-chain kernel identity.
The representative family may be empty. Translation invariance of a competing
state, supplied fixed-point matrices, and original sector inequivalence are
not assumed.

Source: Nachtergaele, arXiv:cond-mat/9410110, Theorems 1.1--1.2,
lines 907--947, the site grouping at lines 825--836, and Section 3;
DCCSP17, arXiv:1708.00029, Lemma lem:blocking-arbitrary, lines 434--451. -/
theorem exists_parentGroundStateFace_classification_of_periodic_family
    (μ : Fin r → ℂ) (A : ∀ j, MPTensor α (Fin (dim j))) (hμ : ∀ j, μ j ≠ 0)
    (m : Fin r → ℕ) (hPeriodic : ∀ j, IsPeriodic (m j) (A j))
    (L : ℕ) (hL : 0 < L) (hdiv : ∀ j, m j ∣ L)
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hR : 0 < R) (hh : h.PosSemidef)
    (hker : ∀ᶠ N : ℕ in Filter.atTop,
      LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
        ((groundSpace (toTensorFromBlocks μ A) N).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap)) :
      let _ : NeZero L := ⟨Nat.ne_of_gt hL⟩
      ∃ (g : ℕ) (bdim : Fin g → ℕ) (hdim : ∀ j, 0 < bdim j),
        let _ : ∀ j, NeZero (bdim j) := fun j => ⟨Nat.ne_of_gt (hdim j)⟩
        ∃ (B : ∀ j, MPTensor (Fin L → α) (Fin (bdim j)))
          (ρ : ∀ j, Matrix (Fin (bdim j)) (Fin (bdim j)) ℂ)
          (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (ρ j)),
          (∀ j, (ρ j).PosDef) ∧ BlocksNotGaugePhaseEquiv B ∧
          (∀ N, ((groundSpace (Kraus.block (toTensorFromBlocks μ A) L) N).map
              (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) =
            ((groundSpace (toTensorFromBlocks (fun _ => 1) B) N).map (WithLp.linearEquiv 2 ℂ
                _).symm.toLinearMap)) ∧
          let ω := fun j => quasiLocalBlockingFunctional α L
            (quasiLocalExpectation (B j) (hP j).norm (hP j).fixedPoint_psd
              (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero)
          (∀ φ : QuasiLocalAlgebra α →L[ℂ] ℂ,
            φ ∈ parentGroundStateFace h ↔ ∃ w : Fin g → ℝ,
              (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ φ = ∑ j, w j • ω j) ∧
          (∀ φ : QuasiLocalAlgebra α →L[ℂ] ℂ,
            (φ ∈ parentGroundStateFace h ∧ IsPureQuasiLocalState α φ) ↔
              ∃ j, φ = ω j) := by
  obtain ⟨g, bdim, hdim, B, ρ, hP, hρ, hDistinct, hJoint⟩ :=
    exists_primitive_blockFamilyPresentation_of_period_dvd μ A hμ m hPeriodic L hL hdiv
  let : NeZero L := ⟨Nat.ne_of_gt hL⟩
  let : ∀ j, NeZero (bdim j) := fun j => ⟨Nat.ne_of_gt (hdim j)⟩
  let ω := fun j => quasiLocalBlockingFunctional α L
    (quasiLocalExpectation (B j) (hP j).norm (hP j).fixedPoint_psd
      (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero)
  have hState : ∀ j, ω j ∈ quasiLocalStateSpace α := fun j =>
    (quasiLocalBlockingFunctional_mem_stateSpace_iff α L _).mpr
      (quasiLocalExpectation_isState (B j) (hP j).norm (hP j).fixedPoint_psd
        (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero)
  refine ⟨g, bdim, hdim, B, ρ, hP, hρ, hDistinct, hJoint, ?_, ?_⟩
  · refine fun φ => ⟨?_, ?_⟩
    · exact fun hφ =>
        (groundSpace_supported_iff_convex_combination_of_blocked_primitive_family
          (toTensorFromBlocks μ A) (fun _ => 1) B (fun _ => one_ne_zero)
          ρ hP hρ hDistinct hJoint φ hφ.1).mp
            ((mem_parentGroundStateFace_iff_groundSpace_support_of_eventual_kernel
              (toTensorFromBlocks μ A) h hR hh hker φ).mp hφ).2
    · rintro ⟨w, hw, hsum, hdecomp⟩
      have hφ : φ ∈ quasiLocalStateSpace α := hdecomp.symm ▸
        sum_smul_mem_quasiLocalStateSpace hw hsum hState
      exact (mem_parentGroundStateFace_iff_groundSpace_support_of_eventual_kernel
        (toTensorFromBlocks μ A) h hR hh hker φ).mpr ⟨hφ,
          (groundSpace_supported_iff_convex_combination_of_blocked_primitive_family
            (toTensorFromBlocks μ A) (fun _ => 1) B (fun _ => one_ne_zero)
            ρ hP hρ hDistinct hJoint φ hφ).mpr ⟨w, hw, hsum, hdecomp⟩⟩
  · refine fun φ => ⟨?_, ?_⟩
    · exact fun hφ =>
        (isPure_groundSpace_supported_iff_sector_of_blocked_primitive_family
          (toTensorFromBlocks μ A) (fun _ => 1) B (fun _ => one_ne_zero)
          ρ hP hρ hDistinct hJoint φ hφ.1.1).mp
            ⟨((mem_parentGroundStateFace_iff_groundSpace_support_of_eventual_kernel
              (toTensorFromBlocks μ A) h hR hh hker φ).mp hφ.1).2, hφ.2⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨hSupport, hPure⟩ :=
        (isPure_groundSpace_supported_iff_sector_of_blocked_primitive_family
          (toTensorFromBlocks μ A) (fun _ => 1) B (fun _ => one_ne_zero)
          ρ hP hρ hDistinct hJoint (ω j) (hState j)).mpr ⟨j, rfl⟩
      exact ⟨(mem_parentGroundStateFace_iff_groundSpace_support_of_eventual_kernel
        (toTensorFromBlocks μ A) h hR hh hker (ω j)).mpr ⟨hState j, hSupport⟩, hPure⟩
end MPSTensor

end PeriodicBlockFamilyGroundStates

section PeriodicSectorExpectations

open scoped Matrix MatrixOrder ComplexOrder BigOperators
open SpinChain
open SpinSystem (quasiLocalTranslation)
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {D L : ℕ} [NeZero L]

/-- A blocked stationary expectation is invariant under translations by
integer multiples of the block length. Source: Nachtergaele,
arXiv:cond-mat/9410110, lines 825--836. -/
theorem blockedQuasiLocalExpectation_quasiLocalTranslation
    (B : MPTensor (Fin L → α) (Fin D))
    (hTP : ∑ i, (B i)ᴴ * B i = 1) {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosSemidef) (hfix : Kraus.mapLM B ρ = ρ)
    (htr : Matrix.trace ρ ≠ 0) (b : ℤ) (X : QuasiLocalAlgebra α) :
    quasiLocalBlockingFunctional α L (quasiLocalExpectation B hTP hρ hfix htr)
        (quasiLocalTranslation ℤ α (b * L) X) =
      quasiLocalBlockingFunctional α L (quasiLocalExpectation B hTP hρ hfix htr) X := by
  simp only [quasiLocalBlockingFunctional_apply]
  have h := congrArg (quasiLocalBlocking α L).symm
    (quasiLocalBlocking_translation α L b ((quasiLocalBlocking α L).symm X))
  simp only [StarAlgEquiv.symm_apply_apply, StarAlgEquiv.apply_symm_apply] at h
  rw [← h]
  exact quasiLocalExpectation_quasiLocalTranslation B hTP hρ hfix htr b _

/-- On an aligned interval, the transported state is the blocked insertion
expectation after the exact configuration reindexing. Length zero is included.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 825--836 and
Section 3, equations (3.1)--(3.2b). -/
theorem blockedQuasiLocalExpectation_interval
    (B : MPTensor (Fin L → α) (Fin D))
    (hTP : ∑ i, (B i)ᴴ * B i = 1) {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosSemidef) (hfix : Kraus.mapLM B ρ = ρ)
    (htr : Matrix.trace ρ ≠ 0) (a : ℤ) (N : ℕ)
    (X : Matrix (Fin N → Fin L → α) (Fin N → Fin L → α) ℂ) :
    quasiLocalBlockingFunctional α L (quasiLocalExpectation B hTP hρ hfix htr)
      (quasiLocalIntervalObservable α (a * L) (N * L)
        (Matrix.reindex (Kraus.blockConfigEquiv α N L) (Kraus.blockConfigEquiv α N L) X)) =
      observableInsertionExpectation B ρ X := by
  rw [← quasiLocalBlocking_quasiLocalIntervalObservable,
    quasiLocalBlockingFunctional_apply, StarAlgEquiv.symm_apply_apply,
    quasiLocalExpectation_quasiLocalIntervalObservable]

/-- An interval observable has the blocked insertion expectation of its
nonwrapping placement in any containing aligned interval, reindexed into
block coordinates. The position inside a block remains explicit.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 825--836 and
Section 3, equations (3.1)--(3.2b). -/
theorem blockedQuasiLocalExpectation_window
    (B : MPTensor (Fin L → α) (Fin D))
    (hTP : ∑ i, (B i)ᴴ * B i = 1) {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hρ : ρ.PosSemidef) (hfix : Kraus.mapLM B ρ = ρ)
    (htr : Matrix.trace ρ ≠ 0) (a : ℤ) (N b : ℕ) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (hb : b + k ≤ N * L) :
    quasiLocalBlockingFunctional α L (quasiLocalExpectation B hTP hρ hfix htr)
      (quasiLocalIntervalObservable α (a * L + (b : ℤ)) k X) =
      observableInsertionExpectation B ρ
        (Matrix.reindex (Kraus.blockConfigEquiv α N L).symm (Kraus.blockConfigEquiv α N L).symm
          (ManyBody.placeAlong (X := fun _ ↦ α) (ManyBody.chainWindow b hb) X)) := by
  rw [← quasiLocalIntervalObservable_placeAlong_chainWindow (a * L) (N * L) b X hb]
  have h := blockedQuasiLocalExpectation_interval B hTP hρ hfix htr a N
    (Matrix.reindex (Kraus.blockConfigEquiv α N L).symm (Kraus.blockConfigEquiv α N L).symm
      (ManyBody.placeAlong (X := fun _ ↦ α) (ManyBody.chainWindow b hb) X))
  have hidx : Matrix.reindex (Kraus.blockConfigEquiv α N L) (Kraus.blockConfigEquiv α N L)
      (Matrix.reindex (Kraus.blockConfigEquiv α N L).symm (Kraus.blockConfigEquiv α N L).symm
        (ManyBody.placeAlong (X := fun _ ↦ α) (ManyBody.chainWindow b hb) X)) =
        ManyBody.placeAlong (X := fun _ ↦ α) (ManyBody.chainWindow b hb) X := by
    ext σ τ
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [hidx] at h
  exact h

/-- Every pure zero-energy state of a finite periodic tensor family is invariant
under translation by any positive common multiple of the periods. No one-site
invariance or minimal-period assertion is made.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1,
lines 907--930, and the grouping convention at lines 825--836. -/
theorem quasiLocalTranslation_eq_of_isPure_parentGroundState_of_periodic_family
    {r R : ℕ} {dim : Fin r → ℕ}
    (μ : Fin r → ℂ) (A : ∀ j, MPTensor α (Fin (dim j))) (hμ : ∀ j, μ j ≠ 0)
    (m : Fin r → ℕ) (hPeriodic : ∀ j, IsPeriodic (m j) (A j))
    (L : ℕ) (hL : 0 < L) (hdiv : ∀ j, m j ∣ L)
    (h : Matrix (Fin R → α) (Fin R → α) ℂ) (hR : 0 < R) (hh : h.PosSemidef)
    (hker : ∀ᶠ N : ℕ in Filter.atTop,
      LinearMap.ker (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
        ((groundSpace (toTensorFromBlocks μ A) N).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap))
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ parentGroundStateFace h)
    (hφpure : IsPureQuasiLocalState α φ) (b : ℤ) (X : QuasiLocalAlgebra α) :
    φ (quasiLocalTranslation ℤ α (b * L) X) = φ X := by
  obtain ⟨g, bdim, hdim, B, ρ, hP, hρ, hDistinct, hJoint, hConvex, hPure⟩ :=
    exists_parentGroundStateFace_classification_of_periodic_family μ A hμ m hPeriodic
      L hL hdiv h hR hh hker
  let : NeZero L := ⟨Nat.ne_of_gt hL⟩
  let : ∀ j, NeZero (bdim j) := fun j => ⟨Nat.ne_of_gt (hdim j)⟩
  obtain ⟨j, rfl⟩ := (hPure φ).mp ⟨hφ, hφpure⟩
  exact blockedQuasiLocalExpectation_quasiLocalTranslation (B j) (hP j).norm
    (hP j).fixedPoint_psd (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero b X

end MPSTensor

end PeriodicSectorExpectations
