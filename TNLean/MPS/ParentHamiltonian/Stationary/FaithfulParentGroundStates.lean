/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNT.Separation
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalParentGroundStateFace
public import TNLean.MPS.Transfer.Irreducible.Periodic
public import TNLean.QCA.State.BlockingStateTransport
import TNLean.MPS.ParentHamiltonian.Periodic.PeriodicSectorExpectations
import TNLean.MPS.CanonicalForm.NormalBlocks.ProjectorClosureDecomposition
import TNLean.MPS.CanonicalForm.Periodic.SectorNormalization
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicBlockedGroundSpace
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockedGroundSpaceTransport
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalGroundStateSupport

/-!
# Ground states of parent interactions for faithful stationary generators

A trace-preserving tensor with a positive-definite stationary matrix has a
finite reducing decomposition into irreducible periodic corners whose isometric
resolution identifies every finite MPS boundary space, including at length zero
(`exists_periodic_groundSpaceDecomposition_of_leftCanonical_of_posDef_fixedPoint`).
A positive interaction with eventual exact open kernels contains the generated
stationary state in its zero-energy face. For faithful normalized stationary
generators, a positive blocking length and a nonempty finite family of faithful
primitive tensors classify that whole face. Every zero-energy state is a convex
combination of their states transported to the original lattice, and every pure
zero-energy state is one such constituent. No translation invariance of a
competing state or purity of the generated state is assumed.

**Scope restriction (supplied faithful stationary generators):**
`exists_periodic_groundSpaceDecomposition_of_leftCanonical_of_posDef_fixedPoint`
and `exists_parentGroundStateFace_classification_of_leftCanonical_of_posDef_fixedPoint`
take a normalized tensor and a faithful stationary matrix as input.
Constructing minimal faithful generators from an arbitrary raw GVBS
boundary-limit presentation is formalized in `BoundaryLimitNormalization`,
`MinimalAuxiliaryAlgebra`, and `GVBSMinimalGenerators`; see
`docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex`.

Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1,
lines 907--925, Theorem 1.2, lines 933--947, Section 3, lines 1394--1483, and
the finite support spaces at lines 1724--1738; Wolf, Proposition 6.11 and
Theorem 6.13; DCCSP17, arXiv:1708.00029, Section 2.1.
-/

@[expose] public section

open MPTensor

open SpinChain Filter
open scoped Matrix MatrixOrder ComplexOrder Topology BigOperators
open ManyBody.Interaction (chainTranslates)

namespace MPSTensor

section FaithfulPeriodicGroundSpace

variable {α : Type*} [Fintype α] {D E : ℕ}

/-- Left-canonical normalization passes through an isometric intertwiner.
This is the trace-preserving compression identity used in DCCSP17,
arXiv:1708.00029, Section 2.1, equation eq:unital. -/
theorem _root_.MPTensor.IsLeftCanonical.of_isometry_intertwine
    {A : MPTensor α (Fin D)} (hA : IsLeftCanonical A)
    (B : MPTensor α (Fin E)) (V : Matrix (Fin D) (Fin E) ℂ)
    (hV : Vᴴ * V = 1) (hInt : ∀ i, A i * V = V * B i) :
    IsLeftCanonical B := by
  change (∑ i : α, (B i)ᴴ * B i) = 1
  have hGram (i : α) : (B i)ᴴ * B i = Vᴴ * ((A i)ᴴ * A i) * V := by
    have h := congrArg (fun T => Tᴴ * T) (hInt i)
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᴴ V (B i), hV, Matrix.one_mul] at h
    simpa only [Matrix.mul_assoc] using h.symm
  simp_rw [hGram]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hA, Matrix.mul_one, hV]

/-- Normalized generators with a faithful stationary matrix have a literal
periodic-sector presentation of every finite MPS support space. The isometries
and both intertwining directions are retained. No sector separation or
minimality is assumed. This is a consequence for supplied generating data in
Nachtergaele, arXiv:cond-mat/9410110, Section 3, lines 1394--1483, and the finite
support spaces at lines 1724--1738; it does not construct generators from a
GVBS boundary limit. -/
theorem exists_periodic_groundSpaceDecomposition_of_leftCanonical_of_posDef_fixedPoint
    [NeZero D] (A : MPTensor α (Fin D)) (hA : IsLeftCanonical A)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hFix : Kraus.mapLM A ρ = ρ) :
    ∃ r : ℕ, 0 < r ∧ ∃ (dim : Fin r → ℕ), (∀ j, 0 < dim j) ∧
      ∃ (B : ∀ j, MPTensor α (Fin (dim j)))
        (V : ∀ j, Matrix (Fin D) (Fin (dim j)) ℂ) (period : Fin r → ℕ),
        (∀ j, IsPeriodic (period j) (B j)) ∧
        (∀ j, (V j)ᴴ * V j = 1) ∧ (∑ j, V j * (V j)ᴴ) = 1 ∧
        (∀ i j, i ≠ j → (V i)ᴴ * V j = 0) ∧
        (∀ j i, A i * V j = V j * B j i) ∧
        (∀ j i, (V j)ᴴ * A i = B j i * (V j)ᴴ) ∧
        (∀ j i, B j i = (V j)ᴴ * A i * V j) ∧
        ∀ N, ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) =
          ((groundSpace (toTensorFromBlocks (μ := fun _ => 1) B) N).map (WithLp.linearEquiv 2 ℂ
              _).symm.toLinearMap) := by
  classical
  obtain ⟨r, dim, B, V, hdim, hiso, hsum, horth, hint, hco, hcorner, hirr, _hmpv⟩ :=
    exists_irreducible_blockDecomp_with_isometry_of_hasInvariantProjectorClosure A
      (hasInvariantProjectorClosure_of_leftCanonical_of_posDef_fixedPoint A hA hρ hFix)
  have hr : 0 < r := by
    by_contra hr
    have hzero : r = 0 := Nat.eq_zero_of_not_pos hr
    subst r
    simp at hsum
  let _ : ∀ j, NeZero (dim j) := fun j => ⟨Nat.ne_of_gt (hdim j)⟩
  have hperiod : ∀ j, ∃ m, IsPeriodic m (B j) := fun j =>
    exists_isPeriodic_of_irreducible_of_isLeftCanonical (B j) (hirr j)
      (hA.of_isometry_intertwine (B j) (V j) (hiso j) (hint j))
  choose period hperiod using hperiod
  refine ⟨r, hr, dim, hdim, B, V, period, hperiod, hiso, hsum, horth,
    hint, hco, hcorner, ?_⟩
  intro N
  rw [map_groundSpace_toTensorFromBlocks_eq_iSup _ B (fun _ => one_ne_zero)]
  exact map_groundSpace_eq_iSup_of_isometric_sector_resolution A B V hiso hsum hint N

end FaithfulPeriodicGroundSpace

variable {d D R : ℕ}

/-- Eventual exact open kernels imply zero local energy for the generated
stationary state. No primitivity, faithful matrix, or purity is required.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorems 1.1--1.2,
lines 907--947, and the local support spaces in Section 3. -/
theorem quasiLocalExpectation_mem_parentGroundStateFace_of_eventual_open_kernel
    [NeZero d] (A : MPSTensor d D) (hA : IsLeftCanonical A)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef)
    (hFix : Kraus.map A ρ = ρ) (htr : Matrix.trace ρ ≠ 0)
    (h : Matrix (Cfg d R) (Cfg d R) ℂ) (hR : 0 < R) (hh : h.PosSemidef)
    (hKernel : ∀ᶠ N in atTop, LinearMap.ker
      (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) = ((groundSpace A N).map
          (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
    quasiLocalExpectation A hA hρ hFix htr ∈ parentGroundStateFace h := by
  apply (mem_parentGroundStateFace_iff_groundSpace_support_of_eventual_kernel
    A h hR hh hKernel _).mpr
  exact ⟨quasiLocalExpectation_isState A hA hρ hFix htr,
    fun a N _hN => quasiLocalExpectation_groundSpaceProjection_eq_one A hA hρ hFix htr a N⟩

/-- Faithful normalized stationary generators determine a nonempty finite
primitive family after blocking. Its transported states are exactly the pure
zero-energy states of the supplied positive interaction; their convex hull
is the entire zero-energy state face. The original generated state belongs
to this face. Source: Nachtergaele, arXiv:cond-mat/9410110, Theorem 1.1,
lines 907--925, and Theorem 1.2, lines 933--947, in the supplied generating-data
setting. -/
theorem exists_parentGroundStateFace_classification_of_leftCanonical_of_posDef_fixedPoint
    [NeZero D] (A : MPSTensor d D) (hA : IsLeftCanonical A)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hFix : Kraus.map A ρ = ρ)
    (h : Matrix (Cfg d R) (Cfg d R) ℂ) (hR : 0 < R) (hh : h.PosSemidef)
    (hKernel : ∀ᶠ N in atTop, LinearMap.ker
      (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) = ((groundSpace A N).map
          (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) :
    let _ : NeZero d := ⟨hA.physDim_ne_zero⟩
    quasiLocalExpectation A hA hρ.posSemidef hFix (ne_of_gt hρ.trace_pos) ∈
      parentGroundStateFace h ∧
    ∃ (L : ℕ) (hL : 0 < L),
      let _ : NeZero L := ⟨Nat.ne_of_gt hL⟩
      ∃ (g : ℕ), 0 < g ∧ ∃ (bdim : Fin g → ℕ) (hdim : ∀ j, 0 < bdim j),
        let _ : ∀ j, NeZero (bdim j) := fun j => ⟨Nat.ne_of_gt (hdim j)⟩
        ∃ (B : ∀ j, MPTensor (Fin L → Fin d) (Fin (bdim j)))
          (σ : ∀ j, Matrix (Fin (bdim j)) (Fin (bdim j)) ℂ)
          (hP : ∀ j, Kraus.HasComplementaryFixedPointGap (B j) (σ j)),
          (∀ j, (σ j).PosDef) ∧ BlocksNotGaugePhaseEquiv B ∧
          (∀ N, ((groundSpace (Kraus.block A L) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)
              =
            ((groundSpace (toTensorFromBlocks (fun _ => 1) B) N).map (WithLp.linearEquiv 2 ℂ
                _).symm.toLinearMap)) ∧
          let ω := fun j => quasiLocalBlockingFunctional (Fin d) L
            (quasiLocalExpectation (B j) (hP j).norm (hP j).fixedPoint_psd
              (hP j).fixedPoint_is_fixed (hP j).trace_ne_zero)
          (∀ φ : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ,
            φ ∈ parentGroundStateFace h ↔ ∃ w : Fin g → ℝ,
              (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ φ = ∑ j, w j • ω j) ∧
          (∀ φ : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ,
            (φ ∈ parentGroundStateFace h ∧ IsPureQuasiLocalState (Fin d) φ) ↔
              ∃ j, φ = ω j) := by
  let _ : NeZero d := ⟨hA.physDim_ne_zero⟩
  have hOwn := quasiLocalExpectation_mem_parentGroundStateFace_of_eventual_open_kernel
    A hA hρ.posSemidef hFix (ne_of_gt hρ.trace_pos) h hR hh hKernel
  obtain ⟨b, _hb, dim, _hdim, C, _V, m, hPeriodic, _hV, _hSum, _hOrth,
    _hInt, _hCoInt, _hCorner, hGS⟩ :=
    exists_periodic_groundSpaceDecomposition_of_leftCanonical_of_posDef_fixedPoint
      A hA hρ hFix
  have hJointKernel := hKernel.mono fun N hN => hN.trans (hGS N)
  have hL : 0 < ∏ j, m j := Finset.prod_pos fun j _ => (hPeriodic j).period_pos
  obtain ⟨g, bdim, hdim, B, σ, hP, hσ, hDistinct, hJoint, hFace, hPure⟩ :=
    exists_parentGroundStateFace_classification_of_periodic_family
      (fun _ => 1) C (fun _ => one_ne_zero) m hPeriodic _ hL
      (fun j => Finset.dvd_prod_of_mem m (Finset.mem_univ j)) h hR hh hJointKernel
  let _ : NeZero (∏ j, m j) := ⟨Nat.ne_of_gt hL⟩
  let _ : ∀ j, NeZero (bdim j) := fun j => ⟨Nat.ne_of_gt (hdim j)⟩
  have hg : 0 < g := by
    obtain ⟨w, _hw, hSum, _hDecomp⟩ := (hFace _).mp hOwn
    by_contra hNot
    have hZero : g = 0 := Nat.eq_zero_of_not_pos hNot
    subst g
    simp at hSum
  refine ⟨hOwn, ∏ j, m j, hL, g, hg, bdim, hdim, B, σ, hP, hσ, hDistinct, ?_, hFace, hPure⟩
  intro N
  have hWords : ((groundSpace (Kraus.block A (∏ j, m j)) N).map (WithLp.linearEquiv 2 ℂ
      _).symm.toLinearMap) =
      ((groundSpace (Kraus.block (toTensorFromBlocks (fun _ => 1) C) (∏ j, m j)) N).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
    apply Submodule.map_injective_of_injective
      (blockedConfigLinearIsometryEquiv (α := Fin d) N (∏ j, m j)).injective
    rw [map_groundSpace_blockTensor_map, map_groundSpace_blockTensor_map, hGS (N * _)]
  exact hWords.trans (hJoint N)

end MPSTensor
