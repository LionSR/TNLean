/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableQuasiLocalState
public import TNLean.QCA.State.StateSpace
import TNLean.MPS.ParentHamiltonian.BulkObservable.BoundaryObservableCompression
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalCommutatorLocality
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalParentExpectation
import Mathlib.Analysis.CStarAlgebra.Hom
import QICLean.Analysis.Order.PosSemidefCommute
import QICLean.Analysis.Projection.MatrixStarProjection

/-!
# Uniqueness of the state supported in primitive MPS ground spaces

A positive functional supported in an orthogonal projection has the same
value on an observable and on its compression to that projection. For a
primitive MPS tensor, scalar compression on expanding intervals therefore
identifies every local expectation of a supported quasi-local state with
the MPS insertion expectation. Continuity then identifies the states on
the completed observable algebra. No translation invariance is assumed
of the competing state.

This is a uniqueness consequence of the primitive boundary convergence
used in Nachtergaele, arXiv:cond-mat/9410110, Section 3, lines 1380--1505,
and Section 6, lines 2649--2675. The argument concerns all normalized
positive continuous state functionals, rather than only invariant states.
The support-compression lemma is a general algebraic intermediate result.

## Purity of the primitive quasi-local MPS state

The constructed state has expectation one on every finite-interval MPS support
projection. Any two states occurring in a nontrivial convex decomposition
inherit these support constraints. Supported-state uniqueness for a primitive
tensor with a faithful invariant matrix therefore proves purity among all
states of the quasi-local algebra. Translation invariance of the constituents
is not assumed, and no finite-chain uniqueness is asserted.

Source: Nachtergaele, arXiv:cond-mat/9410110, lines 854--887 and 1469--1482,
and the local support discussion in Section 3.

**Scope restriction (primitive canonical data):** The result concerns the
trace-preserving primitive canonical data used to construct the state, taken
as supplied; the passage from a general GVBS presentation to such data is
recorded in docs/paper-gaps/nachtergaele96_infinite_volume_ground_projection.tex.
Classification of the full multiblock ground-state face is a separate assertion.
-/

@[expose] public section

section

open Filter
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

open SpinChain
open SpinSystem (quasiLocalObservable_localInclusion)
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The orthogonal projection onto the finite-chain MPS space in numbered
matrix coordinates. Source: Nachtergaele, arXiv:cond-mat/9410110,
Section 3, local support spaces after equation (3.6). -/
noncomputable def groundSpaceProjectionMatrix (A : MPTensor α (Fin D)) (N : ℕ) :
    Matrix (Fin N → α) (Fin N → α) ℂ :=
  (Matrix.toEuclideanCLM (n := Fin N → α) (𝕜 := ℂ)).symm
    ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection

/-- The matrix of the ground-space projection is self-adjoint and idempotent. -/
theorem isStarProjection_groundSpaceProjectionMatrix (A : MPTensor α (Fin D)) (N : ℕ) :
    IsStarProjection (groundSpaceProjectionMatrix A N) :=
  ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ
      _).symm.toLinearMap).isStarProjection_starProjectionMatrix

/-- The complementary ground-space projection annihilates exactly the ground space. -/
theorem toEuclideanLin_one_sub_groundSpaceProjectionMatrix_eq_zero_iff
    (B : MPTensor α (Fin D)) (N : ℕ)
    (v : EuclideanSpace ℂ (Fin N → α)) :
    Matrix.toEuclideanLin (1 - groundSpaceProjectionMatrix B N) v = 0 ↔
      v ∈ (groundSpace B N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap := by
  change Matrix.toEuclideanCLM (n := Fin N → α) (𝕜 := ℂ)
    (1 - groundSpaceProjectionMatrix B N) v = 0 ↔ _
  rw [map_sub, map_one, groundSpaceProjectionMatrix, StarAlgEquiv.apply_symm_apply, sub_apply,
    one_apply_eq_self, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

variable [Nonempty α]

/-- Placing a ground-space projection on a consecutive interval preserves
self-adjointness and idempotence. -/
theorem isStarProjection_quasiLocalIntervalObservable_groundSpaceProjectionMatrix
    (A : MPTensor α (Fin D)) (a : ℤ) (N : ℕ) :
    IsStarProjection (quasiLocalIntervalObservable α a N (groundSpaceProjectionMatrix A N)) :=
  (isStarProjection_groundSpaceProjectionMatrix A N).map (quasiLocalIntervalObservable α a N)

/-- Restriction of a functional nonnegative on squares to a numbered finite
interval, regarded as a positive complex-linear functional. -/
noncomputable def intervalStateFunctional
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ)
    (hpos : ∀ X, 0 ≤ φ (star X * X)) (a : ℤ) (N : ℕ) :
    Matrix (Fin N → α) (Fin N → α) ℂ →ₚ[ℂ] ℂ where
  toLinearMap := φ.toLinearMap.comp
    (quasiLocalIntervalObservable α a N).toAlgHom.toLinearMap
  monotone' := by
    apply (monotone_iff_map_nonneg
      (φ.toLinearMap.comp (quasiLocalIntervalObservable α a N).toAlgHom.toLinearMap)).mpr
    intro X hX
    obtain ⟨Y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX
    change 0 ≤ φ (quasiLocalIntervalObservable α a N (star Y * Y))
    simpa only [map_mul, map_star] using hpos (quasiLocalIntervalObservable α a N Y)

/-- The finite-interval positive restriction evaluates by the interval inclusion. -/
@[simp] theorem intervalStateFunctional_apply
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ)
    (hpos : ∀ X, 0 ≤ φ (star X * X)) (a : ℤ) (N : ℕ)
    (X : Matrix (Fin N → α) (Fin N → α) ℂ) :
    intervalStateFunctional φ hpos a N X = φ (quasiLocalIntervalObservable α a N X) := rfl

/-- The interval expectation is bounded by the matrix operator norm. -/
theorem norm_quasiLocalState_interval_le
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α)
    (a : ℤ) {N : ℕ} (X : Matrix (Fin N → α) (Fin N → α) ℂ) :
    ‖φ (quasiLocalIntervalObservable α a N X)‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin N → α) (𝕜 := ℂ) X‖ := by
  refine (φ.le_opNorm _).trans_eq ?_
  rw [hφ.1, one_mul, norm_quasiLocalIntervalObservable]
  exact NonUnitalStarAlgHom.norm_map CStarMatrix.ofMatrixStarAlgEquiv
    (EquivLike.injective _) X

/-- Support in a projection bounds an expectation error by the compressed operator defect. -/
theorem norm_quasiLocalState_interval_sub_le_projection_compression
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α)
    (a : ℤ) {N : ℕ} (p X Y : Matrix (Fin N → α) (Fin N → α) ℂ)
    (hp : IsStarProjection p) (hφp : φ (quasiLocalIntervalObservable α a N p) = 1) :
    ‖φ (quasiLocalIntervalObservable α a N X) -
      φ (quasiLocalIntervalObservable α a N Y)‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin N → α) (𝕜 := ℂ) (p * X * p - Y)‖ := by
  let f := intervalStateFunctional φ hφ.2.2 a N
  have hf : f p = f 1 := by simpa [f, hφ.2.1] using hφp
  have heq : φ (quasiLocalIntervalObservable α a N (p * X * p - Y)) =
      φ (quasiLocalIntervalObservable α a N X) -
        φ (quasiLocalIntervalObservable α a N Y) := by
    change f (p * X * p - Y) = f X - f Y
    rw [map_sub, PositiveLinearMap.apply_projection_compression_eq f p X
      hp.isSelfAdjoint.star_eq hp.isIdempotentElem hf]
  rw [← heq]
  exact norm_quasiLocalState_interval_le φ hφ a (p * X * p - Y)

/-- A state supported in an interval projection differs from a scalar by at
most the norm of the corresponding compressed scalar defect. This estimate
requires no translation invariance. -/
theorem norm_quasiLocalState_interval_sub_scalar_le_projection_compression
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α)
    (a : ℤ) {N : ℕ} (p X : Matrix (Fin N → α) (Fin N → α) ℂ)
    (hp : IsStarProjection p) (hφp : φ (quasiLocalIntervalObservable α a N p) = 1)
    (c : ℂ) :
    ‖φ (quasiLocalIntervalObservable α a N X) - c‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin N → α) (𝕜 := ℂ) (p * X * p - c • p)‖ := by
  simpa only [map_smul, hφp, smul_eq_mul, mul_one] using
    norm_quasiLocalState_interval_sub_le_projection_compression φ hφ a p X (c • p) hp hφp

end MPSTensor

namespace Kraus.HasComplementaryFixedPointGap

open MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {D : ℕ}

set_option linter.style.longLine false in
/-- Every normalized positive state supported in all finite-interval primitive
MPS spaces has the prescribed insertion expectations on every local interval.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3 and the boundary
convergence argument in Section 6, lines 2649--2675. -/
theorem _root_.TNLean.MPS.ParentHamiltonian.quasiLocalState_interval_eq_insertion_of_groundSpace_support
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef)
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α)
    (hSupport : ∀ (a : ℤ) (N : ℕ),
      φ (quasiLocalIntervalObservable α a N (groundSpaceProjectionMatrix A N)) = 1)
    (a : ℤ) {k : ℕ} (X : Matrix (Fin k → α) (Fin k → α) ℂ) :
    φ (quasiLocalIntervalObservable α a k X) = observableInsertionExpectation A ρ X := by
  have hlim := hP.bulkObservable_groundSpace_compression_tendsto_scalar hρ X
    (ℓ := id) (r := id) tendsto_id tendsto_id
  have hbound (n : ℕ) :
      ‖φ (quasiLocalIntervalObservable α a k X) - observableInsertionExpectation A ρ X‖ ≤
        ‖((groundSpace A ((n + k) + n)).map (WithLp.linearEquiv 2 ℂ
            _).symm.toLinearMap).starProjection.comp
          ((Matrix.toEuclideanCLM (n := Fin ((n + k) + n) → α) (𝕜 := ℂ)
            (bulkObservable X n n)).comp ((groundSpace A ((n + k) + n)).map (WithLp.linearEquiv 2 ℂ
                _).symm.toLinearMap).starProjection) -
          observableInsertionExpectation A ρ X •
            ((groundSpace A ((n + k) + n)).map (WithLp.linearEquiv 2 ℂ
                _).symm.toLinearMap).starProjection‖ := by
    have h := norm_quasiLocalState_interval_sub_scalar_le_projection_compression
      φ hφ (a - n) (groundSpaceProjectionMatrix A ((n + k) + n))
      (bulkObservable X n n) (isStarProjection_groundSpaceProjectionMatrix A _)
      (hSupport (a - n) _) (observableInsertionExpectation A ρ X)
    simpa only [quasiLocalIntervalObservable_bulkObservable, groundSpaceProjectionMatrix,
      map_sub, map_mul, _root_.map_smul, StarAlgEquiv.apply_symm_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using h
  have hzero := squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall hbound) hlim
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (tendsto_nhds_unique tendsto_const_nhds hzero))

/-- A primitive MPS state is the unique normalized positive quasi-local state
supported in its finite-interval MPS spaces. The competing state need not be
translation invariant. Source: Nachtergaele, arXiv:cond-mat/9410110,
Section 3, lines 1469--1490, and Section 6, lines 2649--2675. -/
theorem _root_.TNLean.MPS.ParentHamiltonian.eq_quasiLocalExpectation_of_groundSpace_support
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef)
    (φ : QuasiLocalAlgebra α →L[ℂ] ℂ) (hφ : φ ∈ quasiLocalStateSpace α)
    (hSupport : ∀ (a : ℤ) (N : ℕ),
      φ (quasiLocalIntervalObservable α a N (groundSpaceProjectionMatrix A N)) = 1) :
    φ = quasiLocalExpectation A hP.norm hP.fixedPoint_psd
      hP.fixedPoint_is_fixed hP.trace_ne_zero := by
  apply (localMPSState A hP.norm hP.fixedPoint_psd
    hP.fixedPoint_is_fixed hP.trace_ne_zero).quasiLocalFunctional_unique φ
  intro Λ X
  change φ (quasiLocalObservable α Λ X) = localObservableExpectation A ρ Λ X
  unfold localObservableExpectation
  dsimp only [LinearMap.comp_apply, observableInsertionExpectationₗ]
  change φ (quasiLocalObservable α Λ X) = observableInsertionExpectation A ρ _
  rw [← TNLean.MPS.ParentHamiltonian.quasiLocalState_interval_eq_insertion_of_groundSpace_support
    hP hρ φ hφ hSupport
    (-((Λ.sup Int.natAbs : ℕ) : ℤ))]
  simp only [quasiLocalIntervalObservable_apply, LinearEquiv.coe_toLinearMap,
    AlgEquiv.coe_toLinearEquiv, StarAlgEquiv.coe_toAlgEquiv, AlgHom.toLinearMap_apply,
    StarAlgHom.coe_toAlgHom,
    StarAlgEquiv.symm_apply_apply, quasiLocalObservable_localInclusion]

end Kraus.HasComplementaryFixedPointGap

end

section

open scoped Matrix ComplexOrder BigOperators
open SpinChain

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {D : ℕ}

/-- The state generated by `A` has expectation one on the interval support projection of every
tensor whose local spaces contain those of `A`. Source: Nachtergaele,
arXiv:cond-mat/9410110, Theorem 1.1 and equations (3.1)--(3.2b). -/
theorem quasiLocalExpectation_groundSpaceProjection_eq_one_of_le {E : ℕ}
    (A : MPTensor α (Fin D)) (B : MPTensor α (Fin E)) (hTP : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef)
    (hfix : Kraus.mapLM A ρ = ρ) (htr : Matrix.trace ρ ≠ 0) (a : ℤ) (N : ℕ)
    (hle : (groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap ≤
      (groundSpace B N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) :
    quasiLocalExpectation A hTP hρ hfix htr
      (quasiLocalIntervalObservable α a N (groundSpaceProjectionMatrix B N)) = 1 := by
  have hzero := quasiLocalExpectation_interval_eq_zero_of_map_groundSpace_le_ker
    A hTP hρ hfix htr a (1 - groundSpaceProjectionMatrix B N) fun v hv =>
      (toEuclideanLin_one_sub_groundSpaceProjectionMatrix_eq_zero_iff B N v).mpr (hle hv)
  rw [map_sub, map_one, map_sub,
    (quasiLocalExpectation_isState A hTP hρ hfix htr).2.1] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- Every interval support projection has expectation one in the constructed
state. Primitivity is not required. Source: Nachtergaele,
arXiv:cond-mat/9410110, Theorem 1.1 and equations (3.1)--(3.2b). -/
theorem quasiLocalExpectation_groundSpaceProjection_eq_one
    (A : MPTensor α (Fin D)) (hTP : ∑ i, (A i)ᴴ * A i = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef)
    (hfix : Kraus.mapLM A ρ = ρ) (htr : Matrix.trace ρ ≠ 0)
    (a : ℤ) (N : ℕ) :
    quasiLocalExpectation A hTP hρ hfix htr
      (quasiLocalIntervalObservable α a N (groundSpaceProjectionMatrix A N)) = 1 :=
  quasiLocalExpectation_groundSpaceProjection_eq_one_of_le A A hTP hρ hfix htr a N le_rfl

/-- A trace-preserving primitive tensor with a faithful invariant matrix
determines a pure state of the quasi-local algebra. Extremality is taken
among all states, with no translation-invariance restriction.
Source: Nachtergaele, arXiv:cond-mat/9410110, lines 1469--1482
and Section 3. -/
theorem _root_.TNLean.MPS.ParentHamiltonian.isPureQuasiLocalState_quasiLocalExpectation
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) :
    IsPureQuasiLocalState α
      (quasiLocalExpectation A hP.norm hP.fixedPoint_psd
        hP.fixedPoint_is_fixed hP.trace_ne_zero) := by
  refine isPureQuasiLocalState_of_unique_supported_state _
    (quasiLocalExpectation_isState A hP.norm hP.fixedPoint_psd
      hP.fixedPoint_is_fixed hP.trace_ne_zero)
    (fun i : ℤ × ℕ => quasiLocalIntervalObservable α i.1 i.2
      (groundSpaceProjectionMatrix A i.2))
    (fun i => isStarProjection_quasiLocalIntervalObservable_groundSpaceProjectionMatrix
      A i.1 i.2)
    (fun i => quasiLocalExpectation_groundSpaceProjection_eq_one A hP.norm
      hP.fixedPoint_psd hP.fixedPoint_is_fixed hP.trace_ne_zero i.1 i.2) ?_
  intro φ hφ hSupport
  exact TNLean.MPS.ParentHamiltonian.eq_quasiLocalExpectation_of_groundSpace_support hP hρ φ hφ
    (fun a N => hSupport (a, N))

end MPSTensor

end
