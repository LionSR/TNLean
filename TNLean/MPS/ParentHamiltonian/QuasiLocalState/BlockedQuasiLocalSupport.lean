/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.PrimitiveQuasiLocalUniqueness
import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalCommutatorLocality
import TNLean.MPS.ParentHamiltonian.BulkObservable.BoundaryCrossObservableCompression
import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import QICLean.Analysis.Order.PosSemidefCommute

/-!
# MPS support on aligned blocked intervals

A positive normalized quasi-local state is supported in every nonempty MPS
interval if and only if it is supported in the intervals aligned with a fixed
positive blocking length. Every interval is contained in an aligned one.
The universal restriction property of open-boundary MPS vectors makes the
larger ground projection a subprojection of the extended smaller projection.
Positivity then transfers support to the smaller interval.

No primitivity, translation invariance, or spectral-gap assumption is required.
These are support-space consequences of the blocking convention in
Nachtergaele, arXiv:cond-mat/9410110, Section 3, and the local ground-space
restriction property used in equation (3.12).
-/

@[expose] public section

open SpinChain
open scoped Matrix MatrixOrder ComplexOrder
open ManyBody (placeAlong chainWindow)
namespace MPSTensor
variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-- The ground projection placed on a contained window of the open chain fixes
the full open-boundary MPS ground projection. No injectivity is required.
Source: Nachtergaele, arXiv:cond-mat/9410110, equation (3.12), its
frustration-free restriction direction. -/
theorem placeAlong_chainWindow_groundSpaceProjection_mul
    (A : MPTensor α (Fin D)) {k N b : ℕ} (hb : b + k ≤ N) :
    placeAlong (X := fun _ ↦ α) (chainWindow b hb) (groundSpaceProjectionMatrix A k) *
      groundSpaceProjectionMatrix A N = groundSpaceProjectionMatrix A N := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (n := Fin N → α) (𝕜 := ℂ)) ?_
  rw [map_mul, groundSpaceProjectionMatrix, groundSpaceProjectionMatrix,
    StarAlgEquiv.apply_symm_apply]
  exact toEuclideanCLM_placeAlong_chainWindow_comp_groundSpaceProjection A hb

variable [Nonempty α]

/-- Support in an MPS interval implies support in every contained
interval. Positivity supplies the support-compression identity.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, finite-interval
support spaces and equation (3.12). -/
theorem quasiLocalState_groundSpaceProjection_eq_one_of_contained_interval
    (A : MPTensor α (Fin D)) (φ : QuasiLocalAlgebra α →L[ℂ] ℂ)
    (hφ : φ ∈ quasiLocalStateSpace α) (a : ℤ) {k N b : ℕ}
    (hb : b + k ≤ N)
    (hSupport : φ (quasiLocalIntervalObservable α a N
      (groundSpaceProjectionMatrix A N)) = 1) :
    φ (quasiLocalIntervalObservable α (a + (b : ℤ)) k
      (groundSpaceProjectionMatrix A k)) = 1 := by
  let p := groundSpaceProjectionMatrix A N
  let q := placeAlong (X := fun _ ↦ α) (chainWindow b hb) (groundSpaceProjectionMatrix A k)
  let f := intervalStateFunctional φ hφ.2.2 a N
  have hf : f p = f 1 := by
    simpa only [f, p, intervalStateFunctional_apply, map_one, hφ.2.1] using hSupport
  have hcomp := f.apply_projection_compression_eq p q
    (isStarProjection_groundSpaceProjectionMatrix A N).isSelfAdjoint.star_eq
    (isStarProjection_groundSpaceProjectionMatrix A N).isIdempotentElem hf
  have hpqp : p * q * p = p := by
    rw [mul_assoc, placeAlong_chainWindow_groundSpaceProjection_mul A hb,
      (isStarProjection_groundSpaceProjectionMatrix A N).isIdempotentElem]
  rw [hpqp] at hcomp
  simpa only [f, p, q, intervalStateFunctional_apply,
    quasiLocalIntervalObservable_placeAlong_chainWindow a N b _ hb]
    using hcomp.symm.trans hSupport
/-- Support in all nonempty original MPS intervals is equivalent to support
in the intervals aligned with any fixed positive blocking length. No
primitivity or translation invariance is assumed.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, the blocking
convention and finite-interval support spaces. -/
theorem quasiLocalState_groundSpaceProjection_eq_one_iff_aligned
    (A : MPTensor α (Fin D)) (φ : QuasiLocalAlgebra α →L[ℂ] ℂ)
    (hφ : φ ∈ quasiLocalStateSpace α) {L : ℕ} (hL : 0 < L) :
    (∀ (a : ℤ) (N : ℕ), 0 < N →
      φ (quasiLocalIntervalObservable α a N (groundSpaceProjectionMatrix A N)) = 1) ↔
    (∀ (a : ℤ) (N : ℕ), 0 < N →
      φ (quasiLocalIntervalObservable α (a * (L : ℤ)) (N * L)
        (groundSpaceProjectionMatrix A (N * L))) = 1) := by
  constructor
  · exact fun h a N hN => h (a * (L : ℤ)) (N * L) (Nat.mul_pos hN hL)
  · intro h a N hN
    let b := (a % (L : ℤ)).toNat
    have hb : ((b : ℕ) : ℤ) = a % (L : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg a (by exact_mod_cast (Nat.ne_of_gt hL)))
    have hpos : 0 < b + N := by omega
    have hSupport := quasiLocalState_groundSpaceProjection_eq_one_of_contained_interval
      A φ hφ ((a / (L : ℤ)) * (L : ℤ)) (Nat.le_mul_of_pos_right (b + N) hL)
      (h (a / (L : ℤ)) (b + N) hpos)
    simpa only [hb, Int.ediv_mul_add_emod] using hSupport
end MPSTensor
