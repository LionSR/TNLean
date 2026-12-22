/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Norm.FrobeniusHilbert
import QICLean.Channel.Choi.RectangularChoi
import QICLean.Analysis.Projection.InjectiveRangeProjector
import QICLean.Kraus.Transfer
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import TNLean.MPS.Tensor.GroundSpace.IntersectionProperty
import TNLean.MPS.Tensor.Words.WordSpan
import QICLean.Kraus.MixedMap.Basic

/-!
# Gram operators for MPS ground-space maps

This file realizes the boundary map \(\Gamma_L\) between finite-dimensional
Hilbert spaces and identifies its Gram operator with the exact reshuffling of
the Choi matrix of the iterated transfer map.
-/

open scoped Matrix

/-! ### Instances stated once

These instances follow from the general ones, but the search for them is long on the spaces of
this development (matrix algebras, Euclidean spaces, the quasi-local algebra) and is repeated at
every use of `map_sub`, `map_zero` or `LinearMap.toContinuousLinearMap`. With high priority they
are found at once. All of them are propositions, so no statement depends on the choice. -/

section InstanceShortcuts

variable {R M N : Type*} [Semiring R] [TopologicalSpace M] [AddCommMonoid M] [Module R M]
  [TopologicalSpace N] [AddCommMonoid N] [Module R N]

/-- Continuous linear maps are additive. -/
instance (priority := high) ContinuousLinearMap.addMonoidHomClass_shortcut :
    AddMonoidHomClass (M →L[R] N) M N :=
  SemilinearMapClass.instAddMonoidHomClass (σ := RingHom.id R) _

/-- Continuous linear maps preserve zero. -/
instance (priority := high) ContinuousLinearMap.zeroHomClass_shortcut :
    ZeroHomClass (M →L[R] N) M N :=
  AddMonoidHomClass.toZeroHomClass

end InstanceShortcuts

/-- Scalar multiplication is continuous on complex Euclidean spaces. Every use of
`LinearMap.toContinuousLinearMap` between Euclidean spaces asks for this fact; stated once
with high priority, it is found at once instead of after a long search. -/
instance (priority := high) EuclideanSpace.continuousSMul_complex {ι : Type*} [Finite ι] :
    ContinuousSMul ℂ (EuclideanSpace ℂ ι) :=
  have := Fintype.ofFinite ι
  inferInstance

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

section FrobeniusRealization

open scoped Matrix.Norms.Frobenius

/-- The operator form of the boundary map `groundSpaceMap A L`, used for the Hilbert-space
statements: \(\Gamma_L\) transported along the Frobenius identification of the virtual matrix
space with \(\ell^2(D \times D)\) and the identification of the physical configuration space
with \(\ell^2\). Its facts that are not about the Hilbert structure (adjoint, Gram operator,
range, inverse-Gram projection) are those of `groundSpaceMap A L`, read through
`groundSpaceMapES_frobeniusEquivEuclidean_apply`. -/
noncomputable def groundSpaceMapES (A : MPTensor α (Fin D)) (L : ℕ) :
    EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ] EuclideanSpace ℂ (Fin L → α) :=
  LinearMap.toContinuousLinearMap <|
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.toLinearMap.comp
      ((groundSpaceMap A L).comp
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm.toLinearEquiv.toLinearMap)

omit [DecidableEq α] in
/-- **The unfolding of `groundSpaceMapES`**: on the Frobenius image of a matrix it is the
boundary map `groundSpaceMap`. -/
@[simp]
theorem groundSpaceMapES_frobeniusEquivEuclidean_apply
    (A : MPTensor α (Fin D)) (L : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) :
    groundSpaceMapES A L (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) X) =
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm (groundSpaceMap A L X) := by
  change (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm
      (groundSpaceMap A L
        ((Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm
          (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) X))) = _
  rw [(Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm_apply_apply]

omit [DecidableEq α] in
/-- The Hilbert-space realization has exactly the physical local ground space
as its range. -/
theorem range_groundSpaceMapES (A : MPTensor α (Fin D)) (L : ℕ) :
    (groundSpaceMapES A L).range = ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ
        _).symm.toLinearMap) := by
  classical
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨X, rfl⟩ := (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).surjective x
    change (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm
      (groundSpaceMap A L X) ∈ ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)
    exact ⟨groundSpaceMap A L X, ⟨X, rfl⟩, rfl⟩
  · rintro ⟨ψ, ⟨X, rfl⟩, rfl⟩
    exact ⟨Matrix.frobeniusEquivEuclidean (Fin D) (Fin D) X,
      groundSpaceMapES_frobeniusEquivEuclidean_apply A L X⟩

omit [DecidableEq α] in
/-- If \(A\) is block-injective at length \(L\), the inverse-Gram range
projector of \(\Gamma_L^{\mathrm{ES}}\) is the orthogonal projector onto the
physical local ground space. This is the physical range projector, not the
virtual transfer fixed-point projector `fixedPointProj`; it does not assert an
overlapping-window estimate. -/
theorem injectiveRangeProjector_groundSpaceMapES_eq_starProjection
    (A : MPTensor α (Fin D)) (L : ℕ) (hInj : Kraus.IsNBlkInjective A L) :
    ContinuousLinearMap.injectiveRangeProjector (groundSpaceMapES A L)
      (show Function.Injective (groundSpaceMapES A L) from
        (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.injective.comp
          ((groundSpaceMap_injective_of_isNBlkInjective hInj).comp
            (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm.injective)) =
        ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection := by
  rw [ContinuousLinearMap.injectiveRangeProjector_eq_starProjection]
  exact congrArg (fun K : Submodule ℂ (EuclideanSpace ℂ (Fin L → α)) => K.starProjection)
    (range_groundSpaceMapES A L)

omit [DecidableEq α] in
/-- If \(L₀ > 0\), \(A\) is \(L₀\)-block injective, and \(L \ge L₀\), then
\[
  P_{G_L^{\mathrm{ES}}(A)} = \Gamma_L^{\mathrm{ES}}
    ((\Gamma_L^{\mathrm{ES}})^\dagger \Gamma_L^{\mathrm{ES}})^{-1}
    (\Gamma_L^{\mathrm{ES}})^\dagger.
\]
Here the inverse is `ContinuousLinearMap.inverseGram`. This is the physical
range projector, not the virtual `fixedPointProj`; it does not assert an
overlapping-window estimate. -/
theorem map_groundSpace_starProjection_eq_groundSpaceMapES_comp_inverseGram_comp_adjoint
    (A : MPTensor α (Fin D)) {L₀ L : ℕ} (hL₀ : 0 < L₀)
    (hInj : Kraus.IsNBlkInjective A L₀) (hL : L₀ ≤ L) :
    ((groundSpace A L).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap).starProjection =
      (groundSpaceMapES A L).comp
        ((ContinuousLinearMap.inverseGram (groundSpaceMapES A L)
          (show Function.Injective (groundSpaceMapES A L) from
            (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.injective.comp
              ((groundSpaceMap_injective_of_isNBlkInjective
                (Kraus.isNBlkInjective_of_le hL₀ hInj hL)).comp
                  (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm.injective))).comp
            (groundSpaceMapES A L).adjoint) := by
  classical
  exact (injectiveRangeProjector_groundSpaceMapES_eq_starProjection A L
    (Kraus.isNBlkInjective_of_le hL₀ hInj hL)).symm

end FrobeniusRealization

/-- The finite-dimensional Gram operator \(\Gamma_L^\dagger\Gamma_L\). -/
noncomputable def groundSpaceGram (A : MPTensor α (Fin D)) (L : ℕ) :
    EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D × Fin D) :=
  (groundSpaceMapES A L).adjoint.comp (groundSpaceMapES A L)

omit [DecidableEq α] in
/-- Matrix-unit entry of the MPS Gram operator.  The right-hand side is the
precise Choi reshuffling: it is not the Hilbert--Schmidt pairing with the
iterated transfer map. -/
theorem inner_single_groundSpaceGram_single_eq_rectangularChoi
    (A : MPTensor α (Fin D)) (L : ℕ) (a b c e : Fin D) :
    inner ℂ (EuclideanSpace.single (b, a) 1)
      (groundSpaceGram A L (EuclideanSpace.single (e, c) 1)) =
      Matrix.rectangularChoi ((Kraus.mapLM (ι := α) (n := Fin D) A) ^ L)
        (c, e) (a, b) := by
  classical
  rw [groundSpaceGram, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [← Matrix.frobeniusEquivEuclidean_single, ← Matrix.frobeniusEquivEuclidean_single,
    groundSpaceMapES_frobeniusEquivEuclidean_apply, groundSpaceMapES_frobeniusEquivEuclidean_apply]
  change inner ℂ
    (WithLp.toLp 2 (groundSpaceMap A L (Matrix.single a b 1)))
    (WithLp.toLp 2 (groundSpaceMap A L (Matrix.single c e 1))) = _
  rw [EuclideanSpace.inner_toLp_toLp, Matrix.rectangularChoi_apply,
    Kraus.mapLM_pow_apply]
  have hmul (W : Matrix (Fin D) (Fin D) ℂ) :
      ((W * Matrix.single c a 1 * Wᴴ : Matrix (Fin D) (Fin D) ℂ) e b) =
        W e c * star (W b a) := by
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  rw [show (∑ σ : Fin L → α,
      Kraus.evalWord A (List.ofFn σ) * Matrix.single c a 1 *
        (Kraus.evalWord A (List.ofFn σ))ᴴ) =
      ∑ σ ∈ (Finset.univ : Finset (Fin L → α)),
        Kraus.evalWord A (List.ofFn σ) * Matrix.single c a 1 *
          (Kraus.evalWord A (List.ofFn σ))ᴴ by rfl, Matrix.sum_apply]
  simp_rw [hmul]
  simp [groundSpaceMap_apply, Matrix.trace_mul_single, dotProduct]

omit [DecidableEq α] in
/-- The Gram operator of \(\Gamma_L\) equals the reshuffling of the Choi matrix
of the \(L\)-fold transfer map. -/
theorem groundSpaceGram_eq_gramReshuffle (A : MPTensor α (Fin D)) (L : ℕ) :
    groundSpaceGram A L = Matrix.gramReshuffle ((Kraus.mapLM A) ^ L) := by
  classical
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin D × Fin D) ℂ).toBasis.ext fun ⟨e, c⟩ => ?_
  apply PiLp.ext
  rintro ⟨b, a⟩
  have h := (inner_single_groundSpaceGram_single_eq_rectangularChoi A L a b c e).trans
    (Matrix.inner_single_gramReshuffle_single ((Kraus.mapLM A) ^ L) a b c e).symm
  simpa [PiLp.inner_apply] using h

end MPSTensor
