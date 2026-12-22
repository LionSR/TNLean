/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BoundaryMap.MixedBoundaryGram
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalObservableInsertion
import QICLean.Kraus.MixedMap.Gap
import QICLean.Analysis.Norm.MatrixOperatorSpace
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Observable insertions between distinct MPS sectors

For two tensors, the rectangular insertion map of a local observable is
\(Y\mapsto\sum_{\sigma,\tau}X_{\sigma\tau}B_\tau Y A_\sigma^*\).
Its matrix entries give the observable pullback between the two boundary
maps. A strict mixed-transfer spectral radius implies that these pullbacks
decay when the free physical intervals grow.

These are intermediate distinct-sector estimates in the pure-GVBS argument
of Nachtergaele, arXiv:cond-mat/9410110, Lemma disjoint and lines 2649--2675.
They do not assert an infinite-volume spectral gap.
-/

open Filter
open scoped BigOperators Matrix Topology Matrix.Norms.Operator InnerProductSpace

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D₁ D₂ : ℕ}

/- Local shortcuts for the scalar-action continuity of Euclidean spaces and
rectangular matrices; without them these instances are re-synthesized through
the normed-space hierarchy at every continuous-linear-map coercion. -/
private local instance instContinuousSMulEuclidean {ι : Type*} [Finite ι] :
    ContinuousSMul ℂ (EuclideanSpace ℂ ι) :=
  letI := Fintype.ofFinite ι
  inferInstance

private local instance instContinuousSMulRectMatrix {m n : ℕ} :
    ContinuousSMul ℂ (Matrix (Fin m) (Fin n) ℂ) := inferInstance

/-- The rectangular transfer insertion between a bra tensor and a ket tensor.
Source: Nachtergaele, arXiv:cond-mat/9410110, Lemma disjoint, equations
ip--P12, with a local observable inserted in the physical contraction. -/
noncomputable def mixedPhysicalObservableTransfer
    (B : MPTensor α (Fin D₂)) (A : MPTensor α (Fin D₁)) (k : ℕ)
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) :
    Matrix (Fin D₂) (Fin D₁) ℂ →ₗ[ℂ] Matrix (Fin D₂) (Fin D₁) ℂ :=
  ∑ σ : (Fin k → α), ∑ τ : (Fin k → α), X τ σ •
    ((mulLeftLinearMap (n := Fin D₁) ℂ (Kraus.evalWord B (List.ofFn σ))).comp
      (mulRightLinearMap (l := Fin D₂) ℂ (Kraus.evalWord A (List.ofFn τ))ᴴ))

omit [DecidableEq α] in
/-- Explicit physical contraction defining the rectangular insertion. -/
theorem mixedPhysicalObservableTransfer_apply
    (B : MPTensor α (Fin D₂)) (A : MPTensor α (Fin D₁)) (k : ℕ)
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (Y : Matrix (Fin D₂) (Fin D₁) ℂ) :
    mixedPhysicalObservableTransfer B A k X Y =
      ∑ σ : (Fin k → α), ∑ τ : (Fin k → α),
        X τ σ • (Kraus.evalWord B (List.ofFn σ) * Y * (Kraus.evalWord A (List.ofFn τ))ᴴ) := by
  simp only [mixedPhysicalObservableTransfer, LinearMap.coe_sum, LinearMap.coe_smul,
    LinearMap.coe_comp, Finset.sum_apply, Pi.smul_apply, Function.comp_apply,
    mulRightLinearMap_apply, mulLeftLinearMap_apply, Matrix.mul_assoc]

omit [DecidableEq α] in
/-- The diagonal mixed insertion is the usual single-tensor insertion.
Source: Nachtergaele, arXiv:cond-mat/9410110, equations (3.1)--(3.2b). -/
theorem mixedPhysicalObservableTransfer_self {D : ℕ}
    (A : MPTensor α (Fin D)) (k : ℕ) (X : Matrix (Fin k → α) (Fin k → α) ℂ) :
    mixedPhysicalObservableTransfer A A k X = physicalObservableTransfer A k X := by
  classical
  exact LinearMap.ext fun Y ↦ by
      simp only [mixedPhysicalObservableTransfer_apply, physicalObservableTransfer_apply]

/-- Matrix-unit entries of a mixed physical observable pullback. Source:
Nachtergaele, arXiv:cond-mat/9410110, Lemma disjoint, equations ip--P12. -/
theorem inner_single_mixed_observable_groundSpaceMapES_single
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    (a b : Fin D₁) (c e : Fin D₂) :
    ⟪EuclideanSpace.single (b, a) 1,
      ((groundSpaceMapES A k).adjoint.comp
        ((Matrix.toEuclideanCLM (n := (Fin k → α)) (𝕜 := ℂ) X).comp
          (groundSpaceMapES B k))) (EuclideanSpace.single (e, c) 1)⟫_ℂ =
      mixedPhysicalObservableTransfer B A k X (Matrix.single c a 1) e b := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, ← Matrix.frobeniusEquivEuclidean_single,
      ← Matrix.frobeniusEquivEuclidean_single, groundSpaceMapES_frobeniusEquivEuclidean_apply,
      groundSpaceMapES_frobeniusEquivEuclidean_apply]
  change inner ℂ (WithLp.toLp 2 (groundSpaceMap A k (Matrix.single a b 1)))
    (Matrix.toEuclideanCLM (n := (Fin k → α)) (𝕜 := ℂ) X
      (WithLp.toLp 2 (groundSpaceMap B k (Matrix.single c e 1)))) = _
  rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp,
    mixedPhysicalObservableTransfer_apply, Finset.sum_comm]
  simp only [dotProduct, Matrix.mulVec, groundSpaceMap_apply, Matrix.trace_mul_single,
    MulOpposite.op_one, one_smul, Pi.star_apply, RCLike.star_def, mul_comm, Finset.mul_sum,
    mul_assoc, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.single_apply, ite_and,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Matrix.conjTranspose_apply, ite_mul, zero_mul, smul_eq_mul]

/-- Exact rectangular reshuffling of a mixed observable insertion into its
physical boundary pullback. Source: Nachtergaele, arXiv:cond-mat/9410110,
Lemma disjoint, equations ip--P12. -/
theorem adjoint_groundSpaceMapES_observable_groundSpaceMapES_eq_mixedTransfer
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) :
    (groundSpaceMapES A k).adjoint.comp
      ((Matrix.toEuclideanCLM (n := (Fin k → α)) (𝕜 := ℂ) X).comp (groundSpaceMapES B k)) =
      (Matrix.toEuclideanLin
        (fun (b, a) (e, c) ↦ mixedPhysicalObservableTransfer B A k X
          (Matrix.single c a 1) e b)).toContinuousLinearMap := by
  apply ContinuousLinearMap.coe_injective
  refine (EuclideanSpace.basisFun (Fin D₂ × Fin D₂) ℂ).toBasis.ext fun ⟨e, c⟩ ↦ ?_
  refine PiLp.ext fun ⟨b, a⟩ ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    LinearMap.coe_toContinuousLinearMap]
  change _ = ∑ j : Fin D₂ × Fin D₂,
    mixedPhysicalObservableTransfer B A k X (Matrix.single j.2 a 1) j.1 b *
      (EuclideanSpace.single (e, c) (1 : ℂ)) j
  simpa only [ContinuousLinearMap.toLinearMap_comp, EuclideanSpace.single, LinearMap.coe_comp,
    ContinuousLinearMap.coe_coe, Function.comp_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ContinuousLinearMap.comp_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul]
    using inner_single_mixed_observable_groundSpaceMapES_single A B X a b c e

/-- Inserting the identity gives the ordinary mixed transfer power. Source:
Nachtergaele, arXiv:cond-mat/9410110, Lemma disjoint, equation ip. -/
theorem mixedPhysicalObservableTransfer_one
    (B : MPTensor α (Fin D₂)) (A : MPTensor α (Fin D₁)) (k : ℕ) :
    mixedPhysicalObservableTransfer B A k (1 : Matrix (Fin k → α) (Fin k → α) ℂ) =
      Kraus.mixedMapLM B A ^ k := by
  classical
  apply LinearMap.ext
  simp only [mixedPhysicalObservableTransfer_apply, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Kraus.mixedMapLM_pow_apply, implies_true]

omit [DecidableEq α] in
/-- Concatenation of physical observables composes their rectangular insertion
maps. Source: Nachtergaele, arXiv:cond-mat/9410110, equations (3.1)--(3.2b),
the ordered transfer contraction underlying Lemma disjoint. -/
theorem mixedPhysicalObservableTransfer_appendObservable
    (B : MPTensor α (Fin D₂)) (A : MPTensor α (Fin D₁)) {k l : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (Z : Matrix (Fin l → α) (Fin l → α) ℂ) :
    mixedPhysicalObservableTransfer B A (k + l) (appendObservable X Z) =
      mixedPhysicalObservableTransfer B A k X * mixedPhysicalObservableTransfer B A l Z := by
  classical
  have hsum : ∀ f : (Fin (k + l) → α) → Matrix (Fin D₂) (Fin D₁) ℂ,
      ∑ σ, f σ = ∑ σ₁ : (Fin k → α), ∑ σ₂ : (Fin l → α), f (Fin.append σ₁ σ₂) :=
    fun f ↦ by
      rw [← (Fin.appendEquiv k l).sum_comp, Fintype.sum_prod_type]
      rfl
  refine LinearMap.ext fun Y ↦ ?_
  rw [mul_apply_eq_comp, mixedPhysicalObservableTransfer_apply, hsum]
  simp_rw [hsum, mixedPhysicalObservableTransfer_apply, appendObservable_append,
    List.ofFn_fin_append, Kraus.evalWord_append, Matrix.conjTranspose_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul, Matrix.mul_assoc]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- A fixed mixed insertion between free physical intervals is a sandwich of
mixed transfer powers. Source: Nachtergaele, arXiv:cond-mat/9410110,
Lemma disjoint and lines 2649--2675. -/
theorem mixedPhysicalObservableTransfer_bulkObservable
    (B : MPTensor α (Fin D₂)) (A : MPTensor α (Fin D₁)) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (ℓ r : ℕ) :
    mixedPhysicalObservableTransfer B A ((ℓ + k) + r) (bulkObservable X ℓ r) =
      (Kraus.mixedMapLM B A) ^ ℓ * mixedPhysicalObservableTransfer B A k X *
        (Kraus.mixedMapLM B A) ^ r := by
  rw [bulkObservable, mixedPhysicalObservableTransfer_appendObservable,
    mixedPhysicalObservableTransfer_appendObservable, mixedPhysicalObservableTransfer_one,
    mixedPhysicalObservableTransfer_one]

omit [DecidableEq α] in
/-- Strict mixed spectral radius implies operator-norm convergence of the
rectangular transfer powers. This is the finite-dimensional decay step in
Nachtergaele, arXiv:cond-mat/9410110, proof of Lemma disjoint. -/
theorem mixedMapLM_pow_tendsto_zero_of_spectralRadius_lt_one
    (B : MPTensor α (Fin D₂)) (A : MPTensor α (Fin D₁))
    (h : Kraus.mixedMapSpectralRadius B A < 1) :
    let Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin D₂) (Fin D₁) ℂ)
    Tendsto (fun n : ℕ ↦ Φ ((Kraus.mixedMapLM B A) ^ n)) atTop (nhds 0) := by
  exact ContinuousLinearMap.tendsto_of_tendsto_apply_of_finiteDimensional
    (fun Y ↦ Kraus.mixedMapLM_pow_tendsto_zero_of_spectralRadius_lt_one B A h Y)

omit [DecidableEq α] in
/-- Mixed observable sandwiches vanish when both free intervals grow and the
mixed spectral radius is strict. Source: Nachtergaele, arXiv:cond-mat/9410110,
Lemma disjoint and the distinct-sector estimates used in lines 2649--2675. -/
theorem mixedPhysicalObservableTransfer_sandwich_tendsto_zero
    (B : MPTensor α (Fin D₂)) (A : MPTensor α (Fin D₁))
    (h : Kraus.mixedMapSpectralRadius B A < 1) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ}
    (hℓ : Tendsto ℓ f atTop) (hr : Tendsto r f atTop) :
    let Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin D₂) (Fin D₁) ℂ)
    Tendsto (fun n ↦ Φ ((Kraus.mixedMapLM B A) ^ ℓ n *
      mixedPhysicalObservableTransfer B A k X * (Kraus.mixedMapLM B A) ^ r n)) f
      (nhds 0) := by
  classical
  let Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin D₂) (Fin D₁) ℂ)
  have hΦ (S T) : Φ (S * T) = Φ S * Φ T := map_mul Φ S T
  change Tendsto (fun n ↦ Φ ((Kraus.mixedMapLM B A) ^ ℓ n *
    mixedPhysicalObservableTransfer B A k X * (Kraus.mixedMapLM B A) ^ r n)) f (nhds 0)
  simpa only [hΦ, zero_mul, mul_zero, Function.comp_def] using
    (((mixedMapLM_pow_tendsto_zero_of_spectralRadius_lt_one B A h).comp hℓ).mul
      (tendsto_const_nhds (x := Φ (mixedPhysicalObservableTransfer B A k X)))).mul
        ((mixedMapLM_pow_tendsto_zero_of_spectralRadius_lt_one B A h).comp hr)

/-- The boundary pullback of an interior observable is the rectangular
reshuffling of its mixed transfer sandwich. Source: Nachtergaele,
arXiv:cond-mat/9410110, Lemma disjoint and lines 2649--2675. -/
theorem adjoint_groundSpaceMapES_bulkObservable_groundSpaceMapES_eq_mixedTransfer
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂)) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ) (ℓ r : ℕ) :
    (groundSpaceMapES A ((ℓ + k) + r)).adjoint.comp
      ((Matrix.toEuclideanCLM (n := (Fin ((ℓ + k) + r) → α)) (𝕜 := ℂ)
        (bulkObservable X ℓ r)).comp (groundSpaceMapES B ((ℓ + k) + r))) =
      (Matrix.toEuclideanLin (fun (b, a) (e, c) ↦
        ((Kraus.mixedMapLM B A) ^ ℓ * mixedPhysicalObservableTransfer B A k X *
          (Kraus.mixedMapLM B A) ^ r) (Matrix.single c a 1) e b)).toContinuousLinearMap := by
  rw [adjoint_groundSpaceMapES_observable_groundSpaceMapES_eq_mixedTransfer,
    mixedPhysicalObservableTransfer_bulkObservable]

/-- Strict mixed spectral radius makes the pullback of a fixed interior
observable vanish in operator norm as both free intervals grow. This is an
intermediate distinct-sector estimate in Nachtergaele,
arXiv:cond-mat/9410110, Lemma disjoint and lines 2649--2675. -/
theorem adjoint_groundSpaceMapES_bulkObservable_comp_tendsto_zero
    (A : MPTensor α (Fin D₁)) (B : MPTensor α (Fin D₂))
    (h : Kraus.mixedMapSpectralRadius B A < 1) {k : ℕ}
    (X : Matrix (Fin k → α) (Fin k → α) ℂ)
    {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ}
    (hℓ : Tendsto ℓ f atTop) (hr : Tendsto r f atTop) :
    Tendsto (fun n ↦ (groundSpaceMapES A ((ℓ n + k) + r n)).adjoint.comp
      ((Matrix.toEuclideanCLM (n := (Fin ((ℓ n + k) + r n) → α)) (𝕜 := ℂ)
        (bulkObservable X (ℓ n) (r n))).comp
          (groundSpaceMapES B ((ℓ n + k) + r n)))) f (nhds 0) := by
  let F n := (Kraus.mixedMapLM B A) ^ ℓ n * mixedPhysicalObservableTransfer B A k X *
    (Kraus.mixedMapLM B A) ^ r n
  let Φ := Module.End.toContinuousLinearMap (𝕜 := ℂ) (Matrix (Fin D₂) (Fin D₁) ℂ)
  have hF : Tendsto (fun n ↦ Φ (F n)) f (nhds 0) :=
    mixedPhysicalObservableTransfer_sandwich_tendsto_zero B A h X hℓ hr
  have hM : Tendsto (fun n ↦ fun (b, a) (e, c) ↦ F n (Matrix.single c a 1) e b) f
      (nhds (0 : Matrix (Fin D₁ × Fin D₁) (Fin D₂ × Fin D₂) ℂ)) := by
    refine tendsto_pi_nhds.mpr fun ⟨b, a⟩ ↦ tendsto_pi_nhds.mpr fun ⟨e, c⟩ ↦ ?_
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      ((LinearMap.toContinuousLinearMap
        ({ toFun := fun T => T (Matrix.single c a (1 : ℂ))
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          (Matrix (Fin D₂) (Fin D₁) ℂ →L[ℂ] Matrix (Fin D₂) (Fin D₁) ℂ) →ₗ[ℂ]
            Matrix (Fin D₂) (Fin D₁) ℂ)).continuous.tendsto 0 |>.comp hF) e) b
  let S : Matrix (Fin D₁ × Fin D₁) (Fin D₂ × Fin D₂) ℂ ≃ₗ[ℂ]
      (EuclideanSpace ℂ (Fin D₂ × Fin D₂) →L[ℂ] EuclideanSpace ℂ (Fin D₁ × Fin D₁)) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  have hlim := (S.toLinearMap.continuous_of_finiteDimensional.tendsto 0).comp hM
  rw [map_zero] at hlim
  exact hlim.congr fun n ↦
    (adjoint_groundSpaceMapES_bulkObservable_groundSpaceMapES_eq_mixedTransfer
      A B X (ℓ n) (r n)).symm

end MPSTensor
