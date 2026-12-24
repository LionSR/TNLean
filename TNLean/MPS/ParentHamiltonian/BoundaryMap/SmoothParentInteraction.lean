/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceGram
public import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonian
import QICLean.Analysis.Projection.SmoothRangeProjector
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GroundSpaceMapContinuity

/-!
# Differentiable families of parent interactions

If the entries of a tensor depend on a real parameter `n` times continuously differentiably, and the
tensor is injective on `L` sites, then the parent interaction on `L` sites is `n` times continuously
differentiable in the parameter. The interaction is the complement of the projection onto the range
of the boundary map, whose entries are polynomials in the entries of the tensor.
-/

@[expose] public section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ} {s : Set ℝ} {n : WithTop ℕ∞}

open scoped Matrix.Norms.L2Operator in
/-- A family of matrices is differentiable if its entries are. -/
theorem contDiffOn_matrix {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]
    {M : ℝ → Matrix p q ℂ} (hM : ∀ i j, ContDiffOn ℝ n (fun x ↦ M x i j) s) :
    ContDiffOn ℝ n M s := by
  let e : (p → q → ℂ) →ₗ[ℝ] Matrix p q ℂ :=
    { toFun := fun f ↦ Matrix.of f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (LinearMap.toContinuousLinearMap e).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hM i j)

omit [Fintype α] in
/-- The entries of a product of tensor letters are differentiable if the entries of the tensor
are. -/
theorem contDiffOn_evalWord_apply {A : ℝ → MPTensor α (Fin D)}
    (hA : ∀ i a b, ContDiffOn ℝ n (fun x ↦ A x i a b) s) (w : List α) (a b : Fin D) :
    ContDiffOn ℝ n (fun x ↦ Kraus.evalWord (A x) w a b) s := by
  induction w generalizing a with
  | nil => simpa only [Kraus.evalWord_nil] using contDiffOn_const
  | cons i w ih =>
    simp only [Kraus.evalWord_cons, Matrix.mul_apply]
    exact ContDiffOn.sum fun c _ ↦ (hA i a c).mul (ih c)

open scoped Matrix.Norms.Frobenius in
/-- The boundary map on `L` sites is differentiable if the entries of the tensor are. -/
theorem contDiffOn_groundSpaceMapES {A : ℝ → MPTensor α (Fin D)}
    (hA : ∀ i a b, ContDiffOn ℝ n (fun x ↦ A x i a b) s) (L : ℕ) :
    ContDiffOn ℝ n (fun x ↦ groundSpaceMapES (A x) L) s := by
  classical
  let e : ((Fin L → α) → Fin D → Fin D → ℂ) →ₗ[ℝ]
      (EuclideanSpace ℂ (Fin D × Fin D) →L[ℂ] EuclideanSpace ℂ (Fin L → α)) :=
    { toFun := fun f ↦ LinearMap.toContinuousLinearMap
        ((WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.toLinearMap.comp
          ((LinearMap.pi fun σ ↦ (Matrix.traceLinearMap (Fin D) ℂ ℂ).comp
            (LinearMap.mulLeft ℂ (Matrix.of (f σ)))).comp
            (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm.toLinearEquiv.toLinearMap))
      map_add' := fun f g ↦ by
        ext x σ
        simp [Matrix.trace, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        ext x σ
        simp [Matrix.trace, Matrix.mul_apply, Finset.mul_sum, mul_assoc] }
  have h : ContDiffOn ℝ n (fun x (σ : Fin L → α) (a b : Fin D) ↦
      (Kraus.evalWord (A x) (List.ofFn σ) a b : ℂ)) s :=
    contDiffOn_pi.mpr fun σ ↦ contDiffOn_pi.mpr fun a ↦ contDiffOn_pi.mpr fun b ↦
      contDiffOn_evalWord_apply hA (List.ofFn σ) a b
  exact (LinearMap.toContinuousLinearMap e).contDiff.comp_contDiffOn h

open scoped Matrix.Norms.Frobenius in
private theorem injective_groundSpaceMapES {A : MPTensor α (Fin D)} {L : ℕ}
    (hA : Kraus.IsNBlkInjective A L) : Function.Injective (groundSpaceMapES A L) :=
  (WithLp.linearEquiv 2 ℂ (NSiteSpace α L)).symm.injective.comp
    ((groundSpaceMap_injective_of_isNBlkInjective hA).comp
      (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm.injective)

open scoped Matrix.Norms.L2Operator in
/-- **A differentiable family of injective tensors has a differentiable family of parent
interactions.** -/
theorem contDiffOn_toMatrix'_parentInteraction [DecidableEq α] {A : ℝ → MPTensor α (Fin D)}
    (hA : ∀ i a b, ContDiffOn ℝ n (fun x ↦ A x i a b) s) {L : ℕ}
    (hinj : ∀ x ∈ s, Kraus.IsNBlkInjective (A x) L) :
    ContDiffOn ℝ n (fun x ↦ LinearMap.toMatrix' (parentInteraction (A x) L)) s := by
  have hproj := ContinuousLinearMap.contDiffOn_range_starProjection_of_injective
    (contDiffOn_groundSpaceMapES hA L) fun x hx ↦ injective_groundSpaceMapES (hinj x hx)
  let e : (EuclideanSpace ℂ (Fin L → α) →L[ℂ] EuclideanSpace ℂ (Fin L → α)) →ₗ[ℝ]
      Matrix (Fin L → α) (Fin L → α) ℂ :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap.restrictScalars ℝ
  have he (B : MPTensor α (Fin D)) : e (1 - (groundSpaceMapES B L).range.starProjection) =
      LinearMap.toMatrix' (parentInteraction B L) := by
    have h : (Matrix.toEuclideanCLM (n := Fin L → α) (𝕜 := ℂ)).symm
        (1 - (groundSpaceMapES B L).range.starProjection) =
        LinearMap.toMatrix' (parentInteraction B L) := by
      rw [StarAlgEquiv.symm_apply_eq, toEuclideanCLM_toMatrix'_parentInteraction]
      simp only [range_groundSpaceMapES]
    exact h
  exact ((LinearMap.toContinuousLinearMap e).contDiff.comp_contDiffOn
    ((contDiffOn_const (c := 1)).sub hproj)).congr fun x _ ↦ (he (A x)).symm

end MPSTensor
