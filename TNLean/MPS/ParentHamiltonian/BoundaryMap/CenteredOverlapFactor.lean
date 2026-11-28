/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BoundaryMap.GramConvergence
import TNLean.MPS.ParentHamiltonian.BoundaryMap.ProjectorCancellation
import TNLean.MPS.ParentHamiltonian.BoundaryMap.TailVirtualGram

/-!
# Direct-sum factors for the centered overlap residual

This file defines the two boundary multiplications in the centered overlapping
Gram as maps into a common direct sum indexed by a prefix and one final site.
Their norms are controlled by the corresponding virtual word maps without a
factor depending on the number of prefix configurations.  The construction and
factorization are exact algebraic consequences of the boundary-map formulas.

## Main definitions

* `MPSTensor.c3LeftOverlapFactorES` and `MPSTensor.c3RightOverlapFactorES` are the two common
  direct-sum factors.
* `MPSTensor.c3CenteredVirtualResidualES` is the centered virtual residual in the
  tail-after-left overlap orientation.
* `MPSTensor.wholeIncrementLeftOverlapFactorES` and
  `MPSTensor.wholeIncrementRightOverlapFactorES` are the corresponding factors for a
  whole suffix increment.
* `MPSTensor.wholeIncrementCenteredResidualES` is the whole-increment centered residual.

## Main results

* `MPSTensor.c3LeftOverlapFactorES_norm_le` and
  `MPSTensor.c3RightOverlapFactorES_norm_le` give
  bounds uniform in the spectator configuration type.
* `MPSTensor.c3_centeredVirtualResidualES_eq_overlapFactors` factors the centered
  overlapping Gram through its finite Gram error.
* `MPSTensor.c3_centeredVirtualResidualES_norm_le` is the resulting operator-norm bound.
* `Kraus.HasComplementaryFixedPointGap.c3_centeredVirtualResidualES_norm_sq_le_geometric` gives the
  squared geometric estimate, uniformly in the prefix length.
* `MPSTensor.wholeIncrementCenteredResidualES_eq_overlapFactors` gives the exact
  whole-increment centered factorization.
* `MPSTensor.wholeIncrementLeftOverlapFactorES_norm_le` and
  `MPSTensor.wholeIncrementRightOverlapFactorES_norm_le` bound its two factors.
* `MPSTensor.wholeIncrementCenteredResidualES_norm_le_of_leftCanonical` and
  `Kraus.HasComplementaryFixedPointGap.wholeIncrementCenteredResidualES_norm_le` remove the
  whole-increment left prefactor under left-canonical normalization.
-/

open scoped ComplexOrder Matrix Matrix.Norms.Frobenius

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### Whole-increment centered overlap -/

/-- The left direct-sum factor for a suffix increment of length \(Q\). -/
noncomputable def wholeIncrementLeftOverlapFactorES
    (A : MPTensor α (Fin D)) (K Q : ℕ) :
    BoundaryFamilySpace (D := D) (Fin K → α) →L[ℂ]
      BoundaryFamilySpace (D := D) ((Fin K → α) × (Fin Q → α)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun sp =>
        leftVirtualMapES A Q (boundaryFamilyFiber (D := D) x sp.1.1) (sp.1.2, sp.2)
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ⟨⟨u, j⟩, p⟩
        change leftVirtualMapES A Q
          (boundaryFamilyFiber (D := D) (x + y) u) (j, p) = _
        rw [show boundaryFamilyFiber (D := D) (x + y) u =
            boundaryFamilyFiber (D := D) x u + boundaryFamilyFiber (D := D) y u by
          apply PiLp.ext
          intro q
          rfl, map_add]
        rfl
      map_smul' := by
        intro c x
        apply PiLp.ext
        rintro ⟨⟨u, j⟩, p⟩
        change leftVirtualMapES A Q
          (boundaryFamilyFiber (D := D) (c • x) u) (j, p) = _
        rw [show boundaryFamilyFiber (D := D) (c • x) u =
            c • boundaryFamilyFiber (D := D) x u by
          apply PiLp.ext
          intro q
          rfl, map_smul]
        rfl }

/-- The right direct-sum factor for a suffix increment of length \(Q\). -/
noncomputable def wholeIncrementRightOverlapFactorES
    (A : MPTensor α (Fin D)) (K Q : ℕ) :
    BoundaryFamilySpace (D := D) (Fin Q → α) →L[ℂ]
      BoundaryFamilySpace (D := D) ((Fin K → α) × (Fin Q → α)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun sp =>
        tailVirtualMapES A K (boundaryFamilyFiber (D := D) y sp.1.2) (sp.1.1, sp.2)
      map_add' := by
        intro x y
        apply PiLp.ext
        rintro ⟨⟨u, j⟩, p⟩
        change tailVirtualMapES A K
          (boundaryFamilyFiber (D := D) (x + y) j) (u, p) = _
        rw [show boundaryFamilyFiber (D := D) (x + y) j =
            boundaryFamilyFiber (D := D) x j + boundaryFamilyFiber (D := D) y j by
          apply PiLp.ext
          intro q
          rfl, map_add]
        rfl
      map_smul' := by
        intro c x
        apply PiLp.ext
        rintro ⟨⟨u, j⟩, p⟩
        change tailVirtualMapES A K
          (boundaryFamilyFiber (D := D) (c • x) j) (u, p) = _
        rw [show boundaryFamilyFiber (D := D) (c • x) j =
            c • boundaryFamilyFiber (D := D) x j by
          apply PiLp.ext
          intro q
          rfl, map_smul]
        rfl }

omit [DecidableEq α] in
@[simp]
theorem boundaryFamilyEquiv_wholeIncrementLeftOverlapFactorES_apply
    (A : MPTensor α (Fin D)) (K Q : ℕ)
    (x : BoundaryFamilySpace (D := D) (Fin K → α))
    (u : (Fin K → α)) (j : (Fin Q → α)) :
    boundaryFamilyEquiv (D := D) ((Fin K → α) × (Fin Q → α))
        (wholeIncrementLeftOverlapFactorES A K Q x) (u, j) =
      Kraus.evalWord A (List.ofFn j) *
        boundaryFamilyEquiv (D := D) (Fin K → α) x u := by
  classical
  apply (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).injective
  rw [← boundaryFamilyFiber_eq_frobeniusEquivEuclidean]
  calc
    boundaryFamilyFiber (D := D) (wholeIncrementLeftOverlapFactorES A K Q x) (u, j) =
        boundaryFamilyFiber (D := D)
          (leftVirtualMapES A Q (boundaryFamilyFiber (D := D) x u)) j := by
      apply PiLp.ext
      intro p
      rfl
    _ = Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
        (boundaryFamilyEquiv (D := D) (Fin Q → α)
          (leftVirtualMapES A Q (boundaryFamilyFiber (D := D) x u)) j) :=
      boundaryFamilyFiber_eq_frobeniusEquivEuclidean _ _
    _ = _ := by
      rw [boundaryFamilyEquiv_leftVirtualMapES_apply,
        boundaryFamilyFiber_eq_frobeniusEquivEuclidean,
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm_apply_apply]

omit [DecidableEq α] in
@[simp]
theorem boundaryFamilyEquiv_wholeIncrementRightOverlapFactorES_apply
    (A : MPTensor α (Fin D)) (K Q : ℕ)
    (y : BoundaryFamilySpace (D := D) (Fin Q → α))
    (u : (Fin K → α)) (j : (Fin Q → α)) :
    boundaryFamilyEquiv (D := D) ((Fin K → α) × (Fin Q → α))
        (wholeIncrementRightOverlapFactorES A K Q y) (u, j) =
      boundaryFamilyEquiv (D := D) (Fin Q → α) y j *
        Kraus.evalWord A (List.ofFn u) := by
  classical
  apply (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).injective
  rw [← boundaryFamilyFiber_eq_frobeniusEquivEuclidean]
  calc
    boundaryFamilyFiber (D := D) (wholeIncrementRightOverlapFactorES A K Q y) (u, j) =
        boundaryFamilyFiber (D := D)
          (tailVirtualMapES A K (boundaryFamilyFiber (D := D) y j)) u := by
      apply PiLp.ext
      intro p
      rfl
    _ = Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)
        (boundaryFamilyEquiv (D := D) (Fin K → α)
          (tailVirtualMapES A K (boundaryFamilyFiber (D := D) y j)) u) :=
      boundaryFamilyFiber_eq_frobeniusEquivEuclidean _ _
    _ = _ := by
      rw [boundaryFamilyEquiv_tailVirtualMapES_apply,
        boundaryFamilyFiber_eq_frobeniusEquivEuclidean,
        (Matrix.frobeniusEquivEuclidean (Fin D) (Fin D)).symm_apply_apply]

omit [DecidableEq α] in
/-- The arbitrary-increment left factor has no spectator-cardinality loss. -/
theorem wholeIncrementLeftOverlapFactorES_norm_le
    (A : MPTensor α (Fin D)) (K Q : ℕ) :
    ‖wholeIncrementLeftOverlapFactorES A K Q‖ ≤ ‖leftVirtualMapES A Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc
    ∑ sp : ((Fin K → α) × (Fin Q → α)) × (Fin D × Fin D),
        ‖wholeIncrementLeftOverlapFactorES A K Q x sp‖ ^ 2 =
        ∑ u : (Fin K → α), ‖leftVirtualMapES A Q
          (boundaryFamilyFiber (D := D) x u)‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
      rfl
    _ ≤ ∑ u : (Fin K → α),
        (‖leftVirtualMapES A Q‖ * ‖boundaryFamilyFiber (D := D) x u‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro u _
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
          (ContinuousLinearMap.le_opNorm _ _)
    _ = ‖leftVirtualMapES A Q‖ ^ 2 *
        ∑ sp : (Fin K → α) × (Fin D × Fin D), ‖x sp‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [boundaryFamilyFiber, Finset.mul_sum]

omit [DecidableEq α] in
/-- The arbitrary-increment right factor has no spectator-cardinality loss. -/
theorem wholeIncrementRightOverlapFactorES_norm_le
    (A : MPTensor α (Fin D)) (K Q : ℕ) :
    ‖wholeIncrementRightOverlapFactorES A K Q‖ ≤ ‖tailVirtualMapES A K‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  rw [← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  calc
    ∑ sp : ((Fin K → α) × (Fin Q → α)) × (Fin D × Fin D),
        ‖wholeIncrementRightOverlapFactorES A K Q y sp‖ ^ 2 =
        ∑ j : (Fin Q → α), ‖tailVirtualMapES A K
          (boundaryFamilyFiber (D := D) y j)‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
      rw [Finset.sum_comm]
      rfl
    _ ≤ ∑ j : (Fin Q → α),
        (‖tailVirtualMapES A K‖ * ‖boundaryFamilyFiber (D := D) y j‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
          (ContinuousLinearMap.le_opNorm _ _)
    _ = ‖tailVirtualMapES A K‖ ^ 2 *
        ∑ sp : (Fin Q → α) × (Fin D × Fin D), ‖y sp‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow, EuclideanSpace.norm_sq_eq]
      simp only [boundaryFamilyFiber, Finset.mul_sum]

/-- The left direct-sum factor in the centered overlapping Gram. This is the one-site
specialization of `wholeIncrementLeftOverlapFactorES`. -/
noncomputable def c3LeftOverlapFactorES (A : MPTensor α (Fin D)) (K : ℕ) :
    BoundaryFamilySpace (D := D) (Fin K → α) →L[ℂ]
      BoundaryFamilySpace (D := D) ((Fin K → α) × (Fin 1 → α)) :=
  wholeIncrementLeftOverlapFactorES A K 1

/-- The right direct-sum factor in the centered overlapping Gram. This is the one-site
specialization of `wholeIncrementRightOverlapFactorES`. -/
noncomputable def c3RightOverlapFactorES (A : MPTensor α (Fin D)) (K : ℕ) :
    BoundaryFamilySpace (D := D) (Fin 1 → α) →L[ℂ]
      BoundaryFamilySpace (D := D) ((Fin K → α) × (Fin 1 → α)) :=
  wholeIncrementRightOverlapFactorES A K 1

omit [DecidableEq α] in
/-- Fiber formula for the left overlap factor. -/
@[simp]
theorem boundaryFamilyEquiv_c3LeftOverlapFactorES_apply
    (A : MPTensor α (Fin D)) (K : ℕ)
    (x : BoundaryFamilySpace (D := D) (Fin K → α))
    (u : (Fin K → α)) (j : (Fin 1 → α)) :
    boundaryFamilyEquiv (D := D) ((Fin K → α) × (Fin 1 → α))
        (c3LeftOverlapFactorES A K x) (u, j) =
      Kraus.evalWord A (List.ofFn j) *
        boundaryFamilyEquiv (D := D) (Fin K → α) x u := by
  classical
  simpa only [c3LeftOverlapFactorES] using
    boundaryFamilyEquiv_wholeIncrementLeftOverlapFactorES_apply A K 1 x u j

omit [DecidableEq α] in
/-- Fiber formula for the right overlap factor. -/
@[simp]
theorem boundaryFamilyEquiv_c3RightOverlapFactorES_apply
    (A : MPTensor α (Fin D)) (K : ℕ)
    (y : BoundaryFamilySpace (D := D) (Fin 1 → α))
    (u : (Fin K → α)) (j : (Fin 1 → α)) :
    boundaryFamilyEquiv (D := D) ((Fin K → α) × (Fin 1 → α))
        (c3RightOverlapFactorES A K y) (u, j) =
      boundaryFamilyEquiv (D := D) (Fin 1 → α) y j *
        Kraus.evalWord A (List.ofFn u) := by
  classical
  simpa only [c3RightOverlapFactorES] using
    boundaryFamilyEquiv_wholeIncrementRightOverlapFactorES_apply A K 1 y u j

omit [DecidableEq α] in
/-- The left direct-sum factor has no spectator-cardinality loss. -/
theorem c3LeftOverlapFactorES_norm_le (A : MPTensor α (Fin D)) (K : ℕ) :
    ‖c3LeftOverlapFactorES A K‖ ≤ ‖leftVirtualMapES A 1‖ := by
  classical
  simpa only [c3LeftOverlapFactorES] using
    wholeIncrementLeftOverlapFactorES_norm_le A K 1

omit [DecidableEq α] in
/-- The right direct-sum factor has no spectator-cardinality loss. -/
theorem c3RightOverlapFactorES_norm_le (A : MPTensor α (Fin D)) (K : ℕ) :
    ‖c3RightOverlapFactorES A K‖ ≤ ‖tailVirtualMapES A K‖ := by
  classical
  simpa only [c3RightOverlapFactorES] using
    wholeIncrementRightOverlapFactorES_norm_le A K 1

/-- The centered mixed residual for a whole suffix increment. -/
noncomputable def wholeIncrementCenteredResidualES
    (A : MPTensor α (Fin D)) (K L Q : ℕ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (htr : Matrix.trace ρ ≠ 0) :
    BoundaryFamilySpace (D := D) (Fin Q → α) →L[ℂ]
      BoundaryFamilySpace (D := D) (Fin K → α) :=
  let Kinf := Matrix.gramReshuffle (fixedPointProj ρ htr)
  (reassocTailBoundaryMapES A K L Q).adjoint.comp
      (leftBoundaryMapES A (K + L) Q) -
    (wholeIncrementLeftOverlapFactorES A K Q).adjoint.comp
      ((boundaryFiberwiseMap (D := D) ((Fin K → α) × (Fin Q → α)) Kinf).comp
        (wholeIncrementRightOverlapFactorES A K Q))

omit [DecidableEq α] in
/-- The whole-increment centered residual factors through the finite Gram difference
\(\mathcal K_L-\mathcal K_\infty\) in the exact common ambient. -/
theorem wholeIncrementCenteredResidualES_eq_overlapFactors
    (A : MPTensor α (Fin D)) (K L Q : ℕ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (htr : Matrix.trace ρ ≠ 0) :
    let Kinf := by
  classical
  exact Matrix.gramReshuffle (fixedPointProj ρ htr)
      wholeIncrementCenteredResidualES A K L Q ρ htr =
        (wholeIncrementLeftOverlapFactorES A K Q).adjoint.comp
          ((boundaryFiberwiseMap (D := D) ((Fin K → α) × (Fin Q → α))
            (groundSpaceGram A L - Kinf)).comp
              (wholeIncrementRightOverlapFactorES A K Q)) := by
    dsimp only
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    change inner ℂ x (((reassocTailBoundaryMapES A K L Q).adjoint.comp
        (leftBoundaryMapES A (K + L) Q) -
      (wholeIncrementLeftOverlapFactorES A K Q).adjoint.comp
        ((boundaryFiberwiseMap (D := D) ((Fin K → α) × (Fin Q → α))
          (Matrix.gramReshuffle (fixedPointProj ρ htr))).comp
            (wholeIncrementRightOverlapFactorES A K Q))) y) = _
    simp only [sub_apply, inner_sub_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    rw [inner_boundaryFiberwiseMap]
    rw [inner_boundaryFiberwiseMap]
    rw [← ContinuousLinearMap.adjoint_inner_right]
    simp only [boundaryFamilyFiber_eq_frobeniusEquivEuclidean,
      boundaryFamilyEquiv_wholeIncrementLeftOverlapFactorES_apply,
      boundaryFamilyEquiv_wholeIncrementRightOverlapFactorES_apply,
      Matrix.gramReshuffle_fixedPointProj_frobeniusEquivEuclidean_apply,
      Fintype.sum_prod_type]
    rw [inner_reassocTailBoundaryMapES_adjoint_leftBoundaryMapES_centered
      A K L Q ρ htr x y]

omit [DecidableEq α] in
/-- Norm bound for the whole-increment centered overlap factorization. -/
theorem wholeIncrementCenteredResidualES_norm_le
    (A : MPTensor α (Fin D)) (K L Q : ℕ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (htr : Matrix.trace ρ ≠ 0) :
    let Kinf := by
  classical
  exact Matrix.gramReshuffle (fixedPointProj ρ htr)
      ‖wholeIncrementCenteredResidualES A K L Q ρ htr‖ ≤
        ‖leftVirtualMapES A Q‖ * ‖groundSpaceGram A L - Kinf‖ *
          ‖tailVirtualMapES A K‖ := by
    dsimp only
    rw [wholeIncrementCenteredResidualES_eq_overlapFactors A K L Q ρ htr]
    calc
      _ ≤ ‖(wholeIncrementLeftOverlapFactorES A K Q).adjoint‖ *
          ‖boundaryFiberwiseMap (D := D) ((Fin K → α) × (Fin Q → α))
            (groundSpaceGram A L -
              Matrix.gramReshuffle (fixedPointProj ρ htr))‖ *
            ‖wholeIncrementRightOverlapFactorES A K Q‖ := by
        calc
          _ ≤ ‖(wholeIncrementLeftOverlapFactorES A K Q).adjoint‖ *
              ‖(boundaryFiberwiseMap (D := D) ((Fin K → α) × (Fin Q → α))
                (groundSpaceGram A L - Matrix.gramReshuffle
                  (fixedPointProj ρ htr))).comp
                  (wholeIncrementRightOverlapFactorES A K Q)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖(wholeIncrementLeftOverlapFactorES A K Q).adjoint‖ *
              (‖boundaryFiberwiseMap (D := D) ((Fin K → α) × (Fin Q → α))
                (groundSpaceGram A L - Matrix.gramReshuffle
                  (fixedPointProj ρ htr))‖ *
                ‖wholeIncrementRightOverlapFactorES A K Q‖) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
          _ = _ := by ring
      _ = ‖wholeIncrementLeftOverlapFactorES A K Q‖ *
          ‖boundaryFiberwiseMap (D := D) ((Fin K → α) × (Fin Q → α))
            (groundSpaceGram A L -
              Matrix.gramReshuffle (fixedPointProj ρ htr))‖ *
            ‖wholeIncrementRightOverlapFactorES A K Q‖ := by
        rw [LinearIsometryEquiv.norm_map
          (ContinuousLinearMap.adjoint (𝕜 := ℂ))]
      _ ≤ ‖leftVirtualMapES A Q‖ *
          ‖groundSpaceGram A L -
            Matrix.gramReshuffle (fixedPointProj ρ htr)‖ *
            ‖tailVirtualMapES A K‖ := by
        gcongr
        · exact wholeIncrementLeftOverlapFactorES_norm_le A K Q
        · exact norm_boundaryFiberwiseMap_le _ _
        · exact wholeIncrementRightOverlapFactorES_norm_le A K Q

omit [DecidableEq α] in
/-- Under left canonicality, the whole-increment left virtual factor contributes
at most one to the centered residual bound. -/
theorem wholeIncrementCenteredResidualES_norm_le_of_leftCanonical
    (A : MPTensor α (Fin D)) (K L Q : ℕ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (htr : Matrix.trace ρ ≠ 0)
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1) :
    let Kinf := by
  classical
  exact Matrix.gramReshuffle (fixedPointProj ρ htr)
      ‖wholeIncrementCenteredResidualES A K L Q ρ htr‖ ≤
        ‖groundSpaceGram A L - Kinf‖ * ‖tailVirtualMapES A K‖ := by
    dsimp only
    calc
      _ ≤ ‖leftVirtualMapES A Q‖ *
          ‖groundSpaceGram A L - Matrix.gramReshuffle (fixedPointProj ρ htr)‖ *
            ‖tailVirtualMapES A K‖ :=
        wholeIncrementCenteredResidualES_norm_le A K L Q ρ htr
      _ ≤ 1 * ‖groundSpaceGram A L -
          Matrix.gramReshuffle (fixedPointProj ρ htr)‖ *
            ‖tailVirtualMapES A K‖ := by
        gcongr
        exact leftVirtualMapES_norm_le_one_of_leftCanonical A Q hLeft
      _ = _ := by ring

omit [DecidableEq α] in
/-- Primitive MPS tensors inherit the whole-increment bound with unit
left-virtual prefactor from their left-canonical normalization. -/
theorem _root_.Kraus.HasComplementaryFixedPointGap.wholeIncrementCenteredResidualES_norm_le
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) (K L Q : ℕ) :
    let Kinf := by
  classical
  exact Matrix.gramReshuffle
        (fixedPointProj ρ (ne_of_gt hρ.trace_pos))
      ‖wholeIncrementCenteredResidualES A K L Q ρ (ne_of_gt hρ.trace_pos)‖ ≤
        ‖groundSpaceGram A L - Kinf‖ * ‖tailVirtualMapES A K‖ :=
    wholeIncrementCenteredResidualES_norm_le_of_leftCanonical
      A K L Q ρ (ne_of_gt hρ.trace_pos) hP.norm

/-- The centered virtual residual in the tail-after-left overlap orientation. -/
noncomputable def c3CenteredVirtualResidualES [NeZero D]
    (A : MPTensor α (Fin D)) (K l : ℕ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    BoundaryFamilySpace (D := D) (Fin 1 → α) →L[ℂ]
      BoundaryFamilySpace (D := D) (Fin K → α) :=
  let Kinf := Matrix.gramReshuffle
    (fixedPointProj ρ (ne_of_gt hρ.trace_pos))
  let Kinftail := boundaryFiberwiseMap (D := D) (Fin K → α) Kinf
  let Kinfleft := boundaryFiberwiseMap (D := D) (Fin 1 → α) Kinf
  let Iinf := Ring.inverse Kinf
  (tailBoundaryMapES A K (l + 1)).adjoint.comp
      (leftBoundaryMapES A (K + l) 1) -
    Kinftail.comp ((tailVirtualMapES A K).comp
      (Iinf.comp ((leftVirtualMapES A 1).adjoint.comp Kinfleft)))

omit [DecidableEq α] in
private theorem c3CenteredVirtualResidualES_eq_wholeIncrementCenteredResidualES
    [NeZero D] (A : MPTensor α (Fin D)) (K l : ℕ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    c3CenteredVirtualResidualES A K l ρ hρ =
      wholeIncrementCenteredResidualES A K l 1 ρ (ne_of_gt hρ.trace_pos) := by
  classical
  rw [c3CenteredVirtualResidualES, wholeIncrementCenteredResidualES,
    reassocTailBoundaryMapES_one]
  congr 1
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  rw [inner_limitingMixedGramIntertwining A K ρ hρ x y]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_boundaryFiberwiseMap]
  simp only [boundaryFamilyFiber_eq_frobeniusEquivEuclidean,
    boundaryFamilyEquiv_wholeIncrementLeftOverlapFactorES_apply,
    boundaryFamilyEquiv_wholeIncrementRightOverlapFactorES_apply,
    Matrix.gramReshuffle_fixedPointProj_frobeniusEquivEuclidean_apply,
    Fintype.sum_prod_type]

omit [DecidableEq α] in
/-- The centered overlap residual factors exactly through the length-\(l\) Gram
error on the common direct sum. -/
theorem c3_centeredVirtualResidualES_eq_overlapFactors [NeZero D]
    (A : MPTensor α (Fin D)) (K l : ℕ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    let Kinf := by
  classical
  exact Matrix.gramReshuffle
        (fixedPointProj ρ (ne_of_gt hρ.trace_pos))
      c3CenteredVirtualResidualES A K l ρ hρ =
        (c3LeftOverlapFactorES A K).adjoint.comp
          ((boundaryFiberwiseMap (D := D) ((Fin K → α) × (Fin 1 → α))
            (groundSpaceGram A l - Kinf)).comp
              (c3RightOverlapFactorES A K)) := by
    rw [c3CenteredVirtualResidualES_eq_wholeIncrementCenteredResidualES]
    simpa only [c3LeftOverlapFactorES, c3RightOverlapFactorES] using
      wholeIncrementCenteredResidualES_eq_overlapFactors
        A K l 1 ρ (ne_of_gt hρ.trace_pos)

omit [DecidableEq α] in
/-- Operator-norm bound for the exact centered overlap factorization. -/
theorem c3_centeredVirtualResidualES_norm_le [NeZero D]
    (A : MPTensor α (Fin D)) (K l : ℕ)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (hρ : ρ.PosDef) :
    let Kinf := by
  classical
  exact Matrix.gramReshuffle
        (fixedPointProj ρ (ne_of_gt hρ.trace_pos))
      ‖c3CenteredVirtualResidualES A K l ρ hρ‖ ≤
        ‖leftVirtualMapES A 1‖ * ‖groundSpaceGram A l - Kinf‖ *
          ‖tailVirtualMapES A K‖ := by
    rw [c3CenteredVirtualResidualES_eq_wholeIncrementCenteredResidualES]
    simpa using wholeIncrementCenteredResidualES_norm_le
      A K l 1 ρ (ne_of_gt hρ.trace_pos)

omit [DecidableEq α] in
/-- For a primitive MPS tensor with a positive-definite fixed point, the
squared norm of the centered overlap residual decays geometrically in the
overlap length, uniformly in the prefix length.  The prefactor retains the
explicit dimension-cubed conversion from the Gram convergence estimate. -/
theorem _root_.Kraus.HasComplementaryFixedPointGap.c3_centeredVirtualResidualES_norm_sq_le_geometric
    [NeZero D] {A : MPTensor α (Fin D)} {ρ : Matrix (Fin D) (Fin D) ℂ}
    (hP : Kraus.HasComplementaryFixedPointGap A ρ) (hρ : ρ.PosDef) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ K l : ℕ, 1 ≤ l →
      ‖c3CenteredVirtualResidualES A K l ρ hρ‖ ^ 2 ≤
        (D : ℝ) ^ 3 * (C * r ^ l) ^ 2 := by
  classical
  obtain ⟨C_G, r, hC_G, hr_pos, hr_lt_one, hGram⟩ :=
    hP.groundSpaceGram_sub_fixedPointProj_norm_sq_le_geometric
  obtain ⟨C_T, hC_T, hTail⟩ := hP.tailVirtualMapES_norm_uniform
  refine ⟨C_G * C_T, r, mul_pos hC_G hC_T, hr_pos, hr_lt_one, ?_⟩
  intro K l hl
  let Kinf := Matrix.gramReshuffle
    (fixedPointProj ρ (ne_of_gt hρ.trace_pos))
  have hCenter : ‖c3CenteredVirtualResidualES A K l ρ hρ‖ ≤
      ‖groundSpaceGram A l - Kinf‖ * ‖tailVirtualMapES A K‖ := by
    rw [c3CenteredVirtualResidualES_eq_wholeIncrementCenteredResidualES]
    simpa only [Kinf] using hP.wholeIncrementCenteredResidualES_norm_le hρ K l 1
  have hGram' : ‖groundSpaceGram A l - Kinf‖ ^ 2 ≤
      (D : ℝ) ^ 3 * (C_G * r ^ l) ^ 2 := by
    simpa only [Kinf] using hGram l hl
  have hTail' : ‖tailVirtualMapES A K‖ ^ 2 ≤ C_T ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hC_T.le).mpr (hTail K)
  calc
    ‖c3CenteredVirtualResidualES A K l ρ hρ‖ ^ 2 ≤
        (‖groundSpaceGram A l - Kinf‖ * ‖tailVirtualMapES A K‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hCenter
    _ = ‖groundSpaceGram A l - Kinf‖ ^ 2 * ‖tailVirtualMapES A K‖ ^ 2 := by ring
    _ ≤ ((D : ℝ) ^ 3 * (C_G * r ^ l) ^ 2) * C_T ^ 2 := by
      gcongr
    _ = (D : ℝ) ^ 3 * (C_G * C_T * r ^ l) ^ 2 := by ring

end MPSTensor
