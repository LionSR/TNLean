/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.NonunitalWeakHopfRepresentation
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.PhysicalEmbedding
public import TNLean.MPS.Symmetry.GappedPath.PhysicalIsometricGapTransport
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointNonunitalEnlargedWeakHopf

/-!
# Polar-to-original ambient nonunital weak-Hopf realization for multi-block `jointMixedMPO`

Compresses arbitrary-alphabet simultaneously one-site spanning endpoint families `(A₀, A₁)`,
endpoint MPO algebras `(O₀, O₁)`, positive block weights `w : Fin s → ℝ`, and dual-block gauge
data via `JointPolarSupport` into unified `JointMixedFusionData` on the minimal support space
`JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁`, and lifts the resulting
unital weak-Hopf representation back onto the **full original-alphabet** multi-block space
`JointMixedPhysical d₀ d₁ D₀ D₁` along the block-diagonal polar isometry
`jointPolarEnlargedInclusion A₀ A₁ = F₀ ⊕ 1 ⊕ 1 ⊕ F₁`:

1. **Block-diagonal polar inclusion (`jointPolarEnlargedInclusion`):** is an isometry under
   simultaneous one-site spanning, preserves `jointPhysWeight w` on all nonzero entries, recovers
   the ambient `weightedJointMixedEndpointBase w A₀ A₁` and
   `weightedJointMixedEndpointInterpolation w A₀ A₁ γ` (and their `w ≡ 1` specializations) verbatim,
   extends the polar-compressed parent interaction to
   `weightedJointMixedEndpointParentInteraction w A₀ A₁ γ` verbatim on all of `ℝ`, and lifts
   weighted polar-compressed `jointMixedMPO` to weighted support-projected `jointMixedMPO` verbatim.
2. **Compressed-normality constructor (`JointMixedFusionData.ofJointPolar`):** accepts arbitrary
   positive weights `w` and `DualBlockEndpointGaugeData w`, requiring normality and pairwise left
   gauge-phase separation only on `jointPolarSupportMPO A_p (O_p a)` rather than on the full
   ambient alphabets `ℂ^{d₀}, ℂ^{d₁}`.
3. **Ambient nonunital weak-Hopf realization (`polarEnlargedNonunitalWeakHopfRep`):** bypasses the
   unital obstruction (which holds whenever `jointPhysicalDim D₀ < d₀ ∨ jointPhysicalDim D₁ < d₁`),
   recovers the original-alphabet `weightedJointMixedEndpointParentInteraction D.w A₀ A₁ γ` verbatim
   across `[0, 1]` and the unweighted endpoint parents at `γ = 0, 1`, commutes periodically with the
   total weak-Hopf MPO and every individual lifted label, preserves the exact ambient periodic
   ground space of `weightedJointMixedEndpointInterpolation D.w A₀ A₁ γ`, and admits a uniform
   `[0, 1]` spectral gap `0 < δ ≤ 1`.

**Scope restriction (inherited dual-block gauge, compressed normality, and left separation):**
documented in `docs/paper-gaps/glm23_block_injective_mixed_path.tex` and
`docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`.

Source: Garre-Rubio--Lootens--Molnár, `arXiv:2203.12563v3`, Section 5 (`REsubmission.tex`,
lines 1584--1586 and 1695--1777) and Appendix B (lines 2463--2466).
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open ManyBody ManyBody.Interaction MPTensor
open MPSTensor (WordTupleSpanTop BlocksNotGaugePhaseEquiv)
open MPOTensor (PreBialgebraDual WeakHopfRepresentation NonunitalWeakHopfRepresentation
  ChainOperator mpoWithBoundary mpo mulTensor actTensor actionLMatrix)
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

noncomputable section

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section JointPolarEnlargedInclusion

variable {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}

/-- Block-diagonal physical isometry `F₀ ⊕ 1 ⊕ 1 ⊕ F₁` embedding the joint-polar-compressed
physical space `JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁` into the
full original-alphabet space `JointMixedPhysical d₀ d₁ D₀ D₁`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1584--1586 and 1695--1777. -/
def jointPolarEnlargedInclusion
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)) :
    Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
      (Fin (jointMixedPhysicalDim (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁)) ℂ :=
  fun i j ↦
    match (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).symm i,
      (Fintype.equivFin (JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁)
        D₀ D₁)).symm j with
    | .inl i₀, .inl j₀ => jointPolarIsoMatrix A₀ i₀ j₀
    | .inr (.inl p), .inr (.inl q) => if p = q then 1 else 0
    | .inr (.inr (.inl p)), .inr (.inr (.inl q)) => if p = q then 1 else 0
    | .inr (.inr (.inr i₁)), .inr (.inr (.inr j₁)) => jointPolarIsoMatrix A₁ i₁ j₁
    | _, _ => 0

@[simp] theorem jointPolarEnlargedInclusion_equivFin
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (p : JointMixedPhysical d₀ d₁ D₀ D₁)
    (q : JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁) :
    jointPolarEnlargedInclusion A₀ A₁ (Fintype.equivFin _ p) (Fintype.equivFin _ q) =
      match p, q with
      | .inl i₀, .inl j₀ => jointPolarIsoMatrix A₀ i₀ j₀
      | .inr (.inl p'), .inr (.inl q') => if p' = q' then 1 else 0
      | .inr (.inr (.inl p')), .inr (.inr (.inl q')) => if p' = q' then 1 else 0
      | .inr (.inr (.inr i₁)), .inr (.inr (.inr j₁)) => jointPolarIsoMatrix A₁ i₁ j₁
      | _, _ => 0 := by
  simp only [jointPolarEnlargedInclusion, Equiv.symm_apply_apply]

/-- Under simultaneous one-site spanning of `A₀` and `A₁`, `jointPolarEnlargedInclusion A₀ A₁` is
an isometry: `Jᴴ * J = 1`. -/
theorem jointPolarEnlargedInclusion_isometry
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1) :
    (jointPolarEnlargedInclusion A₀ A₁)ᴴ * jointPolarEnlargedInclusion A₀ A₁ = 1 := by
  have hIso₀ := isIsometry_jointPolarIsoMatrix_of_wordTupleSpanTop A₀ hSpan₀
  have hIso₁ := isIsometry_jointPolarIsoMatrix_of_wordTupleSpanTop A₁ hSpan₁
  ext a b
  obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective a
  obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective b
  rw [Matrix.mul_apply, ← (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.conjTranspose_apply, jointPolarEnlargedInclusion_equivFin, Matrix.one_apply,
    Equiv.apply_eq_iff_eq]
  rcases p with p₀ | p₀₁ | p₁₀ | p₁ <;> rcases q with q₀ | q₀₁ | q₁₀ | q₁
  · simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, star_zero,
      mul_zero, Finset.sum_const_zero, add_zero, Sum.inl.injEq] using
      congrFun (congrFun hIso₀ p₀) q₀
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      ite_false]
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      ite_false]
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      ite_false]
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      ite_false]
  · simp only [star_zero, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Sum.inr.injEq, Sum.inl.injEq, apply_ite star, star_one]
    rw [Finset.sum_eq_single p₀₁ (fun _ _ h ↦ by
      rw [ite_eq_right h, zero_mul]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp only [ite_true, one_mul]
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      Sum.inr.injEq, ite_false]
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      Sum.inr.injEq, ite_false]
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      ite_false]
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      Sum.inr.injEq, ite_false]
  · simp only [star_zero, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Sum.inr.injEq, Sum.inl.injEq, apply_ite star, star_one]
    rw [Finset.sum_eq_single p₁₀ (fun _ _ h ↦ by
      rw [ite_eq_right h, zero_mul]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp only [ite_true, one_mul]
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      Sum.inr.injEq, ite_false]
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      ite_false]
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      Sum.inr.injEq, ite_false]
  · simp only [star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, reduceCtorEq,
      Sum.inr.injEq, ite_false]
  · simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, star_zero,
      mul_zero, Finset.sum_const_zero, zero_add, Sum.inr.injEq] using
      congrFun (congrFun hIso₁ p₁) q₁

/-- Rotating the polar-compressed base family by `jointPolarEnlargedInclusion A₀ A₁` recovers the
ambient base family `jointMixedEndpointBase A₀ A₁` verbatim. -/
theorem rotatePhysical_jointPolarEnlargedInclusion_base
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)) (x : Fin s) :
    rotatePhysical (jointPolarEnlargedInclusion A₀ A₁)
        (jointMixedEndpointBase (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) x) =
      jointMixedEndpointBase A₀ A₁ x := by
  funext i
  obtain ⟨p, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective i
  rw [rotatePhysical_apply,
    ← (Fintype.equivFin (JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁)
      D₀ D₁)).sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  ext u v
  obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective u
  obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v
  simp only [jointPolarEnlargedInclusion_equivFin, jointMixedEndpointBase, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  rcases p with i₀ | ⟨y, a, b⟩ | ⟨y, a, b⟩ | i₁
  · simp only [zero_mul, Finset.sum_const_zero, add_zero]
    rcases u with u | u <;> rcases v with v | v
    · have hrot := congrFun (congrFun (congrFun
        (rotatePhysical_jointPolarIsoMatrix_jointPolarPosTensor A₀ x) i₀) u) v
      simpa [jointMixedEndpointLetter, rotatePhysical_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul] using hrot
    all_goals simp [jointMixedEndpointLetter]
  · simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.sum_eq_single ⟨y, a, b⟩ (fun _ _ h ↦ by simp [Ne.symm h])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp [jointMixedEndpointLetter]
  · simp only [zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.sum_eq_single ⟨y, a, b⟩ (fun _ _ h ↦ by simp [Ne.symm h])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp [jointMixedEndpointLetter]
  · simp only [zero_mul, Finset.sum_const_zero, zero_add]
    rcases u with u | u <;> rcases v with v | v
    · simp [jointMixedEndpointLetter]
    · simp [jointMixedEndpointLetter]
    · simp [jointMixedEndpointLetter]
    · have hrot := congrFun (congrFun (congrFun
        (rotatePhysical_jointPolarIsoMatrix_jointPolarPosTensor A₁ x) i₁) u) v
      simpa [jointMixedEndpointLetter, rotatePhysical_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul] using hrot

private theorem jointPhysWeight_eq_of_jointPolarEnlargedInclusion_ne_zero (w : Fin s → ℝ)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    {p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)}
    {q : Fin (jointMixedPhysicalDim (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁)}
    (h : jointPolarEnlargedInclusion A₀ A₁ p q ≠ 0) :
    jointPhysWeight w ((Fintype.equivFin _).symm p) =
      jointPhysWeight w ((Fintype.equivFin _).symm q) := by
  obtain ⟨p, rfl⟩ := (Fintype.equivFin _).surjective p
  obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective q
  rw [jointPolarEnlargedInclusion_equivFin] at h
  simp only [Equiv.symm_apply_apply]
  rcases p with _ | p₀₁ | p₁₀ | _ <;> rcases q with _ | q₀₁ | q₁₀ | _
  all_goals first | rfl | exact (h rfl).elim | (simp only [ne_eq, ite_eq_right_iff,
    one_ne_zero, imp_false, Classical.not_not] at h; subst h; rfl)

/-- Rotating the polar-compressed weighted base family by `jointPolarEnlargedInclusion A₀ A₁`
recovers the original-alphabet weighted base family verbatim. -/
theorem rotatePhysical_jointPolarEnlargedInclusion_weightedBase (w : Fin s → ℝ)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x)) (x : Fin s) :
    rotatePhysical (jointPolarEnlargedInclusion A₀ A₁)
        (weightedJointMixedEndpointBase w (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) x) =
      weightedJointMixedEndpointBase w A₀ A₁ x := by
  funext p
  rw [rotatePhysical_apply, weightedJointMixedEndpointBase,
    ← rotatePhysical_jointPolarEnlargedInclusion_base A₀ A₁ x, rotatePhysical_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [weightedJointMixedEndpointBase, smul_smul]
  by_cases h : jointPolarEnlargedInclusion A₀ A₁ p q = 0
  · simp [h]
  · rw [jointPhysInvSqrtWeight, jointPhysInvSqrtWeight,
      jointPhysWeight_eq_of_jointPolarEnlargedInclusion_ne_zero w A₀ A₁ h, mul_comm]

/-- Rotating the polar-compressed weighted interpolation by `jointPolarEnlargedInclusion A₀ A₁`
recovers the original-alphabet weighted interpolation verbatim for all `γ : ℝ`. -/
theorem rotatePhysical_jointPolarEnlargedInclusion_weightedInterpolation (w : Fin s → ℝ)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (γ : ℝ) (x : Fin s) :
    rotatePhysical (jointPolarEnlargedInclusion A₀ A₁)
        (weightedJointMixedEndpointInterpolation w (jointPolarPosTensor A₀)
          (jointPolarPosTensor A₁) γ x) =
      weightedJointMixedEndpointInterpolation w A₀ A₁ γ x := by
  funext p
  rw [rotatePhysical_apply, weightedJointMixedEndpointInterpolation_eq_base_mul,
    ← rotatePhysical_jointPolarEnlargedInclusion_weightedBase w A₀ A₁ x, rotatePhysical_apply,
    Matrix.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [weightedJointMixedEndpointInterpolation_eq_base_mul, Matrix.smul_mul]

/-- Rotating the polar-compressed interpolation by `jointPolarEnlargedInclusion A₀ A₁` recovers
the ambient interpolation `jointMixedEndpointInterpolation A₀ A₁ γ x` verbatim for all `γ : ℝ`. -/
theorem rotatePhysical_jointPolarEnlargedInclusion_interpolation
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (γ : ℝ) (x : Fin s) :
    rotatePhysical (jointPolarEnlargedInclusion A₀ A₁)
        (jointMixedEndpointInterpolation (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) γ x) =
      jointMixedEndpointInterpolation A₀ A₁ γ x := by
  simpa only [← weightedJointMixedEndpointInterpolation_const_one] using
    rotatePhysical_jointPolarEnlargedInclusion_weightedInterpolation (fun _ ↦ 1) A₀ A₁ γ x

/-- **Exact ambient weighted parent-interaction recovery on all of `ℝ`:** extending the
polar-compressed weighted parent interaction along `jointPolarEnlargedInclusion A₀ A₁` yields the
original-alphabet `weightedJointMixedEndpointParentInteraction w A₀ A₁ γ` verbatim for every
`γ : ℝ`. Source: GLM23, Section 5, lines 1584--1586 and 1695--1777. -/
theorem isometricInteractionExtension_jointPolarEnlargedInclusion_weightedParentInteraction
    (w : Fin s → ℝ)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1) (γ : ℝ) :
    isometricInteractionExtension (jointPolarEnlargedInclusion A₀ A₁)
        (weightedJointMixedEndpointParentInteraction w (jointPolarPosTensor A₀)
          (jointPolarPosTensor A₁) γ) =
      weightedJointMixedEndpointParentInteraction w A₀ A₁ γ := by
  let J := jointPolarEnlargedInclusion A₀ A₁
  have hJ : Jᴴ * J = 1 := jointPolarEnlargedInclusion_isometry A₀ A₁ hSpan₀ hSpan₁
  let J2 := Matrix.piKronecker fun _ : Fin 2 ↦ J
  let B : ∀ x : Fin s, Matrix (Fin (D₀ x + D₁ x)) (Fin (D₀ x + D₁ x)) ℂ :=
    fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ
  have hmap :
      (blockInsertedBoundaryMap (weightedJointMixedEndpointBase w A₀ A₁) B 2).toLinearMap =
        (Matrix.toEuclideanLin J2).comp
          (blockInsertedBoundaryMap
            (weightedJointMixedEndpointBase w (jointPolarPosTensor A₀) (jointPolarPosTensor A₁))
            B 2).toLinearMap := by
    ext v σ
    change (blockInsertedGroundSpaceMap (weightedJointMixedEndpointBase w A₀ A₁) B 2
        (blockBoundaryEquiv v)) σ =
      (J2 *ᵥ blockInsertedGroundSpaceMap
        (weightedJointMixedEndpointBase w (jointPolarPosTensor A₀) (jointPolarPosTensor A₁)) B 2
        (blockBoundaryEquiv v)) σ
    simp only [blockInsertedGroundSpaceMap_apply, Finset.sum_apply, insertedGroundSpaceMap_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← rotatePhysical_jointPolarEnlargedInclusion_weightedBase w A₀ A₁ x]
    simp only [insertedEvalWord, List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, List.ofFn_zero,
      Kraus.evalWord, Matrix.mul_one, rotatePhysical_apply, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm,
      ← (finTwoArrowEquiv
        (Fin (jointMixedPhysicalDim (jointPhysicalDim D₀) (jointPhysicalDim D₁)
          D₀ D₁))).symm.sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₀ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
    simp only [J2, Matrix.piKronecker_apply, Fin.prod_univ_two, finTwoArrowEquiv_symm_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.mul_assoc]
    ring
  have hrange :
      (blockInsertedBoundaryMap (weightedJointMixedEndpointBase w A₀ A₁) B 2).range =
        (blockInsertedBoundaryMap
          (weightedJointMixedEndpointBase w (jointPolarPosTensor A₀) (jointPolarPosTensor A₁))
          B 2).range.map (Matrix.toEuclideanLin J2) := by
    rw [hmap, LinearMap.range_comp]
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_weightedJointMixedEndpointParentInteraction, hrange,
    isometricInteractionExtension, singleKrausMap_apply,
    show Matrix.toEuclideanLin (1 - J2 * (1 - weightedJointMixedEndpointParentInteraction w
      (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) γ) * J2ᴴ) =
      1 - (Matrix.toEuclideanLin J2) ∘ₗ
        (1 - Matrix.toEuclideanLin (weightedJointMixedEndpointParentInteraction w
          (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) γ)) ∘ₗ
        (Matrix.toEuclideanLin J2).adjoint by
      simp only [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin,
        map_sub, Matrix.toLpLin_mul_same, Matrix.toLpLin_one, Module.End.one_eq_id,
        LinearMap.comp_assoc],
    toEuclideanLin_weightedJointMixedEndpointParentInteraction,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_sub]
  apply LinearMap.ext; intro x
  have hproj := congrArg (fun f ↦ f x)
    (starProjection_map_piKronecker_isometry J hJ 2
      (blockInsertedBoundaryMap
        (weightedJointMixedEndpointBase w (jointPolarPosTensor A₀) (jointPolarPosTensor A₁))
        B 2).range)
  simpa only [LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, one_apply_eq_self, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', sub_sub_cancel] using congrArg (x - ·) hproj.symm

/-- **Exact ambient parent-interaction recovery on all of `ℝ`:** extending the polar-compressed
extended interaction along `jointPolarEnlargedInclusion A₀ A₁` yields the ambient
`jointMixedEndpointParentInteraction A₀ A₁ γ` verbatim for every `γ : ℝ`. -/
theorem isometricInteractionExtension_jointPolarEnlargedInclusion_parentInteraction
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1) (γ : ℝ) :
    isometricInteractionExtension (jointPolarEnlargedInclusion A₀ A₁)
        (jointMixedEndpointParentInteraction (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) γ) =
      jointMixedEndpointParentInteraction A₀ A₁ γ := by
  simpa only [← weightedJointMixedEndpointParentInteraction_const_one] using
    isometricInteractionExtension_jointPolarEnlargedInclusion_weightedParentInteraction
      (fun _ ↦ 1) A₀ A₁ hSpan₀ hSpan₁ γ

/-- Contracting a row of the enlarged inclusion: the endpoint sectors carry the polar isometries,
the cross sectors are the identity. Here `φ` is the identity or complex conjugation. -/
private theorem sum_jointPolarEnlargedInclusion_mul
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (φ : ℂ → ℂ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) (p : JointMixedPhysical d₀ d₁ D₀ D₁)
    (g : JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁ → ℂ) :
    ∑ q, φ (jointPolarEnlargedInclusion A₀ A₁ (Fintype.equivFin _ p) (Fintype.equivFin _ q)) * g q =
      match p with
      | .inl i => ∑ k, φ (jointPolarIsoMatrix A₀ i k) * g (.inl k)
      | .inr (.inl a) => g (.inr (.inl a))
      | .inr (.inr (.inl a)) => g (.inr (.inr (.inl a)))
      | .inr (.inr (.inr i)) => ∑ k, φ (jointPolarIsoMatrix A₁ i k) * g (.inr (.inr (.inr k))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [jointPolarEnlargedInclusion_equivFin]
  rcases p with i | a | a | i
  · simp only [h0, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [h0, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [Fintype.sum_eq_single a fun b hb ↦ by rw [ite_eq_right hb.symm, h0, zero_mul],
      ite_eq_left rfl, h1, one_mul]
  · simp only [h0, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    rw [Fintype.sum_eq_single a fun b hb ↦ by rw [ite_eq_right hb.symm, h0, zero_mul],
      ite_eq_left rfl, h1, one_mul]
  · simp only [h0, zero_mul, Finset.sum_const_zero, zero_add]

/-- Lifting `jointMixedMPO` of polar-compressed endpoint operators by `jointPolarEnlargedInclusion`
equals `jointMixedMPO` of the support-projected endpoint operators verbatim. -/
theorem changePhysicalBasis_jointPolarEnlargedInclusion_jointMixedMPO
    {χ₀ χ₁ : ℕ} {M : Fin s → Fin s → ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (T₀ : MPOTensor d₀ χ₀) (T₁ : MPOTensor d₁ χ₁)
    (V₀ : ∀ x y, Fin (M x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ * D₀ x)) ℂ)
    (V₁ : ∀ x y, Fin (M x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ * D₁ x)) ℂ)
    (W₀ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₀ * D₀ x)) (Fin (D₀ y)) ℂ)
    (W₁ : ∀ x y, Fin (M x y) → Matrix (Fin (χ₁ * D₁ x)) (Fin (D₁ y)) ℂ) :
    changePhysicalBasis (jointPolarEnlargedInclusion A₀ A₁)
        (jointMixedMPO (jointPolarSupportMPO A₀ T₀) (jointPolarSupportMPO A₁ T₁) V₀ V₁ W₀ W₁) =
      jointMixedMPO
        (changePhysicalBasis (jointPolarIsoMatrix A₀ * (jointPolarIsoMatrix A₀)ᴴ) T₀)
        (changePhysicalBasis (jointPolarIsoMatrix A₁ * (jointPolarIsoMatrix A₁)ᴴ) T₁)
        V₀ V₁ W₀ W₁ := by
  funext ⟨i, j⟩
  obtain ⟨p, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective i
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective j
  ext α β
  obtain ⟨α, rfl⟩ := finSumFinEquiv.surjective α
  obtain ⟨β, rfl⟩ := finSumFinEquiv.surjective β
  simp only [changePhysicalBasis, MPOTensor.physicalSlice, Matrix.mul_apply,
    Matrix.conjTranspose_apply, jointMixedMPO_equivFin, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  simp only [← (Fintype.equivFin (JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁)
      D₀ D₁)).sum_comp, jointMixedMPO_equivFin, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have hL (p : JointMixedPhysical d₀ d₁ D₀ D₁) :=
    sum_jointPolarEnlargedInclusion_mul A₀ A₁ id rfl rfl p
  have hR (p : JointMixedPhysical d₀ d₁ D₀ D₁)
      (g : JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁ → ℂ) :=
    (Finset.sum_congr rfl fun q _ ↦ mul_comm (g q) _).trans
      (sum_jointPolarEnlargedInclusion_mul A₀ A₁ star (star_zero ℂ) (star_one ℂ) p g)
  simp only [id_eq] at hL
  simp only [hL, hR]
  by_cases hsec : jointSector p = jointSector q
  · rcases p with i₀ | p | p | i₁ <;> rcases q with j₀ | q | q | j₁ <;>
      try (cases hsec; done)
    · simp only [jointMixedMPOLetter_left]
      rcases α with α | α <;> rcases β with β | β <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
      have hch := congrFun (congrFun (congrFun
        (MPOTensor.PhysicalSectorFactorization.changePhysicalBasis_changePhysicalBasis
          (jointPolarIsoMatrix A₀) (jointPolarIsoMatrix A₀)ᴴ T₀) (i₀, j₀)) α) β
      simpa only [jointPolarSupportMPO, changePhysicalBasis, MPOTensor.physicalSlice,
        Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm (star _)] using hch
    · simp only [jointMixedMPOLetter_cross01]
    · simp only [jointMixedMPOLetter_cross10]
    · simp only [jointMixedMPOLetter_right]
      rcases α with α | α <;> rcases β with β | β <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]
      have hch := congrFun (congrFun (congrFun
        (MPOTensor.PhysicalSectorFactorization.changePhysicalBasis_changePhysicalBasis
          (jointPolarIsoMatrix A₁) (jointPolarIsoMatrix A₁)ᴴ T₁) (i₁, j₁)) α) β
      simpa only [jointPolarSupportMPO, changePhysicalBasis, MPOTensor.physicalSlice,
        Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm (star _)] using hch
  · have hz (k l : JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁)
        (h : jointSector k ≠ jointSector l) :
        jointMixedMPOLetter (jointPolarSupportMPO A₀ T₀) (jointPolarSupportMPO A₁ T₁)
          V₀ V₁ W₀ W₁ k l α β = 0 := by
      rw [jointMixedMPOLetter_eq_zero_of_sector_ne _ _ _ _ _ _ h, Matrix.zero_apply]
    rw [jointMixedMPOLetter_eq_zero_of_sector_ne _ _ _ _ _ _ hsec, Matrix.zero_apply]
    rcases p with i₀ | p | p | i₁ <;> rcases q with j₀ | q | q | j₁ <;> dsimp only <;>
      first
      | exact (hsec rfl).elim
      | exact hz _ _ (by exact nofun)
      | exact Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _ (hz _ _ (by exact nofun))
      | exact Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_right _
          (Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ (hz _ _ (by exact nofun)))

/-- `changePhysicalBasis (jointPolarEnlargedInclusion A₀ A₁)` commutes identically with the
diagonal physical weight scaling `jointWeightScale w`. -/
theorem changePhysicalBasis_jointPolarEnlargedInclusion_weightedMPO {χ : ℕ} (w : Fin s → ℝ)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (T : MPOTensor (jointMixedPhysicalDim (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁) χ) :
    changePhysicalBasis (jointPolarEnlargedInclusion A₀ A₁)
        (fun pq ↦ jointWeightScale w pq.1 pq.2 • T pq) =
      fun ij ↦ jointWeightScale w ij.1 ij.2 •
        changePhysicalBasis (jointPolarEnlargedInclusion A₀ A₁) T ij := by
  funext ⟨i, j⟩; ext α β
  simp only [changePhysicalBasis, MPOTensor.physicalSlice, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : jointPolarEnlargedInclusion A₀ A₁ i p = 0
  · simp [hp]
  · by_cases hq : jointPolarEnlargedInclusion A₀ A₁ j q = 0
    · simp [hq]
    · rw [jointWeightScale, jointWeightScale,
        jointPhysWeight_eq_of_jointPolarEnlargedInclusion_ne_zero w A₀ A₁ hp,
        jointPhysWeight_eq_of_jointPolarEnlargedInclusion_ne_zero w A₀ A₁ hq]
      ring

/-- A coisometric physical basis change (`E * Eᴴ = 1`) preserves the identity MPO tensor
`O (i, j) = δ_{i,j} 1`. -/
theorem changePhysicalBasis_diag_one {m d χ : ℕ} (E : Matrix (Fin m) (Fin d) ℂ)
    (hE : E * Eᴴ = 1) {O : MPOTensor d χ}
    (hO : ∀ i j, O (i, j) = if i = j then 1 else 0) (i j : Fin m) :
    changePhysicalBasis E O (i, j) = if i = j then 1 else 0 := by
  ext α β
  simp only [changePhysicalBasis, MPOTensor.physicalSlice, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  have hslice (k l : Fin d) :
      O (k, l) α β = (if k = l then 1 else 0) * (if α = β then 1 else 0) := by
    rw [hO k l]; by_cases h : k = l <;> simp [h, Matrix.one_apply]
  simp_rw [hslice]
  have hinner (k : Fin d) :
      ∑ l : Fin d, E i l * ((if l = k then (1 : ℂ) else 0) * (if α = β then 1 else 0)) =
        E i k * (if α = β then 1 else 0) := by
    rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp
  simp_rw [hinner]
  have hmul : ∑ k : Fin d, E i k * (if α = β then 1 else 0) * star (E j k) =
      (E * Eᴴ) i j * (if α = β then 1 else 0) := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.conjTranspose_apply]; ring
  rw [hmul, hE, Matrix.one_apply]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

/-- Physical basis change commutes with `MPOTensor.blockSum`. -/
theorem changePhysicalBasis_blockSum {r m d : ℕ} {χ : Fin r → ℕ}
    (E : Matrix (Fin m) (Fin d) ℂ) (O : ∀ a : Fin r, MPOTensor d (χ a)) :
    changePhysicalBasis E (MPOTensor.blockSum O) =
      MPOTensor.blockSum (fun a ↦ changePhysicalBasis E (O a)) := by
  funext ⟨i, j⟩; ext u v
  obtain ⟨⟨a, α⟩, rfl⟩ := finSigmaFinEquiv.surjective u
  obtain ⟨⟨b, β⟩, rfl⟩ := finSigmaFinEquiv.surjective v
  simp only [changePhysicalBasis, MPOTensor.physicalSlice, MPOTensor.blockSum, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- **Joint polar compression of arbitrary-alphabet fusion data into `JointMixedFusionData`.**
Compresses arbitrary-alphabet endpoint families `(A₀, A₁)` and operators `(O₀, O₁)` with positive
block weights `w` onto `JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁`,
requiring normality and left gauge-phase separation only on `jointPolarSupportMPO`.
Source: GLM23, `arXiv:2203.12563v3`, Section 5, lines 1584--1586 and 1695--1777. -/
def JointMixedFusionData.ofJointPolar {r : ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (χ₀ χ₁ : Fin r → ℕ) (hDim₀ : ∀ a, 0 < χ₀ a)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (hNormPol₀ : ∀ a, Kraus.IsNormal (jointPolarSupportMPO A₀ (O₀ a)))
    (hNormPol₁ : ∀ a, Kraus.IsNormal (jointPolarSupportMPO A₁ (O₁ a)))
    (N : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ)
    (hM_pos : ∀ a, ∃ x y, 0 < M a x y)
    (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : Σ c, Fin (N a b c) ↦ O₀ q.1) (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : Σ c, Fin (N a b c) ↦ O₁ q.1) (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : Σ y, Fin (M a x y) ↦ A₀ q.1) (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : Σ y, Fin (M a x y) ↦ A₁ q.1) (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hL : ∀ a b x y, actionLMatrix WF₀ VA₀ WA₀ a b x y = actionLMatrix WF₁ VA₁ WA₁ a b x y)
    (dual : Fin r → Fin r) (unit : Fin r) (hχ₀_unit : χ₀ unit = 1) (hχ₁_unit : χ₁ unit = 1)
    (hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0)
    (hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0)
    (hM_unit : ∀ x y : Fin s, M unit x y = if x = y then 1 else 0)
    (hVA₀_unit : ∀ x μ r' k α, VA₀ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₀_unit : ∀ x μ α k r', WA₀ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hVA₁_unit : ∀ x μ r' k α, VA₁ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₁_unit : ∀ x μ α k r', WA₁ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hDistinctPol₀ : BlocksNotGaugePhaseEquiv (fun a ↦ jointPolarSupportMPO A₀ (O₀ a)))
    (w : Fin s → ℝ) (hw : ∀ x, 0 < w x)
    (dualGauge : ∀ a, DualBlockEndpointGaugeData w (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a)) (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))) :
    JointMixedFusionData r s (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁ where
  A₀ := jointPolarPosTensor A₀
  A₁ := jointPolarPosTensor A₁
  hSpan₀ := wordTupleSpanTop_jointPolarPosTensor A₀ hSpan₀
  hSpan₁ := wordTupleSpanTop_jointPolarPosTensor A₁ hSpan₁
  hD₀ := hD₀; hD₁ := hD₁; χ₀ := χ₀; χ₁ := χ₁; hDim₀ := hDim₀
  O₀ := fun a ↦ jointPolarSupportMPO A₀ (O₀ a)
  O₁ := fun a ↦ jointPolarSupportMPO A₁ (O₁ a)
  hNorm₀ := hNormPol₀; hNorm₁ := hNormPol₁; N := N; M := M; hM_pos := hM_pos
  VF₀ := VF₀; WF₀ := WF₀; VF₁ := VF₁; WF₁ := WF₁
  VA₀ := VA₀; WA₀ := WA₀; VA₁ := VA₁; WA₁ := WA₁
  hF₀ := fun a b ↦
    IsBiorthogonalDecomposition.mulTensor_jointPolarSupportMPO hSpan₀ (hF₀ a b) (hA₀ b)
  hF₁ := fun a b ↦
    IsBiorthogonalDecomposition.mulTensor_jointPolarSupportMPO hSpan₁ (hF₁ a b) (hA₁ b)
  hA₀ := fun a x ↦ isBiorthogonalDecomposition_actTensor_jointPolarSupportMPO hSpan₀ (hA₀ a) x
  hA₁ := fun a x ↦ isBiorthogonalDecomposition_actTensor_jointPolarSupportMPO hSpan₁ (hA₁ a) x
  hL := hL; dual := dual; unit := unit; hχ₀_unit := hχ₀_unit; hχ₁_unit := hχ₁_unit
  hO₀_unit := changePhysicalBasis_diag_one (jointPolarIsoMatrix A₀)ᴴ
    (by rw [Matrix.conjTranspose_conjTranspose]
        exact isIsometry_jointPolarIsoMatrix_of_wordTupleSpanTop A₀ hSpan₀) hO₀_unit
  hO₁_unit := changePhysicalBasis_diag_one (jointPolarIsoMatrix A₁)ᴴ
    (by rw [Matrix.conjTranspose_conjTranspose]
        exact isIsometry_jointPolarIsoMatrix_of_wordTupleSpanTop A₁ hSpan₁) hO₁_unit
  hM_unit := hM_unit
  hVA₀_unit := hVA₀_unit; hWA₀_unit := hWA₀_unit
  hVA₁_unit := hVA₁_unit; hWA₁_unit := hWA₁_unit
  hDistinct := blocksNotGaugePhaseEquiv_jointMixedMPO_of_left _ _ _ _ _ _ hNormPol₀ hDistinctPol₀
  w := w; hw := hw
  dualGauge := fun a ↦ (dualGauge a).jointPolar A₀ A₁

/-- **Polar-to-original ambient nonunital weak-Hopf realization** on the full arbitrary-alphabet
space `JointMixedPhysical d₀ d₁ D₀ D₁`: lifts a polar-compressed `JointMixedFusionData` along
`jointPolarEnlargedInclusion A₀ A₁`. -/
def JointMixedFusionData.polarEnlargedNonunitalWeakHopfRep {r : ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (D : JointMixedFusionData r s (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁) :
    NonunitalWeakHopfRepresentation (PreBialgebraDual D.boundaryStar)
      (jointMixedPhysicalDim d₀ d₁ D₀ D₁) ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a)) :=
  D.enlargedNonunitalWeakHopfRep (jointPolarEnlargedInclusion A₀ A₁)
    (jointPolarEnlargedInclusion_isometry A₀ A₁ hSpan₀ hSpan₁)

/-- Whenever either original endpoint alphabet strictly exceeds its joint polar support dimension
(`jointPhysicalDim D₀ < d₀ ∨ jointPhysicalDim D₁ < d₁`), no unital `WeakHopfRepresentation` on
`JointMixedPhysical d₀ d₁ D₀ D₁` can realize `polarEnlargedNonunitalWeakHopfRep.tensor`. -/
theorem JointMixedFusionData.polarEnlargedNonunitalWeakHopfRep_tensor_ne_unital
    {r : ℕ} {H' : Type*} [Ring H'] [Algebra ℂ H'] [Coalgebra ℂ H'] [StarRing H'] [StarModule ℂ H']
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (D : JointMixedFusionData r s (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁)
    (hlt : jointPhysicalDim D₀ < d₀ ∨ jointPhysicalDim D₁ < d₁)
    (W : WeakHopfRepresentation H' (jointMixedPhysicalDim d₀ d₁ D₀ D₁)
      ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a))) :
    (D.polarEnlargedNonunitalWeakHopfRep A₀ A₁ hSpan₀ hSpan₁).tensor ≠ W.tensor := by
  have hle₀ : jointPhysicalDim D₀ ≤ d₀ := by
    have hcard := LinearMap.finrank_le_finrank_of_injective
      (f := Matrix.toLin' (jointPhysicalMatrix A₀))
      (fun u v huv ↦ injective_mulVec_jointPhysicalMatrix_of_wordTupleSpanTop A₀ hSpan₀
        (by simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply] using huv))
    simpa [Module.finrank_pi_fintype, Fintype.card_fin] using hcard
  have hle₁ : jointPhysicalDim D₁ ≤ d₁ := by
    have hcard := LinearMap.finrank_le_finrank_of_injective
      (f := Matrix.toLin' (jointPhysicalMatrix A₁))
      (fun u v huv ↦ injective_mulVec_jointPhysicalMatrix_of_wordTupleSpanTop A₁ hSpan₁
        (by simpa only [Matrix.toLin'_apply', Matrix.mulVecLin_apply] using huv))
    simpa [Module.finrank_pi_fintype, Fintype.card_fin] using hcard
  have hdim_lt :
      jointMixedPhysicalDim (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁ <
        jointMixedPhysicalDim d₀ d₁ D₀ D₁ := by
    rw [jointMixedPhysicalDim_eq, jointMixedPhysicalDim_eq]; omega
  exact D.enlargedNonunitalWeakHopfRep_tensor_ne_unital_of_lt _
    (jointPolarEnlargedInclusion_isometry A₀ A₁ hSpan₀ hSpan₁) hdim_lt W

/-- **Ambient polar-lifted completed parent recovery, endpoint unweighted agreement, total and
per-label commutation, exact ground space, and uniform gap** directly on the full original-alphabet
space `JointMixedPhysical d₀ d₁ D₀ D₁`. Source: GLM23, Section 5 and Appendix B. -/
theorem JointMixedFusionData.polarEnlargedNonunitalWeakHopfRep_summary {r : ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (D : JointMixedFusionData r s (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁)
    (hA₀ : D.A₀ = jointPolarPosTensor A₀) (hA₁ : D.A₁ = jointPolarPosTensor A₁) :
    let W := D.polarEnlargedNonunitalWeakHopfRep A₀ A₁ hSpan₀ hSpan₁
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      W.completedParentMatrix 2 (weightedJointMixedEndpointParentInteraction D.w A₀ A₁ γ) =
        weightedJointMixedEndpointParentInteraction D.w A₀ A₁ γ) ∧
    W.completedParentMatrix 2 (weightedJointMixedEndpointParentInteraction D.w A₀ A₁ 0) =
      jointMixedEndpointParentInteraction A₀ A₁ 0 ∧
    W.completedParentMatrix 2 (weightedJointMixedEndpointParentInteraction D.w A₀ A₁ 1) =
      jointMixedEndpointParentInteraction A₀ A₁ 1 ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N
          (W.completedParentMatrix 2
            (weightedJointMixedEndpointParentInteraction D.w A₀ A₁ γ))).hamiltonian
        (mpo W.tensor N)) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (a : Fin r) (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N
          (W.completedParentMatrix 2
            (weightedJointMixedEndpointParentInteraction D.w A₀ A₁ γ))).hamiltonian
        (mpo (D.enlargedJointMPO (jointPolarEnlargedInclusion A₀ A₁) a) N)) ∧
    (∀ (γ : unitInterval) (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
          (W.completedParentMatrix 2
            (weightedJointMixedEndpointParentInteraction D.w A₀ A₁ γ))).hamiltonian) =
        (blockPeriodicMpvMapES
          (weightedJointMixedEndpointInterpolation D.w A₀ A₁ γ) N).range) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (γ : unitInterval) (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N
        (W.completedParentMatrix 2
          (weightedJointMixedEndpointParentInteraction D.w A₀ A₁ γ))).hamiltonian
        0 δ) := by
  dsimp only [JointMixedFusionData.polarEnlargedNonunitalWeakHopfRep]
  let J := jointPolarEnlargedInclusion A₀ A₁
  have hJ := jointPolarEnlargedInclusion_isometry A₀ A₁ hSpan₀ hSpan₁
  have hParent (γ : ℝ) :
      D.enlargedParentInteraction J γ =
        weightedJointMixedEndpointParentInteraction D.w A₀ A₁ γ := by
    rw [JointMixedFusionData.enlargedParentInteraction, hA₀, hA₁]
    exact isometricInteractionExtension_jointPolarEnlargedInclusion_weightedParentInteraction
      D.w A₀ A₁ hSpan₀ hSpan₁ γ
  have hInterp (γ : ℝ) :
      D.enlargedInterpolation J γ =
        weightedJointMixedEndpointInterpolation D.w A₀ A₁ γ := by
    funext x
    rw [JointMixedFusionData.enlargedInterpolation, hA₀, hA₁]
    exact rotatePhysical_jointPolarEnlargedInclusion_weightedInterpolation D.w A₀ A₁ γ x
  refine ⟨fun γ hγ ↦ ?_, ?_, ?_, fun γ hγ N hN ↦ ?_, fun γ hγ a N hN ↦ ?_,
    fun γ N hN ↦ ?_, ?_⟩
  · rw [← hParent γ]; exact D.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ hγ
  · rw [← hParent 0,
      D.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ ⟨le_rfl, zero_le_one⟩,
      hParent 0, weightedJointMixedEndpointParentInteraction_zero A₀ A₁ D.hw]
  · rw [← hParent 1,
      D.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ ⟨zero_le_one, le_rfl⟩,
      hParent 1, weightedJointMixedEndpointParentInteraction_one A₀ A₁ D.hw]
  · rw [← hParent γ]
    exact D.hamiltonian_enlargedCompletedParent_commute_total J hJ hγ hN
  · rw [← hParent γ]
    exact D.hamiltonian_enlargedCompletedParent_commute_label J hJ hγ hN a
  · rw [← hParent γ, ← hInterp γ]
    exact D.ker_hamiltonian_enlargedCompletedParent J hJ γ hN
  · obtain ⟨δ, hδ, hδ1, hGap⟩ := D.exists_uniform_enlargedCompletedParent_gap J hJ
    exact ⟨δ, hδ, hδ1, fun γ N hN ↦ by rw [← hParent γ]; exact hGap γ N hN⟩

/-- Support-projected weighted `jointMixedMPO` tensor identity for `ofJointPolar` lifted back onto
the full original-alphabet space `JointMixedPhysical d₀ d₁ D₀ D₁`. -/
theorem JointMixedFusionData.ofJointPolar_polarEnlarged_tensor {r : ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (χ₀ χ₁ : Fin r → ℕ) (hDim₀ : ∀ a, 0 < χ₀ a)
    (O₀ : ∀ a : Fin r, MPOTensor d₀ (χ₀ a)) (O₁ : ∀ a : Fin r, MPOTensor d₁ (χ₁ a))
    (hNormPol₀ : ∀ a, Kraus.IsNormal (jointPolarSupportMPO A₀ (O₀ a)))
    (hNormPol₁ : ∀ a, Kraus.IsNormal (jointPolarSupportMPO A₁ (O₁ a)))
    (N : Fin r → Fin r → Fin r → ℕ) (M : Fin r → Fin s → Fin s → ℕ)
    (hM_pos : ∀ a, ∃ x y, 0 < M a x y)
    (VF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ c)) (Fin (χ₀ a * χ₀ b)) ℂ)
    (WF₀ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₀ a * χ₀ b)) (Fin (χ₀ c)) ℂ)
    (VF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ c)) (Fin (χ₁ a * χ₁ b)) ℂ)
    (WF₁ : ∀ a b c, Fin (N a b c) → Matrix (Fin (χ₁ a * χ₁ b)) (Fin (χ₁ c)) ℂ)
    (VA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₀ y)) (Fin (χ₀ a * D₀ x)) ℂ)
    (WA₀ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₀ a * D₀ x)) (Fin (D₀ y)) ℂ)
    (VA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (D₁ y)) (Fin (χ₁ a * D₁ x)) ℂ)
    (WA₁ : ∀ a x y, Fin (M a x y) → Matrix (Fin (χ₁ a * D₁ x)) (Fin (D₁ y)) ℂ)
    (hF₀ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₀ a) (O₀ b))
      (fun q : Σ c, Fin (N a b c) ↦ O₀ q.1) (fun q ↦ VF₀ a b q.1 q.2) (fun q ↦ WF₀ a b q.1 q.2))
    (hF₁ : ∀ a b, IsBiorthogonalDecomposition (mulTensor (O₁ a) (O₁ b))
      (fun q : Σ c, Fin (N a b c) ↦ O₁ q.1) (fun q ↦ VF₁ a b q.1 q.2) (fun q ↦ WF₁ a b q.1 q.2))
    (hA₀ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₀ a) (A₀ x))
      (fun q : Σ y, Fin (M a x y) ↦ A₀ q.1) (fun q ↦ VA₀ a x q.1 q.2) (fun q ↦ WA₀ a x q.1 q.2))
    (hA₁ : ∀ a x, IsBiorthogonalDecomposition (actTensor (O₁ a) (A₁ x))
      (fun q : Σ y, Fin (M a x y) ↦ A₁ q.1) (fun q ↦ VA₁ a x q.1 q.2) (fun q ↦ WA₁ a x q.1 q.2))
    (hL : ∀ a b x y, actionLMatrix WF₀ VA₀ WA₀ a b x y = actionLMatrix WF₁ VA₁ WA₁ a b x y)
    (dual : Fin r → Fin r) (unit : Fin r) (hχ₀_unit : χ₀ unit = 1) (hχ₁_unit : χ₁ unit = 1)
    (hO₀_unit : ∀ i j : Fin d₀, O₀ unit (i, j) = if i = j then 1 else 0)
    (hO₁_unit : ∀ i j : Fin d₁, O₁ unit (i, j) = if i = j then 1 else 0)
    (hM_unit : ∀ x y : Fin s, M unit x y = if x = y then 1 else 0)
    (hVA₀_unit : ∀ x μ r' k α, VA₀ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₀_unit : ∀ x μ α k r', WA₀ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hVA₁_unit : ∀ x μ r' k α, VA₁ unit x x μ r' (finProdFinEquiv (α, k)) = if r' = k then 1 else 0)
    (hWA₁_unit : ∀ x μ α k r', WA₁ unit x x μ (finProdFinEquiv (α, k)) r' = if k = r' then 1 else 0)
    (hDistinctPol₀ : BlocksNotGaugePhaseEquiv (fun a ↦ jointPolarSupportMPO A₀ (O₀ a)))
    (w : Fin s → ℝ) (hw : ∀ x, 0 < w x)
    (dualGauge : ∀ a, DualBlockEndpointGaugeData w (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a)) (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))) :
    ((JointMixedFusionData.ofJointPolar A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ χ₀ χ₁ hDim₀ O₀ O₁
      hNormPol₀ hNormPol₁ N M hM_pos VF₀ WF₀ VF₁ WF₁ VA₀ WA₀ VA₁ WA₁ hF₀ hF₁ hA₀ hA₁ hL
      dual unit hχ₀_unit hχ₁_unit hO₀_unit hO₁_unit hM_unit hVA₀_unit hWA₀_unit hVA₁_unit
      hWA₁_unit hDistinctPol₀ w hw dualGauge).polarEnlargedNonunitalWeakHopfRep A₀ A₁
      hSpan₀ hSpan₁).tensor =
      fun pq ↦
        jointWeightScale (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) w pq.1 pq.2 •
          jointMixedMPO
            (changePhysicalBasis (jointPolarIsoMatrix A₀ * (jointPolarIsoMatrix A₀)ᴴ)
              (MPOTensor.blockSum O₀))
            (changePhysicalBasis (jointPolarIsoMatrix A₁ * (jointPolarIsoMatrix A₁)ᴴ)
              (MPOTensor.blockSum O₁))
            (jointBlockSumAnalysis VA₀) (jointBlockSumAnalysis VA₁)
            (jointBlockSumSynthesis WA₀) (jointBlockSumSynthesis WA₁) pq := by
  let D := JointMixedFusionData.ofJointPolar A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ χ₀ χ₁ hDim₀ O₀ O₁
    hNormPol₀ hNormPol₁ N M hM_pos VF₀ WF₀ VF₁ WF₁ VA₀ WA₀ VA₁ WA₁ hF₀ hF₁ hA₀ hA₁ hL
    dual unit hχ₀_unit hχ₁_unit hO₀_unit hO₁_unit hM_unit hVA₀_unit hWA₀_unit hVA₁_unit
    hWA₁_unit hDistinctPol₀ w hw dualGauge
  rw [JointMixedFusionData.polarEnlargedNonunitalWeakHopfRep, D.enlargedNonunitalWeakHopfRep_tensor]
  change changePhysicalBasis (jointPolarEnlargedInclusion A₀ A₁) (fun pq ↦
    jointWeightScale w pq.1 pq.2 •
      jointMixedMPO (MPOTensor.blockSum fun a ↦ jointPolarSupportMPO A₀ (O₀ a))
        (MPOTensor.blockSum fun a ↦ jointPolarSupportMPO A₁ (O₁ a))
        (jointBlockSumAnalysis VA₀) (jointBlockSumAnalysis VA₁)
        (jointBlockSumSynthesis WA₀) (jointBlockSumSynthesis WA₁) pq) = _
  rw [changePhysicalBasis_jointPolarEnlargedInclusion_weightedMPO w A₀ A₁,
    show (MPOTensor.blockSum fun a ↦ jointPolarSupportMPO A₀ (O₀ a)) =
      jointPolarSupportMPO A₀ (MPOTensor.blockSum O₀) from
        (changePhysicalBasis_blockSum (jointPolarIsoMatrix A₀)ᴴ O₀).symm,
    show (MPOTensor.blockSum fun a ↦ jointPolarSupportMPO A₁ (O₁ a)) =
      jointPolarSupportMPO A₁ (MPOTensor.blockSum O₁) from
        (changePhysicalBasis_blockSum (jointPolarIsoMatrix A₁)ᴴ O₁).symm,
    changePhysicalBasis_jointPolarEnlargedInclusion_jointMixedMPO A₀ A₁]

end JointPolarEnlargedInclusion

end MPSTensor.MPOSymmetry
