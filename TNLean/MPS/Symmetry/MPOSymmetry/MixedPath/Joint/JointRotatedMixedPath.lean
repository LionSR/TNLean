/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.ActiveConfigurationGap
public import TNLean.MPS.ParentHamiltonian.ParentInteraction.PhysicalEmbedding
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedMPO
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedPathGap

/-!
# The joint mixed path with a metric on the crossing sectors

The direct path between two block-injective matrix product states crosses the two auxiliary
sectors with the matrix units `|a⟩⟨b|`. This module replaces them by `R |a⟩⟨b|`, where `R` is any
invertible operator on the enlarged physical alphabet that preserves the four sectors and is the
identity on the two endpoint alphabets (`IsCrossingMetric`).

At the endpoints the crossing letters still occur at the two ends of an open chain, so that the
local ground space genuinely depends on `R` there. In a configuration of low energy they occur
at no other site. The gap of the direct path at the endpoints therefore passes to the rotated
path with a constant independent of the length (`ManyBody.
forall_hasEigenvalue_sum_placeAlong_complementMatrix`), and compactness of the parameter
interval together with a finite-window criterion gives the uniform gap.

Source: Garre-Rubio, Lootens and Molnár, arXiv:2203.12563v3, Section 5, lines 1690–1777.
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction Matrix

open scoped BigOperators Topology ComplexOrder Matrix.Norms.L2Operator

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

noncomputable section

variable {d₀ d₁ s : ℕ} {D₀ D₁ : Fin s → ℕ}

/-! ### Sectors -/

/-- The endpoint to which the left bond of a sector belongs. -/
def JointSector.fst : JointSector → Bool
  | .s00 | .s01 => false
  | .s10 | .s11 => true

/-- The endpoint to which the right bond of a sector belongs. -/
def JointSector.snd : JointSector → Bool
  | .s00 | .s10 => false
  | .s01 | .s11 => true

/-- The sector in which both bonds belong to the endpoint `b`. -/
def JointSector.diag : Bool → JointSector
  | false => .s00
  | true => .s11

theorem JointSector.eq_diag {t : JointSector} {b : Bool} (h₁ : t.fst = b) (h₂ : t.snd = b) :
    t = .diag b := by
  subst h₁; cases t <;> simp_all [fst, snd, diag]

theorem JointSector.ext_iff {t t' : JointSector} : t = t' ↔ t.fst = t'.fst ∧ t.snd = t'.snd := by
  cases t <;> cases t' <;> simp [fst, snd]

/-- The sector of a letter of the enlarged alphabet. -/
def physSector (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) : JointSector :=
  jointSector ((Fintype.equivFin _).symm p)

/-- An invertible on-site operator that preserves the four sectors and is the identity on the two
endpoint alphabets. Source context: arXiv:2203.12563, Section 5, lines 1695–1704. -/
structure IsCrossingMetric
    (R : Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
      (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) : Prop where
  /-- The operator is invertible. -/
  isUnit : IsUnit R
  /-- The sectors are preserved. -/
  sector : ∀ p q, physSector p ≠ physSector q → R p q = 0
  /-- The endpoint alphabets are fixed. -/
  endpoint : ∀ b p q, physSector q = .diag b → R p q = if p = q then 1 else 0

theorem IsCrossingMetric.one :
    IsCrossingMetric (1 : Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) _ ℂ) :=
  ⟨isUnit_one, fun _ _ h ↦ Matrix.one_apply_ne fun hpq ↦ h (congrArg _ hpq),
    fun _ _ _ _ ↦ Matrix.one_apply⟩

variable {R : Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
  (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ}

theorem IsCrossingMetric.mul_inv (hR : IsCrossingMetric R) : R * R⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit)

theorem IsCrossingMetric.inv_mul (hR : IsCrossingMetric R) : R⁻¹ * R = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit)

theorem IsCrossingMetric.inv (hR : IsCrossingMetric R) : IsCrossingMetric R⁻¹ := by
  classical
  refine ⟨⟨⟨R⁻¹, R, hR.inv_mul, hR.mul_inv⟩, rfl⟩, fun p q hpq ↦ ?_, fun b p q hq ↦ ?_⟩
  · let T := Matrix.diagonal fun u : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁) ↦
      if physSector u = physSector q then (1 : ℂ) else 0
    have hT : R * T = T * R := by
      ext u v
      simp only [T, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases huv : physSector u = physSector v
      · rw [huv, mul_comm]
      · rw [hR.sector u v huv, zero_mul, mul_zero]
    have hT' : R⁻¹ * T = T * R⁻¹ := by
      calc R⁻¹ * T = R⁻¹ * (T * R) * R⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hR.mul_inv, Matrix.mul_one]
        _ = _ := by rw [← hT, ← Matrix.mul_assoc, hR.inv_mul, Matrix.one_mul]
    simpa [T, Matrix.mul_diagonal, Matrix.diagonal_mul, hpq] using congrFun (congrFun hT' p) q
  · have h : R *ᵥ Pi.single q 1 = Pi.single q 1 := by
      ext u
      simp [hR.endpoint b u q hq, Pi.single_apply]
    have h' : R⁻¹ *ᵥ Pi.single q 1 = Pi.single q 1 := by
      conv_lhs => rw [← h]
      rw [Matrix.mulVec_mulVec, hR.inv_mul, Matrix.one_mulVec]
    simpa [Pi.single_apply] using congrFun h' p

/-! ### The rotated tensors -/

section Definitions

variable (R) (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))

/-- The enlarged tensor with rotated crossing letters.
Source: arXiv:2203.12563, Section 5, lines 1695–1704. -/
def rotatedJointMixedBase (x : Fin s) :
    MPSTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (D₀ x + D₁ x) :=
  rotatePhysical R (jointMixedEndpointBase A₀ A₁ x)

/-- The interpolating tensor with rotated crossing letters.
Source: arXiv:2203.12563, Section 5, lines 1695–1704. -/
def rotatedJointMixedInterpolation (γ : ℝ) (x : Fin s) :
    MPSTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (D₀ x + D₁ x) :=
  rotatePhysical R (jointMixedEndpointInterpolation A₀ A₁ γ x)

theorem rotatedJointMixedInterpolation_eq_base_mul (γ : ℝ) (x : Fin s)
    (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    rotatedJointMixedInterpolation R A₀ A₁ γ x p =
      rotatedJointMixedBase R A₀ A₁ x p * bondInterpolationMatrix (D₀ x) (D₁ x) γ := by
  simp only [rotatedJointMixedInterpolation, rotatedJointMixedBase, rotatePhysical_apply,
    jointMixedEndpointInterpolation, Finset.sum_mul, Matrix.smul_mul]

/-- The space of two-site ground states of the rotated path, extended to the endpoints. -/
def rotatedJointMixedLocalSpace (γ : ℝ) :
    Submodule ℂ (EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)) :=
  (blockInsertedBoundaryMap (rotatedJointMixedBase R A₀ A₁)
    (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ) 2).range

/-- The two-site interaction of the rotated path: the projection onto the complement of the
two-site ground states. Source: arXiv:2203.12563, Section 5, lines 1690–1777. -/
def rotatedJointMixedInteraction (γ : ℝ) :
    Matrix (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)
      (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) ℂ :=
  complementMatrix (rotatedJointMixedLocalSpace R A₀ A₁ γ)

theorem rotatedJointMixedInteraction_one (γ : ℝ) :
    rotatedJointMixedInteraction 1 A₀ A₁ γ = jointMixedEndpointParentInteraction A₀ A₁ γ := by
  have h : rotatedJointMixedBase 1 A₀ A₁ = jointMixedEndpointBase A₀ A₁ :=
    funext fun _ ↦ rotatePhysical_one _
  rw [rotatedJointMixedInteraction, rotatedJointMixedLocalSpace, h, complementMatrix,
    jointMixedEndpointParentInteraction]

end Definitions

/-! ### Tensor-power form -/

section TensorPower

/-- Rotating the letters acts on the inserted boundary map by the tensor power. -/
theorem insertedGroundSpaceMap_rotatePhysical {d m D : ℕ} (E : Matrix (Fin m) (Fin d) ℂ)
    (B : MPSTensor d D) (W : Matrix (Fin D) (Fin D) ℂ) (N : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) :
    insertedGroundSpaceMap (rotatePhysical E B) W N X =
      (Matrix.piKronecker fun _ : Fin N ↦ E) *ᵥ insertedGroundSpaceMap B W N X := by
  classical
  have hW : (fun j ↦ W * rotatePhysical E B j) = rotatePhysical E fun j ↦ W * B j := by
    funext j; simp [rotatePhysical, Matrix.mul_sum]
  cases N with
  | zero =>
    ext σ
    simp [insertedGroundSpaceMap_apply, Matrix.mulVec, dotProduct, Matrix.piKronecker_apply,
      Fin.prod_univ_zero]
  | succ N =>
    ext σ
    simp only [insertedGroundSpaceMap_apply, List.ofFn_succ, insertedEvalWord, hW,
      Matrix.mulVec, dotProduct, Matrix.piKronecker_apply]
    rw [evalWord_rotatePhysical_ofFn, rotatePhysical_apply,
      ← (Fin.consEquiv fun _ : Fin (N + 1) ↦ Fin d).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ,
      Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem blockInsertedBoundaryMap_rotatePhysical {d m : ℕ} {dim : Fin s → ℕ}
    (E : Matrix (Fin m) (Fin d) ℂ)
    (B : (x : Fin s) → MPSTensor d (dim x))
    (W : (x : Fin s) → Matrix (Fin (dim x)) (Fin (dim x)) ℂ) (N : ℕ)
    (v : EuclideanSpace ℂ ((x : Fin s) × (Fin (dim x) × Fin (dim x)))) :
    blockInsertedBoundaryMap (fun x ↦ rotatePhysical E (B x)) W N v =
      WithLp.toLp 2 ((Matrix.piKronecker fun _ : Fin N ↦ E) *ᵥ
        (blockInsertedBoundaryMap B W N v).ofLp) := by
  change WithLp.toLp 2 (blockInsertedGroundSpaceMap _ W N (blockBoundaryEquiv v)) =
    WithLp.toLp 2 ((Matrix.piKronecker fun _ : Fin N ↦ E) *ᵥ
      blockInsertedGroundSpaceMap B W N (blockBoundaryEquiv v))
  simp only [blockInsertedGroundSpaceMap_apply, insertedGroundSpaceMap_rotatePhysical,
    Matrix.mulVec_sum]

variable (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))

theorem piKronecker_mem_rotatedJointMixedLocalSpace {R R' : Matrix _ _ ℂ} (γ : ℝ)
    {v : EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)}
    (hv : v ∈ rotatedJointMixedLocalSpace R A₀ A₁ γ) :
    toEuclideanLin (piKronecker fun _ : Fin 2 ↦ R') v ∈
      rotatedJointMixedLocalSpace (R' * R) A₀ A₁ γ := by
  obtain ⟨X, rfl⟩ := hv
  refine ⟨X, ?_⟩
  have h : rotatedJointMixedBase (R' * R) A₀ A₁ =
      fun x ↦ rotatePhysical R' (rotatedJointMixedBase R A₀ A₁ x) := by
    funext x; exact (rotatePhysical_rotatePhysical R' R _).symm
  rw [h]
  exact blockInsertedBoundaryMap_rotatePhysical R' (rotatedJointMixedBase R A₀ A₁) _ 2 X

end TensorPower

/-! ### The two endpoints -/

section Endpoint

/-- The parameter of the endpoint `b`. -/
def endpointParam (b : Bool) : ℝ := if b then 1 else 0

/-- The projection of the enlarged bond space onto the bond space of the endpoint `b`. -/
def bondProj (x : Fin s) (b : Bool) : Matrix (Fin (D₀ x + D₁ x)) (Fin (D₀ x + D₁ x)) ℂ :=
  bondInterpolationMatrix (D₀ x) (D₁ x) (endpointParam b)

theorem bondProj_eq_diagonal (x : Fin s) (b : Bool) :
    bondProj (D₀ := D₀) (D₁ := D₁) x b =
      Matrix.diagonal fun i ↦ if (finSumFinEquiv.symm i).isRight = b then 1 else 0 := by
  rw [bondProj, bondInterpolationMatrix]
  congr 1
  funext i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> cases b <;> simp [bondInterpolationWeight, endpointParam]

variable (A₀ : (x : Fin s) → MPSTensor d₀ (D₀ x)) (A₁ : (x : Fin s) → MPSTensor d₁ (D₁ x))

private theorem bondProj_mul_base (x : Fin s) (b : Bool)
    (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    bondProj x b * jointMixedEndpointBase A₀ A₁ x p =
      if (physSector p).fst = b then jointMixedEndpointBase A₀ A₁ x p else 0 := by
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
  rw [bondProj_eq_diagonal]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [Matrix.diagonal_mul, apply_ite (fun M : Matrix _ _ ℂ ↦ M (finSumFinEquiv i) _)]
  simp only [jointMixedEndpointBase, physSector, Equiv.symm_apply_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rcases q with q | ⟨y, a, a'⟩ | ⟨y, a, a'⟩ | q
  · cases i <;> cases j <;> cases b <;>
      simp [jointMixedEndpointLetter, jointSector, JointSector.fst]
  · by_cases hxy : x = y
    · subst hxy
      cases i <;> cases j <;> cases b <;>
        simp [jointMixedEndpointLetter, jointSector, JointSector.fst]
    · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne hxy]
  · by_cases hxy : x = y
    · subst hxy
      cases i <;> cases j <;> cases b <;>
        simp [jointMixedEndpointLetter, jointSector, JointSector.fst]
    · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne hxy]
  · cases i <;> cases j <;> cases b <;>
      simp [jointMixedEndpointLetter, jointSector, JointSector.fst]

private theorem base_mul_bondProj (x : Fin s) (b : Bool)
    (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    jointMixedEndpointBase A₀ A₁ x p * bondProj x b =
      if (physSector p).snd = b then jointMixedEndpointBase A₀ A₁ x p else 0 := by
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (JointMixedPhysical d₀ d₁ D₀ D₁)).surjective p
  rw [bondProj_eq_diagonal]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rw [Matrix.mul_diagonal, apply_ite (fun M : Matrix _ _ ℂ ↦ M (finSumFinEquiv i) _)]
  simp only [jointMixedEndpointBase, physSector, Equiv.symm_apply_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  rcases q with q | ⟨y, a, a'⟩ | ⟨y, a, a'⟩ | q
  · cases i <;> cases j <;> cases b <;>
      simp [jointMixedEndpointLetter, jointSector, JointSector.snd]
  · by_cases hxy : x = y
    · subst hxy
      cases i <;> cases j <;> cases b <;>
        simp [jointMixedEndpointLetter, jointSector, JointSector.snd]
    · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne hxy]
  · by_cases hxy : x = y
    · subst hxy
      cases i <;> cases j <;> cases b <;>
        simp [jointMixedEndpointLetter, jointSector, JointSector.snd]
    · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne hxy]
  · cases i <;> cases j <;> cases b <;>
      simp [jointMixedEndpointLetter, jointSector, JointSector.snd]

private theorem ite_zero_sum {ι E : Type*} [Fintype ι] [AddCommMonoid E] (P : Prop) [Decidable P]
    (f : ι → E) : ∑ q, (if P then f q else 0) = if P then ∑ q, f q else 0 := by
  split_ifs <;> simp

private theorem bondProj_mul_rotatedBase (hR : IsCrossingMetric R) (x : Fin s) (b : Bool)
    (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    bondProj x b * rotatedJointMixedBase R A₀ A₁ x p =
      if (physSector p).fst = b then rotatedJointMixedBase R A₀ A₁ x p else 0 := by
  simp only [rotatedJointMixedBase, rotatePhysical_apply, Matrix.mul_sum, Matrix.mul_smul,
    bondProj_mul_base]
  rw [← ite_zero_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hpq : physSector p = physSector q
  · rw [hpq]; split_ifs <;> simp
  · rw [hR.sector p q hpq]; simp

private theorem rotatedBase_mul_bondProj (hR : IsCrossingMetric R) (x : Fin s) (b : Bool)
    (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    rotatedJointMixedBase R A₀ A₁ x p * bondProj x b =
      if (physSector p).snd = b then rotatedJointMixedBase R A₀ A₁ x p else 0 := by
  simp only [rotatedJointMixedBase, rotatePhysical_apply, Matrix.sum_mul, Matrix.smul_mul,
    base_mul_bondProj]
  rw [← ite_zero_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hpq : physSector p = physSector q
  · rw [hpq]; split_ifs <;> simp
  · rw [hR.sector p q hpq]; simp

/-- The sector patterns on two neighbouring sites allowed at the endpoint `b`: the bond between
the two sites belongs to `b`. -/
def ActivePair (b : Bool) (t : Fin 2 → JointSector) : Prop :=
  (t 0).snd = b ∧ (t 1).fst = b

private def twoSiteVector (R : Matrix (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁))
      (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ)
    (b : Bool) (X : (x : Fin s) → Matrix (Fin (D₀ x + D₁ x)) (Fin (D₀ x + D₁ x)) ℂ)
    (σ : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) : ℂ :=
  ∑ x, Matrix.trace (rotatedJointMixedBase R A₀ A₁ x (σ 0) *
    (bondProj x b * rotatedJointMixedBase R A₀ A₁ x (σ 1)) * X x)

private theorem mem_localSpace_iff (b : Bool)
    (v : EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)) :
    v ∈ rotatedJointMixedLocalSpace R A₀ A₁ (endpointParam b) ↔
      ∃ X, ∀ σ, v σ = twoSiteVector A₀ A₁ R b X σ := by
  have hval (X) (σ) : blockInsertedGroundSpaceMap (rotatedJointMixedBase R A₀ A₁)
      (fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) (endpointParam b)) 2 X σ =
      twoSiteVector A₀ A₁ R b X σ := by
    simp [twoSiteVector, insertedGroundSpaceMap_apply, List.ofFn_succ, insertedEvalWord,
      Kraus.evalWord_cons, bondProj]
  rw [rotatedJointMixedLocalSpace, mem_range_blockInsertedBoundaryMap_iff]
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨X, fun σ ↦ (congrFun hX σ).symm.trans (hval X σ)⟩
  · rintro ⟨X, hX⟩
    exact ⟨X, funext fun σ ↦ (hval X σ).trans (hX σ).symm⟩

private theorem twoSiteVector_of_not_active (hR : IsCrossingMetric R) (b : Bool)
    (X : (x : Fin s) → Matrix (Fin (D₀ x + D₁ x)) (Fin (D₀ x + D₁ x)) ℂ)
    (σ : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) (h : ¬ ActivePair b (physSector ∘ σ)) :
    twoSiteVector A₀ A₁ R b X σ = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  rcases not_and_or.mp h with h | h
  all_goals change ¬ _ = _ at h
  all_goals simp only [Function.comp_apply] at h
  · rw [← Matrix.mul_assoc (rotatedJointMixedBase R A₀ A₁ x (σ 0)),
      rotatedBase_mul_bondProj A₀ A₁ hR, ite_eq_right h]
    simp
  · rw [bondProj_mul_rotatedBase A₀ A₁ hR, ite_eq_right h]
    simp

theorem rotatedJointMixedLocalSpace_apply_eq_zero (hR : IsCrossingMetric R) (b : Bool)
    {v : EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)}
    (hv : v ∈ rotatedJointMixedLocalSpace R A₀ A₁ (endpointParam b))
    (σ : Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) (h : ¬ ActivePair b (physSector ∘ σ)) :
    v σ = 0 := by
  obtain ⟨X, hX⟩ := (mem_localSpace_iff A₀ A₁ b v).mp hv
  rw [hX, twoSiteVector_of_not_active A₀ A₁ hR b X σ h]

/-- At an endpoint the local ground spaces split along the sector patterns: the outer bonds of a
two-site vector can be restricted by restricting its boundary matrix. -/
theorem rotatedJointMixedLocalSpace_graded (hR : IsCrossingMetric R) (b : Bool)
    {v : EuclideanSpace ℂ (Cfg (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2)}
    (hv : v ∈ rotatedJointMixedLocalSpace R A₀ A₁ (endpointParam b)) (t : Fin 2 → JointSector) :
    ∃ u ∈ rotatedJointMixedLocalSpace R A₀ A₁ (endpointParam b), ∀ σ,
      (physSector ∘ σ = t → u σ = v σ) ∧ (physSector ∘ σ ≠ t → u σ = 0) := by
  by_cases ht : ActivePair b t
  · obtain ⟨X, hX⟩ := (mem_localSpace_iff A₀ A₁ b v).mp hv
    let X' := fun x ↦ bondProj x (t 1).snd * X x * bondProj x (t 0).fst
    have hval (σ) : twoSiteVector A₀ A₁ R b X' σ =
        if (physSector (σ 0)).fst = (t 0).fst ∧ (physSector (σ 1)).snd = (t 1).snd then
          twoSiteVector A₀ A₁ R b X σ else 0 := by
      have hterm (x : Fin s) : Matrix.trace (rotatedJointMixedBase R A₀ A₁ x (σ 0) *
          (bondProj x b * rotatedJointMixedBase R A₀ A₁ x (σ 1)) * X' x) =
          Matrix.trace ((bondProj x (t 0).fst * rotatedJointMixedBase R A₀ A₁ x (σ 0)) *
            (bondProj x b * (rotatedJointMixedBase R A₀ A₁ x (σ 1) * bondProj x (t 1).snd)) *
              X x) := by
        rw [Matrix.trace_mul_comm]
        conv_rhs => rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
        rw [Matrix.trace_mul_comm]
        simp only [X', Matrix.mul_assoc]
      rw [twoSiteVector, Finset.sum_congr rfl fun x _ ↦ hterm x]
      simp only [twoSiteVector, bondProj_mul_rotatedBase A₀ A₁ hR,
        rotatedBase_mul_bondProj A₀ A₁ hR]
      by_cases h₁ : (physSector (σ 0)).fst = (t 0).fst <;>
        by_cases h₂ : (physSector (σ 1)).snd = (t 1).snd <;>
        simp [h₁, h₂, bondProj_mul_rotatedBase A₀ A₁ hR]
    refine ⟨WithLp.toLp 2 (twoSiteVector A₀ A₁ R b X'),
      (mem_localSpace_iff A₀ A₁ b _).mpr ⟨X', fun _ ↦ rfl⟩, fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩⟩
    · change twoSiteVector A₀ A₁ R b X' σ = _
      rw [hval, hX, ite_eq_left]
      subst hσ
      exact ⟨rfl, rfl⟩
    · change twoSiteVector A₀ A₁ R b X' σ = 0
      rw [hval]
      split_ifs with hout
      · refine twoSiteVector_of_not_active A₀ A₁ hR b X σ fun hact ↦ hσ (funext fun i ↦ ?_)
        fin_cases i
        · exact JointSector.ext_iff.mpr ⟨hout.1, hact.1.trans ht.1.symm⟩
        · exact JointSector.ext_iff.mpr ⟨hact.2.trans ht.2.symm, hout.2⟩
      · rfl
  · refine ⟨0, Submodule.zero_mem _, fun σ ↦ ⟨fun hσ ↦ ?_, fun _ ↦ rfl⟩⟩
    exact (rotatedJointMixedLocalSpace_apply_eq_zero A₀ A₁ hR b hv σ (hσ ▸ ht)).symm

/-- **Endpoint gaps pass from the direct to the rotated path**, for every arrangement of windows
that contains all neighbouring pairs of a chain; the constant does not depend on the length. -/
theorem exists_pos_forall_endpoint_gap (hR : IsCrossingMetric R) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (b : Bool) (N : ℕ) (ι : Type) [Fintype ι] (w : ι → Fin 2 ↪ Fin N),
      (∀ (t : ℕ) (ht : t + 2 ≤ N), ∃ i, w i = chainWindow t ht) →
      (∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin (∑ i, placeAlong
        (X := fun _ ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (w i)
          (jointMixedEndpointParentInteraction A₀ A₁ (endpointParam b)))) μ →
          μ = 0 ∨ (δ : ℂ) ≤ μ) →
      ∀ μ : ℂ, Module.End.HasEigenvalue (toEuclideanLin (∑ i, placeAlong
        (X := fun _ ↦ Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (w i)
          (rotatedJointMixedInteraction R A₀ A₁ (endpointParam b)))) μ →
          μ = 0 ∨ (η : ℂ) ≤ μ := by
  classical
  refine ⟨min (δ / ((max 1 ‖R⁻¹‖ ^ 2 + 1) ^ 2 * (max 1 ‖R‖ ^ 2 + 1) ^ 2)) 1, by positivity,
    fun b N ι _ w hw hGap ↦ ?_⟩
  rw [← rotatedJointMixedInteraction_one] at hGap
  refine forall_hasEigenvalue_sum_placeAlong_complementMatrix physSector (ActivePair b) w
    (R := R) (R' := R⁻¹) (c₀ := .diag b) (k := 2)
    (fun v hv ↦ rotatedJointMixedLocalSpace_graded A₀ A₁ .one b hv)
    (fun v hv ↦ rotatedJointMixedLocalSpace_graded A₀ A₁ hR b hv)
    (fun v hv σ hσ ↦ rotatedJointMixedLocalSpace_apply_eq_zero A₀ A₁ hR b hv σ hσ)
    hR.mul_inv hR.sector hR.inv.sector (hR.endpoint b) (hR.inv.endpoint b)
    (fun v hv ↦ by simpa using piKronecker_mem_rotatedJointMixedLocalSpace A₀ A₁ _ (R' := R) hv)
    (fun v hv ↦ by
      simpa [hR.inv_mul] using
        piKronecker_mem_rotatedJointMixedLocalSpace A₀ A₁ _ (R' := R⁻¹) hv)
    (Finset.univ.filter fun v : Fin N ↦ v.val = 0 ∨ v.val + 1 = N) ?_ ?_ hδ hGap
  · by_cases hN : N = 0
    · subst hN; exact (Finset.card_le_univ _).trans (by simp)
    · refine (Finset.card_le_card (t := {⟨0, by omega⟩, ⟨N - 1, by omega⟩}) fun v hv ↦ ?_).trans
        Finset.card_le_two
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
  · intro σ hσ v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hv
    obtain ⟨i, hi⟩ := hw (v.val - 1) (by omega)
    obtain ⟨j, hj⟩ := hw v.val (by omega)
    have h₁ := (hσ i).2
    have h₂ := (hσ j).1
    have e₁ : w i 1 = v := by
      rw [hi]; exact Fin.ext (by rw [val_chainWindow]; change v.val - 1 + 1 = _; omega)
    have e₂ : w j 0 = v := by
      rw [hj]; exact Fin.ext (by rw [val_chainWindow]; rfl)
    change (physSector (σ (w i 1))).fst = b at h₁
    change (physSector (σ (w j 0))).snd = b at h₂
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact JointSector.eq_diag h₁ h₂

end Endpoint

end

end MPSTensor.MPOSymmetry
