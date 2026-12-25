/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedEndpointActiveFrame
public import QICLean.Analysis.FunctionalCalculus.MatrixPolar
public import QICLean.Algebra.Hermitian.ProjectionMatrixRange
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Gap.MixedEndpointOpenKernel
import TNLean.MPS.Symmetry.MPOSymmetry.OperatorInstances
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Spectral.Eigenvalue.MatrixReindexEuclidean
import QICLean.Spectral.Gap.PositiveComparisonGap

/-!
# Boundary normalization and spectator-core identification on the open chain

At `γ = 0` on an open chain of length `n + 3`, applying the positive polar factors `P_L⁻¹` and
`P_R⁻¹` at the left and right boundary sites defines an invertible product linear map
`jointChainNormalizationEquiv` whose forward and inverse operator norms are bounded independently
of `n`.

This module proves:
* `jointChainNormalizedHamiltonian_conj_eq_normalizedSum`: under `jointChainConfigEquiv`, the
  normalized active-chain Hamiltonian `jointChainNormalizedHamiltonian` conjugates to
  `jointEndpointNormalizedSum A₀ (D₀ + D₁) (D₀ + D₁) n`;
* `jointChainNormalization_deformed_edge`: each compressed edge projection is the deformed
  constraint projection of the corresponding normalized edge projection under
  `jointChainNormalizationEquiv` (and vice versa);
* `jointChainNormalizedHamiltonian_gap_of_compressed` and
  `jointChainCompressedHamiltonian_gap_of_normalized`: two-way volume-independent spectral gap
  transport between `jointChainCompressedHamiltonian` and `jointChainNormalizedHamiltonian`.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5, lines 1695–1777.
-/

@[expose] public section

open MPTensor ManyBody ManyBody.Interaction

open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

noncomputable section

variable {d₀ d₁ r : ℕ} {D₀ D₁ : Fin r → ℕ}

/-- On-site boundary-normalization matrices `P_L⁻¹ ⊗ I ⊗ P_R⁻¹`. -/
def jointChainNormMatrix
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (n : ℕ) :
    (s : JointChainSite n) →
      Matrix (JointChainAlphabet d₀ D₀ D₁ n s) (JointChainAlphabet d₀ D₀ D₁ n s) ℂ
  | .left => (Matrix.polarPos (jointMixedFirstBoundaryColumns A₀ A₁))⁻¹
  | .bulk _ => 1
  | .right => (Matrix.polarPos (jointMixedLastBoundaryColumns A₀ A₁))⁻¹

/-- Inverse on-site boundary-normalization matrices `P_L ⊗ I ⊗ P_R`. -/
def jointChainNormInvMatrix
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (n : ℕ) :
    (s : JointChainSite n) →
      Matrix (JointChainAlphabet d₀ D₀ D₁ n s) (JointChainAlphabet d₀ D₀ D₁ n s) ℂ
  | .left => Matrix.polarPos (jointMixedFirstBoundaryColumns A₀ A₁)
  | .bulk _ => 1
  | .right => Matrix.polarPos (jointMixedLastBoundaryColumns A₀ A₁)

private theorem jointChainNormMatrix_mul_inv
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (n : ℕ) (s : JointChainSite n) :
    jointChainNormMatrix A₀ A₁ n s * jointChainNormInvMatrix A₀ A₁ n s = 1 ∧
      jointChainNormInvMatrix A₀ A₁ n s * jointChainNormMatrix A₀ A₁ n s = 1 := by
  cases s with
  | left =>
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.posDef_polarPos_of_injective _
        (jointMixedFirstBoundaryColumns_injective A₀ A₁ h₀ h₁)).isUnit
    exact ⟨Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet⟩
  | bulk _ => simp [jointChainNormMatrix, jointChainNormInvMatrix]
  | right =>
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.posDef_polarPos_of_injective _
        (jointMixedLastBoundaryColumns_injective A₀ A₁ h₀ h₁)).isUnit
    exact ⟨Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet⟩

/-- Volume-independent operator-norm bound for `P_L⁻¹ ⊗ I ⊗ P_R⁻¹`. -/
def jointBoundaryForwardBound
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) : ℝ :=
  max 1 ‖(Matrix.polarPos (jointMixedFirstBoundaryColumns A₀ A₁))⁻¹‖ *
    max 1 ‖(Matrix.polarPos (jointMixedLastBoundaryColumns A₀ A₁))⁻¹‖

/-- Volume-independent operator-norm bound for `P_L ⊗ I ⊗ P_R`. -/
def jointBoundaryInverseBound
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) : ℝ :=
  max 1 ‖Matrix.polarPos (jointMixedFirstBoundaryColumns A₀ A₁)‖ *
    max 1 ‖Matrix.polarPos (jointMixedLastBoundaryColumns A₀ A₁)‖

/-- Positivity of `jointBoundaryForwardBound`. -/
theorem jointBoundaryForwardBound_pos
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) :
    0 < jointBoundaryForwardBound A₀ A₁ :=
  mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- Positivity of `jointBoundaryInverseBound`. -/
theorem jointBoundaryInverseBound_pos
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) :
    0 < jointBoundaryInverseBound A₀ A₁ :=
  mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

private theorem norm_piKronecker_jointChainNormMatrix_le
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (n : ℕ) :
    ‖Matrix.piKronecker (jointChainNormMatrix A₀ A₁ n)‖ ≤ jointBoundaryForwardBound A₀ A₁ := by
  have heq : Matrix.piKronecker (jointChainNormMatrix A₀ A₁ n) =
      placeAt (X := JointChainAlphabet d₀ D₀ D₁ n) .left
          (Matrix.polarPos (jointMixedFirstBoundaryColumns A₀ A₁))⁻¹ *
        placeAt (X := JointChainAlphabet d₀ D₀ D₁ n) .right
          (Matrix.polarPos (jointMixedLastBoundaryColumns A₀ A₁))⁻¹ := by
    rw [placeAt_eq_piKronecker, placeAt_eq_piKronecker, Matrix.piKronecker_mul]
    congr 1; funext s; cases s <;> simp [jointChainNormMatrix]
  rw [heq]
  refine (norm_mul_le _ _).trans ?_
  exact mul_le_mul ((norm_placeAt_le _ _).trans (le_max_right _ _))
    ((norm_placeAt_le _ _).trans (le_max_right _ _)) (norm_nonneg _)
    (le_trans zero_le_one (le_max_left _ _))

private theorem norm_piKronecker_jointChainNormInvMatrix_le
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x)) (n : ℕ) :
    ‖Matrix.piKronecker (jointChainNormInvMatrix A₀ A₁ n)‖ ≤ jointBoundaryInverseBound A₀ A₁ := by
  have heq : Matrix.piKronecker (jointChainNormInvMatrix A₀ A₁ n) =
      placeAt (X := JointChainAlphabet d₀ D₀ D₁ n) .left
          (Matrix.polarPos (jointMixedFirstBoundaryColumns A₀ A₁)) *
        placeAt (X := JointChainAlphabet d₀ D₀ D₁ n) .right
          (Matrix.polarPos (jointMixedLastBoundaryColumns A₀ A₁)) := by
    rw [placeAt_eq_piKronecker, placeAt_eq_piKronecker, Matrix.piKronecker_mul]
    congr 1; funext s; cases s <;> simp [jointChainNormInvMatrix]
  rw [heq]
  refine (norm_mul_le _ _).trans ?_
  exact mul_le_mul ((norm_placeAt_le _ _).trans (le_max_right _ _))
    ((norm_placeAt_le _ _).trans (le_max_right _ _)) (norm_nonneg _)
    (le_trans zero_le_one (le_max_left _ _))

private theorem conj_rightFiberwiseMap_apply {J I S : Type*} [Fintype J] [Fintype I] [Fintype S]
    (e : J ≃ I × S) (T : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I)
    (v : EuclideanSpace ℂ J) (j : J) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e).symm.toLinearEquiv.conj
      (ContinuousLinearMap.rightFiberwiseMap (S := S) T.toContinuousLinearMap).toLinearMap v j =
    T (WithLp.toLp 2 fun i ↦ v (e.symm (i, (e j).2))) (e j).1 := by
  have hRF (x : EuclideanSpace ℂ (I × S)) (z : I × S) :
      ContinuousLinearMap.rightFiberwiseMap (S := S) T.toContinuousLinearMap x z =
        T (ContinuousLinearMap.rightFiber x z.2) z.1 := by
    rcases z with ⟨i, s⟩
    exact ContinuousLinearMap.rightFiberwiseMap_apply_apply _ x i s
  simp [LinearEquiv.conj_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, hRF, ContinuousLinearMap.rightFiber]

private theorem jointChainNormalizedHamiltonian_conj_first
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)) (D₁ : Fin r → ℕ) (n : ℕ) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (jointChainConfigEquiv d₀ D₀ D₁ n)).toLinearEquiv.conj
        (Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
          (jointChainEdgeWindow n .first) (jointChainNormalizedEdgeMatrix A₀ D₁ n .first))) =
      jointEndpointNormalizedFirstTerm A₀ (fun x ↦ D₀ x + D₁ x) (fun x ↦ D₀ x + D₁ x) n := by
  let eF := jointEndpointChainFirstEquiv d₀ n D₀ (fun x ↦ D₀ x + D₁ x) (fun x ↦ D₀ x + D₁ x)
  let T :=
    (jointEndpointFirstEdgeCoreSupportES A₀ (fun x ↦ D₀ x + D₁ x))ᗮ.starProjection.toLinearMap
  let TM := Matrix.toEuclideanLin.symm T
  apply LinearMap.ext; intro v; apply PiLp.ext; rintro ⟨l, σ, t⟩
  have hRHS : jointEndpointNormalizedFirstTerm A₀ (fun x ↦ D₀ x + D₁ x)
        (fun x ↦ D₀ x + D₁ x) n v (l, σ, t) =
      ∑ p : JointMixedFirstBoundaryIndex D₀ D₁ × Fin d₀,
        TM (l, σ 0) p * v (eF.symm (p, Fin.tail σ, t)) := by
    have hrf := conj_rightFiberwiseMap_apply eF T v (l, σ, t)
    have hTM : T = Matrix.toEuclideanLin TM := (LinearEquiv.apply_symm_apply _ T).symm
    change (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eF).symm.toLinearEquiv.conj
      (ContinuousLinearMap.rightFiberwiseMap T.toContinuousLinearMap).toLinearMap v (l, σ, t) = _
    rw [hrf, hTM]
    simp [Matrix.mulVec, dotProduct, eF, jointEndpointChainFirstEquiv]
  rw [hRHS]
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct,
    placeAlong_apply, jointChainNormalizedEdgeMatrix, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← (jointChainConfigEquiv d₀ D₀ D₁ n).symm.sum_comp,
    ← eF.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single (Fin.tail σ, t)]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨l', i'⟩
    have hcond : ∀ s : JointChainSite n, (∀ u : Fin 2, jointChainEdgeWindow n .first u ≠ s) →
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (l, σ, t) s =
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (eF.symm ((l', i'), Fin.tail σ, t)) s := by
      intro s hs
      cases s with
      | left => exact (hs 0 rfl).elim
      | right => rfl
      | bulk k =>
        refine Fin.cases (fun h ↦ (h 1 rfl).elim) (fun j _ ↦ ?_) k hs
        rfl
    rw [ite_eq_left hcond]
    rfl
  · intro sp _ hsp
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hnot : ¬ ∀ s : JointChainSite n, (∀ u : Fin 2, jointChainEdgeWindow n .first u ≠ s) →
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (l, σ, t) s =
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (eF.symm (p, sp)) s := by
      intro h
      apply hsp
      rcases sp with ⟨τ, t'⟩
      refine Prod.ext (funext fun j ↦ ?_) ?_
      · have := h (.bulk j.succ) (fun u hu ↦ by
          fin_cases u
          · change JointChainSite.left = _ at hu; cases hu
          · change JointChainSite.bulk 0 = _ at hu; cases hu)
        exact this.symm
      · exact (h .right (fun u hu ↦ by
          fin_cases u
          · change JointChainSite.left = _ at hu; cases hu
          · change JointChainSite.bulk 0 = _ at hu; cases hu)).symm
    rw [ite_eq_right hnot, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private theorem jointChainNormalizedHamiltonian_conj_last
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)) (D₁ : Fin r → ℕ) (n : ℕ) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (jointChainConfigEquiv d₀ D₀ D₁ n)).toLinearEquiv.conj
        (Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
          (jointChainEdgeWindow n .last) (jointChainNormalizedEdgeMatrix A₀ D₁ n .last))) =
      jointEndpointNormalizedLastTerm A₀ (fun x ↦ D₀ x + D₁ x) (fun x ↦ D₀ x + D₁ x) n := by
  let eL := jointEndpointChainLastEquiv d₀ n D₀ (fun x ↦ D₀ x + D₁ x) (fun x ↦ D₀ x + D₁ x)
  let T :=
    (jointEndpointLastEdgeCoreSupportES A₀ (fun x ↦ D₀ x + D₁ x))ᗮ.starProjection.toLinearMap
  let TM := Matrix.toEuclideanLin.symm T
  apply LinearMap.ext; intro v; apply PiLp.ext; rintro ⟨l, σ, t⟩
  have hRHS : jointEndpointNormalizedLastTerm A₀ (fun x ↦ D₀ x + D₁ x)
        (fun x ↦ D₀ x + D₁ x) n v (l, σ, t) =
      ∑ p : Fin d₀ × JointMixedLastBoundaryIndex D₀ D₁,
        TM (σ (Fin.last n), t) p * v (eL.symm (p, l, Fin.init σ)) := by
    have hrf := conj_rightFiberwiseMap_apply eL T v (l, σ, t)
    have hTM : T = Matrix.toEuclideanLin TM := (LinearEquiv.apply_symm_apply _ T).symm
    change (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eL).symm.toLinearEquiv.conj
      (ContinuousLinearMap.rightFiberwiseMap T.toContinuousLinearMap).toLinearMap v (l, σ, t) = _
    rw [hrf, hTM]
    simp [Matrix.mulVec, dotProduct, eL, jointEndpointChainLastEquiv]
  rw [hRHS]
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct,
    placeAlong_apply, jointChainNormalizedEdgeMatrix, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← (jointChainConfigEquiv d₀ D₀ D₁ n).symm.sum_comp,
    ← eL.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single (l, Fin.init σ)]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rcases p with ⟨i', t'⟩
    have hcond : ∀ s : JointChainSite n, (∀ u : Fin 2, jointChainEdgeWindow n .last u ≠ s) →
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (l, σ, t) s =
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (eL.symm ((i', t'), l, Fin.init σ)) s := by
      intro s hs
      cases s with
      | left => rfl
      | right => exact (hs 1 rfl).elim
      | bulk k =>
        refine Fin.lastCases (fun h ↦ (h 0 rfl).elim) (fun j _ ↦ ?_) k hs
        change σ j.castSucc = Fin.snoc (Fin.init σ) i' j.castSucc
        rw [Fin.snoc_castSucc]; rfl
    rw [ite_eq_left hcond]
    have hcol : (lastEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n fun u ↦
          (jointChainConfigEquiv d₀ D₀ D₁ n).symm (eL.symm ((i', t'), l, Fin.init σ))
            (jointChainEdgeWindow n .last u)) = (i', t') :=
      Prod.ext (by change Fin.snoc (Fin.init σ) i' (Fin.last n) = i'; simp) rfl
    rw [hcol, Equiv.apply_symm_apply]
    rfl
  · intro sp _ hsp
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rcases p with ⟨i', t'⟩
    have hnot : ¬ ∀ s : JointChainSite n, (∀ u : Fin 2, jointChainEdgeWindow n .last u ≠ s) →
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (l, σ, t) s =
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (eL.symm ((i', t'), sp)) s := by
      intro h
      apply hsp
      rcases sp with ⟨l', τ⟩
      refine Prod.ext ?_ (funext fun j ↦ ?_)
      · exact (h .left (fun u hu ↦ by
          fin_cases u
          · change JointChainSite.bulk (Fin.last n) = _ at hu; cases hu
          · change JointChainSite.right = _ at hu; cases hu)).symm
      · have h1 := h (.bulk j.castSucc) (fun u hu ↦ by
          fin_cases u
          · change JointChainSite.bulk (Fin.last n) = JointChainSite.bulk j.castSucc at hu
            exact Fin.castSucc_ne_last j (JointChainSite.bulk.inj hu).symm
          · change JointChainSite.right = _ at hu; cases hu)
        have h2 : (jointChainConfigEquiv d₀ D₀ D₁ n).symm (eL.symm ((i', t'), l', τ))
            (.bulk j.castSucc) = τ j := by
          change Fin.snoc (α := fun _ ↦ Fin d₀) τ i' j.castSucc = τ j
          simp
        exact h2.symm.trans h1.symm
    rw [ite_eq_right hnot, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private theorem jointChainNormalizedHamiltonian_conj_bulk
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)) (D₁ : Fin r → ℕ) (n : ℕ) :
    (∑ k : Fin n,
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
          (jointChainConfigEquiv d₀ D₀ D₁ n)).toLinearEquiv.conj
        (Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
          (jointChainEdgeWindow n (.interior k))
          (jointChainNormalizedEdgeMatrix A₀ D₁ n (.interior k))))) =
      jointEndpointNormalizedBulkTerm A₀ (fun x ↦ D₀ x + D₁ x) (fun x ↦ D₀ x + D₁ x) (n + 1) := by
  let eB := jointEndpointChainBulkEquiv d₀ (n + 1) D₀ (fun x ↦ D₀ x + D₁ x) (fun x ↦ D₀ x + D₁ x)
  apply LinearMap.ext; intro v; apply PiLp.ext; rintro ⟨l, σ, t⟩
  rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hRHS := conj_rightFiberwiseMap_apply eB
    (Matrix.toEuclideanLin
      (parentChainInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) A₀) 2 (n + 1)).hamiltonian)
    v (l, σ, t)
  change _ = (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eB).symm.toLinearEquiv.conj
    (ContinuousLinearMap.rightFiberwiseMap (Matrix.toEuclideanLin
      (parentChainInteraction (toTensorFromBlocks (μ := fun _ ↦ 1) A₀) 2
        (n + 1)).hamiltonian).toContinuousLinearMap).toLinearMap v (l, σ, t)
  rw [hRHS]
  simp only [eB, jointEndpointChainBulkEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  rw [ManyBody.LocalInteraction.hamiltonian, map_sum, LinearMap.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  have hcard : n + 1 + 1 - 2 = n := by omega
  refine Fintype.sum_equiv (finCongr hcard.symm) _ _ fun k ↦ ?_
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_symm_toLinearEquiv,
    LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct,
    placeAlong_apply, jointChainNormalizedEdgeMatrix, Matrix.reindex_apply,
    Matrix.submatrix_apply, ofPlaceAlong_term, finCongr_apply, Fin.val_cast,
    Equiv.symm_symm]
  rw [← (jointChainConfigEquiv d₀ D₀ D₁ n).symm.sum_comp,
    ← eB.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    Finset.sum_eq_single (l, t)]
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hcond : (∀ s : JointChainSite n,
          (∀ u : Fin 2, jointChainEdgeWindow n (.interior k) u ≠ s) →
          (jointChainConfigEquiv d₀ D₀ D₁ n).symm (l, σ, t) s =
          (jointChainConfigEquiv d₀ D₀ D₁ n).symm (eB.symm (τ, l, t)) s) ↔
        (∀ j : Fin (n + 1),
          (∀ u : Fin 2, chainWindow (N := n + 1) (k := 2) k.val (by omega) u ≠ j) →
          σ j = τ j) := by
      constructor
      · intro h j hj
        refine h (.bulk j) fun u hu ↦ hj u ?_
        fin_cases u
        · change JointChainSite.bulk k.castSucc = _ at hu
          cases hu; exact Fin.ext (by simp)
        · change JointChainSite.bulk k.succ = _ at hu
          cases hu; exact Fin.ext (by simp)
      · intro h s hs
        cases s with
        | left => rfl
        | right => rfl
        | bulk j =>
          refine h j fun u hu ↦ hs u ?_
          fin_cases u
          · change JointChainSite.bulk k.castSucc = JointChainSite.bulk j
            exact congrArg JointChainSite.bulk (Fin.ext (by
              have := congrArg Fin.val hu; simpa using this))
          · change JointChainSite.bulk k.succ = JointChainSite.bulk j
            exact congrArg JointChainSite.bulk (Fin.ext (by
              have := congrArg Fin.val hu; simpa using this))
    have harg (ρ : Cfg d₀ (n + 1)) :
        interiorEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n k
          (fun u ↦ (jointChainConfigEquiv d₀ D₀ D₁ n).symm (l, ρ, t)
            (jointChainEdgeWindow n (.interior k) u)) =
        fun u ↦ ρ (chainWindow (N := n + 1) (k := 2) k.val (by omega) u) := by
      funext u
      fin_cases u
      · exact congrArg ρ (Fin.ext (by simp))
      · exact congrArg ρ (Fin.ext (by simp))
    rw [Equiv.apply_symm_apply]
    congr 1
    by_cases hc : ∀ s : JointChainSite n,
        (∀ u : Fin 2, jointChainEdgeWindow n (.interior k) u ≠ s) →
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (l, σ, t) s =
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (eB.symm (τ, l, t)) s
    · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
      change LinearMap.toMatrix' (parentInteraction (toTensorFromBlocks (fun _ ↦ 1) A₀) 2)
        (interiorEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n k fun u ↦
          (jointChainConfigEquiv d₀ D₀ D₁ n).symm (l, σ, t)
            (jointChainEdgeWindow n (.interior k) u))
        (interiorEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n k fun u ↦
          (jointChainConfigEquiv d₀ D₀ D₁ n).symm (l, τ, t)
            (jointChainEdgeWindow n (.interior k) u)) = _
      rw [harg σ, harg τ]
    · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)]
  · intro lr _ hlr
    refine Finset.sum_eq_zero fun τ _ ↦ ?_
    have hnot : ¬ ∀ s : JointChainSite n,
        (∀ u : Fin 2, jointChainEdgeWindow n (.interior k) u ≠ s) →
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (l, σ, t) s =
        (jointChainConfigEquiv d₀ D₀ D₁ n).symm (eB.symm (τ, lr)) s := by
      intro h
      apply hlr
      refine Prod.ext ?_ ?_
      · exact (h .left (fun u hu ↦ by
          fin_cases u
          · change JointChainSite.bulk k.castSucc = _ at hu; cases hu
          · change JointChainSite.bulk k.succ = _ at hu; cases hu)).symm
      · exact (h .right (fun u hu ↦ by
          fin_cases u
          · change JointChainSite.bulk k.castSucc = _ at hu; cases hu
          · change JointChainSite.bulk k.succ = _ at hu; cases hu)).symm
    rw [ite_eq_right hnot, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Under `jointChainConfigEquiv`, the normalized active-chain Hamiltonian
`jointChainNormalizedHamiltonian` conjugates to `jointEndpointNormalizedSum`. -/
theorem jointChainNormalizedHamiltonian_conj_eq_normalizedSum
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x)) (D₁ : Fin r → ℕ) (n : ℕ) :
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (jointChainConfigEquiv d₀ D₀ D₁ n)).toLinearEquiv.conj
        (jointChainNormalizedHamiltonian A₀ D₁ n) =
      jointEndpointNormalizedSum A₀ (fun x ↦ D₀ x + D₁ x) (fun x ↦ D₀ x + D₁ x) n := by
  have hterm_eq (e₁ e₂ : JointChainEdge n) (h : e₁ = e₂) :
      Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
          (jointChainEdgeWindow n e₁) (jointChainNormalizedEdgeMatrix A₀ D₁ n e₁)) =
        Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
          (jointChainEdgeWindow n e₂) (jointChainNormalizedEdgeMatrix A₀ D₁ n e₂)) := by
    subst h; rfl
  have hsum_split :
      jointChainNormalizedHamiltonian A₀ D₁ n =
        Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
            (jointChainEdgeWindow n .first) (jointChainNormalizedEdgeMatrix A₀ D₁ n .first)) +
        (∑ k : Fin n,
          Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
            (jointChainEdgeWindow n (.interior k))
            (jointChainNormalizedEdgeMatrix A₀ D₁ n (.interior k)))) +
        Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
            (jointChainEdgeWindow n .last) (jointChainNormalizedEdgeMatrix A₀ D₁ n .last)) := by
    dsimp only [jointChainNormalizedHamiltonian]
    rw [← (jointChainEdgeEquiv n).symm.sum_comp, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : (jointChainEdgeEquiv n).symm 0 = .first := by simp [jointChainEdgeEquiv]
    have hL : (jointChainEdgeEquiv n).symm (Fin.last n).succ = .last :=
      (jointChainEdgeEquiv n).symm_apply_eq.mpr (Fin.succ_last n).symm
    have hk (k : Fin n) : (jointChainEdgeEquiv n).symm k.castSucc.succ = .interior k := by
      simp [jointChainEdgeEquiv]
    rw [hterm_eq _ _ h0, hterm_eq _ _ hL,
      Finset.sum_congr rfl fun k _ ↦ hterm_eq _ _ (hk k)]
    abel
  rw [hsum_split, map_add, map_add, map_sum,
    jointChainNormalizedHamiltonian_conj_first,
    jointChainNormalizedHamiltonian_conj_bulk,
    jointChainNormalizedHamiltonian_conj_last]
  rfl

/-- Boundary-normalization linear equivalence `P_L⁻¹ ⊗ I ⊗ P_R⁻¹` on
`EuclideanSpace ℂ (Config (JointChainAlphabet d₀ D₀ D₁ n))`. -/
def jointChainNormalizationEquiv
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1) (n : ℕ) :
    EuclideanSpace ℂ (Config (JointChainAlphabet d₀ D₀ D₁ n)) ≃ₗ[ℂ]
      EuclideanSpace ℂ (Config (JointChainAlphabet d₀ D₀ D₁ n)) :=
  LinearEquiv.ofLinearMap
    (Matrix.toEuclideanLin (Matrix.piKronecker (jointChainNormMatrix A₀ A₁ n)))
    (Matrix.toEuclideanLin (Matrix.piKronecker (jointChainNormInvMatrix A₀ A₁ n)))
    (by
      rw [← Matrix.toEuclideanLin_mul, Matrix.piKronecker_mul]
      have h1 : (fun s ↦ jointChainNormMatrix A₀ A₁ n s * jointChainNormInvMatrix A₀ A₁ n s) =
          fun _ ↦ 1 := funext fun s ↦ (jointChainNormMatrix_mul_inv A₀ A₁ h₀ h₁ n s).1
      rw [h1, Matrix.piKronecker_one, toEuclideanLin_one])
    (by
      rw [← Matrix.toEuclideanLin_mul, Matrix.piKronecker_mul]
      have h1 : (fun s ↦ jointChainNormInvMatrix A₀ A₁ n s * jointChainNormMatrix A₀ A₁ n s) =
          fun _ ↦ 1 := funext fun s ↦ (jointChainNormMatrix_mul_inv A₀ A₁ h₀ h₁ n s).2
      rw [h1, Matrix.piKronecker_one, toEuclideanLin_one])

private theorem jointChainNormalization_deformed_edge
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (n : ℕ) (e : JointChainEdge n) :
    let F := jointChainNormalizationEquiv A₀ A₁ h₀ h₁ n
    let P := Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
      (jointChainEdgeWindow n e) (jointChainCompressedEdgeMatrix A₀ A₁ n e))
    let Q := Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
      (jointChainEdgeWindow n e) (jointChainNormalizedEdgeMatrix A₀ D₁ n e))
    F.symm.deformedConstraintProjection P = Q ∧ F.deformedConstraintProjection Q = P := by
  dsimp only
  let F := jointChainNormalizationEquiv A₀ A₁ h₀ h₁ n
  let P := Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
    (jointChainEdgeWindow n e) (jointChainCompressedEdgeMatrix A₀ A₁ n e))
  let Q := Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
    (jointChainEdgeWindow n e) (jointChainNormalizedEdgeMatrix A₀ D₁ n e))
  have hP_proj : P.IsSymmetricProjection :=
    isSymmetricProjection_toEuclideanLin_placeAlong _
      (jointChainCompressedEdgeMatrix_isSymmetricProjection A₀ A₁ h₀ h₁ n e)
  have hQ_proj : Q.IsSymmetricProjection :=
    isSymmetricProjection_toEuclideanLin_placeAlong _
      (jointChainNormalizedEdgeMatrix_isSymmetricProjection A₀ D₁ n e)
  have hker_pull : ∀ v, Q (F v) = 0 ↔ P v = 0 := by
    intro v
    refine ker_toEuclideanLin_placeAlong_comap_piKronecker (jointChainEdgeWindow n e)
      (jointChainNormMatrix A₀ A₁ n) (jointChainNormInvMatrix A₀ A₁ n)
      (fun s ↦ (jointChainNormMatrix_mul_inv A₀ A₁ h₀ h₁ n s).2)
      (jointChainCompressedEdgeMatrix A₀ A₁ n e) (jointChainNormalizedEdgeMatrix A₀ D₁ n e) ?_ v
    intro u
    cases e with
    | first =>
      rw [jointChainCompressedEdgeMatrix_first_eq A₀ A₁ h₀ h₁ n]
      let f := firstEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n
      let Uf := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f
      have hconj (M : Matrix (JointMixedFirstBoundaryIndex D₀ D₁ × Fin d₀)
          (JointMixedFirstBoundaryIndex D₀ D₁ × Fin d₀) ℂ)
          (z : EuclideanSpace ℂ (Config fun u : Fin 2 ↦
            JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n .first u))) :
          Matrix.toEuclideanLin (Matrix.reindex f.symm f.symm M) z =
            Uf.symm (Matrix.toEuclideanLin M (Uf z)) := by
        have h := Matrix.toEuclideanLin_reindex_piLpCongrLeft f.symm M (Uf z)
        have hz : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f.symm (Uf z) = z := by
          ext x; simp [Uf]
        rw [hz, ← LinearIsometryEquiv.piLpCongrLeft_symm] at h
        exact h
      have hF_loc :
          Uf (Matrix.toEuclideanLin
            (Matrix.piKronecker fun a : Fin 2 ↦
              jointChainNormMatrix A₀ A₁ n (jointChainEdgeWindow n .first a)) u) =
          jointMixedFirstEdgeNormalizationEquivES A₀ A₁ h₀ h₁ (Uf u) := by
        apply PiLp.ext; rintro ⟨p, i⟩
        have hR : jointMixedFirstEdgeNormalizationEquivES A₀ A₁ h₀ h₁ (Uf u) (p, i) =
            ∑ q, ∑ j, ((Matrix.polarPos (jointMixedFirstBoundaryColumns A₀ A₁))⁻¹ p q *
              (1 : Matrix (Fin d₀) (Fin d₀) ℂ) i j) * u (f.symm (q, j)) := by
          change (((Matrix.polarPos (jointMixedFirstBoundaryColumns A₀ A₁))⁻¹ ⊗ₖ
              (1 : Matrix (Fin d₀) (Fin d₀) ℂ)).mulVec fun z ↦ (Uf u) z) (p, i) = _
          simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
            Uf, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
        rw [hR]
        simp only [Uf, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct,
          Matrix.piKronecker_apply, Fin.prod_univ_two]
        rw [← f.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rfl
      dsimp only [jointChainNormalizedEdgeMatrix]
      rw [hconj, hconj, Uf.symm.map_eq_zero_iff, Uf.symm.map_eq_zero_iff, hF_loc,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change jointMixedFirstEdgeNormalizationEquivES A₀ A₁ h₀ h₁ (Uf u) ∈
          LinearMap.ker (jointEndpointFirstEdgeCoreSupportES A₀
            (fun x ↦ D₀ x + D₁ x))ᗮ.starProjection.toLinearMap ↔
        Uf u ∈ LinearMap.ker
          (jointMixedFirstEdgeCompressedSupportES A₀ A₁)ᗮ.starProjection.toLinearMap
      simp only [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal,
        ← map_jointMixedFirstEdgeNormalization_support A₀ A₁ h₀ h₁]
      constructor
      · rintro ⟨w, hw, heq⟩
        exact (jointMixedFirstEdgeNormalizationEquivES A₀ A₁ h₀ h₁).injective heq ▸ hw
      · intro hu; exact ⟨Uf u, hu, rfl⟩
    | last =>
      rw [jointChainCompressedEdgeMatrix_last_eq A₀ A₁ h₀ h₁ n]
      let f := lastEdgeCfgEquiv (d₀ := d₀) (D₀ := D₀) (D₁ := D₁) n
      let Uf := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f
      have hconj (M : Matrix (Fin d₀ × JointMixedLastBoundaryIndex D₀ D₁)
          (Fin d₀ × JointMixedLastBoundaryIndex D₀ D₁) ℂ)
          (z : EuclideanSpace ℂ (Config fun u : Fin 2 ↦
            JointChainAlphabet d₀ D₀ D₁ n (jointChainEdgeWindow n .last u))) :
          Matrix.toEuclideanLin (Matrix.reindex f.symm f.symm M) z =
            Uf.symm (Matrix.toEuclideanLin M (Uf z)) := by
        have h := Matrix.toEuclideanLin_reindex_piLpCongrLeft f.symm M (Uf z)
        have hz : LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ f.symm (Uf z) = z := by
          ext x; simp [Uf]
        rw [hz, ← LinearIsometryEquiv.piLpCongrLeft_symm] at h
        exact h
      have hF_loc :
          Uf (Matrix.toEuclideanLin
            (Matrix.piKronecker fun a : Fin 2 ↦
              jointChainNormMatrix A₀ A₁ n (jointChainEdgeWindow n .last a)) u) =
          jointMixedLastEdgeNormalizationEquivES A₀ A₁ h₀ h₁ (Uf u) := by
        apply PiLp.ext; rintro ⟨i, p⟩
        have hR : jointMixedLastEdgeNormalizationEquivES A₀ A₁ h₀ h₁ (Uf u) (i, p) =
            ∑ j, ∑ q, ((1 : Matrix (Fin d₀) (Fin d₀) ℂ) i j *
              (Matrix.polarPos (jointMixedLastBoundaryColumns A₀ A₁))⁻¹ p q) *
              u (f.symm (j, q)) := by
          change (((1 : Matrix (Fin d₀) (Fin d₀) ℂ) ⊗ₖ
              (Matrix.polarPos (jointMixedLastBoundaryColumns A₀ A₁))⁻¹).mulVec
              fun z ↦ (Uf u) z) (i, p) = _
          simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
            Uf, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
        rw [hR]
        simp only [Uf, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
          Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct,
          Matrix.piKronecker_apply, Fin.prod_univ_two]
        rw [← f.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        rfl
      dsimp only [jointChainNormalizedEdgeMatrix]
      rw [hconj, hconj, Uf.symm.map_eq_zero_iff, Uf.symm.map_eq_zero_iff, hF_loc,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      change jointMixedLastEdgeNormalizationEquivES A₀ A₁ h₀ h₁ (Uf u) ∈
          LinearMap.ker (jointEndpointLastEdgeCoreSupportES A₀
            (fun x ↦ D₀ x + D₁ x))ᗮ.starProjection.toLinearMap ↔
        Uf u ∈ LinearMap.ker
          (jointMixedLastEdgeCompressedSupportES A₀ A₁)ᗮ.starProjection.toLinearMap
      simp only [Submodule.ker_starProjection, Submodule.orthogonal_orthogonal,
        ← map_jointMixedLastEdgeNormalization_support A₀ A₁ h₀ h₁]
      constructor
      · rintro ⟨w, hw, heq⟩
        exact (jointMixedLastEdgeNormalizationEquivES A₀ A₁ h₀ h₁).injective heq ▸ hw
      · intro hu; exact ⟨Uf u, hu, rfl⟩
    | interior k =>
      rw [jointChainCompressedEdgeMatrix_interior_eq A₀ A₁ n k]
      have h1 : (Matrix.piKronecker fun a : Fin 2 ↦
          jointChainNormMatrix A₀ A₁ n (jointChainEdgeWindow n (.interior k) a)) = 1 := by
        have ha : (fun a : Fin 2 ↦
            jointChainNormMatrix A₀ A₁ n (jointChainEdgeWindow n (.interior k) a)) =
            fun _ ↦ 1 := by
          funext a; fin_cases a <;> rfl
        rw [ha, Matrix.piKronecker_one]
      rw [h1, toEuclideanLin_one, LinearMap.id_apply]
  constructor
  · apply symmetricProjections_eq_of_ker_eq
      (F.symm.deformedConstraintProjection_isSymmetricProjection P) hQ_proj
    rw [LinearEquiv.ker_deformedConstraintProjection]
    ext v
    change P (F.symm v) = 0 ↔ Q v = 0
    have := hker_pull (F.symm v)
    simpa only [F.apply_symm_apply] using this.symm
  · apply symmetricProjections_eq_of_ker_eq
      (F.deformedConstraintProjection_isSymmetricProjection Q) hP_proj
    rw [LinearEquiv.ker_deformedConstraintProjection]
    ext v
    exact hker_pull v

/-- Transport a spectral gap from `jointChainCompressedHamiltonian` to
`jointChainNormalizedHamiltonian` with a volume-independent constant. -/
theorem jointChainNormalizedHamiltonian_gap_of_compressed
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ μ : ℂ, Module.End.HasEigenvalue (jointChainCompressedHamiltonian A₀ A₁ n) μ →
      μ = 0 ∨ (δ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (jointChainNormalizedHamiltonian A₀ D₁ n) μ →
      μ = 0 ∨ ((δ / (jointBoundaryInverseBound A₀ A₁ ^ 2 *
        jointBoundaryForwardBound A₀ A₁ ^ 2) : ℝ) : ℂ) ≤ μ := by
  let F := jointChainNormalizationEquiv A₀ A₁ h₀ h₁ n
  have h := F.symm.forall_hasEigenvalue_sum_deformedConstraintProjection
    (fun e : JointChainEdge n ↦
      Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
        (jointChainEdgeWindow n e) (jointChainCompressedEdgeMatrix A₀ A₁ n e)))
    (fun e ↦ isSymmetricProjection_toEuclideanLin_placeAlong _
      (jointChainCompressedEdgeMatrix_isSymmetricProjection A₀ A₁ h₀ h₁ n e))
    (jointBoundaryInverseBound_pos A₀ A₁) (jointBoundaryForwardBound_pos A₀ A₁) hδ
    (fun v ↦ (Matrix.norm_toEuclideanLin_apply_le _ v).trans
      (mul_le_mul_of_nonneg_right (norm_piKronecker_jointChainNormInvMatrix_le A₀ A₁ n)
        (norm_nonneg v)))
    (fun w ↦ (Matrix.norm_toEuclideanLin_apply_le _ w).trans
      (mul_le_mul_of_nonneg_right (norm_piKronecker_jointChainNormMatrix_le A₀ A₁ n)
        (norm_nonneg w)))
    hGap
  simpa only [F, fun e ↦ (jointChainNormalization_deformed_edge A₀ A₁ h₀ h₁ n e).1,
    jointChainNormalizedHamiltonian] using h

/-- Transport a spectral gap from `jointChainNormalizedHamiltonian` back to
`jointChainCompressedHamiltonian` with a volume-independent constant. -/
theorem jointChainCompressedHamiltonian_gap_of_normalized
    (A₀ : (x : Fin r) → MPSTensor d₀ (D₀ x))
    (A₁ : (x : Fin r) → MPSTensor d₁ (D₁ x))
    (h₀ : WordTupleSpanTop A₀ 1) (h₁ : WordTupleSpanTop A₁ 1)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ μ : ℂ, Module.End.HasEigenvalue (jointChainNormalizedHamiltonian A₀ D₁ n) μ →
      μ = 0 ∨ (δ : ℂ) ≤ μ) :
    ∀ μ : ℂ, Module.End.HasEigenvalue (jointChainCompressedHamiltonian A₀ A₁ n) μ →
      μ = 0 ∨ ((δ / (jointBoundaryForwardBound A₀ A₁ ^ 2 *
        jointBoundaryInverseBound A₀ A₁ ^ 2) : ℝ) : ℂ) ≤ μ := by
  let F := jointChainNormalizationEquiv A₀ A₁ h₀ h₁ n
  have h := F.forall_hasEigenvalue_sum_deformedConstraintProjection
    (fun e : JointChainEdge n ↦
      Matrix.toEuclideanLin (placeAlong (X := JointChainAlphabet d₀ D₀ D₁ n)
        (jointChainEdgeWindow n e) (jointChainNormalizedEdgeMatrix A₀ D₁ n e)))
    (fun e ↦ isSymmetricProjection_toEuclideanLin_placeAlong _
      (jointChainNormalizedEdgeMatrix_isSymmetricProjection A₀ D₁ n e))
    (jointBoundaryForwardBound_pos A₀ A₁) (jointBoundaryInverseBound_pos A₀ A₁) hδ
    (fun v ↦ (Matrix.norm_toEuclideanLin_apply_le _ v).trans
      (mul_le_mul_of_nonneg_right (norm_piKronecker_jointChainNormMatrix_le A₀ A₁ n)
        (norm_nonneg v)))
    (fun w ↦ (Matrix.norm_toEuclideanLin_apply_le _ w).trans
      (mul_le_mul_of_nonneg_right (norm_piKronecker_jointChainNormInvMatrix_le A₀ A₁ n)
        (norm_nonneg w)))
    hGap
  simpa only [F, fun e ↦ (jointChainNormalization_deformed_edge A₀ A₁ h₀ h₁ n e).2,
    jointChainCompressedHamiltonian] using h

end
end MPSTensor.MPOSymmetry
