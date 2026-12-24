/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfRealization
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointWeightedMixedPathGap
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.Operator.Boundary.BoundaryCut
import TNLean.MPS.Operator.Boundary.BoundaryRepresentation
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.Symmetry.MPOSymmetry.OperatorInstances
import TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.BoundaryParentHamiltonian
import TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.BoundaryProjectionAverage
import TNLean.MPS.Symmetry.MPOSymmetry.ParentHamiltonian.WeakHopfParentAverage

/-!
# Completed weak-Hopf parent recovery for weighted and unweighted `JointMixedFusionData`

Establishes the unified symmetry-protected parent-Hamiltonian theory for `JointMixedFusionData`
(arbitrary positive block weights `w : Fin s → ℝ`, specializing to unweighted `jointMixedMPO` at
`w ≡ 1`; GLM23, Section 5 and Appendix B):

1. **Weighted MPO action biorthogonality:** contracting
   `weightedJointMixedMPO B w a (p, q) = √(w(q)/w(p)) • unwMPO B a (p, q)` with
   `s_w(q) = w(q)⁻¹/²` yields `s_w(p)`, preserving `IsBiorthogonalDecomposition` with the verbatim
   unchanged intertwiners `blockMixedMPOAnalysis` / `blockMixedMPOSynthesis` and lifting to
   `IsBoundaryCompatible` for both every individual label and the total block-sum weak-Hopf tensor.
2. **Completed weak-Hopf parent recovery (`JointMixedFusionData.completedParent_eq`):**
   `D.weakHopfRepresentation.rep 2 1` is the exact `IsJointChainCompatible` diagonal projection
   fixing every two-site ground-space vector of `A_w(γ)`, so the ambient-completed weak-Hopf parent
   `D.completedParent γ := D.weakHopfRepresentation.averageMatrix 2 (h_w(γ)) + (1 - Q₂)` recovers
   `weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ` verbatim on `[0, 1]` (and the
   unweighted endpoints at `γ = 0, 1`), yielding continuity, positive semidefiniteness, periodic
   commutation with both the total weak-Hopf MPO and every individual label `a : Fin r`, exact
   periodic ground space on `[0, 1]`, and a uniform `[0, 1]` spectral gap `δ > 0` for all `N ≥ 2`.

The concrete unequal-bond `Rep(S₃)` regular-module instantiation lives in
`JointRepS3WeakHopfParent`.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5 (lines 1584–1777) and
Appendix B (lines 2463–2466); Böhm–Nill–Szlachányi, J. Algebra 221 (1999), Definitions 2.1 and 3.1.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open ManyBody MPTensor
open MPOTensor (CompleteZipperFusionFamily PreBialgebraDual WeakHopfRepresentation ChainOperator
  mpoWithBoundary mpo actTensor IsBoundaryCompatible
  parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep)
open MPOTensor.CompleteZipperFusionFamily.WordBoundaryPreBialgebra (toBoundarySpaceAlgEquiv)

noncomputable section

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

section WeightedActionAndBoundary

variable {d₀ d₁ r s : ℕ} {D₀ D₁ : Fin s → ℕ}

private theorem jointWeightScale_mul_invSqrt {w : Fin s → ℝ} (hw : ∀ x, 0 < w x)
    (p q : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    jointWeightScale w p q * jointPhysInvSqrtWeight w q = jointPhysInvSqrtWeight w p := by
  have hp := jointPhysWeight_pos hw ((Fintype.equivFin _).symm p)
  have hq := jointPhysWeight_pos hw ((Fintype.equivFin _).symm q)
  simp only [jointWeightScale, jointPhysInvSqrtWeight, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_div hq.le]
  have hsq : Real.sqrt (jointPhysWeight w ((Fintype.equivFin _).symm q)) ≠ 0 :=
    (Real.sqrt_pos.mpr hq).ne'
  field_simp [hsq]

private theorem isBiorthogonalDecomposition_actTensor_weighted {χ : ℕ} {D : Fin s → ℕ}
    {M : Fin s → Fin s → ℕ} {w : Fin s → ℝ} (hw : ∀ x, 0 < w x)
    (T : MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) χ)
    (B : ∀ x : Fin s, MPSTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (D x))
    (V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ)
    (W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ) (x : Fin s)
    (h : IsBiorthogonalDecomposition (actTensor T (B x))
      (fun q : (y : Fin s) × Fin (M x y) ↦ B q.1)
      (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2)) :
    IsBiorthogonalDecomposition
      (actTensor (fun pq ↦ jointWeightScale (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁)
        w pq.1 pq.2 • T pq) (fun p ↦ jointPhysInvSqrtWeight w p • B x p))
      (fun q : (y : Fin s) × Fin (M x y) ↦ fun p ↦ jointPhysInvSqrtWeight w p • B q.1 p)
      (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2) where
  retract := h.retract
  orthogonal := h.orthogonal
  letter p := by
    have hact : actTensor (fun pq ↦ jointWeightScale w pq.1 pq.2 • T pq)
        (fun q ↦ jointPhysInvSqrtWeight w q • B x q) p =
        jointPhysInvSqrtWeight w p • actTensor T (B x) p := by
      ext u v
      simp only [actTensor, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← jointWeightScale_mul_invSqrt hw p q]; ring
    rw [hact, h.letter p, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      simp only [Matrix.mul_smul, Matrix.smul_mul]

/-- **Exact block action of `weightedJointMixedMPO B w a`:** diagonal weight cancellation
`√(w_q/w_p) · w_q⁻¹/² = w_p⁻¹/²` preserves `IsBiorthogonalDecomposition` with the verbatim
unchanged direct-sum intertwiners `blockMixedMPOAnalysis` / `blockMixedMPOSynthesis`.
Source: GLM23, arXiv:2203.12563v3, Section 5, lines 1729–1771. -/
theorem isBiorthogonalDecomposition_weightedJointMixedMPO_action
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {w : Fin s → ℝ} (hw : ∀ x, 0 < w x)
    (a : Fin r) (x : Fin s) (γ : ℝ) :
    IsBiorthogonalDecomposition
      (actTensor (weightedJointMixedMPO B w a)
        (weightedJointMixedEndpointInterpolation w B.A₀ B.A₁ γ x))
      (fun q : (y : Fin s) × Fin (B.M a x y) ↦
        weightedJointMixedEndpointInterpolation w B.A₀ B.A₁ γ q.1)
      (fun q ↦ blockMixedMPOAnalysis (B.VA₀ a x q.1 q.2) (B.VA₁ a x q.1 q.2))
      (fun q ↦ blockMixedMPOSynthesis (B.WA₀ a x q.1 q.2) (B.WA₁ a x q.1 q.2)) :=
  isBiorthogonalDecomposition_actTensor_weighted hw
    (jointMixedMPO (B.O₀ a) (B.O₁ a) (B.VA₀ a) (B.VA₁ a) (B.WA₀ a) (B.WA₁ a))
    (jointMixedEndpointInterpolation B.A₀ B.A₁ γ)
    (fun x y μ ↦ blockMixedMPOAnalysis (B.VA₀ a x y μ) (B.VA₁ a x y μ))
    (fun x y μ ↦ blockMixedMPOSynthesis (B.WA₀ a x y μ) (B.WA₁ a x y μ)) x
    (isBiorthogonalDecomposition_jointMixedMPO_action (B.O₀ a) (B.O₁ a) B.A₀ B.A₁
      (B.VA₀ a) (B.VA₁ a) (B.WA₀ a) (B.WA₁ a) x (B.hA₀ a x) (B.hA₁ a x) γ)

/-- Arbitrary-boundary compatibility of `weightedJointMixedMPO B w a` with the weighted block-sum
interpolating path for every real parameter `γ : ℝ`. Source: GLM23, Section 5. -/
theorem isBoundaryCompatible_weightedJointMixedMPO_interpolation
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {w : Fin s → ℝ} (hw : ∀ x, 0 < w x)
    (a : Fin r) (γ : ℝ) :
    IsBoundaryCompatible (weightedJointMixedMPO B w a)
      (toTensorFromBlocks (μ := fun _ ↦ 1)
        (weightedJointMixedEndpointInterpolation w B.A₀ B.A₁ γ)) :=
  isBoundaryCompatible_toTensorFromBlocks_of_biorthogonalDecomposition
    (weightedJointMixedMPO B w a) (weightedJointMixedEndpointInterpolation w B.A₀ B.A₁ γ)
    (fun x y μ ↦ blockMixedMPOAnalysis (B.VA₀ a x y μ) (B.VA₁ a x y μ))
    (fun x y μ ↦ blockMixedMPOSynthesis (B.WA₀ a x y μ) (B.WA₁ a x y μ))
    (fun x ↦ isBiorthogonalDecomposition_weightedJointMixedMPO_action B hw a x γ)

private theorem hamiltonian_weightedParent_commute_mpo_of_union {ι : Type*} {χ : ι → ℕ}
    {w : Fin s → ℝ} (hw : ∀ x, 0 < w x)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (T : ∀ a : ι, MPOTensor (jointMixedPhysicalDim d₀ d₁ D₀ D₁) (χ a))
    (hcompat : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ a : ι, IsBoundaryCompatible (T a)
      (toTensorFromBlocks (μ := fun _ ↦ 1) (weightedJointMixedEndpointInterpolation w A₀ A₁ t)))
    (hstar : ∀ a (X : Matrix (Fin (χ a)) (Fin (χ a)) ℂ),
      ∃ b, ∃ Y : Matrix (Fin (χ b)) (Fin (χ b)) ℂ,
        (mpoWithBoundary (T a) X 2)ᴴ = mpoWithBoundary (T b) Y 2)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (a : ι) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)).hamiltonian (mpo (T a) N) := by
  have : NeZero N := ⟨by omega⟩
  have hloc (X : Matrix (Fin (χ a)) (Fin (χ a)) ℂ) :
      Commute (weightedJointMixedEndpointParentInteraction w A₀ A₁ γ)
        (mpoWithBoundary (T a) X 2) := by
    let B := mpoWithBoundary (T a) X 2
    have hf := continuous_weightedJointMixedEndpointParentInteraction A₀ A₁ hw hSpan₀ hSpan₁ hD₀ hD₁
    have hclosed : IsClosed {t : ℝ |
        weightedJointMixedEndpointParentInteraction w A₀ A₁ t * B =
          B * weightedJointMixedEndpointParentInteraction w A₀ A₁ t} :=
      isClosed_eq (hf.matrix_mul continuous_const) (continuous_const.matrix_mul hf)
    rw [← closure_Ioo (zero_ne_one' ℝ)] at hγ
    refine closure_minimal (fun t ht ↦ ?_) hclosed hγ
    change weightedJointMixedEndpointParentInteraction w A₀ A₁ t * B =
      B * weightedJointMixedEndpointParentInteraction w A₀ A₁ t
    rw [weightedJointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction A₀ A₁ w ht]
    refine Commute.eq ?_
    exact parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep
      (hcompat t ht) (by norm_num) hstar a X
  rw [← MPOTensor.mpoWithBoundary_one]
  refine Commute.sum_left _ _ _ fun i _ ↦ ?_
  rw [Interaction.translationInvariant_term_of_le _ hN i]
  exact MPOTensor.placeAlong_ringWindow_commute_mpoWithBoundary _ hN i _ hloc (Subalgebra.one_mem _)

end WeightedActionAndBoundary

namespace JointMixedFusionData

variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} (D : JointMixedFusionData r s d₀ d₁ D₀ D₁)

/-- The operator tensor of `D.weakHopfRepresentation` equals the diagonally weighted block-sum
`jointMixedMPO`. Source: GLM23, Section 5. -/
theorem weakHopfRepresentation_tensor :
    D.weakHopfRepresentation.tensor = fun pq ↦
      jointWeightScale (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) D.w pq.1 pq.2 •
        jointMixedMPO (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
          (jointBlockSumAnalysis D.VA₀) (jointBlockSumAnalysis D.VA₁)
          (jointBlockSumSynthesis D.WA₀) (jointBlockSumSynthesis D.WA₁) pq := by
  have h1 := D.blockedFusionFamily.toWeakHopfRepresentationOfWordUnitBlock_tensor D.boundaryStar
    D.jointMPO (CompleteZipperFusionFamily.ofWordSpan_comul_singleLetter D.spanLength_pos
      (fun a ↦ Nat.add_pos_left (D.hDim₀ a) _) _ _ D.jointMPO_fusion D.wordTupleSpanTop)
    D.counitWitness_singleLetter (mixedBlockSumEquiv D.χ₀ D.χ₁)
    (CompleteZipperFusionFamily.boundaryStarOfWordGauge_singleLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (CompleteZipperFusionFamily.boundaryStarOfWordGauge_wordLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    D.unit D.unitBlock_wordRowOrthonormal
  refine h1.trans <| funext fun pq ↦ ?_
  have hre : Matrix.reindex (mixedBlockSumEquiv D.χ₀ D.χ₁) (mixedBlockSumEquiv D.χ₀ D.χ₁)
      (Matrix.blockDiagonal' fun a ↦ D.jointMPO a pq) =
      jointWeightScale D.w pq.1 pq.2 •
        Matrix.reindex (mixedBlockSumEquiv D.χ₀ D.χ₁) (mixedBlockSumEquiv D.χ₀ D.χ₁)
          (Matrix.blockDiagonal' fun a ↦ D.unweightedMPO a pq) := by
    ext i j
    obtain ⟨⟨a, u⟩, rfl⟩ := (mixedBlockSumEquiv D.χ₀ D.χ₁).surjective i
    obtain ⟨⟨b, v⟩, rfl⟩ := (mixedBlockSumEquiv D.χ₀ D.χ₁).surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]; rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab, Matrix.blockDiagonal'_apply_ne _ _ _ hab,
        mul_zero]
  rw [hre]
  exact congrArg (jointWeightScale D.w pq.1 pq.2 • ·)
    (congrFun (reindex_blockDiagonal_jointMixedMPO D.O₀ D.O₁ D.VA₀ D.VA₁ D.WA₀ D.WA₁) pq)

/-- `D.weakHopfRepresentation.rep 2 1` is the diagonal projection onto `IsJointChainCompatible`.
Source: GLM23, Section 5 and Appendix B. -/
theorem weakHopfRepresentation_rep_two_one
    (σ τ : Fin 2 → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) :
    D.weakHopfRepresentation.rep 2 1 σ τ =
      if σ = τ ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ σ then 1 else 0 := by
  let eB := toBoundarySpaceAlgEquiv (Fus := D.blockedFusionFamily)
    (ε := D.blockedFusionFamily.tracePairing D.counitWitness)
    (hε_l := D.counitWitness_word_left) (hε_r := D.counitWitness_word_right)
  have hdc (i k) : MPOTensor.dualCoefficient D.weakHopfRepresentation.phys i k =
      PreBialgebraDual.evalAlgEquiv D.boundaryStar (eB.symm fun c ↦ D.jointMPO c (i, k)) :=
    WithConv.ext <| LinearMap.ext fun _ ↦ rfl
  rw [← D.counitWitness_blockOp (by decide : 0 < 2) σ τ]
  simp only [MPOTensor.NonunitalWeakHopfRepresentation.rep, MPOTensor.weakHopfRep_apply,
    MPOTensor.weakHopfCoeff, List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, hdc, ← map_mul]
  rw [show (fun c ↦ D.jointMPO c (σ 0, τ 0)) * (fun c ↦ D.jointMPO c (σ 1, τ 1)) =
    fun c ↦ (D.jointMPO c).blockOp 2 (σ, τ) from funext fun c ↦ (blockOp_two_apply ..).symm]
  change (1 : PreBialgebraDual D.boundaryStar).toConv _ = _; rw [PreBialgebraDual.toConv_one]; rfl

/-- `D.weakHopfRepresentation.tensor` is arbitrary-boundary compatible with the weighted block-sum
interpolating path for every real parameter `γ : ℝ`. Source: GLM23, Section 5. -/
theorem isBoundaryCompatible_weakHopfRepresentation (γ : ℝ) :
    IsBoundaryCompatible D.weakHopfRepresentation.tensor
      (toTensorFromBlocks (μ := fun _ ↦ 1)
        (weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ)) := by
  rw [D.weakHopfRepresentation_tensor]
  let T₀ := jointMixedMPO (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
    (jointBlockSumAnalysis D.VA₀) (jointBlockSumAnalysis D.VA₁)
    (jointBlockSumSynthesis D.WA₀) (jointBlockSumSynthesis D.WA₁)
  exact isBoundaryCompatible_toTensorFromBlocks_of_biorthogonalDecomposition _
    (weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ)
    (fun x y μ ↦ blockMixedMPOAnalysis
      (jointBlockSumAnalysis D.VA₀ x y μ) (jointBlockSumAnalysis D.VA₁ x y μ))
    (fun x y μ ↦ blockMixedMPOSynthesis
      (jointBlockSumSynthesis D.WA₀ x y μ) (jointBlockSumSynthesis D.WA₁ x y μ))
    (fun x ↦ isBiorthogonalDecomposition_actTensor_weighted D.hw T₀
      (jointMixedEndpointInterpolation D.A₀ D.A₁ γ)
      (fun x y μ ↦ blockMixedMPOAnalysis
        (jointBlockSumAnalysis D.VA₀ x y μ) (jointBlockSumAnalysis D.VA₁ x y μ))
      (fun x y μ ↦ blockMixedMPOSynthesis
        (jointBlockSumSynthesis D.WA₀ x y μ) (jointBlockSumSynthesis D.WA₁ x y μ)) x
      (isBiorthogonalDecomposition_jointMixedMPO_action _ _ D.A₀ D.A₁ _ _ _ _ x
        (isBiorthogonalDecomposition_actTensor_blockSum_joint D.VA₀ D.WA₀ D.O₀ D.A₀ D.hA₀ x)
        (isBiorthogonalDecomposition_actTensor_blockSum_joint D.VA₁ D.WA₁ D.O₁ D.A₁ D.hA₁ x) γ))

/-- `D.weakHopfRepresentation.rep 2 1` fixes every two-site ground-space vector of the weighted
block-sum interpolating path for all `γ : ℝ`. Source: GLM23, Appendix B. -/
theorem weakHopfRepresentation_rep_two_one_fixes_groundSpace (γ : ℝ)
    {v : (Fin 2 → Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) → ℂ} (hv : v ∈ MPSTensor.groundSpace
      (toTensorFromBlocks (μ := fun _ ↦ 1)
        (weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ)) 2) :
    D.weakHopfRepresentation.rep 2 1 *ᵥ v = v := by
  obtain ⟨X, rfl⟩ := hv; funext σ
  simp only [Matrix.mulVec, dotProduct, D.weakHopfRepresentation_rep_two_one]
  rw [Fintype.sum_eq_single σ fun _ h ↦ by simp [Ne.symm h]]
  by_cases hσ : IsJointChainCompatible d₀ d₁ D₀ D₁ σ; · simp [hσ]
  simp only [hσ, and_false, ↓reduceIte, zero_mul, ← MPSTensor.mpvWithBoundary_eq_groundSpaceMap,
    mpvWithBoundary_toTensorFromBlocks_one]
  have hne : jointPhysRightSide ((Fintype.equivFin _).symm (σ 0)) ≠
      jointPhysLeftSide ((Fintype.equivFin _).symm (σ 1)) := fun he ↦
    hσ fun ⟨t, ht⟩ ↦ by
      have ht0 : t = 0 := by omega
      subst ht0; exact he
  have hside (x : Fin s) (p : Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) (u v : Fin (D₀ x + D₁ x))
      (h : weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ x p u v ≠ 0) :
      (finSumFinEquiv.symm u).isRight = jointPhysLeftSide ((Fintype.equivFin _).symm p) ∧
      (finSumFinEquiv.symm v).isRight = jointPhysRightSide ((Fintype.equivFin _).symm p) := by
    obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective p
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective u; obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v
    simp only [weightedJointMixedEndpointInterpolation, jointMixedEndpointInterpolation,
      bondInterpolationMatrix, Matrix.smul_apply, Matrix.mul_diagonal, jointMixedEndpointBase,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, smul_eq_mul] at h ⊢
    have h0 : jointMixedEndpointLetter D.A₀ D.A₁ q x u v ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul h)
    rcases q with _ | ⟨y, _, _⟩ | ⟨y, _, _⟩ | _ <;> first
      | (cases u <;> cases v <;>
          simp [jointMixedEndpointLetter, jointPhysLeftSide, jointPhysRightSide] at h0 ⊢; done)
      | (by_cases hxy : x = y
         · subst hxy; cases u <;> cases v <;>
             simp [jointMixedEndpointLetter, jointPhysLeftSide, jointPhysRightSide] at h0 ⊢
         · simp [jointMixedEndpointLetter, Pi.single_eq_of_ne hxy] at h0)
  refine (Fintype.sum_eq_zero _ fun x ↦ ?_).symm
  rw [mpvWithBoundary, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, Kraus.evalWord_cons,
    Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.mul_one, Fin.succ_zero_eq_one]
  rw [show weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ x (σ 0) *
      weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ x (σ 1) = 0 from
    Matrix.ext fun u v ↦ Fintype.sum_eq_zero _ fun z ↦ by_contra fun h ↦
      hne ((hside x (σ 0) u z (left_ne_zero_of_mul h)).2.symm.trans
        (hside x (σ 1) z v (right_ne_zero_of_mul h)).1), Matrix.mul_zero, Matrix.trace_zero]

/-- Ambient-completed weak-Hopf averaged two-site parent interaction for
`JointMixedFusionData`. Source: GLM23, Section 5 and Appendix B (lines 2463–2466). -/
def completedParent (γ : ℝ) : ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2 :=
  D.weakHopfRepresentation.averageMatrix 2
    (weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ) +
    (1 - D.weakHopfRepresentation.rep 2 1)

/-- **Exact completed weak-Hopf parent recovery on `[0, 1]`:**
`D.completedParent γ = weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ`.
Source: GLM23, Section 5 and Appendix B. -/
theorem completedParent_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    D.completedParent γ = weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ := by
  set R := D.weakHopfRepresentation
  set h := weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁
  have hc := continuous_weightedJointMixedEndpointParentInteraction
    D.A₀ D.A₁ D.hw D.hSpan₀ D.hSpan₁ D.hD₀ D.hD₁
  have hs : Set.Ioo (0 : ℝ) 1 ⊆ {t | D.completedParent t = h t} := fun t ht ↦ by
    apply Matrix.toEuclideanLin.injective
    let A := toTensorFromBlocks (μ := fun _ ↦ 1)
      (weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ t)
    let e := WithLp.linearEquiv 2 ℂ
      (MPSTensor.NSiteSpace (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) 2)
    let S := (MPSTensor.groundSpace A 2).map e.symm.toLinearMap
    let P := S.starProjection.toLinearMap; let 𝓡 := Coalgebra.Repr.arbitrary ℂ R.integral
    have hQ : Matrix.toEuclideanLin (R.rep 2 1) * P = P := LinearMap.ext fun ψ ↦ e.injective <| by
      obtain ⟨X, hX⟩ := (MPSTensor.mem_map_groundSpace_iff A 2 _).mp (S.starProjection_apply_mem ψ)
      change R.rep 2 1 *ᵥ e (S.starProjection ψ) = e (S.starProjection ψ)
      rw [← hX]; exact D.weakHopfRepresentation_rep_two_one_fixes_groundSpace t ⟨X, rfl⟩
    have hcom (i) : Commute P (Matrix.toEuclideanLin (R.rep 2 (R.pullThrough (𝓡.right i)))) := by
      simpa [R, MPOTensor.NonunitalWeakHopfRepresentation.mpoWithBoundary_boundary] using
        (D.isBoundaryCompatible_weakHopfRepresentation
          t).map_groundSpace_starProjection_commute_mpoWithBoundary (by decide)
          (fun Z ↦ let ⟨Z', hZ'⟩ := R.exists_conjTranspose_mpoWithBoundary_eq Z; ⟨Z', hZ' 2⟩)
          (R.boundary (R.pullThrough (𝓡.right i)))
    have havgP : R.weakHopfAverage 2 P = P := by
      have hs1 : R.weakHopfAverage 2 P = R.weakHopfAverage 2 1 * P := by
        rw [R.weakHopfAverage_eq_sum 𝓡, R.weakHopfAverage_eq_sum 𝓡, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_one, mul_assoc, (hcom i).eq, ← mul_assoc]
      rw [hs1, R.weakHopfAverage_one (by decide), hQ]
    simp only [completedParent, h, map_add, map_sub]
    rw [show Matrix.toEuclideanLin (R.averageMatrix 2 (h t)) =
        R.weakHopfAverage 2 (Matrix.toEuclideanLin (h t)) by
      simp [WeakHopfRepresentation.weakHopfAverage]]
    simp only [h,
      weightedJointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction D.A₀ D.A₁ D.w ht,
      toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal',
      show Matrix.toEuclideanLin (1 : ChainOperator (jointMixedPhysicalDim d₀ d₁ D₀ D₁) 2) = 1 from
        by ext; simp]
    change R.weakHopfAverage 2 (1 - P) + (1 - Matrix.toEuclideanLin (R.rep 2 1)) = 1 - P
    rw [R.weakHopfAverage_sub, R.weakHopfAverage_one (by decide), havgP]; abel
  rw [← closure_Ioo (zero_ne_one' ℝ)] at hγ
  exact Set.EqOn.closure hs (((R.continuous_averageMatrix 2).comp hc).add continuous_const) hc hγ

/-- Verbatim unweighted endpoint parent recovery at `γ = 0`. -/
theorem completedParent_zero :
    D.completedParent 0 = jointMixedEndpointParentInteraction D.A₀ D.A₁ 0 :=
  (D.completedParent_eq ⟨le_rfl, zero_le_one⟩).trans
    (weightedJointMixedEndpointParentInteraction_zero D.A₀ D.A₁ D.hw)

/-- Verbatim unweighted endpoint parent recovery at `γ = 1`. -/
theorem completedParent_one :
    D.completedParent 1 = jointMixedEndpointParentInteraction D.A₀ D.A₁ 1 :=
  (D.completedParent_eq ⟨zero_le_one, le_rfl⟩).trans
    (weightedJointMixedEndpointParentInteraction_one D.A₀ D.A₁ D.hw)

/-- Continuity of `D.completedParent` on all of `ℝ`. -/
theorem continuous_completedParent : Continuous D.completedParent :=
  ((D.weakHopfRepresentation.continuous_averageMatrix 2).comp
    (continuous_weightedJointMixedEndpointParentInteraction
      D.A₀ D.A₁ D.hw D.hSpan₀ D.hSpan₁ D.hD₀ D.hD₁)).add continuous_const

/-- Positive semidefiniteness of `D.completedParent γ` for all `γ ∈ [0, 1]`. -/
theorem completedParent_posSemidef {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (D.completedParent γ).PosSemidef :=
  D.completedParent_eq hγ ▸ posSemidef_weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ

/-- Periodic commutation of `D.completedParent` with the total block-sum weak-Hopf MPO.
Source: GLM23, Section 5 and Appendix B. -/
theorem hamiltonian_completedParent_commute_total {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩; Commute
      (Interaction.translationInvariant N (D.completedParent γ)).hamiltonian
      (mpo D.weakHopfRepresentation.tensor N) := by
  have : NeZero N := ⟨by omega⟩; rw [D.completedParent_eq hγ]
  exact hamiltonian_weightedParent_commute_mpo_of_union (ι := Unit) D.hw D.A₀ D.A₁ D.hSpan₀ D.hSpan₁
    D.hD₀ D.hD₁ (fun _ ↦ D.weakHopfRepresentation.tensor)
    (fun t _ _ ↦ D.isBoundaryCompatible_weakHopfRepresentation t)
    (fun _ Z ↦ let ⟨Y, hY⟩ := D.weakHopfRepresentation.exists_conjTranspose_mpoWithBoundary_eq Z;
      ⟨(), Y, hY 2⟩) hγ () hN

/-- Periodic commutation of `D.completedParent` with every individual label `a : Fin r` MPO via
`physicalAdjointTensor_weightedJointMixedMPO_of_gauge`. Source: GLM23, Section 5. -/
theorem hamiltonian_completedParent_commute_label {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) (a : Fin r) :
    haveI : NeZero N := ⟨by omega⟩; Commute
      (Interaction.translationInvariant N (D.completedParent γ)).hamiltonian
      (mpo (D.jointMPO a) N) := by
  have : NeZero N := ⟨by omega⟩; rw [D.completedParent_eq hγ]
  exact hamiltonian_weightedParent_commute_mpo_of_union (ι := Fin r) D.hw D.A₀ D.A₁ D.hSpan₀
    D.hSpan₁ D.hD₀ D.hD₁ D.jointMPO
    (fun t _ b ↦ isBoundaryCompatible_weightedJointMixedMPO_interpolation
      D.toJointMixedFusionBase D.hw b t)
    (fun b X ↦ ⟨D.dual b, _, conjTranspose_mpoWithBoundary_weightedJointMixedMPO_of_gauge
      D.toJointMixedFusionBase D.hw b (D.dualGauge b) X 2⟩) hγ a hN

/-- Exact periodic ground space of `D.completedParent` across `[0, 1]` for every `N ≥ 2`. -/
theorem ker_hamiltonian_completedParent (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩; LinearMap.ker (Matrix.toEuclideanLin
      (Interaction.translationInvariant N (D.completedParent γ)).hamiltonian) =
      (blockPeriodicMpvMapES
        (weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ) N).range := by
  have : NeZero N := ⟨by omega⟩; rw [D.completedParent_eq γ.property]
  exact ker_hamiltonian_translationInvariant_weightedJointMixedEndpointParentInteraction
    D.A₀ D.A₁ D.hw D.hSpan₀ D.hSpan₁ D.hD₀ D.hD₁ γ hN

/-- **Uniform `[0, 1]` spectral gap for `D.completedParent`** above ground energy `0` for all
ring lengths `N ≥ 2`. Source: GLM23, Section 5 and Appendix B. -/
theorem exists_uniform_completedParent_gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N (D.completedParent γ)).hamiltonian 0 δ := by
  obtain ⟨δ, hδ, hGap⟩ := exists_uniform_weightedJointMixedEndpointParentInteraction_gap
    D.A₀ D.A₁ D.hw D.hSpan₀ D.hSpan₁ D.hD₀ D.hD₁
  obtain ⟨x₀, _, _⟩ := D.hM_pos D.unit
  refine ⟨δ, hδ, fun γ N hN ↦ ⟨?_, fun μ hμ ↦ by
    have : NeZero N := ⟨by omega⟩; rw [D.completedParent_eq γ.property] at hμ
    simpa only [zero_add, Complex.ofReal_zero] using hGap γ N hN μ hμ⟩⟩
  have : NeZero N := ⟨by omega⟩
  rw [ManyBody.groundSpace_zero, D.ker_hamiltonian_completedParent γ hN]; intro hbot
  let e₀ : EuclideanSpace ℂ (Fin s) := WithLp.toLp 2 (Pi.single x₀ (1 : ℂ))
  have he : e₀ = 0 := blockPeriodicMpvMapES_weightedJointMixedEndpointInterpolation_injective
    D.A₀ D.A₁ D.hw D.hSpan₀ D.hSpan₁ D.hD₀ D.hD₁ γ (N := N) (by omega)
    (((Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self _ e₀)).trans (map_zero _).symm)
  exact one_ne_zero (α := ℂ) <| by simpa [e₀] using congrArg (fun v ↦ v.ofLp x₀) he

end JointMixedFusionData

end MPSTensor.MPOSymmetry
