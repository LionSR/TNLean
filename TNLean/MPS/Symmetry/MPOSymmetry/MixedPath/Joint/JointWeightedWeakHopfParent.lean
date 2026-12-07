/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointWeightedMixedPathGap
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfRepS3

/-!
# Weighted weak-Hopf completed parent recovery and `Rep(S₃)` regular-module instantiation

Establishes the complete symmetry-protected parent-Hamiltonian theory for the weighted multi-block
weak-Hopf realization `WeightedJointMixedFusionData` (GLM23, Section 5 and Appendix B), and
instantiates it end-to-end on the non-invertible unequal-bond regular module of `Rep(S₃)`
(`D = (1, 2, 1)`, `w = (1, 2, 1)`), where no unweighted realization exists:

1. **Weighted MPO action biorthogonality:** contracting
   `weightedJointMixedMPO B w a (p, q) = √(w(q)/w(p)) • unwMPO B a (p, q)` with
   `s_w(q) = w(q)⁻¹/²` yields `s_w(p)`, preserving `IsBiorthogonalDecomposition` with the verbatim
   unchanged intertwiners `blockMixedMPOAnalysis` / `blockMixedMPOSynthesis` and lifting to
   `IsBoundaryCompatible` for both every individual label and the total block-sum weak-Hopf tensor.
2. **Completed weak-Hopf parent recovery (`WeightedJointMixedFusionData.completedParent_eq`):**
   `W.weakHopfRepresentation.rep 2 1` is the exact `IsJointChainCompatible` diagonal projection
   fixing every two-site ground-space vector of `A_w(γ)`, so the ambient-completed weak-Hopf parent
   `W.completedParent γ := W.weakHopfRepresentation.averageMatrix 2 (h_w(γ)) + (1 - Q₂)` recovers
   `weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ` verbatim on `[0, 1]`, yielding
   continuity, positive semidefiniteness, periodic commutation with both the total weak-Hopf MPO
   and every individual label `a : Fin r`, exact periodic ground space on `[0, 1]`, and a uniform
   `[0, 1]` spectral gap `δ > 0` for all `N ≥ 2`.
3. **`Rep(S₃)` regular-module instantiation:** combines all 15 BNS C\*-weak-Hopf axioms on
   `repS3RegularWeightedData` with completed parent recovery, total and per-label commutation,
   exact ground space, and a uniform `[0, 1]` spectral gap on unequal bond dimensions `(1, 2, 1)`.

Source: Garre-Rubio–Lootens–Molnár, arXiv:2203.12563v3, Section 5 (lines 1584–1777) and
Appendix B (lines 2463–2466); Böhm–Nill–Szlachányi, J. Algebra 221 (1999), Defs. 2.1, 3.1.
-/

set_option maxSynthPendingDepth 3

open scoped Matrix BigOperators Kronecker ComplexOrder
open ManyBody MPTensor
open MPSTensor (WordTupleSpanTop parentInteraction)
open MPOTensor (CompleteZipperFusionFamily PreBialgebraDual WeakHopfRepresentation ChainOperator
  mpoWithBoundary mpo actTensor IsBoundaryCompatible physicalAdjointTensor
  parentInteraction_matrix_commute_mpoWithBoundary_of_forall_isBoundaryCompatible_dep)
open MPOTensor.CompleteZipperFusionFamily.WordBoundaryPreBialgebra (toBoundarySpaceAlgEquiv)

noncomputable section

namespace MPSTensor.MPOSymmetry

section WeightedActionAndBoundary

variable {d₀ d₁ r s : ℕ} {D₀ D₁ : Fin s → ℕ}

private abbrev jDimW (d₀ d₁ : ℕ) (D₀ D₁ : Fin s → ℕ) := jointMixedPhysicalDim d₀ d₁ D₀ D₁

private abbrev weightRatio (w : Fin s → ℝ) (p q : Fin (jDimW d₀ d₁ D₀ D₁)) : ℂ :=
  ((Real.sqrt (jointPhysWeight w ((Fintype.equivFin _).symm q) /
    jointPhysWeight w ((Fintype.equivFin _).symm p)) : ℝ) : ℂ)

private theorem weightRatio_mul_invSqrt {w : Fin s → ℝ} (hw : ∀ x, 0 < w x)
    (p q : Fin (jDimW d₀ d₁ D₀ D₁)) :
    weightRatio w p q * jointPhysInvSqrtWeight w q = jointPhysInvSqrtWeight w p := by
  have hp := jointPhysWeight_pos hw ((Fintype.equivFin _).symm p)
  have hq := jointPhysWeight_pos hw ((Fintype.equivFin _).symm q)
  simp only [weightRatio, jointPhysInvSqrtWeight, ← Complex.ofReal_mul]
  congr 1
  rw [Real.sqrt_div hq.le]
  have hsq : Real.sqrt (jointPhysWeight w ((Fintype.equivFin _).symm q)) ≠ 0 :=
    (Real.sqrt_pos.mpr hq).ne'
  field_simp [hsq]

private theorem isBiorthogonalDecomposition_actTensor_weighted {χ : ℕ} {D : Fin s → ℕ}
    {M : Fin s → Fin s → ℕ} {w : Fin s → ℝ} (hw : ∀ x, 0 < w x)
    (T : MPOTensor (jDimW d₀ d₁ D₀ D₁) χ)
    (B : ∀ x : Fin s, MPSTensor (jDimW d₀ d₁ D₀ D₁) (D x))
    (V : ∀ x y, Fin (M x y) → Matrix (Fin (D y)) (Fin (χ * D x)) ℂ)
    (W : ∀ x y, Fin (M x y) → Matrix (Fin (χ * D x)) (Fin (D y)) ℂ) (x : Fin s)
    (h : IsBiorthogonalDecomposition (actTensor T (B x))
      (fun q : (y : Fin s) × Fin (M x y) ↦ B q.1)
      (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2)) :
    IsBiorthogonalDecomposition
      (actTensor (fun pq ↦ weightRatio (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) w pq.1 pq.2 •
        T pq) (fun p ↦ jointPhysInvSqrtWeight w p • B x p))
      (fun q : (y : Fin s) × Fin (M x y) ↦ fun p ↦ jointPhysInvSqrtWeight w p • B q.1 p)
      (fun q ↦ V x q.1 q.2) (fun q ↦ W x q.1 q.2) where
  retract := h.retract
  orthogonal := h.orthogonal
  letter p := by
    have hact : actTensor (fun pq ↦ weightRatio w pq.1 pq.2 • T pq)
        (fun q ↦ jointPhysInvSqrtWeight w q • B x q) p =
        jointPhysInvSqrtWeight w p • actTensor T (B x) p := by
      ext u v
      simp only [actTensor, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← weightRatio_mul_invSqrt hw p q]; ring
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

/-- Boundary transport of the physical adjoint of `weightedJointMixedMPO B w a` at every chain
length `N : ℕ` under `WeightedDualBlockEndpointGaugeData`. Source: GLM23, Section 5. -/
theorem conjTranspose_mpoWithBoundary_weightedJointMixedMPO_of_gauge
    (B : JointMixedFusionBase r s d₀ d₁ D₀ D₁) {w : Fin s → ℝ} (hw : ∀ x, 0 < w x) (a : Fin r)
    (g : WeightedDualBlockEndpointGaugeData w (B.O₀ a) (B.O₀ (B.dual a)) (B.O₁ a)
      (B.O₁ (B.dual a)) (B.VA₀ a) (B.VA₀ (B.dual a)) (B.VA₁ a) (B.VA₁ (B.dual a))
      (B.WA₀ a) (B.WA₀ (B.dual a)) (B.WA₁ a) (B.WA₁ (B.dual a)))
    (X : Matrix (Fin (B.χ₀ a + B.χ₁ a)) (Fin (B.χ₀ a + B.χ₁ a)) ℂ) (N : ℕ) :
    (mpoWithBoundary (weightedJointMixedMPO B w a) X N)ᴴ =
      mpoWithBoundary (weightedJointMixedMPO B w (B.dual a))
        (mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ * X.map (starRingEnd ℂ) *
          mixedEndpointBondGauge g.G₀ g.G₁ g.c) N := by
  have hGH : mixedEndpointBondGauge g.G₀ g.G₁ g.c *
      mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ = 1 :=
    mixedEndpointBondGauge_mul g.G₀ g.G₁ g.H₀ g.H₁ g.hc g.hGH₀ g.hGH₁
  have hHG : mixedEndpointBondGauge g.H₀ g.H₁ g.c⁻¹ *
      mixedEndpointBondGauge g.G₀ g.G₁ g.c = 1 := by
    simpa only [inv_inv] using
      mixedEndpointBondGauge_mul g.H₀ g.H₁ g.G₀ g.G₁ (inv_ne_zero g.hc) g.hHG₀ g.hHG₁
  rw [MPOTensor.conjTranspose_mpoWithBoundary]
  refine MPOTensor.mpoWithBoundary_eq_of_conj hHG hGH (fun i j ↦ ?_) _ N
  rw [physicalAdjointTensor_weightedJointMixedMPO_of_gauge B hw a g i j]
  simp only [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  rw [Matrix.mul_assoc, hHG, Matrix.mul_one]

private theorem hamiltonian_weightedParent_commute_mpo_of_union {ι : Type*} {χ : ι → ℕ}
    {w : Fin s → ℝ} (hw : ∀ x, 0 < w x)
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (hD₀ : ∀ x, 0 < D₀ x) (hD₁ : ∀ x, 0 < D₁ x)
    (T : ∀ a : ι, MPOTensor (jDimW d₀ d₁ D₀ D₁) (χ a))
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

namespace WeightedJointMixedFusionData

variable {r s d₀ d₁ : ℕ} {D₀ D₁ : Fin s → ℕ} (W : WeightedJointMixedFusionData r s d₀ d₁ D₀ D₁)

/-- The operator tensor of `W.weakHopfRepresentation` equals the diagonally weighted block-sum
`jointMixedMPO`. Source: GLM23, Section 5. -/
theorem weakHopfRepresentation_tensor :
    W.weakHopfRepresentation.tensor = fun pq ↦
      weightRatio (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) W.w pq.1 pq.2 •
        jointMixedMPO (MPOTensor.blockSum W.O₀) (MPOTensor.blockSum W.O₁)
          (jointBlockSumAnalysis W.VA₀) (jointBlockSumAnalysis W.VA₁)
          (jointBlockSumSynthesis W.WA₀) (jointBlockSumSynthesis W.WA₁) pq := by
  have h1 := W.blockedFusionFamily.toWeakHopfRepresentationOfWordUnitBlock_tensor W.boundaryStar
    W.weightedMPO
    (CompleteZipperFusionFamily.ofWordSpan_comul_singleLetter W.spanLength_pos
      (fun a ↦ Nat.add_pos_left (W.hDim₀ a) _) _ _ W.weightedMPO_fusion W.wordTupleSpanTop)
    W.counitWitness_singleLetter (mixedBlockSumEquiv W.χ₀ W.χ₁)
    (CompleteZipperFusionFamily.boundaryStarOfWordGauge_singleLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (CompleteZipperFusionFamily.boundaryStarOfWordGauge_wordLetter _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    W.unit W.unitBlock_wordRowOrthonormal
  refine h1.trans <| funext fun pq ↦ ?_
  have hre : Matrix.reindex (mixedBlockSumEquiv W.χ₀ W.χ₁) (mixedBlockSumEquiv W.χ₀ W.χ₁)
      (Matrix.blockDiagonal' fun a ↦ W.weightedMPO a pq) =
      weightRatio W.w pq.1 pq.2 •
        Matrix.reindex (mixedBlockSumEquiv W.χ₀ W.χ₁) (mixedBlockSumEquiv W.χ₀ W.χ₁)
          (Matrix.blockDiagonal' fun a ↦ W.unweightedMPO a pq) := by
    ext i j
    obtain ⟨⟨a, u⟩, rfl⟩ := (mixedBlockSumEquiv W.χ₀ W.χ₁).surjective i
    obtain ⟨⟨b, v⟩, rfl⟩ := (mixedBlockSumEquiv W.χ₀ W.χ₁).surjective j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hab : a = b
    · subst hab; rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]; rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab, Matrix.blockDiagonal'_apply_ne _ _ _ hab,
        mul_zero]
  rw [hre]
  exact congrArg (weightRatio W.w pq.1 pq.2 • ·)
    (congrFun (reindex_blockDiagonal_jointMixedMPO W.O₀ W.O₁ W.VA₀ W.VA₁ W.WA₀ W.WA₁) pq)

/-- `W.weakHopfRepresentation.tensor` is arbitrary-boundary compatible with the weighted block-sum
interpolating path for every real parameter `γ : ℝ`. Source: GLM23, Section 5. -/
theorem isBoundaryCompatible_weakHopfRepresentation (γ : ℝ) :
    IsBoundaryCompatible W.weakHopfRepresentation.tensor
      (toTensorFromBlocks (μ := fun _ ↦ 1)
        (weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ)) := by
  rw [W.weakHopfRepresentation_tensor]
  let T₀ := jointMixedMPO (MPOTensor.blockSum W.O₀) (MPOTensor.blockSum W.O₁)
    (jointBlockSumAnalysis W.VA₀) (jointBlockSumAnalysis W.VA₁)
    (jointBlockSumSynthesis W.WA₀) (jointBlockSumSynthesis W.WA₁)
  exact isBoundaryCompatible_toTensorFromBlocks_of_biorthogonalDecomposition _
    (weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ)
    (fun x y μ ↦ blockMixedMPOAnalysis
      (jointBlockSumAnalysis W.VA₀ x y μ) (jointBlockSumAnalysis W.VA₁ x y μ))
    (fun x y μ ↦ blockMixedMPOSynthesis
      (jointBlockSumSynthesis W.WA₀ x y μ) (jointBlockSumSynthesis W.WA₁ x y μ))
    (fun x ↦ isBiorthogonalDecomposition_actTensor_weighted W.hw T₀
      (jointMixedEndpointInterpolation W.A₀ W.A₁ γ)
      (fun x y μ ↦ blockMixedMPOAnalysis
        (jointBlockSumAnalysis W.VA₀ x y μ) (jointBlockSumAnalysis W.VA₁ x y μ))
      (fun x y μ ↦ blockMixedMPOSynthesis
        (jointBlockSumSynthesis W.WA₀ x y μ) (jointBlockSumSynthesis W.WA₁ x y μ)) x
      (isBiorthogonalDecomposition_jointMixedMPO_action _ _ W.A₀ W.A₁ _ _ _ _ x
        (isBiorthogonalDecomposition_actTensor_blockSum_joint W.VA₀ W.WA₀ W.O₀ W.A₀ W.hA₀ x)
        (isBiorthogonalDecomposition_actTensor_blockSum_joint W.VA₁ W.WA₁ W.O₁ W.A₁ W.hA₁ x) γ))

private theorem tracePairing_counitWitness_blockOp {n : ℕ} (hn : 0 < n)
    (u v : Fin n → Fin (jDimW d₀ d₁ D₀ D₁)) :
    W.blockedFusionFamily.tracePairing W.counitWitness
        (fun c ↦ (W.weightedMPO c).blockOp n (u, v)) =
      if u = v ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ u then 1 else 0 := by
  rw [CompleteZipperFusionFamily.tracePairing_apply,
    Fintype.sum_eq_single W.unit fun _ h ↦ by simp [counitWitness, h]]
  simp only [counitWitness, ↓reduceIte, W.weightedMPO_unit_blockOp hn u v]
  split_ifs <;> simp [Matrix.trace_mul_single]

/-- `W.weakHopfRepresentation.rep 2 1` is the diagonal projection onto `IsJointChainCompatible`.
Source: GLM23, Section 5 and Appendix B. -/
theorem weakHopfRepresentation_rep_two_one (σ τ : Fin 2 → Fin (jDimW d₀ d₁ D₀ D₁)) :
    W.weakHopfRepresentation.rep 2 1 σ τ =
      if σ = τ ∧ IsJointChainCompatible d₀ d₁ D₀ D₁ σ then 1 else 0 := by
  let eB := toBoundarySpaceAlgEquiv (Fus := W.blockedFusionFamily)
    (ε := W.blockedFusionFamily.tracePairing W.counitWitness)
    (hε_l := W.counitWitness_word_left) (hε_r := W.counitWitness_word_right)
  have hdc (i k) : MPOTensor.dualCoefficient W.weakHopfRepresentation.phys.toLinearMap i k =
      PreBialgebraDual.evalAlgEquiv W.boundaryStar (eB.symm fun c ↦ W.weightedMPO c (i, k)) :=
    WithConv.ext <| LinearMap.ext fun _ ↦ rfl
  rw [← W.tracePairing_counitWitness_blockOp (by decide : 0 < 2) σ τ]
  simp only [WeakHopfRepresentation.rep, MPOTensor.weakHopfRep_apply, MPOTensor.weakHopfCoeff,
    List.ofFn_succ, Fin.isValue, Fin.succ_zero_eq_one, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, hdc, ← map_mul]
  rw [show (fun c ↦ W.weightedMPO c (σ 0, τ 0)) * (fun c ↦ W.weightedMPO c (σ 1, τ 1)) =
    fun c ↦ (W.weightedMPO c).blockOp 2 (σ, τ) from funext fun c ↦ (blockOp_two_apply ..).symm]
  change (1 : PreBialgebraDual W.boundaryStar).toConv _ = _
  rw [PreBialgebraDual.toConv_one]; rfl

/-- `W.weakHopfRepresentation.rep 2 1` fixes every two-site ground-space vector of the weighted
block-sum interpolating path for all `γ : ℝ`. Source: GLM23, Appendix B. -/
theorem weakHopfRepresentation_rep_two_one_fixes_groundSpace (γ : ℝ)
    {v : (Fin 2 → Fin (jDimW d₀ d₁ D₀ D₁)) → ℂ} (hv : v ∈ MPSTensor.groundSpace
      (toTensorFromBlocks (μ := fun _ ↦ 1)
        (weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ)) 2) :
    W.weakHopfRepresentation.rep 2 1 *ᵥ v = v := by
  obtain ⟨X, rfl⟩ := hv; funext σ
  simp only [Matrix.mulVec, dotProduct, W.weakHopfRepresentation_rep_two_one]
  rw [Fintype.sum_eq_single σ fun _ h ↦ by simp [Ne.symm h]]
  by_cases hσ : IsJointChainCompatible d₀ d₁ D₀ D₁ σ; · simp [hσ]
  simp only [hσ, and_false, ↓reduceIte, zero_mul, ← MPSTensor.mpvWithBoundary_eq_groundSpaceMap,
    mpvWithBoundary_toTensorFromBlocks_one]
  have hne : jointPhysRightSide ((Fintype.equivFin _).symm (σ 0)) ≠
      jointPhysLeftSide ((Fintype.equivFin _).symm (σ 1)) := fun he ↦
    hσ fun ⟨t, ht⟩ ↦ by
      have ht0 : t = 0 := by omega
      subst ht0; exact he
  have hside (x : Fin s) (p : Fin (jDimW d₀ d₁ D₀ D₁)) (u v : Fin (D₀ x + D₁ x))
      (h : weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ x p u v ≠ 0) :
      (finSumFinEquiv.symm u).isRight = jointPhysLeftSide ((Fintype.equivFin _).symm p) ∧
      (finSumFinEquiv.symm v).isRight = jointPhysRightSide ((Fintype.equivFin _).symm p) := by
    obtain ⟨q, rfl⟩ := (Fintype.equivFin _).surjective p
    obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective u; obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective v
    simp only [weightedJointMixedEndpointInterpolation, jointMixedEndpointInterpolation,
      bondInterpolationMatrix, Matrix.smul_apply, Matrix.mul_diagonal, jointMixedEndpointBase,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, smul_eq_mul] at h ⊢
    have h0 : jointMixedEndpointLetter W.A₀ W.A₁ q x u v ≠ 0 :=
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
  rw [show weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ x (σ 0) *
      weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ x (σ 1) = 0 from
    Matrix.ext fun u v ↦ Fintype.sum_eq_zero _ fun z ↦ by_contra fun h ↦
      hne ((hside x (σ 0) u z (left_ne_zero_of_mul h)).2.symm.trans
        (hside x (σ 1) z v (right_ne_zero_of_mul h)).1), Matrix.mul_zero, Matrix.trace_zero]

/-- Ambient-completed weak-Hopf averaged two-site parent interaction for
`WeightedJointMixedFusionData`. Source: GLM23, Section 5 and Appendix B (lines 2463–2466). -/
def completedParent (γ : ℝ) : ChainOperator (jDimW d₀ d₁ D₀ D₁) 2 :=
  W.weakHopfRepresentation.averageMatrix 2
    (weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ) +
    (1 - W.weakHopfRepresentation.rep 2 1)

/-- **Exact completed weak-Hopf parent recovery on `[0, 1]`:**
`W.completedParent γ = weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ`.
Source: GLM23, Section 5 and Appendix B. -/
theorem completedParent_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    W.completedParent γ = weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ := by
  set R := W.weakHopfRepresentation
  set h := weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁
  have hc := continuous_weightedJointMixedEndpointParentInteraction
    W.A₀ W.A₁ W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁
  have hs : Set.Ioo (0 : ℝ) 1 ⊆ {t | W.completedParent t = h t} := fun t ht ↦ by
    apply Matrix.toEuclideanLin.injective
    let A := toTensorFromBlocks (μ := fun _ ↦ 1)
      (weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ t)
    let e := WithLp.linearEquiv 2 ℂ (MPSTensor.NSiteSpace (Fin (jDimW d₀ d₁ D₀ D₁)) 2)
    let S := (MPSTensor.groundSpace A 2).map e.symm.toLinearMap
    let P := S.starProjection.toLinearMap; let 𝓡 := Coalgebra.Repr.arbitrary ℂ R.integral
    have hQ : Matrix.toEuclideanLin (R.rep 2 1) * P = P := LinearMap.ext fun ψ ↦ e.injective <| by
      obtain ⟨X, hX⟩ := (MPSTensor.mem_map_groundSpace_iff A 2 _).mp (S.starProjection_apply_mem ψ)
      change R.rep 2 1 *ᵥ e (S.starProjection ψ) = e (S.starProjection ψ)
      rw [← hX]; exact W.weakHopfRepresentation_rep_two_one_fixes_groundSpace t ⟨X, rfl⟩
    have hcom (i) : Commute P (Matrix.toEuclideanLin (R.rep 2 (R.pullThrough (𝓡.right i)))) := by
      simpa [R, WeakHopfRepresentation.mpoWithBoundary_boundary] using
        (W.isBoundaryCompatible_weakHopfRepresentation
          t).map_groundSpace_starProjection_commute_mpoWithBoundary (by decide)
          (fun Z ↦ let ⟨Z', hZ'⟩ := R.exists_conjTranspose_mpoWithBoundary_eq Z; ⟨Z', hZ' 2⟩)
          (R.boundary (R.pullThrough (𝓡.right i)))
    have havgP : R.weakHopfAverage 2 P = P := by
      have hs1 : R.weakHopfAverage 2 P = R.weakHopfAverage 2 1 * P := by
        rw [R.weakHopfAverage_eq_sum 𝓡, R.weakHopfAverage_eq_sum 𝓡, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_one, mul_assoc, (hcom i).eq, ← mul_assoc]
      rw [hs1, R.weakHopfAverage_one (by decide), hQ]
    simp only [completedParent, h, WeakHopfRepresentation.averageMatrix,
      LinearEquiv.apply_symm_apply, map_add, map_sub,
      weightedJointMixedEndpointParentInteraction_eq_toMatrix'_parentInteraction W.A₀ W.A₁ W.w ht,
      toEuclideanLin_toMatrix'_parentInteraction, Submodule.starProjection_orthogonal',
      show Matrix.toEuclideanLin (1 : ChainOperator (jDimW d₀ d₁ D₀ D₁) 2) = 1 from by ext; simp]
    change R.weakHopfAverage 2 (1 - P) + (1 - Matrix.toEuclideanLin (R.rep 2 1)) = 1 - P
    rw [R.weakHopfAverage_sub, R.weakHopfAverage_one (by decide), havgP]; abel
  rw [← closure_Ioo (zero_ne_one' ℝ)] at hγ
  exact Set.EqOn.closure hs (((R.continuous_averageMatrix 2).comp hc).add continuous_const) hc hγ

/-- Verbatim unweighted endpoint parent recovery at `γ = 0`. -/
theorem completedParent_zero :
    W.completedParent 0 = jointMixedEndpointParentInteraction W.A₀ W.A₁ 0 :=
  (W.completedParent_eq ⟨le_rfl, zero_le_one⟩).trans
    (weightedJointMixedEndpointParentInteraction_zero W.A₀ W.A₁ W.hw)

/-- Verbatim unweighted endpoint parent recovery at `γ = 1`. -/
theorem completedParent_one :
    W.completedParent 1 = jointMixedEndpointParentInteraction W.A₀ W.A₁ 1 :=
  (W.completedParent_eq ⟨zero_le_one, le_rfl⟩).trans
    (weightedJointMixedEndpointParentInteraction_one W.A₀ W.A₁ W.hw)

/-- Continuity of `W.completedParent` on all of `ℝ`. -/
theorem continuous_completedParent : Continuous W.completedParent :=
  ((W.weakHopfRepresentation.continuous_averageMatrix 2).comp
    (continuous_weightedJointMixedEndpointParentInteraction
      W.A₀ W.A₁ W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁)).add continuous_const

/-- Positive semidefiniteness of `W.completedParent γ` for all `γ ∈ [0, 1]`. -/
theorem completedParent_posSemidef {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (W.completedParent γ).PosSemidef :=
  W.completedParent_eq hγ ▸ posSemidef_weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ

/-- Periodic commutation of `W.completedParent` with the total block-sum weighted weak-Hopf MPO.
Source: GLM23, Section 5 and Appendix B. -/
theorem hamiltonian_completedParent_commute_total {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩; Commute
      (Interaction.translationInvariant N (W.completedParent γ)).hamiltonian
      (mpo W.weakHopfRepresentation.tensor N) := by
  have : NeZero N := ⟨by omega⟩; rw [W.completedParent_eq hγ]
  exact hamiltonian_weightedParent_commute_mpo_of_union (ι := Unit) W.hw W.A₀ W.A₁ W.hSpan₀ W.hSpan₁
    W.hD₀ W.hD₁ (fun _ ↦ W.weakHopfRepresentation.tensor)
    (fun t _ _ ↦ W.isBoundaryCompatible_weakHopfRepresentation t)
    (fun _ Z ↦ let ⟨Y, hY⟩ := W.weakHopfRepresentation.exists_conjTranspose_mpoWithBoundary_eq Z;
      ⟨(), Y, hY 2⟩) hγ () hN

/-- Periodic commutation of `W.completedParent` with every individual label `a : Fin r` weighted
MPO via `physicalAdjointTensor_weightedJointMixedMPO_of_gauge`. Source: GLM23, Section 5. -/
theorem hamiltonian_completedParent_commute_label {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    {N : ℕ} (hN : 2 ≤ N) (a : Fin r) :
    haveI : NeZero N := ⟨by omega⟩; Commute
      (Interaction.translationInvariant N (W.completedParent γ)).hamiltonian
      (mpo (W.weightedMPO a) N) := by
  have : NeZero N := ⟨by omega⟩; rw [W.completedParent_eq hγ]
  exact hamiltonian_weightedParent_commute_mpo_of_union (ι := Fin r) W.hw W.A₀ W.A₁ W.hSpan₀
    W.hSpan₁ W.hD₀ W.hD₁ W.weightedMPO
    (fun t _ b ↦ isBoundaryCompatible_weightedJointMixedMPO_interpolation
      W.toJointMixedFusionBase W.hw b t)
    (fun b X ↦ ⟨W.dual b, _, conjTranspose_mpoWithBoundary_weightedJointMixedMPO_of_gauge
      W.toJointMixedFusionBase W.hw b (W.dualGauge b) X 2⟩) hγ a hN

/-- Exact periodic ground space of `W.completedParent` across `[0, 1]` for every `N ≥ 2`. -/
theorem ker_hamiltonian_completedParent (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩; LinearMap.ker (Matrix.toEuclideanLin
      (Interaction.translationInvariant N (W.completedParent γ)).hamiltonian) =
      (blockPeriodicMpvMapES
        (weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ) N).range := by
  have : NeZero N := ⟨by omega⟩; rw [W.completedParent_eq γ.property]
  exact ker_hamiltonian_translationInvariant_weightedJointMixedEndpointParentInteraction
    W.A₀ W.A₁ W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁ γ hN

/-- **Uniform `[0, 1]` spectral gap for `W.completedParent`** above ground energy `0` for all
ring lengths `N ≥ 2`. Source: GLM23, Section 5 and Appendix B. -/
theorem exists_uniform_completedParent_gap :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N (W.completedParent γ)).hamiltonian 0 δ := by
  obtain ⟨δ, hδ, hGap⟩ := exists_uniform_weightedJointMixedEndpointParentInteraction_gap
    W.A₀ W.A₁ W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁
  obtain ⟨x₀, _, _⟩ := W.hM_pos W.unit
  refine ⟨δ, hδ, fun γ N hN ↦ ⟨?_, fun μ hμ ↦ by
    have : NeZero N := ⟨by omega⟩; rw [W.completedParent_eq γ.property] at hμ
    simpa only [zero_add, Complex.ofReal_zero] using hGap γ N hN μ hμ⟩⟩
  have : NeZero N := ⟨by omega⟩
  rw [ManyBody.groundSpace_zero, W.ker_hamiltonian_completedParent γ hN]; intro hbot
  let e₀ : EuclideanSpace ℂ (Fin s) := WithLp.toLp 2 (Pi.single x₀ (1 : ℂ))
  have he : e₀ = 0 := blockPeriodicMpvMapES_weightedJointMixedEndpointInterpolation_injective
    W.A₀ W.A₁ W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁ γ (N := N) (by omega)
    (((Submodule.mem_bot ℂ).mp (hbot ▸ LinearMap.mem_range_self _ e₀)).trans (map_zero _).symm)
  exact one_ne_zero (α := ℂ) <| by simpa [e₀] using congrArg (fun v ↦ v.ofLp x₀) he

end WeightedJointMixedFusionData

section RepS3Instantiation

/-- **Exact completed weak-Hopf parent recovery and endpoint agreement on the `Rep(S₃)` regular
module** (`D = (1, 2, 1)`, `w = (1, 2, 1)`). Source: GLM23, Section 5 and Appendix B. -/
theorem repS3Regular_completedParent_eq_and_endpoints :
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      repS3RegularWeightedData.completedParent γ =
        weightedJointMixedEndpointParentInteraction repS3Weight repS3Irrep repS3Irrep γ) ∧
    repS3RegularWeightedData.completedParent 0 =
      jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 0 ∧
    repS3RegularWeightedData.completedParent 1 =
      jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 1 ∧
    Continuous repS3RegularWeightedData.completedParent ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, (repS3RegularWeightedData.completedParent γ).PosSemidef) :=
  ⟨fun _ hγ ↦ repS3RegularWeightedData.completedParent_eq hγ,
   repS3RegularWeightedData.completedParent_zero,
   repS3RegularWeightedData.completedParent_one,
   repS3RegularWeightedData.continuous_completedParent,
   fun _ hγ ↦ repS3RegularWeightedData.completedParent_posSemidef hγ⟩

/-- **Symmetry commutation and exact periodic ground space on the `Rep(S₃)` regular module:**
for every `γ ∈ [0, 1]` and `N ≥ 2`, the completed parent Hamiltonian commutes with both the total
weak-Hopf MPO and every individual `Rep(S₃)` label `a : Fin 3`, and its kernel equals the periodic
weighted block MPS ground space (coinciding verbatim with `repS3Irrep` at `γ = 0, 1`).
Source: GLM23, Section 5 and Appendix B. -/
theorem repS3Regular_completedParent_commute_and_groundSpace (γ : unitInterval) {N : ℕ}
    (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (Interaction.translationInvariant N
        (repS3RegularWeightedData.completedParent γ)).hamiltonian
      (mpo repS3RegularWeightedData.weakHopfRepresentation.tensor N) ∧
    (∀ a : Fin 3, Commute (Interaction.translationInvariant N
        (repS3RegularWeightedData.completedParent γ)).hamiltonian
      (mpo (repS3RegularWeightedData.weightedMPO a) N)) ∧
    LinearMap.ker (Matrix.toEuclideanLin (Interaction.translationInvariant N
        (repS3RegularWeightedData.completedParent γ)).hamiltonian) =
      (blockPeriodicMpvMapES
        (weightedJointMixedEndpointInterpolation repS3Weight repS3Irrep repS3Irrep γ) N).range := by
  have : NeZero N := ⟨by omega⟩
  exact ⟨repS3RegularWeightedData.hamiltonian_completedParent_commute_total γ.property hN,
    fun a ↦ repS3RegularWeightedData.hamiltonian_completedParent_commute_label γ.property hN a,
    repS3RegularWeightedData.ker_hamiltonian_completedParent γ hN⟩

/-- **End-to-end unequal-bond `Rep(S₃)` regular-module realization (`D = (1, 2, 1)`):**
all 15 Böhm–Nill–Szlachányi C\*-weak-Hopf axioms hold on `repS3RegularWeightedData`, no unweighted
`JointMixedFusionData` extends `repS3RegularFusionBase`, and the completed weak-Hopf parent
Hamiltonian admits a single uniform spectral gap `δ > 0` across all `γ ∈ [0, 1]` and all `N ≥ 2`.
Source: Böhm–Nill–Szlachányi Defs. 2.1, 3.1; GLM23, Section 5 and Appendix B. -/
theorem repS3Regular_completedParent_uniform_gap_and_bns :
    IsBNSWeakHopfData repS3RegularWeightedData.boundaryStar
      repS3RegularWeightedData.weakHopfRepresentation.pullThrough
      repS3RegularWeightedData.weakHopfRepresentation.integral ∧
    (¬ ∃ D : JointMixedFusionData 3 3 6 6 repS3Dim repS3Dim,
      D.toJointMixedFusionBase = repS3RegularFusionBase) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      IsGapped (Interaction.translationInvariant N
        (repS3RegularWeightedData.completedParent γ)).hamiltonian 0 δ) :=
  ⟨repS3Regular_isBNSWeakHopfData,
   not_exists_jointMixedFusionData_repS3Regular,
   repS3RegularWeightedData.exists_uniform_completedParent_gap⟩

end RepS3Instantiation

end MPSTensor.MPOSymmetry
