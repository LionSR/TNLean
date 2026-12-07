/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointNonunitalEnlargedWeakHopf
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointWeightedWeakHopfParent
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.MPO.NonunitalEnlargedWeakHopf

/-!
# Nonunital enlarged-space weak-Hopf realization for weighted multi-block `jointMixedMPO`

Lifts the unblocked unital weighted weak-Hopf realization of `WeightedJointMixedFusionData`
(constructed on `JointMixedPhysical d₀ d₁ D₀ D₁` in `JointMixedWeakHopfWeighted` and
`JointWeightedWeakHopfParent`) along any physical isometry
`J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ` (`Jᴴ * J = 1`) to a
`NonunitalWeakHopfRepresentation` on the enlarged multi-block physical space `ℂ^{d_enl}`, and
instantiates it on zero-padded spectator spaces and on the unequal-bond `Rep(S₃)` regular module:

1. **General isometric lift of `WeightedJointMixedFusionData` (`enlargedNonunitalWeakHopfRep`):**
   specializes `WeakHopfRepresentation.isometricLift` along any isometry `J`, giving:
   - exact nonunital unit action `phys 1 = J * Jᴴ`, exact `n`-site represented coproduct
     `rep n x = singleKrausMap J_n (W.rep n x)`, and `rep 2 1` fixing every enlarged two-site
     weighted ground-space vector;
   - exact operator-tensor identification with `changePhysicalBasis J` of the diagonally weighted
     block-sum `jointMixedMPO`, central boundary-selector recovery of every lifted label
     `enlargedWeightedMPO J a`, total periodic MPO sum decomposition, exact weighted block action
     on `enlargedWeightedInterpolation J γ`, exact `IsMPOFusionAlgebra`, and strict-enlargement
     unital obstruction whenever `J * Jᴴ ≠ 1` (in particular `d_joint < d_enl`);
   - verbatim completed parent recovery
     `completedParentMatrix 2 (enlargedWeightedParentInteraction J γ) =
       enlargedWeightedParentInteraction J γ` on `[0, 1]` with verbatim lifted unweighted endpoint
     recovery at `γ = 0, 1`, continuity on `ℝ`, positive semidefiniteness on `[0, 1]`, periodic
     commutation with both the total weak-Hopf MPO and every individual label `a : Fin r`, exact
     constant-dimension `s` periodic ground space with continuous ground-space projection, and a
     uniform `[0, 1]` periodic spectral gap `0 < δ ≤ 1` for all `N ≥ 2`.
2. **Zero-padded spectator enlargement (`paddedNonunitalWeakHopfRep`):** lifts along
   `commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁` onto
   `ℂ^{(d_joint + e₀) + e₁}` with strict unital obstruction whenever `0 < e₀ ∨ 0 < e₁`.
   The polar-to-original ambient weighted enlargement is developed in
   `JointWeightedPolarEnlargedWeakHopf`.
3. **Concrete unequal-bond `Rep(S₃)` regular-module enlarged instantiation:** instantiates both
   arbitrary isometric lifting and zero-padded spectator enlargement on `repS3RegularWeightedData`
   (`D = (1, 2, 1)`, `w = (1, 2, 1)`), combining all 15 Böhm--Nill--Szlachányi C\*-weak-Hopf
   axioms and nonexistence of any unweighted realization with strict-enlargement nonunital
   obstruction and uniform `[0, 1]` periodic spectral gap `0 < δ ≤ 1`.

**Scope restriction (weighted dual-block gauge, endpoint normality, and left separation):**
constructing active `WeightedJointMixedFusionData` requires positive block weights and
`WeightedDualBlockEndpointGaugeData` (or weighted Frobenius reciprocity / block-scalar physical
Gram data), endpoint normality, pairwise left-endpoint gauge-phase separation, and nonvanishing
per-label multiplicities (`docs/paper-gaps/glm23_block_injective_mixed_path.tex`,
`docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`).

Source: Garre-Rubio--Lootens--Molnár, `arXiv:2203.12563v3`, Section 5 (`REsubmission.tex`,
lines 1584--1777) and Appendix B (lines 2463--2466); Böhm--Nill--Szlachányi, J. Algebra 221
(1999), Definitions 2.1 and 3.1.
-/

set_option maxSynthPendingDepth 3

open scoped Matrix ComplexOrder
open ManyBody ManyBody.Interaction MPTensor
open MPOTensor (PreBialgebraDual WeakHopfRepresentation NonunitalWeakHopfRepresentation
  ChainOperator mpoWithBoundary mpo actTensor)
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

noncomputable section

namespace MPSTensor.MPOSymmetry

/-! ### General isometric lift of `WeightedJointMixedFusionData` -/

namespace WeightedJointMixedFusionData

variable {r s d₀ d₁ d_enl : ℕ} {D₀ D₁ : Fin s → ℕ}
variable (W : WeightedJointMixedFusionData r s d₀ d₁ D₀ D₁)

/-- On `[0, 1]`, the unital weighted weak-Hopf average of `W` fixes the active two-site weighted
support projection `1 - weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ`.
Source: GLM23, Section 5 and Appendix B. -/
theorem active_averageMatrix_support_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    W.weakHopfRepresentation.toNonunital.averageMatrix 2
        (1 - weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ) =
      1 - weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ := by
  set A := W.weakHopfRepresentation.averageMatrix 2
    (weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ)
  set Q := W.weakHopfRepresentation.rep 2 1
  set H := weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ
  have h : A + (1 - Q) = H := W.completedParent_eq hγ
  rw [W.weakHopfRepresentation.toNonunital.averageMatrix_sub,
    W.weakHopfRepresentation.toNonunital.averageMatrix_one two_pos,
    W.weakHopfRepresentation.toNonunital_averageMatrix_eq,
    WeakHopfRepresentation.toNonunital_rep]
  change Q - A = 1 - H
  rw [← h]; abel

section GeneralIsometricLift

variable (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ)

/-- **General isometric lift of `WeightedJointMixedFusionData` to a
`NonunitalWeakHopfRepresentation`** on an enlarged physical space `ℂ^{d_enl}` along any physical
isometry `J` (`Jᴴ * J = 1`). Source: GLM23, Section 5 and Appendix B. -/
def enlargedNonunitalWeakHopfRep (hJ : Jᴴ * J = 1) :
    NonunitalWeakHopfRepresentation (PreBialgebraDual W.boundaryStar)
      d_enl ((∑ a, W.χ₀ a) + (∑ a, W.χ₁ a)) :=
  W.weakHopfRepresentation.isometricLift J hJ

/-- The `J`-lifted individual weighted label MPO on the enlarged physical space `ℂ^{d_enl}`. -/
def enlargedWeightedMPO (a : Fin r) : MPOTensor d_enl (W.χ₀ a + W.χ₁ a) :=
  changePhysicalBasis J (W.weightedMPO a)

/-- The `J`-lifted weighted interpolating block tensor on `ℂ^{d_enl}`. -/
def enlargedWeightedInterpolation (γ : ℝ) (x : Fin s) : MPSTensor d_enl (D₀ x + D₁ x) :=
  rotatePhysical J (weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ x)

/-- The `J`-extended continuous weighted two-site parent interaction on `ℂ^{d_enl}`. -/
def enlargedWeightedParentInteraction (γ : ℝ) : ChainOperator d_enl 2 :=
  isometricInteractionExtension J (weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ)

/-- On one site, the nonunital unit action of `W.enlargedNonunitalWeakHopfRep J hJ` is the exact
active-subspace orthogonal projection `J * Jᴴ`. -/
@[simp] theorem enlargedNonunitalWeakHopfRep_phys_one (hJ : Jᴴ * J = 1) :
    (W.enlargedNonunitalWeakHopfRep J hJ).phys 1 = J * Jᴴ :=
  W.weakHopfRepresentation.isometricLift_phys_one J hJ

/-- On `n` sites, the lifted represented coproduct is `J^{\otimes n}`-conjugation of the active
weighted represented coproduct. -/
theorem enlargedNonunitalWeakHopfRep_rep (hJ : Jᴴ * J = 1)
    (n : ℕ) (x : PreBialgebraDual W.boundaryStar) :
    (W.enlargedNonunitalWeakHopfRep J hJ).rep n x =
      singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) (W.weakHopfRepresentation.rep n x) :=
  W.weakHopfRepresentation.isometricLift_rep J hJ n x

/-- The two-site nonunital unit projection `(W.enlargedNonunitalWeakHopfRep J hJ).rep 2 1` fixes
every vector in the two-site ground space of the lifted weighted block-sum interpolation for all
`γ : ℝ`. -/
theorem enlargedNonunitalWeakHopfRep_rep_two_one_fixes_groundSpace (hJ : Jᴴ * J = 1)
    (γ : ℝ) {v : (Fin 2 → Fin d_enl) → ℂ}
    (hv : v ∈ MPSTensor.groundSpace
      (toTensorFromBlocks (μ := fun _ ↦ 1) (W.enlargedWeightedInterpolation J γ)) 2) :
    (W.enlargedNonunitalWeakHopfRep J hJ).rep 2 1 *ᵥ v = v := by
  have hrot : toTensorFromBlocks (μ := fun _ ↦ 1) (W.enlargedWeightedInterpolation J γ) =
      rotatePhysical J (toTensorFromBlocks (μ := fun _ ↦ 1)
        (weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ)) := by
    funext i
    simp only [toTensorFromBlocks, rotatePhysical_apply, enlargedWeightedInterpolation, one_smul]
    ext a b
    obtain ⟨⟨x, p⟩, rfl⟩ := finSigmaFinEquiv.surjective a
    obtain ⟨⟨y, q⟩, rfl⟩ := finSigmaFinEquiv.surjective b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply]
    split_ifs with hxy
    · subst hxy; simp
    · simp
  rw [hrot, MPSTensor.groundSpace_rotatePhysical_rectangular] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  let J2 := Matrix.piKronecker fun _ : Fin 2 ↦ J
  have hJ2 : J2ᴴ * J2 = 1 := Matrix.IsIsometry.piKronecker fun _ ↦ hJ
  rw [W.enlargedNonunitalWeakHopfRep_rep J hJ 2 1]
  change (J2 * W.weakHopfRepresentation.rep 2 1 * J2ᴴ) *ᵥ (J2 *ᵥ u) = J2 *ᵥ u
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hJ2, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, W.weakHopfRepresentation_rep_two_one_fixes_groundSpace γ hu]

/-- The operator tensor of `W.enlargedNonunitalWeakHopfRep J hJ` equals `changePhysicalBasis J`
of the diagonally weighted block-sum `jointMixedMPO` **verbatim**. -/
theorem enlargedNonunitalWeakHopfRep_tensor (hJ : Jᴴ * J = 1) :
    (W.enlargedNonunitalWeakHopfRep J hJ).tensor =
      changePhysicalBasis J (fun pq ↦
        jointWeightScale (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) W.w pq.1 pq.2 •
          jointMixedMPO (MPOTensor.blockSum W.O₀) (MPOTensor.blockSum W.O₁)
            (jointBlockSumAnalysis W.VA₀) (jointBlockSumAnalysis W.VA₁)
            (jointBlockSumSynthesis W.WA₀) (jointBlockSumSynthesis W.WA₁) pq) := by
  rw [enlargedNonunitalWeakHopfRep, W.weakHopfRepresentation.isometricLift_tensor J hJ,
    W.weakHopfRepresentation_tensor]

/-- Closing `(W.enlargedNonunitalWeakHopfRep J hJ).tensor` with the central boundary selector
`mixedBlockSelector W.χ₀ W.χ₁ a` recovers `mpo (W.enlargedWeightedMPO J a) N` for every label
`a : Fin r` and every length `N : ℕ`. -/
theorem mpoWithBoundary_enlargedNonunitalWeakHopfRep_selector (hJ : Jᴴ * J = 1)
    (a : Fin r) (N : ℕ) :
    mpoWithBoundary (W.enlargedNonunitalWeakHopfRep J hJ).tensor
        (mixedBlockSelector W.χ₀ W.χ₁ a) N =
      mpo (W.enlargedWeightedMPO J a) N := by
  have hdiag : W.weakHopfRepresentation.tensor =
      fun pq ↦
        Matrix.reindex (mixedBlockSumEquiv W.χ₀ W.χ₁) (mixedBlockSumEquiv W.χ₀ W.χ₁)
          (Matrix.blockDiagonal' fun b ↦ W.weightedMPO b pq) := by
    rw [W.weakHopfRepresentation_tensor]
    funext pq
    rw [← reindex_blockDiagonal_jointMixedMPO W.O₀ W.O₁ W.VA₀ W.VA₁ W.WA₀ W.WA₁]
    ext i j
    obtain ⟨⟨b₁, u⟩, rfl⟩ := (mixedBlockSumEquiv W.χ₀ W.χ₁).surjective i
    obtain ⟨⟨b₂, v⟩, rfl⟩ := (mixedBlockSumEquiv W.χ₀ W.χ₁).surjective j
    simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, smul_eq_mul]
    by_cases hb : b₁ = b₂
    · subst hb; rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]; rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hb, Matrix.blockDiagonal'_apply_ne _ _ _ hb,
        mul_zero]
  rw [enlargedNonunitalWeakHopfRep, W.weakHopfRepresentation.isometricLift_tensor J hJ,
    mpoWithBoundary_changePhysicalBasis, hdiag,
    mpoWithBoundary_mixedBlockSelector W.weightedMPO a N, ← mpo_changePhysicalBasis,
    enlargedWeightedMPO]

/-- At every chain length `N : ℕ`, the periodic operator of `W.enlargedNonunitalWeakHopfRep J hJ`
decomposes as the sum of the lifted per-label weighted periodic operators
`mpo (W.enlargedWeightedMPO J a) N`. -/
theorem enlargedNonunitalWeakHopfRep_mpo_eq_sum (hJ : Jᴴ * J = 1) (N : ℕ) :
    mpo (W.enlargedNonunitalWeakHopfRep J hJ).tensor N =
      ∑ a : Fin r, mpo (W.enlargedWeightedMPO J a) N := by
  have hsumSel : ∑ a : Fin r, mixedBlockSelector W.χ₀ W.χ₁ a = 1 := by
    ext u v
    obtain ⟨⟨a, α⟩, rfl⟩ := (mixedBlockSumEquiv W.χ₀ W.χ₁).surjective u
    obtain ⟨⟨b, β⟩, rfl⟩ := (mixedBlockSumEquiv W.χ₀ W.χ₁).surjective v
    simp only [mixedBlockSelector, Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.sigmaBlockInclusion, Matrix.one_apply, Equiv.apply_eq_iff_eq]
    rw [Finset.sum_eq_single a
      (fun c _ hca ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hca]) (by simp)]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  rw [← MPOTensor.mpoWithBoundary_one, ← hsumSel]
  have hlin : ∀ (S : Finset (Fin r))
      (X : Fin r → Matrix (Fin ((∑ a, W.χ₀ a) + (∑ a, W.χ₁ a)))
        (Fin ((∑ a, W.χ₀ a) + (∑ a, W.χ₁ a))) ℂ),
      mpoWithBoundary (W.enlargedNonunitalWeakHopfRep J hJ).tensor (∑ a ∈ S, X a) N =
        ∑ a ∈ S, mpoWithBoundary (W.enlargedNonunitalWeakHopfRep J hJ).tensor (X a) N := by
    intro S X; ext σ τ
    simp only [mpoWithBoundary, Matrix.sum_mul, Matrix.trace_sum, Matrix.sum_apply]
  rw [hlin]
  exact Finset.sum_congr rfl fun a _ ↦
    W.mpoWithBoundary_enlargedNonunitalWeakHopfRep_selector J hJ a N

/-- Whenever `J * Jᴴ ≠ 1`, no unital `WeakHopfRepresentation` can have the lifted enlarged
weighted operator tensor `(W.enlargedNonunitalWeakHopfRep J hJ).tensor`. -/
theorem enlargedNonunitalWeakHopfRep_tensor_ne_unital
    {H' : Type*} [Ring H'] [Algebra ℂ H'] [Coalgebra ℂ H'] [StarRing H'] [StarModule ℂ H']
    (hJ : Jᴴ * J = 1) (hProj : J * Jᴴ ≠ 1)
    (U : WeakHopfRepresentation H' d_enl ((∑ a, W.χ₀ a) + (∑ a, W.χ₁ a))) :
    (W.enlargedNonunitalWeakHopfRep J hJ).tensor ≠ U.tensor := by
  rw [enlargedNonunitalWeakHopfRep, W.weakHopfRepresentation.isometricLift_tensor J hJ]
  exact U.changePhysicalBasis_ne_tensor_of_proj_ne_one J hJ hProj W.weakHopfRepresentation.tensor

/-- Whenever `jointMixedPhysicalDim d₀ d₁ D₀ D₁ < d_enl`, no unital `WeakHopfRepresentation`
can have the lifted enlarged weighted operator tensor
`(W.enlargedNonunitalWeakHopfRep J hJ).tensor`. -/
theorem enlargedNonunitalWeakHopfRep_tensor_ne_unital_of_lt
    {H' : Type*} [Ring H'] [Algebra ℂ H'] [Coalgebra ℂ H'] [StarRing H'] [StarModule ℂ H']
    (hJ : Jᴴ * J = 1) (hlt : jointMixedPhysicalDim d₀ d₁ D₀ D₁ < d_enl)
    (U : WeakHopfRepresentation H' d_enl ((∑ a, W.χ₀ a) + (∑ a, W.χ₁ a))) :
    (W.enlargedNonunitalWeakHopfRep J hJ).tensor ≠ U.tensor := by
  rw [enlargedNonunitalWeakHopfRep, W.weakHopfRepresentation.isometricLift_tensor J hJ]
  exact U.changePhysicalBasis_ne_tensor_of_lt J hJ hlt W.weakHopfRepresentation.tensor

/-- Each lifted weighted label MPO `W.enlargedWeightedMPO J a` acts on
`W.enlargedWeightedInterpolation J γ x` by an exact biorthogonal decomposition for every `γ`. -/
theorem enlargedWeightedMPO_action (hJ : Jᴴ * J = 1) (a : Fin r) (x : Fin s) (γ : ℝ) :
    IsBiorthogonalDecomposition
      (actTensor (W.enlargedWeightedMPO J a) (W.enlargedWeightedInterpolation J γ x))
      (fun q : (y : Fin s) × Fin (W.M a x y) ↦ W.enlargedWeightedInterpolation J γ q.1)
      (fun q ↦ blockMixedMPOAnalysis (W.VA₀ a x q.1 q.2) (W.VA₁ a x q.1 q.2))
      (fun q ↦ blockMixedMPOSynthesis (W.WA₀ a x q.1 q.2) (W.WA₁ a x q.1 q.2)) := by
  have hact := isBiorthogonalDecomposition_weightedJointMixedMPO_action
    W.toJointMixedFusionBase W.hw a x γ
  have hJpull : rotatePhysical Jᴴ (W.enlargedWeightedInterpolation J γ x) =
      weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ x := by
    rw [enlargedWeightedInterpolation, rotatePhysical_rotatePhysical, hJ, rotatePhysical_one]
  have hact' : IsBiorthogonalDecomposition
      (actTensor (W.weightedMPO a) (rotatePhysical Jᴴ (W.enlargedWeightedInterpolation J γ x)))
      (fun q : (y : Fin s) × Fin (W.M a x y) ↦
        weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ q.1)
      (fun q ↦ blockMixedMPOAnalysis (W.VA₀ a x q.1 q.2) (W.VA₁ a x q.1 q.2))
      (fun q ↦ blockMixedMPOSynthesis (W.WA₀ a x q.1 q.2) (W.WA₁ a x q.1 q.2)) := by
    rw [hJpull]; exact hact
  exact hact'.actTensor_changePhysicalBasis J (W.weightedMPO a)
    (W.enlargedWeightedInterpolation J γ x)

/-- The lifted weighted label MPO family `W.enlargedWeightedMPO J` satisfies the exact periodic
fusion algebra rules with multiplicities `W.N`. -/
theorem enlargedWeightedMPO_fusion (hJ : Jᴴ * J = 1) :
    MPOTensor.IsMPOFusionAlgebra (W.enlargedWeightedMPO J) W.N :=
  MPOTensor.isMPOFusionAlgebra_of_biorthogonalDecompositions
    (fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (W.VF₀ a b c μ) (W.VF₁ a b c μ))
    (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (W.WF₀ a b c μ) (W.WF₁ a b c μ))
    fun a b ↦ by
      unfold enlargedWeightedMPO
      rw [MPOTensor.mulTensor_changePhysicalBasis J hJ]
      exact (W.weightedMPO_fusion a b).changePhysicalBasis J _

/-- On every periodic chain of length `N > 0`, `mpo (W.enlargedWeightedMPO J a) N` maps each lifted
weighted block state to the multiplicity-weighted sum of lifted weighted block states. -/
theorem enlargedWeightedMPO_mpo_mulVec (hJ : Jᴴ * J = 1) (a : Fin r) (x : Fin s) (γ : ℝ)
    {N : ℕ} (hN : 0 < N) :
    mpo (W.enlargedWeightedMPO J a) N *ᵥ
        (mpv (W.enlargedWeightedInterpolation J γ x) : Cfg d_enl N → ℂ) =
      ∑ y : Fin s, (W.M a x y : ℂ) •
        (mpv (W.enlargedWeightedInterpolation J γ y) : Cfg d_enl N → ℂ) := by
  rw [MPOTensor.mpo_mulVec_mpv]
  funext σ
  have h := W.enlargedWeightedMPO_action J hJ a x γ
  have ht := h.trace_mul_evalWord 1 (List.ofFn σ) (by rw [Ne, List.ofFn_eq_nil_iff]; omega)
  have hret (y : Fin s) (μ : Fin (W.M a x y)) :
      blockMixedMPOAnalysis (W.VA₀ a x y μ) (W.VA₁ a x y μ) *
        blockMixedMPOSynthesis (W.WA₀ a x y μ) (W.WA₁ a x y μ) = 1 := h.retract ⟨y, μ⟩
  simp only [mpv, coeff, Matrix.mul_one, hret, Matrix.one_mul, Fintype.sum_sigma, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at ht ⊢
  rw [ht]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change ∑ _ : Fin (W.M a x c),
      (Kraus.evalWord (W.enlargedWeightedInterpolation J γ c) (List.ofFn σ)).trace = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Exact ambient completed parent recovery on the enlarged weighted multi-block physical space:**
for every `γ ∈ [0, 1]`, the nonunital completed average
`E_nonunital(h_{w,enl}) + (1 - Q_2)` recovers `W.enlargedWeightedParentInteraction J γ`
**verbatim**. Source: GLM23, Section 5 and Appendix B. -/
theorem enlargedNonunitalWeakHopfRep_completedParent_eq (hJ : Jᴴ * J = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (W.enlargedWeightedParentInteraction J γ) =
      W.enlargedWeightedParentInteraction J γ :=
  W.weakHopfRepresentation.isometricLift_completedParentMatrix_eq_self J hJ two_pos
    (W.active_averageMatrix_support_eq hγ)

/-- Verbatim lifted unweighted endpoint parent recovery at `γ = 0`. -/
theorem enlargedNonunitalWeakHopfRep_completedParent_zero (hJ : Jᴴ * J = 1) :
    (W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (W.enlargedWeightedParentInteraction J 0) =
      isometricInteractionExtension J (jointMixedEndpointParentInteraction W.A₀ W.A₁ 0) := by
  rw [W.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ ⟨le_rfl, zero_le_one⟩,
    enlargedWeightedParentInteraction,
    weightedJointMixedEndpointParentInteraction_zero W.A₀ W.A₁ W.hw]

/-- Verbatim lifted unweighted endpoint parent recovery at `γ = 1`. -/
theorem enlargedNonunitalWeakHopfRep_completedParent_one (hJ : Jᴴ * J = 1) :
    (W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (W.enlargedWeightedParentInteraction J 1) =
      isometricInteractionExtension J (jointMixedEndpointParentInteraction W.A₀ W.A₁ 1) := by
  rw [W.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ ⟨zero_le_one, le_rfl⟩,
    enlargedWeightedParentInteraction,
    weightedJointMixedEndpointParentInteraction_one W.A₀ W.A₁ W.hw]

/-- **Ambient complement of the nonunital averaged weighted support projection:** for every
`γ ∈ [0, 1]`, `1 - E_nonunital(1 - h_{w,enl}) = h_{w,enl}` verbatim on `ℂ^{d_enl}`. -/
theorem enlargedNonunitalWeakHopfRep_one_sub_averageMatrix_support_eq (hJ : Jᴴ * J = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    1 - (W.enlargedNonunitalWeakHopfRep J hJ).averageMatrix 2
        (1 - W.enlargedWeightedParentInteraction J γ) =
      W.enlargedWeightedParentInteraction J γ := by
  rw [← (W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix_one_sub two_pos,
    sub_sub_cancel]
  exact W.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ hγ

/-- Continuity of the enlarged weighted nonunital completed parent interaction on all of `ℝ`. -/
theorem continuous_enlargedWeightedCompletedParent (hJ : Jᴴ * J = 1) :
    Continuous fun γ : ℝ ↦
      (W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (W.enlargedWeightedParentInteraction J γ) := by
  have hc_base := continuous_weightedJointMixedEndpointParentInteraction W.A₀ W.A₁
    W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁
  have hc_enl : Continuous (W.enlargedWeightedParentInteraction J) := by
    unfold enlargedWeightedParentInteraction isometricInteractionExtension
    simp only [singleKrausMap_apply]
    exact continuous_const.sub
      ((continuous_const.matrix_mul (continuous_const.sub hc_base)).matrix_mul continuous_const)
  exact (((W.enlargedNonunitalWeakHopfRep J hJ).continuous_averageMatrix 2).comp hc_enl).add
    continuous_const

/-- Positive semidefiniteness of the enlarged weighted nonunital completed parent interaction on
`[0, 1]`. -/
theorem enlargedWeightedCompletedParent_posSemidef (hJ : Jᴴ * J = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ((W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
      (W.enlargedWeightedParentInteraction J γ)).PosSemidef := by
  rw [W.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ hγ]
  exact isometricInteractionExtension_posSemidef J hJ
    (posSemidef_weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ)

/-- Periodic commutation of the enlarged weighted nonunital completed parent Hamiltonian with the
total weak-Hopf operator `mpo (W.enlargedNonunitalWeakHopfRep J hJ).tensor N` across `[0, 1]` and
all `N ≥ 2`. -/
theorem hamiltonian_enlargedWeightedCompletedParent_commute_total (hJ : Jᴴ * J = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N
        ((W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (W.enlargedWeightedParentInteraction J γ))).hamiltonian
      (mpo (W.enlargedNonunitalWeakHopfRep J hJ).tensor N) := by
  have : NeZero N := ⟨by omega⟩
  rw [W.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ hγ,
    enlargedNonunitalWeakHopfRep, W.weakHopfRepresentation.isometricLift_tensor J hJ]
  have hcomm := W.hamiltonian_completedParent_commute_total hγ hN
  rw [W.completedParent_eq hγ] at hcomm
  exact commute_hamiltonian_isometricInteractionExtension_mpo_changePhysicalBasis J hJ
    (posSemidef_weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ)
    W.weakHopfRepresentation.tensor hN hcomm

/-- Periodic commutation of the enlarged weighted nonunital completed parent Hamiltonian with every
individual lifted weighted label operator `mpo (W.enlargedWeightedMPO J a) N` across `[0, 1]` and
all `N ≥ 2`. -/
theorem hamiltonian_enlargedWeightedCompletedParent_commute_label (hJ : Jᴴ * J = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) (a : Fin r) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N
        ((W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (W.enlargedWeightedParentInteraction J γ))).hamiltonian
      (mpo (W.enlargedWeightedMPO J a) N) := by
  have : NeZero N := ⟨by omega⟩
  rw [W.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ hγ]
  have hcomm := W.hamiltonian_completedParent_commute_label hγ hN a
  rw [W.completedParent_eq hγ] at hcomm
  exact commute_hamiltonian_isometricInteractionExtension_mpo_changePhysicalBasis J hJ
    (posSemidef_weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ)
    (W.weightedMPO a) hN hcomm

/-- Exact periodic ground space of the enlarged weighted nonunital completed parent Hamiltonian
across `[0, 1]` and all `N ≥ 2`: it equals the span of the `s` lifted weighted periodic block
states. -/
theorem ker_hamiltonian_enlargedWeightedCompletedParent (hJ : Jᴴ * J = 1)
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (W.enlargedWeightedParentInteraction J γ))).hamiltonian) =
      (blockPeriodicMpvMapES (W.enlargedWeightedInterpolation J γ) N).range := by
  have : NeZero N := ⟨by omega⟩
  rw [W.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ γ.property,
    enlargedWeightedParentInteraction,
    isometricInteractionExtension_ker_eq_map_of_posSemidef J hJ
      (posSemidef_weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ) hN,
    ker_hamiltonian_translationInvariant_weightedJointMixedEndpointParentInteraction W.A₀ W.A₁
      W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁ γ hN,
    ← range_blockPeriodicMpvMapES_rotatePhysical]; rfl

/-- Injectivity of the lifted periodic block-state map across `[0, 1]` and all `N ≥ 1`. -/
theorem blockPeriodicMpvMapES_enlargedWeightedInterpolation_injective (hJ : Jᴴ * J = 1)
    (γ : unitInterval) {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (blockPeriodicMpvMapES (W.enlargedWeightedInterpolation J γ) N) := by
  have hJN_inj : Function.Injective
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin N ↦ J)) := by
    intro u v huv
    have h1 := congrArg (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin N ↦ J)ᴴ) huv
    have hIso : (Matrix.piKronecker fun _ : Fin N ↦ J)ᴴ *
        (Matrix.piKronecker fun _ : Fin N ↦ J) = 1 := Matrix.IsIsometry.piKronecker fun _ ↦ hJ
    simpa only [← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same,
      hIso, Matrix.toLpLin_one, LinearMap.id_apply] using h1
  intro c₁ c₂ hc
  change blockPeriodicMpvMapES (fun x ↦
      rotatePhysical J (weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ x)) N c₁ =
    blockPeriodicMpvMapES (fun x ↦
      rotatePhysical J (weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ x)) N c₂ at hc
  rw [blockPeriodicMpvMapES_rotatePhysical, blockPeriodicMpvMapES_rotatePhysical] at hc
  exact blockPeriodicMpvMapES_weightedJointMixedEndpointInterpolation_injective W.A₀ W.A₁
    W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁ γ hN (hJN_inj hc)

/-- Constant `s`-fold periodic ground-space degeneracy of the enlarged weighted nonunital completed
parent Hamiltonian across `[0, 1]` and all `N ≥ 2`. -/
theorem finrank_ker_hamiltonian_enlargedWeightedCompletedParent (hJ : Jᴴ * J = 1)
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (W.enlargedWeightedParentInteraction J γ))).hamiltonian)) = s := by
  have : NeZero N := ⟨by omega⟩
  rw [W.ker_hamiltonian_enlargedWeightedCompletedParent J hJ γ hN]
  change Module.finrank ℂ
    (LinearMap.range (blockPeriodicMpvMapES (W.enlargedWeightedInterpolation J γ) N).toLinearMap) =
      s
  rw [LinearMap.finrank_range_of_inj
    (W.blockPeriodicMpvMapES_enlargedWeightedInterpolation_injective J hJ γ (by omega))]
  simp

/-- Continuity of the periodic ground-space orthogonal projection of the enlarged weighted
nonunital completed parent Hamiltonian across `[0, 1]` for every `N ≥ 2`. -/
theorem continuous_ker_hamiltonian_enlargedWeightedCompletedParent_starProjection
    (hJ : Jᴴ * J = 1) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Continuous fun γ : unitInterval ↦
      (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (W.enlargedWeightedParentInteraction J γ))).hamiltonian)).starProjection := by
  have : NeZero N := ⟨by omega⟩
  have hcontA (x : Fin s) :
      Continuous fun γ : unitInterval ↦ W.enlargedWeightedInterpolation J γ x := by
    have hq (q) : Continuous fun γ : unitInterval ↦
        weightedJointMixedEndpointInterpolation W.w W.A₀ W.A₁ γ x q :=
      (continuous_apply q).comp ((continuous_apply x).comp
        ((continuous_weightedJointMixedEndpointInterpolation W.A₀ W.A₁ W.w).comp
          continuous_subtype_val))
    refine continuous_pi fun i ↦ ?_
    simp only [enlargedWeightedInterpolation, rotatePhysical_apply]
    fun_prop
  refine (ContinuousLinearMap.continuous_injectiveRangeProjector
    (fun γ : unitInterval ↦ blockPeriodicMpvMapES (W.enlargedWeightedInterpolation J γ) N)
    (continuous_blockPeriodicMpvMapES_family _ hcontA N)
    (fun γ ↦ W.blockPeriodicMpvMapES_enlargedWeightedInterpolation_injective J hJ γ
      (by omega))).congr fun γ ↦ ?_
  rw [ContinuousLinearMap.injectiveRangeProjector_eq_starProjection,
    W.ker_hamiltonian_enlargedWeightedCompletedParent J hJ γ hN]

/-- **Uniform `[0, 1]` spectral gap (`0 < δ ≤ 1`)** of the enlarged weighted nonunital completed
parent Hamiltonian above ground energy `0` for all ring lengths `N ≥ 2`.
Source: GLM23, Section 5 and Appendix B. -/
theorem exists_uniform_enlargedWeightedCompletedParent_gap (hJ : Jᴴ * J = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N
        ((W.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (W.enlargedWeightedParentInteraction J γ))).hamiltonian 0 δ := by
  obtain ⟨δ, hδ, hGap⟩ := exists_uniform_weightedJointMixedEndpointParentInteraction_gap
    W.A₀ W.A₁ W.hw W.hSpan₀ W.hSpan₁ W.hD₀ W.hD₁
  obtain ⟨x₀, _, _⟩ := W.hM_pos W.unit
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right δ 1, fun γ N hN ↦ ⟨?_, fun μ hμ ↦ ?_⟩⟩
  · have : NeZero N := ⟨by omega⟩
    rw [ManyBody.groundSpace_zero]
    intro hbot
    have hfin := W.finrank_ker_hamiltonian_enlargedWeightedCompletedParent J hJ γ hN
    rw [hbot, finrank_bot] at hfin
    have hx := x₀.isLt
    omega
  · have : NeZero N := ⟨by omega⟩
    rw [W.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ γ.property,
      enlargedWeightedParentInteraction] at hμ
    simpa only [zero_add, Complex.ofReal_zero] using
      isometricInteractionExtension_eigenvalue_gap J hJ
        (posSemidef_weightedJointMixedEndpointParentInteraction W.w W.A₀ W.A₁ γ) hN
        (hGap γ N hN) μ hμ

end GeneralIsometricLift

/-! ### Canonical enlargement 1: zero-padded spectator physical space -/

/-- Lift `W.weakHopfRepresentation` along `commonFixedPointInclusion` onto the zero-padded
weighted multi-block physical space `ℂ^{(d_joint + e₀) + e₁}`. -/
def paddedNonunitalWeakHopfRep (e₀ e₁ : ℕ) :
    NonunitalWeakHopfRepresentation (PreBialgebraDual W.boundaryStar)
      ((jointMixedPhysicalDim d₀ d₁ D₀ D₁ + e₀) + e₁)
      ((∑ a, W.χ₀ a) + (∑ a, W.χ₁ a)) :=
  W.enlargedNonunitalWeakHopfRep
    (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
    (commonFixedPointInclusion_isometry (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)

/-- Its operator tensor equals `changePhysicalBasis (commonFixedPointInclusion _ e₀ e₁)` of the
diagonally weighted block-sum `jointMixedMPO` verbatim. -/
theorem paddedNonunitalWeakHopfRep_tensor (e₀ e₁ : ℕ) :
    (W.paddedNonunitalWeakHopfRep e₀ e₁).tensor =
      changePhysicalBasis
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
        (fun pq ↦
          jointWeightScale (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) W.w pq.1 pq.2 •
            jointMixedMPO (MPOTensor.blockSum W.O₀) (MPOTensor.blockSum W.O₁)
              (jointBlockSumAnalysis W.VA₀) (jointBlockSumAnalysis W.VA₁)
              (jointBlockSumSynthesis W.WA₀) (jointBlockSumSynthesis W.WA₁) pq) :=
  W.enlargedNonunitalWeakHopfRep_tensor _ _

/-- Whenever either spectator summand is nonempty (`0 < e₀ ∨ 0 < e₁`), no unital
`WeakHopfRepresentation` can realize `(W.paddedNonunitalWeakHopfRep e₀ e₁).tensor`. -/
theorem paddedNonunitalWeakHopfRep_tensor_ne_unital
    {H' : Type*} [Ring H'] [Algebra ℂ H'] [Coalgebra ℂ H'] [StarRing H'] [StarModule ℂ H']
    (e₀ e₁ : ℕ) (he : 0 < e₀ ∨ 0 < e₁)
    (U : WeakHopfRepresentation H' ((jointMixedPhysicalDim d₀ d₁ D₀ D₁ + e₀) + e₁)
      ((∑ a, W.χ₀ a) + (∑ a, W.χ₁ a))) :
    (W.paddedNonunitalWeakHopfRep e₀ e₁).tensor ≠ U.tensor :=
  W.enlargedNonunitalWeakHopfRep_tensor_ne_unital_of_lt _
    (commonFixedPointInclusion_isometry ..) (by omega) U

/-- Verbatim `[0, 1]` completed parent recovery on the zero-padded spectator space. -/
theorem paddedNonunitalWeakHopfRep_completedParent_eq (e₀ e₁ : ℕ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (W.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
        (W.enlargedWeightedParentInteraction
          (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) γ) =
      W.enlargedWeightedParentInteraction
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) γ :=
  W.enlargedNonunitalWeakHopfRep_completedParent_eq _ _ hγ

/-- Verbatim lifted unweighted endpoint parent recovery at `γ = 0` on the zero-padded space. -/
theorem paddedNonunitalWeakHopfRep_completedParent_zero (e₀ e₁ : ℕ) :
    (W.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
        (W.enlargedWeightedParentInteraction
          (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) 0) =
      isometricInteractionExtension
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
        (jointMixedEndpointParentInteraction W.A₀ W.A₁ 0) :=
  W.enlargedNonunitalWeakHopfRep_completedParent_zero _ _

/-- Verbatim lifted unweighted endpoint parent recovery at `γ = 1` on the zero-padded space. -/
theorem paddedNonunitalWeakHopfRep_completedParent_one (e₀ e₁ : ℕ) :
    (W.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
        (W.enlargedWeightedParentInteraction
          (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) 1) =
      isometricInteractionExtension
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
        (jointMixedEndpointParentInteraction W.A₀ W.A₁ 1) :=
  W.enlargedNonunitalWeakHopfRep_completedParent_one _ _

/-- Periodic commutation on the zero-padded spectator space with the total weak-Hopf MPO. -/
theorem hamiltonian_paddedWeightedCompletedParent_commute_total (e₀ e₁ : ℕ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N
        ((W.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
          (W.enlargedWeightedParentInteraction
            (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
            γ))).hamiltonian
      (mpo (W.paddedNonunitalWeakHopfRep e₀ e₁).tensor N) :=
  W.hamiltonian_enlargedWeightedCompletedParent_commute_total _ _ hγ hN

/-- Periodic commutation on the zero-padded spectator space with every individual weighted
label `a`. -/
theorem hamiltonian_paddedWeightedCompletedParent_commute_label (e₀ e₁ : ℕ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) (a : Fin r) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N
        ((W.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
          (W.enlargedWeightedParentInteraction
            (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
            γ))).hamiltonian
      (mpo (W.enlargedWeightedMPO
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) a) N) :=
  W.hamiltonian_enlargedWeightedCompletedParent_commute_label _ _ hγ hN a

/-- Exact periodic ground space on the zero-padded spectator space across `[0, 1]` and `N ≥ 2`. -/
theorem ker_hamiltonian_paddedWeightedCompletedParent (e₀ e₁ : ℕ) (γ : unitInterval)
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((W.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
          (W.enlargedWeightedParentInteraction
            (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
            γ))).hamiltonian) =
      (blockPeriodicMpvMapES (W.enlargedWeightedInterpolation
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) γ) N).range :=
  W.ker_hamiltonian_enlargedWeightedCompletedParent _ _ γ hN

/-- Uniform `[0, 1]` spectral gap (`0 < δ ≤ 1`) on the zero-padded spectator space. -/
theorem exists_uniform_paddedWeightedCompletedParent_gap (e₀ e₁ : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N
        ((W.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
          (W.enlargedWeightedParentInteraction
            (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
            γ))).hamiltonian 0 δ :=
  W.exists_uniform_enlargedWeightedCompletedParent_gap _ _

end WeightedJointMixedFusionData

/-! ### Concrete unequal-bond `Rep(S₃)` regular-module enlarged instantiation -/

universe u

section RepS3EnlargedInstantiation

variable {d_enl : ℕ}

/-- **Exact enlarged completed weak-Hopf parent recovery and unweighted endpoint agreement on the
`Rep(S₃)` regular module** (`D = (1, 2, 1)`, `w = (1, 2, 1)`) along any physical isometry `J`.
Source: GLM23, Section 5 and Appendix B. -/
theorem repS3Regular_enlargedCompletedParent_eq_and_endpoints
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim 6 6 repS3Dim repS3Dim)) ℂ)
    (hJ : Jᴴ * J = 1) :
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ) =
        repS3RegularWeightedData.enlargedWeightedParentInteraction J γ) ∧
    (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (repS3RegularWeightedData.enlargedWeightedParentInteraction J 0) =
      isometricInteractionExtension J
        (jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 0) ∧
    (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (repS3RegularWeightedData.enlargedWeightedParentInteraction J 1) =
      isometricInteractionExtension J
        (jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 1) ∧
    Continuous (fun γ : ℝ ↦
      (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ)) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ)).PosSemidef) :=
  ⟨fun _ hγ ↦ repS3RegularWeightedData.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ hγ,
   repS3RegularWeightedData.enlargedNonunitalWeakHopfRep_completedParent_zero J hJ,
   repS3RegularWeightedData.enlargedNonunitalWeakHopfRep_completedParent_one J hJ,
   repS3RegularWeightedData.continuous_enlargedWeightedCompletedParent J hJ,
   fun _ hγ ↦ repS3RegularWeightedData.enlargedWeightedCompletedParent_posSemidef J hJ hγ⟩

/-- **Enlarged symmetry commutation, exact 3-dimensional periodic ground space, and ground
projection continuity on the `Rep(S₃)` regular module** across `[0, 1]` and `N ≥ 2`. -/
theorem repS3Regular_enlargedCompletedParent_commute_and_groundSpace
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim 6 6 repS3Dim repS3Dim)) ℂ)
    (hJ : Jᴴ * J = 1) (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ))).hamiltonian
      (mpo (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).tensor N) ∧
    (∀ a : Fin 3, Commute (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ))).hamiltonian
      (mpo (repS3RegularWeightedData.enlargedWeightedMPO J a) N)) ∧
    LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ))).hamiltonian) =
      (blockPeriodicMpvMapES
        (repS3RegularWeightedData.enlargedWeightedInterpolation J γ) N).range ∧
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ))).hamiltonian)) = 3 ∧
    Continuous (fun t : unitInterval ↦
      (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedWeightedParentInteraction J t))).hamiltonian)
        ).starProjection) := by
  have : NeZero N := ⟨by omega⟩
  let W := repS3RegularWeightedData
  exact ⟨W.hamiltonian_enlargedWeightedCompletedParent_commute_total J hJ γ.property hN,
    fun a ↦ W.hamiltonian_enlargedWeightedCompletedParent_commute_label J hJ γ.property hN a,
    W.ker_hamiltonian_enlargedWeightedCompletedParent J hJ γ hN,
    W.finrank_ker_hamiltonian_enlargedWeightedCompletedParent J hJ γ hN,
    W.continuous_ker_hamiltonian_enlargedWeightedCompletedParent_starProjection J hJ hN⟩

/-- **Enlarged unequal-bond `Rep(S₃)` regular-module uniform gap, BNS axioms, and strict
enlargement nonunital obstruction:** combines all 15 Böhm--Nill--Szlachányi C\*-weak-Hopf axioms,
nonexistence of any unweighted realization on `repS3RegularFusionBase`, a uniform `[0, 1]` periodic
gap `0 < δ ≤ 1` for all `N ≥ 2`, and impossibility of any unital `WeakHopfRepresentation` realizing
the lifted operator tensor whenever `J * Jᴴ ≠ 1`. -/
theorem repS3Regular_enlargedCompletedParent_uniform_gap_and_obstruction
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim 6 6 repS3Dim repS3Dim)) ℂ)
    (hJ : Jᴴ * J = 1) :
    IsBNSWeakHopfData repS3RegularWeightedData.boundaryStar
      repS3RegularWeightedData.weakHopfRepresentation.pullThrough
      repS3RegularWeightedData.weakHopfRepresentation.integral ∧
    (¬ ∃ D : JointMixedFusionData 3 3 6 6 repS3Dim repS3Dim,
      D.toJointMixedFusionBase = repS3RegularFusionBase) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N
        ((repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ))).hamiltonian 0 δ) ∧
    (J * Jᴴ ≠ 1 → ∀ {H' : Type u} [Ring H'] [Algebra ℂ H'] [Coalgebra ℂ H'] [StarRing H']
      [StarModule ℂ H']
      (U : WeakHopfRepresentation H' d_enl
        ((∑ a, repS3RegularWeightedData.χ₀ a) + (∑ a, repS3RegularWeightedData.χ₁ a))),
      (repS3RegularWeightedData.enlargedNonunitalWeakHopfRep J hJ).tensor ≠ U.tensor) :=
  ⟨repS3Regular_isBNSWeakHopfData,
   not_exists_jointMixedFusionData_repS3Regular,
   repS3RegularWeightedData.exists_uniform_enlargedWeightedCompletedParent_gap J hJ,
   fun hProj _ _ _ _ _ _ U ↦
     repS3RegularWeightedData.enlargedNonunitalWeakHopfRep_tensor_ne_unital J hJ hProj U⟩

/-- **Zero-padded spectator instantiation on the `Rep(S₃)` regular module:** on
`Fin ((24 + e₀) + e₁)`, recovers the padded weighted parent interaction on `[0, 1]` and lifted
unweighted endpoints at `γ = 0, 1`, commutes with total and per-label `Rep(S₃)` MPOs, preserves
the exact 3-dimensional periodic ground space, carries a uniform `[0, 1]` spectral gap `0 < δ ≤ 1`,
and obstructs every unital weak-Hopf realization whenever `0 < e₀ ∨ 0 < e₁`. -/
theorem repS3Regular_paddedCompletedParent_summary (e₀ e₁ : ℕ) :
    let J := commonFixedPointInclusion (jointMixedPhysicalDim 6 6 repS3Dim repS3Dim) e₀ e₁
    let Wp := repS3RegularWeightedData.paddedNonunitalWeakHopfRep e₀ e₁
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      Wp.completedParentMatrix 2 (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ) =
        repS3RegularWeightedData.enlargedWeightedParentInteraction J γ) ∧
    Wp.completedParentMatrix 2 (repS3RegularWeightedData.enlargedWeightedParentInteraction J 0) =
      isometricInteractionExtension J
        (jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 0) ∧
    Wp.completedParentMatrix 2 (repS3RegularWeightedData.enlargedWeightedParentInteraction J 1) =
      isometricInteractionExtension J
        (jointMixedEndpointParentInteraction repS3Irrep repS3Irrep 1) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N
          (Wp.completedParentMatrix 2
            (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ))).hamiltonian
        (mpo Wp.tensor N) ∧
      ∀ a : Fin 3, Commute (translationInvariant N
          (Wp.completedParentMatrix 2
            (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ))).hamiltonian
        (mpo (repS3RegularWeightedData.enlargedWeightedMPO J a) N)) ∧
    (∀ (γ : unitInterval) (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
          (Wp.completedParentMatrix 2
            (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ))).hamiltonian) =
        (blockPeriodicMpvMapES
          (repS3RegularWeightedData.enlargedWeightedInterpolation J γ) N).range ∧
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
          (Wp.completedParentMatrix 2
            (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ))).hamiltonian)) =
        3) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N
        (Wp.completedParentMatrix 2
          (repS3RegularWeightedData.enlargedWeightedParentInteraction J γ))).hamiltonian 0 δ) ∧
    (0 < e₀ ∨ 0 < e₁ → ∀ {H' : Type u} [Ring H'] [Algebra ℂ H'] [Coalgebra ℂ H'] [StarRing H']
      [StarModule ℂ H']
      (U : WeakHopfRepresentation H' ((jointMixedPhysicalDim 6 6 repS3Dim repS3Dim + e₀) + e₁)
        ((∑ a, repS3RegularWeightedData.χ₀ a) + (∑ a, repS3RegularWeightedData.χ₁ a))),
      Wp.tensor ≠ U.tensor) :=
  ⟨fun _ hγ ↦ repS3RegularWeightedData.paddedNonunitalWeakHopfRep_completedParent_eq e₀ e₁ hγ,
   repS3RegularWeightedData.paddedNonunitalWeakHopfRep_completedParent_zero e₀ e₁,
   repS3RegularWeightedData.paddedNonunitalWeakHopfRep_completedParent_one e₀ e₁,
   fun _ hγ _ hN ↦
     ⟨repS3RegularWeightedData.hamiltonian_paddedWeightedCompletedParent_commute_total
        e₀ e₁ hγ hN,
      fun a ↦ repS3RegularWeightedData.hamiltonian_paddedWeightedCompletedParent_commute_label
        e₀ e₁ hγ hN a⟩,
   fun γ _ hN ↦
     ⟨repS3RegularWeightedData.ker_hamiltonian_paddedWeightedCompletedParent e₀ e₁ γ hN,
      repS3RegularWeightedData.finrank_ker_hamiltonian_enlargedWeightedCompletedParent
        _ (commonFixedPointInclusion_isometry ..) γ hN⟩,
   repS3RegularWeightedData.exists_uniform_paddedWeightedCompletedParent_gap e₀ e₁,
   fun he _ _ _ _ _ _ U ↦
     repS3RegularWeightedData.paddedNonunitalWeakHopfRep_tensor_ne_unital e₀ e₁ he U⟩

end RepS3EnlargedInstantiation

end MPSTensor.MPOSymmetry
