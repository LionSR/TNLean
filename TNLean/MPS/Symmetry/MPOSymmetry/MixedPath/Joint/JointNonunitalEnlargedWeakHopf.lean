/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Boundary.NonunitalWeakHopfRepresentation
public import TNLean.Algebra.InstanceShortcuts
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfRealization
public import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointWeightedMixedPathGap
import TNLean.MPS.ParentHamiltonian.ParentInteraction.PhysicalEmbedding
import TNLean.MPS.Symmetry.GappedPath.PhysicalIsometricGapTransport
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointWeightedWeakHopfParent
import TNLean.MPS.Symmetry.SPTClassification.CommonPhysicalFixedPointPath
import QICLean.Analysis.Isometry.IsometricCompression
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalBasisAction
import TNLean.MPS.FundamentalTheorem.Zipper.BoundaryMultiplicity
import TNLean.MPS.Operator.PhysicalSector.SitewisePhysicalMatrix

/-!
# Nonunital enlarged-space weak-Hopf realization for multi-block `jointMixedMPO`

Lifts the unblocked unital weak-Hopf realization of unified `JointMixedFusionData` (arbitrary
positive block weights `w : Fin s → ℝ`, reducing to unweighted `jointMixedMPO` at `w ≡ 1`,
constructed on `JointMixedPhysical d₀ d₁ D₀ D₁` in `JointMixedWeakHopfRealization` and
`JointWeightedWeakHopfParent`) along any physical isometry
`J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ` (`Jᴴ * J = 1`) to a
`NonunitalWeakHopfRepresentation` on the enlarged multi-block physical space `ℂ^{d_enl}`,
paralleling `NonunitalEnlargedWeakHopf` for multi-block `jointMixedMPO` (`s ≥ 1`, `r ≥ 1`):

1. **General isometric unital obstruction (`changePhysicalBasis_ne_tensor_of_proj_ne_one`):**
   whenever `Jᴴ * J = 1` and `J * Jᴴ ≠ 1` (in particular for every strict enlargement
   `d_act < d_enl`), `changePhysicalBasis J T` cannot equal `W.tensor` for any **unital**
   `WeakHopfRepresentation W`, independently of coordinate basis or fusion data.
2. **General isometric lift of `JointMixedFusionData` (`enlargedNonunitalWeakHopfRep`):**
   specializes `WeakHopfRepresentation.isometricLift` along any isometry `J`, giving:
   - exact nonunital unit action `phys 1 = J * Jᴴ`, exact `n`-site represented coproduct
     `rep n x = singleKrausMap J_n (W.rep n x)`, and `rep 2 1` fixing every enlarged two-site
     ground-space vector;
   - exact operator-tensor identification with `changePhysicalBasis J` of the diagonally weighted
     block-sum `jointMixedMPO`, central boundary-selector recovery of every individual lifted label
     `enlargedJointMPO J a`, total periodic MPO sum decomposition, exact block action on
     `enlargedInterpolation J γ`, and exact `IsMPOFusionAlgebra`;
   - verbatim completed parent recovery
     `completedParentMatrix 2 (enlargedParentInteraction J γ) = enlargedParentInteraction J γ`
     (equivalently `1 - averageMatrix 2 (1 - h_enl) = h_enl`) across `[0, 1]` with verbatim lifted
     unweighted endpoint recovery at `γ = 0, 1`, continuity on `ℝ`, positive semidefiniteness,
     periodic commutation with both the total weak-Hopf MPO and every individual label `a : Fin r`,
     exact periodic ground space of constant dimension `s` with continuous ground-space projection,
     and a uniform `[0, 1]` spectral gap `0 < δ ≤ 1`.
3. **Zero-padded spectator enlargement (`paddedNonunitalWeakHopfRep`):** lifts along
   `commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁` onto
   `ℂ^{(d_joint + e₀) + e₁}` (direct multi-block analogue of `NonunitalEnlargedWeakHopf`).
   The polar-to-original ambient enlargement is developed in `JointPolarEnlargedWeakHopf`, and the
   concrete unequal-bond `Rep(S₃)` regular-module instantiation lives in `JointRepS3WeakHopfParent`.

**Scope restriction (inherited dual-block gauge, normality, and left separation):** constructing
the active `JointMixedFusionData` uses positive block weights `w` and `DualBlockEndpointGaugeData w`
(or weighted Frobenius reciprocity / shared left-invertible multiplicity Gram matrices and matching
unit-channel `actionLMatrix` from `JointBlockSliceAdjoint`), endpoint normality, pairwise
left-endpoint gauge-phase separation, and nonvanishing per-label multiplicities
(`docs/paper-gaps/glm23_block_injective_mixed_path.tex`,
`docs/paper-gaps/glm23_mixed_weak_hopf_realization.tex`).

Source: Garre-Rubio--Lootens--Molnár, `arXiv:2203.12563v3`, Section 5 (`REsubmission.tex`,
lines 1584--1777) and Appendix B (lines 2463--2466); Molnár et al., `arXiv:2204.05940v1`.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Topology
open ManyBody ManyBody.Interaction MPTensor
open MPSTensor (WordTupleSpanTop BlocksNotGaugePhaseEquiv)
open MPOTensor (PreBialgebraDual WeakHopfRepresentation NonunitalWeakHopfRepresentation
  ChainOperator mpoWithBoundary mpo mulTensor actTensor actionLMatrix)
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

noncomputable section

/-! ### General isometric unital obstruction -/

namespace MPOTensor.WeakHopfRepresentation

variable {H : Type*} [Ring H] [Algebra ℂ H] [Coalgebra ℂ H]
  [StarRing H] [StarModule ℂ H] {d_act d_enl D : ℕ}

/-- **General isometric obstruction to a unital weak-Hopf realization.**
For any physical isometry `J : Matrix (Fin d_enl) (Fin d_act) ℂ` (`Jᴴ * J = 1`) whose range
projection is strict (`J * Jᴴ ≠ 1`), `changePhysicalBasis J T` cannot equal the operator tensor
of any **unital** `WeakHopfRepresentation`, independently of coordinate basis, fusion data, or
integral properties. Source: `docs/paper-gaps/glm23_block_injective_mixed_path.tex`. -/
theorem changePhysicalBasis_ne_tensor_of_proj_ne_one
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1) (hProj : J * Jᴴ ≠ 1)
    (T : MPOTensor d_act D) (W : WeakHopfRepresentation H d_enl D) :
    changePhysicalBasis J T ≠ W.tensor := by
  intro he
  let P : Matrix (Fin d_enl) (Fin d_enl) ℂ := 1 - J * Jᴴ
  have hPne : P ≠ 0 := sub_ne_zero.mpr (Ne.symm hProj)
  have ⟨p₀, q₀, hpq⟩ : ∃ p₀ q₀, P p₀ q₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hPne (Matrix.ext hall)
  let v : Fin d_enl → ℂ := fun p ↦ P p q₀
  have hJv : Jᴴ *ᵥ v = 0 := by
    ext a
    have hJP : Jᴴ * P = 0 := by
      simp only [P, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hJ, Matrix.one_mul,
        sub_self]
    simpa only [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.zero_apply,
      Pi.zero_apply] using congrFun (congrFun hJP a) q₀
  have hsum_zero : ∑ q : Fin d_enl, v q • changePhysicalBasis J T (p₀, q) = 0 := by
    ext β α
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      changePhysicalBasis]
    have hmv : ((J * physicalSlice T β α * Jᴴ) *ᵥ v) p₀ = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJv, Matrix.mulVec_zero,
        Matrix.mulVec_zero, Pi.zero_apply]
    simpa only [Matrix.mulVec, dotProduct, mul_comm] using hmv
  have hvirt :
      W.virt (∑ q : Fin d_enl, v q • dualCoefficient W.phys p₀ q) = W.virt 0 := by
    rw [map_sum, map_zero]
    simp_rw [map_smul]
    have hterm : ∀ q : Fin d_enl,
        W.virt (dualCoefficient W.phys p₀ q) = W.tensor (p₀, q) := fun _ ↦ rfl
    simp_rw [hterm, ← he]
    exact hsum_zero
  have hcoeff : ∑ q : Fin d_enl, v q • dualCoefficient W.phys p₀ q = 0 :=
    W.virt_injective hvirt
  let ev : WithConv (H →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f.ofConv (1 : H)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heval := congrArg ev hcoeff
  rw [map_sum, map_zero] at heval
  simp_rw [map_smul, smul_eq_mul] at heval
  have hev_dc (q : Fin d_enl) : ev (dualCoefficient W.phys p₀ q) = W.phys 1 p₀ q := rfl
  simp_rw [hev_dc, W.phys_one, Matrix.one_apply, mul_ite, mul_one, mul_zero] at heval
  rw [Finset.sum_eq_single p₀ (fun _ _ h ↦ by simp [Ne.symm h])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at heval
  exact hpq (by simpa [v] using heval)

/-- Any strict dimension increase `d_act < d_enl` along an isometry `J` forces `J * Jᴴ ≠ 1` and
therefore obstructs every unital `WeakHopfRepresentation`. -/
theorem changePhysicalBasis_ne_tensor_of_lt
    (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1) (hlt : d_act < d_enl)
    (T : MPOTensor d_act D) (W : WeakHopfRepresentation H d_enl D) :
    changePhysicalBasis J T ≠ W.tensor := by
  refine changePhysicalBasis_ne_tensor_of_proj_ne_one J hJ (fun hProj ↦ ?_) T W
  have htr : Matrix.trace (J * Jᴴ) = Matrix.trace (Jᴴ * J) := Matrix.trace_mul_comm J Jᴴ
  rw [hProj, hJ] at htr
  have hcard : (d_enl : ℂ) = (d_act : ℂ) := by simpa [Matrix.trace] using htr
  have heq : d_enl = d_act := Nat.cast_injective hcard
  omega

end MPOTensor.WeakHopfRepresentation

namespace MPSTensor.MPOSymmetry

-- `simp` would otherwise search for a nonemptiness instance of every index type it meets.
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

/-! ### Isometric transport helpers for periodic MPOs, commutation, and block ground spaces -/

section IsometricTransportHelpers

variable {d m s χ N : ℕ} {D : Fin s → ℕ}

/-- Changing physical basis of an MPO conjugates its boundary operator by `E^{\otimes N}`. -/
theorem mpoWithBoundary_changePhysicalBasis (E : Matrix (Fin m) (Fin d) ℂ)
    (T : MPOTensor d χ) (X : Matrix (Fin χ) (Fin χ) ℂ) (N : ℕ) :
    mpoWithBoundary (changePhysicalBasis E T) X N =
      singleKrausMap (Matrix.piKronecker fun _ : Fin N ↦ E) (mpoWithBoundary T X N) := by
  simp only [MPOTensor.mpoWithBoundary_eq_physCloseN,
    MPOTensor.singleKrausMap_piKronecker_physCloseN]

/-- Changing physical basis of an MPO conjugates its periodic operator by `E^{\otimes N}`. -/
theorem mpo_changePhysicalBasis (E : Matrix (Fin m) (Fin d) ℂ) (T : MPOTensor d χ) (N : ℕ) :
    mpo (changePhysicalBasis E T) N =
      singleKrausMap (Matrix.piKronecker fun _ : Fin N ↦ E) (mpo T N) := by
  simpa only [MPOTensor.mpoWithBoundary_one] using
    mpoWithBoundary_changePhysicalBasis E T 1 N

/-- Isometric interaction extension preserves periodic commutation with any `E`-lifted MPO. -/
theorem commute_hamiltonian_isometricInteractionExtension_mpo_changePhysicalBasis
    (E : Matrix (Fin m) (Fin d) ℂ) (hE : Eᴴ * E = 1)
    {A : ChainOperator d 2} (hA : A.PosSemidef) (T : MPOTensor d χ) (hN : 2 ≤ N)
    (hcomm : haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N A).hamiltonian (mpo T N)) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N (isometricInteractionExtension E A)).hamiltonian
      (mpo (changePhysicalBasis E T) N) := by
  have : NeZero N := ⟨by omega⟩
  set EN := Matrix.piKronecker fun _ : Fin N ↦ E
  have hHact_herm : (translationInvariant N A).hamiltonian.IsHermitian :=
    (posSemidef_hamiltonian_translationInvariant hA).isHermitian
  have hHenl_herm :
      (translationInvariant N (isometricInteractionExtension E A)).hamiltonian.IsHermitian :=
    (posSemidef_hamiltonian_translationInvariant
      (isometricInteractionExtension_posSemidef E hE hA)).isHermitian
  have hint :
      (translationInvariant N (isometricInteractionExtension E A)).hamiltonian * EN =
        EN * (translationInvariant N A).hamiltonian :=
    hamiltonian_translationInvariant_isometricInteractionExtension_intertwiner
      E hE A hA.isHermitian hN
  have hintAdj : ENᴴ * (translationInvariant N (isometricInteractionExtension E A)).hamiltonian =
      (translationInvariant N A).hamiltonian * ENᴴ := by
    have h := congrArg Matrix.conjTranspose hint
    simpa only [Matrix.conjTranspose_mul, hHenl_herm.eq, hHact_herm.eq] using h
  rw [mpo_changePhysicalBasis, Commute, SemiconjBy]
  simp only [singleKrausMap_apply]
  calc (translationInvariant N (isometricInteractionExtension E A)).hamiltonian *
          (EN * mpo T N * ENᴴ)
      = ((translationInvariant N (isometricInteractionExtension E A)).hamiltonian * EN) *
          mpo T N * ENᴴ := by simp only [Matrix.mul_assoc]
    _ = EN * ((translationInvariant N A).hamiltonian * mpo T N) * ENᴴ := by
          rw [hint]; simp only [Matrix.mul_assoc]
    _ = EN * (mpo T N * (translationInvariant N A).hamiltonian) * ENᴴ := by rw [hcomm.eq]
    _ = EN * mpo T N * ((translationInvariant N A).hamiltonian * ENᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (EN * mpo T N * ENᴴ) *
          (translationInvariant N (isometricInteractionExtension E A)).hamiltonian := by
          rw [← hintAdj]; simp only [Matrix.mul_assoc]

/-- Transport of `blockPeriodicMpvMapES` under a sitewise physical matrix `E`. -/
theorem blockPeriodicMpvMapES_rotatePhysical (E : Matrix (Fin m) (Fin d) ℂ)
    (B : ∀ x : Fin s, MPSTensor d (D x)) (N : ℕ) (c : EuclideanSpace ℂ (Fin s)) :
    blockPeriodicMpvMapES (fun x ↦ rotatePhysical E (B x)) N c =
      Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin N ↦ E)
        (blockPeriodicMpvMapES B N c) := by
  have hsum (F : ∀ x : Fin s, MPSTensor m (D x)) :
      blockPeriodicMpvMapES F N c =
        ∑ x : Fin s, c x • (WithLp.toLp 2 (mpv (N := N) (F x)) : EuclideanSpace ℂ (Cfg m N)) := by
    apply PiLp.ext; intro σ; simp [blockPeriodicMpvMapES_apply]
  have hsumB :
      blockPeriodicMpvMapES B N c =
        ∑ x : Fin s, c x • (WithLp.toLp 2 (mpv (N := N) (B x)) : EuclideanSpace ℂ (Cfg d N)) := by
    apply PiLp.ext; intro σ; simp [blockPeriodicMpvMapES_apply]
  rw [hsum, hsumB, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, toEuclideanLin_piKronecker_mpv_rotatePhysical]

/-- Range transport of `blockPeriodicMpvMapES` under a sitewise physical matrix `E`. -/
theorem range_blockPeriodicMpvMapES_rotatePhysical (E : Matrix (Fin m) (Fin d) ℂ)
    (B : ∀ x : Fin s, MPSTensor d (D x)) (N : ℕ) :
    (blockPeriodicMpvMapES (fun x ↦ rotatePhysical E (B x)) N).range =
      (blockPeriodicMpvMapES B N).range.map
        (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin N ↦ E)) := by
  have hcomp : (blockPeriodicMpvMapES (fun x ↦ rotatePhysical E (B x)) N).toLinearMap =
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin N ↦ E)).comp
        (blockPeriodicMpvMapES B N).toLinearMap :=
    LinearMap.ext (blockPeriodicMpvMapES_rotatePhysical E B N)
  change LinearMap.range (blockPeriodicMpvMapES (fun x ↦ rotatePhysical E (B x)) N).toLinearMap = _
  rw [hcomp, LinearMap.range_comp]

/-- Orthogonal projection onto the isometric image of a subspace under `E^{\otimes N}`. -/
theorem starProjection_map_piKronecker_isometry (E : Matrix (Fin m) (Fin d) ℂ)
    (hE : Eᴴ * E = 1) (N : ℕ) (S : Submodule ℂ (EuclideanSpace ℂ (Cfg d N))) :
    (S.map (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin N ↦ E))).starProjection =
      (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin N ↦ E)).toContinuousLinearMap.comp
        (S.starProjection.comp
          (Matrix.toEuclideanLin
            (Matrix.piKronecker fun _ : Fin N ↦ E)).adjoint.toContinuousLinearMap) := by
  let T := Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin N ↦ E)
  have hT : T.adjoint ∘ₗ T = LinearMap.id := by
    simpa only [T, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_one] using
      congrArg Matrix.toEuclideanLin (show (Matrix.piKronecker fun _ : Fin N ↦ E)ᴴ *
        Matrix.piKronecker (fun _ : Fin N ↦ E) = 1 from Matrix.IsIsometry.piKronecker fun _ ↦ hE)
  have hinner (x y : EuclideanSpace ℂ (Cfg d N)) : inner ℂ (T x) (T y) = inner ℂ x y := by
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hT, LinearMap.id_apply]
  let I := T.isometryOfInner hinner
  have hproj := I.starProjection_map_eq_comp_adjoint S
  apply ContinuousLinearMap.ext
  intro x
  simpa only [T, I, LinearMap.isometryOfInner_toLinearMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, LinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap'] using
    LinearMap.congr_fun hproj x

end IsometricTransportHelpers

/-! ### General isometric lift of `JointMixedFusionData` -/

namespace JointMixedFusionData

variable {r s d₀ d₁ d_enl : ℕ} {D₀ D₁ : Fin s → ℕ}
variable (D : JointMixedFusionData r s d₀ d₁ D₀ D₁)

/-- On `[0, 1]`, the unital weak-Hopf average of `D` fixes the active two-site support projection
`1 - weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ`. -/
theorem active_averageMatrix_support_eq {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    D.weakHopfRepresentation.averageMatrix 2
        (1 - weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ) =
      1 - weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ := by
  set A := D.weakHopfRepresentation.averageMatrix 2
    (weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ)
  set Q := D.weakHopfRepresentation.rep 2 1
  set H := weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ
  have h : A + (1 - Q) = H := D.completedParent_eq hγ
  rw [D.weakHopfRepresentation.averageMatrix_sub,
    D.weakHopfRepresentation.averageMatrix_one two_pos]
  change Q - A = 1 - H
  rw [← h]; abel

/-- **General isometric lift of `JointMixedFusionData` to a `NonunitalWeakHopfRepresentation`** on
an enlarged physical space `ℂ^{d_enl}` along any physical isometry `J` (`Jᴴ * J = 1`).
Source: GLM23, Section 5 and Appendix B; `docs/paper-gaps/glm23_block_injective_mixed_path.tex`. -/
def enlargedNonunitalWeakHopfRep
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ)
    (hJ : Jᴴ * J = 1) :
    NonunitalWeakHopfRepresentation (PreBialgebraDual D.boundaryStar)
      d_enl ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a)) :=
  D.weakHopfRepresentation.isometricLift J hJ

/-- The `J`-lifted individual label MPO on the enlarged physical space `ℂ^{d_enl}`. -/
def enlargedJointMPO
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (a : Fin r) :
    MPOTensor d_enl (D.χ₀ a + D.χ₁ a) :=
  changePhysicalBasis J (D.jointMPO a)

/-- The `J`-lifted weighted interpolating block tensor on `ℂ^{d_enl}`. -/
def enlargedInterpolation
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (γ : ℝ) (x : Fin s) :
    MPSTensor d_enl (D₀ x + D₁ x) :=
  rotatePhysical J (weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ x)

/-- The `J`-extended continuous two-site parent interaction on `ℂ^{d_enl}`. -/
def enlargedParentInteraction
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (γ : ℝ) :
    ChainOperator d_enl 2 :=
  isometricInteractionExtension J (weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ)

/-- On one site, the nonunital unit action of `D.enlargedNonunitalWeakHopfRep J hJ` is the exact
active-subspace orthogonal projection `J * Jᴴ`. -/
@[simp] theorem enlargedNonunitalWeakHopfRep_phys_one
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1) :
    (D.enlargedNonunitalWeakHopfRep J hJ).phys 1 = J * Jᴴ :=
  D.weakHopfRepresentation.isometricLift_phys_one J hJ

/-- On `n` sites, the lifted represented coproduct is `J^{\otimes n}`-conjugation of the active
represented coproduct. -/
theorem enlargedNonunitalWeakHopfRep_rep
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    (n : ℕ) (x : PreBialgebraDual D.boundaryStar) :
    (D.enlargedNonunitalWeakHopfRep J hJ).rep n x =
      singleKrausMap (Matrix.piKronecker fun _ : Fin n ↦ J) (D.weakHopfRepresentation.rep n x) :=
  D.weakHopfRepresentation.isometricLift_rep J hJ n x

/-- The two-site nonunital unit projection `(D.enlargedNonunitalWeakHopfRep J hJ).rep 2 1` fixes
every vector in the two-site ground space of the lifted block-sum interpolation for all `γ : ℝ`. -/
theorem enlargedNonunitalWeakHopfRep_rep_two_one_fixes_groundSpace
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    (γ : ℝ) {v : (Fin 2 → Fin d_enl) → ℂ}
    (hv : v ∈ MPSTensor.groundSpace
      (toTensorFromBlocks (μ := fun _ ↦ 1) (D.enlargedInterpolation J γ)) 2) :
    (D.enlargedNonunitalWeakHopfRep J hJ).rep 2 1 *ᵥ v = v := by
  have hrot : toTensorFromBlocks (μ := fun _ ↦ 1) (D.enlargedInterpolation J γ) =
      rotatePhysical J (toTensorFromBlocks (μ := fun _ ↦ 1)
        (weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ)) := by
    funext i
    simp only [toTensorFromBlocks, rotatePhysical_apply, enlargedInterpolation, one_smul]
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
  rw [D.enlargedNonunitalWeakHopfRep_rep J hJ 2 1]
  change (J2 * D.weakHopfRepresentation.rep 2 1 * J2ᴴ) *ᵥ (J2 *ᵥ u) = J2 *ᵥ u
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hJ2, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, D.weakHopfRepresentation_rep_two_one_fixes_groundSpace γ hu]

/-- The operator tensor of `D.enlargedNonunitalWeakHopfRep J hJ` equals `changePhysicalBasis J`
of the diagonally weighted block-sum `jointMixedMPO` **verbatim**. -/
theorem enlargedNonunitalWeakHopfRep_tensor
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1) :
    (D.enlargedNonunitalWeakHopfRep J hJ).tensor =
      changePhysicalBasis J (fun pq ↦
        jointWeightScale (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) D.w pq.1 pq.2 •
          jointMixedMPO (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
            (jointBlockSumAnalysis D.VA₀) (jointBlockSumAnalysis D.VA₁)
            (jointBlockSumSynthesis D.WA₀) (jointBlockSumSynthesis D.WA₁) pq) := by
  rw [enlargedNonunitalWeakHopfRep, D.weakHopfRepresentation.isometricLift_tensor J hJ,
    D.weakHopfRepresentation_tensor]

/-- Closing `(D.enlargedNonunitalWeakHopfRep J hJ).tensor` with the central boundary selector
`mixedBlockSelector D.χ₀ D.χ₁ a` recovers the periodic operator `mpo (D.enlargedJointMPO J a) N`
for every label `a : Fin r` and every length `N : ℕ`. -/
theorem mpoWithBoundary_enlargedNonunitalWeakHopfRep_selector
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    (a : Fin r) (N : ℕ) :
    mpoWithBoundary (D.enlargedNonunitalWeakHopfRep J hJ).tensor
        (mixedBlockSelector D.χ₀ D.χ₁ a) N =
      mpo (D.enlargedJointMPO J a) N := by
  have hdiag : D.weakHopfRepresentation.tensor =
      fun pq ↦
        Matrix.reindex (mixedBlockSumEquiv D.χ₀ D.χ₁) (mixedBlockSumEquiv D.χ₀ D.χ₁)
          (Matrix.blockDiagonal' fun b ↦ D.jointMPO b pq) := by
    rw [D.weakHopfRepresentation_tensor]
    funext pq
    rw [← reindex_blockDiagonal_jointMixedMPO D.O₀ D.O₁ D.VA₀ D.VA₁ D.WA₀ D.WA₁]
    ext i j
    obtain ⟨⟨b₁, u⟩, rfl⟩ := (mixedBlockSumEquiv D.χ₀ D.χ₁).surjective i
    obtain ⟨⟨b₂, v⟩, rfl⟩ := (mixedBlockSumEquiv D.χ₀ D.χ₁).surjective j
    simp only [Matrix.smul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, smul_eq_mul]
    by_cases hb : b₁ = b₂
    · subst hb; rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]; rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hb, Matrix.blockDiagonal'_apply_ne _ _ _ hb,
        mul_zero]
  rw [enlargedNonunitalWeakHopfRep, D.weakHopfRepresentation.isometricLift_tensor J hJ,
    mpoWithBoundary_changePhysicalBasis, hdiag,
    mpoWithBoundary_mixedBlockSelector D.jointMPO a N, ← mpo_changePhysicalBasis,
    enlargedJointMPO]

/-- At every chain length `N : ℕ`, the periodic operator of `D.enlargedNonunitalWeakHopfRep J hJ`
decomposes as the sum of the lifted per-label periodic operators
`mpo (D.enlargedJointMPO J a) N`. -/
theorem enlargedNonunitalWeakHopfRep_mpo_eq_sum
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    (N : ℕ) :
    mpo (D.enlargedNonunitalWeakHopfRep J hJ).tensor N =
      ∑ a : Fin r, mpo (D.enlargedJointMPO J a) N := by
  have hsumSel : ∑ a : Fin r, mixedBlockSelector D.χ₀ D.χ₁ a = 1 := by
    ext u v
    obtain ⟨⟨a, α⟩, rfl⟩ := (mixedBlockSumEquiv D.χ₀ D.χ₁).surjective u
    obtain ⟨⟨b, β⟩, rfl⟩ := (mixedBlockSumEquiv D.χ₀ D.χ₁).surjective v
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
      (X : Fin r → Matrix (Fin ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a)))
        (Fin ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a))) ℂ),
      mpoWithBoundary (D.enlargedNonunitalWeakHopfRep J hJ).tensor (∑ a ∈ S, X a) N =
        ∑ a ∈ S, mpoWithBoundary (D.enlargedNonunitalWeakHopfRep J hJ).tensor (X a) N := by
    intro S X
    ext σ τ
    simp only [mpoWithBoundary, Matrix.sum_mul, Matrix.trace_sum, Matrix.sum_apply]
  rw [hlin]
  exact Finset.sum_congr rfl fun a _ ↦
    D.mpoWithBoundary_enlargedNonunitalWeakHopfRep_selector J hJ a N

/-- Whenever `J * Jᴴ ≠ 1`, no unital `WeakHopfRepresentation` can have the lifted enlarged
operator tensor `(D.enlargedNonunitalWeakHopfRep J hJ).tensor`. -/
theorem enlargedNonunitalWeakHopfRep_tensor_ne_unital
    {H' : Type*} [Ring H'] [Algebra ℂ H'] [Coalgebra ℂ H'] [StarRing H'] [StarModule ℂ H']
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    (hProj : J * Jᴴ ≠ 1)
    (W : WeakHopfRepresentation H' d_enl ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a))) :
    (D.enlargedNonunitalWeakHopfRep J hJ).tensor ≠ W.tensor := by
  rw [enlargedNonunitalWeakHopfRep, D.weakHopfRepresentation.isometricLift_tensor J hJ]
  exact W.changePhysicalBasis_ne_tensor_of_proj_ne_one J hJ hProj D.weakHopfRepresentation.tensor

/-- Whenever `jointMixedPhysicalDim d₀ d₁ D₀ D₁ < d_enl`, no unital `WeakHopfRepresentation`
can have the lifted enlarged operator tensor `(D.enlargedNonunitalWeakHopfRep J hJ).tensor`. -/
theorem enlargedNonunitalWeakHopfRep_tensor_ne_unital_of_lt
    {H' : Type*} [Ring H'] [Algebra ℂ H'] [Coalgebra ℂ H'] [StarRing H'] [StarModule ℂ H']
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    (hlt : jointMixedPhysicalDim d₀ d₁ D₀ D₁ < d_enl)
    (W : WeakHopfRepresentation H' d_enl ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a))) :
    (D.enlargedNonunitalWeakHopfRep J hJ).tensor ≠ W.tensor := by
  rw [enlargedNonunitalWeakHopfRep, D.weakHopfRepresentation.isometricLift_tensor J hJ]
  exact W.changePhysicalBasis_ne_tensor_of_lt J hJ hlt D.weakHopfRepresentation.tensor

/-- Each lifted label MPO `D.enlargedJointMPO J a` acts on `D.enlargedInterpolation J γ x` by an
exact biorthogonal decomposition for every `γ : ℝ`. -/
theorem enlargedJointMPO_action
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    (a : Fin r) (x : Fin s) (γ : ℝ) :
    IsBiorthogonalDecomposition
      (actTensor (D.enlargedJointMPO J a) (D.enlargedInterpolation J γ x))
      (fun q : (y : Fin s) × Fin (D.M a x y) ↦ D.enlargedInterpolation J γ q.1)
      (fun q ↦ blockMixedMPOAnalysis (D.VA₀ a x q.1 q.2) (D.VA₁ a x q.1 q.2))
      (fun q ↦ blockMixedMPOSynthesis (D.WA₀ a x q.1 q.2) (D.WA₁ a x q.1 q.2)) := by
  have hact := isBiorthogonalDecomposition_weightedJointMixedMPO_action
    D.toJointMixedFusionBase D.hw a x γ
  have hJpull : rotatePhysical Jᴴ (D.enlargedInterpolation J γ x) =
      weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ x := by
    rw [enlargedInterpolation, rotatePhysical_rotatePhysical, hJ, rotatePhysical_one]
  have hact' : IsBiorthogonalDecomposition
      (actTensor (D.jointMPO a) (rotatePhysical Jᴴ (D.enlargedInterpolation J γ x)))
      (fun q : (y : Fin s) × Fin (D.M a x y) ↦
        weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ q.1)
      (fun q ↦ blockMixedMPOAnalysis (D.VA₀ a x q.1 q.2) (D.VA₁ a x q.1 q.2))
      (fun q ↦ blockMixedMPOSynthesis (D.WA₀ a x q.1 q.2) (D.WA₁ a x q.1 q.2)) := by
    rw [hJpull]; exact hact
  exact hact'.actTensor_changePhysicalBasis J (D.jointMPO a) (D.enlargedInterpolation J γ x)

/-- The lifted label MPO family `D.enlargedJointMPO J` satisfies the exact periodic fusion algebra
rules with multiplicities `D.N`. -/
theorem enlargedJointMPO_fusion
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1) :
    MPOTensor.IsMPOFusionAlgebra (D.enlargedJointMPO J) D.N :=
  MPOTensor.isMPOFusionAlgebra_of_biorthogonalDecompositions
    (fun a b c μ ↦ mixedEndpointMPOFusionAnalysis (D.VF₀ a b c μ) (D.VF₁ a b c μ))
    (fun a b c μ ↦ mixedEndpointMPOFusionSynthesis (D.WF₀ a b c μ) (D.WF₁ a b c μ))
    fun a b ↦ by
      unfold enlargedJointMPO
      rw [MPOTensor.mulTensor_changePhysicalBasis J hJ]
      exact (D.jointMPO_fusion a b).changePhysicalBasis J _

/-- On every periodic chain of length `N > 0`, `mpo (D.enlargedJointMPO J a) N` maps each lifted
block state to the multiplicity-weighted sum of lifted block states. -/
theorem enlargedJointMPO_mpo_mulVec
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    (a : Fin r) (x : Fin s) (γ : ℝ) {N : ℕ} (hN : 0 < N) :
    mpo (D.enlargedJointMPO J a) N *ᵥ (mpv (D.enlargedInterpolation J γ x) : Cfg d_enl N → ℂ) =
      ∑ y : Fin s, (D.M a x y : ℂ) • (mpv (D.enlargedInterpolation J γ y) : Cfg d_enl N → ℂ) := by
  rw [MPOTensor.mpo_mulVec_mpv]
  funext σ
  have h := D.enlargedJointMPO_action J hJ a x γ
  have ht := h.trace_mul_evalWord 1 (List.ofFn σ)
    (by rw [Ne, List.ofFn_eq_nil_iff]; omega)
  have hret (y : Fin s) (μ : Fin (D.M a x y)) :
      blockMixedMPOAnalysis (D.VA₀ a x y μ) (D.VA₁ a x y μ) *
        blockMixedMPOSynthesis (D.WA₀ a x y μ) (D.WA₁ a x y μ) = 1 := h.retract ⟨y, μ⟩
  simp only [mpv, coeff, Matrix.mul_one, hret, Matrix.one_mul, Fintype.sum_sigma, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at ht ⊢
  rw [ht]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change ∑ _ : Fin (D.M a x c),
      (Kraus.evalWord (D.enlargedInterpolation J γ c) (List.ofFn σ)).trace = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Exact ambient completed parent recovery on the enlarged multi-block physical space:**
for every `γ ∈ [0, 1]`, the nonunital completed average
`E_nonunital(h_enl) + (1 - Q_2)` recovers `D.enlargedParentInteraction J γ` **verbatim**. -/
theorem enlargedNonunitalWeakHopfRep_completedParent_eq
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (D.enlargedParentInteraction J γ) =
      D.enlargedParentInteraction J γ :=
  D.weakHopfRepresentation.isometricLift_completedParentMatrix_eq_self J hJ two_pos
    (D.active_averageMatrix_support_eq hγ)

/-- Verbatim lifted unweighted endpoint parent recovery at `γ = 0`. -/
theorem enlargedNonunitalWeakHopfRep_completedParent_zero
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1) :
    (D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (D.enlargedParentInteraction J 0) =
      isometricInteractionExtension J (jointMixedEndpointParentInteraction D.A₀ D.A₁ 0) := by
  rw [D.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ ⟨le_rfl, zero_le_one⟩,
    enlargedParentInteraction, weightedJointMixedEndpointParentInteraction_zero D.A₀ D.A₁ D.hw]

/-- Verbatim lifted unweighted endpoint parent recovery at `γ = 1`. -/
theorem enlargedNonunitalWeakHopfRep_completedParent_one
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1) :
    (D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (D.enlargedParentInteraction J 1) =
      isometricInteractionExtension J (jointMixedEndpointParentInteraction D.A₀ D.A₁ 1) := by
  rw [D.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ ⟨zero_le_one, le_rfl⟩,
    enlargedParentInteraction, weightedJointMixedEndpointParentInteraction_one D.A₀ D.A₁ D.hw]

/-- **Ambient complement of the nonunital averaged support projection:** for every `γ ∈ [0, 1]`,
`1 - E_nonunital(1 - h_enl) = h_enl` verbatim on `ℂ^{d_enl}`. -/
theorem enlargedNonunitalWeakHopfRep_one_sub_averageMatrix_support_eq
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    1 - (D.enlargedNonunitalWeakHopfRep J hJ).averageMatrix 2
        (1 - D.enlargedParentInteraction J γ) =
      D.enlargedParentInteraction J γ := by
  rw [← (D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix_one_sub two_pos,
    sub_sub_cancel]
  exact D.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ hγ

/-- Continuity of the enlarged nonunital completed parent interaction on all of `ℝ`. -/
theorem continuous_enlargedCompletedParent
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1) :
    Continuous fun γ : ℝ ↦
      (D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
        (D.enlargedParentInteraction J γ) := by
  have hc_base := continuous_weightedJointMixedEndpointParentInteraction D.A₀ D.A₁
    D.hw D.hSpan₀ D.hSpan₁ D.hD₀ D.hD₁
  have hc_enl : Continuous (D.enlargedParentInteraction J) := by
    unfold enlargedParentInteraction isometricInteractionExtension
    simp only [singleKrausMap_apply]
    exact continuous_const.sub
      ((continuous_const.matrix_mul (continuous_const.sub hc_base)).matrix_mul continuous_const)
  exact (((D.enlargedNonunitalWeakHopfRep J hJ).continuous_averageMatrix 2).comp hc_enl).add
    continuous_const

/-- Positive semidefiniteness of the enlarged nonunital completed parent interaction on `[0, 1]`. -/
theorem enlargedCompletedParent_posSemidef
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ((D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
      (D.enlargedParentInteraction J γ)).PosSemidef := by
  rw [D.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ hγ]
  exact isometricInteractionExtension_posSemidef J hJ
    (posSemidef_weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ)

/-- Periodic commutation of the enlarged nonunital completed parent Hamiltonian with the total
weak-Hopf operator `mpo (D.enlargedNonunitalWeakHopfRep J hJ).tensor N` across `[0, 1]` and
all `N ≥ 2`. -/
theorem hamiltonian_enlargedCompletedParent_commute_total
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N
        ((D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (D.enlargedParentInteraction J γ))).hamiltonian
      (mpo (D.enlargedNonunitalWeakHopfRep J hJ).tensor N) := by
  have : NeZero N := ⟨by omega⟩
  rw [D.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ hγ,
    enlargedNonunitalWeakHopfRep, D.weakHopfRepresentation.isometricLift_tensor J hJ]
  have hcomm := D.hamiltonian_completedParent_commute_total hγ hN
  rw [D.completedParent_eq hγ] at hcomm
  exact commute_hamiltonian_isometricInteractionExtension_mpo_changePhysicalBasis J hJ
    (posSemidef_weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ)
    D.weakHopfRepresentation.tensor hN hcomm

/-- Periodic commutation of the enlarged nonunital completed parent Hamiltonian with every
individual lifted label operator `mpo (D.enlargedJointMPO J a) N` across `[0, 1]` and `N ≥ 2`. -/
theorem hamiltonian_enlargedCompletedParent_commute_label
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) (a : Fin r) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N
        ((D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (D.enlargedParentInteraction J γ))).hamiltonian
      (mpo (D.enlargedJointMPO J a) N) := by
  have : NeZero N := ⟨by omega⟩
  rw [D.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ hγ]
  have hcomm := D.hamiltonian_completedParent_commute_label hγ hN a
  rw [D.completedParent_eq hγ] at hcomm
  exact commute_hamiltonian_isometricInteractionExtension_mpo_changePhysicalBasis J hJ
    (posSemidef_weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ) (D.jointMPO a) hN hcomm

/-- Exact periodic ground space of the enlarged nonunital completed parent Hamiltonian across
`[0, 1]` and all `N ≥ 2`: it equals the span of the `s` lifted periodic block states. -/
theorem ker_hamiltonian_enlargedCompletedParent
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (D.enlargedParentInteraction J γ))).hamiltonian) =
      (blockPeriodicMpvMapES (D.enlargedInterpolation J γ) N).range := by
  have : NeZero N := ⟨by omega⟩
  rw [D.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ γ.property,
    enlargedParentInteraction,
    isometricInteractionExtension_ker_eq_map_of_posSemidef J hJ
      (posSemidef_weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ) hN,
    ker_hamiltonian_translationInvariant_weightedJointMixedEndpointParentInteraction D.A₀ D.A₁
      D.hw D.hSpan₀ D.hSpan₁ D.hD₀ D.hD₁ γ hN,
    ← range_blockPeriodicMpvMapES_rotatePhysical]; rfl

/-- Injectivity of the lifted periodic block-state map across `[0, 1]` and all `N ≥ 1`. -/
theorem blockPeriodicMpvMapES_enlargedInterpolation_injective
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    (γ : unitInterval) {N : ℕ} (hN : 1 ≤ N) :
    Function.Injective (blockPeriodicMpvMapES (D.enlargedInterpolation J γ) N) := by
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
      rotatePhysical J (weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ x)) N c₁ =
    blockPeriodicMpvMapES (fun x ↦
      rotatePhysical J (weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ x)) N c₂ at hc
  rw [blockPeriodicMpvMapES_rotatePhysical, blockPeriodicMpvMapES_rotatePhysical] at hc
  exact blockPeriodicMpvMapES_weightedJointMixedEndpointInterpolation_injective D.A₀ D.A₁
    D.hw D.hSpan₀ D.hSpan₁ D.hD₀ D.hD₁ γ hN (hJN_inj hc)

/-- Constant `s`-fold periodic ground-space degeneracy of the enlarged nonunital completed parent
Hamiltonian across `[0, 1]` and all `N ≥ 2`. -/
theorem finrank_ker_hamiltonian_enlargedCompletedParent
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    (γ : unitInterval) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (D.enlargedParentInteraction J γ))).hamiltonian)) = s := by
  have : NeZero N := ⟨by omega⟩
  rw [D.ker_hamiltonian_enlargedCompletedParent J hJ γ hN]
  change Module.finrank ℂ
    (LinearMap.range (blockPeriodicMpvMapES (D.enlargedInterpolation J γ) N).toLinearMap) = s
  rw [LinearMap.finrank_range_of_inj
    (D.blockPeriodicMpvMapES_enlargedInterpolation_injective J hJ γ (by omega))]
  simp

/-- Continuity of the periodic ground-space orthogonal projection of the enlarged nonunital
completed parent Hamiltonian across `[0, 1]` for every `N ≥ 2`. -/
theorem continuous_ker_hamiltonian_enlargedCompletedParent_starProjection
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1)
    {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Continuous fun γ : unitInterval ↦
      (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (D.enlargedParentInteraction J γ))).hamiltonian)).starProjection := by
  have : NeZero N := ⟨by omega⟩
  have hcontA (x : Fin s) :
      Continuous fun γ : unitInterval ↦ D.enlargedInterpolation J γ x := by
    have hq (q) : Continuous fun γ : unitInterval ↦
        weightedJointMixedEndpointInterpolation D.w D.A₀ D.A₁ γ x q :=
      (continuous_apply q).comp ((continuous_apply x).comp
        ((continuous_weightedJointMixedEndpointInterpolation D.A₀ D.A₁ D.w).comp
          continuous_subtypeVal))
    refine continuous_pi fun i ↦ ?_
    simp only [enlargedInterpolation, rotatePhysical_apply]
    fun_prop
  refine (ContinuousLinearMap.continuous_injectiveRangeProjector
    (fun γ : unitInterval ↦ blockPeriodicMpvMapES (D.enlargedInterpolation J γ) N)
    (continuous_blockPeriodicMpvMapES_family _ hcontA N)
    (fun γ ↦ D.blockPeriodicMpvMapES_enlargedInterpolation_injective J hJ γ
      (by omega))).congr fun γ ↦ ?_
  rw [ContinuousLinearMap.injectiveRangeProjector_eq_starProjection,
    D.ker_hamiltonian_enlargedCompletedParent J hJ γ hN]

/-- **Uniform `[0, 1]` spectral gap (`0 < δ ≤ 1`)** of the enlarged nonunital completed parent
Hamiltonian above ground energy `0` for all ring lengths `N ≥ 2`. -/
theorem exists_uniform_enlargedCompletedParent_gap
    (J : Matrix (Fin d_enl) (Fin (jointMixedPhysicalDim d₀ d₁ D₀ D₁)) ℂ) (hJ : Jᴴ * J = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N
        ((D.enlargedNonunitalWeakHopfRep J hJ).completedParentMatrix 2
          (D.enlargedParentInteraction J γ))).hamiltonian 0 δ := by
  obtain ⟨δ, hδ, hGap⟩ := exists_uniform_weightedJointMixedEndpointParentInteraction_gap
    D.A₀ D.A₁ D.hw D.hSpan₀ D.hSpan₁ D.hD₀ D.hD₁
  obtain ⟨x₀, _, _⟩ := D.hM_pos D.unit
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right δ 1, fun γ N hN ↦ ⟨?_, fun μ hμ ↦ ?_⟩⟩
  · have : NeZero N := ⟨by omega⟩
    rw [ManyBody.groundSpace_zero]
    intro hbot
    have hfin := D.finrank_ker_hamiltonian_enlargedCompletedParent J hJ γ hN
    rw [hbot, finrank_bot] at hfin
    have hx := x₀.isLt
    omega
  · have : NeZero N := ⟨by omega⟩
    rw [D.enlargedNonunitalWeakHopfRep_completedParent_eq J hJ γ.property,
      enlargedParentInteraction] at hμ
    simpa only [zero_add, Complex.ofReal_zero] using
      isometricInteractionExtension_eigenvalue_gap J hJ
        (posSemidef_weightedJointMixedEndpointParentInteraction D.w D.A₀ D.A₁ γ) hN
        (hGap γ N hN) μ hμ

/-! ### Canonical enlargement 1: zero-padded spectator physical space -/

/-- Lift `D.weakHopfRepresentation` along `commonFixedPointInclusion` onto the zero-padded
multi-block physical space `ℂ^{(d_joint + e₀) + e₁}` (direct multi-block analogue of
`MixedActiveMultiplicityFusionData.enlargedNonunitalWeakHopfRep`). -/
def paddedNonunitalWeakHopfRep (e₀ e₁ : ℕ) :
    NonunitalWeakHopfRepresentation (PreBialgebraDual D.boundaryStar)
      ((jointMixedPhysicalDim d₀ d₁ D₀ D₁ + e₀) + e₁)
      ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a)) :=
  D.enlargedNonunitalWeakHopfRep
    (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
    (commonFixedPointInclusion_isometry (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)

/-- Its operator tensor equals `changePhysicalBasis (commonFixedPointInclusion _ e₀ e₁)` of the
diagonally weighted block-sum `jointMixedMPO` verbatim. -/
theorem paddedNonunitalWeakHopfRep_tensor (e₀ e₁ : ℕ) :
    (D.paddedNonunitalWeakHopfRep e₀ e₁).tensor =
      changePhysicalBasis
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
        (fun pq ↦
          jointWeightScale (d₀ := d₀) (d₁ := d₁) (D₀ := D₀) (D₁ := D₁) D.w pq.1 pq.2 •
            jointMixedMPO (MPOTensor.blockSum D.O₀) (MPOTensor.blockSum D.O₁)
              (jointBlockSumAnalysis D.VA₀) (jointBlockSumAnalysis D.VA₁)
              (jointBlockSumSynthesis D.WA₀) (jointBlockSumSynthesis D.WA₁) pq) :=
  D.enlargedNonunitalWeakHopfRep_tensor _ _

/-- Whenever either spectator summand is nonempty (`0 < e₀ ∨ 0 < e₁`), no unital
`WeakHopfRepresentation` can realize `(D.paddedNonunitalWeakHopfRep e₀ e₁).tensor`. -/
theorem paddedNonunitalWeakHopfRep_tensor_ne_unital
    {H' : Type*} [Ring H'] [Algebra ℂ H'] [Coalgebra ℂ H'] [StarRing H'] [StarModule ℂ H']
    (e₀ e₁ : ℕ) (he : 0 < e₀ ∨ 0 < e₁)
    (W : WeakHopfRepresentation H' ((jointMixedPhysicalDim d₀ d₁ D₀ D₁ + e₀) + e₁)
      ((∑ a, D.χ₀ a) + (∑ a, D.χ₁ a))) :
    (D.paddedNonunitalWeakHopfRep e₀ e₁).tensor ≠ W.tensor :=
  D.enlargedNonunitalWeakHopfRep_tensor_ne_unital_of_lt _
    (commonFixedPointInclusion_isometry ..) (by omega) W

/-- Verbatim `[0, 1]` completed parent recovery on the zero-padded spectator space. -/
theorem paddedNonunitalWeakHopfRep_completedParent_eq (e₀ e₁ : ℕ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    (D.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
        (D.enlargedParentInteraction
          (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) γ) =
      D.enlargedParentInteraction
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) γ :=
  D.enlargedNonunitalWeakHopfRep_completedParent_eq _ _ hγ

/-- Verbatim lifted unweighted endpoint parent recovery at `γ = 0` on the zero-padded space. -/
theorem paddedNonunitalWeakHopfRep_completedParent_zero (e₀ e₁ : ℕ) :
    (D.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
        (D.enlargedParentInteraction
          (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) 0) =
      isometricInteractionExtension
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
        (jointMixedEndpointParentInteraction D.A₀ D.A₁ 0) :=
  D.enlargedNonunitalWeakHopfRep_completedParent_zero _ _

/-- Verbatim lifted unweighted endpoint parent recovery at `γ = 1` on the zero-padded space. -/
theorem paddedNonunitalWeakHopfRep_completedParent_one (e₀ e₁ : ℕ) :
    (D.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
        (D.enlargedParentInteraction
          (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) 1) =
      isometricInteractionExtension
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
        (jointMixedEndpointParentInteraction D.A₀ D.A₁ 1) :=
  D.enlargedNonunitalWeakHopfRep_completedParent_one _ _

/-- Periodic commutation on the zero-padded spectator space with the total weak-Hopf MPO. -/
theorem hamiltonian_paddedCompletedParent_commute_total (e₀ e₁ : ℕ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N
        ((D.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
          (D.enlargedParentInteraction
            (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) γ))).hamiltonian
      (mpo (D.paddedNonunitalWeakHopfRep e₀ e₁).tensor N) :=
  D.hamiltonian_enlargedCompletedParent_commute_total _ _ hγ hN

/-- Periodic commutation on the zero-padded spectator space with every individual label `a`. -/
theorem hamiltonian_paddedCompletedParent_commute_label (e₀ e₁ : ℕ)
    {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) (a : Fin r) :
    haveI : NeZero N := ⟨by omega⟩;
    Commute (translationInvariant N
        ((D.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
          (D.enlargedParentInteraction
            (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) γ))).hamiltonian
      (mpo (D.enlargedJointMPO
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) a) N) :=
  D.hamiltonian_enlargedCompletedParent_commute_label _ _ hγ hN a

/-- Exact periodic ground space on the zero-padded spectator space across `[0, 1]` and `N ≥ 2`. -/
theorem ker_hamiltonian_paddedCompletedParent (e₀ e₁ : ℕ) (γ : unitInterval) {N : ℕ}
    (hN : 2 ≤ N) :
    haveI : NeZero N := ⟨by omega⟩;
    LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
        ((D.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
          (D.enlargedParentInteraction
            (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
            γ))).hamiltonian) =
      (blockPeriodicMpvMapES (D.enlargedInterpolation
        (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁) γ) N).range :=
  D.ker_hamiltonian_enlargedCompletedParent _ _ γ hN

/-- Uniform `[0, 1]` spectral gap (`0 < δ ≤ 1`) on the zero-padded spectator space. -/
theorem exists_uniform_paddedCompletedParent_gap (e₀ e₁ : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ γ : unitInterval, ∀ (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N
        ((D.paddedNonunitalWeakHopfRep e₀ e₁).completedParentMatrix 2
          (D.enlargedParentInteraction
            (commonFixedPointInclusion (jointMixedPhysicalDim d₀ d₁ D₀ D₁) e₀ e₁)
            γ))).hamiltonian 0 δ :=
  D.exists_uniform_enlargedCompletedParent_gap _ _

end JointMixedFusionData

end MPSTensor.MPOSymmetry
