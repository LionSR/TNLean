/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Operator.Boundary.NonunitalWeakHopfRepresentation
import TNLean.MPS.ParentHamiltonian.ParentInteraction.PhysicalEmbedding
import TNLean.MPS.Symmetry.GappedPath.PhysicalIsometricGapTransport
import TNLean.MPS.Symmetry.MPOSymmetry.MixedPath.Joint.JointMixedWeakHopfRealization

/-!
# Polar-to-original ambient nonunital weak-Hopf realization for multi-block `jointMixedMPO`

Compresses arbitrary-alphabet simultaneously one-site spanning endpoint families `(A₀, A₁)` and
endpoint MPO algebras `(O₀, O₁)` via `JointPolarSupport` into `JointMixedFusionData` on the
minimal support space `JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁`, and
lifts the resulting unital weak-Hopf representation back onto the **full original-alphabet**
multi-block space `JointMixedPhysical d₀ d₁ D₀ D₁` along the block-diagonal polar isometry
`jointPolarEnlargedInclusion A₀ A₁ = F₀ ⊕ 1 ⊕ 1 ⊕ F₁`:

1. **Block-diagonal polar inclusion (`jointPolarEnlargedInclusion`):** is an isometry under
   simultaneous one-site spanning, recovers the ambient `jointMixedEndpointBase A₀ A₁` and
   `jointMixedEndpointInterpolation A₀ A₁ γ` verbatim, extends the polar-compressed parent
   interaction to the ambient `jointMixedEndpointParentInteraction A₀ A₁ γ` verbatim on all of `ℝ`,
   and lifts polar-compressed `jointMixedMPO` to support-projected `jointMixedMPO` verbatim.
2. **Compressed-normality constructor (`JointMixedFusionData.ofJointPolar`):** requires normality
   and pairwise left gauge-phase separation only on `jointPolarSupportMPO A_p (O_p a)` rather than
   on the full ambient alphabets `ℂ^{d₀}, ℂ^{d₁}`.
3. **Ambient nonunital weak-Hopf realization (`polarEnlargedNonunitalWeakHopfRep`):** bypasses the
   unital obstruction (which holds whenever `jointPhysicalDim D₀ < d₀ ∨ jointPhysicalDim D₁ < d₁`),
   recovers the original-alphabet `jointMixedEndpointParentInteraction A₀ A₁ γ` verbatim across
   `[0, 1]`, commutes periodically with the total weak-Hopf MPO, preserves the exact ambient
   periodic ground space of `jointMixedEndpointInterpolation A₀ A₁ γ`, and admits a uniform
   `[0, 1]` spectral gap `0 < δ ≤ 1`.

**Scope restriction (inherited dual-block gauge, compressed normality, and left separation):**
documented in `docs/paper-gaps/glm23_block_injective_mixed_path.tex`.

Source: Garre-Rubio--Lootens--Molnár, `arXiv:2203.12563v3`, Section 5 (`REsubmission.tex`,
lines 1584--1586 and 1695--1777) and Appendix B (lines 2463--2466).
-/

open scoped Matrix BigOperators ComplexOrder
open ManyBody ManyBody.Interaction MPTensor
open MPSTensor (WordTupleSpanTop BlocksNotGaugePhaseEquiv)
open MPOTensor (PreBialgebraDual WeakHopfRepresentation NonunitalWeakHopfRepresentation
  ChainOperator mpoWithBoundary mpo mulTensor actTensor actionLMatrix)
open MPOTensor.PhysicalSectorFactorization (changePhysicalBasis)

noncomputable section

namespace MPSTensor.MPOSymmetry

section PolarLiftHelpers

private theorem polar_starProjection_map_piKronecker_isometry {d m : ℕ}
    (E : Matrix (Fin m) (Fin d) ℂ) (hE : Eᴴ * E = 1) (N : ℕ)
    (S : Submodule ℂ (EuclideanSpace ℂ (Cfg d N))) :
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

private theorem polar_changePhysicalBasis_ne_tensor_of_lt
    {H : Type*} [Ring H] [Algebra ℂ H] [Coalgebra ℂ H] [StarRing H] [StarModule ℂ H]
    {d_act d_enl D : ℕ} (J : Matrix (Fin d_enl) (Fin d_act) ℂ) (hJ : Jᴴ * J = 1)
    (hlt : d_act < d_enl) (T : MPOTensor d_act D) (W : WeakHopfRepresentation H d_enl D) :
    changePhysicalBasis J T ≠ W.tensor := by
  have hProj : J * Jᴴ ≠ 1 := by
    intro hP
    have htr : Matrix.trace (J * Jᴴ) = Matrix.trace (Jᴴ * J) := Matrix.trace_mul_comm J Jᴴ
    rw [hP, hJ] at htr
    have hcard : (d_enl : ℂ) = (d_act : ℂ) := by simpa [Matrix.trace] using htr
    have heq : d_enl = d_act := Nat.cast_injective hcard
    omega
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
    have hmv : ((J * MPOTensor.physicalSlice T β α * Jᴴ) *ᵥ v) p₀ = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hJv, Matrix.mulVec_zero,
        Matrix.mulVec_zero, Pi.zero_apply]
    simpa only [Matrix.mulVec, dotProduct, mul_comm] using hmv
  have hvirt :
      W.virt (∑ q : Fin d_enl, v q • MPOTensor.dualCoefficient W.phys.toLinearMap p₀ q) =
        W.virt 0 := by
    rw [map_sum, map_zero]
    simp_rw [map_smul]
    have hterm : ∀ q : Fin d_enl,
        W.virt (MPOTensor.dualCoefficient W.phys.toLinearMap p₀ q) = W.tensor (p₀, q) :=
      fun _ ↦ rfl
    simp_rw [hterm, ← he]
    exact hsum_zero
  have hcoeff :
      ∑ q : Fin d_enl, v q • MPOTensor.dualCoefficient W.phys.toLinearMap p₀ q = 0 :=
    W.virt_injective hvirt
  let ev : WithConv (H →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f.ofConv (1 : H)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have heval := congrArg ev hcoeff
  rw [map_sum, map_zero] at heval
  simp_rw [map_smul, smul_eq_mul] at heval
  have hev_dc (q : Fin d_enl) :
      ev (MPOTensor.dualCoefficient W.phys.toLinearMap p₀ q) = W.phys 1 p₀ q := rfl
  simp_rw [hev_dc, map_one, Matrix.one_apply, mul_ite, mul_one, mul_zero] at heval
  rw [Finset.sum_eq_single p₀ (fun _ _ h ↦ by simp [Ne.symm h])
    (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at heval
  exact hpq (by simpa [v] using heval)

private theorem polar_mpo_changePhysicalBasis {d m χ : ℕ}
    (E : Matrix (Fin m) (Fin d) ℂ) (T : MPOTensor d χ) (N : ℕ) :
    mpo (changePhysicalBasis E T) N =
      singleKrausMap (Matrix.piKronecker fun _ : Fin N ↦ E) (mpo T N) := by
  simpa only [MPOTensor.mpoWithBoundary_one] using
    (by simp only [MPOTensor.mpoWithBoundary_eq_physCloseN,
      MPOTensor.singleKrausMap_piKronecker_physCloseN] :
      mpoWithBoundary (changePhysicalBasis E T) 1 N =
        singleKrausMap (Matrix.piKronecker fun _ : Fin N ↦ E) (mpoWithBoundary T 1 N))

private theorem polar_commute_hamiltonian_isometricInteractionExtension_mpo {d m χ N : ℕ}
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
  rw [polar_mpo_changePhysicalBasis, Commute, SemiconjBy]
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

private theorem polar_blockPeriodicMpvMapES_rotatePhysical {s d m : ℕ} {D : Fin s → ℕ}
    (E : Matrix (Fin m) (Fin d) ℂ) (B : ∀ x : Fin s, MPSTensor d (D x)) (N : ℕ)
    (c : EuclideanSpace ℂ (Fin s)) :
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

private theorem polar_toNonunital_averageMatrix_eq {H : Type*} [Ring H] [Algebra ℂ H]
    [Coalgebra ℂ H] [StarRing H] [StarModule ℂ H] {d' D' : ℕ}
    (W : WeakHopfRepresentation H d' D') (n : ℕ) (P : ChainOperator d' n) :
    W.toNonunital.averageMatrix n P = W.averageMatrix n P := by
  let 𝓡 := Coalgebra.Repr.arbitrary ℂ W.integral
  rw [W.toNonunital.averageMatrix_eq_sum 𝓡, W.averageMatrix_eq_sum 𝓡]; rfl

end PolarLiftHelpers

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
  · simp
  · simp
  · simp
  · simp
  · simp only [star_zero, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Sum.inr.injEq, Sum.inl.injEq, apply_ite star, star_one]
    rw [Finset.sum_eq_single p₀₁ (fun _ _ h ↦ by simp [h]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp
  · simp
  · simp
  · simp
  · simp
  · simp only [star_zero, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
      Sum.inr.injEq, Sum.inl.injEq, apply_ite star, star_one]
    rw [Finset.sum_eq_single p₁₀ (fun _ _ h ↦ by simp [h]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp
  · simp
  · simp
  · simp
  · simp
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

/-- Rotating the polar-compressed interpolation by `jointPolarEnlargedInclusion A₀ A₁` recovers
the ambient interpolation `jointMixedEndpointInterpolation A₀ A₁ γ x` verbatim for all `γ : ℝ`. -/
theorem rotatePhysical_jointPolarEnlargedInclusion_interpolation
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (γ : ℝ) (x : Fin s) :
    rotatePhysical (jointPolarEnlargedInclusion A₀ A₁)
        (jointMixedEndpointInterpolation (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) γ x) =
      jointMixedEndpointInterpolation A₀ A₁ γ x := by
  funext i
  rw [rotatePhysical_apply]
  have hbase := congrFun (rotatePhysical_jointPolarEnlargedInclusion_base A₀ A₁ x) i
  simp only [jointMixedEndpointInterpolation, ← hbase, rotatePhysical_apply, Matrix.sum_mul,
    Matrix.smul_mul]

/-- **Exact ambient parent-interaction recovery on all of `ℝ`:** extending the polar-compressed
extended interaction along `jointPolarEnlargedInclusion A₀ A₁` yields the ambient
`jointMixedEndpointParentInteraction A₀ A₁ γ` verbatim for every `γ : ℝ`. -/
theorem isometricInteractionExtension_jointPolarEnlargedInclusion_parentInteraction
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1) (γ : ℝ) :
    isometricInteractionExtension (jointPolarEnlargedInclusion A₀ A₁)
        (jointMixedEndpointParentInteraction (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) γ) =
      jointMixedEndpointParentInteraction A₀ A₁ γ := by
  let J := jointPolarEnlargedInclusion A₀ A₁
  have hJ : Jᴴ * J = 1 := jointPolarEnlargedInclusion_isometry A₀ A₁ hSpan₀ hSpan₁
  let J2 := Matrix.piKronecker fun _ : Fin 2 ↦ J
  let W : ∀ x : Fin s, Matrix (Fin (D₀ x + D₁ x)) (Fin (D₀ x + D₁ x)) ℂ :=
    fun x ↦ bondInterpolationMatrix (D₀ x) (D₁ x) γ
  have hmap :
      (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁) W 2).toLinearMap =
        (Matrix.toEuclideanLin J2).comp
          (blockInsertedBoundaryMap
            (jointMixedEndpointBase (jointPolarPosTensor A₀) (jointPolarPosTensor A₁))
            W 2).toLinearMap := by
    ext v σ
    change (blockInsertedGroundSpaceMap (jointMixedEndpointBase A₀ A₁) W 2
        (blockBoundaryEquiv v)) σ =
      (J2 *ᵥ blockInsertedGroundSpaceMap
        (jointMixedEndpointBase (jointPolarPosTensor A₀) (jointPolarPosTensor A₁)) W 2
        (blockBoundaryEquiv v)) σ
    simp only [blockInsertedGroundSpaceMap_apply, Finset.sum_apply, insertedGroundSpaceMap_apply,
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← rotatePhysical_jointPolarEnlargedInclusion_base A₀ A₁ x]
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
      (blockInsertedBoundaryMap (jointMixedEndpointBase A₀ A₁) W 2).range =
        (blockInsertedBoundaryMap
          (jointMixedEndpointBase (jointPolarPosTensor A₀) (jointPolarPosTensor A₁)) W 2).range.map
          (Matrix.toEuclideanLin J2) := by
    rw [hmap, LinearMap.range_comp]
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_jointMixedEndpointParentInteraction, hrange,
    isometricInteractionExtension, singleKrausMap_apply,
    show Matrix.toEuclideanLin (1 - J2 * (1 - jointMixedEndpointParentInteraction
      (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) γ) * J2ᴴ) =
      1 - (Matrix.toEuclideanLin J2) ∘ₗ
        (1 - Matrix.toEuclideanLin (jointMixedEndpointParentInteraction
          (jointPolarPosTensor A₀) (jointPolarPosTensor A₁) γ)) ∘ₗ
        (Matrix.toEuclideanLin J2).adjoint by
      simp only [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin,
        map_sub, Matrix.toLpLin_mul_same, Matrix.toLpLin_one, Module.End.one_eq_id,
        LinearMap.comp_assoc],
    toEuclideanLin_jointMixedEndpointParentInteraction,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_sub]
  apply LinearMap.ext
  intro x
  have hproj := congrArg (fun f ↦ f x)
    (polar_starProjection_map_piKronecker_isometry J hJ 2
      (blockInsertedBoundaryMap
        (jointMixedEndpointBase (jointPolarPosTensor A₀) (jointPolarPosTensor A₁)) W 2).range)
  simpa only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, one_apply_eq_self, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', sub_sub_cancel] using congrArg (x - ·) hproj.symm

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
  rw [← (Fintype.equivFin (JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁)
      D₀ D₁)).sum_comp]
  simp_rw [← (Fintype.equivFin (JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁)
      D₀ D₁)).sum_comp, jointPolarEnlargedInclusion_equivFin, jointMixedMPO_equivFin,
    Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type]
  rcases p with i₀ | ⟨y, r', s'⟩ | ⟨y, r', s'⟩ | i₁ <;>
    rcases q with j₀ | ⟨x, k, l⟩ | ⟨x, k, l⟩ | j₁ <;>
    rcases α with α | α <;> rcases β with β | β
  case inl.inl.inl.inl =>
    simp only [jointMixedMPOLetter, mul_zero, star_zero, Finset.sum_const_zero, add_zero]
    have hch := congrFun (congrFun (congrFun
      (MPOTensor.PhysicalSectorFactorization.changePhysicalBasis_changePhysicalBasis
        (jointPolarIsoMatrix A₀) (jointPolarIsoMatrix A₀)ᴴ T₀) (i₀, j₀)) α) β
    simpa only [jointPolarSupportMPO, changePhysicalBasis, MPOTensor.physicalSlice,
      Matrix.mul_apply, Matrix.conjTranspose_apply] using hch
  case inr.inl.inr.inl.inl.inr =>
    simp only [jointMixedMPOLetter, mul_zero, star_zero, Finset.sum_const_zero,
      zero_add, add_zero, apply_ite star, star_one]
    rw [Finset.sum_eq_single ⟨x, k, l⟩ (fun _ _ h ↦ by simp [Ne.symm h])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single ⟨y, r', s'⟩ (fun _ _ h ↦ by simp [Ne.symm h])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp
  case inr.inr.inl.inr.inr.inl.inr.inl =>
    simp only [jointMixedMPOLetter, mul_zero, star_zero, Finset.sum_const_zero,
      zero_add, add_zero, apply_ite star, star_one]
    rw [Finset.sum_eq_single ⟨x, k, l⟩ (fun _ _ h ↦ by simp [Ne.symm h])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single ⟨y, r', s'⟩ (fun _ _ h ↦ by simp [Ne.symm h])
      (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp
  case inr.inr.inr.inr.inr.inr.inr.inr =>
    simp only [jointMixedMPOLetter, mul_zero, star_zero, Finset.sum_const_zero, zero_add]
    have hch := congrFun (congrFun (congrFun
      (MPOTensor.PhysicalSectorFactorization.changePhysicalBasis_changePhysicalBasis
        (jointPolarIsoMatrix A₁) (jointPolarIsoMatrix A₁)ᴴ T₁) (i₁, j₁)) α) β
    simpa only [jointPolarSupportMPO, changePhysicalBasis, MPOTensor.physicalSlice,
      Matrix.mul_apply, Matrix.conjTranspose_apply] using hch
  all_goals simp [jointMixedMPOLetter]

private theorem jointPolarSupportMPO_unit {d χ : ℕ} {D : Fin s → ℕ}
    (A : ∀ x : Fin s, MPSTensor d (D x)) (hSpan : WordTupleSpanTop A 1)
    {O : MPOTensor d χ} (hO : ∀ i j, O (i, j) = if i = j then 1 else 0)
    (i j : Fin (jointPhysicalDim D)) :
    jointPolarSupportMPO A O (i, j) = if i = j then 1 else 0 := by
  have hIso := isIsometry_jointPolarIsoMatrix_of_wordTupleSpanTop A hSpan
  ext α β
  simp only [jointPolarSupportMPO, changePhysicalBasis, MPOTensor.physicalSlice,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.conjTranspose_conjTranspose]
  have hslice (k l : Fin d) :
      O (k, l) α β = (if k = l then 1 else 0) * (if α = β then 1 else 0) := by
    rw [hO k l]; by_cases h : k = l <;> simp [h, Matrix.one_apply]
  simp_rw [hslice]
  have hinner (k : Fin d) :
      ∑ l : Fin d, star (jointPolarIsoMatrix A l i) *
        ((if l = k then (1 : ℂ) else 0) * (if α = β then 1 else 0)) =
      star (jointPolarIsoMatrix A k i) * (if α = β then 1 else 0) := by
    rw [Finset.sum_eq_single k (fun _ _ h ↦ by simp [h]) (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
    simp
  simp_rw [hinner]
  have hmul : ∑ k : Fin d, star (jointPolarIsoMatrix A k i) * (if α = β then 1 else 0) *
      jointPolarIsoMatrix A k j =
      ((jointPolarIsoMatrix A)ᴴ * jointPolarIsoMatrix A) i j * (if α = β then 1 else 0) := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.conjTranspose_apply]; ring
  rw [hmul, hIso, Matrix.one_apply]
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

private theorem jointPolarSupportMPO_blockSum {r d : ℕ} {χ : Fin r → ℕ} {D : Fin s → ℕ}
    (A : ∀ x : Fin s, MPSTensor d (D x)) (O : ∀ a : Fin r, MPOTensor d (χ a)) :
    jointPolarSupportMPO A (MPOTensor.blockSum O) =
      MPOTensor.blockSum (fun a ↦ jointPolarSupportMPO A (O a)) := by
  funext ⟨i, j⟩; ext u v
  obtain ⟨⟨a, α⟩, rfl⟩ := finSigmaFinEquiv.surjective u
  obtain ⟨⟨b, β⟩, rfl⟩ := finSigmaFinEquiv.surjective v
  simp only [jointPolarSupportMPO, changePhysicalBasis, MPOTensor.physicalSlice,
    MPOTensor.blockSum, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- **Joint polar compression of arbitrary-alphabet fusion data into `JointMixedFusionData`.**
Compresses arbitrary-alphabet endpoint families `(A₀, A₁)` and operators `(O₀, O₁)` onto
`JointMixedPhysical (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁`, requiring normality and
left gauge-phase separation only on the polar-compressed endpoint operators `jointPolarSupportMPO`.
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
    (dualGauge : ∀ a, DualBlockEndpointGaugeData (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a)) (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))) :
    JointMixedFusionData r s (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁ where
  A₀ := jointPolarPosTensor A₀
  A₁ := jointPolarPosTensor A₁
  hSpan₀ := wordTupleSpanTop_jointPolarPosTensor A₀ hSpan₀
  hSpan₁ := wordTupleSpanTop_jointPolarPosTensor A₁ hSpan₁
  hD₀ := hD₀
  hD₁ := hD₁
  χ₀ := χ₀
  χ₁ := χ₁
  hDim₀ := hDim₀
  O₀ := fun a ↦ jointPolarSupportMPO A₀ (O₀ a)
  O₁ := fun a ↦ jointPolarSupportMPO A₁ (O₁ a)
  hNorm₀ := hNormPol₀
  hNorm₁ := hNormPol₁
  N := N
  M := M
  hM_pos := hM_pos
  VF₀ := VF₀
  WF₀ := WF₀
  VF₁ := VF₁
  WF₁ := WF₁
  VA₀ := VA₀
  WA₀ := WA₀
  VA₁ := VA₁
  WA₁ := WA₁
  hF₀ := fun a b ↦
    IsBiorthogonalDecomposition.mulTensor_jointPolarSupportMPO hSpan₀ (hF₀ a b) (hA₀ b)
  hF₁ := fun a b ↦
    IsBiorthogonalDecomposition.mulTensor_jointPolarSupportMPO hSpan₁ (hF₁ a b) (hA₁ b)
  hA₀ := fun a x ↦ isBiorthogonalDecomposition_actTensor_jointPolarSupportMPO hSpan₀ (hA₀ a) x
  hA₁ := fun a x ↦ isBiorthogonalDecomposition_actTensor_jointPolarSupportMPO hSpan₁ (hA₁ a) x
  hL := hL
  dual := dual
  unit := unit
  hχ₀_unit := hχ₀_unit
  hχ₁_unit := hχ₁_unit
  hO₀_unit := jointPolarSupportMPO_unit A₀ hSpan₀ hO₀_unit
  hO₁_unit := jointPolarSupportMPO_unit A₁ hSpan₁ hO₁_unit
  hM_unit := hM_unit
  hVA₀_unit := hVA₀_unit
  hWA₀_unit := hWA₀_unit
  hVA₁_unit := hVA₁_unit
  hWA₁_unit := hWA₁_unit
  hDistinct₀ := hDistinctPol₀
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
  D.weakHopfRepresentation.isometricLift (jointPolarEnlargedInclusion A₀ A₁)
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
        (by simpa only [Matrix.toLin'_apply] using huv))
    simpa [Module.finrank_pi_fintype, Fintype.card_fin] using hcard
  have hle₁ : jointPhysicalDim D₁ ≤ d₁ := by
    have hcard := LinearMap.finrank_le_finrank_of_injective
      (f := Matrix.toLin' (jointPhysicalMatrix A₁))
      (fun u v huv ↦ injective_mulVec_jointPhysicalMatrix_of_wordTupleSpanTop A₁ hSpan₁
        (by simpa only [Matrix.toLin'_apply] using huv))
    simpa [Module.finrank_pi_fintype, Fintype.card_fin] using hcard
  have hdim_lt :
      jointMixedPhysicalDim (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁ <
        jointMixedPhysicalDim d₀ d₁ D₀ D₁ := by
    rw [jointMixedPhysicalDim_eq, jointMixedPhysicalDim_eq]; omega
  rw [JointMixedFusionData.polarEnlargedNonunitalWeakHopfRep,
    D.weakHopfRepresentation.isometricLift_tensor]
  exact polar_changePhysicalBasis_ne_tensor_of_lt _
    (jointPolarEnlargedInclusion_isometry A₀ A₁ hSpan₀ hSpan₁) hdim_lt
    D.weakHopfRepresentation.tensor W

/-- **Ambient polar-lifted completed parent recovery, total and per-label commutation, exact
ground space, and uniform gap** directly on the full original-alphabet space
`JointMixedPhysical d₀ d₁ D₀ D₁`, recovering `jointMixedEndpointParentInteraction A₀ A₁ γ` and
`jointMixedEndpointInterpolation A₀ A₁ γ` **verbatim** across `[0, 1]` and all `N ≥ 2`. -/
theorem JointMixedFusionData.polarEnlargedNonunitalWeakHopfRep_summary {r : ℕ}
    (A₀ : ∀ x : Fin s, MPSTensor d₀ (D₀ x)) (A₁ : ∀ x : Fin s, MPSTensor d₁ (D₁ x))
    (hSpan₀ : WordTupleSpanTop A₀ 1) (hSpan₁ : WordTupleSpanTop A₁ 1)
    (D : JointMixedFusionData r s (jointPhysicalDim D₀) (jointPhysicalDim D₁) D₀ D₁)
    (hA₀ : D.A₀ = jointPolarPosTensor A₀) (hA₁ : D.A₁ = jointPolarPosTensor A₁) :
    let W := D.polarEnlargedNonunitalWeakHopfRep A₀ A₁ hSpan₀ hSpan₁
    (∀ γ ∈ Set.Icc (0 : ℝ) 1,
      W.completedParentMatrix 2 (jointMixedEndpointParentInteraction A₀ A₁ γ) =
        jointMixedEndpointParentInteraction A₀ A₁ γ) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N
          (W.completedParentMatrix 2 (jointMixedEndpointParentInteraction A₀ A₁ γ))).hamiltonian
        (mpo W.tensor N)) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, ∀ (a : Fin r) (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      Commute (translationInvariant N
          (W.completedParentMatrix 2 (jointMixedEndpointParentInteraction A₀ A₁ γ))).hamiltonian
        (mpo (changePhysicalBasis (jointPolarEnlargedInclusion A₀ A₁) (D.jointMPO a)) N)) ∧
    (∀ (γ : unitInterval) (N : ℕ) (hN : 2 ≤ N), haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
          (W.completedParentMatrix 2 (jointMixedEndpointParentInteraction A₀ A₁ γ))).hamiltonian) =
        (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N).range) ∧
    (∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (γ : unitInterval) (N : ℕ) (hN : 2 ≤ N),
      haveI : NeZero N := ⟨by omega⟩;
      IsGapped (translationInvariant N
        (W.completedParentMatrix 2 (jointMixedEndpointParentInteraction A₀ A₁ γ))).hamiltonian
        0 δ) := by
  dsimp only [JointMixedFusionData.polarEnlargedNonunitalWeakHopfRep]
  let J := jointPolarEnlargedInclusion A₀ A₁
  have hJ := jointPolarEnlargedInclusion_isometry A₀ A₁ hSpan₀ hSpan₁
  have hParent (γ : ℝ) :
      isometricInteractionExtension J (jointMixedEndpointParentInteraction D.A₀ D.A₁ γ) =
        jointMixedEndpointParentInteraction A₀ A₁ γ := by
    rw [hA₀, hA₁]
    exact isometricInteractionExtension_jointPolarEnlargedInclusion_parentInteraction
      A₀ A₁ hSpan₀ hSpan₁ γ
  have hInterp (γ : ℝ) :
      (fun x ↦ rotatePhysical J (jointMixedEndpointInterpolation D.A₀ D.A₁ γ x)) =
        jointMixedEndpointInterpolation A₀ A₁ γ := by
    funext x
    rw [hA₀, hA₁]
    exact rotatePhysical_jointPolarEnlargedInclusion_interpolation A₀ A₁ γ x
  have hAvg (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
      D.weakHopfRepresentation.toNonunital.averageMatrix 2
          (1 - jointMixedEndpointParentInteraction D.A₀ D.A₁ γ) =
        1 - jointMixedEndpointParentInteraction D.A₀ D.A₁ γ := by
    set A := D.weakHopfRepresentation.averageMatrix 2
      (jointMixedEndpointParentInteraction D.A₀ D.A₁ γ)
    set Q := D.weakHopfRepresentation.rep 2 1
    set H := jointMixedEndpointParentInteraction D.A₀ D.A₁ γ
    have h : A + (1 - Q) = H := D.completedParent_eq hγ
    rw [D.weakHopfRepresentation.toNonunital.averageMatrix_sub,
      D.weakHopfRepresentation.toNonunital.averageMatrix_one two_pos,
      polar_toNonunital_averageMatrix_eq, WeakHopfRepresentation.toNonunital_rep]
    change Q - A = 1 - H
    rw [← h]; abel
  have hComp (γ : ℝ) (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
      (D.weakHopfRepresentation.isometricLift J hJ).completedParentMatrix 2
          (jointMixedEndpointParentInteraction A₀ A₁ γ) =
        jointMixedEndpointParentInteraction A₀ A₁ γ := by
    rw [← hParent γ]
    exact D.weakHopfRepresentation.isometricLift_completedParentMatrix_eq_self J hJ two_pos
      (hAvg γ hγ)
  have hKer (γ : unitInterval) (N : ℕ) (hN : 2 ≤ N) :
      haveI : NeZero N := ⟨by omega⟩;
      LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
          ((D.weakHopfRepresentation.isometricLift J hJ).completedParentMatrix 2
            (jointMixedEndpointParentInteraction A₀ A₁ γ))).hamiltonian) =
        (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N).range := by
    have : NeZero N := ⟨by omega⟩
    rw [hComp γ γ.property, ← hParent γ,
      isometricInteractionExtension_ker_eq_map_of_posSemidef J hJ
        (posSemidef_jointMixedEndpointParentInteraction D.A₀ D.A₁ γ) hN,
      ker_hamiltonian_translationInvariant_jointMixedEndpointParentInteraction D.A₀ D.A₁
        D.hSpan₀ D.hSpan₁ D.hD₀ D.hD₁ γ hN, ← hInterp γ]
    have hcomp :
        (blockPeriodicMpvMapES
            (fun x ↦ rotatePhysical J (jointMixedEndpointInterpolation D.A₀ D.A₁ γ x))
            N).toLinearMap =
          (Matrix.toEuclideanLin (Matrix.piKronecker fun _ : Fin N ↦ J)).comp
            (blockPeriodicMpvMapES (jointMixedEndpointInterpolation D.A₀ D.A₁ γ) N).toLinearMap :=
      LinearMap.ext fun c ↦ polar_blockPeriodicMpvMapES_rotatePhysical J _ N c
    change (LinearMap.range (blockPeriodicMpvMapES _ N).toLinearMap).map _ =
      LinearMap.range (blockPeriodicMpvMapES _ N).toLinearMap
    rw [hcomp, LinearMap.range_comp]
  refine ⟨hComp, fun γ hγ N hN ↦ ?_, fun γ hγ a N hN ↦ ?_, hKer, ?_⟩
  · have : NeZero N := ⟨by omega⟩
    rw [hComp γ hγ, ← hParent γ, D.weakHopfRepresentation.isometricLift_tensor J hJ]
    exact polar_commute_hamiltonian_isometricInteractionExtension_mpo J hJ
      (posSemidef_jointMixedEndpointParentInteraction D.A₀ D.A₁ γ) _ hN
      (by simpa only [D.completedParent_eq hγ] using
        D.hamiltonian_completedParent_commute_total hγ hN)
  · have : NeZero N := ⟨by omega⟩
    rw [hComp γ hγ, ← hParent γ]
    exact polar_commute_hamiltonian_isometricInteractionExtension_mpo J hJ
      (posSemidef_jointMixedEndpointParentInteraction D.A₀ D.A₁ γ) _ hN
      (by simpa only [D.completedParent_eq hγ] using
        D.hamiltonian_completedParent_commute_label hγ hN a)
  · obtain ⟨δ, hδ, hGap⟩ := exists_uniform_jointMixedEndpointParentInteraction_gap
      D.A₀ D.A₁ D.hSpan₀ D.hSpan₁ D.hD₀ D.hD₁
    obtain ⟨x₀, _, _⟩ := D.hM_pos D.unit
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right δ 1, fun γ N hN ↦ ⟨?_, fun μ hμ ↦ ?_⟩⟩
    · have : NeZero N := ⟨by omega⟩
      rw [ManyBody.groundSpace_zero]
      intro hbot
      have hfin : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin (translationInvariant N
          ((D.weakHopfRepresentation.isometricLift J hJ).completedParentMatrix 2
            (jointMixedEndpointParentInteraction A₀ A₁ γ))).hamiltonian)) = s := by
        rw [hKer γ N hN]
        have hinj : Function.Injective
            (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N) :=
          blockPeriodicMpvMapES_jointMixedEndpointInterpolation_injective A₀ A₁ hSpan₀ hSpan₁
            D.hD₀ D.hD₁ γ (by omega)
        change Module.finrank ℂ
          (LinearMap.range
            (blockPeriodicMpvMapES (jointMixedEndpointInterpolation A₀ A₁ γ) N).toLinearMap) = s
        rw [LinearMap.finrank_range_of_inj hinj]; simp
      rw [hbot, finrank_bot] at hfin
      have hx := x₀.isLt
      omega
    · have : NeZero N := ⟨by omega⟩
      rw [hComp γ γ.property, ← hParent γ] at hμ
      simpa only [zero_add, Complex.ofReal_zero] using
        isometricInteractionExtension_eigenvalue_gap J hJ
          (posSemidef_jointMixedEndpointParentInteraction D.A₀ D.A₁ γ) hN (hGap γ N hN) μ hμ

/-- Support-projected `jointMixedMPO` tensor identity for `ofJointPolar` lifted back onto the full
original-alphabet space `JointMixedPhysical d₀ d₁ D₀ D₁`. -/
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
    (dualGauge : ∀ a, DualBlockEndpointGaugeData (O₀ a) (O₀ (dual a)) (O₁ a) (O₁ (dual a))
      (VA₀ a) (VA₀ (dual a)) (VA₁ a) (VA₁ (dual a)) (WA₀ a) (WA₀ (dual a)) (WA₁ a) (WA₁ (dual a))) :
    ((JointMixedFusionData.ofJointPolar A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ χ₀ χ₁ hDim₀ O₀ O₁
      hNormPol₀ hNormPol₁ N M hM_pos VF₀ WF₀ VF₁ WF₁ VA₀ WA₀ VA₁ WA₁ hF₀ hF₁ hA₀ hA₁ hL
      dual unit hχ₀_unit hχ₁_unit hO₀_unit hO₁_unit hM_unit hVA₀_unit hWA₀_unit hVA₁_unit
      hWA₁_unit hDistinctPol₀ dualGauge).polarEnlargedNonunitalWeakHopfRep A₀ A₁
      hSpan₀ hSpan₁).tensor =
      jointMixedMPO
        (changePhysicalBasis (jointPolarIsoMatrix A₀ * (jointPolarIsoMatrix A₀)ᴴ)
          (MPOTensor.blockSum O₀))
        (changePhysicalBasis (jointPolarIsoMatrix A₁ * (jointPolarIsoMatrix A₁)ᴴ)
          (MPOTensor.blockSum O₁))
        (jointBlockSumAnalysis VA₀) (jointBlockSumAnalysis VA₁)
        (jointBlockSumSynthesis WA₀) (jointBlockSumSynthesis WA₁) := by
  let D := JointMixedFusionData.ofJointPolar A₀ A₁ hSpan₀ hSpan₁ hD₀ hD₁ χ₀ χ₁ hDim₀ O₀ O₁
    hNormPol₀ hNormPol₁ N M hM_pos VF₀ WF₀ VF₁ WF₁ VA₀ WA₀ VA₁ WA₁ hF₀ hF₁ hA₀ hA₁ hL
    dual unit hχ₀_unit hχ₁_unit hO₀_unit hO₁_unit hM_unit hVA₀_unit hWA₀_unit hVA₁_unit
    hWA₁_unit hDistinctPol₀ dualGauge
  rw [JointMixedFusionData.polarEnlargedNonunitalWeakHopfRep,
    D.weakHopfRepresentation.isometricLift_tensor, D.weakHopfRepresentation_tensor]
  change changePhysicalBasis (jointPolarEnlargedInclusion A₀ A₁)
    (jointMixedMPO (MPOTensor.blockSum fun a ↦ jointPolarSupportMPO A₀ (O₀ a))
      (MPOTensor.blockSum fun a ↦ jointPolarSupportMPO A₁ (O₁ a))
      (jointBlockSumAnalysis VA₀) (jointBlockSumAnalysis VA₁)
      (jointBlockSumSynthesis WA₀) (jointBlockSumSynthesis WA₁)) = _
  rw [← jointPolarSupportMPO_blockSum A₀ O₀, ← jointPolarSupportMPO_blockSum A₁ O₁]
  exact changePhysicalBasis_jointPolarEnlargedInclusion_jointMixedMPO A₀ A₁ _ _ _ _ _ _

end JointPolarEnlargedInclusion

end MPSTensor.MPOSymmetry
