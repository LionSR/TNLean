/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.QCA.Automorphism.CompatibleLocalAutomorphism
public import TNLean.QCA.SupportAlgebra.GNVWStackEmbeddings
public import TNLean.QCA.SupportAlgebra.GNVWGroupHomomorphism
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Topology.GDelta.MetrizableSpace
import QICLean.Algebra.Matrix.KroneckerEmbed

/-!
# Tensor-product automorphism and multiplicativity of the GNVW index

Constructs the tensor-product automorphism `tensorAutomorphism` of two finite-propagation
spin-chain automorphisms on a stacked chain and proves multiplicativity of the GNVW index
(GNVW `arXiv:0910.3675v2`, Thm 6, §7.2).
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker Pointwise TensorProduct
open UniformSpace (Completion)
open StarSubalgebra (map_map map_mono map_id mem_map mem_comap)
open StarAlgEquiv (toStarAlgHom_apply apply_symm_apply symm_apply_apply trans_apply)
open StarAlgHom (comp_apply range_eq_map_top)
open CStarMatrix (ofMatrixStarAlgEquiv)

namespace SiteDependentChain

open SpinSystem hiding LocalAlgebra AlgebraicLocalAlgebra QuasiLocalAlgebra
  localObservable quasiLocalObservable matrixToQuasiLocalObservable PropagatesWithin

private lemma starAlgEquiv_continuous {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : Continuous e :=
  (NonUnitalStarAlgHom.isometry e.toStarAlgHom e.injective).continuous

/-- Two commuting embeddings `s₁`, `s₂` of algebras into `A` that intertwine automorphisms, carried
to isomorphic algebras. -/
private lemma exists_commuting_embeddings {A₁ A₂ A C₁ C₂ C : Type*}
    [Semiring A₁] [Algebra ℂ A₁] [StarRing A₁] [StarModule ℂ A₁]
    [Semiring A₂] [Algebra ℂ A₂] [StarRing A₂] [StarModule ℂ A₂]
    [Semiring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [Semiring C₁] [Algebra ℂ C₁] [StarRing C₁] [StarModule ℂ C₁]
    [Semiring C₂] [Algebra ℂ C₂] [StarRing C₂] [StarModule ℂ C₂]
    [Semiring C] [Algebra ℂ C] [StarRing C] [StarModule ℂ C]
    (k₁ : C₁ ≃⋆ₐ[ℂ] A₁) (k₂ : C₂ ≃⋆ₐ[ℂ] A₂) (k : C ≃⋆ₐ[ℂ] A)
    {s₁ : A₁ →⋆ₐ[ℂ] A} {s₂ : A₂ →⋆ₐ[ℂ] A} (hs₁ : Function.Injective s₁)
    (hs₂ : Function.Injective s₂) (hs : ∀ x y, Commute (s₁ x) (s₂ y))
    {ω₁ : A₁ ≃⋆ₐ[ℂ] A₁} {ω₂ : A₂ ≃⋆ₐ[ℂ] A₂} {Ω : A ≃⋆ₐ[ℂ] A}
    (h₁ : ∀ x, Ω (s₁ x) = s₁ (ω₁ x)) (h₂ : ∀ y, Ω (s₂ y) = s₂ (ω₂ y))
    {ι : Type*} {S₁ : ι → StarSubalgebra ℂ C₁} {S₂ : ι → StarSubalgebra ℂ C₂}
    {S : ι → StarSubalgebra ℂ C}
    (hS : ∀ i, (S i).map k.toStarAlgHom =
      ((S₁ i).map k₁.toStarAlgHom).map s₁ ⊔ ((S₂ i).map k₂.toStarAlgHom).map s₂) :
    ∃ (j₁ : C₁ →⋆ₐ[ℂ] C) (j₂ : C₂ →⋆ₐ[ℂ] C), Function.Injective j₁ ∧ Function.Injective j₂ ∧
      (∀ x y, Commute (j₁ x) (j₂ y)) ∧ (∀ i, S i = (S₁ i).map j₁ ⊔ (S₂ i).map j₂) ∧
      (∀ x, k.symm (Ω (k (j₁ x))) = j₁ (k₁.symm (ω₁ (k₁ x)))) ∧
      ∀ y, k.symm (Ω (k (j₂ y))) = j₂ (k₂.symm (ω₂ (k₂ y))) := by
  refine ⟨(k.symm.toStarAlgHom.comp s₁).comp k₁.toStarAlgHom,
    (k.symm.toStarAlgHom.comp s₂).comp k₂.toStarAlgHom,
    (k.symm.injective.comp hs₁).comp k₁.injective, (k.symm.injective.comp hs₂).comp k₂.injective,
    fun x y ↦ (hs (k₁ x) (k₂ y)).map k.symm.toStarAlgHom, fun i ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hk : k.symm.toStarAlgHom.comp k.toStarAlgHom = StarAlgHom.id ℂ C :=
      StarAlgHom.ext k.symm_apply_apply
    rw [← map_map, ← map_map, ← map_map, ← map_map, ← StarSubalgebra.map_sup, ← hS i, map_map, hk,
      StarSubalgebra.map_id]
  · change k.symm (Ω (k (k.symm (s₁ (k₁ x))))) = k.symm (s₁ (k₁ (k₁.symm (ω₁ (k₁ x)))))
    rw [k.apply_symm_apply, k₁.apply_symm_apply, h₁]
  · change k.symm (Ω (k (k.symm (s₂ (k₂ y))))) = k.symm (s₂ (k₂ (k₂.symm (ω₂ (k₂ y)))))
    rw [k.apply_symm_apply, k₂.apply_symm_apply, h₂]

section SiteDependentLaws
open SpinSystem.PropagatesWithin
variable {d : ℤ → ℕ} [∀ y, NeZero (d y)]
  {ω ω₁ ω₂ : QuasiLocalAlgebra d ≃⋆ₐ[ℂ] QuasiLocalAlgebra d}
private lemma gnvwIndex_tensor_of_intertwined {d₁ d₂ d₁₂ : ℤ → ℕ}
    [∀ y, NeZero (d₁ y)] [∀ y, NeZero (d₂ y)] [∀ y, NeZero (d₁₂ y)]
    {η₁ : QuasiLocalAlgebra d₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₁}
    {η₂ : QuasiLocalAlgebra d₂ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₂}
    {η₁₂ : QuasiLocalAlgebra d₁₂ ≃⋆ₐ[ℂ] QuasiLocalAlgebra d₁₂}
    (h₁ : PropagatesWithin η₁ (Finset.Icc (-1) 1)) (h₂ : PropagatesWithin η₂ (Finset.Icc (-1) 1))
    (h₁₂ : PropagatesWithin η₁₂ (Finset.Icc (-1) 1))
    (jL : QuasiLocalAlgebra d₁ →⋆ₐ[ℂ] QuasiLocalAlgebra d₁₂)
    (jR : QuasiLocalAlgebra d₂ →⋆ₐ[ℂ] QuasiLocalAlgebra d₁₂)
    (hjL : Function.Injective jL) (hjR : Function.Injective jR) (hjC : ∀ x y, Commute (jL x) (jR y))
    (hjRng : ∀ Λ, (quasiLocalObservable d₁₂ Λ).range =
      ((quasiLocalObservable d₁ Λ).range).map jL ⊔ ((quasiLocalObservable d₂ Λ).range).map jR)
    (hJL : (complHom η₁₂).comp jL = jL.comp (complHom η₁))
    (hJR : (complHom η₁₂).comp jR = jR.comp (complHom η₂)) (hd0 : d₁₂ 0 = d₁ 0 * d₂ 0) :
    gnvwIndex h₁₂ = gnvwIndex h₁ * gnvwIndex h₂ := by
  let _ : Nontrivial (QuasiLocalAlgebra d₁₂) :=
    (quasiLocalObservable_injective (fun y : ℤ ↦ Fin (d₁₂ y)) ∅).nontrivial
  have hL' {U Λ} (h : U ≤ (quasiLocalObservable d₁ Λ).range) :=
    (map_mono h).trans (le_sup_left.trans_eq (hjRng Λ).symm)
  have hR' {U Λ} (h : U ≤ (quasiLocalObservable d₂ Λ).range) :=
    (map_mono h).trans (le_sup_right.trans_eq (hjRng Λ).symm)
  have hEven : embeddedEvenSupportAlgebra h₁₂ 0 =
      (embeddedEvenSupportAlgebra h₁ 0).map jL ⊔ (embeddedEvenSupportAlgebra h₂ 0).map jR :=
    embeddedEvenSupportAlgebra_eq_of_split h₁₂ 0
      (sup_le (hL' (evenSupport_le_leftPair h₁ 0)) (hR' (evenSupport_le_leftPair h₂ 0)))
      (sup_le (hL' (oddSupport_le_rightPair h₁ 0)) (hR' (oddSupport_le_rightPair h₂ 0)))
      (by rw [starRange_comp, hjRng (SpinChain.evenPair 0), StarSubalgebra.map_sup, map_map,
            map_map, hJL, hJR, ← map_map, ← map_map, ← starRange_comp (complHom η₁),
            ← starRange_comp (complHom η₂), show complHom η₁ = η₁.toStarAlgHom from rfl,
            show complHom η₂ = η₂.toStarAlgHom from rfl,
            h₁.range_image_evenPair_eq_adjacentSupportJoin 0,
            h₂.range_image_evenPair_eq_adjacentSupportJoin 0, StarSubalgebra.map_sup,
            StarSubalgebra.map_sup]; exact sup_sup_sup_comm _ _ _ _)
  obtain ⟨e₁⟩ := (supportAlgebraMatrixSize_spec h₁).2.1 0
  obtain ⟨e₂⟩ := (supportAlgebraMatrixSize_spec h₂).2.1 0
  let s := supportAlgebraMatrixSize h₁ (2 * 0) * supportAlgebraMatrixSize h₂ (2 * 0)
  let eF : ↥(embeddedEvenSupportAlgebra h₁₂ 0) ≃⋆ₐ[ℂ] Matrix (Fin s) (Fin s) ℂ := by
    rw [hEven]; exact StarSubalgebra.commutingSupEquivMatrix _ _
      (fun ⟨_, ⟨x, _, rfl⟩⟩ ⟨_, ⟨y, _, rfl⟩⟩ ↦ hjC x y)
      (((embeddedEvenSupportAlgebra h₁ 0).equivMapOfInjective jL hjL).symm.trans
        ((supportEmbeddingEquiv (SpinChain.leftPair 0) (evenSupportAlgebra h₁ 0)).symm.trans e₁))
      (((embeddedEvenSupportAlgebra h₂ 0).equivMapOfInjective jR hjR).symm.trans
        ((supportEmbeddingEquiv (SpinChain.leftPair 0) (evenSupportAlgebra h₂ 0)).symm.trans e₂))
  apply Subtype.ext; change (gnvwIndex h₁₂ : ℚ) = (gnvwIndex h₁ : ℚ) * (gnvwIndex h₂ : ℚ)
  rw [coe_gnvwIndex_eq_of_evenSupportAlgebra_equiv h₁₂ 0
      ((supportEmbeddingEquiv (SpinChain.leftPair 0) (evenSupportAlgebra h₁₂ 0)).trans eF),
    coe_gnvwIndex_eq_even h₁ 0, coe_gnvwIndex_eq_even h₂ 0, mul_zero,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hd0]
  simp only [s, mul_zero]; push_cast; rw [mul_div_mul_comm]
end SiteDependentLaws
end SiteDependentChain

namespace SpinChain

open SpinSystem hiding LocalAlgebra AlgebraicLocalAlgebra QuasiLocalAlgebra
  localObservable quasiLocalObservable matrixToQuasiLocalObservable PropagatesWithin
open SiteDependentChain (starAlgEquiv_continuous homogQuasiLocalEquiv
  propagatesWithin_homogConjugate gnvwIndex_homogConjugate_eq
  gnvwIndex_tensor_of_intertwined exists_commuting_embeddings)

section TensorProduct
attribute [local instance] CStarMatrix.instNorm CStarMatrix.instNormedAddCommGroup
  CStarMatrix.instNormedRing CStarMatrix.instCStarRing
section StackedAutomorphism
variable {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β]
  {ω₁ : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}
  {ω₂ : QuasiLocalAlgebra β ≃⋆ₐ[ℂ] QuasiLocalAlgebra β}
section LocalTensor
variable {N : Finset ℤ} (h₁ : PropagatesWithin ω₁ N) (h₂ : PropagatesWithin ω₂ N)

/-- The tensor product of two automorphisms of finite range, restricted to the region `Λ`. -/
noncomputable def localTensorMap (Λ : Finset ℤ) :
    LocalAlgebra (α × β) Λ →⋆ₐ[ℂ] LocalAlgebra (α × β) (regionSumset Λ N) :=
  (stackLocalEquiv α β _).symm.toStarAlgHom.comp ((kroneckerStarAlgHom
    (ofMatrixStarAlgEquiv.symm.toStarAlgHom.comp
      ((h₁.localRestriction Λ).comp ofMatrixStarAlgEquiv.toStarAlgHom))
    (ofMatrixStarAlgEquiv.symm.toStarAlgHom.comp
      ((h₂.localRestriction Λ).comp ofMatrixStarAlgEquiv.toStarAlgHom))).comp
    (stackLocalEquiv α β Λ).toStarAlgHom)
private lemma localTensorMap_left (Λ : Finset ℤ) (A : LocalAlgebra α Λ) :
    localTensorMap h₁ h₂ Λ (stackLeftLocalHom α β Λ A) =
      stackLeftLocalHom α β (regionSumset Λ N) (h₁.localRestriction Λ A) := by
  simp only [localTensorMap, stackLeftLocalHom, comp_apply, toStarAlgHom_apply, apply_symm_apply,
    Matrix.leftKroneckerEmbed_apply, kroneckerStarAlgHom_tmul, map_one]
private lemma localTensorMap_right (Λ : Finset ℤ) (B : LocalAlgebra β Λ) :
    localTensorMap h₁ h₂ Λ (stackRightLocalHom α β Λ B) =
      stackRightLocalHom α β (regionSumset Λ N) (h₂.localRestriction Λ B) := by
  simp only [localTensorMap, stackRightLocalHom, comp_apply, toStarAlgHom_apply, apply_symm_apply,
    Matrix.rightKroneckerEmbed_apply, kroneckerStarAlgHom_tmul, map_one]
private lemma localTensorMap_compatible {Λ Γ : Finset ℤ} (hΛΓ : Λ ⊆ Γ) (A) :
    localObservable (α × β) (regionSumset Γ N) (localTensorMap h₁ h₂ Γ (localInclusion hΛΓ A)) =
      localObservable (α × β) (regionSumset Λ N) (localTensorMap h₁ h₂ Λ A) := by
  have hA := DFunLike.congr_fun (stackLocal_starAlgHom_ext α β Λ
    (F := ((quasiLocalObservable (α × β) (regionSumset Γ N)).comp
      (localTensorMap h₁ h₂ Γ)).comp (localInclusion (X := fun _ : ℤ ↦ α × β) hΛΓ))
    (G := (quasiLocalObservable (α × β) (regionSumset Λ N)).comp (localTensorMap h₁ h₂ Λ))
    (fun a ↦ by simp only [comp_apply]; rw [← stackLeftLocalHom_localInclusion,
      localTensorMap_left, localTensorMap_left, ← stackLeftHom_obs, ← stackLeftHom_obs,
      h₁.quasiLocalObservable_localRestriction, h₁.quasiLocalObservable_localRestriction,
      quasiLocalObservable_localInclusion])
    (fun b ↦ by simp only [comp_apply]; rw [← stackRightLocalHom_localInclusion,
      localTensorMap_right, localTensorMap_right, ← stackRightHom_obs, ← stackRightHom_obs,
      h₂.quasiLocalObservable_localRestriction, h₂.quasiLocalObservable_localRestriction,
      quasiLocalObservable_localInclusion])) A
  simp only [comp_apply] at hA; exact Completion.coe_injective (α := AlgebraicLocalAlgebra _) hA
end LocalTensor
private lemma localTensorMap_comp_eq_id {N N' : Finset ℤ}
    {ω₁ ω₁' : QuasiLocalAlgebra α ≃⋆ₐ[ℂ] QuasiLocalAlgebra α}
    {ω₂ ω₂' : QuasiLocalAlgebra β ≃⋆ₐ[ℂ] QuasiLocalAlgebra β}
    (hinv₁ : ∀ x, ω₁' (ω₁ x) = x) (hinv₂ : ∀ y, ω₂' (ω₂ y) = y) (h₁ : PropagatesWithin ω₁ N)
    (h₂ : PropagatesWithin ω₂ N) (h₁' : PropagatesWithin ω₁' N') (h₂' : PropagatesWithin ω₂' N')
    (Λ : Finset ℤ) (A : LocalAlgebra (α × β) Λ) :
    localObservable (α × β) (regionSumset (regionSumset Λ N) N')
      (localTensorMap h₁' h₂' (regionSumset Λ N) (localTensorMap h₁ h₂ Λ A)) =
      localObservable (α × β) Λ A := by
  have hA := DFunLike.congr_fun (stackLocal_starAlgHom_ext α β Λ
    (F := ((quasiLocalObservable (α × β) (regionSumset (regionSumset Λ N) N')).comp
      (localTensorMap h₁' h₂' (regionSumset Λ N))).comp (localTensorMap h₁ h₂ Λ))
    (G := quasiLocalObservable (α × β) Λ)
    (fun a ↦ by simp only [comp_apply]; rw [localTensorMap_left, localTensorMap_left,
      ← stackLeftHom_obs, h₁'.quasiLocalObservable_localRestriction,
      h₁.quasiLocalObservable_localRestriction, hinv₁, stackLeftHom_obs])
    (fun b ↦ by simp only [comp_apply]; rw [localTensorMap_right, localTensorMap_right,
      ← stackRightHom_obs, h₂'.quasiLocalObservable_localRestriction,
      h₂.quasiLocalObservable_localRestriction, hinv₂, stackRightHom_obs])) A
  simp only [comp_apply] at hA; exact Completion.coe_injective (α := AlgebraicLocalAlgebra _) hA
section TensorWithin
variable {N : Finset ℤ} (h₁ : PropagatesWithin ω₁ N) (h₂ : PropagatesWithin ω₂ N)

/-- The tensor product of two automorphisms of finite range as a compatible family of local
homomorphisms. -/
noncomputable def tensorCompatible : CompatibleLocalAutomorphism (α × β) where
  forward Λ := (localObservable (α × β) (regionSumset Λ N)).comp (localTensorMap h₁ h₂ Λ)
  inverse Λ :=
    (localObservable (α × β) (regionSumset Λ (-N))).comp (localTensorMap h₁.symm h₂.symm Λ)
  forward_compatible _ _ hΛΓ A := by exact localTensorMap_compatible h₁ h₂ hΛΓ A
  inverse_compatible _ _ hΛΓ A := by exact localTensorMap_compatible h₁.symm h₂.symm hΛΓ A
  inverse_forward Λ A :=
    (algebraicLocalAlgebraLift_localObservable _ _ (regionSumset Λ N)
      (localTensorMap h₁ h₂ Λ A)).trans
      (by
        exact localTensorMap_comp_eq_id ω₁.symm_apply_apply ω₂.symm_apply_apply h₁ h₂ h₁.symm
          h₂.symm Λ A)
  forward_inverse Λ A :=
    (algebraicLocalAlgebraLift_localObservable _ _ (regionSumset Λ (-N))
      (localTensorMap h₁.symm h₂.symm Λ A)).trans
      (by
        exact localTensorMap_comp_eq_id ω₁.apply_symm_apply ω₂.apply_symm_apply h₁.symm h₂.symm h₁
          h₂ Λ A)

/-- The tensor product of two automorphisms of finite range on the stack of two chains. -/
noncomputable def tensorAutOfWithin :
    QuasiLocalAlgebra (α × β) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (α × β) :=
  (tensorCompatible h₁ h₂).quasiLocalEquiv
    (show (tensorCompatible h₁ h₂).ForwardNormPreserving from fun Λ A ↦ by
      change ‖localObservable (α × β) (regionSumset Λ N) (localTensorMap h₁ h₂ Λ A)‖ = ‖A‖
      rw [norm_localObservable, localAlgebra_starAlgHom_norm])
private lemma tensorAutOfWithin_intertwine {γ : Type*} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {ω : QuasiLocalAlgebra γ ≃⋆ₐ[ℂ] QuasiLocalAlgebra γ}
    (j : QuasiLocalAlgebra γ →⋆ₐ[ℂ] QuasiLocalAlgebra (α × β)) (hc : Continuous j)
    (hloc : ∀ Λ A, tensorAutOfWithin h₁ h₂ (j (quasiLocalObservable γ Λ A)) =
      j (ω (quasiLocalObservable γ Λ A))) (x : QuasiLocalAlgebra γ) :
    tensorAutOfWithin h₁ h₂ (j x) = j (ω x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((starAlgEquiv_continuous _).comp hc) (hc.comp (starAlgEquiv_continuous ω))
  | ih a => obtain ⟨Λ, A, rfl⟩ := exists_supportedIn a; exact hloc Λ A
private lemma tensorAutOfWithin_left (x : QuasiLocalAlgebra α) :
    tensorAutOfWithin h₁ h₂ (stackLeftHom α β x) = stackLeftHom α β (ω₁ x) :=
  tensorAutOfWithin_intertwine h₁ h₂ (stackLeftHom α β)
    (liftLocalEmbedding_isometry _ _).continuous (fun Λ A ↦ by
      rw [stackLeftHom_obs, tensorAutOfWithin,
        CompatibleLocalAutomorphism.quasiLocalEquiv_quasiLocalObservable]
      change quasiLocalObservable (α × β) (regionSumset Λ N) (localTensorMap h₁ h₂ Λ _) = _
      rw [localTensorMap_left, ← stackLeftHom_obs, h₁.quasiLocalObservable_localRestriction]) x
private lemma tensorAutOfWithin_right (y : QuasiLocalAlgebra β) :
    tensorAutOfWithin h₁ h₂ (stackRightHom α β y) = stackRightHom α β (ω₂ y) :=
  tensorAutOfWithin_intertwine h₁ h₂ (stackRightHom α β)
    (liftLocalEmbedding_isometry _ _).continuous (fun Λ B ↦ by
      rw [stackRightHom_obs, tensorAutOfWithin,
        CompatibleLocalAutomorphism.quasiLocalEquiv_quasiLocalObservable]
      change quasiLocalObservable (α × β) (regionSumset Λ N) (localTensorMap h₁ h₂ Λ _) = _
      rw [localTensorMap_right, ← stackRightHom_obs, h₂.quasiLocalObservable_localRestriction]) y
end TensorWithin
/-- Uniqueness of automorphisms of \(\mathcal A(\alpha \times \beta)\) by layer actions (GNVW). -/
theorem tensorAutomorphism_unique
    {Ω₁ Ω₂ : QuasiLocalAlgebra (α × β) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (α × β)}
    (hL : ∀ x : QuasiLocalAlgebra α, Ω₁ (stackLeftHom α β x) = Ω₂ (stackLeftHom α β x))
    (hR : ∀ y : QuasiLocalAlgebra β, Ω₁ (stackRightHom α β y) = Ω₂ (stackRightHom α β y)) :
    Ω₁ = Ω₂ :=
  DFunLike.coe_injective <| Completion.ext (starAlgEquiv_continuous Ω₁)
    (starAlgEquiv_continuous Ω₂) fun a ↦ by
      obtain ⟨Λ, A, rfl⟩ := exists_supportedIn a
      exact DFunLike.congr_fun (stackLocal_starAlgHom_ext α β Λ
        (F := Ω₁.toStarAlgHom.comp (quasiLocalObservable (α × β) Λ))
        (G := Ω₂.toStarAlgHom.comp (quasiLocalObservable (α × β) Λ))
        (fun X ↦ by simp only [comp_apply, toStarAlgHom_apply, ← stackLeftHom_obs]; exact hL _)
        (fun Y ↦ by simp only [comp_apply, toStarAlgHom_apply, ← stackRightHom_obs]; exact hR _)) A
/-- Tensor-product automorphism \(\omega_1 \otimes \omega_2\) (GNVW, arXiv:0910.3675v2, Thm 6). -/
noncomputable def tensorAutomorphism (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) : QuasiLocalAlgebra (α × β) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (α × β) :=
  tensorAutOfWithin (N := Classical.choose hω₁ ∪ Classical.choose hω₂)
    ((Classical.choose_spec hω₁).mono Finset.subset_union_left)
    ((Classical.choose_spec hω₂).mono Finset.subset_union_right)
/-- Action of `tensorAutomorphism` on the first layer (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem tensorAutomorphism_stackLeftHom (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) (x : QuasiLocalAlgebra α) :
    tensorAutomorphism hω₁ hω₂ (stackLeftHom α β x) = stackLeftHom α β (ω₁ x) :=
  tensorAutOfWithin_left _ _ x
/-- Action of `tensorAutomorphism` on the second layer (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem tensorAutomorphism_stackRightHom (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) (y : QuasiLocalAlgebra β) :
    tensorAutomorphism hω₁ hω₂ (stackRightHom α β y) = stackRightHom α β (ω₂ y) :=
  tensorAutOfWithin_right _ _ y
/-- Common-neighborhood propagation of \(\omega_1 \otimes \omega_2\) (GNVW, Thm 6). -/
theorem tensorAutomorphism_propagatesWithin (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) {N : Finset ℤ} (h₁ : PropagatesWithin ω₁ N)
    (h₂ : PropagatesWithin ω₂ N) : PropagatesWithin (tensorAutomorphism hω₁ hω₂) N := by
  rw [tensorAutomorphism_unique (Ω₁ := tensorAutomorphism hω₁ hω₂) (Ω₂ := tensorAutOfWithin h₁ h₂)
    (fun x ↦ (tensorAutomorphism_stackLeftHom ..).trans (tensorAutOfWithin_left ..).symm)
    (fun y ↦ (tensorAutomorphism_stackRightHom ..).trans (tensorAutOfWithin_right ..).symm)]
  exact (tensorCompatible h₁ h₂).propagatesWithin_quasiLocalEquiv _ fun _ _ ↦ ⟨_, rfl⟩
/-- Finite propagation of \(\omega_1 \otimes \omega_2\) (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem HasFinitePropagation.tensor (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) : HasFinitePropagation (tensorAutomorphism hω₁ hω₂) := by
  have ⟨N₁, h₁⟩ := hω₁; have ⟨N₂, h₂⟩ := hω₂
  exact ⟨N₁ ∪ N₂, tensorAutomorphism_propagatesWithin hω₁ hω₂
    (h₁.mono Finset.subset_union_left) (h₂.mono Finset.subset_union_right)⟩
/-- The regions of the chain over `γ`, carried to the chain over `δ` through the chain of the
cardinality of `γ`. -/
private lemma map_homogQuasiLocalEquiv_symm_trans {γ δ : Type*}
    [Fintype γ] [DecidableEq γ] [Nonempty γ] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    (K : QuasiLocalAlgebra γ ≃⋆ₐ[ℂ] QuasiLocalAlgebra δ) {Λ : Finset ℤ}
    {R : StarSubalgebra ℂ (QuasiLocalAlgebra δ)}
    (hK : ((quasiLocalObservable γ Λ).range).map K.toStarAlgHom = R) :
    ((SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ) Λ).range).map
      ((homogQuasiLocalEquiv γ).symm.trans K).toStarAlgHom = R := by
  rw [← hK, ← homogQuasiLocalEquiv_symm_map γ Λ, map_map]
  rfl
private lemma gnvwIndex_tensor_of_blocking {γ₁ γ₂ γ₁₂ : Type*}
    [Fintype γ₁] [DecidableEq γ₁] [Nonempty γ₁] [Fintype γ₂] [DecidableEq γ₂] [Nonempty γ₂]
    [Fintype γ₁₂] [DecidableEq γ₁₂] [Nonempty γ₁₂]
    {Ω : QuasiLocalAlgebra (α × β) ≃⋆ₐ[ℂ] QuasiLocalAlgebra (α × β)}
    (K₁ : QuasiLocalAlgebra γ₁ ≃⋆ₐ[ℂ] QuasiLocalAlgebra α)
    (K₂ : QuasiLocalAlgebra γ₂ ≃⋆ₐ[ℂ] QuasiLocalAlgebra β)
    (K₁₂ : QuasiLocalAlgebra γ₁₂ ≃⋆ₐ[ℂ] QuasiLocalAlgebra (α × β)) (exp : Finset ℤ → Finset ℤ)
    (hK₁ : ∀ Λ, ((quasiLocalObservable γ₁ Λ).range).map K₁.toStarAlgHom =
      (quasiLocalObservable α (exp Λ)).range)
    (hK₂ : ∀ Λ, ((quasiLocalObservable γ₂ Λ).range).map K₂.toStarAlgHom =
      (quasiLocalObservable β (exp Λ)).range)
    (hK₁₂ : ∀ Λ, ((quasiLocalObservable γ₁₂ Λ).range).map K₁₂.toStarAlgHom =
      (quasiLocalObservable (α × β) (exp Λ)).range)
    (hL : ∀ x, Ω (stackLeftHom α β x) = stackLeftHom α β (ω₁ x))
    (hR : ∀ y, Ω (stackRightHom α β y) = stackRightHom α β (ω₂ y))
    (hb₁ : PropagatesWithin ((K₁.trans ω₁).trans K₁.symm) (Finset.Icc (-1) 1))
    (hb₂ : PropagatesWithin ((K₂.trans ω₂).trans K₂.symm) (Finset.Icc (-1) 1))
    (hb₁₂ : PropagatesWithin ((K₁₂.trans Ω).trans K₁₂.symm) (Finset.Icc (-1) 1))
    (hcard : Fintype.card γ₁₂ = Fintype.card γ₁ * Fintype.card γ₂) :
    SpinSystem.PropagatesWithin.gnvwIndex hb₁₂ =
      SpinSystem.PropagatesWithin.gnvwIndex hb₁ * SpinSystem.PropagatesWithin.gnvwIndex hb₂ := by
  let k₁ := (homogQuasiLocalEquiv γ₁).symm.trans K₁
  let k₂ := (homogQuasiLocalEquiv γ₂).symm.trans K₂
  let k := (homogQuasiLocalEquiv γ₁₂).symm.trans K₁₂
  obtain ⟨jL, jR, hjL, hjR, hjC, hjRng, hJL, hJR⟩ :=
    exists_commuting_embeddings k₁ k₂ k (stackLeftHom_injective α β) (stackRightHom_injective α β)
      (commute_stackLeftHom_stackRightHom α β) hL hR
      (S₁ := fun Λ ↦ (SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ₁) Λ).range)
      (S₂ := fun Λ ↦ (SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ₂) Λ).range)
      (S := fun Λ ↦ (SiteDependentChain.quasiLocalObservable (fun _ ↦ Fintype.card γ₁₂) Λ).range)
      fun Λ ↦ by
        rw [map_homogQuasiLocalEquiv_symm_trans K₁ (hK₁ Λ),
          map_homogQuasiLocalEquiv_symm_trans K₂ (hK₂ Λ),
          map_homogQuasiLocalEquiv_symm_trans K₁₂ (hK₁₂ Λ)]
        exact range_quasiLocalObservable_prod α β (exp Λ)
  rw [← gnvwIndex_homogConjugate_eq hb₁₂, ← gnvwIndex_homogConjugate_eq hb₁,
    ← gnvwIndex_homogConjugate_eq hb₂]
  exact gnvwIndex_tensor_of_intertwined (propagatesWithin_homogConjugate hb₁)
    (propagatesWithin_homogConjugate hb₂) (propagatesWithin_homogConjugate hb₁₂) jL jR
    hjL hjR hjC hjRng (StarAlgHom.ext hJL) (StarAlgHom.ext hJR) hcard
/-- Stacked-chain (tensor-product) multiplicativity of the GNVW index:
\(\operatorname{ind}(\omega_1 \otimes \omega_2) =
\operatorname{ind}(\omega_1)\operatorname{ind}(\omega_2)\) (GNVW, arXiv:0910.3675v2, Thm 6). -/
theorem HasFinitePropagation.gnvwIndex_tensor (hω₁ : HasFinitePropagation ω₁)
    (hω₂ : HasFinitePropagation ω₂) :
    (hω₁.tensor hω₂).gnvwIndex = hω₁.gnvwIndex * hω₂.gnvwIndex := by
  obtain ⟨R₁, hR₁⟩ := hω₁.exists_symmetric_Icc; obtain ⟨R₂, hR₂⟩ := hω₂.exists_symmetric_Icc
  let B := max R₁ R₂ + 1; have : NeZero B := ⟨Nat.succ_ne_zero _⟩
  have h1B : R₁ ≤ B := le_trans (le_max_left R₁ R₂) (Nat.le_succ _)
  have h2B : R₂ ≤ B := le_trans (le_max_right R₁ R₂) (Nat.le_succ _)
  have hB₁ : PropagatesWithin ω₁ (Finset.Icc (-(B : ℤ)) B) :=
    hR₁.mono (Finset.Icc_subset_Icc (neg_le_neg (by exact_mod_cast h1B)) (by exact_mod_cast h1B))
  have hB₂ : PropagatesWithin ω₂ (Finset.Icc (-(B : ℤ)) B) :=
    hR₂.mono (Finset.Icc_subset_Icc (neg_le_neg (by exact_mod_cast h2B)) (by exact_mod_cast h2B))
  have hb₁ := (PropagatesWithin.blocked hB₁).mono (blockedNeighborhood_symmetric_Icc_subset le_rfl)
  have hb₂ := (PropagatesWithin.blocked hB₂).mono (blockedNeighborhood_symmetric_Icc_subset le_rfl)
  have hb₁₂ := (PropagatesWithin.blocked
    (tensorAutomorphism_propagatesWithin hω₁ hω₂ hB₁ hB₂)).mono
    (blockedNeighborhood_symmetric_Icc_subset le_rfl)
  rw [(hω₁.tensor hω₂).gnvwIndex_eq_blocked B hb₁₂, hω₁.gnvwIndex_eq_blocked B hb₁,
    hω₂.gnvwIndex_eq_blocked B hb₂]
  exact gnvwIndex_tensor_of_blocking (quasiLocalBlocking α B) (quasiLocalBlocking β B)
    (quasiLocalBlocking (α × β) B) (expandedRegion B)
    (quasiLocalBlocking_range α B) (quasiLocalBlocking_range β B)
    (quasiLocalBlocking_range (α × β) B)
    (tensorAutomorphism_stackLeftHom hω₁ hω₂) (tensorAutomorphism_stackRightHom hω₁ hω₂)
    hb₁ hb₂ hb₁₂ (by simp [Fintype.card_prod, mul_pow])
end StackedAutomorphism
end TensorProduct
end SpinChain
