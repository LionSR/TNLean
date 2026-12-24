/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.CommutingParentHamiltonian
public import QICLean.Algebra.Combinatorics.TupleEquiv
public import QICLean.Analysis.Projection.MatrixStarProjection
public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.ParentHamiltonian.Commuting.AppendixBStructuralData
public import TNLean.MPS.ParentHamiltonian.Commuting.Defs
public import TNLean.MPS.ParentHamiltonian.Commuting.LocalSupport
import TNLean.MPS.RFP.AppendixBChainCommutation
import QICLean.Kraus.BlockingTransfer
import TNLean.Algebra.InstanceShortcuts
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorTPGauge
import TNLean.MPS.ParentHamiltonian.Commuting.KroneckerTransport
import TNLean.MPS.ParentHamiltonian.Commuting.LocalSupportTransport
import TNLean.MPS.ParentHamiltonian.ParentInteraction.Transport
import TNLean.MPS.Tensor.GroundSpace.ParentHamiltonianBasic
import QICLean.Analysis.Norm.MatrixToEuclidean

/-!
# Tripartite commuting parent Hamiltonian and decorrelation from Appendix B

This file bridges the Appendix B structural characterization of renormalization
fixed-point (RFP) matrix product states to the explicit self-adjoint tripartite
commuting parent Hamiltonian (`ManyBody.HasCommutingParentHamiltonian`) and
decorrelation equivalence (`ManyBody.hasCommutingParentHamiltonian_iff_isDecorrelated`)
of Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Appendix B and
Appendix D.2 (Definitions D.1--D.2 and Proposition D.3).

On `Fin 3 → α`, with disjoint outer regions `{0}` and `{2}` and middle site
`{1}`, the canonical two-site orthogonal parent interaction `q₂(A)` is placed on
`AX = {0, 1} = {2}ᶜ` and `XB = {1, 2} = {0}ᶜ` via `ManyBody.placeAlong`.  These
terms coincide with the matrices of `leftPairLift` and `rightPairLift`, act in
tripartite coordinates as `TripartiteDecorrelation.liftAX` and `liftXB`, and are
self-adjoint positive-semidefinite orthogonal projections.  For any injective
tensor with commuting overlapping two-site parent terms—and unconditionally for
any tensor with `AppendixBStructuralData`, any left-canonical normal RFP tensor
(`AppendixBStructuralData.ofRFP`), and any normal RFP tensor—this two-term
interaction witnesses `ManyBody.HasCommutingParentHamiltonian` for `P_{G₃(A)}`
and implies `TripartiteDecorrelation.IsDecorrelated` and `IsObservableDecorrelated`.

## References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Theorem 3.10,
  Theorem 3.11 (Appendix B), lines 534--578, and Appendix D.2, Definitions D.1
  and D.2 and Proposition D.3, lines 2185--2289.
-/

@[expose] public section

open MPTensor
open scoped Matrix BigOperators InnerProductSpace Kronecker ComplexOrder

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

/-! ### Three-site tripartite geometry and explicit `AX` / `XB` placements -/

/-- The first and the third of three sites are different. -/
theorem disjoint_zero_two_fin3 : Disjoint ({0} : Finset (Fin 3)) {2} := by
  decide

private theorem finset_map_ringWindow_three_zero :
    Finset.univ.map (ManyBody.ringWindow (by decide : 2 ≤ 3) (0 : Fin 3)) =
      ({2} : Finset (Fin 3))ᶜ := by
  decide

private theorem finset_map_ringWindow_three_one :
    Finset.univ.map (ManyBody.ringWindow (by decide : 2 ≤ 3) (1 : Fin 3)) =
      ({0} : Finset (Fin 3))ᶜ := by
  decide

/-- Placing a two-site operator along the `AX` window `{0, 1}` yields the
matrix of `leftPairLift`.

Source: arXiv:1606.00608, Appendix D.2, Definition D.2, lines 2205--2218. -/
theorem placeAlong_ringWindow_three_zero_toMatrix'
    (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α)
        (ManyBody.ringWindow (by decide : 2 ≤ 3) (0 : Fin 3)) (LinearMap.toMatrix' Q) =
      LinearMap.toMatrix' (leftPairLift Q) := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply' (LinearMap.toMatrix' _), LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext; intro ψ; funext σ
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    ManyBody.placeAlong_mulVec_apply_of (X := fun _ : Fin 3 ↦ α) _ _ ψ σ
    (replaceAXCfg σ) (fun a u ↦ by fin_cases u <;> rfl) (fun a v hv ↦ by
      fin_cases v
      · exact absurd rfl (hv 0)
      · exact absurd rfl (hv 1)
      · rfl)]
  have hextract : (fun u : Fin 2 ↦ σ (ManyBody.ringWindow (by decide : 2 ≤ 3) 0 u)) =
      axPairCfg σ := by
    funext u; fin_cases u <;> rfl
  rw [hextract]
  exact congrFun (LinearMap.congr_fun (LinearMap.mulVecLin_toMatrix' Q) (fun ω ↦
    ψ (replaceAXCfg σ ω)))
    (axPairCfg σ)

/-- Placing a two-site operator along the `XB` window `{1, 2}` yields the
matrix of `rightPairLift`.

Source: arXiv:1606.00608, Appendix D.2, Definition D.2, lines 2205--2218. -/
theorem placeAlong_ringWindow_three_one_toMatrix'
    (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α)
        (ManyBody.ringWindow (by decide : 2 ≤ 3) (1 : Fin 3)) (LinearMap.toMatrix' Q) =
      LinearMap.toMatrix' (rightPairLift Q) := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply' (LinearMap.toMatrix' _), LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext; intro ψ; funext σ
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    ManyBody.placeAlong_mulVec_apply_of (X := fun _ : Fin 3 ↦ α) _ _ ψ σ
    (replaceXBCfg σ) (fun a u ↦ by fin_cases u <;> rfl) (fun a v hv ↦ by
      fin_cases v
      · rfl
      · exact absurd rfl (hv 0)
      · exact absurd rfl (hv 1))]
  have hextract : (fun u : Fin 2 ↦ σ (ManyBody.ringWindow (by decide : 2 ≤ 3) 1 u)) =
      xbPairCfg σ := by
    funext u; fin_cases u <;> rfl
  rw [hextract]
  exact congrFun (LinearMap.congr_fun (LinearMap.mulVecLin_toMatrix' Q) (fun β ↦
    ψ (replaceXBCfg σ β)))
    (xbPairCfg σ)

/-- The orthogonal projection matrix onto the three-site MPS ground space
\(G_3(A)\).

Source: arXiv:1606.00608, Appendix D.2, lines 2185--2218. -/
noncomputable def threeSiteGroundSpaceProjection (A : MPTensor α (Fin D)) :
    Matrix (Fin 3 → α) (Fin 3 → α) ℂ :=
  ((groundSpace A 3).map
    (WithLp.linearEquiv 2 ℂ (NSiteSpace α 3)).symm.toLinearMap).starProjectionMatrix

/-- The three-site ground-space projection matrix is a self-adjoint idempotent. -/
theorem isStarProjection_threeSiteGroundSpaceProjection (A : MPTensor α (Fin D)) :
    IsStarProjection (threeSiteGroundSpaceProjection A) :=
  Submodule.isStarProjection_starProjectionMatrix _

/-- The three-site ground-space projection matrix is the complement of the
canonical three-site parent interaction \(q_3(A)\). -/
theorem threeSiteGroundSpaceProjection_eq_one_sub_parentInteraction (A : MPTensor α (Fin D)) :
    threeSiteGroundSpaceProjection A = 1 - LinearMap.toMatrix' (parentInteraction A 3) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext; intro v
  rw [threeSiteGroundSpaceProjection, Submodule.toEuclideanLin_starProjectionMatrix,
    map_sub, LinearMap.sub_apply, Matrix.toEuclideanLin_one_apply,
    toEuclideanLin_toMatrix'_parentInteraction]
  change ((groundSpace A 3).map
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α 3)).symm.toLinearMap).starProjection v =
    v - ((groundSpace A 3).map
      (WithLp.linearEquiv 2 ℂ (NSiteSpace α 3)).symm.toLinearMap)ᗮ.starProjection v
  rw [Submodule.starProjection_orthogonal']
  simp

/-- The explicit two-term tripartite parent interaction on `Fin 3 → α`, placing
the canonical two-site orthogonal projector \(q_2(A)\) on `AX = {0, 1} = {2}ᶜ`
and `XB = {1, 2} = {0}ᶜ`.

Source: arXiv:1606.00608, Appendix D.2, Definition D.2, lines 2205--2218. -/
noncomputable def threeSiteParentInteraction (A : MPTensor α (Fin D)) :
    ManyBody.Interaction (fun _ : Fin 3 ↦ α)
      ![({2} : Finset (Fin 3))ᶜ, ({0} : Finset (Fin 3))ᶜ] where
  term := ![ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α)
      (ManyBody.ringWindow (by decide : 2 ≤ 3) (0 : Fin 3))
      (LinearMap.toMatrix' (parentInteraction A 2)),
    ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α)
      (ManyBody.ringWindow (by decide : 2 ≤ 3) (1 : Fin 3))
      (LinearMap.toMatrix' (parentInteraction A 2))]
  mem i := by
    fin_cases i
    · change ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α) _ _ ∈
        ManyBody.supportedOperators (fun _ : Fin 3 ↦ α) ({2} : Finset (Fin 3))ᶜ
      rw [← finset_map_ringWindow_three_zero]
      exact ManyBody.placeAlong_mem_supportedOperators _ _
    · change ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α) _ _ ∈
        ManyBody.supportedOperators (fun _ : Fin 3 ↦ α) ({0} : Finset (Fin 3))ᶜ
      rw [← finset_map_ringWindow_three_one]
      exact ManyBody.placeAlong_mem_supportedOperators _ _

private theorem term_zero_eq_placeAlong (A : MPTensor α (Fin D)) :
    (threeSiteParentInteraction A).term 0 =
      ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α)
        (ManyBody.ringWindow (by decide : 2 ≤ 3) (0 : Fin 3))
        (LinearMap.toMatrix' (parentInteraction A 2)) := rfl

private theorem term_one_eq_placeAlong (A : MPTensor α (Fin D)) :
    (threeSiteParentInteraction A).term 1 =
      ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α)
        (ManyBody.ringWindow (by decide : 2 ≤ 3) (1 : Fin 3))
        (LinearMap.toMatrix' (parentInteraction A 2)) := rfl

private theorem threeSiteParentInteraction_term_zero_eq_ring (A : MPTensor α (Fin D)) :
    (threeSiteParentInteraction A).term 0 = (parentRingInteraction A 2 3).term (0 : Fin 3) := by
  rw [term_zero_eq_placeAlong, parentRingInteraction,
    ManyBody.Interaction.translationInvariant_term_of_le _ (by decide : 2 ≤ 3)]

private theorem threeSiteParentInteraction_term_one_eq_ring (A : MPTensor α (Fin D)) :
    (threeSiteParentInteraction A).term 1 = (parentRingInteraction A 2 3).term (1 : Fin 3) := by
  rw [term_one_eq_placeAlong, parentRingInteraction,
    ManyBody.Interaction.translationInvariant_term_of_le _ (by decide : 2 ≤ 3)]

/-- In explicit tripartite product coordinates `α × (α × α)`, the `AX` term of
`threeSiteParentInteraction` is `TripartiteDecorrelation.liftAX` of \(q_2(A)\).

Source: arXiv:1606.00608, Appendix D.2, Definition D.2, lines 2205--2218. -/
theorem reindex_threeSiteParentInteraction_term_zero (A : MPTensor α (Fin D)) :
    Matrix.reindex (finThreeArrowEquiv α) (finThreeArrowEquiv α)
        ((threeSiteParentInteraction A).term 0) =
      TripartiteDecorrelation.liftAX (B := α)
        (Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α)
          (LinearMap.toMatrix' (parentInteraction A 2))) := by
  change Matrix.reindex _ _ (ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α) _ _) = _
  rw [placeAlong_ringWindow_three_zero_toMatrix', leftPairLift_toMatrix_reindex]
  rfl

/-- In explicit tripartite product coordinates `α × (α × α)`, the `XB` term of
`threeSiteParentInteraction` is `TripartiteDecorrelation.liftXB` of \(q_2(A)\).

Source: arXiv:1606.00608, Appendix D.2, Definition D.2, lines 2205--2218. -/
theorem reindex_threeSiteParentInteraction_term_one (A : MPTensor α (Fin D)) :
    Matrix.reindex (finThreeArrowEquiv α) (finThreeArrowEquiv α)
        ((threeSiteParentInteraction A).term 1) =
      TripartiteDecorrelation.liftXB (A := α)
        (Matrix.reindex (finTwoArrowEquiv α) (finTwoArrowEquiv α)
          (LinearMap.toMatrix' (parentInteraction A 2))) := by
  change Matrix.reindex _ _ (ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α) _ _) = _
  rw [placeAlong_ringWindow_three_one_toMatrix', rightPairLift_toMatrix_reindex]
  rfl

/-- Both terms of `threeSiteParentInteraction` are self-adjoint orthogonal
projections (`IsStarProjection`).

Source: arXiv:1606.00608, Appendix D.2, Definition D.2, lines 2205--2218. -/
theorem isStarProjection_threeSiteParentInteraction_term (A : MPTensor α (Fin D)) (i : Fin 2) :
    IsStarProjection ((threeSiteParentInteraction A).term i) := by
  fin_cases i
  · exact (isStarProjection_toMatrix'_parentInteraction A 2).map
      (ManyBody.placeAlongHom (X := fun _ : Fin 3 ↦ α)
        (ManyBody.ringWindow (by decide : 2 ≤ 3) (0 : Fin 3)))
  · exact (isStarProjection_toMatrix'_parentInteraction A 2).map
      (ManyBody.placeAlongHom (X := fun _ : Fin 3 ↦ α)
        (ManyBody.ringWindow (by decide : 2 ≤ 3) (1 : Fin 3)))

/-- Both terms of `threeSiteParentInteraction` are positive semidefinite. -/
theorem posSemidef_threeSiteParentInteraction_term (A : MPTensor α (Fin D)) (i : Fin 2) :
    ((threeSiteParentInteraction A).term i).PosSemidef := by
  fin_cases i
  · exact ManyBody.posSemidef_placeAlong (X := fun _ : Fin 3 ↦ α) _
      (posSemidef_toMatrix'_parentInteraction A 2)
  · exact ManyBody.posSemidef_placeAlong (X := fun _ : Fin 3 ↦ α) _
      (posSemidef_toMatrix'_parentInteraction A 2)

/-- For an injective MPS tensor, the zero space of `threeSiteParentInteraction`
is the three-site MPS ground space \(G_3(A)\).

Source: arXiv:1606.00608, Appendix D.2, Definition D.2, lines 2205--2218. -/
theorem zeroSpace_threeSiteParentInteraction {A : MPTensor α (Fin D)}
    (hA : Kraus.IsInjective A) :
    (threeSiteParentInteraction A).zeroSpace =
      LinearMap.range (Matrix.toEuclideanLin (threeSiteGroundSpaceProjection A)) := by
  rw [threeSiteGroundSpaceProjection, Submodule.toEuclideanLin_starProjectionMatrix,
    Submodule.range_starProjection]
  ext ψ
  rw [ManyBody.Interaction.mem_zeroSpace_iff, Fin.forall_fin_two,
    threeSiteParentInteraction_term_zero_eq_ring,
    threeSiteParentInteraction_term_one_eq_ring, mem_map_groundSpace_iff]
  exact adjacent_parentRingInteraction_term_eq_zero_iff_mem_groundSpace_succ
    hA (by decide : 1 < 2) (v := WithLp.ofLp ψ)

/-! ### Explicit tripartite commuting parent Hamiltonian and decorrelation -/

/-- Tripartite decorrelation of a three-site matrix in `ManyBody.tripartiteEquiv`
coordinates for `{0}` and `{2}` is equivalent to decorrelation in the
homogeneous product coordinates `finThreeArrowEquiv α`. -/
theorem isDecorrelated_reindex_finThreeArrowEquiv_iff
    {P : Matrix (Fin 3 → α) (Fin 3 → α) ℂ} :
    TripartiteDecorrelation.IsDecorrelated
        (Matrix.reindex (finThreeArrowEquiv α) (finThreeArrowEquiv α) P) ↔
      TripartiteDecorrelation.IsDecorrelated
        (Matrix.reindex
          (ManyBody.tripartiteEquiv (fun _ : Fin 3 ↦ α) disjoint_zero_two_fin3)
          (ManyBody.tripartiteEquiv (fun _ : Fin 3 ↦ α) disjoint_zero_two_fin3) P) := by
  rw [ManyBody.isDecorrelated_reindex_iff (X := fun _ : Fin 3 ↦ α) disjoint_zero_two_fin3]
  set Ψ := Matrix.reindexAlgEquiv ℂ ℂ (finThreeArrowEquiv α)
  have hΨ (M : Matrix (Fin 3 → α) (Fin 3 → α) ℂ) :
      Ψ M = Matrix.reindex (finThreeArrowEquiv α) (finThreeArrowEquiv α) M := rfl
  have hA (Oa : Matrix α α ℂ) :
      TripartiteDecorrelation.liftA (X := α) (B := α) Oa =
        Ψ (ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 0 Oa) := by
    ext ⟨a, x, b⟩ ⟨a', x', b'⟩
    rw [hΨ, Matrix.reindex_apply, Matrix.submatrix_apply, ManyBody.placeAt_apply]
    have hiff : (∀ u : Fin 3, u ≠ 0 → (finThreeArrowEquiv α).symm (a, x, b) u =
        (finThreeArrowEquiv α).symm (a', x', b') u) ↔ x = x' ∧ b = b' :=
      ⟨fun h ↦ ⟨h 1 (by decide), h 2 (by decide)⟩,
        fun ⟨hx, hb⟩ u hu ↦ by fin_cases u <;> simp_all [finThreeArrowEquiv]⟩
    have h0 : (finThreeArrowEquiv α).symm (a, x, b) 0 = a := rfl
    have h0' : (finThreeArrowEquiv α).symm (a', x', b') 0 = a' := rfl
    rw [h0, h0', TripartiteDecorrelation.liftA, Matrix.leftKroneckerEmbed_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    by_cases h : (x, b) = (x', b')
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rw [ite_eq_left rfl, ite_eq_left (hiff.mpr ⟨rfl, rfl⟩), mul_one]
    · rw [ite_eq_right h, ite_eq_right fun hu ↦ h (Prod.ext (hiff.mp hu).1 (hiff.mp hu).2),
        mul_zero]
  have hB (Ob : Matrix α α ℂ) :
      TripartiteDecorrelation.liftB (A := α) (X := α) Ob =
        Ψ (ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 2 Ob) := by
    ext ⟨a, x, b⟩ ⟨a', x', b'⟩
    rw [hΨ, Matrix.reindex_apply, Matrix.submatrix_apply, ManyBody.placeAt_apply]
    have hiff : (∀ u : Fin 3, u ≠ 2 → (finThreeArrowEquiv α).symm (a, x, b) u =
        (finThreeArrowEquiv α).symm (a', x', b') u) ↔ a = a' ∧ x = x' :=
      ⟨fun h ↦ ⟨h 0 (by decide), h 1 (by decide)⟩,
        fun ⟨ha, hx⟩ u hu ↦ by fin_cases u <;> simp_all [finThreeArrowEquiv]⟩
    have h2 : (finThreeArrowEquiv α).symm (a, x, b) 2 = b := rfl
    have h2' : (finThreeArrowEquiv α).symm (a', x', b') 2 = b' := rfl
    rw [h2, h2', TripartiteDecorrelation.liftB, Matrix.rightKroneckerEmbed_apply,
      Matrix.kroneckerMap_apply, Matrix.rightKroneckerEmbed_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.one_apply]
    by_cases h : a = a' ∧ x = x'
    · rw [ite_eq_left h.1, ite_eq_left h.2, ite_eq_left (hiff.mpr h), one_mul, one_mul]
    · rw [ite_eq_right (mt hiff.mp h)]
      by_cases ha : a = a'
      · have hx : x ≠ x' := fun hx ↦ h ⟨ha, hx⟩
        rw [ite_eq_left ha, ite_eq_right hx, zero_mul, mul_zero]
      · rw [ite_eq_right ha, zero_mul]
  constructor
  · intro hdec Oa Ob
    have h0 := hdec
      (Oa.submatrix (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 0).symm
        (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 0).symm)
      (Ob.submatrix (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 2).symm
        (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 2).symm)
    rw [hA, hB, ← ManyBody.place_siteEquiv_eq_placeAt, ← ManyBody.place_siteEquiv_eq_placeAt] at h0
    have hsub0 : (Oa.submatrix (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 0).symm
        (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 0).symm).submatrix
        (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 0)
        (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 0) = Oa := by ext r c; simp
    have hsub2 : (Ob.submatrix (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 2).symm
        (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 2).symm).submatrix
        (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 2)
        (ManyBody.siteEquiv (fun _ : Fin 3 ↦ α) 2) = Ob := by ext r c; simp
    rw [hsub0, hsub2, ← hΨ, ← map_one Ψ, ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      map_eq_zero_iff Ψ Ψ.injective] at h0
    exact h0
  · intro hdec Oa Ob
    rw [hA, hB, ← ManyBody.place_siteEquiv_eq_placeAt, ← ManyBody.place_siteEquiv_eq_placeAt,
      ← hΨ, ← map_one Ψ, ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      map_eq_zero_iff Ψ Ψ.injective]
    exact hdec _ _

/-- An injective MPS tensor whose overlapping two-site canonical parent
interactions commute has an explicit self-adjoint tripartite commuting parent
Hamiltonian on `{0}`, `{1}`, `{2}` for \(P_{G_3(A)}\).

Source: arXiv:1606.00608, Appendix D.2, Definition D.2, lines 2205--2218. -/
theorem hasCommutingParentHamiltonian_threeSiteGroundSpaceProjection_of_overlapping
    {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    (hComm : HasOverlappingTwoSiteCommutation (parentInteraction A 2) (parentInteraction A 2)) :
    ManyBody.HasCommutingParentHamiltonian ({0} : Finset (Fin 3)) {2}
      (threeSiteGroundSpaceProjection A) := by
  refine ⟨threeSiteParentInteraction A, isStarProjection_threeSiteParentInteraction_term A, ?_,
    zeroSpace_threeSiteParentInteraction hA⟩
  change ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α) _ _ *
      ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α) _ _ =
    ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α) _ _ *
      ManyBody.placeAlong (X := fun _ : Fin 3 ↦ α) _ _
  rw [placeAlong_ringWindow_three_zero_toMatrix', placeAlong_ringWindow_three_one_toMatrix',
    ← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul, hComm.commute_lifts]

/-- An injective MPS tensor satisfying `IsNNCPH A 3` has an explicit
self-adjoint tripartite commuting parent Hamiltonian for \(P_{G_3(A)}\).

Source: arXiv:1606.00608, Definition 3.9 and Definition D.2, lines 517--524
and 2205--2218. -/
theorem hasCommutingParentHamiltonian_threeSiteGroundSpaceProjection_of_isNNCPH
    {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A) (hNNCPH : IsNNCPH A 3) :
    ManyBody.HasCommutingParentHamiltonian ({0} : Finset (Fin 3)) {2}
      (threeSiteGroundSpaceProjection A) := by
  refine ⟨threeSiteParentInteraction A, isStarProjection_threeSiteParentInteraction_term A, ?_,
    zeroSpace_threeSiteParentInteraction hA⟩
  rw [Commute, SemiconjBy, threeSiteParentInteraction_term_zero_eq_ring,
    threeSiteParentInteraction_term_one_eq_ring]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_mul, Matrix.toLin'_apply', Matrix.mulVecLin_mul]
  exact hNNCPH 0 1

/-- The three-site ground-space projection is the product of the two
complementary local ground-space projections \(1 - h_{AX}\) and \(1 - h_{XB}\)
in either order.

Source: arXiv:1606.00608, Appendix D.2, equation `arrggg`, lines 2279--2289. -/
theorem threeSiteGroundSpaceProjection_eq_mul_of_overlapping
    {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    (hComm : HasOverlappingTwoSiteCommutation (parentInteraction A 2) (parentInteraction A 2)) :
    (1 - (threeSiteParentInteraction A).term 0) * (1 - (threeSiteParentInteraction A).term 1) =
        threeSiteGroundSpaceProjection A ∧
      (1 - (threeSiteParentInteraction A).term 1) * (1 - (threeSiteParentInteraction A).term 0) =
        threeSiteGroundSpaceProjection A := by
  have hcomm : Commute ((threeSiteParentInteraction A).term 0)
      ((threeSiteParentInteraction A).term 1) := by
    rw [Commute, SemiconjBy, term_zero_eq_placeAlong, term_one_eq_placeAlong,
      placeAlong_ringWindow_three_zero_toMatrix', placeAlong_ringWindow_three_one_toMatrix',
      ← LinearMap.toMatrix'_mul, ← LinearMap.toMatrix'_mul, hComm.commute_lifts]
  exact ManyBody.HasCommutingParentHamiltonian.eq_mul
    (isStarProjection_threeSiteGroundSpaceProjection A)
    (isStarProjection_threeSiteParentInteraction_term A) hcomm
    (zeroSpace_threeSiteParentInteraction hA)

/-- Direct application of `ManyBody.hasCommutingParentHamiltonian_iff_isDecorrelated`:
for an injective MPS tensor with commuting overlapping two-site parent
interactions, the outer sites `{0}` and `{2}` are decorrelated in \(P_{G_3(A)}\).

Source: arXiv:1606.00608, Appendix D.2, Proposition D.3, lines 2221--2289. -/
theorem isDecorrelated_threeSiteGroundSpaceProjection_of_overlapping
    {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    (hComm : HasOverlappingTwoSiteCommutation (parentInteraction A 2) (parentInteraction A 2)) :
    TripartiteDecorrelation.IsDecorrelated
      (Matrix.reindex
        (ManyBody.tripartiteEquiv (fun _ : Fin 3 ↦ α) disjoint_zero_two_fin3)
        (ManyBody.tripartiteEquiv (fun _ : Fin 3 ↦ α) disjoint_zero_two_fin3)
        (threeSiteGroundSpaceProjection A)) :=
  (ManyBody.hasCommutingParentHamiltonian_iff_isDecorrelated (X := fun _ : Fin 3 ↦ α)
    disjoint_zero_two_fin3 (isStarProjection_threeSiteGroundSpaceProjection A)).mp
    (hasCommutingParentHamiltonian_threeSiteGroundSpaceProjection_of_overlapping hA hComm)

/-- Explicit site-operator decorrelation of sites `0` and `2` in \(P_{G_3(A)}\):
\(P_{G_3(A)} O_0 (\Id - P_{G_3(A)}) O_2 P_{G_3(A)} = 0\).

Source: arXiv:1606.00608, Appendix D.2, Definition D.1 and Proposition D.3,
lines 2187--2289. -/
theorem threeSiteGroundSpaceProjection_placeAt_zero_two_eq_zero_of_overlapping
    {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    (hComm : HasOverlappingTwoSiteCommutation (parentInteraction A 2) (parentInteraction A 2))
    (Oa Ob : Matrix α α ℂ) :
    threeSiteGroundSpaceProjection A * ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 0 Oa *
        (1 - threeSiteGroundSpaceProjection A) * ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 2 Ob *
        threeSiteGroundSpaceProjection A = 0 := by
  have hdec := (ManyBody.isDecorrelated_reindex_iff (X := fun _ : Fin 3 ↦ α)
    disjoint_zero_two_fin3).mp
    (isDecorrelated_threeSiteGroundSpaceProjection_of_overlapping hA hComm)
  rw [← ManyBody.place_siteEquiv_eq_placeAt, ← ManyBody.place_siteEquiv_eq_placeAt]
  exact hdec _ _

/-- Ground-vector decorrelation for all \(\varphi, \varphi' \in G_3(A)\):
\(\langle \varphi, O_0 (\Id - P_{G_3(A)}) O_2 \varphi' \rangle = 0\).

Source: arXiv:1606.00608, Appendix D.2, equation `decorr`, lines 2194--2198. -/
theorem inner_groundSpace_placeAt_zero_two_eq_zero_of_overlapping
    {A : MPTensor α (Fin D)} (hA : Kraus.IsInjective A)
    (hComm : HasOverlappingTwoSiteCommutation (parentInteraction A 2) (parentInteraction A 2))
    (Oa Ob : Matrix α α ℂ)
    {φ φ' : EuclideanSpace ℂ (Fin 3 → α)}
    (hφ : WithLp.ofLp φ ∈ groundSpace A 3) (hφ' : WithLp.ofLp φ' ∈ groundSpace A 3) :
    ⟪φ, Matrix.toEuclideanLin
      (ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 0 Oa *
        (1 - threeSiteGroundSpaceProjection A) *
        ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 2 Ob) φ'⟫_ℂ = 0 := by
  set P := threeSiteGroundSpaceProjection A with hPdef
  have hPφ : Matrix.toEuclideanLin P φ = φ := by
    rw [hPdef, threeSiteGroundSpaceProjection, Submodule.toEuclideanLin_starProjectionMatrix]
    exact Submodule.starProjection_eq_self_iff.mpr ((mem_map_groundSpace_iff A 3 φ).mpr hφ)
  have hPφ' : Matrix.toEuclideanLin P φ' = φ' := by
    rw [hPdef, threeSiteGroundSpaceProjection, Submodule.toEuclideanLin_starProjectionMatrix]
    exact Submodule.starProjection_eq_self_iff.mpr ((mem_map_groundSpace_iff A 3 φ').mpr hφ')
  have hPherm : P.IsHermitian := (isStarProjection_threeSiteGroundSpaceProjection A).isSelfAdjoint
  calc
    ⟪φ, Matrix.toEuclideanLin (ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 0 Oa *
        (1 - P) * ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 2 Ob) φ'⟫_ℂ
      = ⟪Matrix.toEuclideanLin P φ, Matrix.toEuclideanLin
          (ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 0 Oa * (1 - P) *
            ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 2 Ob) (Matrix.toEuclideanLin P φ')⟫_ℂ := by
        rw [hPφ, hPφ']
    _ = ⟪φ, Matrix.toEuclideanLin
          (P * ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 0 Oa * (1 - P) *
            ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 2 Ob * P) φ'⟫_ℂ := by
        rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr hPherm φ,
          ← Matrix.toEuclideanLin_mul_apply, ← Matrix.toEuclideanLin_mul_apply]
        simp only [Matrix.mul_assoc]
    _ = 0 := by
        rw [threeSiteGroundSpaceProjection_placeAt_zero_two_eq_zero_of_overlapping hA hComm Oa Ob,
          map_zero, LinearMap.zero_apply, inner_zero_right]

/-! ### Appendix B structural data and RFP applications -/

/-- An Appendix B structural datum directly supplies an explicit self-adjoint
tripartite commuting parent Hamiltonian (`ManyBody.HasCommutingParentHamiltonian`)
for \(P_{G_3(A)}\) on any finite alphabet `α`.

Source: arXiv:1606.00608, Theorem 3.11 and Definition D.2, lines 543--578
and 2205--2218. -/
theorem AppendixBStructuralData.hasCommutingParentHamiltonian
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) :
    ManyBody.HasCommutingParentHamiltonian ({0} : Finset (Fin 3)) {2}
      (threeSiteGroundSpaceProjection A) :=
  hasCommutingParentHamiltonian_threeSiteGroundSpaceProjection_of_overlapping
    hStruct.isInjective hStruct.hasOverlappingTwoSiteCommutation_parentInteraction

/-- Direct tripartite decorrelation of \(P_{G_3(A)}\) for any tensor with
Appendix B structural data, via `ManyBody.hasCommutingParentHamiltonian_iff_isDecorrelated`.

Source: arXiv:1606.00608, Theorem 3.11 and Proposition D.3, lines 543--578
and 2221--2289. -/
theorem AppendixBStructuralData.isDecorrelated
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) :
    TripartiteDecorrelation.IsDecorrelated
      (Matrix.reindex
        (ManyBody.tripartiteEquiv (fun _ : Fin 3 ↦ α) disjoint_zero_two_fin3)
        (ManyBody.tripartiteEquiv (fun _ : Fin 3 ↦ α) disjoint_zero_two_fin3)
        (threeSiteGroundSpaceProjection A)) :=
  isDecorrelated_threeSiteGroundSpaceProjection_of_overlapping
    hStruct.isInjective hStruct.hasOverlappingTwoSiteCommutation_parentInteraction

/-- Observable decorrelation in `α × (α × α)` coordinates for any tensor with
Appendix B structural data.

Source: arXiv:1606.00608, Definition D.1 and Proposition D.3, lines 2187--2289. -/
theorem AppendixBStructuralData.isObservableDecorrelated_finThreeArrowEquiv
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) :
    TripartiteDecorrelation.IsObservableDecorrelated
      (Matrix.reindex (finThreeArrowEquiv α) (finThreeArrowEquiv α)
        (threeSiteGroundSpaceProjection A)) :=
  TripartiteDecorrelation.isObservableDecorrelated_iff.mpr
    (isDecorrelated_reindex_finThreeArrowEquiv_iff.mpr hStruct.isDecorrelated)

/-- Three-site MPS vector decorrelation (`eq:decorr`) for any tensor with
Appendix B structural data.

Source: arXiv:1606.00608, Appendix D.2, equation `decorr`, lines 2194--2203. -/
theorem AppendixBStructuralData.inner_mpv_placeAt_zero_two_eq_zero
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A)
    (Oa Ob : Matrix α α ℂ) :
    ⟪WithLp.toLp 2 (mpv A : NSiteSpace α 3),
      Matrix.toEuclideanLin
        (ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 0 Oa *
          (1 - threeSiteGroundSpaceProjection A) *
          ManyBody.placeAt (X := fun _ : Fin 3 ↦ α) 2 Ob)
        (WithLp.toLp 2 (mpv A : NSiteSpace α 3))⟫_ℂ = 0 :=
  inner_groundSpace_placeAt_zero_two_eq_zero_of_overlapping
    hStruct.isInjective hStruct.hasOverlappingTwoSiteCommutation_parentInteraction Oa Ob
    (mpv_mem_groundSpace A 3) (mpv_mem_groundSpace A 3)

/-- A normal left-canonical RFP tensor admits an explicit self-adjoint
tripartite commuting parent Hamiltonian for \(P_{G_3(A)}\) via
`AppendixBStructuralData.ofRFP`.

Source: arXiv:1606.00608, Theorem 3.10, Theorem 3.11, and Definition D.2,
lines 534--578 and 2205--2218. -/
theorem hasCommutingParentHamiltonian_threeSiteGroundSpaceProjection_of_rfp_leftCanonical
    (A : MPTensor α (Fin D)) [NeZero D]
    (hNT : Kraus.IsNormal A) (hRFP : IsTransferIdempotent A)
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1) :
    ManyBody.HasCommutingParentHamiltonian ({0} : Finset (Fin 3)) {2}
      (threeSiteGroundSpaceProjection A) :=
  (AppendixBStructuralData.ofRFP A hNT hRFP hLeft).hasCommutingParentHamiltonian

/-- A normal left-canonical RFP tensor has decorrelated outer sites `{0}` and
`{2}` in \(P_{G_3(A)}\).

Source: arXiv:1606.00608, Theorem 3.10, Theorem 3.11, and Proposition D.3,
lines 534--578 and 2221--2289. -/
theorem isDecorrelated_threeSiteGroundSpaceProjection_of_rfp_leftCanonical
    (A : MPTensor α (Fin D)) [NeZero D]
    (hNT : Kraus.IsNormal A) (hRFP : IsTransferIdempotent A)
    (hLeft : ∑ i : α, (A i)ᴴ * A i = 1) :
    TripartiteDecorrelation.IsDecorrelated
      (Matrix.reindex
        (ManyBody.tripartiteEquiv (fun _ : Fin 3 ↦ α) disjoint_zero_two_fin3)
        (ManyBody.tripartiteEquiv (fun _ : Fin 3 ↦ α) disjoint_zero_two_fin3)
        (threeSiteGroundSpaceProjection A)) :=
  (AppendixBStructuralData.ofRFP A hNT hRFP hLeft).isDecorrelated

omit [DecidableEq α] in
private theorem isTransferIdempotent_of_gaugeEquiv {A B : MPTensor α (Fin D)}
    (hGauge : GaugeEquiv A B) (hRFP : IsTransferIdempotent A) :
    IsTransferIdempotent B := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  obtain ⟨X, hX⟩ := hGauge
  have hGauge' : GaugeEquiv (Kraus.reindexPhysical e A) (Kraus.reindexPhysical e B) :=
    ⟨X, fun i ↦ hX (e i)⟩
  have hRFP' : IsTransferIdempotent (Kraus.reindexPhysical e A) := by
    simpa only [IsTransferIdempotent, Kraus.transferMap_reindexPhysical_equiv] using hRFP
  simpa only [IsTransferIdempotent, Kraus.transferMap_reindexPhysical_equiv] using
    hGauge'.isTransferIdempotent_iff.mp hRFP'

/-- Any normal RFP tensor (without left-canonical gauge restriction, on any
finite alphabet `α`) admits an explicit self-adjoint tripartite commuting
parent Hamiltonian for \(P_{G_3(A)}\).

Source: arXiv:1606.00608, Theorem 3.10, Theorem 3.11, and Definition D.2,
lines 534--578 and 2205--2218. -/
theorem hasCommutingParentHamiltonian_threeSiteGroundSpaceProjection_of_rfp
    (A : MPTensor α (Fin D)) (hRFP : IsTransferIdempotent A) (hNT : IsNormalTensor A) :
    ManyBody.HasCommutingParentHamiltonian ({0} : Finset (Fin 3)) {2}
      (threeSiteGroundSpaceProjection A) := by
  have : NeZero D := ⟨hNT.bondDim_ne_zero⟩
  obtain ⟨σ, _hσ, _hσfix, hLeft, hGauge, _hPrim, _hIrr⟩ := hNT.exists_tpGauge
  have hRFP' := isTransferIdempotent_of_gaugeEquiv hGauge hRFP
  have hNormal' := isNormal_of_gaugeEquiv hNT.isNormal hGauge
  have hP : threeSiteGroundSpaceProjection (Kraus.tpGauge (ι := α) (D := D) A σ) =
      threeSiteGroundSpaceProjection A := by
    rw [threeSiteGroundSpaceProjection_eq_one_sub_parentInteraction,
      threeSiteGroundSpaceProjection_eq_one_sub_parentInteraction,
      hGauge.parentInteraction_eq 3]
  rw [← hP]
  exact hasCommutingParentHamiltonian_threeSiteGroundSpaceProjection_of_rfp_leftCanonical
    (Kraus.tpGauge (ι := α) (D := D) A σ) hNormal' hRFP' hLeft

/-- Any normal RFP tensor has decorrelated outer sites `{0}` and `{2}` in
\(P_{G_3(A)}\) (Proposition D.3).

Source: arXiv:1606.00608, Theorem 3.10, Theorem 3.11, and Proposition D.3,
lines 534--578 and 2221--2289. -/
theorem isDecorrelated_threeSiteGroundSpaceProjection_of_rfp
    (A : MPTensor α (Fin D)) (hRFP : IsTransferIdempotent A) (hNT : IsNormalTensor A) :
    TripartiteDecorrelation.IsDecorrelated
      (Matrix.reindex
        (ManyBody.tripartiteEquiv (fun _ : Fin 3 ↦ α) disjoint_zero_two_fin3)
        (ManyBody.tripartiteEquiv (fun _ : Fin 3 ↦ α) disjoint_zero_two_fin3)
        (threeSiteGroundSpaceProjection A)) :=
  (ManyBody.hasCommutingParentHamiltonian_iff_isDecorrelated (X := fun _ : Fin 3 ↦ α)
    disjoint_zero_two_fin3 (isStarProjection_threeSiteGroundSpaceProjection A)).mp
    (hasCommutingParentHamiltonian_threeSiteGroundSpaceProjection_of_rfp A hRFP hNT)

/-- Any normal RFP tensor satisfies observable decorrelation (Definition D.1)
on `α × (α × α)` for \(P_{G_3(A)}\).

Source: arXiv:1606.00608, Theorem 3.10, Definition D.1, and Proposition D.3,
lines 534--578 and 2187--2289. -/
theorem isObservableDecorrelated_finThreeArrowEquiv_threeSiteGroundSpaceProjection_of_rfp
    (A : MPTensor α (Fin D)) (hRFP : IsTransferIdempotent A) (hNT : IsNormalTensor A) :
    TripartiteDecorrelation.IsObservableDecorrelated
      (Matrix.reindex (finThreeArrowEquiv α) (finThreeArrowEquiv α)
        (threeSiteGroundSpaceProjection A)) :=
  TripartiteDecorrelation.isObservableDecorrelated_iff.mpr
    (isDecorrelated_reindex_finThreeArrowEquiv_iff.mpr
      (isDecorrelated_threeSiteGroundSpaceProjection_of_rfp A hRFP hNT))

end MPSTensor
