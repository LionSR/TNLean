/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.ParentHamiltonian.BoundaryMap.PhysicalReindexProjection
import TNLean.MPS.ParentHamiltonian.Commuting.LocalSupportTransport
import TNLean.MPS.ParentHamiltonian.Commuting.OverlapReduction
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.RFP.AppendixBSupportProjectionCommutation
import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
import TNLean.MPS.Tensor.GroundSpace.UniqueGroundState

/-!
# Appendix B commutation on finite periodic chains

The Appendix B basic-vector form gives commutation of the two adjacent
length-two support projectors on a three-site window.  This file transports
that local equation around a periodic chain and obtains the finite-chain family
of commuting parent interactions used in the RFP-to-NNCPH direction.

The chain length is restricted to (N>2), exactly as in arXiv:1606.00608,
Theorem 3.10.  The case (N=2) is not part of the source statement: its two
cyclic windows traverse the same pair of sites in opposite orders.

## Ground spaces of nearest-neighbor parent Hamiltonians at a renormalization fixed point

For a single normal renormalization fixed-point tensor, the kernel of the
nearest-neighbor parent Hamiltonian on every periodic chain of length greater
than two is the line spanned by the corresponding matrix product vector.

### References

* Cirac--Perez-Garcia--Schuch--Verstraete, arXiv:1606.00608, Theorem 3.10,
  lines 534--541.
-/

open MPTensor
open scoped Matrix BigOperators

section

namespace MPSTensor

variable {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}

omit [DecidableEq α] in
/-- Any tensor admitting Appendix B structural data is one-site injective.

Source: arXiv:1606.00608, Theorem 3.11 and equation `eq:III_isometry`,
lines 543--555. -/
theorem AppendixBStructuralData.isInjective {A : MPTensor α (Fin D)}
    (hStruct : AppendixBStructuralData A) :
    Kraus.IsInjective A := by
  classical
  rw [Kraus.IsInjective, eq_top_iff]
  intro M _
  let Dinv : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun k ↦ (hStruct.Λ k : ℂ)⁻¹
  let Dmat : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun k ↦ (hStruct.Λ k : ℂ)
  let N : Matrix (Fin D) (Fin D) ℂ := Dinv * (hStruct.X⁻¹ * M * hStruct.X)
  let c : α → ℂ := fun i ↦ ∑ p : Fin D × Fin D, star (hStruct.U i p.1 p.2) * N p.1 p.2
  have hUsum : ∑ i : α, c i • hStruct.U i = N := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, c, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      ∑ p : Fin D × Fin D, ∑ i : α, star (hStruct.U i p.1 p.2) * N p.1 p.2 * hStruct.U i a b
        = ∑ p : Fin D × Fin D,
            (∑ i : α, star (hStruct.U i p.1 p.2) * hStruct.U i a b) * N p.1 p.2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ p : Fin D × Fin D, (if p = (a, b) then (1 : ℂ) else 0) * N p.1 p.2 :=
          Finset.sum_congr rfl fun p _ ↦ by rw [hStruct.hU_pair p (a, b)]
      _ = N a b := by simp
  have hDmul : Dmat * Dinv = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Dmat, Dinv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hStruct.hΛ_pos a).ne')]
    · simp [Dmat, Dinv, hab]
  have hXunit : IsUnit hStruct.X.det := isUnit_iff_ne_zero.mpr hStruct.hX_det
  have hAsum : ∑ i : α, c i • A i = M := by
    calc
      ∑ i : α, c i • A i
        = ∑ i : α, c i • (hStruct.X * Dmat * hStruct.U i * hStruct.X⁻¹) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hStruct.hA_eq i]
      _ = hStruct.X * Dmat * (∑ i : α, c i • hStruct.U i) * hStruct.X⁻¹ := by
          simp [Finset.mul_sum, Finset.sum_mul]
      _ = hStruct.X * ((Dmat * Dinv) * (hStruct.X⁻¹ * M * hStruct.X)) * hStruct.X⁻¹ := by
          rw [hUsum]; dsimp only [N]; simp only [Matrix.mul_assoc]
      _ = (hStruct.X * hStruct.X⁻¹) * M * (hStruct.X * hStruct.X⁻¹) := by
          rw [hDmul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = M := by rw [Matrix.mul_nonsing_inv _ hXunit, Matrix.one_mul, Matrix.mul_one]
  rw [← hAsum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private noncomputable def AppendixBStructuralData.reindexPhysical
    {β : Type*} [Fintype β] [DecidableEq β]
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) (e : β ≃ α) :
    AppendixBStructuralData (Kraus.reindexPhysical e A) where
  X := hStruct.X
  Λ := hStruct.Λ
  U := Kraus.reindexPhysical e hStruct.U
  hX_det := hStruct.hX_det
  hΛ_pos := hStruct.hΛ_pos
  hU_pair p q := by
    simpa [Kraus.reindexPhysical] using
      (e.sum_comp fun i ↦ star (hStruct.U i p.1 p.2) * hStruct.U i q.1 q.2).trans
        (hStruct.hU_pair p q)
  hA_eq i := hStruct.hA_eq (e i)

private def reindexNSiteEquiv {β : Type*} (e : β ≃ α) (N : ℕ) :
    NSiteSpace α N ≃ₗ[ℂ] NSiteSpace β N :=
  LinearEquiv.funCongrLeft ℂ ℂ (Equiv.arrowCongr (Equiv.refl (Fin N)) e)

omit [DecidableEq α] in
private theorem parentInteraction_reindexPhysical_equiv
    {β : Type*} [Fintype β] (e : β ≃ α) (A : MPTensor α (Fin D)) (N : ℕ) :
    parentInteraction (Kraus.reindexPhysical e A) N =
      (reindexNSiteEquiv e N).conj (parentInteraction A N) := by
  classical
  have hEuc := toEuclideanLin_toMatrix'_parentInteraction_reindexPhysical_equiv e A N
  apply LinearMap.ext; intro ψ; funext σ
  have hψ := congrArg (fun f : EuclideanSpace ℂ (Fin N → β) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin N → β) ↦ (f (WithLp.toLp 2 ψ)).ofLp σ) hEuc
  simp only [toEuclideanLin_toMatrix'_parentInteraction, LinearEquiv.conj_apply_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, physicalReindexLinearIsometryEquiv_apply_apply] at hψ
  have hsymm : (physicalReindexLinearIsometryEquiv e N).toLinearEquiv.symm (WithLp.toLp 2 ψ) =
      WithLp.toLp 2 ((reindexNSiteEquiv e N).symm ψ) := by
    apply PiLp.ext; intro τ
    have h := congrArg (fun w : EuclideanSpace ℂ (Fin N → β) ↦ w.ofLp (fun j ↦ e.symm (τ j)))
      ((physicalReindexLinearIsometryEquiv e N).toLinearEquiv.apply_symm_apply (WithLp.toLp 2 ψ))
    change ((physicalReindexLinearIsometryEquiv e N).toLinearEquiv.symm (WithLp.toLp 2 ψ)).ofLp
        (fun j ↦ e (e.symm (τ j))) = ψ (fun j ↦ e.symm (τ j)) at h
    simp only [Equiv.apply_symm_apply] at h
    exact h
  rw [hsymm] at hψ
  exact hψ

omit [Fintype α] [DecidableEq α] in
private theorem leftPairLift_conj_reindexNSiteEquiv
    {β : Type*} (e : β ≃ α) (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    leftPairLift ((reindexNSiteEquiv e 2).conj Q) =
      (reindexNSiteEquiv e 3).conj (leftPairLift Q) := by
  apply LinearMap.ext; intro ψ; funext σ
  change Q (fun ω ↦ ψ (replaceAXCfg σ (fun j ↦ e.symm (ω j)))) (fun j ↦ e (axPairCfg σ j)) =
    Q (fun ω ↦ ψ (fun k ↦ e.symm (replaceAXCfg (fun j ↦ e (σ j)) ω k)))
      (axPairCfg (fun j ↦ e (σ j)))
  have harg : (fun ω ↦ ψ (replaceAXCfg σ (fun j ↦ e.symm (ω j)))) =
      (fun ω ↦ ψ (fun k ↦ e.symm (replaceAXCfg (fun j ↦ e (σ j)) ω k))) := by
    funext ω; congr 1; funext k
    fin_cases k <;> simp [replaceAXCfg]
  have hpt : (fun j ↦ e (axPairCfg σ j)) = axPairCfg (fun j ↦ e (σ j)) := rfl
  rw [harg, hpt]

omit [Fintype α] [DecidableEq α] in
private theorem rightPairLift_conj_reindexNSiteEquiv
    {β : Type*} (e : β ≃ α) (Q : NSiteSpace α 2 →ₗ[ℂ] NSiteSpace α 2) :
    rightPairLift ((reindexNSiteEquiv e 2).conj Q) =
      (reindexNSiteEquiv e 3).conj (rightPairLift Q) := by
  apply LinearMap.ext; intro ψ; funext σ
  change Q (fun β' ↦ ψ (replaceXBCfg σ (fun j ↦ e.symm (β' j)))) (fun j ↦ e (xbPairCfg σ j)) =
    Q (fun β' ↦ ψ (fun k ↦ e.symm (replaceXBCfg (fun j ↦ e (σ j)) β' k)))
      (xbPairCfg (fun j ↦ e (σ j)))
  have harg : (fun β' ↦ ψ (replaceXBCfg σ (fun j ↦ e.symm (β' j)))) =
      (fun β' ↦ ψ (fun k ↦ e.symm (replaceXBCfg (fun j ↦ e (σ j)) β' k))) := by
    funext β'; congr 1; funext k
    fin_cases k <;> simp [replaceXBCfg]
  have hpt : (fun j ↦ e (xbPairCfg σ j)) = xbPairCfg (fun j ↦ e (σ j)) := rfl
  rw [harg, hpt]

omit [DecidableEq α] in
/-- For any finite physical alphabet `α`, an Appendix B structural datum gives
overlapping two-site commutation of the canonical parent interaction \(q_2(A)\).

Source: arXiv:1606.00608, Theorem 3.11 and Appendix B, lines 543--578. -/
theorem AppendixBStructuralData.hasOverlappingTwoSiteCommutation_parentInteraction
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) :
    HasOverlappingTwoSiteCommutation (parentInteraction A 2) (parentInteraction A 2) := by
  classical
  refine ⟨parentInteraction_idempotent A 2, parentInteraction_idempotent A 2, ?_⟩
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hcomm' := (hStruct.reindexPhysical e).hasOverlappingTwoSiteCommutation.commute_lifts
  rw [(hStruct.reindexPhysical e).appendixBQAXOnCoeffSpace_eq_parentInteraction,
    parentInteraction_reindexPhysical_equiv, leftPairLift_conj_reindexNSiteEquiv,
    rightPairLift_conj_reindexNSiteEquiv, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← LinearEquiv.conj_comp, ← LinearEquiv.conj_comp] at hcomm'
  exact (reindexNSiteEquiv e 3).conj.injective hcomm'

omit [DecidableEq α] in
/-- The canonical two-site parent interactions supplied by an Appendix B
structural datum over any finite physical alphabet satisfy the coefficient-space
analogues of the algebraic and kernel-intersection equations in Definition D.2 on
the three-site MPS ground space.

The two operators are the canonical parent interaction \(q_2(A)\), placed on
the \(AX\) and \(XB\) faces. One-site injectivity of \(A\) follows directly
from the Appendix B structural decomposition (`AppendixBStructuralData.isInjective`),
and overlapping commutation transports from `Fin (Fintype.card α)` to `α`
(`AppendixBStructuralData.hasOverlappingTwoSiteCommutation_parentInteraction`).
The remaining kernel equation is the standard three-site MPS intersection
property. Thus the two interactions are idempotent, their lifts commute, and
the intersection of their lifted kernels is \(G_3(A)\).

Source: arXiv:1606.00608, Theorem 3.11, lines 543--578, and Definition D.2,
lines 2205--2218. -/
theorem AppendixBStructuralData.hasAppendixD2ParentCommutingHamiltonian
    {A : MPTensor α (Fin D)} (hStruct : AppendixBStructuralData A) :
    HasAppendixD2ParentCommutingHamiltonian (groundSpace A 3)
      hStruct.appendixBQAXOnCoeffSpace hStruct.appendixBQAXOnCoeffSpace := by
  classical
  rw [hStruct.appendixBQAXOnCoeffSpace_eq_parentInteraction]
  exact
    { toHasOverlappingTwoSiteCommutation :=
        hStruct.hasOverlappingTwoSiteCommutation_parentInteraction
      kernel_intersection :=
        groundSpace_three_eq_adjacent_twoSite_parent_kernels hStruct.isInjective }

end MPSTensor

end

section

namespace MPSTensor

variable {d D : ℕ}

/-- The Appendix B structural datum gives commutation of adjacent translated
length-two parent interactions on every periodic chain of length (N>2).

Source: arXiv:1606.00608, Definition 3.9, source lines 517--524; Theorem 3.10,
source lines 534--540; and the structural characterization and basic-vector
form, source lines 543--578. -/
theorem AppendixBStructuralData.adjacent_twoSite_parentRingInteraction_terms_commute
    {A : MPSTensor d D} (hStruct : AppendixBStructuralData A)
    {N : ℕ} (hN : 2 < N) (i : Fin N) :
    haveI : NeZero N := ⟨by omega⟩;
    Matrix.toLin' ((parentRingInteraction A 2 N).term i) *
        Matrix.toLin' ((parentRingInteraction A 2 N).term (cyclicForwardSite i 1)) =
      Matrix.toLin' ((parentRingInteraction A 2 N).term (cyclicForwardSite i 1)) *
          Matrix.toLin' ((parentRingInteraction A 2 N).term i) :=
  parentRingInteraction_term_adjacent_twoSite_commute_of_threeSite_zero_one_commute
    (hStruct.term_two_three_zero_one_commute_of_overlapping
      hStruct.hasOverlappingTwoSiteCommutation)
    (by omega) i

/-- The Appendix B structural datum satisfies the nearest-neighbor commutation
equations on every periodic chain of length (N>2).

Source: arXiv:1606.00608, Definition 3.9, source lines 517--524; Theorem 3.10,
source lines 534--540; and the structural characterization and basic-vector
form, source lines 543--578. -/
theorem AppendixBStructuralData.isNNCPH
    {A : MPSTensor d D} (hStruct : AppendixBStructuralData A)
    {N : ℕ} (hN : 2 < N) :
    IsNNCPH A N :=
  isNNCPH_of_adjacent_twoSite_commute (le_of_lt hN)
    (hStruct.adjacent_twoSite_parentRingInteraction_terms_commute hN)

/-- A normal left-canonical renormalization fixed-point tensor has commuting
length-two parent interactions on every periodic chain of length (N>2).

This internalizes the commutation part of arXiv:1606.00608,
Theorem 3.10(i) implies (iii), in the left-canonical scope used by the proved
Appendix B structural theorem.  It does not use
an external commutation assumption and does not assert the ground-space
spanning clause of Definition 3.9.

**Scope restriction (left-canonical commutation):** The source theorem is stated
for tensors in canonical form.  This theorem assumes the left-canonical gauge
used by the proved Appendix B structural theorem.  The removal of this extra
hypothesis is recorded in
`docs/paper-gaps/cpsv16_nncph_ground_state_scope.tex`.

Source: arXiv:1606.00608, Theorem 3.10, source lines 534--540; structural
characterization and basic-vector form, source lines 543--578. -/
theorem rfp_implies_nncph_of_leftCanonical
    (A : MPSTensor d D) [NeZero D]
    (hRFP : IsTransferIdempotent A) (hNT : Kraus.IsNormal A) (hLeft : IsLeftCanonical A)
    (N : ℕ) (hN : 2 < N) :
    IsNNCPH A N :=
  (AppendixBStructuralData.ofRFP A hNT hRFP hLeft).isNNCPH hN

/-- A normal renormalization fixed-point tensor has commuting length-two parent
interactions on every periodic chain of length (N>2).

The normal-tensor hypothesis is the spectral-radius-one condition of
arXiv:1606.00608, lines 231--235.  Its positive Perron eigenvector gives a pure
virtual gauge into the left-canonical form at source lines 1058--1077.  Gauge
invariance of the RFP relation and of the canonical parent interactions then
reduces the result to `rfp_implies_nncph_of_leftCanonical`.

This proves the commutation part of arXiv:1606.00608, Theorem 3.10(i) implies
(iii), source lines 534--540 and proof line 1307.  The all-chain ground-space
spanning equation remains separate.

**Scope restriction (single normal tensor):** The source theorem is stated for
canonical-form tensors, which may contain several normal sectors and repeated
copies. This theorem treats one CPSV normal tensor. The extension to the full
canonical-form scope is documented in
`docs/paper-gaps/cpsv16_nncph_ground_state_scope.tex`. -/
theorem rfp_implies_nncph (A : MPSTensor d D)
    (hRFP : IsTransferIdempotent A) (hNT : IsNormalTensor A)
    (N : ℕ) (hN : 2 < N) :
    IsNNCPH A N := by
  have : NeZero D := ⟨hNT.bondDim_ne_zero⟩
  obtain ⟨σ, _hσ, _hσfix, hLeft, hGauge, _hPrim, _hIrr⟩ := hNT.exists_tpGauge
  have hRFP' : IsTransferIdempotent (Kraus.tpGauge (ι := Fin d) (D := D) A σ) :=
    hGauge.isTransferIdempotent_iff.mp hRFP
  have hNormal' : Kraus.IsNormal (Kraus.tpGauge (ι := Fin d) (D := D) A σ) :=
    isNormal_of_gaugeEquiv hNT.isNormal hGauge
  have hNN := rfp_implies_nncph_of_leftCanonical
    (Kraus.tpGauge (ι := Fin d) (D := D) A σ) hRFP' hNormal' hLeft N hN
  exact hGauge.symm.isNNCPH hNN

end MPSTensor

end

section

namespace MPSTensor

variable {d D : ℕ}

/-- For a single CPSV normal renormalization fixed-point tensor, the kernel of
the nearest-neighbor parent Hamiltonian is spanned, on every periodic chain of
length greater than two, by its matrix product vector.

Source: arXiv:1606.00608, Definition 3.9, lines 517--524, and Theorem 3.10,
lines 534--541.

**Scope restriction (single normal tensor):** The source theorem allows a
canonical-form tensor with several normal sectors and repeated copies. This
result treats the singleton family consisting of one normal tensor. See
`docs/paper-gaps/cpsv16_nncph_ground_state_scope.tex`. -/
theorem rfp_hasParentHamiltonianGroundSpaceSpanning_single
    (A : MPSTensor d D)
    (hRFP : IsTransferIdempotent A) (hNT : IsNormalTensor A) :
    HasParentHamiltonianGroundSpaceSpanning A 2 (fun _ : Fin 1 ↦ A) := by
  have : NeZero D := ⟨hNT.bondDim_ne_zero⟩
  intro N hN
  have hInj : Kraus.IsInjective A := rfp_nt_structural A hNT.isNormal hRFP
  rw [ker_hamiltonian_parentRingInteraction_eq_chainGroundSpace A (by omega) (by omega),
    chainGroundSpace_eq_mpvSubmodule hInj (by omega) (by omega) (by omega),
    ← iSup_mpvSubmodule_eq_bntMPSVectorSpan (fun _ : Fin 1 ↦ A) N]
  simp

/-- A single CPSV normal renormalization fixed-point tensor satisfies the
all-chain nearest-neighbor commuting parent-Hamiltonian ground-space condition.

Source: arXiv:1606.00608, Theorem 3.10, lines 534--541.

**Scope restriction (single normal tensor):** The source theorem allows a
canonical-form tensor with several normal sectors and repeated copies. This
result treats the singleton family consisting of one normal tensor. See
`docs/paper-gaps/cpsv16_nncph_ground_state_scope.tex`. -/
theorem rfp_implies_hasNNCPHGroundSpaces_single
    (A : MPSTensor d D)
    (hRFP : IsTransferIdempotent A) (hNT : IsNormalTensor A) :
    HasNNCPHGroundSpaces A (fun _ : Fin 1 ↦ A) := by
  have : NeZero D := ⟨hNT.bondDim_ne_zero⟩
  rw [hasNNCPHGroundSpaces_iff_forall_isNNCPH_and_groundSpaceSpanning]
  exact
    ⟨rfp_implies_nncph A hRFP hNT,
      rfp_hasParentHamiltonianGroundSpaceSpanning_single A hRFP hNT⟩

end MPSTensor

end
