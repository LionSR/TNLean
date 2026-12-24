/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Stationary.MinimalAuxiliaryAlgebra
public import TNLean.Algebra.InstanceShortcuts
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalParentGroundStateFace
public import TNLean.MPS.ParentHamiltonian.Stationary.GVBSBoundaryPresentation
import TNLean.MPS.ParentHamiltonian.Stationary.FaithfulParentFiniteGap
import TNLean.MPS.ParentHamiltonian.Stationary.FaithfulParentGroundStates
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalFaithfulSupport
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import QICLean.Channel.Peripheral.Spectrum.Conjugation
import TNLean.Algebra.OrthogonalSectors
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumIntervalSpaces
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicPrimitiveGroundSpace
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicSectorRepresentatives
import TNLean.MPS.ParentHamiltonian.Blocking.BlockedQuasiLocalFace
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockGroundSpaceOverlap
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockedGroundSpaceTransport
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalParentExpectation
import TNLean.MPS.ParentHamiltonian.Stationary.BoundaryLimitNormalization
import TNLean.MPS.ParentHamiltonian.Stationary.PeriodicTranslationAverage
import TNLean.QCA.QuasiLocal.BlockingIntervalCoordinates
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Exact purity characterization and minimal GVBS generators

This module combines the boundary-limit normalization of
`BoundaryLimitNormalization` with the minimal auxiliary-algebra theory of
`MinimalAuxiliaryAlgebra` to establish the exact purity characterization and
derive the faithful-generator hypotheses from a raw
GVBS boundary-limit presentation:

* `MPSTensor.isPureQuasiLocalState_iff_hasComplementaryFixedPointGap_of_isMinimalAuxiliaryDim`:
  for faithful left-canonical stationary generating data $(D, A, \rho)$ with
  `IsMinimalAuxiliaryDim A`, the generated quasi-local state is pure if and
  only if $(A, \rho)$ is primitive (`Kraus.HasComplementaryFixedPointGap A ρ`).
* `MPSTensor.exists_minimal_faithful_generators_of_isGVBSBoundaryLimit`:
  every raw translation-invariant GVBS boundary-limit state of bond dimension
  $k$ admits minimal faithful left-canonical stationary generating data
  $(D', A', \rho')$ with $0 < D' \le k$, `IsMinimalAuxiliaryDim A'`, and
  normalized GVBS data satisfying (3.2a), (3.2b), and (3.5).
* `MPSTensor.exists_local_support_and_density_of_isGVBSBoundaryLimit`:
  discharges the local density-support identification of
  `LocalFaithfulSupport` directly from a general raw GVBS boundary limit.
* `MPSTensor.exists_primitive_minimal_generators_of_isPure_isGVBSBoundaryLimit`:
  for a pure translation-invariant GVBS boundary-limit state, produces minimal
  faithful primitive generating data with $\mathcal{A} = M_{D'}(\mathbb{C})$
  and unique trace-one stationary density.
* `MPSTensor.exists_parent_interaction_and_gaps_of_isGVBSBoundaryLimit`:
  directly discharges the parent interaction, exact open kernels, zero-energy
  ground-state face membership, uniform finite-volume gap, and infinite-volume
  commutator gap of `FaithfulParentFiniteGap` from a raw GVBS boundary limit.

Source: Fannes--Nachtergaele--Werner (1992), Lemma 3.5, Proposition 3.7, and
Proposition 5.9; Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations
(3.1)--(3.5), lines 1387--1484, and Section 4, lines 1703--1738.
-/

@[expose] public section

open MPTensor SpinChain Filter
open ManyBody.Interaction (chainTranslates)
open scoped Matrix BigOperators ComplexOrder MatrixOrder Topology

namespace MPSTensor

variable {d k D : ℕ}

/-! ## Unitary transport of period-one irreducibility and gauge-phase blocks -/

private lemma isPeriodic_one_of_unitary_intertwine [NeZero D] {D₀ : ℕ} [NeZero D₀]
    {A : MPSTensor d D} {B : MPSTensor d D₀} (hA_TP : IsLeftCanonical A)
    (hB : IsPeriodic 1 B) (V : Matrix (Fin D) (Fin D₀) ℂ)
    (hV₁ : Vᴴ * V = 1) (hV₂ : V * Vᴴ = 1) (hInt : ∀ s, A s * V = V * B s) :
    IsPeriodic 1 A := by
  have hAeq (s : Fin d) : A s = V * B s * Vᴴ := by
    rw [← hInt s, Matrix.mul_assoc, hV₂, Matrix.mul_one]
  let e : Matrix (Fin D₀) (Fin D₀) ℂ ≃ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    { toFun := fun X => V * X * Vᴴ
      invFun := fun Y => Vᴴ * Y * V
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      left_inv := fun X => by
        calc
          Vᴴ * (V * X * Vᴴ) * V = (Vᴴ * V) * X * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hV₁, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun Y => by
        calc
          V * (Vᴴ * Y * V) * Vᴴ = (V * Vᴴ) * Y * (V * Vᴴ) := by simp only [Matrix.mul_assoc]
          _ = Y := by rw [hV₂, Matrix.one_mul, Matrix.mul_one] }
  have hConj : Kraus.mapLM A = e.conj (Kraus.mapLM B) := by
    apply LinearMap.ext; intro Y
    change Kraus.map A Y = V * Kraus.map B (Vᴴ * Y * V) * Vᴴ
    simp only [Kraus.map_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hAeq s]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hIrr : Kraus.IsIrreducibleFamily A := by
    rintro ⟨P, hPproj, hP0, hP1, hPinv⟩
    let Q := Vᴴ * P * V
    have hQproj : IsOrthogonalProjection Q := by
      refine ⟨?_, ?_⟩
      · change Qᴴ = Q
        dsimp only [Q]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hPproj.1.eq, Matrix.mul_assoc]
      · dsimp only [Q]
        calc
          Vᴴ * P * V * (Vᴴ * P * V) = Vᴴ * (P * (V * Vᴴ) * P) * V := by
            simp only [Matrix.mul_assoc]
          _ = Vᴴ * P * V := by rw [hV₂, Matrix.mul_one, hPproj.2]
    have hQ0 : Q ≠ 0 := fun h => hP0 <| by
      have h1 : V * Q * Vᴴ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
      calc
        P = (V * Vᴴ) * P * (V * Vᴴ) := by rw [hV₂, Matrix.one_mul, Matrix.mul_one]
        _ = V * Q * Vᴴ := by dsimp only [Q]; simp only [Matrix.mul_assoc]
        _ = 0 := h1
    have hQ1 : Q ≠ 1 := fun h => hP1 <| by
      have h1 : V * Q * Vᴴ = 1 := by rw [h, Matrix.mul_one, hV₂]
      calc
        P = (V * Vᴴ) * P * (V * Vᴴ) := by rw [hV₂, Matrix.one_mul, Matrix.mul_one]
        _ = V * Q * Vᴴ := by dsimp only [Q]; simp only [Matrix.mul_assoc]
        _ = 1 := h1
    have hQinv : ∀ s, (1 - Q) * B s * Q = 0 := fun s => by
      have h1 : Vᴴ * ((1 - P) * A s * P) * V = (1 - Q) * B s * Q := by
        have h1Q : 1 - Q = Vᴴ * (1 - P) * V := by
          dsimp only [Q]
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV₁]
        rw [h1Q, hAeq s]
        calc
          Vᴴ * ((1 - P) * (V * B s * Vᴴ) * P) * V
              = (Vᴴ * (1 - P) * V) * B s * (Vᴴ * P * V) := by simp only [Matrix.mul_assoc]
          _ = Vᴴ * (1 - P) * V * B s * Q := rfl
      rw [← h1, hPinv s, Matrix.mul_zero, Matrix.zero_mul]
    exact hB.irreducible ⟨Q, hQproj, hQ0, hQ1, hQinv⟩
  refine ⟨hIrr, hA_TP, by decide, ?_⟩
  rw [hConj, peripheralEigenvalues_conj]
  exact hB.peripheral_eq

private lemma exists_unitary_isometry_of_gaugePhaseEquiv_eq {D₁ D₂ : ℕ}
    [NeZero D₁] [NeZero D₂] (A : MPSTensor d D)
    {B₁ : MPSTensor d D₁} {B₂ : MPSTensor d D₂}
    (hB₁_left : IsLeftCanonical B₁) (hB₂_left : IsLeftCanonical B₂)
    (hB₁_irr : Kraus.IsIrreducibleFamily B₁) (hB₂_irr : Kraus.IsIrreducibleFamily B₂)
    (V : Matrix (Fin D) (Fin D₂) ℂ) (hViso : Vᴴ * V = 1)
    (hVint : ∀ s, A s * V = V * B₂ s)
    (e : D₁ = D₂) (hG : GaugePhaseEquiv (e ▸ B₁) B₂) :
    ∃ (W : Matrix (Fin D) (Fin D₁) ℂ) (ζ : ℂ),
      Wᴴ * W = 1 ∧ W * Wᴴ = V * Vᴴ ∧ ‖ζ‖ = 1 ∧
      ∀ s : Fin d, A s * W = ζ • (W * B₁ s) := by
  subst e
  obtain ⟨U, ζ, hζ, hConj⟩ := exists_unitaryConj_gaugePhase_of_leftCanonical_irreducible
    hG hB₁_left hB₂_left hB₁_irr hB₂_irr
  let Um : Matrix (Fin D₁) (Fin D₁) ℂ := U
  have hUiso : Umᴴ * Um = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hUcoiso : Um * Umᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  refine ⟨V * Um, ζ, ?_, ?_, hζ, fun s => ?_⟩
  · calc
      (V * Um)ᴴ * (V * Um) = Umᴴ * (Vᴴ * V) * Um := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hViso, Matrix.mul_one, hUiso]
  · calc
      V * Um * (V * Um)ᴴ = V * (Um * Umᴴ) * Vᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hUcoiso, Matrix.mul_one]
  · have hBconj : B₂ s * Um = ζ • (Um * B₁ s) := by
      rw [hConj s, Matrix.smul_mul, Matrix.mul_assoc, hUiso, Matrix.mul_one]
    calc
      A s * (V * Um) = (A s * V) * Um := (Matrix.mul_assoc _ _ _).symm
      _ = V * (B₂ s * Um) := by rw [hVint s, Matrix.mul_assoc]
      _ = ζ • (V * Um * B₁ s) := by rw [hBconj, Matrix.mul_smul, Matrix.mul_assoc]

/-! ## Exact purity characterization under minimal auxiliary dimension -/

private theorem card_eq_one_of_pure_blocked_primitive_family
    [NeZero d] [NeZero D] {L sCard : ℕ} [NeZero L]
    (A : MPSTensor d D) {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef)
    (hTP : ∑ s, (A s)ᴴ * A s = 1) (hFix : Kraus.mapLM A ρ = ρ) (hTr : Matrix.trace ρ = 1)
    {sdim : Fin sCard → ℕ} [∀ i, NeZero (sdim i)]
    (Bflat : ∀ i : Fin sCard, MPTensor (Fin L → Fin d) (Fin (sdim i)))
    (ρflat : ∀ i : Fin sCard, Matrix (Fin (sdim i)) (Fin (sdim i)) ℂ)
    (hPflat : ∀ i, Kraus.HasComplementaryFixedPointGap (Bflat i) (ρflat i))
    (hρflat : ∀ i, (ρflat i).PosDef)
    (hBsep : BlocksNotGaugePhaseEquiv Bflat)
    (hJointA : ∀ N : ℕ,
      ((groundSpace (Kraus.block A L) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) =
        ((groundSpace (toTensorFromBlocks (μ := fun _ => 1) Bflat) N).map
          (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap))
    {i₀ : Fin sCard}
    (hi₀ : quasiLocalExpectation A hTP hρ.posSemidef hFix (by rw [hTr]; exact one_ne_zero) =
      quasiLocalBlockingFunctional (Fin d) L
        (quasiLocalExpectation (Bflat i₀) (hPflat i₀).norm (hPflat i₀).fixedPoint_psd
          (hPflat i₀).fixedPoint_is_fixed (hPflat i₀).trace_ne_zero)) :
    sCard = 1 := by
  classical
  have hSub : ∀ i₁ : Fin sCard, i₁ = i₀ := by
    intro i₁
    by_contra hne
    have hLeGS (N : ℕ) :
        ((groundSpace (Bflat i₁) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
        ((groundSpace (Bflat i₀) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
      let P₀ := groundSpaceProjectionMatrix (Bflat i₀) N
      let X := 1 - P₀
      have hXproj : IsStarProjection X :=
        (isStarProjection_groundSpaceProjectionMatrix (Bflat i₀) N).one_sub
      have hXsq : Xᴴ * X = X := by
        rw [show Xᴴ = X from hXproj.isSelfAdjoint.star_eq, hXproj.isIdempotentElem.eq]
      have hExpEq : observableInsertionExpectation (Kraus.block A L) ρ X =
          observableInsertionExpectation (Bflat i₀) (ρflat i₀) X := by
        have hObs := congrArg (fun f : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ =>
          f (quasiLocalBlocking (Fin d) L
            (quasiLocalIntervalObservable (Fin L → Fin d) 0 N X))) hi₀
        rw [quasiLocalBlockingFunctional_apply, StarAlgEquiv.symm_apply_apply,
          quasiLocalExpectation_quasiLocalIntervalObservable] at hObs
        have hBlkObs :
            quasiLocalBlocking (Fin d) L
              (quasiLocalIntervalObservable (Fin L → Fin d) 0 N X) =
            quasiLocalIntervalObservable (Fin d) 0 (N * L)
              (Matrix.reindex (Kraus.blockConfigEquiv (Fin d) N L)
                (Kraus.blockConfigEquiv (Fin d) N L) X) := by
          simpa only [quasiLocalIntervalObservable_apply, Matrix.reindex_apply, zero_mul] using
            (quasiLocalBlocking_quasiLocalIntervalObservable (Fin d) L 0 N X)
        rw [hBlkObs, quasiLocalExpectation_quasiLocalIntervalObservable] at hObs
        simpa [observableInsertionExpectation, physicalObservableTransfer_block_reindex] using hObs
      have hExp0 : observableInsertionExpectation (Bflat i₀) (ρflat i₀) X = 0 := by
        rw [← hXsq, observableInsertionExpectation_conjTranspose_mul_self_eq_zero_iff
          (Bflat i₀) (hρflat i₀) X]
        intro v hv
        change Matrix.toEuclideanCLM (n := Fin N → Fin L → Fin d) (𝕜 := ℂ) X v = 0
        dsimp only [X, P₀]
        rw [map_sub, map_one]
        simp only [groundSpaceProjectionMatrix, StarAlgEquiv.apply_symm_apply, sub_apply,
          one_apply_eq_self, Submodule.starProjection_eq_self_iff.mpr hv, sub_self]
      have hBlkLeKer :
          ((groundSpace (Kraus.block A L) N).map
              (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
            LinearMap.ker (Matrix.toEuclideanLin X) := by
        rw [← observableInsertionExpectation_conjTranspose_mul_self_eq_zero_iff
          (Kraus.block A L) hρ X, hXsq, hExpEq, hExp0]
      have hI1LeBlk :
          ((groundSpace (Bflat i₁) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
          ((groundSpace (Kraus.block A L) N).map
              (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
        rw [hJointA N, map_groundSpace_toTensorFromBlocks_eq_iSup _ Bflat (fun _ => one_ne_zero)]
        exact le_iSup (fun j => (groundSpace (Bflat j) N).map
          (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) i₁
      intro v hv
      have hvKer : Matrix.toEuclideanLin X v = 0 := hBlkLeKer (hI1LeBlk hv)
      have hvP : Matrix.toEuclideanCLM (n := Fin N → Fin L → Fin d) (𝕜 := ℂ) P₀ v = v := by
        have h0 : Matrix.toEuclideanCLM (n := Fin N → Fin L → Fin d) (𝕜 := ℂ) (1 - P₀) v = 0 :=
          hvKer
        rw [map_sub, map_one, sub_apply, one_apply_eq_self] at h0
        exact (sub_eq_zero.mp h0).symm
      exact Submodule.starProjection_eq_self_iff.mp (by
        simpa [P₀, groundSpaceProjectionMatrix] using hvP)
    have hEv := (hPflat i₁).eventually_norm_inner_map_groundSpace_le_of_inequivalent
      (hPflat i₀) (hρflat i₁) (hρflat i₀) (hBsep.forall_ne_transport i₁ i₀ hne)
      (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨N, hN⟩ := hEv.exists
    obtain ⟨σ, _hσpsd, hσtr, _hσrep, hσrange⟩ :=
      exists_local_density_range_eq_map_groundSpace (Bflat i₁) (hPflat i₁).norm (hρflat i₁) N
    have hNonBot : ((groundSpace (Bflat i₁) N).map
        (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≠ ⊥ := by
      intro hbot
      rw [← hσrange] at hbot
      have hσ0 : σ = 0 := by
        apply (Matrix.toEuclideanLin (n := Fin N → Fin L → Fin d) (𝕜 := ℂ)).injective
        apply LinearMap.ext; intro x
        have hx : Matrix.toEuclideanLin σ x ∈ LinearMap.range (Matrix.toEuclideanLin σ) := ⟨x, rfl⟩
        rw [hbot] at hx
        simpa only [map_zero, LinearMap.zero_apply, Submodule.mem_bot] using hx
      rw [hσ0, Matrix.trace_zero] at hσtr
      exact zero_ne_one hσtr
    obtain ⟨v, hvMem, hvNe⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNonBot
    have hbound := hN v hvMem v (hLeGS N hvMem)
    have hnormPos : 0 < ‖v‖ := norm_pos_iff.mpr hvNe
    have hinnerEq : ‖inner ℂ v v‖ = ‖v‖ * ‖v‖ := by simp [inner_self_eq_norm_sq_to_K, sq]
    rw [hinnerEq] at hbound
    nlinarith only [hbound, hnormPos]
  simpa using Fintype.card_eq_one_iff.mpr ⟨i₀, hSub⟩

private theorem single_block_proj_eq_one_of_common_isometries
    [NeZero d] [NeZero D] {r D₀ : ℕ} (hr : 0 < r) (hD₀pos : 0 < D₀)
    (A : MPSTensor d D) (B₀ : MPSTensor d D₀)
    {dim : Fin r → ℕ} (B : ∀ j : Fin r, MPSTensor d (dim j))
    (V : ∀ j : Fin r, Matrix (Fin D) (Fin (dim j)) ℂ)
    (hSum : (∑ j : Fin r, V j * (V j)ᴴ) = 1)
    (hInt : ∀ j s, A s * V j = V j * B j s)
    (hCoInt : ∀ j s, (V j)ᴴ * A s = B j s * (V j)ᴴ)
    (s₀ : Fin r) (W : Fin r → Matrix (Fin D) (Fin D₀) ℂ) (ζ : Fin r → ℂ)
    (hWiso : ∀ j, (W j)ᴴ * W j = 1) (hWproj : ∀ j, W j * (W j)ᴴ = V j * (V j)ᴴ)
    (hζ : ∀ j, ‖ζ j‖ = 1) (hWint : ∀ j s, A s * W j = ζ j • (W j * B₀ s))
    (hMin : IsMinimalAuxiliaryDim A) :
    V s₀ * (V s₀)ᴴ = 1 := by
  have hWsum : (∑ j : Fin r, W j * (W j)ᴴ) = 1 := by simp_rw [hWproj]; exact hSum
  have hWorth (i j : Fin r) (hij : i ≠ j) : (W i)ᴴ * W j = 0 :=
    Matrix.conjTranspose_mul_eq_zero_of_sum_eq_one hWiso hWsum hij
  let Φ : Matrix (Fin D₀) (Fin D₀) ℂ →⋆ₐ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    { toFun := fun X => ∑ j : Fin r, W j * X * (W j)ᴴ
      map_one' := by simp [hWsum]
      map_mul' := fun X Y => by
        symm
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_sum, Finset.sum_eq_single i]
        · calc
            W i * X * (W i)ᴴ * (W i * Y * (W i)ᴴ)
                = W i * X * ((W i)ᴴ * W i) * Y * (W i)ᴴ := by simp only [Matrix.mul_assoc]
            _ = W i * (X * Y) * (W i)ᴴ := by
                rw [hWiso i, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        · intro j _ hji
          calc
            W i * X * (W i)ᴴ * (W j * Y * (W j)ᴴ)
                = W i * X * ((W i)ᴴ * W j) * Y * (W j)ᴴ := by simp only [Matrix.mul_assoc]
            _ = 0 := by
                rw [hWorth i j hji.symm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      map_zero' := by simp
      map_add' := fun X Y => by
        simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, ← Finset.smul_sum, hWsum]
      map_star' := fun X => by
        change (∑ j : Fin r, W j * Xᴴ * (W j)ᴴ) = (∑ j : Fin r, W j * X * (W j)ᴴ)ᴴ
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] }
  have hAlgLe : observableGeneratedAlgebra A ≤ Φ.range := by
    rw [observableGeneratedAlgebra_eq_adjoin_word_products, StarAlgebra.adjoin_le_iff]
    rintro M ⟨n, w, w', rfl⟩
    refine ⟨(Kraus.evalWord B₀ (List.ofFn w))ᴴ * Kraus.evalWord B₀ (List.ofFn w'), ?_⟩
    have hWordW (j : Fin r) (u : List (Fin d)) :
        Kraus.evalWord A u * W j = (ζ j) ^ u.length • (W j * Kraus.evalWord B₀ u) := by
      induction u with
      | nil => simp [Kraus.evalWord_nil]
      | cons s u ih =>
        rw [Kraus.evalWord_cons, Kraus.evalWord_cons, List.length_cons, pow_succ,
          Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, hWint j s,
          Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    have hStarMul (j : Fin r) : star (ζ j) * ζ j = 1 := by
      have h := Complex.mul_conj (ζ j)
      rw [mul_comm, Complex.normSq_eq_norm_sq, hζ j, one_pow] at h
      simpa [Complex.star_def] using h
    have hGenW (j : Fin r) :
        (Kraus.evalWord A (List.ofFn w))ᴴ * Kraus.evalWord A (List.ofFn w') * W j =
          W j * ((Kraus.evalWord B₀ (List.ofFn w))ᴴ * Kraus.evalWord B₀ (List.ofFn w')) := by
      have hCommW (s : Fin d) : (A s)ᴴ * W j = star (ζ j) • (W j * (B₀ s)ᴴ) := by
        have h1 : (V j * (V j)ᴴ) * A s = A s * (V j * (V j)ᴴ) := by
          rw [Matrix.mul_assoc, hCoInt j s, ← Matrix.mul_assoc, ← hInt j s, Matrix.mul_assoc]
        have h2 : (W j)ᴴ * A s = ζ j • (B₀ s * (W j)ᴴ) := by
          have h3 := congrArg (fun M => (W j)ᴴ * M) h1.symm
          rw [← hWproj j] at h3
          have h4 : (W j)ᴴ * A s * (W j * (W j)ᴴ) = (W j)ᴴ * A s := by
            calc
              (W j)ᴴ * A s * (W j * (W j)ᴴ)
                  = ((W j)ᴴ * W j) * (W j)ᴴ * A s := by simpa only [Matrix.mul_assoc] using h3
              _ = (W j)ᴴ * A s := by rw [hWiso j, Matrix.one_mul]
          calc
            (W j)ᴴ * A s = (W j)ᴴ * (A s * W j) * (W j)ᴴ := by
              rw [← h4]; simp only [Matrix.mul_assoc]
            _ = ζ j • (B₀ s * (W j)ᴴ) := by
              rw [hWint j s, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
                hWiso j, Matrix.one_mul]
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_smul] using congrArg Matrix.conjTranspose h2
      have hAdjWord (u : List (Fin d)) :
          (Kraus.evalWord A u)ᴴ * W j =
            (star (ζ j)) ^ u.length • (W j * (Kraus.evalWord B₀ u)ᴴ) := by
        induction u with
        | nil => simp [Kraus.evalWord_nil]
        | cons s u ih =>
          rw [Kraus.evalWord_cons, Kraus.evalWord_cons, List.length_cons, pow_succ',
            Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
            hCommW s, Matrix.mul_smul, ← Matrix.mul_assoc, ih, Matrix.smul_mul,
            smul_smul, Matrix.mul_assoc]
      calc
        (Kraus.evalWord A (List.ofFn w))ᴴ * Kraus.evalWord A (List.ofFn w') * W j
            = (Kraus.evalWord A (List.ofFn w))ᴴ * (Kraus.evalWord A (List.ofFn w') * W j) :=
              Matrix.mul_assoc _ _ _
        _ = (ζ j) ^ n • ((Kraus.evalWord A (List.ofFn w))ᴴ * W j *
              Kraus.evalWord B₀ (List.ofFn w')) := by
              rw [hWordW j (List.ofFn w'), List.length_ofFn, Matrix.mul_smul, Matrix.mul_assoc]
        _ = ((star (ζ j) * ζ j) ^ n) •
              (W j * ((Kraus.evalWord B₀ (List.ofFn w))ᴴ * Kraus.evalWord B₀ (List.ofFn w'))) := by
              rw [hAdjWord (List.ofFn w), List.length_ofFn, Matrix.smul_mul, smul_smul,
                mul_comm ((ζ j) ^ n), ← mul_pow, Matrix.mul_assoc]
        _ = W j * ((Kraus.evalWord B₀ (List.ofFn w))ᴴ * Kraus.evalWord B₀ (List.ofFn w')) := by
              rw [hStarMul j, one_pow, one_smul]
    change (∑ j : Fin r, W j * ((Kraus.evalWord B₀ (List.ofFn w))ᴴ *
      Kraus.evalWord B₀ (List.ofFn w')) * (W j)ᴴ) =
      (Kraus.evalWord A (List.ofFn w))ᴴ * Kraus.evalWord A (List.ofFn w')
    calc
      _ = ∑ j : Fin r,
            ((Kraus.evalWord A (List.ofFn w))ᴴ * Kraus.evalWord A (List.ofFn w') * W j) *
              (W j)ᴴ := Finset.sum_congr rfl fun j _ => by rw [← hGenW j]
      _ = (Kraus.evalWord A (List.ofFn w))ᴴ * Kraus.evalWord A (List.ofFn w') *
            (∑ j : Fin r, W j * (W j)ᴴ) := by
            rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun j _ => Matrix.mul_assoc _ _ _
      _ = (Kraus.evalWord A (List.ofFn w))ᴴ * Kraus.evalWord A (List.ofFn w') := by
            rw [hWsum, Matrix.mul_one]
  have hLeftInv (X : Matrix (Fin D₀) (Fin D₀) ℂ) : (W s₀)ᴴ * Φ X * W s₀ = X := by
    change (W s₀)ᴴ * (∑ j : Fin r, W j * X * (W j)ᴴ) * W s₀ = X
    rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single s₀]
    · calc
        (W s₀)ᴴ * (W s₀ * X * (W s₀)ᴴ) * W s₀
            = ((W s₀)ᴴ * W s₀) * X * ((W s₀)ᴴ * W s₀) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hWiso s₀, Matrix.one_mul, Matrix.mul_one]
    · intro j _ hjs
      calc
        (W s₀)ᴴ * (W j * X * (W j)ᴴ) * W s₀
            = ((W s₀)ᴴ * W j) * X * ((W j)ᴴ * W s₀) := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hWorth s₀ j hjs.symm, Matrix.zero_mul, Matrix.zero_mul]
    · intro h; exact absurd (Finset.mem_univ s₀) h
  have hΦrecon (M : observableGeneratedAlgebra A) : Φ ((W s₀)ᴴ * M.val * W s₀) = M.val := by
    obtain ⟨X, hX⟩ := hAlgLe M.property
    have hX' : Φ X = M.val := hX
    rw [← hX', hLeftInv X]
  let π : observableGeneratedAlgebra A →ₐ[ℂ] Matrix (Fin D₀) (Fin D₀) ℂ :=
    { toFun := fun M => (W s₀)ᴴ * M.val * W s₀
      map_one' := by change (W s₀)ᴴ * 1 * W s₀ = 1; rw [Matrix.mul_one, hWiso s₀]
      map_mul' := fun M N => by
        have hM := hΦrecon M
        have hN := hΦrecon N
        calc
          (W s₀)ᴴ * (M.val * N.val) * W s₀
              = (W s₀)ᴴ * (Φ ((W s₀)ᴴ * M.val * W s₀) * Φ ((W s₀)ᴴ * N.val * W s₀)) * W s₀ := by
                rw [hM, hN]
          _ = (W s₀)ᴴ * Φ (((W s₀)ᴴ * M.val * W s₀) * ((W s₀)ᴴ * N.val * W s₀)) * W s₀ := by
                rw [map_mul]
          _ = ((W s₀)ᴴ * M.val * W s₀) * ((W s₀)ᴴ * N.val * W s₀) := hLeftInv _
      map_zero' := by simp
      map_add' := fun M N => by
        change (W s₀)ᴴ * (M.val + N.val) * W s₀ = _
        simp only [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c => by
        change (W s₀)ᴴ * (algebraMap ℂ (Matrix (Fin D) (Fin D) ℂ) c) * W s₀ = _
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hWiso s₀] }
  have hπInj : Function.Injective π := fun M N h => Subtype.ext <| by
    rw [← hΦrecon M, ← hΦrecon N]
    exact congrArg Φ h
  have hDleD₀ : D ≤ D₀ := hMin D₀ π hπInj
  have hDeq : r * D₀ = D := by
    have htr := congrArg Matrix.trace hWsum
    rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at htr
    have hterm (j : Fin r) : Matrix.trace (W j * (W j)ᴴ) = (D₀ : ℂ) := by
      rw [Matrix.trace_mul_comm, hWiso j, Matrix.trace_one, Fintype.card_fin]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
    exact Nat.cast_injective (R := ℂ) (by simpa [Nat.cast_mul] using htr)
  have hr1 : r = 1 := by nlinarith only [hr, hD₀pos, hDleD₀, hDeq]
  have huniq : ∀ j : Fin r, j = s₀ := fun j => Fin.ext (by omega)
  simpa [Finset.sum_eq_single s₀ (fun j _ hj => absurd (huniq j) hj)
    (fun h => absurd (Finset.mem_univ s₀) h)] using hSum

/-- **Exact purity characterization under minimal auxiliary dimension
(Nachtergaele96 §3 lines 1469--1484; FNW92 Prop 5.9).** Let $(D, A, \rho)$ be
faithful left-canonical stationary generating data ($\rho > 0$,
$\operatorname{tr}\rho = 1$, $\mathcal{E}_A(\rho) = \rho$) with minimal
auxiliary dimension (`IsMinimalAuxiliaryDim A`). Then the generated quasi-local
state $\omega_{A,\rho}$ is pure if and only if $(A, \rho)$ is primitive
(`Kraus.HasComplementaryFixedPointGap A ρ`). -/
theorem isPureQuasiLocalState_iff_hasComplementaryFixedPointGap_of_isMinimalAuxiliaryDim
    [NeZero d] [NeZero D] (A : MPSTensor d D) (hTP : ∑ s, (A s)ᴴ * A s = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosDef) (hTr : Matrix.trace ρ = 1)
    (hFix : Kraus.mapLM A ρ = ρ) (hMin : IsMinimalAuxiliaryDim A) :
    IsPureQuasiLocalState (Fin d)
        (quasiLocalExpectation A hTP hρ.posSemidef hFix (by rw [hTr]; exact one_ne_zero)) ↔
      Kraus.HasComplementaryFixedPointGap A ρ := by
  classical
  let ω := quasiLocalExpectation A hTP hρ.posSemidef hFix (by rw [hTr]; exact one_ne_zero)
  constructor
  · intro hPure
    obtain ⟨r, hr, dim, hdim, B, V, perB, hPerB, hIso, hSum, _hOrth, hInt, hCoInt, _hCorner,
      hGS_AB⟩ := exists_periodic_groundSpaceDecomposition_of_leftCanonical_of_posDef_fixedPoint
        A hTP hρ hFix
    let : ∀ j, NeZero (dim j) := fun j => ⟨Nat.ne_of_gt (hdim j)⟩
    obtain ⟨g₀, sel, _hselInj, hdim₀, hPer₀, hSep₀, hCover, hGS_BE⟩ :=
      exists_periodic_sector_representatives (fun _ => 1) B (fun _ => one_ne_zero) hPerB
    let dim₀ : Fin g₀ → ℕ := fun j => dim (sel j)
    let E₀ : ∀ j : Fin g₀, MPSTensor d (dim₀ j) := fun j => B (sel j)
    let per₀ : Fin g₀ → ℕ := fun j => perB (sel j)
    let A₀ : MPSTensor d (∑ j, dim₀ j) := toTensorFromBlocks (μ := fun _ => 1) E₀
    have hGS_AE (N : ℕ) :
        ((groundSpace A N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) =
          ((groundSpace A₀ N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) :=
      (hGS_AB N).trans (hGS_BE N)
    obtain ⟨hLpos, sCard, sdim, hsdim, hCardEq, _hDimSum, Bflat, ρflat, _Vflat, hPflat, hρflat,
      hBsep, _hVflatIso, _hVflatSum, _hVflatOrth, _hVflatInt, hJoint₀⟩ :=
      exists_blocked_primitive_resolution_of_pairwise_inequivalent_periodic
        E₀ per₀ hPer₀ hSep₀
    let L : ℕ := ∏ j : Fin g₀, per₀ j
    let : NeZero L := ⟨Nat.ne_of_gt hLpos⟩
    let : ∀ i, NeZero (sdim i) := fun i => ⟨Nat.ne_of_gt (hsdim i)⟩
    have hJointA (N : ℕ) :
        ((groundSpace (Kraus.block A L) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) =
          ((groundSpace (toTensorFromBlocks (μ := fun _ => 1) Bflat) N).map
            (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
      have hBlkEq :
          ((groundSpace (Kraus.block A L) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) =
          ((groundSpace (Kraus.block A₀ L) N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
        apply Submodule.map_injective_of_injective
          (blockedConfigLinearIsometryEquiv (α := Fin d) N L).injective
        rw [map_groundSpace_blockTensor_map, map_groundSpace_blockTensor_map, hGS_AE (N * L)]
      exact hBlkEq.trans (hJoint₀ N)
    have hState : ω ∈ quasiLocalStateSpace (Fin d) :=
      quasiLocalExpectation_isState A hTP hρ.posSemidef hFix (by rw [hTr]; exact one_ne_zero)
    have hSupp : ∀ (a : ℤ) (N : ℕ), 0 < N →
        ω (quasiLocalIntervalObservable (Fin d) a N (groundSpaceProjectionMatrix A N)) = 1 := by
      intro a N _hN
      have hZero : ω (quasiLocalIntervalObservable (Fin d) a N
          (1 - groundSpaceProjectionMatrix A N)) = 0 := by
        apply quasiLocalExpectation_interval_eq_zero_of_map_groundSpace_le_ker
        intro v hv
        change Matrix.toEuclideanCLM (n := Cfg d N) (𝕜 := ℂ)
          (1 - groundSpaceProjectionMatrix A N) v = 0
        rw [map_sub, map_one]
        simp [groundSpaceProjectionMatrix, Submodule.starProjection_eq_self_iff.mpr hv]
      rw [map_sub, map_one, map_sub, hState.2.1] at hZero
      exact (sub_eq_zero.mp hZero).symm
    obtain ⟨i₀, hi₀⟩ :=
      (isPure_groundSpace_supported_iff_sector_of_blocked_primitive_family
        A (fun _ => 1) Bflat (fun _ => one_ne_zero) ρflat hPflat hρflat hBsep hJointA
        ω hState).mp ⟨hSupp, hPure⟩
    have hsCard1 : sCard = 1 :=
      card_eq_one_of_pure_blocked_primitive_family A hρ hTP hFix hTr Bflat ρflat hPflat hρflat
        hBsep hJointA hi₀
    have hg₀Pos : 0 < g₀ := by
      obtain ⟨k, _, _⟩ := hCover ⟨0, hr⟩
      exact Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 k
    have hsumPer : ∑ j : Fin g₀, per₀ j = 1 := by
      simpa only [Fintype.card_sigma, Fintype.card_fin, hsCard1] using hCardEq
    have hg₀1 : g₀ = 1 := by
      have hge : g₀ ≤ ∑ j : Fin g₀, per₀ j := by
        calc
          g₀ = ∑ _j : Fin g₀, 1 := by simp
          _ ≤ ∑ j : Fin g₀, per₀ j := Finset.sum_le_sum fun j _ => (hPer₀ j).period_pos
      omega
    let j₀ : Fin g₀ := ⟨0, hg₀Pos⟩
    have hper₀1 : per₀ j₀ = 1 := by
      have h1 : per₀ j₀ ≤ ∑ j : Fin g₀, per₀ j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j₀)
      have h2 : 1 ≤ per₀ j₀ := (hPer₀ j₀).period_pos
      omega
    let s₀ : Fin r := sel j₀
    let D₀ : ℕ := dim s₀
    have hD₀pos : 0 < D₀ := hdim s₀
    let : NeZero D₀ := ⟨Nat.ne_of_gt hD₀pos⟩
    have hB₀per1 : IsPeriodic 1 (B s₀) := by simpa [s₀, per₀, hper₀1] using hPer₀ j₀
    have hEquivAll (j : Fin r) :
        ∃ (W : Matrix (Fin D) (Fin D₀) ℂ) (ζ : ℂ),
          Wᴴ * W = 1 ∧ W * Wᴴ = V j * (V j)ᴴ ∧ ‖ζ‖ = 1 ∧
          ∀ s : Fin d, A s * W = ζ • (W * B s₀ s) := by
      obtain ⟨k, e, hG⟩ := hCover j
      have hk : k = j₀ := Fin.ext (by omega)
      subst hk
      exact exists_unitary_isometry_of_gaugePhaseEquiv_eq A hB₀per1.leftCanonical
        (hPerB j).leftCanonical hB₀per1.irreducible (hPerB j).irreducible
        (V j) (hIso j) (hInt j) e hG
    choose W ζ hWiso hWproj hζ hWint using hEquivAll
    have hV0sum : V s₀ * (V s₀)ᴴ = 1 :=
      single_block_proj_eq_one_of_common_isometries hr hD₀pos A (B s₀) B V hSum hInt hCoInt s₀
        W ζ hWiso hWproj hζ hWint hMin
    have hAper1 : IsPeriodic 1 A :=
      isPeriodic_one_of_unitary_intertwine hTP hB₀per1 (V s₀) (hIso s₀) hV0sum (hInt s₀)
    obtain ⟨σ, hPσ, hσpd⟩ := exists_hasComplementaryFixedPointGap_of_isPeriodic_one hAper1
    have hPnorm := hPσ.smul_inv_trace hσpd
    have hρEq : ρ = (Matrix.trace σ)⁻¹ • σ := by
      have h := hPσ.fixedPoint_unique ρ hFix
      rw [hTr, one_div] at h
      exact h
    rwa [hρEq]
  · intro hP
    exact TNLean.MPS.ParentHamiltonian.isPureQuasiLocalState_quasiLocalExpectation hP hρ

/-! ## Minimal faithful GVBS generators -/

/-- **Complete minimal faithful generator extraction from a raw GVBS boundary
limit (FNW92 Lemma 3.5 / Prop 3.7; Nachtergaele96 §3 eqs. 3.1--3.5, lines
1387--1484, and §4 lines 1703--1738).** Every translation-invariant GVBS
boundary-limit state $\omega$ of raw bond dimension $k$ admits faithful
left-canonical stationary generating data $(D', A', \rho')$ with
$0 < D' \le k$, minimal auxiliary dimension (`IsMinimalAuxiliaryDim A'`), and
exact normalized GVBS presentation `gvbsDataOfFaithfulStationary A' ρ'`
satisfying (3.2a), (3.2b), unit bond functional, and (3.5). -/
theorem exists_minimal_faithful_generators_of_isGVBSBoundaryLimit [NeZero d]
    {G : GVBSData d k} {ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ}
    (hLim : IsGVBSBoundaryLimit G ω) :
    ∃ (D' : ℕ) (_ : 0 < D') (_ : D' ≤ k) (A' : MPSTensor d D')
      (ρ' : Matrix (Fin D') (Fin D') ℂ)
      (hTP' : ∑ s, (A' s)ᴴ * A' s = 1) (hρ' : ρ'.PosDef) (hTr' : Matrix.trace ρ' = 1)
      (hFix' : Kraus.mapLM A' ρ' = ρ'),
      IsMinimalAuxiliaryDim A' ∧
      quasiLocalExpectation A' hTP' hρ'.posSemidef hFix'
        (by rw [hTr']; exact one_ne_zero) = ω ∧
      let G' := gvbsDataOfFaithfulStationary A' ρ'
      G'.heisenbergSiteMap 1 1 = 1 ∧
      G'.dualNormalizationMatrix = 1 ∧
      GVBSData.bondFunctional G'.bondVec 1 = 1 ∧
      ∀ (a : ℤ) (ℓ r n : ℕ) (X : Matrix (Cfg d n) (Cfg d n) ℂ),
        G'.finiteChainNumerator 1 1 ℓ r X =
          ω (quasiLocalIntervalObservable (Fin d) a n X) := by
  obtain ⟨g, hg, edim, hedimPos, hedimSum, E, per, hPer, hSep, ρ', hTP', hρ', hTr', hFix',
    hState⟩ := exists_periodic_faithful_stationary_generators_of_isGVBSBoundaryLimit hLim
  have hD'pos : 0 < ∑ j, edim j := by
    let j0 : Fin g := ⟨0, hg⟩
    exact lt_of_lt_of_le (hedimPos j0)
      (Finset.single_le_sum (fun j _ => Nat.zero_le (edim j)) (Finset.mem_univ j0))
  let : NeZero (∑ j, edim j) := ⟨Nat.ne_of_gt hD'pos⟩
  let A' : MPSTensor d (∑ j, edim j) := toTensorFromBlocks (μ := fun _ => 1) E
  have hMin : IsMinimalAuxiliaryDim A' :=
    isMinimalAuxiliaryDim_of_pairwise_inequivalent_periodic_directSum E per hPer hSep
  obtain ⟨h32a, h32b, hUnit, hExp⟩ :=
    gvbsDataOfFaithfulStationary_normalized_and_expectations A' hTP' hρ' hTr' hFix'
  refine ⟨∑ j, edim j, hD'pos, hedimSum, A', ρ', hTP', hρ', hTr', hFix', hMin, hState,
    h32a, h32b, hUnit, fun a ℓ r n X => ?_⟩
  rw [hExp ℓ r n X, ← hState, quasiLocalExpectation_quasiLocalIntervalObservable]

/-- **Local density support from a general raw GVBS boundary limit.** Discharges
the faithful-generator hypothesis of `LocalFaithfulSupport`: every
translation-invariant GVBS boundary-limit state $\omega$ of raw bond dimension
$k$ admits minimal faithful generators $(D', A', \rho')$ ($0 < D' \le k$) such
that every finite-interval restriction of $\omega$ is represented by a
translation-independent density matrix whose range equals `groundSpace A' n`.
Source: Nachtergaele, arXiv:cond-mat/9410110, Section 3, equations
(3.1)--(3.5), and Section 4, lines 1724--1738. -/
theorem exists_local_support_and_density_of_isGVBSBoundaryLimit [NeZero d]
    {G : GVBSData d k} {ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ}
    (hLim : IsGVBSBoundaryLimit G ω) :
    ∃ (D' : ℕ) (_ : 0 < D') (_ : D' ≤ k) (A' : MPSTensor d D')
      (ρ' : Matrix (Fin D') (Fin D') ℂ)
      (hTP' : ∑ s, (A' s)ᴴ * A' s = 1) (hρ' : ρ'.PosDef) (hTr' : Matrix.trace ρ' = 1)
      (hFix' : Kraus.mapLM A' ρ' = ρ'),
      IsMinimalAuxiliaryDim A' ∧
      quasiLocalExpectation A' hTP' hρ'.posSemidef hFix'
        (by rw [hTr']; exact one_ne_zero) = ω ∧
      ∀ n : ℕ, ∃ σ : Matrix (Cfg d n) (Cfg d n) ℂ,
        σ.PosSemidef ∧ Matrix.trace σ = 1 ∧
        (∀ (a : ℤ) (X : Matrix (Cfg d n) (Cfg d n) ℂ),
          ω (quasiLocalIntervalObservable (Fin d) a n X) = Matrix.trace (σ * X)) ∧
        LinearMap.range (Matrix.toEuclideanLin σ) =
          ((groundSpace A' n).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) := by
  obtain ⟨D', hD'pos, hD'le, A', ρ', hTP', hρ', hTr', hFix', hMin, hState, _⟩ :=
    exists_minimal_faithful_generators_of_isGVBSBoundaryLimit hLim
  let : NeZero D' := ⟨Nat.ne_of_gt hD'pos⟩
  refine ⟨D', hD'pos, hD'le, A', ρ', hTP', hρ', hTr', hFix', hMin, hState, fun n => ?_⟩
  obtain ⟨σ, hσpsd, hσtr, hσrep, hσrange⟩ :=
    exists_quasiLocalExpectation_density_range_eq_map_groundSpace A' hTP' hρ' hFix' n
  refine ⟨σ, hσpsd, hσtr, fun a X => ?_, hσrange⟩
  rw [← hState]
  exact hσrep a X

/-- **Pure GVBS boundary-limit primitivity (Nachtergaele96 §3 lines 1469--1484;
FNW92 Prop 5.9).** Every pure translation-invariant GVBS boundary-limit state
$\omega$ of raw bond dimension $k$ admits minimal faithful primitive generating
data $(D', A', \rho')$ ($0 < D' \le k$) with
`Kraus.HasComplementaryFixedPointGap A' ρ'`, full observable-generated algebra
$\mathcal{A} = M_{D'}(\mathbb{C})$, and unique trace-one stationary density. -/
theorem exists_primitive_minimal_generators_of_isPure_isGVBSBoundaryLimit [NeZero d]
    {G : GVBSData d k} {ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ}
    (hLim : IsGVBSBoundaryLimit G ω) (hPure : IsPureQuasiLocalState (Fin d) ω) :
    ∃ (D' : ℕ) (_ : 0 < D') (_ : D' ≤ k) (A' : MPSTensor d D')
      (ρ' : Matrix (Fin D') (Fin D') ℂ)
      (hTP' : ∑ s, (A' s)ᴴ * A' s = 1) (hρ' : ρ'.PosDef) (hTr' : Matrix.trace ρ' = 1)
      (hFix' : Kraus.mapLM A' ρ' = ρ'),
      let _ : NeZero D' := ⟨Nat.ne_of_gt (by assumption)⟩
      Kraus.HasComplementaryFixedPointGap A' ρ' ∧
      observableGeneratedAlgebra A' = ⊤ ∧
      IsMinimalAuxiliaryDim A' ∧
      (∀ τ : Matrix (Fin D') (Fin D') ℂ,
        Matrix.trace τ = 1 → Kraus.mapLM A' τ = τ → τ = ρ') ∧
      quasiLocalExpectation A' hTP' hρ'.posSemidef hFix'
        (by rw [hTr']; exact one_ne_zero) = ω := by
  obtain ⟨D', hD'pos, hD'le, A', ρ', hTP', hρ', hTr', hFix', hMin, hState, _⟩ :=
    exists_minimal_faithful_generators_of_isGVBSBoundaryLimit hLim
  let : NeZero D' := ⟨Nat.ne_of_gt hD'pos⟩
  have hP : Kraus.HasComplementaryFixedPointGap A' ρ' :=
    (isPureQuasiLocalState_iff_hasComplementaryFixedPointGap_of_isMinimalAuxiliaryDim
      A' hTP' hρ' hTr' hFix' hMin).mp (by rwa [hState])
  have hTop : observableGeneratedAlgebra A' = ⊤ :=
    (observableGeneratedAlgebra_eq_top_of_hasComplementaryFixedPointGap hP hρ').1
  refine ⟨D', hD'pos, hD'le, A', ρ', hTP', hρ', hTr', hFix', hP, hTop, hMin,
    fun τ hτtr hτfix => ?_, hState⟩
  have h := hP.fixedPoint_unique τ hτfix
  rw [hτtr, hTr', div_one, one_smul] at h
  exact h

/-- **Parent interaction, ground-state face, finite-volume gap, and
infinite-volume commutator gap directly from a raw GVBS boundary limit.**
Discharges the faithful-generator hypothesis of `FaithfulParentFiniteGap` from
any translation-invariant GVBS boundary-limit presentation.
Source: Nachtergaele, arXiv:cond-mat/9410110, Theorems 1.1--1.2, Section 3, and
Section 6. -/
theorem exists_parent_interaction_and_gaps_of_isGVBSBoundaryLimit [NeZero d]
    {G : GVBSData d k} {ω : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ}
    (hLim : IsGVBSBoundaryLimit G ω) :
    ∃ (D' : ℕ) (_ : 0 < D') (_ : D' ≤ k) (A' : MPSTensor d D')
      (ρ' : Matrix (Fin D') (Fin D') ℂ)
      (hTP' : ∑ s, (A' s)ᴴ * A' s = 1) (hρ' : ρ'.PosDef) (hTr' : Matrix.trace ρ' = 1)
      (hFix' : Kraus.mapLM A' ρ' = ρ'),
      IsMinimalAuxiliaryDim A' ∧
      quasiLocalExpectation A' hTP' hρ'.posSemidef hFix'
        (by rw [hTr']; exact one_ne_zero) = ω ∧
      ∃ R : ℕ, 0 < R ∧ ∃ h : Matrix (Cfg d R) (Cfg d R) ℂ,
        h.PosSemidef ∧
        (∀ N, R ≤ N → LinearMap.ker
          (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) =
            ((groundSpace A' N).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)) ∧
        ω ∈ parentGroundStateFace h ∧
        ∃ δ : ℝ, 0 < δ ∧
        (∀ N, ∀ μ : ℂ, Module.End.HasEigenvalue
          (Matrix.toEuclideanLin (chainTranslates R N h).hamiltonian) μ →
            μ = 0 ∨ (δ : ℂ) ≤ μ) ∧
        ∃ γ : ℝ, 0 < γ ∧
        ∀ φ : QuasiLocalAlgebra (Fin d) →L[ℂ] ℂ,
          φ ∈ parentGroundStateFace h → IsPureQuasiLocalState (Fin d) φ →
          ∀ (a : ℤ) {m : ℕ} (X : Matrix (Cfg d m) (Cfg d m) ℂ),
            0 < m → φ (quasiLocalIntervalObservable (Fin d) a m X) = 0 →
            ∀ {ι : Type*} {f : Filter ι} {ℓ r : ι → ℕ},
              Tendsto ℓ f atTop → Tendsto r f atTop →
            ∃ e : ℂ, Tendsto (fun n => φ
              (star (quasiLocalIntervalObservable (Fin d) a m X) *
                (quasiLocalIntervalObservable (Fin d) (a - (ℓ n : ℤ)) ((ℓ n + m) + r n)
                    ((chainTranslates R ((ℓ n + m) + r n) h).hamiltonian) *
                  quasiLocalIntervalObservable (Fin d) a m X -
                  quasiLocalIntervalObservable (Fin d) a m X *
                    quasiLocalIntervalObservable (Fin d) (a - (ℓ n : ℤ)) ((ℓ n + m) + r n)
                      ((chainTranslates R ((ℓ n + m) + r n) h).hamiltonian)))) f (𝓝 e) ∧
              (γ : ℂ) * φ (star (quasiLocalIntervalObservable (Fin d) a m X) *
                quasiLocalIntervalObservable (Fin d) a m X) ≤ e := by
  obtain ⟨D', hD'pos, hD'le, A', ρ', hTP', hρ', hTr', hFix', hMin, hState, _⟩ :=
    exists_minimal_faithful_generators_of_isGVBSBoundaryLimit hLim
  let : NeZero D' := ⟨Nat.ne_of_gt hD'pos⟩
  obtain ⟨R, hR, h, hh, hKer, hMem, δ, hδ, hFin, γ, hγ, hInf⟩ :=
    exists_positive_parent_finite_and_quasiLocal_gap_of_leftCanonical_of_posDef_fixedPoint
      A' hTP' hρ' hFix'
  have hMemω : ω ∈ parentGroundStateFace h := by
    simpa only [← hState] using hMem
  exact ⟨D', hD'pos, hD'le, A', ρ', hTP', hρ', hTr', hFix', hMin, hState,
    R, hR, h, hh, hKer, hMemω, δ, hδ, hFin, γ, hγ, hInf⟩

end MPSTensor
