/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Stationary.MinimalAuxiliaryAlgebra
public import TNLean.MPS.ParentHamiltonian.QuasiLocalState.QuasiLocalParentGroundStateFace
public import TNLean.MPS.ParentHamiltonian.Stationary.GVBSBoundaryPresentation
public import TNLean.Algebra.HasGapAboveKernel
import TNLean.MPS.ParentHamiltonian.Stationary.FaithfulParentFiniteGap
import TNLean.MPS.ParentHamiltonian.Stationary.FaithfulParentGroundStates
import TNLean.MPS.ParentHamiltonian.LocalExpectation.LocalFaithfulSupport
import TNLean.MPS.Transfer.Irreducible.UnitaryGauge
import TNLean.MPS.Transfer.Primitivity.Definitions
import TNLean.MPS.Transfer.Primitivity.Equivalence
import QICLean.Channel.Peripheral.Spectrum.Conjugation
import TNLean.Algebra.OrthogonalSectors
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.PeriodicPrimitiveGroundSpace
import TNLean.MPS.ParentHamiltonian.Blocking.BlockedQuasiLocalFace
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockGroundSpaceOverlap
import TNLean.MPS.ParentHamiltonian.BoundaryMap.BlockedGroundSpaceTransport
import TNLean.MPS.ParentHamiltonian.Stationary.BoundaryLimitNormalization
import TNLean.MPS.ParentHamiltonian.Stationary.PeriodicTranslationAverage
import TNLean.QCA.QuasiLocal.BlockingIntervalCoordinates
import TNLean.Tactic.MatrixReciprocalSmul
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.Sector.GaugePhaseRepresentatives
import TNLean.MPS.ParentHamiltonian.BlockGroundSpace.BlockSumGroundSpace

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
* `MPSTensor.isPureQuasiLocalState_iff_exists_isNormal_generators`: without
  minimality, the state is pure if and only if a normal tensor generates it.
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

private lemma isPeriodic_one_of_unitary_intertwine {D₀ : ℕ}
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
    [NeZero D₂] (A : MPSTensor d D)
    {B₁ : MPSTensor d D₁} {B₂ : MPSTensor d D₂}
    (hB₁_left : IsLeftCanonical B₁) (hB₂_left : IsLeftCanonical B₂)
    (hB₂_irr : Kraus.IsIrreducibleFamily B₂)
    (V : Matrix (Fin D) (Fin D₂) ℂ) (hViso : Vᴴ * V = 1)
    (hVint : ∀ s, A s * V = V * B₂ s)
    (e : D₁ = D₂) (hG : GaugePhaseEquiv (e ▸ B₁) B₂) :
    ∃ (W : Matrix (Fin D) (Fin D₁) ℂ) (ζ : ℂ),
      Wᴴ * W = 1 ∧ W * Wᴴ = V * Vᴴ ∧ ‖ζ‖ = 1 ∧
      ∀ s : Fin d, A s * W = ζ • (W * B₁ s) := by
  subst e
  obtain ⟨U, ζ, hζ, hConj⟩ := exists_unitaryConj_gaugePhase_of_leftCanonical_irreducible
    hG hB₁_left hB₂_left hB₂_irr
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
      groundSpace (Kraus.block A L) N = groundSpace (toTensorFromBlocks (μ := fun _ => 1) Bflat) N)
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
    have hLeGS (N : ℕ) : groundSpace (Bflat i₁) N ≤ groundSpace (Bflat i₀) N := by
      refine (Submodule.map_le_map_iff_of_injective
        (WithLp.linearEquiv 2 ℂ _).symm.injective _ _).1 ?_
      let X := 1 - groundSpaceProjectionMatrix (Bflat i₀) N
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
        exact fun v hv =>
          (toEuclideanLin_one_sub_groundSpaceProjectionMatrix_eq_zero_iff (Bflat i₀) N v).mpr hv
      have hBlkLeKer :
          ((groundSpace (Kraus.block A L) N).map
              (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap) ≤
            LinearMap.ker (Matrix.toEuclideanLin X) := by
        rw [← observableInsertionExpectation_conjTranspose_mul_self_eq_zero_iff
          (Kraus.block A L) hρ X, hXsq, hExpEq, hExp0]
      have hI1LeBlk :
          groundSpace (Bflat i₁) N ≤ groundSpace (Kraus.block A L) N := by
        rw [hJointA N]
        exact groundSpace_block_le_toTensorFromBlocks _ Bflat one_ne_zero N
      exact fun v hv =>
        (toEuclideanLin_one_sub_groundSpaceProjectionMatrix_eq_zero_iff (Bflat i₀) N v).mp
          (hBlkLeKer (Submodule.map_mono hI1LeBlk hv))
    have hEv := (hPflat i₁).eventually_norm_inner_map_groundSpace_le_of_inequivalent
      (hPflat i₀) (hρflat i₁) (hρflat i₀) (hBsep.forall_ne_transport i₁ i₀ hne)
      (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨N, hN⟩ := hEv.exists
    exact not_groundSpace_le_of_forall_norm_inner_le (hPflat i₁).norm (by norm_num) hN (hLeGS N)
  simpa using Fintype.card_eq_one_iff.mpr ⟨i₀, hSub⟩

/-- A tensor of minimal auxiliary dimension does not split into several copies of one tensor
`B₀`, up to phases: the observable algebra acts on the copies by one and the same matrix `X`, so
`M ↦ X` represents it faithfully on the bond space of a single copy. -/
private theorem single_block_proj_eq_one_of_common_isometries
    {r D₀ : ℕ} (hD₀pos : 0 < D₀) (A : MPSTensor d D) (B₀ : MPSTensor d D₀)
    (s₀ : Fin r) (W : Fin r → Matrix (Fin D) (Fin D₀) ℂ) (ζ : Fin r → ℂ)
    (hWiso : ∀ j, (W j)ᴴ * W j = 1) (hWsum : (∑ j, W j * (W j)ᴴ) = 1)
    (hζ : ∀ j, ‖ζ j‖ = 1) (hWint : ∀ j s, A s * W j = ζ j • (W j * B₀ s))
    (hMin : IsMinimalAuxiliaryDim A) :
    W s₀ * (W s₀)ᴴ = 1 := by
  have hW (i j : Fin r) : (W i)ᴴ * W j = if i = j then 1 else 0 := by
    split_ifs with h
    · rw [h, hWiso]
    · exact Matrix.conjTranspose_mul_eq_zero_of_sum_eq_one hWiso hWsum h
  have hins (M N : Matrix (Fin D) (Fin D) ℂ) (i j : Fin r) :
      (W i)ᴴ * (M * N) * W j = ∑ l, (W i)ᴴ * M * W l * ((W l)ᴴ * N * W j) := by
    calc _ = (W i)ᴴ * M * (∑ l, W l * (W l)ᴴ) * N * W j := by
          rw [hWsum, Matrix.mul_one, ← Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  -- in the coordinates of the copies, every observable is block diagonal with equal blocks
  have hdiag : ∀ M ∈ observableGeneratedAlgebra A, ∃ X : Matrix (Fin D₀) (Fin D₀) ℂ,
      ∀ i j, (W i)ᴴ * M * W j = if i = j then X else 0 := by
    intro M hM
    rw [observableGeneratedAlgebra_eq_adjoin_word_products] at hM
    induction hM using StarAlgebra.adjoin_induction with
    | mem M hM =>
      obtain ⟨n, w, w', rfl⟩ := hM
      have hword (j : Fin r) (u : Fin n → Fin d) : Kraus.evalWord A (List.ofFn u) * W j =
          ζ j ^ n • (W j * Kraus.evalWord B₀ (List.ofFn u)) := by
        have h := Kraus.evalWord_intertwine A (fun s ↦ ζ j • B₀ s) (W j)
          (fun s ↦ by rw [hWint, Matrix.mul_smul]) (List.ofFn u)
        rw [h, Kraus.evalWord_smul, List.length_ofFn, Matrix.mul_smul]
      refine ⟨(Kraus.evalWord B₀ (List.ofFn w))ᴴ * Kraus.evalWord B₀ (List.ofFn w'), fun i j ↦ ?_⟩
      calc _ = (Kraus.evalWord A (List.ofFn w) * W i)ᴴ * (Kraus.evalWord A (List.ofFn w') * W j) :=
            by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (star (ζ i ^ n) * ζ j ^ n) • ((Kraus.evalWord B₀ (List.ofFn w))ᴴ * ((W i)ᴴ * W j) *
              Kraus.evalWord B₀ (List.ofFn w')) := by
            rw [hword, hword]
            simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul,
              Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm]
        _ = _ := by
            rw [hW]
            split_ifs with h
            · subst h
              rw [Complex.star_def, Complex.conj_mul', norm_pow, hζ]
              simp
            · simp
    | algebraMap c =>
      exact ⟨c • 1, fun i j ↦ by simp [Algebra.algebraMap_eq_smul_one, hW]⟩
    | add M N _ _ hM hN =>
      obtain ⟨X, hX⟩ := hM
      obtain ⟨Y, hY⟩ := hN
      exact ⟨X + Y, fun i j ↦ by
        rw [Matrix.mul_add, Matrix.add_mul, hX, hY]; split_ifs <;> simp⟩
    | mul M N _ _ hM hN =>
      obtain ⟨X, hX⟩ := hM
      obtain ⟨Y, hY⟩ := hN
      exact ⟨X * Y, fun i j ↦ by simp [hins, hX, hY]⟩
    | star M _ hM =>
      obtain ⟨X, hX⟩ := hM
      refine ⟨Xᴴ, fun i j ↦ ?_⟩
      have h := congrArg Matrix.conjTranspose (hX j i)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_assoc] at h
      rw [Matrix.star_eq_conjTranspose, h]
      simp only [eq_comm (a := j), apply_ite Matrix.conjTranspose, Matrix.conjTranspose_zero]
  let π : observableGeneratedAlgebra A →ₐ[ℂ] Matrix (Fin D₀) (Fin D₀) ℂ :=
    AlgHom.ofLinearMap
      { toFun := fun M ↦ (W s₀)ᴴ * M.val * W s₀
        map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M ↦ by simp }
      (by simp [hWiso])
      (fun M N ↦ by
        obtain ⟨X, hX⟩ := hdiag _ M.property
        obtain ⟨Y, hY⟩ := hdiag _ N.property
        change (W s₀)ᴴ * (M.val * N.val) * W s₀ = (W s₀)ᴴ * M.val * W s₀ * ((W s₀)ᴴ * N.val * W s₀)
        simp [hins, hX, hY])
  have hπInj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]
    intro M hM
    obtain ⟨X, hX⟩ := hdiag _ M.property
    have hX0 : X = 0 := by simpa [hX] using show (W s₀)ᴴ * M.val * W s₀ = 0 from hM
    refine Subtype.ext ?_
    calc M.val = (∑ i, W i * (W i)ᴴ) * M.val * ∑ j, W j * (W j)ᴴ := by simp [hWsum]
      _ = ∑ i, ∑ j, W i * ((W i)ᴴ * M.val * W j) * (W j)ᴴ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hX, hX0]
  have hDeq : r * D₀ = D := by
    have htr := congrArg Matrix.trace hWsum
    simp only [Matrix.trace_sum, Matrix.trace_mul_comm (W _), hWiso, Matrix.trace_one,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htr
    exact_mod_cast htr
  have hr1 : r ≤ 1 :=
    Nat.le_of_mul_le_mul_right (by rw [hDeq, one_mul]; exact hMin D₀ π hπInj) hD₀pos
  have : Subsingleton (Fin r) := Fin.subsingleton_iff_le_one.mpr hr1
  rwa [Fintype.sum_subsingleton _ s₀] at hWsum

/-- A tensor with a gap above a positive definite fixed point \(\sigma\) has it above the fixed
point \(\rho\) of trace one, which is a multiple of \(\sigma\). -/
private lemma hasComplementaryFixedPointGap_of_trace_eq_one [NeZero D] {A : MPSTensor d D}
    {σ ρ : Matrix (Fin D) (Fin D) ℂ} (hP : Kraus.HasComplementaryFixedPointGap A σ)
    (hσ : σ.PosDef) (hTr : Matrix.trace ρ = 1) (hFix : Kraus.mapLM A ρ = ρ) :
    Kraus.HasComplementaryFixedPointGap A ρ := by
  have h := hP.fixedPoint_unique ρ hFix
  rw [hTr, one_div] at h
  rw [h]
  exact hP.smul_inv_trace hσ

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
    obtain ⟨g₀, sel, _, hSep₀, hCover, hGS_BE⟩ :=
      exists_gaugePhase_representatives (fun _ => 1) B (fun _ => one_ne_zero)
    have hPer₀ := fun j => hPerB (sel j)
    let dim₀ : Fin g₀ → ℕ := fun j => dim (sel j)
    let E₀ : ∀ j : Fin g₀, MPSTensor d (dim₀ j) := fun j => B (sel j)
    let per₀ : Fin g₀ → ℕ := fun j => perB (sel j)
    let A₀ : MPSTensor d (∑ j, dim₀ j) := toTensorFromBlocks (μ := fun _ => 1) E₀
    obtain ⟨hLpos, sCard, sdim, hsdim, hCardEq, _hDimSum, Bflat, ρflat, _Vflat, hPflat, hρflat,
      hBsep, _hVflatIso, _hVflatSum, _hVflatOrth, _hVflatInt, hJoint₀⟩ :=
      exists_blocked_primitive_resolution_of_pairwise_inequivalent_periodic
        E₀ per₀ hPer₀ hSep₀
    let L : ℕ := ∏ j : Fin g₀, per₀ j
    let : NeZero L := ⟨Nat.ne_of_gt hLpos⟩
    let : ∀ i, NeZero (sdim i) := fun i => ⟨Nat.ne_of_gt (hsdim i)⟩
    have hJointA (N : ℕ) :
        groundSpace (Kraus.block A L) N =
          groundSpace (toTensorFromBlocks (μ := fun _ => 1) Bflat) N :=
      (groundSpace_block_congr ((hGS_AB _).trans (hGS_BE _))).trans (hJoint₀ N)
    have hState : ω ∈ quasiLocalStateSpace (Fin d) :=
      quasiLocalExpectation_isState A hTP hρ.posSemidef hFix (by rw [hTr]; exact one_ne_zero)
    obtain ⟨i₀, hi₀⟩ :=
      (isPure_groundSpace_supported_iff_sector_of_blocked_primitive_family
        A (fun _ => 1) Bflat (fun _ => one_ne_zero) ρflat hPflat hρflat hBsep hJointA
        ω hState).mp ⟨fun a N _ => quasiLocalExpectation_groundSpaceProjection_eq_one A hTP
          hρ.posSemidef hFix (by rw [hTr]; exact one_ne_zero) a N, hPure⟩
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
        (hPerB j).leftCanonical (hPerB j).irreducible
        (V j) (hIso j) (hInt j) e hG
    choose W ζ hWiso hWproj hζ hWint using hEquivAll
    have hV0sum : V s₀ * (V s₀)ᴴ = 1 :=
      (hWproj s₀).symm.trans (single_block_proj_eq_one_of_common_isometries hD₀pos A (B s₀) s₀
        W ζ hWiso (by simpa only [hWproj] using hSum) hζ hWint hMin)
    have hAper1 : IsPeriodic 1 A :=
      isPeriodic_one_of_unitary_intertwine hTP hB₀per1 (V s₀) (hIso s₀) hV0sum (hInt s₀)
    obtain ⟨σ, hPσ, hσpd⟩ := exists_hasComplementaryFixedPointGap_of_isPeriodic_one hAper1
    exact hasComplementaryFixedPointGap_of_trace_eq_one hPσ hσpd hTr hFix
  · intro hP
    exact TNLean.MPS.ParentHamiltonian.isPureQuasiLocalState_quasiLocalExpectation hP hρ

/-- **Purity of a finitely correlated state generated by a tensor.** Let \(\sum_sA_s^\dagger A_s=1\)
and let \(\rho\ge0\), \(\rho\ne0\), satisfy \(\sum_sA_s\rho A_s^\dagger=\rho\). The state of the
infinite chain generated by \(A\) and \(\rho\) is pure if and only if it is generated by a normal
tensor \(B\) with \(\sum_sB_s^\dagger B_s=1\) and a positive definite fixed point of trace one. Then
\(B\) can be taken of bond dimension at most that of \(A\). No minimality or faithfulness of \(A\)
is assumed.
Source: arXiv:quant-ph/0608197, lines 299--301; Fannes--Nachtergaele--Werner (1992),
Proposition 5.9. -/
theorem isPureQuasiLocalState_iff_exists_isNormal_generators [NeZero d]
    (A : MPSTensor d D) (hTP : ∑ s, (A s)ᴴ * A s = 1)
    {ρ : Matrix (Fin D) (Fin D) ℂ} (hρ : ρ.PosSemidef)
    (hFix : Kraus.mapLM A ρ = ρ) (hTr : Matrix.trace ρ ≠ 0) :
    IsPureQuasiLocalState (Fin d) (quasiLocalExpectation A hTP hρ hFix hTr) ↔
      ∃ (D₀ : ℕ) (_ : 0 < D₀) (_ : D₀ ≤ D) (B : MPSTensor d D₀)
        (σ : Matrix (Fin D₀) (Fin D₀) ℂ) (hTP' : ∑ s, (B s)ᴴ * B s = 1) (hσ : σ.PosDef)
        (hTr' : Matrix.trace σ = 1) (hFix' : Kraus.mapLM B σ = σ),
        Kraus.IsNormal B ∧
        quasiLocalExpectation B hTP' hσ.posSemidef hFix' (by rw [hTr']; exact one_ne_zero) =
          quasiLocalExpectation A hTP hρ hFix hTr := by
  constructor
  · intro hPure
    obtain ⟨g, hg, edim, hedim, hle, E, per, -, -, hMin, σ, hTP', hσ, hTr', hFix', hEq⟩ :=
      exists_minimal_faithful_stationary_generators_of_leftCanonical A hTP hρ hFix hTr
    have hD : 0 < ∑ j, edim j := (hedim ⟨0, hg⟩).trans_le
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
    have : NeZero (∑ j, edim j) := ⟨hD.ne'⟩
    have hgap := (isPureQuasiLocalState_iff_hasComplementaryFixedPointGap_of_isMinimalAuxiliaryDim
      _ hTP' hσ hTr' hFix' hMin).1 (by rwa [hEq])
    exact ⟨_, hD, hle, _, σ, hTP', hσ, hTr', hFix',
      isNormal_of_hasComplementaryFixedPointGap_with_posDef hgap hσ, hEq⟩
  · rintro ⟨D₀, hD, -, B, σ, hTP', hσ, hTr', hFix', hB, hEq⟩
    have : NeZero D₀ := ⟨hD.ne'⟩
    obtain ⟨τ, hP, hτ⟩ := exists_hasComplementaryFixedPointGap_posDef_of_isNormal B hTP' hB
    rw [← hEq]
    exact TNLean.MPS.ParentHamiltonian.isPureQuasiLocalState_quasiLocalExpectation
      (hasComplementaryFixedPointGap_of_trace_eq_one hP hτ hTr' hFix') hσ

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
        (∀ N, HasGapAboveKernel (chainTranslates R N h).hamiltonian δ) ∧
        ∃ γ : ℝ, 0 < γ ∧ HasPureCommutatorGap h γ := by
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
