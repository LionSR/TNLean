/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.ParentHamiltonian.Commuting.SectorGraph.BeigiLoopFixedPoint
import TNLean.MPS.ParentHamiltonian.Commuting.SectorGraph.BeigiSectorGraphConstruction
import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.BNTDirectSumBasis
import TNLean.MPS.CanonicalForm.RenormalizationFixedPoint.ResidualIsometry
import TNLean.MPS.Transfer.Scaling

/-!
# Identification of Beigi loop sectors with normal tensors

This file develops the normal-tensor comparison needed to identify the loop-product ground
states in Beigi's classification with the basis of normal tensors of a matrix product state.

The conversion lemma below relates the project's algebraic normality predicate to the spectral
normal-tensor predicate of Cirac--Pérez-García--Schuch--Verstraete. It is an input to the
identification asserted in arXiv:1606.00608, line 1307. Its primitive-transfer ingredient is
the equivalence between eventual full Kraus rank and strong irreducibility in
arXiv:0909.5347, Proposition 3, together with the Perron--Frobenius theorem for irreducible
completely positive maps (Wolf, Theorem 6.3). The companion conversion from an algebraically
normal left-canonical tensor is `isNormalTensor_of_isNormal_leftCanonical` in
`TNLean/MPS/CanonicalForm/NormalTensorGauge.lean`.

The final theorem applies the comparison familywise to the distinct BNT basis
sectors and derives transfer idempotence of their multiplicity-one, unit-weight
direct sum from the all-chain NNCPH ground-space condition.
-/

open MPTensor

open scoped Matrix BigOperators ComplexOrder
open FiniteWeightedDigraph

namespace MPSTensor

variable {d D : ℕ}

/-- The transfer-idempotent normal-tensor criterion on the alphabet `Fin d`. -/
private theorem isNormalTensor_of_isNormal_isTransferIdempotent_fin [NeZero D]
    (A : MPSTensor d D) (hNormal : Kraus.IsNormal A)
    (hRFP : IsTransferIdempotent A) : IsNormalTensor A := by
  have hInjective : Kraus.IsInjective A := rfp_nt_structural A hNormal hRFP
  have hIrr : Kraus.IsIrreducibleFamily A :=
    isIrreducibleFamily_of_isNormal A hNormal
  have hApply : ∃ i, A i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hOne : (1 : Matrix (Fin D) (Fin D) ℂ) ∈
        Submodule.span ℂ (Set.range A) := by
      rw [hInjective]
      exact Submodule.mem_top
    have hle : Submodule.span ℂ (Set.range A) ≤ ⊥ :=
      Submodule.span_le.mpr fun X hX => by
        obtain ⟨i, rfl⟩ := hX
        simp [hzero i]
    have hOneZero : (1 : Matrix (Fin D) (Fin D) ℂ) = 0 := by
      simpa using hle hOne
    have hD : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
    let i : Fin D := ⟨0, hD⟩
    have := congrFun (congrFun hOneZero i) i
    simp [i] at this
  obtain ⟨ρ, r, hρ, hr, hρeig⟩ :=
    exists_posDef_transferMap_eigenvector_of_irreducible A hIrr hApply
  have hρne : ρ ≠ 0 := (Matrix.PosDef.isUnit hρ).ne_zero
  have hIdemρ : Kraus.transferMap A (Kraus.transferMap A ρ) = Kraus.transferMap A ρ := by
    exact DFunLike.congr_fun hRFP ρ
  have hrIdem : (r : ℂ) * (r : ℂ) = (r : ℂ) := by
    have hzero : (((r : ℂ) * (r : ℂ) - (r : ℂ)) • ρ) = 0 := by
      calc
        (((r : ℂ) * (r : ℂ) - (r : ℂ)) • ρ) =
            ((r : ℂ) * (r : ℂ)) • ρ - (r : ℂ) • ρ := by
              rw [sub_smul]
        _ = Kraus.transferMap A (Kraus.transferMap A ρ) - Kraus.transferMap A ρ := by
              rw [hρeig, map_smul, hρeig, smul_smul]
        _ = 0 := sub_eq_zero.mpr hIdemρ
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hρne)
  have hrOneComplex : (r : ℂ) = 1 := by
    have hrne : (r : ℂ) ≠ 0 := by
      exact_mod_cast hr.ne'
    apply mul_left_cancel₀ hrne
    simpa only [mul_one] using hrIdem
  have hrOne : r = 1 := by
    exact_mod_cast hrOneComplex
  subst r
  have huniq : ∀ μ : ℂ, Module.End.HasEigenvalue (Kraus.transferMap A) μ →
      ‖μ‖ = (1 : ℝ) → μ = (1 : ℂ) := by
    intro μ hμ hμnorm
    obtain ⟨X, hX⟩ := hμ.exists_hasEigenvector
    have hXeq : Kraus.transferMap A X = μ • X :=
      Module.End.mem_eigenspace_iff.mp (Module.End.hasEigenvector_iff.mp hX).1
    have hXne : X ≠ 0 := (Module.End.hasEigenvector_iff.mp hX).2
    have hIdemX : Kraus.transferMap A (Kraus.transferMap A X) = Kraus.transferMap A X := by
      exact DFunLike.congr_fun hRFP X
    have hμIdem : μ * μ = μ := by
      have hzero : ((μ * μ - μ) • X) = 0 := by
        calc
          ((μ * μ - μ) • X) = (μ * μ) • X - μ • X := by rw [sub_smul]
          _ = Kraus.transferMap A (Kraus.transferMap A X) - Kraus.transferMap A X := by
                rw [hXeq, map_smul, hXeq, smul_smul]
          _ = 0 := sub_eq_zero.mpr hIdemX
      exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hXne)
    have hμne : μ ≠ 0 := Complex.ne_zero_of_norm_eq_one hμnorm
    apply mul_left_cancel₀ hμne
    simpa only [mul_one] using hμIdem
  have hScaled : IsNormalTensor (fun i =>
      (((Real.sqrt (1 : ℝ) : ℝ) : ℂ))⁻¹ • A i) :=
    isNormalTensor_invSqrt_smul_of_unique_peripheral A hIrr ρ 1 hρ (by norm_num)
      (by simpa using hρeig) huniq
  simpa using hScaled

/-- A transfer-idempotent algebraically normal tensor is a spectrally normalized normal tensor.

Algebraic normality gives irreducibility by arXiv:0909.5347, Proposition 3. Wolf's
Perron--Frobenius theorem (Theorem 6.3) supplies a positive-definite eigenvector with positive
eigenvalue. Transfer idempotence forces that eigenvalue, and every nonzero eigenvalue, to be
one. The spectral normalization of arXiv:1606.00608, lines 224--235, is therefore trivial.
This conversion applies in particular to the loop tensors used in the BNT identification at
arXiv:1606.00608, line 1307.

The alphabet is any finite type: the statement is relabelled along `Fintype.equivFin`. -/
theorem isNormalTensor_of_isNormal_isTransferIdempotent {α : Type*} [Fintype α] [NeZero D]
    (A : MPTensor α (Fin D)) (hNormal : Kraus.IsNormal A)
    (hRFP : IsTransferIdempotent A) : IsNormalTensor A := by
  classical
  let e := Fintype.equivFin α
  have h := isNormalTensor_of_isNormal_isTransferIdempotent_fin (Kraus.reindexPhysical e.symm A)
    ((isNormal_reindexPhysical_equiv e.symm A).2 hNormal)
    (by rw [IsTransferIdempotent, Kraus.transferMap_reindexPhysical_equiv]; exact hRFP)
  have hA : Kraus.reindexPhysical e (Kraus.reindexPhysical e.symm A) = A := by
    funext i; simp [Kraus.reindexPhysical]
  exact hA ▸ h.reindexPhysical e

/-- Eventual containment in a finite asymptotically orthonormal family of normal MPV states
forces phase equivalence with one member of the family.

The normal-tensor hypotheses are those of arXiv:1606.00608, lines 231--235. If no member were
MPV-phase equivalent to `A`, Corollary `eqV` (lines 1121--1128) would make every mixed overlap
with `A` tend to zero. Adjoining `A` to the given asymptotically orthonormal family would then
produce an eventually linearly independent family, contradicting the assumed span containment.
This is the finite-family argument underlying the BNT identification used at
arXiv:1606.00608, line 1307; algebraic normal tensors enter that application through quantum
Wielandt Proposition 3 (arXiv:0909.5347) and Wolf, Theorem 6.3.
-/
theorem exists_mpvBlockPhaseEquiv_of_mem_span_eventually
    {D₀ : ℕ}
    {A : MPSTensor d D₀} (hA : IsNormalTensor A)
    {ι : Type*} [Finite ι] {dim : ι → ℕ}
    (B : (j : ι) → MPSTensor d (dim j))
    (hB : ∀ j, IsNormalTensor (B j))
    (hBCross : ∀ i j, i ≠ j →
      Filter.Tendsto (fun N => mpvOverlap (α := Fin d) (B i) (B j) N)
        Filter.atTop (nhds 0))
    (hMem : ∀ᶠ N in Filter.atTop,
      mpvState (α := Fin d) A N ∈
        Submodule.span ℂ (Set.range fun j : ι => mpvState (α := Fin d) (B j) N)) :
    ∃ j, MPVBlockPhaseEquiv A (B j) := by
  have : ∀ j, NeZero (dim j) := fun j ↦ ⟨(hB j).bondDim_ne_zero⟩
  have : NeZero D₀ := ⟨hA.bondDim_ne_zero⟩
  classical
  by_contra hNo
  push Not at hNo
  let C :
      (x : Option ι) → MPSTensor d (Option.rec D₀ dim x) :=
    fun x => Option.rec A B x
  have hSelf : ∀ x,
      Filter.Tendsto (fun N => mpvOverlap (α := Fin d) (C x) (C x) N)
        Filter.atTop (nhds (1 : ℂ)) := by
    intro x
    cases x with
    | none => simpa [C] using hA.selfOverlap_tendsto_one
    | some j => simpa [C] using (hB j).selfOverlap_tendsto_one
  have hCross : ∀ x y, x ≠ y →
      Filter.Tendsto (fun N => mpvOverlap (α := Fin d) (C x) (C y) N)
        Filter.atTop (nhds (0 : ℂ)) := by
    intro x y hxy
    cases x with
    | none =>
        cases y with
        | none => exact (hxy rfl).elim
        | some j =>
            simpa [C] using
              overlap_tendsto_zero_of_not_mpvBlockPhaseEquiv hA (hB j) (hNo j)
    | some i =>
        cases y with
        | none =>
            simpa [C] using
              tendsto_mpvOverlap_zero_swap A (B i)
                (overlap_tendsto_zero_of_not_mpvBlockPhaseEquiv hA (hB i) (hNo i))
        | some j =>
            have hij : i ≠ j := by
              intro hij
              exact hxy (congrArg some hij)
            simpa [C] using hBCross i j hij
  have hLI : ∀ᶠ N in Filter.atTop,
      LinearIndependent ℂ (fun x : Option ι => mpvState (α := Fin d) (C x) N) :=
    eventually_linearIndependent_of_finite_overlap_tendsto_orthonormal C hSelf hCross
  obtain ⟨NLI, hNLI⟩ := Filter.eventually_atTop.1 hLI
  obtain ⟨NMem, hNMem⟩ := Filter.eventually_atTop.1 hMem
  let N := max NLI NMem
  have hLIN := hNLI N (Nat.le_max_left NLI NMem)
  have hNmem := hNMem N (Nat.le_max_right NLI NMem)
  have hNotMem : mpvState (α := Fin d) A N ∉
      Submodule.span ℂ (Set.range fun j : ι => mpvState (α := Fin d) (B j) N) := by
    simpa [C, Function.comp_def] using (linearIndependent_option.mp hLIN).2
  exact hNotMem hNmem

/-- An explicit unit-phase gauge relation transports transfer idempotence.

Virtual conjugation preserves the physical blocking relation, hence transfer idempotence, and
unit-phase multiplication leaves the transfer map unchanged. This is the covariance needed for
the BNT identification at arXiv:1606.00608, line 1307. The unit normalization is the normal-tensor
normalization of lines 224--235, related to algebraic normality by quantum Wielandt Proposition 3
(arXiv:0909.5347) and Wolf, Theorem 6.3.
-/
theorem isTransferIdempotent_of_unit_gaugePhase
    (A B : MPSTensor d D) (X : GL (Fin D) ℂ) (ζ : ℂ) (hζ : ‖ζ‖ = 1)
    (hrel : ∀ i, B i = ζ • ((X : Matrix (Fin D) (Fin D) ℂ) * A i *
      (↑(X⁻¹) : Matrix (Fin D) (Fin D) ℂ)))
    (hRFP : IsTransferIdempotent A) : IsTransferIdempotent B := by
  let C : MPSTensor d D := fun i =>
    (X : Matrix (Fin D) (Fin D) ℂ) * A i *
      (↑(X⁻¹) : Matrix (Fin D) (Fin D) ℂ)
  have hGauge : GaugeEquiv A C := ⟨X, fun _ => rfl⟩
  have hCRFP : IsTransferIdempotent C := hGauge.isTransferIdempotent_iff.mp hRFP
  have hTensor : B = fun i => ζ • C i := by
    funext i
    simpa [C] using hrel i
  have hMap : Kraus.transferMap B = Kraus.transferMap C := by
    rw [hTensor]
    exact transferMap_smul_eq_of_norm_eq_one C ζ hζ
  rw [IsTransferIdempotent, hMap]
  exact hCRFP

/-- Transport across an equality of bond dimensions preserves transfer idempotence.

This isolates the dependent cast used in the BNT identification at arXiv:1606.00608,
line 1307. The surrounding normal-tensor normalization is that of lines 224--235 and is
related to algebraic normality by quantum Wielandt Proposition 3 (arXiv:0909.5347) and
Wolf, Theorem 6.3.
-/
theorem isTransferIdempotent_cast_iff
    {D₁ D₂ : ℕ} (hdim : D₁ = D₂) (A : MPSTensor d D₁) :
    IsTransferIdempotent (cast (congr_arg (MPSTensor d) hdim) A) ↔
      IsTransferIdempotent A := by
  subst D₂
  rfl

/-- Gauge-phase equivalence between normal tensors transports transfer idempotence.

For spectrally normalized normal tensors, the scalar in a gauge-phase relation has unit norm by
the self-overlap normalization of arXiv:1606.00608, Lemma `equalMPS`, lines 1080--1097. The
preceding unit-phase covariance therefore applies. This is the form needed in the BNT
identification at arXiv:1606.00608, line 1307. Algebraic normality reaches these hypotheses by
quantum Wielandt Proposition 3 (arXiv:0909.5347), Wolf, Theorem 6.3, and the spectral
normalization of arXiv:1606.00608, lines 224--235.
-/
theorem _root_.MPTensor.GaugePhaseEquiv.isTransferIdempotent
    {A B : MPSTensor d D} (h : GaugePhaseEquiv A B)
    (hA : IsNormalTensor A) (hB : IsNormalTensor B)
    (hRFP : IsTransferIdempotent A) : IsTransferIdempotent B := by
  have : NeZero D := ⟨hA.bondDim_ne_zero⟩
  obtain ⟨X, ζ, _hζ, hrel⟩ := h
  have hζnorm : ‖ζ‖ = 1 :=
    norm_eq_one_of_gaugePhase_cast_of_isNormalTensor hA hB rfl (by simpa using hrel)
  exact isTransferIdempotent_of_unit_gaugePhase A B X ζ hζnorm hrel hRFP

/-- Eventual constancy of the Euclidean parent-ground-space dimension under eventual linear
independence of the spanning family and the all-chain NNCPH hypotheses. -/
private theorem
    eventually_groundSpace_hamiltonian_parentRingInteraction_finrank_eq_of_eventually_li
    {r : ℕ} {dim : Fin r → ℕ} {A : (j : Fin r) → MPSTensor d (dim j)}
    {B : MPSTensor d D}
    (hLI : ∃ N₀ : ℕ, ∀ N > N₀,
      LinearIndependent ℂ (fun j : Fin r => mpvState (α := Fin d) (A j) N))
    (hNNCPH : HasNNCPHGroundSpaces B A) :
    ∃ c N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ < N, haveI : NeZero N := ⟨Nat.ne_zero_of_lt hN⟩;
      Module.finrank ℂ (ManyBody.groundSpace (parentRingInteraction B 2 N).hamiltonian 0) = c := by
  obtain ⟨N₀, hLI⟩ := hLI
  refine ⟨r, max N₀ 2, ?_⟩
  intro N hN
  have : NeZero N := ⟨Nat.ne_zero_of_lt hN⟩
  have hN₀ : N₀ < N := lt_of_le_of_lt (Nat.le_max_left N₀ 2) hN
  have hTwo : 2 < N := lt_of_le_of_lt (Nat.le_max_right N₀ 2) hN
  have hImage : LinearIndependent ℂ
      ((WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin d) N)).symm.toLinearMap ∘
        fun j : Fin r => (mpv (A j) : NSiteSpace (Fin d) N)) := by
    convert hLI N hN₀ using 1
    funext j
    ext σ
    simp [Function.comp_apply, mpvState_apply]
  have hCoefficients : LinearIndependent ℂ
      (fun j : Fin r => (mpv (A j) : NSiteSpace (Fin d) N)) :=
    LinearIndependent.of_comp
      (WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin d) N)).symm.toLinearMap hImage
  rw [groundSpace_hamiltonian_parentRingInteraction_eq_map_ker,
    (hNNCPH N hTwo).groundSpaceSpanning, bntMPSVectorSpan]
  refine (LinearEquiv.finrank_map_eq
    (WithLp.linearEquiv 2 ℂ (NSiteSpace (Fin d) N)).symm _).trans ?_
  simpa using finrank_span_eq_card hCoefficients

/-- The normalized minimal loop MPV state is the corresponding Euclidean loop-product state
times the inverse bond norm at every site. -/
private theorem BeigiSectorGraphData.mpvState_normalizedMinimalLoopTensor
    {A : MPSTensor d D} (F : BeigiSectorGraphData A) (l : Loop F.edgeWeight)
    {N : ℕ} [NeZero N] :
    mpvState (α := Fin d) (F.normalizedMinimalLoopTensor l) N =
      (((F.loopBondNorm l : ℂ)⁻¹) ^ N) • WithLp.toLp 2 (F.loopProductState l) := by
  apply PiLp.ext
  intro s
  change mpv (F.normalizedMinimalLoopTensor l) s =
    ((F.loopBondNorm l : ℂ)⁻¹) ^ N * F.loopProductState l s
  exact F.mpv_normalizedMinimalLoopTensor l s

/-- Distinct normalized minimal loop tensors have vanishing overlap at every positive length,
and hence asymptotically. -/
private theorem BeigiSectorGraphData.normalizedMinimalLoopTensor_overlap_tendsto_zero
    {A : MPSTensor d D} (F : BeigiSectorGraphData A) {l m : Loop F.edgeWeight}
    (hlm : l ≠ m) :
    Filter.Tendsto
      (fun N => mpvOverlap (α := Fin d) (F.normalizedMinimalLoopTensor l)
        (F.normalizedMinimalLoopTensor m) N)
      Filter.atTop (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  refine (Filter.eventually_gt_atTop 0).mono ?_
  intro N hN
  let : NeZero N := ⟨hN.ne'⟩
  symm
  change mpvOverlap (α := Fin d) (F.normalizedMinimalLoopTensor l)
    (F.normalizedMinimalLoopTensor m) N = 0
  rw [mpvOverlap_eq_star_mpvInner, mpvInner,
    F.mpvState_normalizedMinimalLoopTensor l,
    F.mpvState_normalizedMinimalLoopTensor m]
  simp [F.inner_toLp_loopProductState_eq_zero_of_ne hlm]

/-- A periodic MPV state in the parent ground space belongs to the span of the
normalized minimal-loop MPV states. -/
private theorem BeigiSectorGraphData.mpvState_mem_span_normalizedMinimalLoopTensor
    {D' : ℕ} {B : MPSTensor d D} (F : BeigiSectorGraphData B)
    (hparent : ∃ c N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ < N, haveI : NeZero N := ⟨Nat.ne_zero_of_lt hN⟩;
      Module.finrank ℂ (ManyBody.groundSpace (parentRingInteraction B 2 N).hamiltonian 0) = c)
    {C : MPSTensor d D'} {N : ℕ} (hN : 2 < N)
    (hGround : haveI : NeZero N := ⟨by omega⟩;
      mpvState (α := Fin d) C N ∈
        ManyBody.groundSpace (parentRingInteraction B 2 N).hamiltonian 0) :
    mpvState (α := Fin d) C N ∈
      Submodule.span ℂ (Set.range fun l : Loop F.edgeWeight =>
        mpvState (α := Fin d) (F.normalizedMinimalLoopTensor l) N) := by
  let : NeZero N := ⟨by omega⟩
  have hLoopSpan :=
    F.span_toLp_loopProductState_eq_groundSpace hparent hN
  have hInLoopSpan : mpvState (α := Fin d) C N ∈
      Submodule.span ℂ
        (Set.range fun l : Loop F.edgeWeight => WithLp.toLp 2 (F.loopProductState l)) := by
    rw [hLoopSpan]
    exact hGround
  apply (Submodule.span_le.mpr ?_) hInLoopSpan
  rintro _ ⟨l, rfl⟩
  let c : ℂ := ((F.loopBondNorm l : ℂ)⁻¹) ^ N
  have hc : c ≠ 0 := by
    exact pow_ne_zero N (inv_ne_zero (Complex.ofReal_ne_zero.mpr (F.loopBondNorm_ne_zero l)))
  have hNormalized : mpvState (α := Fin d) (F.normalizedMinimalLoopTensor l) N ∈
      Submodule.span ℂ (Set.range fun k : Loop F.edgeWeight =>
        mpvState (α := Fin d) (F.normalizedMinimalLoopTensor k) N) :=
    Submodule.subset_span ⟨l, rfl⟩
  have hScaled := Submodule.smul_mem
    (Submodule.span ℂ (Set.range fun k : Loop F.edgeWeight =>
      mpvState (α := Fin d) (F.normalizedMinimalLoopTensor k) N)) c⁻¹ hNormalized
  have hEq : WithLp.toLp 2 (F.loopProductState l) =
      c⁻¹ • mpvState (α := Fin d) (F.normalizedMinimalLoopTensor l) N := by
    rw [F.mpvState_normalizedMinimalLoopTensor l, smul_smul, inv_mul_cancel₀ hc, one_smul]
  change WithLp.toLp 2 (F.loopProductState l) ∈
    Submodule.span ℂ (Set.range fun k : Loop F.edgeWeight =>
      mpvState (α := Fin d) (F.normalizedMinimalLoopTensor k) N)
  rw [hEq]
  exact hScaled

/-- The periodic MPV state of the NNCPH tensor eventually belongs to the span of the normalized
minimal loop MPV states. -/
private theorem BeigiSectorGraphData.eventually_mpvState_mem_span_normalizedMinimalLoopTensor
    {B : MPSTensor d D} (F : BeigiSectorGraphData B)
    (hparent : ∃ c N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ < N, haveI : NeZero N := ⟨Nat.ne_zero_of_lt hN⟩;
      Module.finrank ℂ (ManyBody.groundSpace (parentRingInteraction B 2 N).hamiltonian 0) = c) :
    ∀ᶠ N in Filter.atTop,
      mpvState (α := Fin d) B N ∈
        Submodule.span ℂ (Set.range fun l : Loop F.edgeWeight =>
          mpvState (α := Fin d) (F.normalizedMinimalLoopTensor l) N) := by
  refine Filter.eventually_atTop.mpr ⟨3, ?_⟩
  intro N hN
  have hTwo : 2 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have hGround : mpvState (α := Fin d) B N ∈
      ManyBody.groundSpace (parentRingInteraction B 2 N).hamiltonian 0 := by
    rw [groundSpace_hamiltonian_parentRingInteraction_eq_map_ker, Submodule.mem_map]
    refine ⟨(mpv B : NSiteSpace (Fin d) N), ?_, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ManyBody.Interaction.hamiltonian,
      Matrix.sum_mulVec]
    apply Finset.sum_eq_zero
    intro i _hi
    exact parentRingInteraction_term_mulVec_mpv B 2 N i
  exact F.mpvState_mem_span_normalizedMinimalLoopTensor hparent hTwo hGround

/-- Each BNT component in an all-chain NNCPH ground-space family eventually
belongs to the span of the normalized minimal-loop MPV states. -/
private theorem
    BeigiSectorGraphData.eventually_component_mpvState_mem_span_normalizedMinimalLoopTensor
    {r : ℕ} {dim : Fin r → ℕ} {A : (j : Fin r) → MPSTensor d (dim j)}
    {B : MPSTensor d D} (F : BeigiSectorGraphData B)
    (hparent : ∃ c N₀ : ℕ, ∀ N : ℕ, ∀ hN : N₀ < N, haveI : NeZero N := ⟨Nat.ne_zero_of_lt hN⟩;
      Module.finrank ℂ (ManyBody.groundSpace (parentRingInteraction B 2 N).hamiltonian 0) = c)
    (hNNCPH : HasNNCPHGroundSpaces B A) (j : Fin r) :
    ∀ᶠ N in Filter.atTop,
      mpvState (α := Fin d) (A j) N ∈
        Submodule.span ℂ (Set.range fun l : Loop F.edgeWeight =>
          mpvState (α := Fin d) (F.normalizedMinimalLoopTensor l) N) := by
  refine Filter.eventually_atTop.mpr ⟨3, ?_⟩
  intro N hN
  have hTwo : 2 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have hGround : mpvState (α := Fin d) (A j) N ∈
      ManyBody.groundSpace (parentRingInteraction B 2 N).hamiltonian 0 := by
    rw [groundSpace_hamiltonian_parentRingInteraction_eq_map_ker, Submodule.mem_map]
    refine ⟨(mpv (A j) : NSiteSpace (Fin d) N), ?_, rfl⟩
    rw [(hNNCPH N hTwo).groundSpaceSpanning, bntMPSVectorSpan]
    exact Submodule.subset_span ⟨j, rfl⟩
  exact F.mpvState_mem_span_normalizedMinimalLoopTensor hparent hTwo hGround

/-- Each normalized minimal loop tensor is a spectrally normalized normal tensor. -/
private theorem BeigiSectorGraphData.normalizedMinimalLoopTensor_isNormalTensor
    {A : MPSTensor d D} (F : BeigiSectorGraphData A) (l : Loop F.edgeWeight) :
    IsNormalTensor (F.normalizedMinimalLoopTensor l) := by
  have : NeZero (F.loopSchmidtRank l) := ⟨(F.loopSchmidtRank_pos l).ne'⟩
  exact isNormalTensor_of_isNormal_isTransferIdempotent
    (F.normalizedMinimalLoopTensor l)
    (F.normalizedMinimalLoopTensor_isNormal l)
    (F.normalizedMinimalLoopTensor_isTransferIdempotent l)

/-- A block-phase match of a normal tensor with a transfer-idempotent normal tensor transports
transfer idempotence. -/
private theorem isTransferIdempotent_of_mpvBlockPhaseEquiv
    {D' : ℕ} {B : MPSTensor d D} {C : MPSTensor d D'}
    (hB : IsNormalTensor B) (hC : IsNormalTensor C)
    (hCRFP : IsTransferIdempotent C) (h : MPVBlockPhaseEquiv B C) :
    IsTransferIdempotent B := by
  obtain ⟨hdim, hGauge⟩ := h.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor hB hC
  have hCastNormal :
      IsNormalTensor (cast (congr_arg (MPSTensor d) hdim) B) :=
    (isNormalTensor_cast_iff hdim B).2 hB
  have hCastRFP :
      IsTransferIdempotent (cast (congr_arg (MPSTensor d) hdim) B) :=
    (gaugePhaseEquiv_symm_same_dim hGauge).isTransferIdempotent hC hCastNormal hCRFP
  exact (isTransferIdempotent_cast_iff hdim B).1 hCastRFP

/-- All-chain nearest-neighbor commuting parent-Hamiltonian ground spaces imply transfer
idempotence for a normal left-canonical representative.

The all-chain NNCPH hypotheses give Beigi's finite sector graph, whose positive loops span the
parent ground space. The normalized minimal loop tensors are normal fixed points. The finite
normal-family span argument therefore matches the original tensor to one loop tensor by a unit
phase and an invertible virtual gauge, which transports transfer idempotence.

Source: CPSV16, proof of Theorem 3.10 at line 1307; Beigi,
J. Phys. A 45 (2012) 025306, Sections III--IV; algebraic-to-spectral normality uses quantum Wielandt
Proposition 3 (arXiv:0909.5347) and Wolf, Theorem 6.3.

**Scope restriction (normal representative):** CPSV16, Theorem 3.10 is stated for a tensor in
canonical form. This theorem proves its reverse implication for one explicitly normal and
left-canonical representative, together with the all-chain ground-space condition for a family
`A` whose matrix product vectors are eventually linearly independent. This is the last clause of
a basis of normal tensors (arXiv:1606.00608, lines 271--274); the normality and spanning
clauses are not needed. In the source canonical decomposition, normality selects the
one-sector case \(g=1\), for which a source-level proof need not use Beigi's
finite-degeneracy classification. The present formal proof nevertheless uses the finite
sector graph and its loop-span theorem as an intermediate route to the gauge-phase match.
The familywise theorem below proves the multi-sector case for the
multiplicity-one, unit-weight basis direct sum. The unrestricted repeated-copy
and raw-weight canonical-form case remains unproved.
This restriction is documented in `docs/paper-gaps/cpsv16_nncph_ground_state_scope.tex`.
-/
theorem nncph_implies_rfp
    (B : MPSTensor d D) [NeZero D]
    {r : ℕ} {dim : Fin r → ℕ} (A : (j : Fin r) → MPSTensor d (dim j))
    (hLI : ∃ N₀ : ℕ, ∀ N > N₀,
      LinearIndependent ℂ (fun j : Fin r => mpvState (α := Fin d) (A j) N))
    (hNNCPH : HasNNCPHGroundSpaces B A)
    (hNT : Kraus.IsNormal B) (hLeft : IsLeftCanonical B) :
    IsTransferIdempotent B := by
  classical
  have hNNCPH3 : IsNNCPH B 3 := (hNNCPH 3 (by omega)).isNNCPH
  let F : BeigiSectorGraphData B := hNNCPH3.beigiSectorGraphData
  let : ∀ l : Loop F.edgeWeight, NeZero (F.loopSchmidtRank l) :=
    fun l => ⟨(F.loopSchmidtRank_pos l).ne'⟩
  have hBNormal : IsNormalTensor B :=
    isNormalTensor_of_isNormal_leftCanonical B hNT hLeft
  have hLoopNormal : ∀ l : Loop F.edgeWeight,
      IsNormalTensor (F.normalizedMinimalLoopTensor l) :=
    F.normalizedMinimalLoopTensor_isNormalTensor
  have hparent :=
    eventually_groundSpace_hamiltonian_parentRingInteraction_finrank_eq_of_eventually_li hLI hNNCPH
  have hMem := F.eventually_mpvState_mem_span_normalizedMinimalLoopTensor hparent
  have hCross : ∀ l m : Loop F.edgeWeight, l ≠ m →
      Filter.Tendsto
        (fun N => mpvOverlap (α := Fin d) (F.normalizedMinimalLoopTensor l)
          (F.normalizedMinimalLoopTensor m) N)
        Filter.atTop (nhds 0) := by
    intro l m hlm
    exact F.normalizedMinimalLoopTensor_overlap_tendsto_zero hlm
  obtain ⟨l, hPhase⟩ :=
    exists_mpvBlockPhaseEquiv_of_mem_span_eventually hBNormal
      F.normalizedMinimalLoopTensor hLoopNormal hCross hMem
  exact isTransferIdempotent_of_mpvBlockPhaseEquiv hBNormal (hLoopNormal l)
    (F.normalizedMinimalLoopTensor_isTransferIdempotent l) hPhase

namespace IsLeftCanonicalBNTPresentation

variable {P : SectorDecomposition (Fin d)}

/-- The all-chain NNCPH ground-space condition for the distinct BNT basis
sectors implies transfer idempotence of their unit-weight direct sum.

The proof follows CPSV16, proof of Theorem 3.10 at line 1307: Beigi's
positive-loop product states span the parent ground spaces, each normal BNT
basis tensor is gauge-phase equivalent to one normalized minimal loop tensor,
distinct basis tensors select distinct locally orthogonal loops, and the
blockwise fixed-point and mixed-transfer equations assemble on the direct sum.

Source: CPSV16, Theorem `thm:main-MPS`, lines 534--541, and its reverse proof
at line 1307; Beigi, J. Phys. A 45 (2012) 025306, Sections III--IV.

**Scope restriction (multiplicity-one unit-weight representative):** This
proves the reverse implication for `directSumTensor P.basis`, containing one
unit-weight copy of each distinct BNT basis sector. It does not prove the
printed theorem for arbitrary raw weights or repeated copies. Documented in
`docs/paper-gaps/cpsv16_nncph_ground_state_scope.tex`. -/
theorem isTransferIdempotent_basisDirectSum_of_hasNNCPHGroundSpaces
    (hCF : IsLeftCanonicalBNTPresentation P)
    (hNNCPH : HasNNCPHGroundSpaces (directSumTensor P.basis) P.basis) :
    IsTransferIdempotent (directSumTensor P.basis) := by
  classical
  let : ∀ j : Fin P.basisCount, NeZero (P.basisDim j) :=
    fun j ↦ ⟨(hCF.basis_dim_pos j).ne'⟩
  have hNNCPH3 : IsNNCPH (directSumTensor P.basis) 3 :=
    (hNNCPH 3 (by omega)).isNNCPH
  let F : BeigiSectorGraphData (directSumTensor P.basis) :=
    hNNCPH3.beigiSectorGraphData
  let : ∀ l : Loop F.edgeWeight, NeZero (F.loopSchmidtRank l) :=
    fun l => ⟨(F.loopSchmidtRank_pos l).ne'⟩
  have hBasisNormal : ∀ j, IsNormalTensor (P.basis j) := by
    intro j
    exact isNormalTensor_of_isNormal_leftCanonical
      (P.basis j) (hCF.basis_isNormal j) (hCF.basis_left_canonical j)
  have hLoopNormal : ∀ l : Loop F.edgeWeight,
      IsNormalTensor (F.normalizedMinimalLoopTensor l) :=
    F.normalizedMinimalLoopTensor_isNormalTensor
  have hparent :=
    eventually_groundSpace_hamiltonian_parentRingInteraction_finrank_eq_of_eventually_li
      hCF.eventually_li hNNCPH
  have hPhaseExists : ∀ j : Fin P.basisCount,
      ∃ l : Loop F.edgeWeight,
        MPVBlockPhaseEquiv (P.basis j) (F.normalizedMinimalLoopTensor l) := by
    intro j
    apply exists_mpvBlockPhaseEquiv_of_mem_span_eventually
      (hBasisNormal j) F.normalizedMinimalLoopTensor hLoopNormal
    · intro l m hlm
      exact F.normalizedMinimalLoopTensor_overlap_tendsto_zero hlm
    · exact
        F.eventually_component_mpvState_mem_span_normalizedMinimalLoopTensor
          hparent hNNCPH j
  let loopOf (j : Fin P.basisCount) : Loop F.edgeWeight :=
    (hPhaseExists j).choose
  have hPhase (j : Fin P.basisCount) :
      MPVBlockPhaseEquiv (P.basis j) (F.normalizedMinimalLoopTensor (loopOf j)) :=
    (hPhaseExists j).choose_spec
  have hLoopOf_ne {j k : Fin P.basisCount} (hjk : j ≠ k) :
      loopOf j ≠ loopOf k := by
    intro hEq
    have hPhaseBack :
        MPVBlockPhaseEquiv (F.normalizedMinimalLoopTensor (loopOf j)) (P.basis k) := by
      rw [hEq]
      exact (hPhase k).symm
    have hPhaseJK : MPVBlockPhaseEquiv (P.basis j) (P.basis k) :=
      (hPhase j).trans hPhaseBack
    obtain ⟨hdim, hGauge⟩ :=
      hPhaseJK.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
        (hBasisNormal j) (hBasisNormal k)
    exact hCF.basis_distinct j k hjk hdim hGauge
  have hBlockRFP : ∀ j : Fin P.basisCount, IsTransferIdempotent (P.basis j) := fun j ↦
    isTransferIdempotent_of_mpvBlockPhaseEquiv (hBasisNormal j) (hLoopNormal (loopOf j))
      (F.normalizedMinimalLoopTensor_isTransferIdempotent (loopOf j)) (hPhase j)
  apply
    (isTransferIdempotent_directSumTensor_iff_pairwise_mixedMapLM_isIdempotentElem
      P.basis).2
  intro j k
  by_cases hjk : j = k
  · subst k
    rw [Kraus.mixedMapLM_self]
    change IsTransferIdempotent (P.basis j)
    exact hBlockRFP j
  · obtain ⟨hdimJ, hGaugeJ⟩ :=
      (hPhase j).dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
        (hBasisNormal j) (hLoopNormal (loopOf j))
    obtain ⟨hdimK, hGaugeK⟩ :=
      (hPhase k).dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
        (hBasisNormal k) (hLoopNormal (loopOf k))
    have hLoopZero :
        Kraus.mixedMapLM
            (F.normalizedMinimalLoopTensor (loopOf j))
            (F.normalizedMinimalLoopTensor (loopOf k)) = 0 :=
      F.normalizedMinimalLoopTensor_mixedMapLM_eq_zero_of_ne (hLoopOf_ne hjk)
    have hCastZero :
        Kraus.mixedMapLM
            (cast (congr_arg (MPSTensor d) hdimJ) (P.basis j))
            (cast (congr_arg (MPSTensor d) hdimK) (P.basis k)) = 0 :=
      mixedMapLM_eq_zero_of_gaugePhaseEquiv hGaugeJ hGaugeK hLoopZero
    have hZero : Kraus.mixedMapLM (P.basis j) (P.basis k) = 0 :=
      (mixedMapLM_cast_eq_zero_iff
        hdimJ hdimK (P.basis j) (P.basis k)).1 hCastZero
    rw [hZero]
    exact IsIdempotentElem.zero

end IsLeftCanonicalBNTPresentation

end MPSTensor
