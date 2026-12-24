/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalGateCertificate
public import TNLean.MPS.MPU.Symmetry.Transposition.PhysicalTransposeSourceFactors
import TNLean.MPS.MPU.StandardForm.SuppliedFourSpinSourceComparison
import QICLean.Analysis.Isometry.UnitaryKronecker
import TNLean.MPS.MPU.Simple.SourceFactorContraction
import TNLean.MPS.MPU.Simple.SourceVCompleteNetwork
import TNLean.MPS.MPU.StandardForm.EvenFamilySourceGauges
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGatesBlocked
import TNLean.Tactic.MatrixReciprocalSmul

/-!
# Unified local criterion for time reversal and transposition

Unifies the local necessity, local sufficiency, and supplied standard-form
criteria for time reversal (`isConj = true`, `ᴴ`, `σ = ±1`) and transposition
(`isConj = false`, `ᵀ`, `‖c‖ = 1`) on a single `isConj : Bool` core.

**Scope restriction (canonical source construction):** The necessity results
concern a supplied standard form or normalized source factors of a reduced
canonical-form-II tensor at even standard-form lengths; see
`docs/paper-gaps/mpu_canonical_form_full_support.tex`,
`docs/paper-gaps/mpu_standard_form_canonical_convention.tex`, and
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`.

Source: arXiv:1703.09188, `PropChiral` (lines 1201--1252) and
`prop:local-char-transposition` (lines 1258--1288).
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor

section PhysicalAntiInvTensor

variable (isConj : Bool) {α : Type*} {D : ℕ}

/-- Tensor-level physical anti-involution (`physicalAdjointTensor` / `physicalTransposeTensor`).
Source: CPSV17, lines 1201--1288. -/
def physicalAntiInvTensor (U : MPTensor (α × α) (Fin D)) : MPTensor (α × α) (Fin D) :=
  match isConj with | true => physicalAdjointTensor U | false => physicalTransposeTensor U

private theorem mpo_physicalAntiInvTensor (U : MPTensor (α × α) (Fin D)) (N : ℕ) :
    mpo (physicalAntiInvTensor isConj U) N = applyAntiInvolution isConj (mpo U N) := by
  cases isConj with
  | true => exact mpo_physicalAdjointTensor_eq_conjTranspose U N
  | false => exact mpo_physicalTransposeTensor U N

private theorem source_ranks_physicalAntiInvTensor [Finite α] (U : MPTensor (α × α) (Fin D)) :
    r[physicalAntiInvTensor isConj U] = ℓ[U] ∧ ℓ[physicalAntiInvTensor isConj U] = r[U] := by
  let := Fintype.ofFinite α
  cases isConj with
  | true => exact ⟨rightRank_physicalAdjointTensor U, leftRank_physicalAdjointTensor U⟩
  | false => exact source_ranks_physicalTransposeTensor U

private noncomputable def cfii_physicalAntiInvTensor [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) :
    IsMPUCanonicalFormII (MPOTensor.physicalAntiInvTensor isConj U) where
  isMPU := match isConj with
    | true => hU.physicalAdjointTensor.isMPU | false => hU.physicalTransposeTensor.isMPU
  cfii := match isConj with
    | true => hU.physicalAdjointTensor.cfii | false => hU.physicalTransposeTensor.cfii
  fullSupport_eq := match isConj with
    | true => hU.physicalAdjointTensor.fullSupport_eq
    | false => hU.physicalTransposeTensor.fullSupport_eq
  ρ := hU.ρ
  ρ_posDef := hU.ρ_posDef
  ρ_isDiag := hU.ρ_isDiag
  ρ_trace := hU.ρ_trace
  ρ_fixed := match isConj with
    | true => hU.physicalAdjointTensor.ρ_fixed | false => hU.physicalTransposeTensor.ρ_fixed

private theorem isMPUSimple_physicalAntiInvTensor [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    IsMPUSimple (MPOTensor.physicalAntiInvTensor isConj U) := by
  cases isConj with
  | true => exact hU.isMPUSimple_physicalAdjointTensor hsimple
  | false => exact hU.isMPUSimple_physicalTransposeTensor hsimple

private noncomputable def sourceFactors_physicalAntiInv [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (S : SourceFactors U hU.ρ) (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α) :
    SourceFactors (MPOTensor.physicalAntiInvTensor isConj U) hU.ρ :=
  match isConj with
  | true => SourceFactors.physicalAdjoint hU hsimple S hr hl
  | false => SourceFactors.physicalTranspose hU hsimple S hr hl

private theorem sourceU_physicalAntiInv [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (S : SourceFactors U hU.ρ) (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α) :
    SourceFactors.sourceU (MPOTensor.physicalAntiInvTensor isConj U)
        (sourceFactors_physicalAntiInv isConj hU hsimple S hr hl) =
      Matrix.reindex
        (Equiv.prodCongr (finCongr (source_ranks_physicalAntiInvTensor isConj U).right.symm)
          (finCongr (source_ranks_physicalAntiInvTensor isConj U).left.symm))
        (Equiv.refl _) (applyAntiInvolution isConj (SourceFactors.sourceV U S)) := by
  cases isConj with
  | true => exact SourceFactors.sourceU_physicalAdjoint hU hsimple S hr hl
  | false => exact SourceFactors.sourceU_physicalTranspose hU hsimple S hr hl

private theorem sourceV_physicalAntiInv [Fintype α] [DecidableEq α]
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (S : SourceFactors U hU.ρ) (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α) :
    SourceFactors.sourceV (MPOTensor.physicalAntiInvTensor isConj U)
        (sourceFactors_physicalAntiInv isConj hU hsimple S hr hl) =
      Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr (source_ranks_physicalAntiInvTensor isConj U).left.symm)
          (finCongr (source_ranks_physicalAntiInvTensor isConj U).right.symm))
        (applyAntiInvolution isConj (SourceFactors.sourceU U S)) := by
  cases isConj with
  | true => exact SourceFactors.sourceV_physicalAdjoint hU hsimple S hr hl
  | false => exact SourceFactors.sourceV_physicalTranspose hU hsimple S hr hl

/-- Even-chain anti-involution symmetry forces both source ranks to equal the physical
dimension. Source: CPSV17, lines 1196--1207 and 1258--1264. -/
theorem IsMPUCanonicalFormII.sourceRanks_eq_phys_of_even_mpo_eq_antiInv
    [Fintype α] [DecidableEq α] {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (hSym : ∀ N : ℕ, 1 < N → Even N → mpo U N = applyAntiInvolution isConj (mpo U N)) :
    r[U] = Fintype.card α ∧ ℓ[U] = Fintype.card α := by
  have hranks := hU.source_ranks_eq_of_mpo_eq_even (cfii_physicalAntiInvTensor isConj hU)
    fun N hN heven ↦ (hSym N hN heven).trans (mpo_physicalAntiInvTensor isConj U N).symm
  have hbal : ℓ[U] = r[U] := by
    simpa only [(source_ranks_physicalAntiInvTensor isConj U).left] using hranks.left
  have hprod : r[U] * ℓ[U] = Fintype.card α * Fintype.card α :=
    (hU.isMPUSimple_tfae.out 1 2).mp hsimple
  rw [← hbal] at hprod
  have hℓ : ℓ[U] = Fintype.card α := (mul_self_inj (Nat.zero_le _) (Nat.zero_le _)).mp hprod
  exact ⟨hbal.symm.trans hℓ, hℓ⟩

/-- Even-chain anti-involution symmetry forces square intermediate ranks for any supplied
standard form in a canonical ambient tensor. Source: CPSV17, lines 1201--1288. -/
theorem TwoSiteStandardFormData.intermediateRanks_eq_phys_of_even_mpo_eq_antiInv
    [Fintype α] [DecidableEq α] {ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hSym : ∀ N : ℕ, 1 < N → Even N → mpo W N = applyAntiInvolution isConj (mpo W N)) :
    r = Fintype.card α ∧ ℓ = Fintype.card α := by
  obtain ⟨hr, hl⟩ := hW.sourceRanks_eq_phys_of_even_mpo_eq_antiInv isConj (S.isMPUSimple hW) hSym
  have hpos : (Fintype.card α) ≠ 0 := (Fintype.card_pos_iff.mpr S.phys_nonempty).ne'
  have hsq : Fintype.card (Fin 2 → α) = Fintype.card α * Fintype.card α := by simp [pow_two]
  rw [hsq] at hr hl
  exact ⟨mul_left_cancel₀ hpos (S.sourceRanks_eq.left.symm.trans hr),
    mul_right_cancel₀ hpos (S.sourceRanks_eq.right.symm.trans hl)⟩

end PhysicalAntiInvTensor

section LocalCertificateCore

private theorem antiInv_local_phase_of_gate_gauges (isConj : Bool)
    {ι P : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype P]
    (A : Matrix (ι × ι) P ℂ) (B : Matrix P (ι × ι) ℂ) (hA : A.IsCoisometry)
    (X Y : Matrix.unitaryGroup ι ℂ)
    (hfirst : applyAntiInvolution isConj B = ((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) * A)
    (hsecond : applyAntiInvolution isConj A = B * ((Y : Matrix ι ι ℂ)ᴴ ⊗ₖ (X : Matrix ι ι ℂ)ᴴ)) :
    ∃ (c : ℂ) (x : Matrix.unitaryGroup ι ℂ), AntiInvPhase isConj c ∧
      A = c • ((x : Matrix ι ι ℂ) ⊗ₖ applyAntiInvolution isConj (x : Matrix ι ι ℂ)) *
        applyAntiInvolution isConj B := by
  let XC := antiInvConj isConj (X : Matrix ι ι ℂ)
  let YC := antiInvConj isConj (Y : Matrix ι ι ℂ)
  have hD : A = (YC ⊗ₖ XC) * applyAntiInvolution isConj B := by
    have h := congrArg (applyAntiInvolution isConj) hsecond
    rwa [applyAntiInvolution_applyAntiInvolution, applyAntiInvolution_mul,
      applyAntiInvolution_kronecker, applyAntiInvolution_conjTranspose,
      applyAntiInvolution_conjTranspose] at h
  have hcancel := hD; rw [hfirst, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul] at hcancel
  have hAA : A * Aᴴ = 1 := hA
  have hK : (YC * (X : Matrix ι ι ℂ)) ⊗ₖ (XC * (Y : Matrix ι ι ℂ)) = 1 := by
    simpa only [Matrix.mul_assoc, hAA, Matrix.mul_one] using
      (congrArg (fun M : Matrix (ι × ι) P ℂ ↦ M * Aᴴ) hcancel).symm
  obtain ⟨c, hc0, hYX, hXY⟩ := Matrix.exists_eq_smul_one_of_kronecker_eq_one hK
  have hXX : (X : Matrix ι ι ℂ) * (X : Matrix ι ι ℂ)ᴴ = 1 :=
    (Matrix.isUnitaryBetween_coe_unitaryGroup X).right
  have hYC : YC = c • (X : Matrix ι ι ℂ)ᴴ := by
    rw [← Matrix.mul_one YC, ← hXX, ← Matrix.mul_assoc, hYX, Matrix.smul_mul, Matrix.one_mul]
  have hphase : AntiInvPhase isConj c := by
    let i : ι := Classical.arbitrary ι
    cases isConj with
    | true =>
      have hXY' : (X : Matrix ι ι ℂ) * (Y : Matrix ι ι ℂ) = c • 1 := by
        change (X : Matrix ι ι ℂ) * YC = c • 1; rw [hYC, Matrix.mul_smul, hXX]
      have hsc : c = c⁻¹ := by
        simpa only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] using
          congrArg (fun M : Matrix ι ι ℂ ↦ M i i) (hXY'.symm.trans hXY)
      exact sq_eq_one_iff.mp <| by
        rw [pow_two]; exact (congrArg (· * c) hsc).trans (inv_mul_cancel₀ hc0)
    | false =>
      have hUnit := (antiInvConj_isUnitaryBetween false
        (Matrix.isUnitaryBetween_coe_unitaryGroup Y)).mul _ _
          (Matrix.isUnitaryBetween_coe_unitaryGroup X)
      have hGram : (c * star c) • (1 : Matrix ι ι ℂ) = 1 := by
        have h := hUnit.left; rw [hYX] at h
        simpa only [Matrix.IsIsometry, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul] using h
      have hc : c * star c = 1 := by
        simpa only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] using
          congrArg (fun M : Matrix ι ι ℂ ↦ M i i) hGram
      have hnorm := congrArg norm hc
      simp only [norm_mul, norm_star, norm_one] at hnorm
      change ‖c‖ = 1; nlinarith only [hnorm, norm_nonneg c]
  refine ⟨c, star X, hphase, ?_⟩
  rw [hD, hYC, Matrix.smul_kronecker]
  change (c • ((X : Matrix ι ι ℂ)ᴴ ⊗ₖ antiInvConj isConj (X : Matrix ι ι ℂ))) *
      applyAntiInvolution isConj B = _
  rw [← applyAntiInvolution_conjTranspose isConj (X : Matrix ι ι ℂ)]; rfl

/-- Local anti-involution certificate for actual normalized source factors at square ranks.
Source: arXiv:1703.09188, lines 1237--1288. -/
theorem IsMPUCanonicalFormII.exists_supplied_source_antiInv_certificate (isConj : Bool)
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) (S : SourceFactors U hU.ρ)
    (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α)
    (hSym : ∀ N : ℕ, 1 < N → Even N → mpo U N = applyAntiInvolution isConj (mpo U N)) :
    ∃ (c : ℂ) (x : Matrix.unitaryGroup (Fin (Fintype.card α)) ℂ),
      AntiInvPhase isConj c ∧
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU U S) =
        c • ((x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ) ⊗ₖ
          applyAntiInvolution isConj
            (x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ)) *
          applyAntiInvolution isConj (Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr) (finCongr hl)) (SourceFactors.sourceV U S)) := by
  classical
  let q := Fintype.card α
  let hV := cfii_physicalAntiInvTensor isConj hU
  let T := sourceFactors_physicalAntiInv isConj hU hsimple S hr hl
  have huS := hU.sourceFactors_sourceU_isUnitaryBetween hsimple S
  have huT := hV.sourceFactors_sourceU_isUnitaryBetween
    (isMPUSimple_physicalAntiInvTensor isConj hU hsimple) T
  obtain ⟨hrFT, hlFT, X, Y, hu, hv⟩ :=
    hU.exists_supplied_source_gate_unitary_gauges_of_mpo_eq_even hV S T huS huT fun N hN heven ↦
      (hSym N hN heven).trans (mpo_physicalAntiInvTensor isConj U N).symm
  have hrSwap := (source_ranks_physicalAntiInvTensor isConj U).left
  have hlSwap := (source_ranks_physicalAntiInvTensor isConj U).right
  let LA := finCongr (hlSwap.trans hr); let RA := finCongr (hrSwap.trans hl)
  let A := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
    (SourceFactors.sourceU U S)
  let B := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl))
    (SourceFactors.sourceV U S)
  let X' : Matrix.unitaryGroup (Fin q) ℂ :=
    ⟨Matrix.reindex LA LA X, Matrix.reindex_mem_unitaryGroup _ _ X.property⟩
  let Y' : Matrix.unitaryGroup (Fin q) ℂ :=
    ⟨Matrix.reindex RA RA Y, Matrix.reindex_mem_unitaryGroup _ _ Y.property⟩
  have hfirst : applyAntiInvolution isConj B =
      ((X' : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (Y' : Matrix (Fin q) (Fin q) ℂ)) * A := by
    have h := congrArg (Matrix.reindex (Equiv.prodCongr LA RA) (Equiv.refl _)) hu
    dsimp only [T] at h
    rw [sourceU_physicalAntiInv, Matrix.reindex_kronecker_mul] at h
    have h1 : Matrix.reindex (LA.prodCongr RA) (Equiv.refl _)
        (Matrix.reindex ((finCongr hlSwap.symm).prodCongr (finCongr hrSwap.symm)) (Equiv.refl _)
          (applyAntiInvolution isConj (SourceFactors.sourceV U S))) =
        applyAntiInvolution isConj B := by
      rw [applyAntiInvolution_reindex]
      exact reindex_finCongr_finCongr_row _ _ _ _ _ _ _
    have h2 : Matrix.reindex (LA.prodCongr RA) (Equiv.refl _)
        (Matrix.reindex ((finCongr hlFT.symm).prodCongr (finCongr hrFT.symm)) (Equiv.refl _)
          (SourceFactors.sourceU U S)) = A := reindex_finCongr_finCongr_row _ _ _ _ _ _ _
    rwa [h1, h2] at h
  have hsecond : applyAntiInvolution isConj A =
      B * ((Y' : Matrix (Fin q) (Fin q) ℂ)ᴴ ⊗ₖ (X' : Matrix (Fin q) (Fin q) ℂ)ᴴ) := by
    have h := congrArg (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr RA LA)) hv
    dsimp only [T] at h
    rw [sourceV_physicalAntiInv, Matrix.reindex_mul_kronecker] at h
    have h1 : Matrix.reindex (Equiv.refl _) (RA.prodCongr LA)
        (Matrix.reindex (Equiv.refl _) ((finCongr hrSwap.symm).prodCongr (finCongr hlSwap.symm))
          (applyAntiInvolution isConj (SourceFactors.sourceU U S))) =
        applyAntiInvolution isConj A := by
      rw [applyAntiInvolution_reindex]
      exact reindex_finCongr_finCongr_col _ _ _ _ _ _ _
    have h2 : Matrix.reindex (Equiv.refl _) (RA.prodCongr LA)
        (Matrix.reindex (Equiv.refl _) ((finCongr hrFT.symm).prodCongr (finCongr hlFT.symm))
          (SourceFactors.sourceV U S)) = B := reindex_finCongr_finCongr_col _ _ _ _ _ _ _
    rw [h1, h2] at h
    simpa -implicitDefEqProofs only [X', Y', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_reindex] using h
  have hA : A.IsCoisometry :=
    (huS.reindex _ (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)).right
  have : Nonempty (Fin q) := ⟨⟨0, Fintype.card_pos_iff.mpr hU.nonempty_phys⟩⟩
  exact antiInv_local_phase_of_gate_gauges isConj A B hA X' Y' hfirst hsecond

/-- Local anti-involution certificate for normalized source factors implies even-ring symmetry.
Source: CPSV17, lines 1214--1236 and 1266--1288. -/
theorem IsMPUCanonicalFormII.mpo_even_eq_antiInv_of_source_local_certificate
    (isConj : Bool) {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ}
    {U : MPTensor (α × α) (Fin D)} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (S : SourceFactors U hU.ρ)
    (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α)
    (c : ℂ) (hc : AntiInvPhase isConj c) (x : Matrix.unitaryGroup (Fin (Fintype.card α)) ℂ)
    (hlocal :
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU U S) =
        c • ((x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ) ⊗ₖ
          applyAntiInvolution isConj
            (x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ)) *
          applyAntiInvolution isConj (Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr) (finCongr hl)) (SourceFactors.sourceV U S)))
    (N : ℕ) (hN : 1 < N) (heven : Even N) :
    mpo U N = applyAntiInvolution isConj (mpo U N) := by
  classical
  obtain ⟨dataS⟩ := hU.exists_twoSiteStandardFormData_sourceFactors hsimple S
  rcases heven with ⟨m, rfl⟩
  let : NeZero m := ⟨by omega⟩
  exact mpo_even_eq_antiInv_of_blockOp_two isConj
    ((dataS.reindexRanks (finCongr hl) (finCongr hr)).mpo_blockOp_two_eq_antiInv_of_local_phase
      isConj c hc x hlocal m)

private theorem antiInv_certificate_of_unitary_gate_transport (isConj : Bool)
    {ι P : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι × ι) P ℂ) (B : Matrix P (ι × ι) ℂ)
    (X Y z : Matrix.unitaryGroup ι ℂ) (c : ℂ)
    (h : ((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) * A =
      c • ((z : Matrix ι ι ℂ) ⊗ₖ applyAntiInvolution isConj (z : Matrix ι ι ℂ)) *
        applyAntiInvolution isConj (B * ((Y : Matrix ι ι ℂ)ᴴ ⊗ₖ (X : Matrix ι ι ℂ)ᴴ))) :
    ∃ w : Matrix.unitaryGroup ι ℂ,
      A = c • ((w : Matrix ι ι ℂ) ⊗ₖ applyAntiInvolution isConj (w : Matrix ι ι ℂ)) *
        applyAntiInvolution isConj B := by
  let YC : Matrix.unitaryGroup ι ℂ :=
    ⟨antiInvConj isConj (Y : Matrix ι ι ℂ), (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
      (antiInvConj_isUnitaryBetween isConj (Matrix.isUnitaryBetween_coe_unitaryGroup Y))⟩
  let w := star X * z * YC
  have hcancel : ((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
      ((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) = 1 := by
    rw [← Matrix.conjTranspose_kronecker]
    exact ((Matrix.isUnitaryBetween_coe_unitaryGroup X).kronecker _ _
      (Matrix.isUnitaryBetween_coe_unitaryGroup Y)).left
  refine ⟨w, ?_⟩
  calc A = ((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
          (((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) * A) := by
            rw [← Matrix.mul_assoc, hcancel, Matrix.one_mul]
    _ = c • (((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
          ((z : Matrix ι ι ℂ) ⊗ₖ applyAntiInvolution isConj (z : Matrix ι ι ℂ)) *
          (antiInvConj isConj (Y : Matrix ι ι ℂ) ⊗ₖ antiInvConj isConj (X : Matrix ι ι ℂ))) *
          applyAntiInvolution isConj B := by
            rw [h]; simp only [applyAntiInvolution_mul, applyAntiInvolution_kronecker,
              applyAntiInvolution_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = c • ((w : Matrix ι ι ℂ) ⊗ₖ applyAntiInvolution isConj (w : Matrix ι ι ℂ)) *
          applyAntiInvolution isConj B := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            congr 3
            simp only [w, Submonoid.coe_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose,
              applyAntiInvolution_mul, applyAntiInvolution_conjTranspose,
              applyAntiInvolution_antiInvConj, YC, Matrix.mul_assoc]

end LocalCertificateCore

namespace TwoSiteStandardFormData

/-- Four-spin anti-involution certificate for any supplied standard form with
`ℓ = r = card α` in a canonical ambient tensor. Source: CPSV17, lines 1201--1288. -/
theorem exists_antiInv_certificate_of_card_ranks (isConj : Bool)
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hℓ : ℓ = Fintype.card α) (hr : r = Fintype.card α)
    (hSym : ∀ N : ℕ, 1 < N → Even N → mpo W N = applyAntiInvolution isConj (mpo W N)) :
    ∃ (c : ℂ) (x : Matrix (Fin ℓ × α) (α × Fin r) ℂ),
      AntiInvPhase isConj c ∧ x.IsUnitaryBetween ∧
      staircaseMiddle (A := Fin ℓ) (E := Fin r) v * (u ⊗ₖ u) =
        c • (x ⊗ₖ applyAntiInvolution isConj x) *
          applyAntiInvolution isConj (staircaseMiddle (A := α) (E := α) v) := by
  classical
  let T := sourceFactors W hW.ρ hW.ρ_posDef
  have hrW : r[W] = Fintype.card (Fin 2 → α) := by rw [S.sourceRanks_eq.left, hr]; simp [pow_two]
  have hlW : ℓ[W] = Fintype.card (Fin 2 → α) := by rw [S.sourceRanks_eq.right, hℓ]; simp [pow_two]
  obtain ⟨c, z, hc, hcert⟩ :=
    hW.exists_supplied_source_antiInv_certificate isConj (S.isMPUSimple hW) T hrW hlW hSym
  let eL : Fin ℓ × α ≃ (Fin 2 → α) :=
    ((finCongr hℓ).trans (Fintype.equivFin α).symm).prodCongr (Equiv.refl α) |>.trans
      (finTwoArrowEquiv α).symm
  let eR : α × Fin r ≃ (Fin 2 → α) :=
    (Equiv.refl α).prodCongr ((finCongr hr).trans (Fintype.equivFin α).symm) |>.trans
      (finTwoArrowEquiv α).symm
  let L : Fin ℓ[W] ≃ (Fin 2 → α) := (finCongr S.sourceRanks_eq.right).trans <|
    finProdFinEquiv.symm.trans <| ((Equiv.refl _).prodCongr (Fintype.equivFin α).symm).trans eL
  let R : Fin r[W] ≃ (Fin 2 → α) := (finCongr S.sourceRanks_eq.left).trans <|
    finProdFinEquiv.symm.trans <| ((Fintype.equivFin α).symm.prodCongr (Equiv.refl _)).trans eR
  let e : Fin (Fintype.card (Fin 2 → α)) ≃ (Fin 2 → α) :=
    (finCongr (by simp [pow_two])).trans <| finProdFinEquiv.symm.trans <|
      ((Fintype.equivFin α).symm.prodCongr (Fintype.equivFin α).symm).trans
        (finTwoArrowEquiv α).symm
  have hL : (finCongr hlW).trans e = L := by
    subst hℓ; ext k; simp [L, e, eL, finProdFinEquiv_symm_apply]
  have hR : (finCongr hrW).trans e = R := by
    subst hr; ext k; simp [R, e, eR, finProdFinEquiv_symm_apply]
  let z' : Matrix.unitaryGroup (Fin 2 → α) ℂ :=
    ⟨Matrix.reindex e e z, Matrix.reindex_mem_unitaryGroup e _ z.property⟩
  have hcert' : Matrix.reindex (Equiv.prodCongr L R) (Equiv.refl _) (SourceFactors.sourceU W T) =
      c • ((z' : Matrix (Fin 2 → α) (Fin 2 → α) ℂ) ⊗ₖ
          applyAntiInvolution isConj (z' : Matrix (Fin 2 → α) (Fin 2 → α) ℂ)) *
        applyAntiInvolution isConj
          (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr R L) (SourceFactors.sourceV W T)) := by
    rw [← hL, ← hR]; exact reindex_antiInv_certificate isConj e e (Equiv.refl _) hcert
  let p := Equiv.prodCongr (finTwoArrowEquiv α).symm (finTwoArrowEquiv α).symm
  let A := staircaseMiddle (A := Fin ℓ) (E := Fin r) v * (u ⊗ₖ u)
  let B := staircaseMiddle (A := α) (E := α) v
  obtain ⟨X', Y', hu', hv'⟩ :=
    S.exists_fourSpin_selected_source_gate_gauges_of_square_ranks hW hℓ hr
  rw [hu', hv'] at hcert'
  obtain ⟨w, hw⟩ := antiInv_certificate_of_unitary_gate_transport isConj
    (Matrix.reindex (Equiv.prodCongr eL eR) p A)
    (Matrix.reindex p (Equiv.prodCongr eR eL) B) X' Y' z' c hcert'
  refine ⟨c, Matrix.reindex eL.symm eR.symm (w : Matrix (Fin 2 → α) (Fin 2 → α) ℂ), hc,
    (Matrix.isUnitaryBetween_coe_unitaryGroup w).reindex _ eL.symm eR.symm, ?_⟩
  have h := reindex_antiInv_certificate isConj eL.symm eR.symm p.symm hw
  have hA : Matrix.reindex (eL.symm.prodCongr eR.symm) p.symm
      (Matrix.reindex (eL.prodCongr eR) p A) = A := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.reindex_apply]
  have hB : Matrix.reindex p.symm (eR.symm.prodCongr eL.symm)
      (Matrix.reindex p (eR.prodCongr eL) B) = B := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.reindex_apply]
  rwa [hA, hB] at h

/-- Intermediate dimensions and four-spin anti-involution certificate for any supplied
standard form in a canonical ambient tensor. Source: CPSV17, lines 1201--1288. -/
theorem exists_antiInv_certificate (isConj : Bool)
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hSym : ∀ N : ℕ, 1 < N → Even N → mpo W N = applyAntiInvolution isConj (mpo W N)) :
    ∃ (hr : r = d) (hl : ℓ = d) (c : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
      AntiInvPhase isConj c ∧
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          applyAntiInvolution isConj (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) *
          applyAntiInvolution isConj (staircaseMiddle (A := Fin d) (E := Fin d) v₀) := by
  obtain ⟨hr, hl⟩ := S.intermediateRanks_eq_phys_of_even_mpo_eq_antiInv isConj hW hSym
  simp only [Fintype.card_fin] at hr hl
  obtain ⟨c, x, hc, hx, hlocal⟩ :=
    (S.reindexRanks (finCongr hl) (finCongr hr)).exists_antiInv_certificate_of_card_ranks
      isConj hW (by simp) (by simp) hSym
  exact ⟨hr, hl, c, ⟨x, (Matrix.isUnitaryBetween_iff_mem_unitaryGroup x).mp hx⟩, hc, hlocal⟩

/-- Four-spin anti-involution certificate implies even-ring symmetry for any supplied
square standard form, without canonical form. Source: CPSV17, lines 1214--1288. -/
theorem mpo_even_eq_antiInv_of_certificate (isConj : Bool)
    {d D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v) (c : ℂ) (hc : AntiInvPhase isConj c)
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
      c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          applyAntiInvolution isConj (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) *
        applyAntiInvolution isConj (staircaseMiddle (A := Fin d) (E := Fin d) v))
    (N : ℕ) (hN : 1 < N) (heven : Even N) :
    mpo W N = applyAntiInvolution isConj (mpo W N) := by
  classical
  let eL := (Equiv.prodCongr (Equiv.refl (Fin d)) (Fintype.equivFin (Fin d))).trans finProdFinEquiv
  let eR := (Equiv.prodCongr (Fintype.equivFin (Fin d)) (Equiv.refl (Fin d))).trans finProdFinEquiv
  let rL := eL.symm.trans finProdFinEquiv; let rR := eR.symm.trans finProdFinEquiv
  let e : (Fin d × Fin d) ≃ Fin (d * d) := finProdFinEquiv
  let pR := Equiv.prodCongr (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
  let x' : Matrix.unitaryGroup (Fin (d * d)) ℂ :=
    ⟨Matrix.reindex e e x, Matrix.reindex_mem_unitaryGroup e _ x.property⟩
  have hdu : Matrix.reindex (Equiv.prodCongr rL rR) (Equiv.refl _) (doubledU u v) =
      Matrix.reindex (e.prodCongr e) pR
        (staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u)) := by
    rw [doubledU_eq_reindex_staircase]; ext ⟨i, j⟩ ⟨k, l⟩
    simp [Matrix.reindex_apply, pR, rL, rR, eL, eR, e]
  have hdv : Matrix.reindex (Equiv.refl _) (Equiv.prodCongr rR rL) (doubledV v) =
      Matrix.reindex pR (e.prodCongr e) (staircaseMiddle (A := Fin d) (E := Fin d) v) := by
    rw [doubledV_eq_reindex_staircase]; ext ⟨i, j⟩ ⟨k, l⟩
    simp [Matrix.reindex_apply, pR, rL, rR, eL, eR, e]
  have hraw : Matrix.reindex (Equiv.prodCongr rL rR) (Equiv.refl _) (doubledU u v) =
      c • ((x' : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) ⊗ₖ
          applyAntiInvolution isConj (x' : Matrix (Fin (d * d)) (Fin (d * d)) ℂ)) *
        applyAntiInvolution isConj
          (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr rR rL) (doubledV v)) := by
    rw [hdu, hdv]; exact reindex_antiInv_certificate isConj e e pR hlocal
  rcases heven with ⟨m, rfl⟩; have : NeZero m := ⟨by omega⟩
  exact mpo_even_eq_antiInv_of_blockOp_two isConj
    ((S.doubled.reindexRanks rL rR).mpo_blockOp_two_eq_antiInv_of_local_phase
      isConj c hc x' hraw m)

/-- Local anti-involution equivalence for any supplied standard form in a canonical
ambient tensor at even standard-form lengths. Source: CPSV17, lines 1201--1288. -/
theorem even_antiInv_iff_exists_certificate (isConj : Bool)
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W) :
    (∀ N : ℕ, 1 < N → Even N → mpo W N = applyAntiInvolution isConj (mpo W N)) ↔
      ∃ (hr : r = d) (hl : ℓ = d) (c : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _) u
        let v₀ := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
        AntiInvPhase isConj c ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            applyAntiInvolution isConj (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)) *
            applyAntiInvolution isConj (staircaseMiddle (A := Fin d) (E := Fin d) v₀) :=
  ⟨S.exists_antiInv_certificate isConj hW, fun ⟨hr, hl, c, x, hc, hlocal⟩ N hN heven ↦
    (S.reindexRanks (finCongr hl) (finCongr hr)).mpo_even_eq_antiInv_of_certificate
      isConj c hc x hlocal N hN heven⟩

end TwoSiteStandardFormData

end MPOTensor
