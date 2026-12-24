/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.SimpleMPU.FullSupport
public import TNLean.MPS.Operator.Unitary.Simple
public import TNLean.MPS.Operator.Unitary.StaircaseGates
import TNLean.MPS.MPU.Simple.CanonicalFormBlocking
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGatesBlocked
import TNLean.MPS.MPU.Symmetry.AntiInvolutionLocalCriterion

/-!
# Even-ring contraction of the local time-reversal equation

Specializes `TNLean.MPS.MPU.Symmetry.AntiInvolutionLocalCriterion` to
`isConj = true` (`ᴴ`, `σ = ±1`). Source: arXiv:1703.09188, `PropChiral`,
`UUdaggertrick`, and `eq:dagger-sym-cond`, lines 1214--1236.
**Scope restriction (canonical source construction):** Uses the recorded weight
of a reduced canonical presentation; see
`docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

/-- Local sign equation for normalized source factors implies even-ring adjoint symmetry.
Source: CPSV17, `PropChiral` and `eq:dagger-sym-cond`, lines 1214--1236. -/
theorem IsMPUCanonicalFormII.mpo_even_eq_adjoint_of_source_local_certificate
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) (S : SourceFactors U hU.ρ)
    (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) (x : Matrix.unitaryGroup (Fin (Fintype.card α)) ℂ)
    (hlocal :
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU U S) =
        σ • ((x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ) ⊗ₖ
          (x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ)ᴴ) *
          (Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr) (finCongr hl)) (SourceFactors.sourceV U S))ᴴ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) : mpo U N = (mpo U N)ᴴ :=
  hU.mpo_even_eq_antiInv_of_source_local_certificate true hsimple S hr hl σ hσ x hlocal N hN heven

/-- Four-spin local sign equation implies adjoint symmetry at every even standard-form length.
Source: CPSV17, `PropChiral`, `UUdaggertrick` and `eq:dagger-sym-cond`, lines 1214--1236. -/
theorem IsMPUCanonicalFormII.mpo_standardForm_even_eq_adjoint_of_local_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (hrU : r[U] = d) (hlU : ℓ[U] = d)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal :
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
        (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) * (staircaseMiddle v₀)ᴴ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) :
    mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ :=
  ((hU.twoSiteStandardFormData hsimple).reindexRanks
    (finCongr hlU) (finCongr hrU)).mpo_even_eq_antiInv_of_certificate
      true σ hσ x hlocal N hN heven

/-- Local time-reversal equivalence for the chosen canonical source standard form.
Source: CPSV17, `PropChiral`, lines 1201--1252. -/
theorem IsMPUCanonicalFormII.standardForm_even_timeReversal_iff_exists_local_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    (∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) ↔
      ∃ (hrU : r[U] = d) (hlU : ℓ[U] = d) (σ : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
          (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
        let v₀ := Matrix.reindex (Equiv.refl _)
          (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
        (σ = 1 ∨ σ = -1) ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) * (staircaseMiddle v₀)ᴴ :=
  (hU.twoSiteStandardFormData hsimple).even_antiInv_iff_exists_certificate
    true (hU.blockOp 2 (by decide))

end MPOTensor
