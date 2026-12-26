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
# Even-ring converse of the local transposition phase equation

Specializes `TNLean.MPS.MPU.Symmetry.AntiInvolutionLocalCriterion` to
`isConj = false` (`ᵀ`, `‖c‖ = 1`). Source: arXiv:1703.09188,
`prop:local-char-transposition` and `UUtransposetrick`, lines 1258--1288.
**Scope restriction (canonical source construction):** Uses the standard form
constructed from a simple reduced canonical tensor; see
`docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

/-- Local phase equation for normalized source factors implies even-ring transpose symmetry.
Source: CPSV17, `prop:local-char-transposition`, lines 1266--1288. -/
theorem IsMPUCanonicalFormII.mpo_even_eq_transpose_of_source_local_certificate
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) (S : SourceFactors U hU.ρ)
    (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α)
    (c : ℂ) (hc : ‖c‖ = 1) (x : Matrix.unitaryGroup (Fin (Fintype.card α)) ℂ)
    (hlocal :
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU U S) =
        c • ((x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ) ⊗ₖ
          (x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ)ᵀ) *
          (Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr) (finCongr hl)) (SourceFactors.sourceV U S))ᵀ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) : mpo U N = (mpo U N)ᵀ :=
  hU.mpo_even_eq_antiInv_of_source_local_certificate false hsimple S hr hl c hc x hlocal N hN heven

/-- Four-spin local phase equation implies transpose symmetry at every even standard-form length.
Source: CPSV17, `prop:local-char-transposition` and `UUtransposetrick`, lines 1258--1288. -/
theorem IsMPUCanonicalFormII.mpo_standardForm_even_eq_transpose_of_local_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (hrU : r[U] = d) (hlU : ℓ[U] = d)
    (c : ℂ) (hc : ‖c‖ = 1) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal :
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
        (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) * (staircaseMiddle v₀)ᵀ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) :
    mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᵀ :=
  ((hU.twoSiteStandardFormData hsimple).reindexRanks
    (finCongr hlU) (finCongr hrU)).mpo_even_eq_antiInv_of_certificate
      false c hc x hlocal N hN heven

/-- Local transposition equivalence for the chosen canonical source standard form.
Source: CPSV17, `prop:local-char-transposition`, lines 1258--1288. -/
theorem IsMPUCanonicalFormII.standardForm_even_transposition_iff_exists_local_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) :
    (∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᵀ) ↔
      ∃ (hrU : r[U] = d) (hlU : ℓ[U] = d) (c : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
          (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
        let v₀ := Matrix.reindex (Equiv.refl _)
          (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
        ‖c‖ = 1 ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) * (staircaseMiddle v₀)ᵀ :=
  (hU.twoSiteStandardFormData hsimple).even_antiInv_iff_exists_certificate
    false (hU.blockOp 2 (by decide))

end MPOTensor
