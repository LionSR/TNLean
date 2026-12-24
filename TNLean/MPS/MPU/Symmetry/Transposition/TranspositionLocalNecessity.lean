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
import TNLean.MPS.MPU.Symmetry.AntiInvolutionLocalCriterion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Local transposition phase from the actual even periodic family

Specializes `TNLean.MPS.MPU.Symmetry.AntiInvolutionLocalCriterion` to
`isConj = false` (`ᵀ`, `‖c‖ = 1`) and provides the exponential-phase form
`c = exp (i φ)`. Source: arXiv:1703.09188, `prop:local-char-transposition` and
`UUtransposetrick`, lines 1258--1288. **Scope restriction (canonical source
factors):** Reduced canonical presentation and recorded boundary; see
`docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace MPOTensor

/-- Even-chain transposition symmetry gives a local phase certificate for supplied
normalized source factors. Source: CPSV17, `prop:local-char-transposition`,
lines 1258--1288. -/
theorem IsMPUCanonicalFormII.exists_source_transposition_phase_certificate
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) (S : SourceFactors U hU.ρ)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo U N = (mpo U N)ᵀ) :
    ∃ (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α) (c : ℂ)
      (x : Matrix.unitaryGroup (Fin (Fintype.card α)) ℂ), ‖c‖ = 1 ∧
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU U S) =
        c • ((x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ) ⊗ₖ
          (x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ)ᵀ) *
          (Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr) (finCongr hl)) (SourceFactors.sourceV U S))ᵀ := by
  obtain ⟨hr, hl⟩ := hU.sourceRanks_eq_phys_of_even_mpo_eq_antiInv false hsimple hTR
  obtain ⟨c, x, hc, hlocal⟩ :=
    hU.exists_supplied_source_antiInv_certificate false hsimple S hr hl hTR
  exact ⟨hr, hl, c, x, hc, hlocal⟩

/-- Four-original-spin transposition certificate for the canonical source standard form.
Source: CPSV17, `UUtransposetrick`, lines 1258--1288. -/
theorem IsMPUCanonicalFormII.exists_local_transposition_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᵀ) :
    ∃ (hrU : r[U] = d) (hlU : ℓ[U] = d) (c : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
        (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
      ‖c‖ = 1 ∧ staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) * (staircaseMiddle v₀)ᵀ :=
  (hU.twoSiteStandardFormData hsimple).exists_antiInv_certificate false
    (hU.blockOp 2 (by decide)) hTR

/-- Exponential-phase form of the source transposition certificate.
Source: CPSV17, `UUtransposetrick`, lines 1270--1276. -/
theorem IsMPUCanonicalFormII.exists_source_transposition_exponential_certificate
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) (S : SourceFactors U hU.ρ)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo U N = (mpo U N)ᵀ) :
    ∃ (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α) (φ : ℝ)
      (x : Matrix.unitaryGroup (Fin (Fintype.card α)) ℂ),
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU U S) =
        Complex.exp ((φ : ℂ) * Complex.I) •
          ((x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ) ⊗ₖ
            (x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ)ᵀ) *
          (Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr) (finCongr hl)) (SourceFactors.sourceV U S))ᵀ := by
  obtain ⟨hr, hl, c, x, hc, hlocal⟩ :=
    hU.exists_source_transposition_phase_certificate hsimple S hTR
  have hphase : Complex.exp ((Complex.arg c : ℂ) * Complex.I) = c :=
    congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_arg ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩)
  exact ⟨hr, hl, Complex.arg c, x, by simpa only [hphase] using hlocal⟩

/-- Exponential-phase form of the four-original-spin transposition certificate.
Source: CPSV17, `UUtransposetrick`, lines 1270--1276. -/
theorem IsMPUCanonicalFormII.exists_local_transposition_exponential_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᵀ) :
    ∃ (hrU : r[U] = d) (hlU : ℓ[U] = d) (φ : ℝ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
        (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        Complex.exp ((φ : ℂ) * Complex.I) •
          ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) * (staircaseMiddle v₀)ᵀ := by
  obtain ⟨hr, hl, c, x, hc, hlocal⟩ := hU.exists_local_transposition_certificate hsimple hTR
  have hphase : Complex.exp ((Complex.arg c : ℂ) * Complex.I) = c :=
    congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_arg ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩)
  exact ⟨hr, hl, Complex.arg c, x, by simpa only [hphase] using hlocal⟩

end MPOTensor
