/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.SuppliedFourSpinSourceComparison
public import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalLocalSufficiency
public import TNLean.MPS.MPU.StandardForm.StandardFormFromGates

/-!
# Time reversal for arbitrary supplied standard forms

Specializes `TNLean.MPS.MPU.Symmetry.AntiInvolutionLocalCriterion` to
`isConj = true` (`ᴴ`, `σ = ±1`). Sufficiency needs no canonical form; necessity
keeps ambient canonical form II explicit and states the finite-chain hypothesis
at even standard-form lengths; see
`docs/paper-gaps/mpu_standard_form_canonical_convention.tex` and
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`.

Source: arXiv:1703.09188, `PropChiral`, `eq:block-twosites` and
`UUdaggertrick`, lines 1201--1252.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators

namespace MPOTensor

namespace TwoSiteStandardFormData

/-- Four-spin time-reversal certificate for any supplied standard form with `ℓ = r = card α`.
Source: CPSV17, `PropChiral` and `UUdaggertrick`, lines 1201--1252. -/
theorem exists_timeReversal_certificate_of_card_ranks
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hℓ : ℓ = Fintype.card α) (hr : r = Fintype.card α)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ (σ : ℂ) (x : Matrix (Fin ℓ × α) (α × Fin r) ℂ),
      (σ = 1 ∨ σ = -1) ∧ x.IsUnitaryBetween ∧
      staircaseMiddle (A := Fin ℓ) (E := Fin r) v * (u ⊗ₖ u) =
        σ • (x ⊗ₖ xᴴ) * (staircaseMiddle (A := α) (E := α) v)ᴴ :=
  S.exists_antiInv_certificate_of_card_ranks true hW hℓ hr hTR

/-- Four-spin time-reversal certificate for any supplied square standard form.
Source: CPSV17, `PropChiral` and `UUdaggertrick`, lines 1201--1252. -/
theorem exists_timeReversal_certificate_of_square_ranks
    {d D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ (σ : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      (σ = 1 ∨ σ = -1) ∧
      staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
        σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
          (staircaseMiddle (A := Fin d) (E := Fin d) v)ᴴ := by
  obtain ⟨σ, x, hσ, hx, hlocal⟩ :=
    S.exists_antiInv_certificate_of_card_ranks true hW (by simp) (by simp) hTR
  exact ⟨σ, ⟨x, (Matrix.isUnitaryBetween_iff_mem_unitaryGroup x).mp hx⟩, hσ, hlocal⟩

/-- Intermediate dimensions and four-spin time-reversal certificate for any supplied
standard form in a canonical ambient tensor. Source: CPSV17, lines 1201--1252. -/
theorem exists_timeReversal_certificate
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ (hr : r = d) (hl : ℓ = d) (σ : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
      (σ = 1 ∨ σ = -1) ∧
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
          (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᴴ :=
  S.exists_antiInv_certificate true hW hTR

/-- Four-spin sign equation implies even-ring adjoint symmetry, without canonical form.
Source: CPSV17, `PropChiral`, `UUdaggertrick` and `eq:dagger-sym-cond`, lines 1214--1236. -/
theorem mpo_even_eq_adjoint_of_timeReversal_certificate
    {d D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
      σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
        (staircaseMiddle (A := Fin d) (E := Fin d) v)ᴴ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) : mpo W N = (mpo W N)ᴴ :=
  S.mpo_even_eq_antiInv_of_certificate true σ hσ x hlocal N hN heven

/-- Local time-reversal criterion for any supplied standard form in a canonical ambient tensor.
Source: CPSV17, `PropChiral`, lines 1201--1252. -/
theorem even_timeReversal_iff_exists_certificate
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W) :
    (∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) ↔
      ∃ (hr : r = d) (hl : ℓ = d) (σ : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _) u
        let v₀ := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
        (σ = 1 ∨ σ = -1) ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᴴ :=
  S.even_antiInv_iff_exists_certificate true hW

end TwoSiteStandardFormData

/-- **Gate-level local certificate for time reversal.** Source: CPSV17, `PropChiral`,
`UUdaggertrick` and `eq:dagger-sym-cond`, lines 1214--1236. -/
theorem mpo_standardFormTensorOfGates_even_eq_adjoint_of_timeReversal_certificate
    {d : ℕ} [NeZero d] {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
      σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
        (staircaseMiddle (A := Fin d) (E := Fin d) v)ᴴ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) :
    mpo (standardFormTensorOfGates u v) N = (mpo (standardFormTensorOfGates u v) N)ᴴ :=
  (standardFormTensorOfGatesData u v hu hv).mpo_even_eq_adjoint_of_timeReversal_certificate
    σ hσ x hlocal N hN heven

end MPOTensor
