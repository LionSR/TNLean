/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.StandardFormFromGates
public import TNLean.MPS.Operator.Unitary.StaircaseGates
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TNLean.MPS.MPU.Symmetry.AntiInvolutionLocalCriterion

/-!
# Transposition for arbitrary supplied standard forms

Specializes `TNLean.MPS.MPU.Symmetry.AntiInvolutionLocalCriterion` to
`isConj = false` (`ᵀ`, `‖c‖ = 1`). Sufficiency needs no canonical form; necessity
keeps ambient canonical form II explicit and states the finite-chain hypothesis
at even standard-form lengths; see
`docs/paper-gaps/mpu_standard_form_canonical_convention.tex` and
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`.

Source: arXiv:1703.09188, `prop:local-char-transposition`, `eq:block-twosites`
and `UUtransposetrick`, lines 1258--1288.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators

namespace MPOTensor

namespace TwoSiteStandardFormData

/-- Even-family transposition symmetry forces square intermediate ranks for any supplied
standard form in a canonical ambient tensor. Source: CPSV17, lines 1258--1288. -/
theorem intermediateRanks_eq_phys_of_even_mpo_eq_transpose
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ} {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᵀ) :
    r = Fintype.card α ∧ ℓ = Fintype.card α :=
  S.intermediateRanks_eq_phys_of_even_mpo_eq_antiInv false hW hTR

/-- Four-spin transposition certificate for any supplied square standard form.
Source: CPSV17, `prop:local-char-transposition` and `UUtransposetrick`, lines 1258--1288. -/
theorem exists_transposition_certificate_of_square_ranks
    {d D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᵀ) :
    ∃ (c : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      ‖c‖ = 1 ∧
      staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
        c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
          (staircaseMiddle (A := Fin d) (E := Fin d) v)ᵀ := by
  obtain ⟨c, x, hc, hx, hlocal⟩ :=
    S.exists_antiInv_certificate_of_card_ranks false hW (by simp) (by simp) hTR
  exact ⟨c, ⟨x, (Matrix.isUnitaryBetween_iff_mem_unitaryGroup x).mp hx⟩, hc, hlocal⟩

/-- Intermediate dimensions and four-spin transposition certificate for any supplied
standard form in a canonical ambient tensor. Source: CPSV17, lines 1258--1288. -/
theorem exists_transposition_certificate
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᵀ) :
    ∃ (hr : r = d) (hl : ℓ = d) (c : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
      ‖c‖ = 1 ∧
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
          (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᵀ :=
  S.exists_antiInv_certificate false hW hTR

/-- Four-spin phase equation implies even-ring transpose symmetry, without canonical form.
Source: CPSV17, `prop:local-char-transposition`, `UUtransposetrick`, lines 1266--1288. -/
theorem mpo_even_eq_transpose_of_transposition_certificate
    {d D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v) (c : ℂ) (hc : ‖c‖ = 1)
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
      c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
        (staircaseMiddle (A := Fin d) (E := Fin d) v)ᵀ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) : mpo W N = (mpo W N)ᵀ :=
  S.mpo_even_eq_antiInv_of_certificate false c hc x hlocal N hN heven

/-- Local transposition criterion for any supplied standard form in a canonical ambient tensor.
Source: CPSV17, `prop:local-char-transposition`, lines 1258--1288. -/
theorem even_transposition_iff_exists_certificate
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W) :
    (∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᵀ) ↔
      ∃ (hr : r = d) (hl : ℓ = d) (c : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _) u
        let v₀ := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
        ‖c‖ = 1 ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᵀ :=
  S.even_antiInv_iff_exists_certificate false hW

/-- Exponential-phase transposition certificate for any supplied standard form.
Source: CPSV17, `UUtransposetrick`, lines 1270--1288. -/
theorem exists_transposition_exponential_certificate
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ} {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᵀ) :
    ∃ (hr : r = d) (hl : ℓ = d) (φ : ℝ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        Complex.exp ((φ : ℂ) * Complex.I) •
          ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᵀ := by
  obtain ⟨hr, hl, c, x, hc, hlocal⟩ := S.exists_transposition_certificate hW hTR
  have hphase : Complex.exp ((Complex.arg c : ℂ) * Complex.I) = c :=
    congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_arg ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩)
  exact ⟨hr, hl, Complex.arg c, x, by simpa only [hphase] using hlocal⟩

end TwoSiteStandardFormData

/-- **Gate-level local certificate for transposition.** Source: CPSV17,
`prop:local-char-transposition`, `UUtransposetrick`, lines 1266--1288. -/
theorem mpo_standardFormTensorOfGates_even_eq_transpose_of_transposition_certificate
    {d : ℕ} [NeZero d] {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (c : ℂ) (hc : ‖c‖ = 1) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
      c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
        (staircaseMiddle (A := Fin d) (E := Fin d) v)ᵀ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) :
    mpo (standardFormTensorOfGates u v) N = (mpo (standardFormTensorOfGates u v) N)ᵀ :=
  (standardFormTensorOfGatesData u v hu hv).mpo_even_eq_transpose_of_transposition_certificate
    c hc x hlocal N hN heven

end MPOTensor
