/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPU.StandardForm.TwoSiteStandardFormSourceCuts
import TNLean.MPS.MPU.Symmetry.AntiInvolutionLocalCriterion
import TNLean.MPS.MPU.StandardForm.FundamentalTheoremGatesBlocked

/-!
# Deriving the local time-reversal certificate from the actual coarse factors

Specializes `TNLean.MPS.MPU.Symmetry.AntiInvolutionLocalCriterion` to
`isConj = true` (`ᴴ`, `σ = ±1`), together with the four-spin coarse-gate
dictionary `MPOTensor.coarse_gates_eq_four_spin_gates`.

**Scope restriction (canonical source construction):** The coarse and
original-spin certificate theorems concern the actual standard form constructed
from a simple reduced canonical source tensor at even standard-form lengths; see
`docs/paper-gaps/mpu_canonical_form_full_support.tex` and
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`.

Source: arXiv:1703.09188, `PropChiral`, `eq:block-twosites`, and
`UUdaggertrick`, lines 1201--1252.
-/

@[expose] public section

open scoped Matrix Kronecker BigOperators

namespace MPOTensor

private theorem four_spin_gate_reindex
    {d ℓ r : ℕ} (el : Fin ℓ ≃ Fin d) (er : Fin r ≃ Fin d)
    (u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ)
    (v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ) :
    let u₀ := Matrix.reindex (Equiv.prodCongr el er) (Equiv.refl _) u
    let v₀ := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr er el) v
    let F := Equiv.prodCongr (Equiv.prodCongr el (Equiv.refl (Fin d)))
      (Equiv.prodCongr (Equiv.refl (Fin d)) er)
    let G := Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (Fin d)) er)
      (Equiv.prodCongr el (Equiv.refl (Fin d)))
    staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        Matrix.reindex F (Equiv.refl _)
          (staircaseMiddle (A := Fin ℓ) (E := Fin r) v * (u ⊗ₖ u)) ∧
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ =
        Matrix.reindex (Equiv.refl _) G (staircaseMiddle (A := Fin d) (E := Fin d) v) := by
  classical
  let E := Equiv.prodCongr (Equiv.prodCongr el er) (Equiv.prodCongr el er)
  let F := Equiv.prodCongr (Equiv.prodCongr el (Equiv.refl (Fin d)))
    (Equiv.prodCongr (Equiv.refl (Fin d)) er)
  have hmid : staircaseMiddle (A := Fin d) (E := Fin d)
      (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr er el) v) =
      Matrix.reindex F E (staircaseMiddle (A := Fin ℓ) (E := Fin r) v) := by
    apply Matrix.ext; rintro ⟨⟨a, b⟩, c, e⟩ ⟨⟨a', b'⟩, c', e'⟩
    simp [staircaseMiddle, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.reindex_apply,
      F, E, Matrix.one_apply, el.symm.injective.eq_iff, er.symm.injective.eq_iff]
  refine ⟨?_, by apply Matrix.ext; rintro ⟨⟨a, b⟩, c, e⟩ ⟨⟨a', b'⟩, c', e'⟩; rfl⟩
  rw [hmid, Matrix.kroneckerMap_reindex (fun a b : ℂ ↦ a * b) (Equiv.prodCongr el er) (Equiv.refl _)
    (Equiv.prodCongr el er) (Equiv.refl _) u u]
  simpa only [Matrix.coe_reindexLinearEquiv, Equiv.prodCongr_refl_refl] using
    Matrix.reindexLinearEquiv_mul ℂ ℂ F E (Equiv.refl _) _ _

/-- The normalized coarse source gates are the literal four-spin matrices under the
physical-pair and source-rank identifications. Source: CPSV17, `eq:block-twosites`,
lines 1237--1249. -/
theorem coarse_gates_eq_four_spin_gates
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (hrU : r[U] = d) (hlU : ℓ[U] = d)
    (hr : r[U.blockOp 2] = Fintype.card (Fin 2 → Fin d))
    (hl : ℓ[U.blockOp 2] = Fintype.card (Fin 2 → Fin d)) :
    let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
      (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
    let v₀ := Matrix.reindex (Equiv.refl _)
      (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
    let eL : (Fin d × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) :=
      ((Equiv.refl (Fin d)).prodCongr (Fintype.equivFin (Fin d))).trans
        (finProdFinEquiv.trans (finCongr (by simp [pow_two])))
    let eR : (Fin d × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) :=
      ((Fintype.equivFin (Fin d)).prodCongr (Equiv.refl (Fin d))).trans
        (finProdFinEquiv.trans (finCongr (by simp [pow_two])))
    let pL := Equiv.prodCongr eL eR
    let pL' := Equiv.prodCongr eR eL
    let pR := Equiv.prodCongr (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
    Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
        (SourceFactors.sourceU (U.blockOp 2) (hU.twoSiteSourceFactors hsimple)) =
      Matrix.reindex pL pR (staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀)) ∧
    Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl))
        (SourceFactors.sourceV (U.blockOp 2) (hU.twoSiteSourceFactors hsimple)) =
      Matrix.reindex pR pL' (staircaseMiddle (A := Fin d) (E := Fin d) v₀) := by
  dsimp only
  let er := ((Fintype.equivFin (Fin d)).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).left.symm))
  let el := ((Equiv.refl _).prodCongr (Fintype.equivFin (Fin d))).trans
    (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).right.symm))
  let eL : (Fin d × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) :=
    ((Equiv.refl (Fin d)).prodCongr (Fintype.equivFin (Fin d))).trans
      (finProdFinEquiv.trans (finCongr (by simp [pow_two])))
  let eR : (Fin d × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) :=
    ((Fintype.equivFin (Fin d)).prodCongr (Equiv.refl (Fin d))).trans
      (finProdFinEquiv.trans (finCongr (by simp [pow_two])))
  let pR := Equiv.prodCongr (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
  let F := Equiv.prodCongr (Equiv.prodCongr (finCongr hlU) (Equiv.refl (Fin d)))
    (Equiv.prodCongr (Equiv.refl (Fin d)) (finCongr hrU))
  let G := Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (Fin d)) (finCongr hrU))
    (Equiv.prodCongr (finCongr hlU) (Equiv.refl (Fin d)))
  have her : er.trans (finCongr hr) =
      (Equiv.prodCongr (Equiv.refl (Fin d)) (finCongr hrU)).trans eR := by
    apply Equiv.ext; rintro ⟨a, s⟩; apply Fin.ext
    simp only [er, eR, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
      finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    exact congrArg (fun n : ℕ ↦ s.val + n * ((Fintype.equivFin (Fin d)) a).val) hrU
  have hel : el.trans (finCongr hl) =
      (Equiv.prodCongr (finCongr hlU) (Equiv.refl (Fin d))).trans eL := by
    apply Equiv.ext; rintro ⟨t, b⟩; apply Fin.ext; simp [el, eL, finProdFinEquiv_apply_val]
  have hrows : (Equiv.prodCongr el er).trans (Equiv.prodCongr (finCongr hl) (finCongr hr)) =
      F.trans (Equiv.prodCongr eL eR) := Equiv.ext fun ⟨i, j⟩ ↦ Prod.ext
    (congrArg (fun e : _ ≃ _ ↦ e i) hel) (congrArg (fun e : _ ≃ _ ↦ e j) her)
  have hcols : (Equiv.prodCongr er el).trans (Equiv.prodCongr (finCongr hr) (finCongr hl)) =
      G.trans (Equiv.prodCongr eR eL) := Equiv.ext fun ⟨i, j⟩ ↦ Prod.ext
    (congrArg (fun e : _ ≃ _ ↦ e i) her) (congrArg (fun e : _ ≃ _ ↦ e j) hel)
  obtain ⟨hu, hv⟩ := four_spin_gate_reindex (finCongr hlU) (finCongr hrU)
    (sourceU U hU.ρ hU.ρ_posDef) (sourceV U hU.ρ hU.ρ_posDef)
  refine ⟨?_, ?_⟩
  · rw [hU.twoSiteSourceFactors_sourceU hsimple, hu]
    let M := staircaseMiddle (A := Fin ℓ[U]) (E := Fin r[U]) (sourceV U hU.ρ hU.ρ_posDef) *
      (sourceU U hU.ρ hU.ρ_posDef ⊗ₖ sourceU U hU.ρ hU.ρ_posDef)
    change Matrix.reindexLinearEquiv ℂ ℂ ((finCongr hl).prodCongr (finCongr hr)) (Equiv.refl _)
        (Matrix.reindexLinearEquiv ℂ ℂ (el.prodCongr er) pR M) =
      Matrix.reindexLinearEquiv ℂ ℂ (eL.prodCongr eR) pR
        (Matrix.reindexLinearEquiv ℂ ℂ F (Equiv.refl _) M)
    simp only [Matrix.reindexLinearEquiv_comp_apply, Equiv.trans_refl, Equiv.refl_trans, hrows]
  · rw [hU.twoSiteSourceFactors_sourceV hsimple, hv]
    let M := staircaseMiddle (A := Fin d) (E := Fin d) (sourceV U hU.ρ hU.ρ_posDef)
    change Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) ((finCongr hr).prodCongr (finCongr hl))
        (Matrix.reindexLinearEquiv ℂ ℂ pR (er.prodCongr el) M) =
      Matrix.reindexLinearEquiv ℂ ℂ pR (eR.prodCongr eL)
        (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) G M)
    simp only [Matrix.reindexLinearEquiv_comp_apply, Equiv.trans_refl, Equiv.refl_trans, hcols]

/-- Local adjoint certificate for supplied normalized source factors at square ranks.
Source: arXiv:1703.09188, proof of `PropChiral`, lines 1237--1252. -/
theorem IsMPUCanonicalFormII.exists_supplied_source_adjoint_certificate
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U) (S : SourceFactors U hU.ρ)
    (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo U N = (mpo U N)ᴴ) :
    ∃ (σ : ℂ) (x : Matrix.unitaryGroup (Fin (Fintype.card α)) ℂ),
      (σ = 1 ∨ σ = -1) ∧
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU U S) =
        σ • ((x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ) ⊗ₖ
          (x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ)ᴴ) *
          (Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr) (finCongr hl)) (SourceFactors.sourceV U S))ᴴ :=
  hU.exists_supplied_source_antiInv_certificate true hsimple S hr hl hTR

/-- Local sign certificate for the normalized coarse source gates under even-length
adjoint symmetry. Source: arXiv:1703.09188, proof of `PropChiral`, lines 1237--1252. -/
theorem IsMPUCanonicalFormII.exists_coarse_timeReversal_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
    ∃ (hr : r[U.blockOp 2] = Fintype.card (Fin 2 → Fin d))
      (hl : ℓ[U.blockOp 2] = Fintype.card (Fin 2 → Fin d))
      (σ : ℂ) (x : Matrix.unitaryGroup (Fin (Fintype.card (Fin 2 → Fin d))) ℂ),
      (σ = 1 ∨ σ = -1) ∧
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU (U.blockOp 2) (hU.twoSiteSourceFactors hsimple)) =
        σ • ((x : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
            (Fin (Fintype.card (Fin 2 → Fin d))) ℂ) ⊗ₖ
          (x : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
            (Fin (Fintype.card (Fin 2 → Fin d))) ℂ)ᴴ) *
          (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl))
            (SourceFactors.sourceV (U.blockOp 2) (hU.twoSiteSourceFactors hsimple)))ᴴ := by
  let hW := hU.blockOp 2 (by decide); have hSW := hU.isMPUSimple_blockOp_two hsimple
  obtain ⟨hr, hl⟩ := hW.sourceRanks_eq_phys_of_even_mpo_eq_antiInv true hSW hTR
  obtain ⟨σ, x, hσ, hlocal⟩ := hW.exists_supplied_source_antiInv_certificate true hSW
    (hU.twoSiteSourceFactors hsimple) hr hl hTR
  exact ⟨hr, hl, σ, x, hσ, hlocal⟩

/-- Four-original-spin time-reversal certificate for the canonical source standard form.
Source: arXiv:1703.09188, `PropChiral`, `eq:block-twosites` and `UUdaggertrick`,
lines 1201--1252. -/
theorem IsMPUCanonicalFormII.exists_local_timeReversal_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
    ∃ (hrU : r[U] = d) (hlU : ℓ[U] = d) (σ : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
        (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
      (σ = 1 ∨ σ = -1) ∧
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) * (staircaseMiddle v₀)ᴴ :=
  (hU.twoSiteStandardFormData hsimple).exists_antiInv_certificate true
    (hU.blockOp 2 (by decide)) hTR

/-- Constructed standard form together with its local time-reversal certificate.
Source: arXiv:1703.09188, `PropChiral` and `UUdaggertrick`, lines 1201--1252. -/
theorem IsMPUCanonicalFormII.exists_twoSiteStandardFormData_timeReversal_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U) (hsimple : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
    ∃ u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      ∃ _S : TwoSiteStandardFormData (U.blockOp 2) u v,
      ∃ (σ : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        (σ = 1 ∨ σ = -1) ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
          σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) * (staircaseMiddle v)ᴴ := by
  obtain ⟨hrU, hlU, σ, x, hσ, hlocal⟩ := hU.exists_local_timeReversal_certificate hsimple hTR
  exact ⟨_, _, (hU.twoSiteStandardFormData hsimple).reindexRanks
    (finCongr hlU) (finCongr hrU), σ, x, hσ, hlocal⟩

end MPOTensor
