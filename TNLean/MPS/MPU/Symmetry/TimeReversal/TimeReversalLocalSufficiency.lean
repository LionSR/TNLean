/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.StandardForm.SourceFactorsStandardForm
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalLocalNecessity
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalGateCertificate

/-!
# Even-ring contraction of the local time-reversal equation

The literal local sign equation gives both adjoint gate relations. Actual
standard-form data for the supplied normalized factors and their derived
physical-adjoint factors then close these relations on every even ring.
The local antecedent is unchanged; blocking only identifies the even ring
whose periodic operator is the conclusion.

Source: arXiv:1703.09188, `PropChiral`, `UUdaggertrick`, and
`eq:dagger-sym-cond`, lines 1214–1236. **Scope restriction (canonical source
construction):** The supplied factors use the recorded weight of a reduced
canonical presentation; see `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

open scoped Matrix Kronecker

namespace MPOTensor

/-- The local sign equation for actual normalized source factors closes on
every positive even ring. No extra local equation or adjoint-factor supplier
is assumed. Source: CPSV17, `PropChiral`, the implication proved by
`eq:dagger-sym-cond`, lines 1214–1236. -/
theorem IsMPUCanonicalFormII.mpo_even_eq_adjoint_of_source_local_certificate
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (S : SourceFactors U hU.ρ)
    (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (x : Matrix.unitaryGroup (Fin (Fintype.card α)) ℂ)
    (hlocal :
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU U S) =
        σ • ((x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ) ⊗ₖ
          (x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ)ᴴ) *
          (Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr) (finCongr hl))
            (SourceFactors.sourceV U S))ᴴ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) : mpo U N = (mpo U N)ᴴ := by
  classical
  let L := finCongr hl
  let R := finCongr hr
  let A := Matrix.reindex (Equiv.prodCongr L R) (Equiv.refl _) (SourceFactors.sourceU U S)
  let B := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr R L) (SourceFactors.sourceV U S)
  obtain ⟨dataS⟩ := hU.exists_twoSiteStandardFormData_sourceFactors hsimple S
  have dataA : TwoSiteStandardFormData (U.blockOp 2) A B := dataS.reindexRanks L R
  rcases heven with ⟨m, rfl⟩
  let : NeZero m := ⟨by omega⟩
  exact mpo_even_eq_conjTranspose_of_blockOp_two
    (dataA.mpo_blockOp_two_eq_conjTranspose_of_local_sign σ hσ x hlocal m)

/-- The original four-spin equation for the chosen source gates implies
adjoint symmetry at every even length of their actual standard-form tensor.
No stronger all-length symmetry is assumed. Source: CPSV17, `PropChiral`,
`UUdaggertrick` and `eq:dagger-sym-cond`, lines 1214–1236. -/
theorem IsMPUCanonicalFormII.mpo_standardForm_even_eq_adjoint_of_local_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (hrU : r[U] = d) (hlU : ℓ[U] = d)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal :
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
        (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) * (staircaseMiddle v₀)ᴴ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) :
    mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ := by
  classical
  obtain ⟨hrB, hlB⟩ := hU.twoSite_sourceRanks hsimple
  have hr : r[U.blockOp 2] = Fintype.card (Fin 2 → Fin d) := by
    rw [hrB, hrU]; simp [pow_two]
  have hl : ℓ[U.blockOp 2] = Fintype.card (Fin 2 → Fin d) := by
    rw [hlB, hlU]; simp [pow_two]
  let eL : (Fin d × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) :=
    ((Equiv.refl (Fin d)).prodCongr (Fintype.equivFin (Fin d))).trans
      (finProdFinEquiv.trans (finCongr (by simp [pow_two])))
  let eR : (Fin d × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) :=
    ((Fintype.equivFin (Fin d)).prodCongr (Equiv.refl (Fin d))).trans
      (finProdFinEquiv.trans (finCongr (by simp [pow_two])))
  let pL := Equiv.prodCongr eL eR
  let pL' := Equiv.prodCongr eR eL
  let pR := Equiv.prodCongr (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
  let x' : Matrix.unitaryGroup (Fin (Fintype.card (Fin 2 → Fin d))) ℂ :=
    ⟨Matrix.reindex eL eR (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
      (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
        (((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr x.property).reindex _ eL eR)⟩
  have hsource :
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU (ρ := hU.ρ) (U.blockOp 2)
            (hU.twoSiteSourceFactors hsimple)) =
        σ • ((x' : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
            (Fin (Fintype.card (Fin 2 → Fin d))) ℂ) ⊗ₖ
          (x' : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
            (Fin (Fintype.card (Fin 2 → Fin d))) ℂ)ᴴ) *
          (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl))
            (SourceFactors.sourceV (ρ := hU.ρ) (U.blockOp 2)
              (hU.twoSiteSourceFactors hsimple)))ᴴ := by
    obtain ⟨hA, hB⟩ := coarse_gates_eq_four_spin_gates hU hsimple hrU hlU hr hl
    rw [hA, hB]
    have h := congrArg (Matrix.reindexLinearEquiv ℂ ℂ pL pR) hlocal
    rw [Matrix.smul_mul] at h
    conv_rhs at h => rw [map_smul, ← Matrix.reindexLinearEquiv_mul ℂ ℂ pL pL' pR]
    have hk : Matrix.reindexLinearEquiv ℂ ℂ pL pL'
        ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) =
        (x' : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
            (Fin (Fintype.card (Fin 2 → Fin d))) ℂ) ⊗ₖ
          (x' : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
            (Fin (Fintype.card (Fin 2 → Fin d))) ℂ)ᴴ := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, x', pL, pL',
        Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
    rw [hk, Matrix.coe_reindexLinearEquiv, Matrix.coe_reindexLinearEquiv,
      ← Matrix.conjTranspose_reindex, ← Matrix.smul_mul] at h
    exact h
  exact (hU.blockOp 2 (by decide)).mpo_even_eq_adjoint_of_source_local_certificate
    (hU.isMPUSimple_blockOp_two hsimple) (hU.twoSiteSourceFactors hsimple)
    hr hl σ hσ x' hsource N hN heven

/-- The chosen canonical source standard form obeys the literal local
criterion with exactly the source's even-standard-form-length convention.
The rank identifications in the local equation are derived in the forward
implication. Source: CPSV17, `PropChiral`, lines 1201–1252. -/
theorem IsMPUCanonicalFormII.standardForm_even_timeReversal_iff_exists_local_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) :
    (∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) ↔
      ∃ (hrU : r[U] = d) (hlU : ℓ[U] = d) (σ : ℂ)
        (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
          (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
        let v₀ := Matrix.reindex (Equiv.refl _)
          (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
        (σ = 1 ∨ σ = -1) ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) * (staircaseMiddle v₀)ᴴ := by
  constructor
  · exact hU.exists_local_timeReversal_certificate hsimple
  · rintro ⟨hrU, hlU, σ, x, hσ, hlocal⟩ N hN heven
    exact hU.mpo_standardForm_even_eq_adjoint_of_local_certificate
      hsimple hrU hlU σ hσ x hlocal N hN heven

end MPOTensor
