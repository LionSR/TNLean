/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.Symmetry.Transposition.TranspositionLocalNecessity
import TNLean.MPS.MPU.StandardForm.SourceFactorsStandardForm
import QICLean.Analysis.Isometry.UnitPhaseScalar
import TNLean.MPS.MPU.Symmetry.Transposition.TranspositionGateCertificate

/-!
# Even-ring converse of the local transposition phase equation

For a unit phase c, the local equation for the actual normalized source
factors gives transpose symmetry on every even ring, through the standard form
of the two-site block that these factors supply
(`MPOTensor.TwoSiteStandardFormData.mpo_blockOp_two_eq_transpose_of_local_phase`).
No phase sign restriction, transform witness or extra local hypothesis is added.

Source: arXiv:1703.09188, `prop:local-char-transposition` and
`UUtransposetrick`, lines 1258–1288. **Scope restriction (canonical source
construction):** The final equivalence concerns the standard form actually
constructed from a simple reduced canonical tensor; arbitrary supplied
presentations remain covered by `docs/paper-gaps/mpu_canonical_form_full_support.tex`.
-/

open scoped Matrix Kronecker

namespace MPOTensor

/-- The actual normalized source phase equation implies transpose symmetry
on every even ring. The actual transpose factors and their standard forms are
derived internally. Source: CPSV17, `prop:local-char-transposition`,
lines 1266–1288. -/
theorem IsMPUCanonicalFormII.mpo_even_eq_transpose_of_source_local_certificate
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (S : SourceFactors U hU.ρ)
    (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α)
    (c : ℂ) (hc : ‖c‖ = 1) (x : Matrix.unitaryGroup (Fin (Fintype.card α)) ℂ)
    (hlocal :
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU U S) =
        c • ((x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ) ⊗ₖ
          (x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ)ᵀ) *
          (Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr) (finCongr hl)) (SourceFactors.sourceV U S))ᵀ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) : mpo U N = (mpo U N)ᵀ := by
  classical
  let L := finCongr hl
  let R := finCongr hr
  let A := Matrix.reindex (Equiv.prodCongr L R) (Equiv.refl _) (SourceFactors.sourceU U S)
  let B := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr R L) (SourceFactors.sourceV U S)
  obtain ⟨dataS⟩ := hU.exists_twoSiteStandardFormData_sourceFactors hsimple S
  have dataA : TwoSiteStandardFormData (U.blockOp 2) A B := dataS.reindexRanks L R
  rcases heven with ⟨m, rfl⟩
  let : NeZero m := ⟨by omega⟩
  exact mpo_even_eq_transpose_of_blockOp_two
    (dataA.mpo_blockOp_two_eq_transpose_of_local_phase c hc x hlocal m)

/-- The original four-spin equation for the chosen source gates implies
transpose symmetry at every even length of their actual standard-form tensor.
No stronger all-length symmetry is assumed. Source: CPSV17, `prop:local-char-transposition` and
`UUtransposetrick`, lines 1258–1288. -/
theorem IsMPUCanonicalFormII.mpo_standardForm_even_eq_transpose_of_local_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (hrU : r[U] = d) (hlU : ℓ[U] = d)
    (c : ℂ) (hc : ‖c‖ = 1)
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal :
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
        (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) * (staircaseMiddle v₀)ᵀ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) :
    mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᵀ := by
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
        c • ((x' : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
            (Fin (Fintype.card (Fin 2 → Fin d))) ℂ) ⊗ₖ
          (x' : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
            (Fin (Fintype.card (Fin 2 → Fin d))) ℂ)ᵀ) *
          (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hr) (finCongr hl))
            (SourceFactors.sourceV (ρ := hU.ρ) (U.blockOp 2)
              (hU.twoSiteSourceFactors hsimple)))ᵀ := by
    obtain ⟨hA, hB⟩ := coarse_gates_eq_four_spin_gates hU hsimple hrU hlU hr hl
    rw [hA, hB]
    have h := congrArg (Matrix.reindexLinearEquiv ℂ ℂ pL pR) hlocal
    rw [Matrix.smul_mul] at h
    conv_rhs at h => rw [map_smul, ← Matrix.reindexLinearEquiv_mul ℂ ℂ pL pL' pR]
    have hk : Matrix.reindexLinearEquiv ℂ ℂ pL pL'
        ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) =
        (x' : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
            (Fin (Fintype.card (Fin 2 → Fin d))) ℂ) ⊗ₖ
          (x' : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
            (Fin (Fintype.card (Fin 2 → Fin d))) ℂ)ᵀ := by
      ext ⟨a, b⟩ ⟨c, e⟩
      simp only [Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, Matrix.transpose_apply, x', pL, pL',
        Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
    rw [hk, Matrix.coe_reindexLinearEquiv, Matrix.coe_reindexLinearEquiv,
      ← Matrix.transpose_reindex, ← Matrix.smul_mul] at h
    exact h
  exact (hU.blockOp 2 (by decide)).mpo_even_eq_transpose_of_source_local_certificate
    (hU.isMPUSimple_blockOp_two hsimple) (hU.twoSiteSourceFactors hsimple)
    hr hl c hc x' hsource N hN heven

/-- The chosen canonical source standard form obeys the literal local
criterion with exactly the source's even-standard-form-length convention.
The rank identifications in the local equation are derived in the forward
implication. Source: CPSV17, `prop:local-char-transposition`, lines 1258–1288. -/
theorem IsMPUCanonicalFormII.standardForm_even_transposition_iff_exists_local_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) :
    (∀ N : ℕ, 1 < N → Even N → mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᵀ) ↔
      ∃ (hrU : r[U] = d) (hlU : ℓ[U] = d) (c : ℂ)
        (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
          (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
        let v₀ := Matrix.reindex (Equiv.refl _)
          (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
        ‖c‖ = 1 ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) * (staircaseMiddle v₀)ᵀ := by
  constructor
  · exact hU.exists_local_transposition_certificate hsimple
  · rintro ⟨hrU, hlU, c, x, hc, hlocal⟩ N hN heven
    exact hU.mpo_standardForm_even_eq_transpose_of_local_certificate
      hsimple hrU hlU c hc x hlocal N hN heven

end MPOTensor
