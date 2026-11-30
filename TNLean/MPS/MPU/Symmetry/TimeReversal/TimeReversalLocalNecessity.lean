/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.StandardForm.TwoSiteStandardFormSourceCuts
import TNLean.MPS.MPU.StandardForm.ConjugationSourceFactors

/-!
# Deriving the local time-reversal certificate from the actual coarse factors

The coarse source factors and their physical-adjoint counterparts are actual
normalized records. The finite-chain hypothesis is exactly at even lengths
of the standard-form tensor, whose site contains two original spins. The
even-family Fundamental Theorem retains an unblocked sign, which cancels in
the two-letter source gate. Its two unitary equations then force a common
local sign. An explicit coordinate dictionary gives the literal
four-original-spin equation without another physical block.

**Scope restriction (canonical source construction):** The coarse and original-spin certificate
theorems concern the actual standard form constructed from the chosen simple
reduced canonical source tensor. Arbitrary supplied standard forms and the
converse are treated separately; see
`docs/paper-gaps/mpu_canonical_form_full_support.tex`. The original-leg rank
dictionary is proved explicitly. The even-length convention and the need to
retain the intermediate sign are recorded in
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`.

Source: arXiv:1703.09188, `PropChiral`, `eq:block-twosites`, and
`UUdaggertrick`, lines 1201–1252.
-/

open scoped Matrix Kronecker BigOperators

namespace MPOTensor

private theorem unitary_exchange_sign
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (X Y : Matrix.unitaryGroup ι ℂ)
    (hK : ((Y : Matrix ι ι ℂ) * (X : Matrix ι ι ℂ)) ⊗ₖ
      ((X : Matrix ι ι ℂ) * (Y : Matrix ι ι ℂ)) = 1) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      (Y : Matrix ι ι ℂ) = σ • (X : Matrix ι ι ℂ)ᴴ := by
  obtain ⟨σ, hσ, hYX, hXY⟩ := Matrix.exists_eq_smul_one_of_kronecker_eq_one hK
  have hX : (X : Matrix ι ι ℂ) * (X : Matrix ι ι ℂ)ᴴ = 1 :=
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr X.property).2
  have hY : (Y : Matrix ι ι ℂ) = σ • (X : Matrix ι ι ℂ)ᴴ := by
    calc
      (Y : Matrix ι ι ℂ) =
          ((Y : Matrix ι ι ℂ) * (X : Matrix ι ι ℂ)) * (X : Matrix ι ι ℂ)ᴴ := by
            rw [Matrix.mul_assoc, hX, Matrix.mul_one]
      _ = σ • (X : Matrix ι ι ℂ)ᴴ := by
        rw [hYX, Matrix.smul_mul, Matrix.one_mul]
  have hXY' : (X : Matrix ι ι ℂ) * (Y : Matrix ι ι ℂ) = σ • 1 := by
    rw [hY, Matrix.mul_smul, hX]
  have hscalar : σ = σ⁻¹ := by
    let i : ι := Classical.arbitrary ι
    have h := congrArg (fun M : Matrix ι ι ℂ ↦ M i i) (hXY'.symm.trans hXY)
    simpa only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one] using h
  have hsq : σ ^ 2 = 1 := by
    calc
      σ ^ 2 = σ * σ := pow_two _
      _ = σ⁻¹ * σ := congrArg (· * σ) hscalar
      _ = 1 := inv_mul_cancel₀ hσ
  exact ⟨σ, sq_eq_one_iff.mp hsq, hY⟩

private theorem local_sign_of_adjoint_gate_gauges
    {ι P : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype P]
    (A : Matrix (ι × ι) P ℂ) (B : Matrix P (ι × ι) ℂ)
    (hA : A.IsCoisometry) (X Y : Matrix.unitaryGroup ι ℂ)
    (hfirst : Bᴴ = ((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) * A)
    (hsecond : Aᴴ = B * ((Y : Matrix ι ι ℂ)ᴴ ⊗ₖ (X : Matrix ι ι ℂ)ᴴ)) :
    ∃ (σ : ℂ) (x : Matrix.unitaryGroup ι ℂ),
      (σ = 1 ∨ σ = -1) ∧
      A = σ • ((x : Matrix ι ι ℂ) ⊗ₖ (x : Matrix ι ι ℂ)ᴴ) * Bᴴ := by
  have hdagger := congrArg Matrix.conjTranspose hsecond
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_kronecker] at hdagger
  have hcancel := hdagger
  rw [hfirst, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul] at hcancel
  have hA' : A * Aᴴ = 1 := hA
  have hK : ((Y : Matrix ι ι ℂ) * (X : Matrix ι ι ℂ)) ⊗ₖ
      ((X : Matrix ι ι ℂ) * (Y : Matrix ι ι ℂ)) = 1 := by
    have h := congrArg (fun M : Matrix (ι × ι) P ℂ ↦ M * Aᴴ) hcancel
    simpa only [Matrix.mul_assoc, hA', Matrix.mul_one] using h.symm
  obtain ⟨σ, hσ, hY⟩ := unitary_exchange_sign X Y hK
  refine ⟨σ, star X, hσ, ?_⟩
  rw [hdagger, hY, Matrix.smul_kronecker]
  simp only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]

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
  have hmiddle : staircaseMiddle (A := Fin d) (E := Fin d)
      (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr er el) v) =
      Matrix.reindex F E (staircaseMiddle (A := Fin ℓ) (E := Fin r) v) := by
    apply Matrix.ext
    rintro ⟨⟨a, b⟩, c, e⟩ ⟨⟨a', b'⟩, c', e'⟩
    simp [staircaseMiddle, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.reindex_apply, F, E, Matrix.one_apply,
      el.symm.injective.eq_iff, er.symm.injective.eq_iff]
  have hkronecker :
      Matrix.reindex (Equiv.prodCongr el er) (Equiv.refl _) u ⊗ₖ
        Matrix.reindex (Equiv.prodCongr el er) (Equiv.refl _) u =
      Matrix.reindex E (Equiv.refl _) (u ⊗ₖ u) :=
    Matrix.kroneckerMap_reindex (fun a b : ℂ ↦ a * b)
      (Equiv.prodCongr el er) (Equiv.refl _)
      (Equiv.prodCongr el er) (Equiv.refl _) u u
  constructor
  · rw [hmiddle, hkronecker]
    exact Matrix.reindexLinearEquiv_mul ℂ ℂ F E (Equiv.refl _) _ _
  · apply Matrix.ext
    rintro ⟨⟨a, b⟩, c, e⟩ ⟨⟨a', b'⟩, c', e'⟩
    rfl

/-- The normalized coarse source gates are exactly the literal four-spin
matrices, after the explicit physical-pair and source-rank identifications.
Source: CPSV17, `eq:block-twosites`, lines 1237–1249. -/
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
  let er := ((Fintype.equivFin (Fin d)).prodCongr (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).1.symm))
  let el := ((Equiv.refl _).prodCongr (Fintype.equivFin (Fin d))).trans
    (finProdFinEquiv.trans (finCongr (hU.twoSite_sourceRanks hsimple).2.symm))
  let R := finCongr hr
  let L := finCongr hl
  let er₀ := finCongr hrU
  let el₀ := finCongr hlU
  let eL : (Fin d × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) :=
    ((Equiv.refl (Fin d)).prodCongr (Fintype.equivFin (Fin d))).trans
      (finProdFinEquiv.trans (finCongr (by simp [pow_two])))
  let eR : (Fin d × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) :=
    ((Fintype.equivFin (Fin d)).prodCongr (Equiv.refl (Fin d))).trans
      (finProdFinEquiv.trans (finCongr (by simp [pow_two])))
  let pL := Equiv.prodCongr eL eR
  let pL' := Equiv.prodCongr eR eL
  let pR := Equiv.prodCongr (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
  let F := Equiv.prodCongr (Equiv.prodCongr el₀ (Equiv.refl (Fin d)))
    (Equiv.prodCongr (Equiv.refl (Fin d)) er₀)
  let G := Equiv.prodCongr (Equiv.prodCongr (Equiv.refl (Fin d)) er₀)
    (Equiv.prodCongr el₀ (Equiv.refl (Fin d)))
  have her : er.trans R = (Equiv.prodCongr (Equiv.refl (Fin d)) er₀).trans eR := by
    apply Equiv.ext
    rintro ⟨a, s⟩
    apply Fin.ext
    simp only [er, R, eR, er₀, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.refl_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    exact congrArg (fun n : ℕ ↦ s.val + n * ((Fintype.equivFin (Fin d)) a).val) hrU
  have hel : el.trans L = (Equiv.prodCongr el₀ (Equiv.refl (Fin d))).trans eL := by
    apply Equiv.ext
    rintro ⟨t, b⟩
    apply Fin.ext
    simp [el, L, eL, el₀, finProdFinEquiv_apply_val]
  have hrows : (Equiv.prodCongr el er).trans (Equiv.prodCongr L R) = F.trans pL := by
    apply Equiv.ext
    rintro ⟨i, j⟩
    apply Prod.ext
    · exact congrArg (fun e : (Fin ℓ[U] × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) ↦ e i) hel
    · exact congrArg (fun e : (Fin d × Fin r[U]) ≃ Fin (Fintype.card (Fin 2 → Fin d)) ↦ e j) her
  have hcols : (Equiv.prodCongr er el).trans (Equiv.prodCongr R L) = G.trans pL' := by
    apply Equiv.ext
    rintro ⟨i, j⟩
    apply Prod.ext
    · exact congrArg (fun e : (Fin d × Fin r[U]) ≃ Fin (Fintype.card (Fin 2 → Fin d)) ↦ e i) her
    · exact congrArg (fun e : (Fin ℓ[U] × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) ↦ e j) hel
  obtain ⟨hu, hv⟩ := four_spin_gate_reindex el₀ er₀
    (sourceU U hU.ρ hU.ρ_posDef) (sourceV U hU.ρ hU.ρ_posDef)
  dsimp only
  constructor
  · rw [hU.twoSiteSourceFactors_sourceU hsimple, hu]
    let M := staircaseMiddle (A := Fin ℓ[U]) (E := Fin r[U])
      (sourceV U hU.ρ hU.ρ_posDef) *
        (sourceU U hU.ρ hU.ρ_posDef ⊗ₖ sourceU U hU.ρ hU.ρ_posDef)
    change Matrix.reindexLinearEquiv ℂ ℂ (Equiv.prodCongr L R) (Equiv.refl _)
        (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.prodCongr el er) pR M) =
      Matrix.reindexLinearEquiv ℂ ℂ pL pR
        (Matrix.reindexLinearEquiv ℂ ℂ F (Equiv.refl _) M)
    simp only [Matrix.reindexLinearEquiv_comp_apply, Equiv.trans_refl,
      Equiv.refl_trans, hrows]
  · rw [hU.twoSiteSourceFactors_sourceV hsimple, hv]
    let M := staircaseMiddle (A := Fin d) (E := Fin d) (sourceV U hU.ρ hU.ρ_posDef)
    change Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) (Equiv.prodCongr R L)
        (Matrix.reindexLinearEquiv ℂ ℂ pR (Equiv.prodCongr er el) M) =
      Matrix.reindexLinearEquiv ℂ ℂ pR pL'
        (Matrix.reindexLinearEquiv ℂ ℂ (Equiv.refl _) G M)
    simp only [Matrix.reindexLinearEquiv_comp_apply, Equiv.trans_refl,
      Equiv.refl_trans, hcols]

/-- Actual normalized source factors of an explicitly canonical simple tensor
have a local adjoint certificate when its even periodic family is adjoint
invariant and its source ranks equal the physical dimension. The adjoint
factors and both comparison gauges are derived internally.
Source: arXiv:1703.09188, proof of `PropChiral`, lines 1237–1252. -/
theorem IsMPUCanonicalFormII.exists_supplied_source_adjoint_certificate
    {α : Type*} [Fintype α] [DecidableEq α] {D : ℕ} {U : MPTensor (α × α) (Fin D)}
    (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U) (S : SourceFactors U hU.ρ)
    (hr : r[U] = Fintype.card α) (hl : ℓ[U] = Fintype.card α)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo U N = (mpo U N)ᴴ) :
    ∃ (σ : ℂ) (x : Matrix.unitaryGroup (Fin (Fintype.card α)) ℂ),
      (σ = 1 ∨ σ = -1) ∧
      Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr)) (Equiv.refl _)
          (SourceFactors.sourceU U S) =
        σ • ((x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ) ⊗ₖ
          (x : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℂ)ᴴ) *
          (Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr) (finCongr hl)) (SourceFactors.sourceV U S))ᴴ := by
  classical
  let q := Fintype.card α
  let T := SourceFactors.physicalAdjoint hU hsimple S hr hl
  have hEq : ∀ N : ℕ, 1 < N → Even N →
      mpo U N = mpo (MPOTensor.physicalAdjointTensor U) N :=
    fun N hN heven ↦ (hTR N hN heven).trans (mpo_physicalAdjointTensor_eq_conjTranspose U N).symm
  have huS := hU.sourceFactors_sourceU_isUnitaryBetween hsimple S
  have huT := hU.physicalAdjointTensor.sourceFactors_sourceU_isUnitaryBetween
    (hU.isMPUSimple_physicalAdjointTensor hsimple) T
  obtain ⟨hrFT, hlFT, X, Y, hu, hv⟩ :=
    hU.exists_supplied_source_gate_unitary_gauges_of_mpo_eq_even
      hU.physicalAdjointTensor S T huS huT hEq
  let L := finCongr hl
  let R := finCongr hr
  let LA := finCongr ((leftRank_physicalAdjointTensor U).trans hr)
  let RA := finCongr ((rightRank_physicalAdjointTensor U).trans hl)
  let A := Matrix.reindex (Equiv.prodCongr L R) (Equiv.refl _) (SourceFactors.sourceU U S)
  let B := Matrix.reindex (Equiv.refl _) (Equiv.prodCongr R L) (SourceFactors.sourceV U S)
  let X' : Matrix.unitaryGroup (Fin q) ℂ :=
    ⟨Matrix.reindex LA LA X, Matrix.reindex_mem_unitaryGroup _ _ X.property⟩
  let Y' : Matrix.unitaryGroup (Fin q) ℂ :=
    ⟨Matrix.reindex RA RA Y, Matrix.reindex_mem_unitaryGroup _ _ Y.property⟩
  let erA := finCongr (rightRank_physicalAdjointTensor U).symm
  let elA := finCongr (leftRank_physicalAdjointTensor U).symm
  let erFT := finCongr hrFT.symm
  let elFT := finCongr hlFT.symm
  have hUA : Matrix.reindex (Equiv.prodCongr LA RA) (Equiv.refl _)
      (Matrix.reindex (Equiv.prodCongr elA erA) (Equiv.refl _)
        (SourceFactors.sourceV U S)ᴴ) = Bᴴ := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rfl
  have hUFT : Matrix.reindex (Equiv.prodCongr LA RA) (Equiv.refl _)
      (Matrix.reindex (Equiv.prodCongr elFT erFT) (Equiv.refl _)
        (SourceFactors.sourceU U S)) = A := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rfl
  have hVA : Matrix.reindex (Equiv.refl _) (Equiv.prodCongr RA LA)
      (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr erA elA)
        (SourceFactors.sourceU U S)ᴴ) = Aᴴ := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rfl
  have hVFT : Matrix.reindex (Equiv.refl _) (Equiv.prodCongr RA LA)
      (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr erFT elFT)
        (SourceFactors.sourceV U S)) = B := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rfl
  have hfirst : Bᴴ = ((X' : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ
      (Y' : Matrix (Fin q) (Fin q) ℂ)) * A := by
    have h := congrArg (Matrix.reindex (Equiv.prodCongr LA RA) (Equiv.refl _)) hu
    dsimp only [T] at h
    rw [SourceFactors.sourceU_physicalAdjoint] at h
    rw [Matrix.reindex_kronecker_mul] at h
    rw [hUA, hUFT] at h
    exact h
  have hsecond : Aᴴ = B * ((Y' : Matrix (Fin q) (Fin q) ℂ)ᴴ ⊗ₖ
      (X' : Matrix (Fin q) (Fin q) ℂ)ᴴ) := by
    have h := congrArg (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr RA LA)) hv
    dsimp only [T] at h
    rw [SourceFactors.sourceV_physicalAdjoint] at h
    rw [Matrix.reindex_mul_kronecker] at h
    rw [hVA, hVFT] at h
    simpa only [X', Y', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex] using h
  have hA : A.IsCoisometry := (huS.reindex _ (Equiv.prodCongr L R) (Equiv.refl _)).2
  have hq : Nonempty (Fin q) := ⟨⟨0, Fintype.card_pos_iff.mpr hU.nonempty_phys⟩⟩
  obtain ⟨σ, x, hσ, hlocal⟩ := local_sign_of_adjoint_gate_gauges A B hA X' Y' hfirst hsecond
  exact ⟨σ, x, hσ, hlocal⟩

/-- Global adjoint symmetry at even standard-form lengths yields an actual local
sign certificate for the normalized coarse source gates, in physical-block
coordinates. The rank equalities, adjoint factors and comparison gauges are
all derived. Source: arXiv:1703.09188, proof of `PropChiral`, lines 1237–1252. -/
theorem IsMPUCanonicalFormII.exists_coarse_timeReversal_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N →
      mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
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
          (Matrix.reindex (Equiv.refl _)
            (Equiv.prodCongr (finCongr hr) (finCongr hl))
            (SourceFactors.sourceV (U.blockOp 2)
              (hU.twoSiteSourceFactors hsimple)))ᴴ := by
  classical
  let W := U.blockOp 2
  let hW := hU.blockOp 2 (by decide)
  let S : SourceFactors W hW.ρ := hU.twoSiteSourceFactors hsimple
  have hSW := hU.isMPUSimple_blockOp_two hsimple
  obtain ⟨hrU, hlU⟩ := hU.sourceRanks_eq_phys_of_standardForm_even_mpo_eq_adjoint hsimple hTR
  obtain ⟨hrB, hlB⟩ := hU.twoSite_sourceRanks hsimple
  have hr : r[W] = Fintype.card (Fin 2 → Fin d) := by
    rw [hrB, hrU]; simp [pow_two]
  have hl : ℓ[W] = Fintype.card (Fin 2 → Fin d) := by
    rw [hlB, hlU]; simp [pow_two]
  obtain ⟨σ, x, hσ, hlocal⟩ :=
    hW.exists_supplied_source_adjoint_certificate hSW S hr hl hTR
  exact ⟨hr, hl, σ, x, hσ, hlocal⟩

/-- The literal four-original-spin time-reversal certificate for the actual
canonical source standard form. The source ranks are proved to equal d;
the supplied gates are then transported only along these canonical rank
identifications. No local certificate or gauge-existence premise is assumed.
Source: arXiv:1703.09188, `PropChiral`, `eq:block-twosites` and
`UUdaggertrick`, lines 1201–1252. The finite-chain hypothesis is at even
standard-form lengths, and no additional blocking is used. -/
theorem IsMPUCanonicalFormII.exists_local_timeReversal_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N →
      mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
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
  obtain ⟨hrU, hlU⟩ := hU.sourceRanks_eq_phys_of_standardForm_even_mpo_eq_adjoint hsimple hTR
  simp only [Fintype.card_fin] at hrU hlU
  obtain ⟨hr, hl, σ, x, hσ, h⟩ := hU.exists_coarse_timeReversal_certificate hsimple hTR
  let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hlU) (finCongr hrU))
    (Equiv.refl _) (sourceU U hU.ρ hU.ρ_posDef)
  let v₀ := Matrix.reindex (Equiv.refl _)
    (Equiv.prodCongr (finCongr hrU) (finCongr hlU)) (sourceV U hU.ρ hU.ρ_posDef)
  let A := staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀)
  let B := staircaseMiddle (A := Fin d) (E := Fin d) v₀
  let eL : (Fin d × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) :=
    ((Equiv.refl (Fin d)).prodCongr (Fintype.equivFin (Fin d))).trans
      (finProdFinEquiv.trans (finCongr (by simp [pow_two])))
  let eR : (Fin d × Fin d) ≃ Fin (Fintype.card (Fin 2 → Fin d)) :=
    ((Fintype.equivFin (Fin d)).prodCongr (Equiv.refl (Fin d))).trans
      (finProdFinEquiv.trans (finCongr (by simp [pow_two])))
  let pL := Equiv.prodCongr eL eR
  let pL' := Equiv.prodCongr eR eL
  let pR := Equiv.prodCongr (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
  let x₀ : Matrix.unitaryGroup (Fin d × Fin d) ℂ :=
    ⟨Matrix.reindex eL.symm eR.symm
        (x : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
          (Fin (Fintype.card (Fin 2 → Fin d))) ℂ),
      (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
        (((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr x.property).reindex _
          eL.symm eR.symm)⟩
  obtain ⟨hA, hB⟩ := coarse_gates_eq_four_spin_gates hU hsimple hrU hlU hr hl
  rw [hA, hB, Matrix.smul_mul] at h
  have h' := congrArg (Matrix.reindexLinearEquiv ℂ ℂ pL.symm pR.symm) h
  rw [map_smul, ← Matrix.reindexLinearEquiv_mul ℂ ℂ pL.symm pL'.symm pR.symm] at h'
  have hA' : Matrix.reindexLinearEquiv ℂ ℂ pL.symm pR.symm (Matrix.reindex pL pR A) = A := by
    change (Matrix.reindexLinearEquiv ℂ ℂ pL pR).symm (Matrix.reindexLinearEquiv ℂ ℂ pL pR A) = A
    exact (Matrix.reindexLinearEquiv ℂ ℂ pL pR).symm_apply_apply A
  have hB' : Matrix.reindexLinearEquiv ℂ ℂ pL'.symm pR.symm
      (Matrix.reindex pR pL' B)ᴴ = Bᴴ := by
    rw [Matrix.conjTranspose_reindex]
    change (Matrix.reindexLinearEquiv ℂ ℂ pL' pR).symm
      (Matrix.reindexLinearEquiv ℂ ℂ pL' pR Bᴴ) = Bᴴ
    exact (Matrix.reindexLinearEquiv ℂ ℂ pL' pR).symm_apply_apply Bᴴ
  have hk : Matrix.reindexLinearEquiv ℂ ℂ pL.symm pL'.symm
      ((x : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
          (Fin (Fintype.card (Fin 2 → Fin d))) ℂ) ⊗ₖ
        (x : Matrix (Fin (Fintype.card (Fin 2 → Fin d)))
          (Fin (Fintype.card (Fin 2 → Fin d))) ℂ)ᴴ) =
      (x₀ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
        (x₀ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, x₀, pL, pL',
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.symm_symm]
  rw [hA', hk, hB'] at h'
  refine ⟨hrU, hlU, σ, x₀, hσ, ?_⟩
  change A = σ • ((x₀ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
    (x₀ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) * Bᴴ
  rw [Matrix.smul_mul]
  exact h'

/-- The actual constructed standard form can be supplied together with its
literal local time-reversal certificate. This derives the pointwise data
needed by the intrinsic-sign path theorem, without assuming the missing
certificate or continuity of any factor choice. Source: arXiv:1703.09188,
`PropChiral` and `UUdaggertrick`, lines 1201–1252. -/
theorem IsMPUCanonicalFormII.exists_twoSiteStandardFormData_timeReversal_certificate
    {d D : ℕ} {U : MPOTensor d D} (hU : IsMPUCanonicalFormII U)
    (hsimple : IsMPUSimple U)
    (hTR : ∀ N : ℕ, 1 < N → Even N →
      mpo (U.blockOp 2) N = (mpo (U.blockOp 2) N)ᴴ) :
    ∃ u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      ∃ _S : TwoSiteStandardFormData (U.blockOp 2) u v,
      ∃ (σ : ℂ) (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        (σ = 1 ∨ σ = -1) ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
          σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
            (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) * (staircaseMiddle v)ᴴ := by
  obtain ⟨hrU, hlU, σ, x, hσ, hlocal⟩ :=
    hU.exists_local_timeReversal_certificate hsimple hTR
  exact ⟨_, _, (hU.twoSiteStandardFormData hsimple).reindexRanks
    (finCongr hlU) (finCongr hrU), σ, x, hσ, hlocal⟩

end MPOTensor
