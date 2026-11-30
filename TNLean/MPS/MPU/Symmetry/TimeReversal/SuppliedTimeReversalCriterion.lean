/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.StandardForm.SuppliedFourSpinSourceComparison
import TNLean.MPS.MPU.Symmetry.TimeReversal.TimeReversalLocalSufficiency
import TNLean.MPS.MPU.StandardForm.StandardFormFromGates

/-!
# Time reversal for arbitrary supplied standard forms

The actual four-spin comparison transports the normalized source
certificate to any supplied gates in the same canonical ambient tensor.
Its two independent comparison unitaries combine into one unitary in the
literal four-spin equation. No normalization of the supplied half factors
or chosen gauge witness is required.

The sufficiency direction needs no canonical form: it holds for every
supplied square standard form, and in particular for the tensor in standard
form built from any two unitary gates. The necessity direction keeps ambient
canonical form II explicit; minimal cut ranks do not eliminate virtual padding.
This is no restriction relative to the source, whose
standard forms are those of canonical tensors, and the source proposition is
`MPOTensor.IsMPUCanonicalFormII.standardForm_even_timeReversal_iff`; see
`docs/paper-gaps/mpu_standard_form_canonical_convention.tex`. The finite-chain
hypothesis concerns even standard-form lengths; see
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`.

Source: arXiv:1703.09188, `PropChiral`, `eq:block-twosites` and
`UUdaggertrick`, lines 1201–1252.
-/

open scoped Matrix Kronecker BigOperators

namespace MPOTensor

private theorem adjoint_certificate_of_unitary_gate_transport
    {ι P : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι × ι) P ℂ) (B : Matrix P (ι × ι) ℂ)
    (X Y z : Matrix.unitaryGroup ι ℂ) (σ : ℂ)
    (h : ((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) * A =
      σ • ((z : Matrix ι ι ℂ) ⊗ₖ (z : Matrix ι ι ℂ)ᴴ) *
        (B * ((Y : Matrix ι ι ℂ)ᴴ ⊗ₖ (X : Matrix ι ι ℂ)ᴴ))ᴴ) :
    ∃ w : Matrix.unitaryGroup ι ℂ,
      A = σ • ((w : Matrix ι ι ℂ) ⊗ₖ (w : Matrix ι ι ℂ)ᴴ) * Bᴴ := by
  let w := star X * z * Y
  have hXY := (Matrix.isUnitaryBetween_coe_unitaryGroup X).kronecker _ _
    (Matrix.isUnitaryBetween_coe_unitaryGroup Y)
  have hcancel : ((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
      ((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) = 1 := by
    rw [← Matrix.conjTranspose_kronecker]
    exact hXY.1
  have hw : ((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
      ((z : Matrix ι ι ℂ) ⊗ₖ (z : Matrix ι ι ℂ)ᴴ) *
      ((Y : Matrix ι ι ℂ) ⊗ₖ (X : Matrix ι ι ℂ)) =
      (w : Matrix ι ι ℂ) ⊗ₖ (w : Matrix ι ι ℂ)ᴴ := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [w, Submonoid.coe_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨w, ?_⟩
  calc
    A = ((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
        (((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) * A) := by
      rw [← Matrix.mul_assoc, hcancel, Matrix.one_mul]
    _ = ((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
        (σ • ((z : Matrix ι ι ℂ) ⊗ₖ (z : Matrix ι ι ℂ)ᴴ) *
          (B * ((Y : Matrix ι ι ℂ)ᴴ ⊗ₖ (X : Matrix ι ι ℂ)ᴴ))ᴴ) := by rw [h]
    _ = σ • (((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
        ((z : Matrix ι ι ℂ) ⊗ₖ (z : Matrix ι ι ℂ)ᴴ) *
        ((Y : Matrix ι ι ℂ) ⊗ₖ (X : Matrix ι ι ℂ))) * Bᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = σ • ((w : Matrix ι ι ℂ) ⊗ₖ (w : Matrix ι ι ℂ)ᴴ) * Bᴴ := by rw [hw]

namespace TwoSiteStandardFormData

/-- Even-family time reversal gives the literal four-spin certificate for
any supplied standard form with `ℓ = r = card α` in an explicitly canonical
ambient tensor. Source: CPSV17, `PropChiral` and `UUdaggertrick`, lines 1201–1252. -/
theorem exists_timeReversal_certificate_of_card_ranks
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hℓ : ℓ = Fintype.card α) (hr : r = Fintype.card α)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ (σ : ℂ) (x : Matrix (Fin ℓ × α) (α × Fin r) ℂ),
      (σ = 1 ∨ σ = -1) ∧ x.IsUnitaryBetween ∧
      staircaseMiddle (A := Fin ℓ) (E := Fin r) v * (u ⊗ₖ u) =
        σ • (x ⊗ₖ xᴴ) * (staircaseMiddle (A := α) (E := α) v)ᴴ := by
  classical
  let T := sourceFactors W hW.ρ hW.ρ_posDef
  have hrW : r[W] = Fintype.card (Fin 2 → α) := by
    rw [S.sourceRanks_eq.1, hr]; simp [pow_two]
  have hlW : ℓ[W] = Fintype.card (Fin 2 → α) := by
    rw [S.sourceRanks_eq.2, hℓ]; simp [pow_two]
  obtain ⟨σ, z, hσ, hcert⟩ :=
    hW.exists_supplied_source_adjoint_certificate (S.isMPUSimple hW) T hrW hlW hTR
  let eL : Fin ℓ × α ≃ (Fin 2 → α) :=
    ((finCongr hℓ).trans (Fintype.equivFin α).symm).prodCongr (Equiv.refl α) |>.trans
      (finTwoArrowEquiv α).symm
  let eR : α × Fin r ≃ (Fin 2 → α) :=
    (Equiv.refl α).prodCongr ((finCongr hr).trans (Fintype.equivFin α).symm) |>.trans
      (finTwoArrowEquiv α).symm
  let L : Fin ℓ[W] ≃ (Fin 2 → α) :=
    (finCongr S.sourceRanks_eq.2).trans <| finProdFinEquiv.symm.trans <|
      ((Equiv.refl _).prodCongr (Fintype.equivFin α).symm).trans eL
  let R : Fin r[W] ≃ (Fin 2 → α) :=
    (finCongr S.sourceRanks_eq.1).trans <| finProdFinEquiv.symm.trans <|
      ((Fintype.equivFin α).symm.prodCongr (Equiv.refl _)).trans eR
  let e : Fin (Fintype.card (Fin 2 → α)) ≃ (Fin 2 → α) :=
    (finCongr (by simp [pow_two])).trans <| finProdFinEquiv.symm.trans <|
      ((Fintype.equivFin α).symm.prodCongr (Fintype.equivFin α).symm).trans
        (finTwoArrowEquiv α).symm
  have hL : (finCongr hlW).trans e = L := by
    subst hℓ
    ext k
    simp [L, e, eL, finProdFinEquiv_symm_apply]
  have hR : (finCongr hrW).trans e = R := by
    subst hr
    ext k
    simp [R, e, eR, finProdFinEquiv_symm_apply]
  let z' : Matrix.unitaryGroup (Fin 2 → α) ℂ :=
    ⟨Matrix.reindex e e (z : Matrix (Fin (Fintype.card (Fin 2 → α)))
        (Fin (Fintype.card (Fin 2 → α))) ℂ),
      Matrix.reindex_mem_unitaryGroup e _ z.property⟩
  have hcert' : Matrix.reindex (Equiv.prodCongr L R) (Equiv.refl _) (SourceFactors.sourceU W T) =
      σ • ((z' : Matrix (Fin 2 → α) (Fin 2 → α) ℂ) ⊗ₖ
          (z' : Matrix (Fin 2 → α) (Fin 2 → α) ℂ)ᴴ) *
        (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr R L) (SourceFactors.sourceV W T))ᴴ := by
    let pe := Equiv.prodCongr e e
    have h := congrArg (Matrix.reindexLinearEquiv ℂ ℂ pe (Equiv.refl _)) hcert
    rw [Matrix.smul_mul, map_smul, ← Matrix.reindexLinearEquiv_mul ℂ ℂ pe pe (Equiv.refl _)] at h
    have h1 : Matrix.reindexLinearEquiv ℂ ℂ pe (Equiv.refl _)
        (Matrix.reindex (Equiv.prodCongr (finCongr hlW) (finCongr hrW)) (Equiv.refl _)
          (SourceFactors.sourceU W T)) =
        Matrix.reindex (Equiv.prodCongr L R) (Equiv.refl _) (SourceFactors.sourceU W T) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        pe, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm,
        Equiv.refl_apply]
      congr 1
      refine Prod.ext ?_ ?_
      · exact congrArg (fun f : Fin ℓ[W] ≃ (Fin 2 → α) ↦ f.symm i) hL
      · exact congrArg (fun f : Fin r[W] ≃ (Fin 2 → α) ↦ f.symm j) hR
    have h2 : Matrix.reindexLinearEquiv ℂ ℂ pe (Equiv.refl _)
        (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hrW) (finCongr hlW))
          (SourceFactors.sourceV W T))ᴴ =
        (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr R L) (SourceFactors.sourceV W T))ᴴ := by
      rw [Matrix.conjTranspose_reindex]
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.conjTranspose_apply, pe, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply]
      congr 2
      refine Prod.ext ?_ ?_
      · exact congrArg (fun f : Fin r[W] ≃ (Fin 2 → α) ↦ f.symm i) hR
      · exact congrArg (fun f : Fin ℓ[W] ≃ (Fin 2 → α) ↦ f.symm j) hL
    have hk : Matrix.reindexLinearEquiv ℂ ℂ pe pe
        ((z : Matrix (Fin (Fintype.card (Fin 2 → α))) (Fin (Fintype.card (Fin 2 → α))) ℂ) ⊗ₖ
          (z : Matrix (Fin (Fintype.card (Fin 2 → α))) (Fin (Fintype.card (Fin 2 → α))) ℂ)ᴴ) =
        (z' : Matrix (Fin 2 → α) (Fin 2 → α) ℂ) ⊗ₖ
          (z' : Matrix (Fin 2 → α) (Fin 2 → α) ℂ)ᴴ := by
      rw [Matrix.coe_reindexLinearEquiv]
      dsimp only [z', pe]
      rw [Matrix.conjTranspose_reindex]
      exact (Matrix.kroneckerMap_reindex (fun a b : ℂ ↦ a * b) e e e e
        (z : Matrix _ _ ℂ) (z : Matrix _ _ ℂ)ᴴ).symm
    rw [h1, h2, hk, ← Matrix.smul_mul] at h
    exact h
  let p := Equiv.prodCongr (finTwoArrowEquiv α).symm (finTwoArrowEquiv α).symm
  let A := staircaseMiddle (A := Fin ℓ) (E := Fin r) v * (u ⊗ₖ u)
  let B := staircaseMiddle (A := α) (E := α) v
  obtain ⟨X', Y', hu', hv'⟩ :=
    S.exists_fourSpin_selected_source_gate_gauges_of_square_ranks hW hℓ hr
  rw [hu', hv'] at hcert'
  obtain ⟨w, hw⟩ := adjoint_certificate_of_unitary_gate_transport
    (Matrix.reindex (Equiv.prodCongr eL eR) p A)
    (Matrix.reindex p (Equiv.prodCongr eR eL) B) X' Y' z' σ hcert'
  let x : Matrix (Fin ℓ × α) (α × Fin r) ℂ :=
    Matrix.reindex eL.symm eR.symm (w : Matrix (Fin 2 → α) (Fin 2 → α) ℂ)
  have hx : x.IsUnitaryBetween :=
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr w.property).reindex _ eL.symm eR.symm
  refine ⟨σ, x, hσ, hx, ?_⟩
  let qL := Equiv.prodCongr eL eR
  let qR := Equiv.prodCongr eR eL
  have h := congrArg (Matrix.reindexLinearEquiv ℂ ℂ qL.symm p.symm) hw
  rw [Matrix.smul_mul, map_smul, ← Matrix.reindexLinearEquiv_mul ℂ ℂ qL.symm qR.symm p.symm] at h
  have hA' : Matrix.reindexLinearEquiv ℂ ℂ qL.symm p.symm (Matrix.reindex qL p A) = A := by
    change (Matrix.reindexLinearEquiv ℂ ℂ qL p).symm (Matrix.reindexLinearEquiv ℂ ℂ qL p A) = A
    exact (Matrix.reindexLinearEquiv ℂ ℂ qL p).symm_apply_apply A
  have hB' : Matrix.reindexLinearEquiv ℂ ℂ qR.symm p.symm (Matrix.reindex p qR B)ᴴ = Bᴴ := by
    rw [Matrix.conjTranspose_reindex]
    change (Matrix.reindexLinearEquiv ℂ ℂ qR p).symm (Matrix.reindexLinearEquiv ℂ ℂ qR p Bᴴ) = Bᴴ
    exact (Matrix.reindexLinearEquiv ℂ ℂ qR p).symm_apply_apply Bᴴ
  have hkx : Matrix.reindexLinearEquiv ℂ ℂ qL.symm qR.symm
      ((w : Matrix (Fin 2 → α) (Fin 2 → α) ℂ) ⊗ₖ
        (w : Matrix (Fin 2 → α) (Fin 2 → α) ℂ)ᴴ) = x ⊗ₖ xᴴ := by
    rw [Matrix.coe_reindexLinearEquiv]
    dsimp only [x, qL, qR]
    rw [Equiv.prodCongr_symm, Equiv.prodCongr_symm, Matrix.conjTranspose_reindex]
    exact (Matrix.kroneckerMap_reindex (fun a b : ℂ ↦ a * b)
      eL.symm eR.symm eR.symm eL.symm (w : Matrix _ _ ℂ) (w : Matrix _ _ ℂ)ᴴ).symm
  rw [hA', hB', hkx, ← Matrix.smul_mul] at h
  exact h

/-- Even-family time reversal gives the literal four-spin certificate for
any supplied square standard form in an explicitly canonical ambient
tensor. No normalized supplied half factors or comparison gauges are
hypotheses. Source: CPSV17, `PropChiral` and `UUdaggertrick`, lines 1201–1252. -/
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
    S.exists_timeReversal_certificate_of_card_ranks hW (by simp) (by simp) hTR
  exact ⟨σ, ⟨x, (Matrix.isUnitaryBetween_iff_mem_unitaryGroup x).mp hx⟩, hσ, hlocal⟩

/-- The intermediate dimensions and the literal four-spin time-reversal
certificate are derived for any supplied standard form in an explicitly
canonical ambient tensor. The gates are relabelled only along the derived
rank equalities. Source: CPSV17, `PropChiral`, `UUdaggertrick` and
`eq:block-twosites`, lines 1201–1252. -/
theorem exists_timeReversal_certificate
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) :
    ∃ (hr : r = d) (hl : ℓ = d) (σ : ℂ)
      (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
        (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
      (σ = 1 ∨ σ = -1) ∧
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
          (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᴴ := by
  obtain ⟨hr, hl⟩ := S.intermediateRanks_eq_phys_of_even_mpo_eq_adjoint hW hTR
  simp only [Fintype.card_fin] at hr hl
  have S₀ := S.reindexRanks (finCongr hl) (finCongr hr)
  obtain ⟨σ, x, hσ, hlocal⟩ :=
    S₀.exists_timeReversal_certificate_of_square_ranks hW hTR
  exact ⟨hr, hl, σ, x, hσ, hlocal⟩

/-- A supplied square standard form's literal four-spin sign equation
implies adjoint symmetry on every positive even standard-form ring. No
canonical form of the ambient tensor is needed: the doubled standard form
of the two-site block carries the local certificate
(`TwoSiteStandardFormData.mpo_blockOp_two_eq_conjTranspose_of_local_sign`).
Source: CPSV17, `PropChiral`, `UUdaggertrick` and `eq:dagger-sym-cond`,
lines 1214–1236. -/
theorem mpo_even_eq_adjoint_of_timeReversal_certificate
    {d D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
      σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
        (staircaseMiddle (A := Fin d) (E := Fin d) v)ᴴ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) : mpo W N = (mpo W N)ᴴ := by
  classical
  let eL : (Fin d × Fin d) ≃ Fin (d * Fintype.card (Fin d)) :=
    (Equiv.prodCongr (Equiv.refl (Fin d)) (Fintype.equivFin (Fin d))).trans finProdFinEquiv
  let eR : (Fin d × Fin d) ≃ Fin (Fintype.card (Fin d) * d) :=
    (Equiv.prodCongr (Fintype.equivFin (Fin d)) (Equiv.refl (Fin d))).trans finProdFinEquiv
  let rL : Fin (d * Fintype.card (Fin d)) ≃ Fin (d * d) := eL.symm.trans finProdFinEquiv
  let rR : Fin (Fintype.card (Fin d) * d) ≃ Fin (d * d) := eR.symm.trans finProdFinEquiv
  let e : (Fin d × Fin d) ≃ Fin (d * d) := finProdFinEquiv
  let pL := Equiv.prodCongr e e
  let pR := Equiv.prodCongr (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
  let x' : Matrix.unitaryGroup (Fin (d * d)) ℂ :=
    ⟨Matrix.reindex e e x, Matrix.reindex_mem_unitaryGroup e _ x.property⟩
  have hraw : Matrix.reindex (Equiv.prodCongr rL rR) (Equiv.refl _) (doubledU u v) = σ •
      ((x' : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) ⊗ₖ
          (x' : Matrix (Fin (d * d)) (Fin (d * d)) ℂ)ᴴ) *
        (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr rR rL) (doubledV v))ᴴ := by
    have hdu : Matrix.reindex (Equiv.prodCongr rL rR) (Equiv.refl _) (doubledU u v) =
        Matrix.reindex pL pR (staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u)) := by
      rw [doubledU_eq_reindex_staircase]
      ext ⟨i, j⟩ ⟨k, l⟩
      simp [Matrix.reindex_apply, pL, pR, rL, rR, eL, eR, e]
    have hdv : Matrix.reindex (Equiv.refl _) (Equiv.prodCongr rR rL) (doubledV v) =
        Matrix.reindex pR pL (staircaseMiddle (A := Fin d) (E := Fin d) v) := by
      rw [doubledV_eq_reindex_staircase]
      ext ⟨i, j⟩ ⟨k, l⟩
      simp [Matrix.reindex_apply, pL, pR, rL, rR, eL, eR, e]
    rw [hdu, hdv]
    have h := congrArg (Matrix.reindexLinearEquiv ℂ ℂ pL pR) hlocal
    conv_rhs at h =>
      rw [Matrix.smul_mul, map_smul, ← Matrix.reindexLinearEquiv_mul ℂ ℂ pL pL pR]
    have hk : Matrix.reindexLinearEquiv ℂ ℂ pL pL
        ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) =
        (x' : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) ⊗ₖ
          (x' : Matrix (Fin (d * d)) (Fin (d * d)) ℂ)ᴴ := by
      rw [Matrix.coe_reindexLinearEquiv]
      dsimp only [x', pL]
      rw [Matrix.conjTranspose_reindex]
      exact (Matrix.kroneckerMap_reindex (fun a b : ℂ ↦ a * b) e e e e
        (x : Matrix _ _ ℂ) (x : Matrix _ _ ℂ)ᴴ).symm
    rw [hk, Matrix.coe_reindexLinearEquiv, ← Matrix.conjTranspose_reindex, ← Matrix.smul_mul] at h
    exact h
  rcases heven with ⟨m, rfl⟩
  have : NeZero m := ⟨by omega⟩
  exact mpo_even_eq_conjTranspose_of_blockOp_two
    ((S.doubled.reindexRanks rL rR).mpo_blockOp_two_eq_conjTranspose_of_local_sign σ hσ x' hraw m)

/-- The literal local criterion for ANY supplied standard form in an
explicit canonical ambient tensor, at exactly the even standard-form
lengths of the source. Intermediate rank equalities are conclusions in
the forward direction. Source: CPSV17, `PropChiral`, lines 1201–1252. -/
theorem even_timeReversal_iff_exists_certificate
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W) :
    (∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᴴ) ↔
      ∃ (hr : r = d) (hl : ℓ = d) (σ : ℂ)
        (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
          (Equiv.refl _) u
        let v₀ := Matrix.reindex (Equiv.refl _)
          (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
        (σ = 1 ∨ σ = -1) ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᴴ := by
  constructor
  · exact S.exists_timeReversal_certificate hW
  · rintro ⟨hr, hl, σ, x, hσ, hlocal⟩ N hN heven
    have S₀ := S.reindexRanks (finCongr hl) (finCongr hr)
    exact S₀.mpo_even_eq_adjoint_of_timeReversal_certificate σ hσ x hlocal N hN heven

end TwoSiteStandardFormData

/-- **Gate-level local certificate for time reversal.** For square unitary gates `u, v`, the
four-spin sign equation `v₂₃ u₁₂ u₃₄ = σ (x ⊗ x†) v₂₃†` implies that the tensor in standard form
built from `u, v` generates self-adjoint operators on every ring of an even number of
standard-form sites.

The equation is the four-spin one, on two standard-form sites. The analogous equation on one
site, `u = σ (x ⊗ x†) v†`, does not suffice: `u = a ⊗ a†`, `v = 1` with `a = diag(1, i)`
satisfies it, but the operator `a ⊗ a† ⊗ ⋯ ⊗ a ⊗ a†` is not self-adjoint. The two-site block of
the tensor in standard form is the tensor of the doubled gates, whose operators are invariant
under the translation by one standard-form site; the gates themselves have no such symmetry.

Source: CPSV17, `PropChiral`, `UUdaggertrick` and `eq:dagger-sym-cond`, lines 1214–1236. -/
theorem mpo_standardFormTensorOfGates_even_eq_adjoint_of_timeReversal_certificate
    {d : ℕ} [NeZero d] {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
      σ • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᴴ) *
        (staircaseMiddle (A := Fin d) (E := Fin d) v)ᴴ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) :
    mpo (standardFormTensorOfGates u v) N = (mpo (standardFormTensorOfGates u v) N)ᴴ :=
  (standardFormTensorOfGatesData u v hu hv).mpo_even_eq_adjoint_of_timeReversal_certificate
    σ hσ x hlocal N hN heven

end MPOTensor
