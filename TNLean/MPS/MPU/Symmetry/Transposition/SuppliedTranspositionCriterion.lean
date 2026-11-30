/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.StandardForm.SuppliedFourSpinSourceComparison
import TNLean.MPS.MPU.Symmetry.Transposition.TranspositionLocalSufficiency
import TNLean.MPS.MPU.StandardForm.StandardFormFromGates

/-!
# Transposition for arbitrary supplied standard forms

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
`MPOTensor.IsMPUCanonicalFormII.standardForm_even_transposition_iff`; see
`docs/paper-gaps/mpu_standard_form_canonical_convention.tex`. The finite-chain
hypothesis concerns even standard-form lengths; see
`docs/paper-gaps/mpu_standard_form_parity_gap.tex`.

Source: arXiv:1703.09188, `prop:local-char-transposition`, `eq:block-twosites` and
`UUtransposetrick`, lines 1258–1288.
-/

open scoped Matrix Kronecker BigOperators

namespace MPOTensor

private theorem transpose_certificate_of_unitary_gate_transport
    {ι P : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (ι × ι) P ℂ) (B : Matrix P (ι × ι) ℂ)
    (X Y z : Matrix.unitaryGroup ι ℂ) (c : ℂ)
    (h : ((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) * A =
      c • ((z : Matrix ι ι ℂ) ⊗ₖ (z : Matrix ι ι ℂ)ᵀ) *
        (B * ((Y : Matrix ι ι ℂ)ᴴ ⊗ₖ (X : Matrix ι ι ℂ)ᴴ))ᵀ) :
    ∃ w : Matrix.unitaryGroup ι ℂ,
      A = c • ((w : Matrix ι ι ℂ) ⊗ₖ (w : Matrix ι ι ℂ)ᵀ) * Bᵀ := by
  let Ybar : Matrix.unitaryGroup ι ℂ :=
    ⟨(Y : Matrix ι ι ℂ).map (starRingEnd ℂ),
      (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
        ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr Y.property).map_star⟩
  let w := star X * z * Ybar
  have hXY := (Matrix.isUnitaryBetween_coe_unitaryGroup X).kronecker _ _
    (Matrix.isUnitaryBetween_coe_unitaryGroup Y)
  have hcancel : ((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
      ((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) = 1 := by
    rw [← Matrix.conjTranspose_kronecker]
    exact hXY.1
  have hbar : (Y : Matrix ι ι ℂ)ᴴᵀ = (Ybar : Matrix ι ι ℂ) := rfl
  have hbarT : (Ybar : Matrix ι ι ℂ)ᵀ = (Y : Matrix ι ι ℂ)ᴴ := rfl
  have hw : ((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
      ((z : Matrix ι ι ℂ) ⊗ₖ (z : Matrix ι ι ℂ)ᵀ) *
      ((Y : Matrix ι ι ℂ)ᴴᵀ ⊗ₖ (X : Matrix ι ι ℂ)ᴴᵀ) =
      (w : Matrix ι ι ℂ) ⊗ₖ (w : Matrix ι ι ℂ)ᵀ := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hbar]
    simp only [w, Submonoid.coe_mul, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.transpose_mul, hbarT, Matrix.mul_assoc]
  refine ⟨w, ?_⟩
  calc
    A = ((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
        (((X : Matrix ι ι ℂ) ⊗ₖ (Y : Matrix ι ι ℂ)) * A) := by
      rw [← Matrix.mul_assoc, hcancel, Matrix.one_mul]
    _ = ((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
        (c • ((z : Matrix ι ι ℂ) ⊗ₖ (z : Matrix ι ι ℂ)ᵀ) *
          (B * ((Y : Matrix ι ι ℂ)ᴴ ⊗ₖ (X : Matrix ι ι ℂ)ᴴ))ᵀ) := by rw [h]
    _ = c • (((X : Matrix ι ι ℂ)ᴴ ⊗ₖ (Y : Matrix ι ι ℂ)ᴴ) *
        ((z : Matrix ι ι ℂ) ⊗ₖ (z : Matrix ι ι ℂ)ᵀ) *
        ((Y : Matrix ι ι ℂ)ᴴᵀ ⊗ₖ (X : Matrix ι ι ℂ)ᴴᵀ)) * Bᵀ := by
      simp only [Matrix.transpose_mul, ← Matrix.kroneckerMap_transpose,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = c • ((w : Matrix ι ι ℂ) ⊗ₖ (w : Matrix ι ι ℂ)ᵀ) * Bᵀ := by rw [hw]

namespace TwoSiteStandardFormData

/-- Even-family transposition symmetry forces square intermediate ranks
for any supplied standard form in an explicit canonical ambient tensor.
Source: CPSV17, `prop:local-char-transposition`, lines 1258–1288. -/
theorem intermediateRanks_eq_phys_of_even_mpo_eq_transpose
    {α : Type*} [Fintype α] [DecidableEq α] {D ℓ r : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᵀ) :
    r = Fintype.card α ∧ ℓ = Fintype.card α := by
  obtain ⟨hr, hl⟩ := hW.sourceRanks_eq_phys_of_even_mpo_eq_transpose (S.isMPUSimple hW) hTR
  have hcard_pos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr S.phys_nonempty
  have hsq : Fintype.card (Fin 2 → α) = Fintype.card α * Fintype.card α := by
    simp [pow_two]
  rw [hsq] at hr hl
  constructor
  · apply mul_left_cancel₀ hcard_pos.ne'
    exact S.sourceRanks_eq.1.symm.trans hr
  · apply mul_right_cancel₀ hcard_pos.ne'
    exact S.sourceRanks_eq.2.symm.trans hl

/-- Even-family transposition gives the literal four-spin certificate for
any supplied square standard form in an explicitly canonical ambient
tensor. No normalized supplied half factors or comparison gauges are
hypotheses. Source: CPSV17, `prop:local-char-transposition` and
`UUtransposetrick`, lines 1258–1288. -/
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
  classical
  let T := sourceFactors W hW.ρ hW.ρ_posDef
  obtain ⟨hrW, hlW, c, z, hc, hcert⟩ :=
    hW.exists_source_transposition_phase_certificate (S.isMPUSimple hW) T hTR
  have hd : d = Fintype.card (Fin d) := by simp
  let eL : Fin d × Fin d ≃ (Fin 2 → Fin d) :=
    ((finCongr hd).trans (Fintype.equivFin (Fin d)).symm).prodCongr (Equiv.refl (Fin d)) |>.trans
      (finTwoArrowEquiv (Fin d)).symm
  let eR : Fin d × Fin d ≃ (Fin 2 → Fin d) :=
    (Equiv.refl (Fin d)).prodCongr ((finCongr hd).trans (Fintype.equivFin (Fin d)).symm) |>.trans
      (finTwoArrowEquiv (Fin d)).symm
  let L : Fin ℓ[W] ≃ (Fin 2 → Fin d) :=
    (finCongr S.sourceRanks_eq.2).trans <| finProdFinEquiv.symm.trans <|
      ((Equiv.refl _).prodCongr (Fintype.equivFin (Fin d)).symm).trans eL
  let R : Fin r[W] ≃ (Fin 2 → Fin d) :=
    (finCongr S.sourceRanks_eq.1).trans <| finProdFinEquiv.symm.trans <|
      ((Fintype.equivFin (Fin d)).symm.prodCongr (Equiv.refl _)).trans eR
  let e : Fin (Fintype.card (Fin 2 → Fin d)) ≃ (Fin 2 → Fin d) :=
    (finCongr (by simp [pow_two])).trans <| finProdFinEquiv.symm.trans <|
      ((Fintype.equivFin (Fin d)).symm.prodCongr (Fintype.equivFin (Fin d)).symm).trans
        (finTwoArrowEquiv (Fin d)).symm
  have hL : (finCongr hlW).trans e = L := by
    apply Equiv.ext
    intro k
    funext j
    fin_cases j
    · simp only [Equiv.trans_apply, finCongr_apply, L, e, eL, finProdFinEquiv_symm_apply,
        Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, finTwoArrowEquiv_symm_apply,
        Fin.zero_eta, Matrix.cons_val_zero]
      exact congrArg (Fintype.equivFin (Fin d)).symm (Fin.ext (by simp [Fin.divNat]))
    · simp only [Equiv.trans_apply, finCongr_apply, L, e, eL, finProdFinEquiv_symm_apply,
        Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, finTwoArrowEquiv_symm_apply,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact congrArg (Fintype.equivFin (Fin d)).symm (Fin.ext (by simp [Fin.modNat]))
  have hR : (finCongr hrW).trans e = R := by
    apply Equiv.ext
    intro k
    funext j
    fin_cases j
    · simp only [Equiv.trans_apply, finCongr_apply, R, e, eR, finProdFinEquiv_symm_apply,
        Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, finTwoArrowEquiv_symm_apply,
        Fin.zero_eta, Matrix.cons_val_zero]
      exact congrArg (Fintype.equivFin (Fin d)).symm (Fin.ext (by simp [Fin.divNat]))
    · simp only [Equiv.trans_apply, finCongr_apply, R, e, eR, finProdFinEquiv_symm_apply,
        Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, finTwoArrowEquiv_symm_apply,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact congrArg (Fintype.equivFin (Fin d)).symm (Fin.ext (by simp [Fin.modNat]))
  let z' : Matrix.unitaryGroup (Fin 2 → Fin d) ℂ :=
    ⟨Matrix.reindex e e (z : Matrix _ _ ℂ), Matrix.reindex_mem_unitaryGroup e _ z.property⟩
  have hcert' : Matrix.reindex (Equiv.prodCongr L R) (Equiv.refl _) (SourceFactors.sourceU W T) =
      c • ((z' : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) ⊗ₖ
          (z' : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)ᵀ) *
        (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr R L) (SourceFactors.sourceV W T))ᵀ := by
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
      · exact congrArg (fun f : Fin ℓ[W] ≃ (Fin 2 → Fin d) ↦ f.symm i) hL
      · exact congrArg (fun f : Fin r[W] ≃ (Fin 2 → Fin d) ↦ f.symm j) hR
    have h2 : Matrix.reindexLinearEquiv ℂ ℂ pe (Equiv.refl _)
        (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr (finCongr hrW) (finCongr hlW))
          (SourceFactors.sourceV W T))ᵀ =
        (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr R L) (SourceFactors.sourceV W T))ᵀ := by
      rw [Matrix.transpose_reindex]
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.transpose_apply, pe, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_symm, Equiv.refl_apply]
      congr 1
      refine Prod.ext ?_ ?_
      · exact congrArg (fun f : Fin r[W] ≃ (Fin 2 → Fin d) ↦ f.symm i) hR
      · exact congrArg (fun f : Fin ℓ[W] ≃ (Fin 2 → Fin d) ↦ f.symm j) hL
    have hk : Matrix.reindexLinearEquiv ℂ ℂ pe pe
        ((z : Matrix _ _ ℂ) ⊗ₖ (z : Matrix _ _ ℂ)ᵀ) =
        (z' : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) ⊗ₖ
          (z' : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)ᵀ := by
      rw [Matrix.coe_reindexLinearEquiv]
      dsimp only [z', pe]
      rw [Matrix.transpose_reindex]
      exact (Matrix.kroneckerMap_reindex (fun a b : ℂ ↦ a * b) e e e e
        (z : Matrix _ _ ℂ) (z : Matrix _ _ ℂ)ᵀ).symm
    rw [h1, h2, hk, ← Matrix.smul_mul] at h
    exact h
  let p := Equiv.prodCongr (finTwoArrowEquiv (Fin d)).symm (finTwoArrowEquiv (Fin d)).symm
  let A := staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u)
  let B := staircaseMiddle (A := Fin d) (E := Fin d) v
  obtain ⟨X', Y', hu', hv'⟩ :=
    S.exists_fourSpin_selected_source_gate_gauges_of_square_ranks hW hd hd
  rw [hu', hv'] at hcert'
  obtain ⟨w, hw⟩ := transpose_certificate_of_unitary_gate_transport
    (Matrix.reindex (Equiv.prodCongr eL eR) p A)
    (Matrix.reindex p (Equiv.prodCongr eR eL) B) X' Y' z' c hcert'
  let xM : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.reindex eL.symm eR.symm (w : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)
  let x : Matrix.unitaryGroup (Fin d × Fin d) ℂ :=
    ⟨xM, (Matrix.isUnitaryBetween_iff_mem_unitaryGroup xM).mp
      (((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr w.property).reindex _
        eL.symm eR.symm)⟩
  refine ⟨c, x, hc, ?_⟩
  let qL := Equiv.prodCongr eL eR
  let qR := Equiv.prodCongr eR eL
  have h := congrArg (Matrix.reindexLinearEquiv ℂ ℂ qL.symm p.symm) hw
  rw [Matrix.smul_mul, map_smul, ← Matrix.reindexLinearEquiv_mul ℂ ℂ qL.symm qR.symm p.symm] at h
  have hA' : Matrix.reindexLinearEquiv ℂ ℂ qL.symm p.symm (Matrix.reindex qL p A) = A := by
    change (Matrix.reindexLinearEquiv ℂ ℂ qL p).symm (Matrix.reindexLinearEquiv ℂ ℂ qL p A) = A
    exact (Matrix.reindexLinearEquiv ℂ ℂ qL p).symm_apply_apply A
  have hB' : Matrix.reindexLinearEquiv ℂ ℂ qR.symm p.symm (Matrix.reindex p qR B)ᵀ = Bᵀ := by
    rw [Matrix.transpose_reindex]
    change (Matrix.reindexLinearEquiv ℂ ℂ qR p).symm (Matrix.reindexLinearEquiv ℂ ℂ qR p Bᵀ) = Bᵀ
    exact (Matrix.reindexLinearEquiv ℂ ℂ qR p).symm_apply_apply Bᵀ
  have hkx : Matrix.reindexLinearEquiv ℂ ℂ qL.symm qR.symm
      ((w : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ) ⊗ₖ
        (w : Matrix (Fin 2 → Fin d) (Fin 2 → Fin d) ℂ)ᵀ) =
      (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
        (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ := by
    rw [Matrix.coe_reindexLinearEquiv]
    dsimp only [x, xM, qL, qR]
    rw [Equiv.prodCongr_symm, Equiv.prodCongr_symm, Matrix.transpose_reindex]
    exact (Matrix.kroneckerMap_reindex (fun a b : ℂ ↦ a * b)
      eL.symm eR.symm eR.symm eL.symm (w : Matrix _ _ ℂ) (w : Matrix _ _ ℂ)ᵀ).symm
  rw [hA', hB', hkx, ← Matrix.smul_mul] at h
  exact h

/-- The intermediate dimensions and the literal four-spin transposition
certificate are derived for any supplied standard form in an explicitly
canonical ambient tensor. The gates are relabelled only along the derived
rank equalities. Source: CPSV17, `prop:local-char-transposition`, `UUtransposetrick` and
`eq:block-twosites`, lines 1258–1288. -/
theorem exists_transposition_certificate
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᵀ) :
    ∃ (hr : r = d) (hl : ℓ = d) (c : ℂ)
      (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
        (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
      ‖c‖ = 1 ∧
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
          (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᵀ := by
  obtain ⟨hr, hl⟩ := S.intermediateRanks_eq_phys_of_even_mpo_eq_transpose hW hTR
  simp only [Fintype.card_fin] at hr hl
  have S₀ := S.reindexRanks (finCongr hl) (finCongr hr)
  obtain ⟨c, x, hc, hlocal⟩ :=
    S₀.exists_transposition_certificate_of_square_ranks hW hTR
  exact ⟨hr, hl, c, x, hc, hlocal⟩

/-- A supplied square standard form's literal four-spin phase equation
implies transpose symmetry on every positive even standard-form ring. No
canonical form of the ambient tensor is needed: the doubled standard form
of the two-site block carries the local certificate
(`TwoSiteStandardFormData.mpo_blockOp_two_eq_transpose_of_local_phase`).
Source: CPSV17, `prop:local-char-transposition`, `UUtransposetrick`,
lines 1266–1288. -/
theorem mpo_even_eq_transpose_of_transposition_certificate
    {d D : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (S : TwoSiteStandardFormData W u v)
    (c : ℂ) (hc : ‖c‖ = 1)
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
      c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
        (staircaseMiddle (A := Fin d) (E := Fin d) v)ᵀ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) : mpo W N = (mpo W N)ᵀ := by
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
  have hraw : Matrix.reindex (Equiv.prodCongr rL rR) (Equiv.refl _) (doubledU u v) = c •
      ((x' : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) ⊗ₖ
          (x' : Matrix (Fin (d * d)) (Fin (d * d)) ℂ)ᵀ) *
        (Matrix.reindex (Equiv.refl _) (Equiv.prodCongr rR rL) (doubledV v))ᵀ := by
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
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) =
        (x' : Matrix (Fin (d * d)) (Fin (d * d)) ℂ) ⊗ₖ
          (x' : Matrix (Fin (d * d)) (Fin (d * d)) ℂ)ᵀ := by
      rw [Matrix.coe_reindexLinearEquiv]
      dsimp only [x', pL]
      rw [Matrix.transpose_reindex]
      exact (Matrix.kroneckerMap_reindex (fun a b : ℂ ↦ a * b) e e e e
        (x : Matrix _ _ ℂ) (x : Matrix _ _ ℂ)ᵀ).symm
    rw [hk, Matrix.coe_reindexLinearEquiv, ← Matrix.transpose_reindex, ← Matrix.smul_mul] at h
    exact h
  rcases heven with ⟨m, rfl⟩
  have : NeZero m := ⟨by omega⟩
  exact mpo_even_eq_transpose_of_blockOp_two
    ((S.doubled.reindexRanks rL rR).mpo_blockOp_two_eq_transpose_of_local_phase c hc x' hraw m)

/-- The literal local criterion for ANY supplied standard form in an
explicit canonical ambient tensor, at exactly the even standard-form
lengths of the source. Intermediate rank equalities are conclusions in
the forward direction. Source: CPSV17, `prop:local-char-transposition`, lines 1258–1288. -/
theorem even_transposition_iff_exists_certificate
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W) :
    (∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᵀ) ↔
      ∃ (hr : r = d) (hl : ℓ = d) (c : ℂ)
        (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
        let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
          (Equiv.refl _) u
        let v₀ := Matrix.reindex (Equiv.refl _)
          (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
        ‖c‖ = 1 ∧
        staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
          c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᵀ := by
  constructor
  · exact S.exists_transposition_certificate hW
  · rintro ⟨hr, hl, c, x, hc, hlocal⟩ N hN heven
    have S₀ := S.reindexRanks (finCongr hl) (finCongr hr)
    exact S₀.mpo_even_eq_transpose_of_transposition_certificate c hc x hlocal N hN heven

/-- The literal exponential-phase certificate of the source for any
supplied standard form in the explicit canonical ambient scope. Its
argument is chosen pointwise from the derived unit phase; no continuous
phase or factor selection is assumed. Source: CPSV17, `UUtransposetrick`
and the following phase-removal paragraph, lines 1270–1288. -/
theorem exists_transposition_exponential_certificate
    {d D ℓ r : ℕ} {W : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D)}
    {u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (S : TwoSiteStandardFormData W u v) (hW : IsMPUCanonicalFormII W)
    (hTR : ∀ N : ℕ, 1 < N → Even N → mpo W N = (mpo W N)ᵀ) :
    ∃ (hr : r = d) (hl : ℓ = d) (φ : ℝ)
      (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ),
      let u₀ := Matrix.reindex (Equiv.prodCongr (finCongr hl) (finCongr hr))
        (Equiv.refl _) u
      let v₀ := Matrix.reindex (Equiv.refl _)
        (Equiv.prodCongr (finCongr hr) (finCongr hl)) v
      staircaseMiddle (A := Fin d) (E := Fin d) v₀ * (u₀ ⊗ₖ u₀) =
        Complex.exp ((φ : ℂ) * Complex.I) •
          ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
              (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
            (staircaseMiddle (A := Fin d) (E := Fin d) v₀)ᵀ := by
  obtain ⟨hr, hl, c, x, hc, hlocal⟩ := S.exists_transposition_certificate hW hTR
  have hphase : Complex.exp ((Complex.arg c : ℂ) * Complex.I) = c :=
    congrArg (fun z : Circle => (z : ℂ))
      (Circle.exp_arg ⟨c, mem_sphere_zero_iff_norm.mpr hc⟩)
  exact ⟨hr, hl, Complex.arg c, x, by simpa only [hphase] using hlocal⟩

end TwoSiteStandardFormData

/-- **Gate-level local certificate for transposition.** For square unitary gates `u, v`, the
four-spin phase equation `v₂₃ u₁₂ u₃₄ = c (x ⊗ xᵀ) v₂₃ᵀ` with `|c| = 1` implies that the tensor
in standard form built from `u, v` generates transpose-invariant operators on every ring of an
even number of standard-form sites. As for time reversal, the equation is the four-spin one on
two standard-form sites. Source: CPSV17, `prop:local-char-transposition`, `UUtransposetrick`,
lines 1266–1288. -/
theorem mpo_standardFormTensorOfGates_even_eq_transpose_of_transposition_certificate
    {d : ℕ} [NeZero d] {u v : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hu : u.IsUnitaryBetween) (hv : v.IsUnitaryBetween)
    (c : ℂ) (hc : ‖c‖ = 1)
    (x : Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (hlocal : staircaseMiddle (A := Fin d) (E := Fin d) v * (u ⊗ₖ u) =
      c • ((x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) ⊗ₖ
          (x : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)ᵀ) *
        (staircaseMiddle (A := Fin d) (E := Fin d) v)ᵀ)
    (N : ℕ) (hN : 1 < N) (heven : Even N) :
    mpo (standardFormTensorOfGates u v) N = (mpo (standardFormTensorOfGates u v) N)ᵀ :=
  (standardFormTensorOfGatesData u v hu hv).mpo_even_eq_transpose_of_transposition_certificate
    c hc x hlocal N hN heven

end MPOTensor
