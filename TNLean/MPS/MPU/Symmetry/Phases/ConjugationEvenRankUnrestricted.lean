/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationDeterminantInvariant
import TNLean.MPS.MPU.Symmetry.Phases.ConjugationEvenRankCaseIISignFlip
import TNLean.MPS.MPU.Symmetry.Phases.PointwiseStandardFormPath

/-!
# Unrestricted even-rank strict conjugation classification

Combines the universal `SameMPOSet` reduction (`SameMPOSetReduction`), the Case I bond-`ℓ²` real
commutator sign-flip path (`ConjugationEvenRankCaseISignFlip`), and the Case II bond-16 `σ_y`-basis
real commutator sign-flip path (`ConjugationEvenRankCaseIISignFlip`) to resolve the unrestricted
even-rank strict conjugation equivalence problem for MPUs (arXiv:1703.09188,
`prop:conjsym-strict-equiv` lines 1480--1546, `lem:equivalent-symmetry` lines 1369--1379,
`ex:all-phases-under-conjugation` lines 1845--1876, `prop:eqiv-U1-U2-conjugate` lines 2158--2200).
Even-rank strict conjugation equivalence collapses to **4** phases labelled by `(case, det(uv))`,
`Id` is strictly equivalent under conjugation to brickwork `CZ`, and the printed separate-
determinant obstruction, unblocked conjugation path criterion, and `d = 4k + 2` swap separation all
fail for unrestricted paths. See `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`.
-/

open scoped Matrix Kronecker BigOperators

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor

section ClassificationAndRefutations

variable {α : Type*} [Fintype α] [DecidableEq α] {d D₁ D₂ ℓ r : ℕ}

private theorem det_sourceSkewForm_eq_one {n : ℕ} (hn : Even n) :
    (Matrix.sourceSkewForm hn).det = 1 := by
  rw [Matrix.sourceSkewForm, Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one,
    one_pow, one_mul,
    show Matrix.symplecticY.det = 1 by simp [Matrix.symplecticY, Matrix.det_fin_two], one_pow]

private theorem map_star_mul_gen {γ β δ : Type*} [Fintype β]
    (A : Matrix γ β ℂ) (B : Matrix β δ ℂ) (C : Matrix γ δ ℂ)
    (hC : ∀ i j, C i j = ∑ k, A i k * B k j) :
    C.map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  ext i j; simp [Matrix.mul_apply, hC, map_sum, map_mul]

private theorem det_submatrix_mul_id_right {γ β : Type*} [Fintype γ] [DecidableEq γ]
    (A : Matrix γ γ ℂ) (B : Matrix γ β ℂ) (C : Matrix γ β ℂ) (e : γ ≃ β)
    (hC : ∀ i j, C i j = ∑ k, A i k * B k j) :
    (C.submatrix id e).det = A.det * (B.submatrix id e).det := by
  rw [show C.submatrix id e = A * B.submatrix id e by ext i j; simp [Matrix.mul_apply, hC],
    Matrix.det_mul]

private theorem det_submatrix_mul_right_id {γ β : Type*} [Fintype γ] [DecidableEq γ] [Fintype β]
    [DecidableEq β] (A : Matrix γ β ℂ) (B : Matrix β β ℂ) (C : Matrix γ β ℂ) (f : γ ≃ β)
    (hC : ∀ i j, C i j = ∑ k, A i k * B k j) :
    (C.submatrix id f).det = (A.submatrix id f).det * B.det := by
  rw [show C.submatrix id f = A.submatrix id f * Matrix.reindex f.symm f.symm B by
      ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.reindex_apply, id_eq, hC]
      exact (Equiv.sum_comp f _).symm,
    Matrix.det_mul, Matrix.det_reindex_self]

private theorem reindexPhysical_refl {β : Type*} {D : ℕ} (W : MPTensor (β × β) (Fin D)) :
    reindexPhysical (Equiv.refl β) W = W := funext fun _ ↦ rfl

private theorem det_mul_swap_eq_det_mul {u : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v : Matrix (α × α) (Fin r × Fin ℓ) ℂ} (e : Fin ℓ × Fin r ≃ α × α) :
    ((u * v).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det =
      (u.submatrix id e).det *
        (v.submatrix id (e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r)))).det := by
  have hmul : (u * v).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r)) =
      u.submatrix id e * v.submatrix e (Equiv.prodComm (Fin ℓ) (Fin r)) := by
    ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
    exact (Equiv.sum_comp e _).symm
  have hv : v.submatrix e (Equiv.prodComm (Fin ℓ) (Fin r)) =
      Matrix.reindex e.symm e.symm
        (v.submatrix id (e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r)))) := by
    ext i j; simp [Matrix.reindex_apply]
  rw [hmul, Matrix.det_mul, hv, Matrix.det_reindex_self]

private theorem det_mul_swap_eq_of_same_mpo {D : ℕ}
    {W : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D)}
    {u₁ u₂ : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v₁ v₂ : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S₁ : TwoSiteStandardFormData W u₁ v₁) (S₂ : TwoSiteStandardFormData W u₂ v₂) :
    ((u₁ * v₁).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det =
      ((u₂ * v₂).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det := by
  have h := S₁.det_mpo_one_eq.symm.trans S₂.det_mpo_one_eq
  have hs : (Equiv.Perm.sign (Equiv.prodComm α α) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.prodComm α α)) with h' | h' <;> simp [h']
  exact mul_left_cancel₀ hs h

/-- The Kronecker product of two source skew forms is invariant under taking adjoints of both
factors. -/
private theorem conjTranspose_sourceSkewForm_kronecker (hℓ : Even ℓ) (hr : Even r) :
    (Matrix.sourceSkewForm hr)ᴴ ⊗ₖ (Matrix.sourceSkewForm hℓ)ᴴ =
      Matrix.sourceSkewForm hr ⊗ₖ Matrix.sourceSkewForm hℓ := by
  have hH {n : ℕ} (hn : Even n) :
      (Matrix.sourceSkewForm hn)ᴴ = -Matrix.sourceSkewForm hn := by
    rw [Matrix.conjTranspose_eq_transpose_of_map_star_eq (Matrix.map_star_sourceSkewForm hn),
      Matrix.transpose_sourceSkewForm]
  rw [hH hr, hH hℓ]; ext i j; simp [Matrix.kroneckerMap_apply]

/-- **Unrestricted strict conjugation classification for even ranks.** Two conjugation-invariant
MPUs in canonical form with two-site standard forms of the same even ranks `ℓ, r` are strictly
equivalent under complex conjugation if and only if they lie in the same case of Proposition
`corconj` (both orthogonal or both symplectic) and have the same total determinant
`det(u₁ v₁) = det(u₂ v₂)`.

Unlike the printed Theorem `prop:conjsym-strict-equiv` (arXiv:1703.09188, lines 1480--1546), the
individual signs `det u` and `det v` are not preserved under unrestricted continuous conjugation-
invariant paths. See `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem strictlyEquivalentUnderSymmetry_conjugation_iff_same_case_and_det_mul_eq_of_even
    (hℓ : Even ℓ) (hr : Even r)
    {W₁ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → α) × (Fin 2 → α)) (Fin D₂)}
    (hcf₁ : MPTensor.IsMPUCanonicalForm W₁) (hcf₂ : MPTensor.IsMPUCanonicalForm W₂)
    (hc₁ : ∀ N : ℕ, 0 < N → mpo W₁ N = (mpo W₁ N).map (starRingEnd ℂ))
    (hc₂ : ∀ N : ℕ, 0 < N → mpo W₂ N = (mpo W₂ N).map (starRingEnd ℂ))
    {u₁ u₂ : Matrix (Fin ℓ × Fin r) (α × α) ℂ}
    {v₁ v₂ : Matrix (α × α) (Fin r × Fin ℓ) ℂ}
    (S₁ : TwoSiteStandardFormData W₁ u₁ v₁) (S₂ : TwoSiteStandardFormData W₂ u₂ v₂) :
    StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → α)) W₁ W₂ (Equiv.refl _) ↔
      ((IsConjugationCaseI u₁ v₁ ∧ IsConjugationCaseI u₂ v₂) ∨
        (IsConjugationCaseII u₁ v₁ ∧ IsConjugationCaseII u₂ v₂)) ∧
      ((u₁ * v₁).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det =
        ((u₂ * v₂).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det := by
  have : Nonempty α := S₁.phys_nonempty
  have : NeZero ℓ := ⟨S₁.left_pos.ne'⟩; have : NeZero r := ⟨S₁.right_pos.ne'⟩
  constructor
  · intro hS
    exact ⟨same_case_of_strictlyEquivalentUnderSymmetry_conjugation S₁ S₂ hc₁ hc₂ hS,
      hS.det_mul_eq_of_conjugation (Equiv.refl _) S₁ S₂⟩
  · rintro ⟨hcase, hdet⟩
    let e : Fin ℓ × Fin r ≃ α × α := Fintype.equivOfCardEq <| by
      simpa [Fintype.card_prod, Fintype.card_fin] using S₁.left_mul_right
    let f : α × α ≃ Fin r × Fin ℓ := e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r))
    have hpm_from_mul {a₁ a₂ b₁ b₂ : ℂ} (ha₁ : a₁ = 1 ∨ a₁ = -1) (ha₂ : a₂ = 1 ∨ a₂ = -1)
        (hmul : a₁ * b₁ = a₂ * b₂) :
        (a₁ = a₂ → b₁ = b₂) ∧ (a₁ ≠ a₂ → -a₁ = a₂ ∧ -b₁ = b₂) := by
      rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl
      · exact ⟨fun _ ↦ by simpa using hmul, fun h ↦ absurd rfl h⟩
      · exact ⟨fun h ↦ absurd h (by norm_num), fun _ ↦ ⟨rfl, by linear_combination -hmul⟩⟩
      · exact ⟨fun h ↦ absurd h (by norm_num), fun _ ↦ ⟨by norm_num, by linear_combination hmul⟩⟩
      · exact ⟨fun _ ↦ by linear_combination -hmul, fun h ↦ absurd rfl h⟩
    rcases hcase with ⟨⟨x₁, y₁, hx₁, hy₁, hx₁T, hy₁T, hcu₁, hcv₁⟩,
        ⟨x₂, y₂, hx₂, hy₂, hx₂T, hy₂T, hcu₂, hcv₂⟩⟩ |
      ⟨⟨x₁, y₁, hx₁, hy₁, hx₁T, hy₁T, hcu₁, hcv₁⟩,
        ⟨x₂, y₂, hx₂, hy₂, hx₂T, hy₂T, hcu₂, hcv₂⟩⟩
    · -- Case I: gauge both to real normal form, then flip signs if `det u₁' ≠ det u₂'`.
      obtain ⟨A₁, B₁, hA₁, hB₁, hu₁', hv₁'⟩ :=
        Matrix.exists_orthogonal_gauge_of_symmetric hx₁ hy₁ hx₁T hy₁T hcu₁ hcv₁
      obtain ⟨A₂, B₂, hA₂, hB₂, hu₂', hv₂'⟩ :=
        Matrix.exists_orthogonal_gauge_of_symmetric hx₂ hy₂ hx₂T hy₂T hcu₂ hcv₂
      let S₁' := S₁.ofGateGauges ⟨A₁, hA₁⟩ ⟨B₁, hB₁⟩
      let S₂' := S₂.ofGateGauges ⟨A₂, hA₂⟩ ⟨B₂, hB₂⟩
      have hv₁'' : (v₁ * (star B₁ ⊗ₖ star A₁)).map (starRingEnd ℂ) = v₁ * (star B₁ ⊗ₖ star A₁) := by
        simpa only [Matrix.star_eq_conjTranspose] using hv₁'
      have hv₂'' : (v₂ * (star B₂ ⊗ₖ star A₂)).map (starRingEnd ℂ) = v₂ * (star B₂ ⊗ₖ star A₂) := by
        simpa only [Matrix.star_eq_conjTranspose] using hv₂'
      have hdet' : (((A₁ ⊗ₖ B₁) * u₁).submatrix id e).det *
            ((v₁ * (star B₁ ⊗ₖ star A₁)).submatrix id f).det =
          (((A₂ ⊗ₖ B₂) * u₂).submatrix id e).det *
            ((v₂ * (star B₂ ⊗ₖ star A₂)).submatrix id f).det := by
        rw [← det_mul_swap_eq_det_mul e, ← det_mul_swap_eq_det_mul e,
          det_mul_swap_eq_of_same_mpo S₁' S₁, hdet, det_mul_swap_eq_of_same_mpo S₂ S₂']
      have hd1 : (((A₁ ⊗ₖ B₁) * u₁).submatrix id e).det = 1 ∨
          (((A₁ ⊗ₖ B₁) * u₁).submatrix id e).det = -1 :=
        Matrix.det_eq_one_or_neg_one_of_map_star_eq
          ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
            (S₁'.u_unitary.reindex _ (Equiv.refl _) e.symm))
          (by ext i j; exact congrFun (congrFun hu₁' i) (e j))
      have hd2 : (((A₂ ⊗ₖ B₂) * u₂).submatrix id e).det = 1 ∨
          (((A₂ ⊗ₖ B₂) * u₂).submatrix id e).det = -1 :=
        Matrix.det_eq_one_or_neg_one_of_map_star_eq
          ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mp
            (S₂'.u_unitary.reindex _ (Equiv.refl _) e.symm))
          (by ext i j; exact congrFun (congrFun hu₂' i) (e j))
      by_cases heq : (((A₁ ⊗ₖ B₁) * u₁).submatrix id e).det =
          (((A₂ ⊗ₖ B₂) * u₂).submatrix id e).det
      · simpa only [reindexPhysical_refl] using
          strictlyEquivalentUnderSymmetry_conjugation_reindexPhysical_of_det_eq_of_even
            (Equiv.refl _) ((reindexPhysical_refl W₁).symm ▸ hcf₁)
            ((reindexPhysical_refl W₂).symm ▸ hcf₂) S₁' S₂' hℓ hr
            (Or.inl ⟨hu₁', hv₁'', hu₂', hv₂''⟩) e heq ((hpm_from_mul hd1 hd2 hdet').1 heq)
      · obtain ⟨hnegU, hnegV⟩ := (hpm_from_mul hd1 hd2 hdet').2 heq
        obtain ⟨hDU, hDUr, hDUd, hDV, hDVr, hDVd⟩ := caseISignFlipDiag_props (ℓ := ℓ) (r := r)
        have hMu : (caseISignFlipDiagU * ((A₁ ⊗ₖ B₁) * u₁)).IsUnitaryBetween :=
          ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr hDU).mul _ _ S₁'.u_unitary
        have hMv : ((v₁ * (star B₁ ⊗ₖ star A₁)) * caseISignFlipDiagV).IsUnitaryBetween :=
          S₁'.v_unitary.mul _ _ ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr hDV)
        obtain ⟨Km, M, ⟨hMCF⟩, ⟨SM⟩, -⟩ :=
          exists_isMPUCanonicalFormII_twoSiteStandardFormData _ _ hMu hMv
        have h1 : StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → α))
            W₁ M (Equiv.refl _) :=
          caseISignFlip_strictlyEquivalent hr hcf₁ hMCF.isMPUCanonicalForm S₁' SM hu₁' hv₁''
        have h2 : StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → α))
            M W₂ (Equiv.refl _) := by
          have hM1r : (caseISignFlipDiagU * ((A₁ ⊗ₖ B₁) * u₁)).map (starRingEnd ℂ) =
              caseISignFlipDiagU * ((A₁ ⊗ₖ B₁) * u₁) :=
            (map_star_mul_gen caseISignFlipDiagU ((A₁ ⊗ₖ B₁) * u₁) _ fun _ _ ↦ rfl).trans
              (by rw [hDUr, hu₁']; rfl)
          have hM2r : ((v₁ * (star B₁ ⊗ₖ star A₁)) * caseISignFlipDiagV).map (starRingEnd ℂ) =
              (v₁ * (star B₁ ⊗ₖ star A₁)) * caseISignFlipDiagV :=
            (map_star_mul_gen (v₁ * (star B₁ ⊗ₖ star A₁)) caseISignFlipDiagV _ fun _ _ ↦ rfl).trans
              (by rw [hv₁'', hDVr]; rfl)
          have hM1d : ((caseISignFlipDiagU * ((A₁ ⊗ₖ B₁) * u₁)).submatrix id e).det =
              (((A₂ ⊗ₖ B₂) * u₂).submatrix id e).det :=
            (det_submatrix_mul_id_right caseISignFlipDiagU ((A₁ ⊗ₖ B₁) * u₁) _ e fun _ _ ↦
              rfl).trans (by rw [hDUd]; linear_combination hnegU)
          have hM2d : (((v₁ * (star B₁ ⊗ₖ star A₁)) * caseISignFlipDiagV).submatrix id f).det =
              ((v₂ * (star B₂ ⊗ₖ star A₂)).submatrix id f).det :=
            (det_submatrix_mul_right_id (v₁ * (star B₁ ⊗ₖ star A₁)) caseISignFlipDiagV _ f
              fun _ _ ↦ rfl).trans (by rw [hDVd]; linear_combination hnegV)
          simpa only [reindexPhysical_refl] using
            strictlyEquivalentUnderSymmetry_conjugation_reindexPhysical_of_det_eq_of_even
              (Equiv.refl _) ((reindexPhysical_refl M).symm ▸ hMCF.isMPUCanonicalForm)
              ((reindexPhysical_refl W₂).symm ▸ hcf₂) SM S₂' hℓ hr
              (Or.inl ⟨hM1r, hM2r, hu₂', hv₂''⟩) e hM1d hM2d
        exact h1.trans_refl (fun _ hN ↦ hN) h2
    · -- Case II: gauge both to symplectic normal form, then flip signs if `det u₁' ≠ det u₂'`.
      obtain ⟨_, _, A₁, B₁, hA₁, hB₁, hu₁', hv₁'⟩ :=
        Matrix.exists_symplectic_gauge_of_skew hx₁ hy₁ hx₁T hy₁T hcu₁ hcv₁
      obtain ⟨_, _, A₂, B₂, hA₂, hB₂, hu₂', hv₂'⟩ :=
        Matrix.exists_symplectic_gauge_of_skew hx₂ hy₂ hx₂T hy₂T hcu₂ hcv₂
      let S₁' := S₁.ofGateGauges ⟨A₁, hA₁⟩ ⟨B₁, hB₁⟩
      let S₂' := S₂.ofGateGauges ⟨A₂, hA₂⟩ ⟨B₂, hB₂⟩
      have hv₁'' : (v₁ * (star B₁ ⊗ₖ star A₁)).map (starRingEnd ℂ) =
          (v₁ * (star B₁ ⊗ₖ star A₁)) * (Matrix.sourceSkewForm hr ⊗ₖ Matrix.sourceSkewForm hℓ) := by
        simpa only [Matrix.star_eq_conjTranspose] using hv₁'
      have hv₂'' : (v₂ * (star B₂ ⊗ₖ star A₂)).map (starRingEnd ℂ) =
          (v₂ * (star B₂ ⊗ₖ star A₂)) * (Matrix.sourceSkewForm hr ⊗ₖ Matrix.sourceSkewForm hℓ) := by
        simpa only [Matrix.star_eq_conjTranspose] using hv₂'
      have hdet' : (((A₁ ⊗ₖ B₁) * u₁).submatrix id e).det *
            ((v₁ * (star B₁ ⊗ₖ star A₁)).submatrix id f).det =
          (((A₂ ⊗ₖ B₂) * u₂).submatrix id e).det *
            ((v₂ * (star B₂ ⊗ₖ star A₂)).submatrix id f).det := by
        rw [← det_mul_swap_eq_det_mul e, ← det_mul_swap_eq_det_mul e,
          det_mul_swap_eq_of_same_mpo S₁' S₁, hdet, det_mul_swap_eq_of_same_mpo S₂ S₂']
      have hd1 : (((A₁ ⊗ₖ B₁) * u₁).submatrix id e).det = 1 ∨
          (((A₁ ⊗ₖ B₁) * u₁).submatrix id e).det = -1 := by
        simpa [kronFactorDet, det_sourceSkewForm_eq_one] using
          (kronFactorDet_mul_det_eq_one_or_neg_one hℓ hr S₁'.u_unitary S₁'.v_unitary
            (Matrix.sourceSkewForm_mem_unitaryGroup hℓ) (Matrix.sourceSkewForm_mem_unitaryGroup hr)
            (Or.inr ⟨Matrix.transpose_sourceSkewForm hℓ, Matrix.transpose_sourceSkewForm hr⟩)
            hu₁' (by rw [conjTranspose_sourceSkewForm_kronecker hℓ hr]; exact hv₁'')
            e f).1
      have hd2 : (((A₂ ⊗ₖ B₂) * u₂).submatrix id e).det = 1 ∨
          (((A₂ ⊗ₖ B₂) * u₂).submatrix id e).det = -1 := by
        simpa [kronFactorDet, det_sourceSkewForm_eq_one] using
          (kronFactorDet_mul_det_eq_one_or_neg_one hℓ hr S₂'.u_unitary S₂'.v_unitary
            (Matrix.sourceSkewForm_mem_unitaryGroup hℓ) (Matrix.sourceSkewForm_mem_unitaryGroup hr)
            (Or.inr ⟨Matrix.transpose_sourceSkewForm hℓ, Matrix.transpose_sourceSkewForm hr⟩)
            hu₂' (by rw [conjTranspose_sourceSkewForm_kronecker hℓ hr]; exact hv₂'')
            e f).1
      by_cases heq : (((A₁ ⊗ₖ B₁) * u₁).submatrix id e).det =
          (((A₂ ⊗ₖ B₂) * u₂).submatrix id e).det
      · simpa only [reindexPhysical_refl] using
          strictlyEquivalentUnderSymmetry_conjugation_reindexPhysical_of_det_eq_of_even
            (Equiv.refl _) ((reindexPhysical_refl W₁).symm ▸ hcf₁)
            ((reindexPhysical_refl W₂).symm ▸ hcf₂) S₁' S₂' hℓ hr
            (Or.inr ⟨hu₁', hv₁'', hu₂', hv₂''⟩) e heq ((hpm_from_mul hd1 hd2 hdet').1 heq)
      · obtain ⟨hnegU, hnegV⟩ := (hpm_from_mul hd1 hd2 hdet').2 heq
        obtain ⟨hSUu, hSUr, hSUd, -, -, -, hcommU⟩ := caseIISwapU_props hℓ hr
        obtain ⟨hSVu, hSVr, hSVd, -, -, -, hcommV⟩ := caseIISwapU_props hr hℓ
        obtain ⟨Km, M, ⟨hMCF⟩, ⟨SM⟩, -⟩ := exists_isMPUCanonicalFormII_twoSiteStandardFormData
          (caseIISwapU hℓ hr * ((A₁ ⊗ₖ B₁) * u₁))
          ((v₁ * (star B₁ ⊗ₖ star A₁)) * caseIISwapV hℓ hr)
          (hSUu.mul _ _ S₁'.u_unitary) (S₁'.v_unitary.mul _ _ hSVu)
        have h1 : StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → α))
            W₁ M (Equiv.refl _) :=
          caseIISignFlip_strictlyEquivalent hℓ hr hcf₁ hMCF.isMPUCanonicalForm S₁' SM hu₁' hv₁''
        have h2 : StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → α))
            M W₂ (Equiv.refl _) := by
          have hM1s : (caseIISwapU hℓ hr * ((A₁ ⊗ₖ B₁) * u₁)).map (starRingEnd ℂ) =
              (Matrix.sourceSkewForm hℓ ⊗ₖ Matrix.sourceSkewForm hr) *
                (caseIISwapU hℓ hr * ((A₁ ⊗ₖ B₁) * u₁)) :=
            (map_star_mul_gen (caseIISwapU hℓ hr) ((A₁ ⊗ₖ B₁) * u₁) _ fun _ _ ↦ rfl).trans
              (by rw [hSUr, hu₁', ← Matrix.mul_assoc, hcommU, Matrix.mul_assoc])
          have hM2s : ((v₁ * (star B₁ ⊗ₖ star A₁)) * caseIISwapV hℓ hr).map (starRingEnd ℂ) =
              ((v₁ * (star B₁ ⊗ₖ star A₁)) * caseIISwapV hℓ hr) *
                (Matrix.sourceSkewForm hr ⊗ₖ Matrix.sourceSkewForm hℓ) :=
            (map_star_mul_gen (v₁ * (star B₁ ⊗ₖ star A₁)) (caseIISwapV hℓ hr) _ fun _ _ ↦
              rfl).trans (by
                rw [hv₁'', show (caseIISwapV hℓ hr).map (starRingEnd ℂ) = caseIISwapV hℓ hr from
                  hSVr, Matrix.mul_assoc, ← show caseIISwapV hℓ hr * _ = _ * caseIISwapV hℓ hr from
                  hcommV]; simp only [Matrix.mul_assoc])
          have hM1d : ((caseIISwapU hℓ hr * ((A₁ ⊗ₖ B₁) * u₁)).submatrix id e).det =
              (((A₂ ⊗ₖ B₂) * u₂).submatrix id e).det :=
            (det_submatrix_mul_id_right (caseIISwapU hℓ hr) ((A₁ ⊗ₖ B₁) * u₁) _ e fun _ _ ↦
              rfl).trans (by rw [hSUd]; linear_combination hnegU)
          have hM2d : (((v₁ * (star B₁ ⊗ₖ star A₁)) * caseIISwapV hℓ hr).submatrix id f).det =
              ((v₂ * (star B₂ ⊗ₖ star A₂)).submatrix id f).det :=
            (det_submatrix_mul_right_id (v₁ * (star B₁ ⊗ₖ star A₁)) (caseIISwapV hℓ hr) _ f
              fun _ _ ↦ rfl).trans (by rw [caseIISwapV, hSVd]; linear_combination hnegV)
          simpa only [reindexPhysical_refl] using
            strictlyEquivalentUnderSymmetry_conjugation_reindexPhysical_of_det_eq_of_even
              (Equiv.refl _) ((reindexPhysical_refl M).symm ▸ hMCF.isMPUCanonicalForm)
              ((reindexPhysical_refl W₂).symm ▸ hcf₂) SM S₂' hℓ hr
              (Or.inr ⟨hM1s, hM2s, hu₂', hv₂''⟩) e hM1d hM2d
        exact h1.trans_refl (fun _ hN ↦ hN) h2

/-- The determinant of `u v` for a two-site standard form of a conjugation-invariant tensor is
`1` or `-1`. -/
private theorem det_mul_eq_one_or_neg_one_of_conjugation {E : ℕ}
    {X : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin E)}
    {uX : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {vX : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ} (SX : TwoSiteStandardFormData X uX vX)
    (hinvX : IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) X) :
    ((uX * vX).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det = 1 ∨
      ((uX * vX).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det = -1 := by
  have hmpo1 := SX.det_mpo_one_eq
  have h1r : (mpo X 1).map (starRingEnd ℂ) = mpo X 1 := hinvX Nat.one_pos
  have h1u : mpo X 1 ∈ Matrix.unitaryGroup _ ℂ := by
    rw [← Matrix.isUnitaryBetween_iff_mem_unitaryGroup]
    have hcirc := SX.mpo_eq_shifted_mul_unshifted (N := 1)
    have hu := (twoSiteShiftedLayer_isUnitaryBetween (N := 1) vX SX.v_unitary).mul _ _
      (twoSiteUnshiftedLayer_isUnitaryBetween (N := 1) uX SX.u_unitary)
    rw [← hcirc] at hu
    simpa [Matrix.reindex_apply] using hu.reindex _
      (twoSitePairConfigEquiv (Fin d) 1) (twoSitePairConfigEquiv (Fin d) 1)
  have hpm := Matrix.det_eq_one_or_neg_one_of_map_star_eq h1u h1r
  rw [hmpo1] at hpm
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.prodComm (Fin d) (Fin d))) with hs | hs <;>
    rcases hpm with h | h
  · left; simpa [hs] using h
  · right; simpa [hs] using h
  · right; simp only [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_mul, one_mul] at h; exact neg_eq_iff_eq_neg.mp h
  · left; simp only [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_mul, one_mul] at h; exact neg_inj.mp h

/-- Matching conjugation cases of two gate pairs from the family `(gU, gV)`, whose case is
recorded by the Boolean label, forces equal labels. -/
private theorem bool_eq_of_conjugationCase_match [NeZero ℓ] [NeZero r]
    {gU : Bool → Bool → Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ}
    {gV : Bool → Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ}
    (hgu : ∀ c s, (gU c s).IsUnitaryBetween)
    (hcase_g : ∀ c s, (c = false → IsConjugationCaseI (gU c s) (gV c)) ∧
      (c = true → IsConjugationCaseII (gU c s) (gV c)))
    {c₁ s₁ c₂ s₂ : Bool}
    (h : (IsConjugationCaseI (gU c₁ s₁) (gV c₁) ∧ IsConjugationCaseI (gU c₂ s₂) (gV c₂)) ∨
      (IsConjugationCaseII (gU c₁ s₁) (gV c₁) ∧ IsConjugationCaseII (gU c₂ s₂) (gV c₂))) :
    c₁ = c₂ := by
  by_contra hnc
  cases c₁ <;> cases c₂
  · exact hnc rfl
  · rcases h with ⟨-, hI₂⟩ | ⟨hII₁, -⟩
    · exact not_isConjugationCaseI_and_isConjugationCaseII (hgu true s₂).2
        ⟨hI₂, (hcase_g true s₂).2 rfl⟩
    · exact not_isConjugationCaseI_and_isConjugationCaseII (hgu false s₁).2
        ⟨(hcase_g false s₁).1 rfl, hII₁⟩
  · rcases h with ⟨hI₁, -⟩ | ⟨-, hII₂⟩
    · exact not_isConjugationCaseI_and_isConjugationCaseII (hgu true s₁).2
        ⟨hI₁, (hcase_g true s₁).2 rfl⟩
    · exact not_isConjugationCaseI_and_isConjugationCaseII (hgu false s₂).2
        ⟨(hcase_g false s₂).1 rfl, hII₂⟩
  · exact hnc rfl

private theorem det_submatrix_reindex_one {m n : Type*} [Fintype m] [DecidableEq m]
    (e : m ≃ n) :
    ((Matrix.reindex (Equiv.refl m) e (1 : Matrix m m ℂ)).submatrix id e).det = 1 := by
  have : (Matrix.reindex (Equiv.refl m) e (1 : Matrix m m ℂ)).submatrix id e = 1 := by
    ext i j; simp [Matrix.reindex_apply, Matrix.one_apply]
  rw [this, Matrix.det_one]

/-- **Unrestricted four-phase classification under complex conjugation at even ranks.** For any
positive even ranks `ℓ, r` with `e : Fin ℓ × Fin r ≃ Fin d × Fin d`, there are exactly **four**
unrestricted strict equivalence classes of conjugation-invariant MPUs in canonical form admitting a
two-site standard form of ranks `(ℓ, r)`, labelled by `(case, det(u v)) : Bool × Bool`.

This refutes the eight-phase count of Example `ex:all-phases-under-conjugation` (arXiv:1703.09188,
lines 1845--1876) for unrestricted paths (contrast
`conjugation_evenRank_eight_phases_pointwiseStandardForm` on the pointwise-standard-form locus).
See `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem conjugation_evenRank_four_phases [NeZero d] [NeZero ℓ] [NeZero r]
    (hℓ : Even ℓ) (hr : Even r) (e : Fin ℓ × Fin r ≃ Fin d × Fin d) :
    ∃ (D : Bool × Bool → ℕ)
      (W : (k : Bool × Bool) → MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin (D k))),
      (∀ k, MPTensor.IsMPUCanonicalForm (W k) ∧
        IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) (W k) ∧
        ∃ (u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ)
          (v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ),
          Nonempty (TwoSiteStandardFormData (W k) u v)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ →
        ¬ StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d))
            (W k₁) (W k₂) (Equiv.refl _)) ∧
      (∀ {E : ℕ} (X : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin E)),
        MPTensor.IsMPUCanonicalForm X →
        IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) X →
        (∃ (u : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ)
          (v : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ),
          Nonempty (TwoSiteStandardFormData X u v)) →
        ∃! k, StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d))
          (W k) X (Equiv.refl _)) := by
  let f : Fin d × Fin d ≃ Fin r × Fin ℓ := e.symm.trans (Equiv.prodComm (Fin ℓ) (Fin r))
  let idU : Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ := Matrix.reindex (Equiv.refl _) e 1
  let idV : Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ := Matrix.reindex (Equiv.refl _) f 1
  have hidUu : idU.IsUnitaryBetween :=
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr (one_mem _)).reindex _ _ _
  have hidVu : idV.IsUnitaryBetween :=
    ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr (one_mem _)).reindex _ _ _
  have hidUr : idU.map (starRingEnd ℂ) = idU := by
    ext i j; simp only [idU, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.one_apply]; split_ifs <;> simp
  have hidVr : idV.map (starRingEnd ℂ) = idV := by
    ext i j; simp only [idV, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.one_apply]; split_ifs <;> simp
  obtain ⟨hR1u, hR1l, -, hR1d⟩ := sympR_props hℓ hr
  obtain ⟨hR2u, -, hR2r, hR2d⟩ := sympR_props hr hℓ
  obtain ⟨hDU, hDUr, hDUd, -, -, -⟩ := caseISignFlipDiag_props (ℓ := ℓ) (r := r)
  obtain ⟨hSUu, hSUr, hSUd, -, -, -, hcommU⟩ := caseIISwapU_props hℓ hr
  let gU : Bool → Bool → Matrix (Fin ℓ × Fin r) (Fin d × Fin d) ℂ
    | false, true => idU
    | false, false => caseISignFlipDiagU * idU
    | true, true => sympR hℓ hr * idU
    | true, false => caseIISwapU hℓ hr * (sympR hℓ hr * idU)
  let gV : Bool → Matrix (Fin d × Fin d) (Fin r × Fin ℓ) ℂ
    | false => idV
    | true => idV * sympR hr hℓ
  have hgu (c s : Bool) : (gU c s).IsUnitaryBetween := by
    cases c <;> cases s
    · exact ((Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr hDU).mul _ _ hidUu
    · exact hidUu
    · exact hSUu.mul _ _ (hR1u.mul _ _ hidUu)
    · exact hR1u.mul _ _ hidUu
  have hgv (c : Bool) : (gV c).IsUnitaryBetween := by
    cases c
    · exact hidVu
    · exact hidVu.mul _ _ hR2u
  have hcase_g (c s : Bool) :
      (c = false → IsConjugationCaseI (gU c s) (gV c)) ∧
      (c = true → IsConjugationCaseII (gU c s) (gV c)) := by
    cases c
    · refine ⟨fun _ ↦ ⟨1, 1, one_mem _, one_mem _, Matrix.transpose_one, Matrix.transpose_one,
        ?_, ?_⟩, Bool.noConfusion⟩
      · cases s
        · dsimp only [gU]
          refine (map_star_mul_gen caseISignFlipDiagU idU _ fun _ _ ↦ rfl).trans ?_
          rw [Matrix.one_kronecker_one, hDUr, hidUr]
          ext i j; simp [Matrix.mul_apply, Matrix.one_apply]; rfl
        · simp [gU, hidUr]
      · simp [gV, hidVr]
    · refine ⟨Bool.noConfusion, fun _ ↦ ⟨Matrix.sourceSkewForm hℓ, Matrix.sourceSkewForm hr,
        Matrix.sourceSkewForm_mem_unitaryGroup hℓ, Matrix.sourceSkewForm_mem_unitaryGroup hr,
        Matrix.transpose_sourceSkewForm hℓ, Matrix.transpose_sourceSkewForm hr, ?_, ?_⟩⟩
      · cases s
        · dsimp only [gU]
          have hR_id : (sympR hℓ hr * idU).map (starRingEnd ℂ) =
              (sympR hℓ hr).map (starRingEnd ℂ) * idU.map (starRingEnd ℂ) :=
            map_star_mul_gen (sympR hℓ hr) idU _ fun _ _ ↦ rfl
          refine (map_star_mul_gen (caseIISwapU hℓ hr) (sympR hℓ hr * idU) _ fun _ _ ↦ rfl).trans ?_
          rw [hSUr, hR_id, hR1l, hidUr, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcommU,
            Matrix.mul_assoc, Matrix.mul_assoc]
        · dsimp only [gU]
          refine (map_star_mul_gen (sympR hℓ hr) idU _ fun _ _ ↦ rfl).trans ?_
          rw [hR1l, hidUr, Matrix.mul_assoc]
      · dsimp only [gV]
        rw [conjTranspose_sourceSkewForm_kronecker hℓ hr]
        refine (map_star_mul_gen idV (sympR hr hℓ) _ fun _ _ ↦ rfl).trans ?_
        rw [hidVr, hR2r, Matrix.mul_assoc]
  have hrep (k : Bool × Bool) : ∃ (Dk : ℕ)
      (Wk : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin Dk)),
      MPTensor.IsMPUCanonicalForm Wk ∧
        Nonempty (TwoSiteStandardFormData Wk (gU k.1 k.2) (gV k.1)) := by
    obtain ⟨Dk, Wk, ⟨hcf⟩, hS, -⟩ :=
      exists_isMPUCanonicalFormII_twoSiteStandardFormData (gU k.1 k.2) (gV k.1)
        (hgu k.1 k.2) (hgv k.1)
    exact ⟨Dk, Wk, hcf.isMPUCanonicalForm, hS⟩
  choose D W hcf hS using hrep
  have hinv (k : Bool × Bool) :
      IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d)) (W k) := by
    obtain ⟨Sk⟩ := hS k
    intro N hN
    change (mpo (W k) N).map (starRingEnd ℂ) = mpo (W k) N
    rw [Sk.mpo_eq_of_same_gates (standardFormTensorOfGatesData _ _ (hgu k.1 k.2) (hgv k.1)) N hN]
    rcases k with ⟨c, s⟩; cases c
    · obtain ⟨x, y, hx, hy, -, -, hcu, hcv⟩ := (hcase_g false s).1 rfl
      have h := isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _)
        (hgu false s) (hgv false) ⟨x, hx⟩ ⟨y, hy⟩ hcu
        (by simpa only [Matrix.star_eq_conjTranspose] using hcv) hN
      change (mpo (reindexPhysical (Equiv.refl _) _) N).map (starRingEnd ℂ) = _ at h
      simpa only [reindexPhysical_refl] using h
    · obtain ⟨x, y, hx, hy, -, -, hcu, hcv⟩ := (hcase_g true s).2 rfl
      have h := isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _)
        (hgu true s) (hgv true) ⟨x, hx⟩ ⟨y, hy⟩ hcu
        (by simpa only [Matrix.star_eq_conjTranspose] using hcv) hN
      change (mpo (reindexPhysical (Equiv.refl _) _) N).map (starRingEnd ℂ) = _ at h
      simpa only [reindexPhysical_refl] using h
  have hdet_g (c : Bool) :
      ((gU c false * gV c).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det =
        -((gU c true * gV c).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det ∧
      (((gU c true * gV c).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det = 1 ∨
        ((gU c true * gV c).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det = -1) := by
    have hdet_idU : (idU.submatrix id e).det = 1 := det_submatrix_reindex_one e
    have hdet_idV : (idV.submatrix id f).det = 1 := det_submatrix_reindex_one f
    cases c
    · rw [det_mul_swap_eq_det_mul e, det_mul_swap_eq_det_mul e]
      have h1 : ((gU false false).submatrix id e).det = -1 :=
        (det_submatrix_mul_id_right caseISignFlipDiagU idU _ e fun _ _ ↦ rfl).trans
          (by rw [hDUd, hdet_idU, mul_one])
      rw [h1]; dsimp only [gU, gV]; rw [hdet_idU, hdet_idV]; simp
    · rw [det_mul_swap_eq_det_mul e, det_mul_swap_eq_det_mul e]
      have hfR : ((gV true).submatrix id f).det = (sympR hr hℓ).det :=
        (det_submatrix_mul_right_id idV (sympR hr hℓ) _ f fun _ _ ↦ rfl).trans
          (by rw [hdet_idV, one_mul])
      have hu1 : ((gU true true).submatrix id e).det = (sympR hℓ hr).det :=
        (det_submatrix_mul_id_right (sympR hℓ hr) idU _ e fun _ _ ↦ rfl).trans
          (by rw [hdet_idU, mul_one])
      have hu0 : ((gU true false).submatrix id e).det = -(sympR hℓ hr).det :=
        (det_submatrix_mul_id_right (caseIISwapU hℓ hr) (sympR hℓ hr * idU) _ e fun _ _ ↦
          rfl).trans (by rw [hSUd, hu1, neg_one_mul])
      rw [hu0, hu1, hfR]
      refine ⟨by ring, ?_⟩
      rcases hR1d with h1 | h1 <;> rcases hR2d with h2 | h2 <;> simp [h1, h2]
  have hpw : ∀ k₁ k₂, k₁ ≠ k₂ →
      ¬ StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d))
          (W k₁) (W k₂) (Equiv.refl _) := by
    intro ⟨c₁, s₁⟩ ⟨c₂, s₂⟩ hne heq
    obtain ⟨S₁⟩ := hS (c₁, s₁); obtain ⟨S₂⟩ := hS (c₂, s₂)
    rw [strictlyEquivalentUnderSymmetry_conjugation_iff_same_case_and_det_mul_eq_of_even hℓ hr
      (hcf _) (hcf _) (fun _ hN ↦ (hinv _ hN).symm) (fun _ hN ↦ (hinv _ hN).symm) S₁ S₂] at heq
    have hc : c₁ = c₂ := bool_eq_of_conjugationCase_match hgu hcase_g heq.1
    subst hc
    have hs : s₁ = s₂ := by
      by_contra hns
      have hne0 : ((gU c₁ true * gV c₁).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det ≠ 0 := by
        rcases (hdet_g c₁).2 with h | h <;> rw [h] <;> norm_num
      cases s₁ <;> cases s₂
      · exact hns rfl
      · rw [(hdet_g c₁).1] at heq
        exact hne0 (by linear_combination -heq.2 / 2)
      · rw [(hdet_g c₁).1] at heq
        exact hne0 (by linear_combination heq.2 / 2)
      · exact hns rfl
    exact hne (Prod.ext rfl hs)
  refine ⟨D, W, fun k ↦ ⟨hcf k, hinv k, gU k.1 k.2, gV k.1, hS k⟩, hpw, ?_⟩
  classical
  intro E X hcfX hinvX ⟨uX, vX, ⟨SX⟩⟩
  have hcX : ∀ N, 0 < N → mpo X N = (mpo X N).map (starRingEnd ℂ) := fun _ hN ↦ (hinvX hN).symm
  have hcaseX := SX.isConjugationCase_of_conjugation hcX
  have hdetX := det_mul_eq_one_or_neg_one_of_conjugation SX hinvX
  let c : Bool := if IsConjugationCaseI uX vX then false else true
  have hc_match (s : Bool) : (IsConjugationCaseI (gU c s) (gV c) ∧ IsConjugationCaseI uX vX) ∨
      (IsConjugationCaseII (gU c s) (gV c) ∧ IsConjugationCaseII uX vX) := by
    by_cases hI : IsConjugationCaseI uX vX
    · simp only [c, ite_eq_left hI]; exact Or.inl ⟨(hcase_g false s).1 rfl, hI⟩
    · simp only [c, ite_eq_right hI]
      exact Or.inr ⟨(hcase_g true s).2 rfl, hcaseX.resolve_left hI⟩
  let s : Bool := decide (((gU c true * gV c).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det =
    ((uX * vX).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det)
  have hdet_match : ((gU c s * gV c).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det =
      ((uX * vX).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det := by
    by_cases he : ((gU c true * gV c).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det =
        ((uX * vX).submatrix id (Equiv.prodComm (Fin ℓ) (Fin r))).det
    · simp only [s, he, decide_true]
    · simp only [s, he, decide_false, (hdet_g c).1]
      rcases (hdet_g c).2 with h1 | h1 <;> rcases hdetX with h2 | h2
      · exact absurd (h1.trans h2.symm) he
      · rw [h1, h2]
      · rw [h1, h2]; norm_num
      · exact absurd (h1.trans h2.symm) he
  have h1 : StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d))
      (W (c, s)) X (Equiv.refl _) := by
    obtain ⟨Sk⟩ := hS (c, s)
    exact (strictlyEquivalentUnderSymmetry_conjugation_iff_same_case_and_det_mul_eq_of_even hℓ hr
      (hcf _) hcfX (fun _ hN ↦ (hinv _ hN).symm) hcX Sk SX).mpr ⟨hc_match s, hdet_match⟩
  exact ⟨(c, s), h1, fun k' hk' ↦ by_contra fun hne ↦
    hpw k' (c, s) hne (hk'.trans_refl (fun _ hN ↦ hN) h1.symm_refl)⟩

private theorem czGate_props_local :
    czGate.IsUnitaryBetween ∧ czGate.map (starRingEnd ℂ) = czGate ∧ czGate.det = -1 := by
  refine ⟨(Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr <|
      Matrix.mem_unitaryGroup_iff'.mpr <| by
        rw [Matrix.star_eq_conjTranspose, czGate, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr; funext p; by_cases h : p = (1, 1) <;> simp [h],
    by ext p q; simp only [Matrix.map_apply, czGate, Matrix.diagonal_apply]; split_ifs <;> simp,
    by rw [czGate, Matrix.det_diagonal]; simp⟩

/-- **`Id` and brickwork `CZ` are strictly equivalent under complex conjugation.** Any two
canonical-form tensors on `ℂ² ⊗ ℂ²` with two-site standard forms `(1, 1)` and `(czGate, czGate)`
are strictly equivalent under complex conjugation, despite `det 1 = 1 ≠ -1 = det czGate`.
See `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem id_strictlyEquivalentUnderSymmetry_conjugation_brickworkCZ
    {W₁ : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D₂)}
    (hcf₁ : MPTensor.IsMPUCanonicalForm W₁) (hcf₂ : MPTensor.IsMPUCanonicalForm W₂)
    (S₁ : TwoSiteStandardFormData W₁ (1 : Matrix (Fin 2 × Fin 2) _ ℂ) 1)
    (S₂ : TwoSiteStandardFormData W₂ czGate czGate) :
    StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2))
      W₁ W₂ (Equiv.refl _) := by
  have hidr : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).map (starRingEnd ℂ) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hc1 (N : ℕ) (hN : 0 < N) : mpo W₁ N = (mpo W₁ N).map (starRingEnd ℂ) := by
    rw [S₁.mpo_eq_of_same_gates (standardFormTensorOfGatesData 1 1 S₁.u_unitary S₁.v_unitary) N hN]
    have h := isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _)
      S₁.u_unitary S₁.v_unitary 1 1 (by simp [hidr]) (by simp [hidr]) hN
    change (mpo (reindexPhysical (Equiv.refl _) _) N).map (starRingEnd ℂ) = _ at h
    simpa only [reindexPhysical_refl] using h.symm
  have hc2 (N : ℕ) (hN : 0 < N) : mpo W₂ N = (mpo W₂ N).map (starRingEnd ℂ) := by
    rw [S₂.mpo_eq_of_same_gates (standardFormTensorOfGatesData czGate czGate S₂.u_unitary
      S₂.v_unitary) N hN]
    have h := isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _)
      S₂.u_unitary S₂.v_unitary 1 1 (by simp [czGate_props_local.2.1])
      (by simp [czGate_props_local.2.1]) hN
    change (mpo (reindexPhysical (Equiv.refl _) _) N).map (starRingEnd ℂ) = _ at h
    simpa only [reindexPhysical_refl] using h.symm
  refine (strictlyEquivalentUnderSymmetry_conjugation_iff_same_case_and_det_mul_eq_of_even
    ⟨1, rfl⟩ ⟨1, rfl⟩ hcf₁ hcf₂ hc1 hc2 S₁ S₂).mpr ⟨Or.inl ⟨⟨1, 1, one_mem _, one_mem _,
      Matrix.transpose_one, Matrix.transpose_one, by simp [hidr], by simp [hidr]⟩,
      ⟨1, 1, one_mem _, one_mem _, Matrix.transpose_one, Matrix.transpose_one,
      by simp [czGate_props_local.2.1], by simp [czGate_props_local.2.1]⟩⟩, ?_⟩
  rw [show czGate * czGate = 1 by
    rw [czGate, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr; funext p; split_ifs <;> simp, Matrix.mul_one]

/-- **Refutation of the printed separate-determinant obstruction in Theorem
`prop:conjsym-strict-equiv`.** There exist canonical-form conjugation-invariant tensors on
`ℂ² ⊗ ℂ²` with real two-site standard forms `(1, 1)` and `(czGate, czGate)` that are strictly
equivalent under complex conjugation while `det 1 = 1 ≠ -1 = det czGate`.
Source: arXiv:1703.09188, Theorem `prop:conjsym-strict-equiv` (lines 1480--1546);
`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem not_printed_conjsym_strict_equiv :
    ¬ ∀ {D₁ D₂ : ℕ}
        (W₁ : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D₁))
        (W₂ : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D₂))
        (u₁ u₂ v₁ v₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        MPTensor.IsMPUCanonicalForm W₁ → MPTensor.IsMPUCanonicalForm W₂ →
        TwoSiteStandardFormData W₁ u₁ v₁ → TwoSiteStandardFormData W₂ u₂ v₂ →
        u₁.map (starRingEnd ℂ) = u₁ → v₁.map (starRingEnd ℂ) = v₁ →
        u₂.map (starRingEnd ℂ) = u₂ → v₂.map (starRingEnd ℂ) = v₂ →
        StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2))
          W₁ W₂ (Equiv.refl _) →
        u₁.det = u₂.det ∧ v₁.det = v₂.det := by
  intro hall
  have h1u : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).IsUnitaryBetween :=
    (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr (one_mem _)
  have h1r : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).map (starRingEnd ℂ) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨K₁, W₁, ⟨hcf₁⟩, ⟨S₁⟩, -⟩ :=
    exists_isMPUCanonicalFormII_twoSiteStandardFormData 1 1 h1u h1u
  obtain ⟨K₂, W₂, ⟨hcf₂⟩, ⟨S₂⟩, -⟩ := exists_isMPUCanonicalFormII_twoSiteStandardFormData
    czGate czGate czGate_props_local.1 czGate_props_local.1
  have hdet := (hall W₁ W₂ 1 czGate 1 czGate hcf₁.isMPUCanonicalForm hcf₂.isMPUCanonicalForm S₁ S₂
    h1r h1r czGate_props_local.2.1 czGate_props_local.2.1
    (id_strictlyEquivalentUnderSymmetry_conjugation_brickworkCZ hcf₁.isMPUCanonicalForm
      hcf₂.isMPUCanonicalForm S₁ S₂)).1
  rw [Matrix.det_one, czGate_props_local.2.2] at hdet; norm_num at hdet

/-- **Refutation of the unblocked forward direction of Lemma `lem:equivalent-symmetry` for complex
conjugation.** There exist canonical-form conjugation-invariant tensors on `ℂ² ⊗ ℂ²` that are
strictly equivalent under complex conjugation while admitting no continuous conjugation-invariant
unblocked gate path joining their two-site standard forms.
Source: arXiv:1703.09188, Lemma `lem:equivalent-symmetry` (lines 1369--1379);
`docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem not_unblocked_symmetry_path_criterion_conjugation :
    ∃ (D₁ D₂ : ℕ)
      (W₁ : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D₁))
      (W₂ : MPTensor ((Fin 2 → Fin 2) × (Fin 2 → Fin 2)) (Fin D₂)),
      MPTensor.IsMPUCanonicalForm W₁ ∧ MPTensor.IsMPUCanonicalForm W₂ ∧
      StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2))
        W₁ W₂ (Equiv.refl _) ∧
      ¬ ∃ (u v : unitInterval → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
          Continuous u ∧ Continuous v ∧
          (∀ p, (u p).IsUnitaryBetween) ∧ (∀ p, (v p).IsUnitaryBetween) ∧
          Nonempty (TwoSiteStandardFormData W₁ (u 0) (v 0)) ∧
          Nonempty (TwoSiteStandardFormData W₂ (u 1) (v 1)) ∧
          ∀ p, IsInvariantUnderSymmetry (conjugationSymmetry (Fin 2 → Fin 2))
            (standardFormTensorOfGates (u p) (v p)) := by
  have h1u : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).IsUnitaryBetween :=
    (Matrix.isUnitaryBetween_iff_mem_unitaryGroup _).mpr (one_mem _)
  have h1r : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).map (starRingEnd ℂ) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨K₁, W₁, ⟨hcf₁⟩, ⟨S₁⟩, -⟩ :=
    exists_isMPUCanonicalFormII_twoSiteStandardFormData 1 1 h1u h1u
  obtain ⟨K₂, W₂, ⟨hcf₂⟩, ⟨S₂⟩, -⟩ := exists_isMPUCanonicalFormII_twoSiteStandardFormData
    czGate czGate czGate_props_local.1 czGate_props_local.1
  refine ⟨K₁, K₂, W₁, W₂, hcf₁.isMPUCanonicalForm, hcf₂.isMPUCanonicalForm,
    id_strictlyEquivalentUnderSymmetry_conjugation_brickworkCZ hcf₁.isMPUCanonicalForm
      hcf₂.isMPUCanonicalForm S₁ S₂, fun hpath ↦ ?_⟩
  have hdet := ((exists_unblocked_conjugation_gate_path_iff_same_case_and_det_eq_of_even
    ⟨1, rfl⟩ ⟨1, rfl⟩ S₁ S₂ (Or.inl ⟨h1r, h1r⟩)
    (Or.inl ⟨czGate_props_local.2.1, czGate_props_local.2.1⟩) (Equiv.refl _)).mp hpath).2.1
  change (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ).det = czGate.det at hdet
  rw [Matrix.det_one, czGate_props_local.2.2] at hdet; norm_num at hdet

/-- **Unrestricted strict conjugation equivalence of `(S, 1)` and `(1, S)` for all positive `d`.**
For every positive local dimension `d` (including `d = 4k + 2`), any canonical-form tensors with
two-site standard forms `(Matrix.swapMatrix d, 1)` and `(1, Matrix.swapMatrix d)` are strictly
equivalent under complex conjugation.

This refutes the `d = 4k + 2` separation of Proposition `prop:eqiv-U1-U2-conjugate`
(arXiv:1703.09188, lines 2158--2200) for unrestricted paths (contrast
`swapStandardForm_strictlyEquivalentUnderSymmetryPointwiseStandardForm_iff`).
See `docs/paper-gaps/mpu_symmetry_path_criterion_blocking.tex`. -/
theorem swapStandardForm_strictlyEquivalentUnderSymmetry_conjugation [NeZero d]
    {W₁ : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D₁)}
    {W₂ : MPTensor ((Fin 2 → Fin d) × (Fin 2 → Fin d)) (Fin D₂)}
    (hcf₁ : MPTensor.IsMPUCanonicalForm W₁) (hcf₂ : MPTensor.IsMPUCanonicalForm W₂)
    (S₁ : TwoSiteStandardFormData W₁ (Matrix.swapMatrix d) 1)
    (S₂ : TwoSiteStandardFormData W₂ 1 (Matrix.swapMatrix d)) :
    StrictlyEquivalentUnderSymmetry (conjugationSymmetry (Fin 2 → Fin d))
      W₁ W₂ (Equiv.refl _) := by
  have h1r : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).map (starRingEnd ℂ) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hSr : (Matrix.swapMatrix d).map (starRingEnd ℂ) = Matrix.swapMatrix d := by
    ext ⟨a, b⟩ ⟨c, e⟩; simp only [Matrix.map_apply, Matrix.swapMatrix_apply]; split_ifs <;> simp
  have hc1 (N : ℕ) (hN : 0 < N) : mpo W₁ N = (mpo W₁ N).map (starRingEnd ℂ) := by
    rw [S₁.mpo_eq_of_same_gates (standardFormTensorOfGatesData _ _ S₁.u_unitary S₁.v_unitary) N hN]
    have h := isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _)
      S₁.u_unitary S₁.v_unitary 1 1 (by simp [hSr]) (by simp [h1r]) hN
    change (mpo (reindexPhysical (Equiv.refl _) _) N).map (starRingEnd ℂ) = _ at h
    simpa only [reindexPhysical_refl] using h.symm
  have hc2 (N : ℕ) (hN : 0 < N) : mpo W₂ N = (mpo W₂ N).map (starRingEnd ℂ) := by
    rw [S₂.mpo_eq_of_same_gates (standardFormTensorOfGatesData _ _ S₂.u_unitary S₂.v_unitary) N hN]
    have h := isInvariantUnderSymmetry_conjugation_standardFormTensorOfGates (Equiv.refl _)
      S₂.u_unitary S₂.v_unitary 1 1 (by simp [h1r]) (by simp [hSr]) hN
    change (mpo (reindexPhysical (Equiv.refl _) _) N).map (starRingEnd ℂ) = _ at h
    simpa only [reindexPhysical_refl] using h.symm
  rcases Nat.even_or_odd d with he | ho
  · exact (strictlyEquivalentUnderSymmetry_conjugation_iff_same_case_and_det_mul_eq_of_even
      he he hcf₁ hcf₂ hc1 hc2 S₁ S₂).mpr ⟨Or.inl ⟨⟨1, 1, one_mem _, one_mem _,
        Matrix.transpose_one, Matrix.transpose_one, by simp [hSr], by simp [h1r]⟩,
        ⟨1, 1, one_mem _, one_mem _, Matrix.transpose_one, Matrix.transpose_one,
        by simp [h1r], by simp [hSr]⟩⟩, by simp⟩
  · simpa only [reindexPhysical_refl] using
      strictlyEquivalentUnderSymmetry_conjugation_reindexPhysical_of_det_mul_eq (Equiv.refl _)
        ((reindexPhysical_refl W₁).symm ▸ hcf₁) ((reindexPhysical_refl W₂).symm ▸ hcf₂)
        hc1 hc2 S₁ S₂ (Or.inl ho) (by simp)

end ClassificationAndRefutations

end MPOTensor
