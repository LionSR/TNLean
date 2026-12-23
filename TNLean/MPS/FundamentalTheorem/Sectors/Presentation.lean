/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BNTPresentation.PreparedReconstruction
import TNLean.MPS.FundamentalTheorem.Sectors.Fundamental

/-!
# The Fundamental Theorem on presentations by bases of normal tensors

The Fundamental Theorem of matrix product vectors (arXiv:1606.00608, Theorem 2.10 and
Corollary 2.11, lines 349--361) is stated for tensors in canonical form with no gauge
condition on their normal blocks.  The comparison theorems of `Fundamental` assume that
the basis tensors are left-canonical.  This module removes that gauge choice: every
presentation by a basis of normal tensors is brought into left-canonical gauge by a
blockwise similarity that leaves the presented vectors unchanged
(`IsBNTSectorPresentation.exists_leftCanonical_withBasis`), the left-canonical theorems are
applied, and the gauges are composed back.

## Main results

* `fundamentalTheorem_proportional_of_isBNTSectorPresentation`: the proportional case,
  arXiv:1606.00608, Theorem 2.10.
* `ft_sector_data_of_isBNTSectorPresentation`: the equal case with matched copies and
  weights, arXiv:1606.00608, Appendix A, lines 1182--1192.
* `fundamentalTheorem_equal_of_isBNTSectorPresentation`: the equal case,
  arXiv:1606.00608, Corollary 2.11.
* `MPTensor.CanonicalFormData.fundamentalTheorem_equal_ambient_canonicalForm`: the equal case for
  two canonical forms in a common ambient bond dimension.
-/

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- A gauge-phase relation `B = ζ Y A Y⁻¹` across an identification of bond dimensions transports
along gauges of `A` and of `B`. -/
private lemma exists_conj_of_conj_of_gaugeEquiv {n m : ℕ} (h : n = m) {A A' : MPTensor α (Fin n)}
    {B B' : MPTensor α (Fin m)} {ζ : ℂ} {Y : GL (Fin m) ℂ}
    (hAB : ∀ i, B i = ζ • ((Y : Matrix (Fin m) (Fin m) ℂ) *
      (cast (congr_arg (fun n => MPTensor α (Fin n)) h) A) i *
      ((Y⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)))
    (hA : GaugeEquiv A' A) (hB : GaugeEquiv B B') :
    ∃ Z : GL (Fin m) ℂ, ∀ i, B' i = ζ • ((Z : Matrix (Fin m) (Fin m) ℂ) *
      (cast (congr_arg (fun n => MPTensor α (Fin n)) h) A') i *
      ((Z⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ)) := by
  subst h
  obtain ⟨W, hW⟩ := hA
  obtain ⟨V, hV⟩ := hB
  refine ⟨V * Y * W, fun i => ?_⟩
  rw [hV i, hAB i, cast_eq, cast_eq, hW i]
  simp only [mul_inv_rev, Units.val_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- **Fundamental Theorem of matrix product vectors, proportional case**
(arXiv:1606.00608, Theorem 2.10, lines 349--352; arXiv:2011.12127, Theorem 4.4).

Let `A` and `B` be presented by bases of normal tensors `P` and `Q`, with no gauge condition
on the basis tensors and no normalization of the copy weights.  If `A` and `B` generate
eventually proportional nonzero matrix product vectors, the two bases have the same number of
elements, and after a bijection `β` every basis tensor of `Q` is a phase of unit modulus times
a gauge transform of the matched basis tensor of `P`. -/
theorem fundamentalTheorem_proportional_of_isBNTSectorPresentation [Fintype α]
    {D₁ D₂ : ℕ} {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {P Q : SectorDecomposition α}
    (hP : IsBNTSectorPresentation A P) (hQ : IsBNTSectorPresentation B Q)
    (hProp : EventuallyNonzeroProportionalMPV₂ A B) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (ζ : Fin Q.basisCount → ℂ)
      (Y : (k : Fin Q.basisCount) → GL (Fin (Q.basisDim k)) ℂ),
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : α),
        Q.basis k i =
          ζ k • ((Y k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
            (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
            (((Y k)⁻¹ : GL (Fin (Q.basisDim k)) ℂ) :
              Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ))) := by
  obtain ⟨BP, hGP, hCFP, hPresP⟩ := hP.exists_leftCanonical_withBasis
  obtain ⟨BQ, hGQ, hCFQ, hPresQ⟩ := hQ.exists_leftCanonical_withBasis
  have hProp' : EventuallyNonzeroProportionalMPV₂ (P.withBasis BP).toTensor
      (Q.withBasis BQ).toTensor := by
    filter_upwards [hProp, Filter.eventually_gt_atTop 0] with N ⟨c, hc, hEq⟩ hN
    refine ⟨c, hc, fun σ => ?_⟩
    rw [← hPresP.sameMPV₂Pos N hN σ, ← hPresQ.sameMPV₂Pos N hN σ]
    exact hEq σ
  obtain ⟨β, hDim, ζ, Y, hζ, hConj⟩ :=
    fundamentalTheorem_proportional_canonicalForm hCFP hCFQ hProp'
  choose Z hZ using fun k =>
    exists_conj_of_conj_of_gaugeEquiv (hDim k) (hConj k) (hGP (β k)) (hGQ k).symm
  exact ⟨β, hDim, ζ, Z, hζ, hZ⟩

/-- **Equal case with matched copies and weights** (arXiv:1606.00608, Corollary 2.11 and
Appendix A, lines 1182--1192), with no gauge condition on the basis tensors.

If `A` and `B` are presented by bases of normal tensors `P` and `Q` and generate the same
matrix product vectors at every positive length, then a bijection `β`, unit phases `ζ_k` and
similarities `Y_k` match the basis tensors, and bijections `τ_k` match the copies, with the same
phases in the weights: `Q_k^i = ζ_k Y_k P_{β k}^i Y_k⁻¹` and `ν_{k,q} = ζ_k⁻¹ μ_{β k, τ_k q}`. -/
theorem ft_sector_data_of_isBNTSectorPresentation [Fintype α]
    {D₁ D₂ : ℕ} {A : MPTensor α (Fin D₁)} {B : MPTensor α (Fin D₂)}
    {P Q : SectorDecomposition α}
    (hP : IsBNTSectorPresentation A P) (hQ : IsBNTSectorPresentation B Q)
    (hEqual : SameMPV₂Pos A B) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)))
      (ζ : Fin Q.basisCount → ℂ)
      (Y : (k : Fin Q.basisCount) → GL (Fin (Q.basisDim k)) ℂ),
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : α),
        Q.basis k i =
          ζ k • ((Y k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
            (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
            (((Y k)⁻¹ : GL (Fin (Q.basisDim k)) ℂ) :
              Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ))) ∧
      ∀ (k : Fin Q.basisCount) (q : Fin (Q.copies k)),
        Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q) := by
  obtain ⟨BP, hGP, hCFP, hPresP⟩ := hP.exists_leftCanonical_withBasis
  obtain ⟨BQ, hGQ, hCFQ, hPresQ⟩ := hQ.exists_leftCanonical_withBasis
  obtain ⟨β, hDim, τ, ζ, Y, hζ, hConj, hWeight⟩ := ft_sector_bnt_equal_sector_data hCFP hCFQ
    (hPresP.sameMPV₂Pos.symm.trans (hEqual.trans hPresQ.sameMPV₂Pos))
  choose Z hZ using fun k =>
    exists_conj_of_conj_of_gaugeEquiv (hDim k) (hConj k) (hGP (β k)) (hGQ k).symm
  exact ⟨β, hDim, τ, ζ, Z, hζ, hZ, hWeight⟩

/-- **Fundamental Theorem of matrix product vectors, equal case**
(arXiv:1606.00608, Corollary 2.11, lines 354--361).

Let `P` and `Q` be presentations by bases of normal tensors of their assembled tensors, with
no gauge condition on the basis tensors and no normalization of the copy weights.  If the
assembled tensors generate the same matrix product vectors at every positive length, they have
the same bond dimension and are related by one global similarity. -/
theorem fundamentalTheorem_equal_of_isBNTSectorPresentation [Fintype α]
    {P Q : SectorDecomposition α}
    (hP : IsBNTSectorPresentation P.toTensor P) (hQ : IsBNTSectorPresentation Q.toTensor Q)
    (hEqual : SameMPV₂Pos P.toTensor Q.toTensor) :
    ∃ (hTotal : P.totalDim = Q.totalDim) (Y : GL (Fin Q.totalDim) ℂ),
      ∀ i : α,
        Q.toTensor i =
          (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
            cast (by rw [hTotal] :
                Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
                Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)
              (P.toTensor i) *
            (((Y)⁻¹ : GL (Fin Q.totalDim) ℂ) :
              Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) := by
  obtain ⟨β, hDim, τ, ζ, Y, hζ, hConj, hWeight⟩ :=
    ft_sector_data_of_isBNTSectorPresentation hP hQ hEqual
  obtain ⟨hTotal, Z, -, hZ⟩ := SectorDecomposition.exists_conj_toTensor_of_matched_weights
    β hDim τ ζ (fun k => Complex.ne_zero_of_norm_eq_one (hζ k)) Y hConj hWeight
  exact ⟨hTotal, Z, hZ⟩

/-! ### Canonical forms in a common ambient bond dimension -/

/-- Coisometric reconstructions from tensors that are similar across an identification of bond
dimensions are gauge equivalent. -/
private lemma gaugeEquiv_of_coisometry_of_conj_cast {A B : MPTensor α (Fin D)} {n m : ℕ}
    (h : n = m) (e : Matrix (Fin n) (Fin n) ℂ = Matrix (Fin m) (Fin m) ℂ)
    {S C : MPTensor α (Fin n)} {T E : MPTensor α (Fin m)} (hSC : GaugeEquiv S C)
    (hTE : GaugeEquiv T E) {Y : GL (Fin m) ℂ}
    (hST : ∀ i, T i = (Y : Matrix (Fin m) (Fin m) ℂ) * cast e (S i) *
      ((Y⁻¹ : GL (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ))
    {UA : Matrix (Fin n) (Fin D) ℂ} {UB : Matrix (Fin m) (Fin D) ℂ}
    (hUA : UA * UAᴴ = 1) (hUB : UB * UBᴴ = 1)
    (hA : ∀ i, A i = UAᴴ * C i * UA) (hB : ∀ i, B i = UBᴴ * E i * UB) : GaugeEquiv A B := by
  subst h
  exact GaugeEquiv.of_coisometry_reconstruction UA UB hUA hUB hA hB
    (hSC.symm.trans (GaugeEquiv.trans ⟨Y, hST⟩ hTE))

open MPTensor.CanonicalFormData

/-- **Equal-ambient CPSV fundamental theorem.**

Two nonzero CPSV canonical-form tensors in the same ambient bond
dimension that generate the same matrix product vectors at every positive length
are gauge equivalent. Unused ambient coordinates are allowed: the ambient lifting
aligns the possibly different coisometric inclusions of the two exact reconstructions.

This theorem is explicitly homogeneous in the ambient dimension \(D\); it makes no
heterogeneous ambient-dimension claim. The ambient lifting is a project-derived
corollary of the cited fundamental theorem and the coisometry-alignment lemma.

**Scope restriction (equal ambient dimension and nonzero tensors):** The theorem
assumes a common ambient bond dimension and excludes zero tensors. It does not prove
the heterogeneous ambient statement of the cited source corollary. See
`docs/paper-gaps/tnlean_bnt_ft_theorem_surface.tex`.

Source: arXiv:2011.12127v2, lines 1831--1906; arXiv:1606.00608,
lines 237--301 and 1135--1199. -/
theorem _root_.MPTensor.CanonicalFormData.fundamentalTheorem_equal_ambient_canonicalForm
    [Fintype α] {A B : MPTensor α (Fin D)}
    (dataA : CanonicalFormData A) (dataB : CanonicalFormData B)
    (hA : A ≠ 0) (hB : B ≠ 0) (hEqual : SameMPV₂Pos A B) :
    GaugeEquiv A B := by
  obtain ⟨P, hP, -, UA, hUA, XA, hRecA⟩ :=
    dataA.exists_isLeftCanonicalBNTPresentation_exact hA
  obtain ⟨Q, hQ, -, UB, hUB, XB, hRecB⟩ :=
    dataB.exists_isLeftCanonicalBNTPresentation_exact hB
  have hAP : SameMPV₂Pos A P.toTensor := fun N hN σ =>
    (sameMPV₂Pos_of_coisometry_reconstruction A _ UA hUA hRecA N hN σ).trans
      (GaugeEquiv.sameMPV ⟨XA, fun _ => rfl⟩ N σ).symm
  have hBQ : SameMPV₂Pos B Q.toTensor := fun N hN σ =>
    (sameMPV₂Pos_of_coisometry_reconstruction B _ UB hUB hRecB N hN σ).trans
      (GaugeEquiv.sameMPV ⟨XB, fun _ => rfl⟩ N σ).symm
  obtain ⟨β, hDim, τ, ζ, X, hζ, hConj, hWeight⟩ :=
    ft_sector_bnt_equal_sector_data hP hQ (hAP.symm.trans (hEqual.trans hBQ))
  obtain ⟨hTotal, Y, -, hY⟩ := SectorDecomposition.exists_conj_toTensor_of_matched_weights
    β hDim τ ζ (fun k => Complex.ne_zero_of_norm_eq_one (hζ k)) X hConj hWeight
  exact gaugeEquiv_of_coisometry_of_conj_cast hTotal _ ⟨XA, fun _ => rfl⟩ ⟨XB, fun _ => rfl⟩ hY
    hUA hUB hRecA hRecB

end MPSTensor
