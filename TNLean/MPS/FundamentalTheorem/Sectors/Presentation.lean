/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.BNTPresentation.Refinement
import TNLean.MPS.CanonicalForm.BNTPresentation.PreparedReconstruction
import TNLean.MPS.FundamentalTheorem.Sectors.CoeffIdentity
import TNLean.MPS.FundamentalTheorem.Sectors.WeightEquiv
import TNLean.MPS.Tensor.DirectSum.MatchedBlocks
import TNLean.MPS.CanonicalForm.BNTPresentation.Characterization
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorDichotomy
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.Tensor.Gauge.CoisometryGauge
import TNLean.MPS.Transfer.Spectrum.GaugePhase
import QICLean.Analysis.Order.ComplexPhasePositivity

/-!
# The Fundamental Theorem on presentations by bases of normal tensors

The Fundamental Theorem of matrix product vectors (arXiv:1606.00608, Theorem 2.10 and
Corollary 2.11, lines 349--361) is stated for tensors in canonical form, with no gauge
condition on their normal blocks, and this is how it is proved here. The basis tensors are
matched by the uniqueness of a basis of normal tensors
(`SectorDecomposition.exists_equiv_mpvBlockPhaseEquiv`); comparison of coefficients then matches
the copies and their weights.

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

@[expose] public section

open MPTensor

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- **Copy weights from coefficient identities** (arXiv:1606.00608, Appendix MPV, line 1188, with
the finite power-sum lemma of lines 1155--1163).

If the matched sectors satisfy `P.coeff N (β k) = ζ_k ^ N * Q.coeff N k` from some length on, then
their copies are matched by bijections `τ_k` with `ν_{k,q} = ζ_k⁻¹ μ_{β k, τ_k q}`. -/
theorem exists_copyEquiv_of_coeff_identity {P Q : SectorDecomposition α}
    (β : Fin Q.basisCount ≃ Fin P.basisCount) (ζ : Fin Q.basisCount → ℂ) (hζ : ∀ k, ζ k ≠ 0)
    (hCoeff : ∀ k, ∃ N₀, ∀ N > N₀, P.coeff N (β k) = ζ k ^ N * Q.coeff N k) :
    ∃ τ : (k : Fin Q.basisCount) → Fin (Q.copies k) ≃ Fin (P.copies (β k)),
      ∀ k q, Q.weight k q = (ζ k)⁻¹ * P.weight (β k) (τ k q) := by
  choose N₀ hN₀ using hCoeff
  choose τ hτ using fun k => matched_sector_weight_equiv (β k) k (hζ k) (hN₀ k)
  exact ⟨τ, hτ⟩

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
  obtain ⟨β, hβ⟩ := SectorDecomposition.exists_equiv_mpvBlockPhaseEquiv
    hP.basis_normal hP.blocks_not_gaugePhaseEquiv
    hQ.basis_normal hQ.blocks_not_gaugePhaseEquiv <| by
      filter_upwards [hProp, Filter.eventually_gt_atTop 0] with N ⟨c, hc, hEq⟩ hN
      exact ⟨c, hc, fun σ => by
        rw [← hP.sameMPV₂Pos N hN σ, ← hQ.sameMPV₂Pos N hN σ, hEq σ]⟩
  choose hDim hGPE using fun k => (hβ k).dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
    (hP.basis_normal (β k)) (hQ.basis_normal k)
  choose Y ζ _ hConj using hGPE
  exact ⟨β, hDim, ζ, Y, fun k => norm_eq_one_of_gaugePhase_cast_of_isNormalTensor
    (hP.basis_normal (β k)) (hQ.basis_normal k) (hDim k) (hConj k), hConj⟩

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
  obtain ⟨β, hDim, ζ, Y, hζ, hConj⟩ := fundamentalTheorem_proportional_of_isBNTSectorPresentation
    hP hQ hEqual.toNonzeroProportionalMPV₂.eventually
  obtain ⟨τ, hτ⟩ := exists_copyEquiv_of_coeff_identity β ζ
    (fun k => Complex.ne_zero_of_norm_eq_one (hζ k))
    (coeff_identity_via_matched_mpv_phase hP.eventually_li
      (hP.sameMPV₂Pos.symm.trans (hEqual.trans hQ.sameMPV₂Pos)) β ζ fun k _ _ σ =>
        mpv_eq_pow_mul_of_cast_gaugePhase (hDim k) (hConj k) σ)
  exact ⟨β, hDim, τ, ζ, Y, hζ, hConj, hτ⟩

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

/-- **Global similarity of proportional forms with equal coefficients.**

The proportional theorem supplies the bijection, the phases and the similarities. If the
coefficients of the matched sectors agree up to these phases from some length on, then the copy
weights match and the assembled tensors are related by one similarity.

Proportionality alone does not give this coefficient identity: a scalar depending on the length
remains, so the identity is a hypothesis and not a missing step of the proportional theorem.
See `docs/paper-gaps/cpsv16_proportional_length_scalar_gap.tex`. -/
theorem ft_sector_bnt_proportional_global_gauge_of_coeff_identity [Fintype α]
    {P Q : SectorDecomposition α}
    (hP : IsBNTSectorPresentation P.toTensor P) (hQ : IsBNTSectorPresentation Q.toTensor Q)
    (hProp : EventuallyNonzeroProportionalMPV₂ P.toTensor Q.toTensor) :
    ∃ (β : Fin Q.basisCount ≃ Fin P.basisCount)
      (hDim : ∀ k : Fin Q.basisCount, P.basisDim (β k) = Q.basisDim k)
      (ζ : Fin Q.basisCount → ℂ)
      (X : (k : Fin Q.basisCount) → GL (Fin (Q.basisDim k)) ℂ),
      (∀ k : Fin Q.basisCount, ‖ζ k‖ = 1) ∧
      (∀ (k : Fin Q.basisCount) (i : α),
        Q.basis k i =
          ζ k • ((X k : Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ) *
            (cast (congr_arg (fun n => MPTensor α (Fin n)) (hDim k)) (P.basis (β k))) i *
            (((X k)⁻¹ : GL (Fin (Q.basisDim k)) ℂ) :
              Matrix (Fin (Q.basisDim k)) (Fin (Q.basisDim k)) ℂ))) ∧
      ((∀ k : Fin Q.basisCount, ∃ N₀, ∀ N > N₀,
        P.coeff N (β k) = (ζ k) ^ N * Q.coeff N k) →
        ∃ (hTotal : P.totalDim = Q.totalDim) (Y : GL (Fin Q.totalDim) ℂ),
          ∀ i, Q.toTensor i =
            (Y : Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ) *
              cast (by rw [hTotal] :
                  Matrix (Fin P.totalDim) (Fin P.totalDim) ℂ =
                  Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)
                (P.toTensor i) *
              ((Y⁻¹ : GL (Fin Q.totalDim) ℂ) :
                Matrix (Fin Q.totalDim) (Fin Q.totalDim) ℂ)) := by
  obtain ⟨β, hDim, ζ, X, hζ, hConj⟩ := 
    fundamentalTheorem_proportional_of_isBNTSectorPresentation hP hQ hProp
  refine ⟨β, hDim, ζ, X, hζ, hConj, fun hCoeff => ?_⟩
  have hζ' := fun k => Complex.ne_zero_of_norm_eq_one (hζ k)
  obtain ⟨τ, hτ⟩ := exists_copyEquiv_of_coeff_identity β ζ hζ' hCoeff
  obtain ⟨hTotal, Y, -, hY⟩ := SectorDecomposition.exists_conj_toTensor_of_matched_weights
    β hDim τ ζ hζ' X hConj hτ
  exact ⟨hTotal, Y, hY⟩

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
    ft_sector_data_of_isBNTSectorPresentation hP.toIsBNTSectorPresentation
      hQ.toIsBNTSectorPresentation (hAP.symm.trans (hEqual.trans hBQ))
  obtain ⟨hTotal, Y, -, hY⟩ := SectorDecomposition.exists_conj_toTensor_of_matched_weights
    β hDim τ ζ (fun k => Complex.ne_zero_of_norm_eq_one (hζ k)) X hConj hWeight
  exact gaugeEquiv_of_coisometry_of_conj_cast hTotal _ ⟨XA, fun _ => rfl⟩ ⟨XB, fun _ => rfl⟩ hY
    hUA hUB hRecA hRecB

end MPSTensor
