/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.CanonicalForm.BNTPresentation.Characterization
import TNLean.MPS.MPDO.Coefficients.BNTMultiplicityNormalization
import TNLean.MPS.MPDO.Vertical.VerticalCanonicalForm
import TNLean.MPS.MPDO.Fusion.RFPPositiveFusionDecomposition
import TNLean.MPS.MPDO.SectorMaps.VerticalBlockedOperatorRepresentations
import QICLean.Algebra.Combinatorics.FinSumPermutation
import QICLean.Algebra.Unitary.MatrixGramUnitary

/-!
# The two-site multiplicity spectrum from the BNT algebra clause

This file compares the chosen one-site vertical basis in a tensor-attached
BNT algebra clause with a vertical canonical decomposition of the two-site
blocking.  The same-length product law identifies the sectorwise power sums,
and positivity turns them into the multiplicity-spectrum comparison used in
the algebra-to-RFP implication.  The constructions below use literal CPSV
canonical form, as in the source.

**Scope restriction (invertible gauge):** the structures and results of this
file retain the bond-dimension identifications and phase-one invertible
conjugacies of Appendix C.4, but not the line-2057 conclusion that the gauge
may be chosen unitary.  The mixed-prefix argument deriving that conclusion
under literal CPSV canonical form and MPDO positivity is documented in
`docs/paper-gaps/cpsv16_two_site_sector_unitary_gauge_gap.tex`.

## Main results

* `MPOTensor.BNTAlgebraTensorClause.toTwoSiteMultiplicitySpectrum` derives a two-site
  vertical canonical decomposition, its sector relabelling, and the multiplicity-spectrum
  comparison directly from the tensor algebra clause.
* `MPOTensor.BNTAlgebraTensorClause.toTwoSiteExactSectorGauge` additionally retains the
  bond-dimension identifications and exact invertible gauges of the paired sectors.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Theorem 4.14(ii) and Appendix C.4, lines 2046--2058

## Unitary normalization of exact two-site sector gauges

An exact invertible sector gauge whose Gram matrix is a positive scalar
multiple of the identity can be normalized to a unitary matrix without
changing its conjugation action.

### Main results

* `TwoSiteExactSectorGauge.exists_unitary_sector_conjugacy_of_gauge_gram_eq_pos_smul_one`

### References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Proposition 4.13, lines 1903--1908, and Appendix C.4, lines 2053--2057
-/

section

open scoped Matrix BigOperators ComplexOrder
open Filter

noncomputable section

namespace MPOTensor

namespace BNTAlgebraTensorClause

variable {d D : ℕ}

/-- A source-derived two-site vertical canonical decomposition together with the
sector relabelling and multiplicity-spectrum equality of Appendix C.4.

Source: arXiv:1606.00608, Appendix C.4, lines 2046--2058 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
structure TwoSiteMultiplicitySpectrum {M : MPOTensor d D}
    (H : BNTAlgebraTensorClause M) where
  /-- The vertical canonical decomposition of the two-site blocking from
  arXiv:1606.00608, Appendix C.4, lines 2046--2049. -/
  decomposition : CPSVVerticalDecomposition (M.blockOp 2)
  /-- The bijection matching the one-site product sectors with the two-site sectors from
  arXiv:1606.00608, Appendix C.4, lines 2050--2054. -/
  relabel : Fin H.labelCount ≃ Fin decomposition.labelCount
  /-- The matched one-site and two-site tensors generate the same positive-length matrix
  product vectors.

  Source: arXiv:1606.00608, Appendix C.4, lines 2053--2057. -/
  sector_sameMPV : ∀ γ : Fin H.labelCount,
    MPTensor.SameMPV₂Pos (H.tensor γ) (decomposition.tensor (relabel γ))
  /-- Equality with multiplicity between the matched two-site weights and the products of
  one-site and chi weights from arXiv:1606.00608, Appendix C.4, lines 2054--2058. -/
  spectrum_eq : ∀ γ : Fin H.labelCount,
    Finset.univ.val.map (decomposition.weight (relabel γ)) =
      Finset.univ.val.map fun x : BNTProductMultiplicityIndex
          H.algebraClause.positiveChi.chi H.multiplicity γ =>
        H.weight x.1 x.2.2.1 * H.weight x.2.1 x.2.2.2.1 *
          H.algebraClause.positiveChi.chi.entry x.1 x.2.1 γ x.2.2.2.2

/-- A source-derived two-site multiplicity spectrum together with exact invertible
conjugacies between its paired normal tensors.

Source: arXiv:1606.00608, Appendix C.4, lines 2053--2057 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
structure TwoSiteExactSectorGauge {M : MPOTensor d D}
    (H : BNTAlgebraTensorClause M) extends TwoSiteMultiplicitySpectrum H where
  /-- Equality of the paired one-site and two-site bond dimensions from
  arXiv:1606.00608, Appendix C.4, lines 2053--2055. -/
  bondDim_eq : ∀ γ : Fin H.labelCount,
    H.bondDim γ = decomposition.bondDim (relabel γ)
  /-- The invertible gauge identifying each pair of normal tensors.

  Source: arXiv:1606.00608, Appendix C.4, lines 2053--2057. -/
  gauge : ∀ γ : Fin H.labelCount,
    GL (Fin (decomposition.bondDim (relabel γ))) ℂ
  /-- The paired two-site tensor is the exact conjugate of the one-site tensor,
  with no residual scalar phase, as in arXiv:1606.00608, Appendix C.4,
  lines 2053--2057. -/
  tensor_eq : ∀ (γ : Fin H.labelCount) (i : Fin D × Fin D),
    decomposition.tensor (relabel γ) i =
      (gauge γ : Matrix (Fin (decomposition.bondDim (relabel γ)))
        (Fin (decomposition.bondDim (relabel γ))) ℂ) *
      (cast (congrArg (MPOTensor D) (bondDim_eq γ)) (H.tensor γ)) i *
      (↑((gauge γ)⁻¹) : Matrix (Fin (decomposition.bondDim (relabel γ)))
        (Fin (decomposition.bondDim (relabel γ))) ℂ)

/-- The chosen two-site decomposition and relabelling determine the corresponding
multiplicity-spectrum comparison.

Source: arXiv:1606.00608, Appendix C.4, lines 2046--2058 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
noncomputable def TwoSiteMultiplicitySpectrum.toComparison
    {M : MPOTensor d D} {H : BNTAlgebraTensorClause M}
    (S : TwoSiteMultiplicitySpectrum H) :
    BNTMultiplicitySpectrumComparison H.algebraClause.positiveChi.chi
      H.traceScalars where
  oneDim := H.multiplicity
  oneEntry := H.weight
  oneTrace := fun α =>
    (BNTAlgebraTensorClause.traceScalars_traceScalar H α).symm
  twoDim := fun γ => S.decomposition.multiplicity (S.relabel γ)
  twoEntry := fun γ => S.decomposition.weight (S.relabel γ)
  spectrum_eq := S.spectrum_eq

/-- Individual summand weight in the two-site vertical product expansion of `M` into sector `γ`,
multiplying the one-site sector weights of `α`, `β` by the fusion entry `χ_{α β}^γ`. -/
private noncomputable def productEntry
    {M : MPOTensor d D} (H : BNTAlgebraTensorClause M) (γ : Fin H.labelCount)
    (r : Fin (Fintype.card
      (BNTProductMultiplicityIndex H.algebraClause.positiveChi.chi H.multiplicity γ))) : ℂ :=
  letI := Classical.decEq (Fin H.labelCount)
  let x := (Fintype.equivFin
    (BNTProductMultiplicityIndex H.algebraClause.positiveChi.chi H.multiplicity γ)).symm r
  H.weight x.1 x.2.2.1 * H.weight x.2.1 x.2.2.2.1 *
    H.algebraClause.positiveChi.chi.entry x.1 x.2.1 γ x.2.2.2.2

/-- Every summand weight `productEntry H γ r` is strictly positive, since the one-site sector
weights and fusion entries in `H` are positive. -/
private theorem productEntry_pos
    {M : MPOTensor d D} (H : BNTAlgebraTensorClause M) (γ : Fin H.labelCount)
    (r : Fin (Fintype.card
      (BNTProductMultiplicityIndex H.algebraClause.positiveChi.chi H.multiplicity γ))) :
    (0 : ℂ) < productEntry H γ r :=
  mul_pos
    (mul_pos (H.weight_pos _ _) (H.weight_pos _ _))
    (H.algebraClause.positiveChi.posEntries _ _ _ _)

/-- Each sector `γ` has at least one contributing product-multiplicity index, because the sum of
`productEntry H γ r` recovers the strictly positive trace scalar `H.traceScalars.traceScalar γ`. -/
private theorem productEntry_dim_pos
    {M : MPOTensor d D} (H : BNTAlgebraTensorClause M) (γ : Fin H.labelCount) :
    0 < Fintype.card
      (BNTProductMultiplicityIndex H.algebraClause.positiveChi.chi H.multiplicity γ) := by
  classical
  let chi := H.algebraClause.positiveChi.chi
  let productIndex := BNTProductMultiplicityIndex chi H.multiplicity γ
  let productEquiv : Fin (Fintype.card productIndex) ≃ productIndex :=
    (Fintype.equivFin productIndex).symm
  have hProductSum : ∑ r, productEntry H γ r = H.traceScalars.traceScalar γ := by
    change (∑ r, productEntry H γ r) =
      (verticalBNTTraceScalarFamily H.weight).traceScalar γ
    rw [H.algebraClause.idempotent_coefficient_form_ofChi γ]
    simp only [BNTLabelCoefficientFamily.ofChi_coeff]
    change (∑ r, productEntry H γ r) =
      ∑ α, ∑ β, chi.tracePowerCoeff α β γ 1 *
        ((∑ q, H.weight α q) * ∑ r, H.weight β r)
    rw [show (∑ r, productEntry H γ r) =
        ∑ x : productIndex,
          H.weight x.1 x.2.2.1 * H.weight x.2.1 x.2.2.2.1 *
            chi.entry x.1 x.2.1 γ x.2.2.2.2 by
      simpa only [productEntry, productEquiv, productIndex, chi] using
        productEquiv.sum_comp
          (fun x : productIndex ↦
            H.weight x.1 x.2.2.1 * H.weight x.2.1 x.2.2.2.1 *
              chi.entry x.1 x.2.1 γ x.2.2.2.2)]
    simp only [productIndex, BNTProductMultiplicityIndex,
      Fintype.sum_sigma, Fintype.sum_prod_type,
      DiagonalChiFamily.tracePowerCoeff, pow_one]
    refine Finset.sum_congr₂ fun α _ β _ ↦ ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    ring
  by_contra h
  have hzero : Fintype.card productIndex = 0 := Nat.eq_zero_of_not_pos h
  have hsumZero : ∑ r, productEntry H γ r = 0 := by
    have : IsEmpty (Fin (Fintype.card productIndex)) := Fin.isEmpty_iff.mpr hzero
    exact Finset.sum_eq_zero fun r _ ↦ isEmptyElim r
  have hTracePos : (0 : ℂ) < H.traceScalars.traceScalar γ := by
    change (0 : ℂ) < verticalMultiplicityTrace H.weight γ
    exact verticalMultiplicityTrace_pos H.multiplicity_pos H.weight_pos γ
  exact hTracePos.ne' (hProductSum.symm.trans hsumZero)

/-- Sector decomposition on the doubled physical index whose sector weights are the product
weights `productEntry H`, realizing the two-site vertical product of `M`. -/
private noncomputable def productSectorDecomp
    {M : MPOTensor d D} (H : BNTAlgebraTensorClause M) :
    MPSTensor.SectorDecomposition (Fin D × Fin D) := {
  basisCount := H.labelCount
  basisDim := H.bondDim
  basis := H.tensor
  sectors := {
    copies := fun γ ↦ Fintype.card
      (BNTProductMultiplicityIndex H.algebraClause.positiveChi.chi H.multiplicity γ)
    copies_pos := productEntry_dim_pos H
    weight := productEntry H
    weight_ne_zero := fun γ r ↦ (productEntry_pos H γ r).ne' }
}

/-- The two-site blocked vertical tensor `verticalTensor (M.blockOp 2)` has the same positive-length
matrix product vectors as the product sector decomposition `productSectorDecomp H`. -/
private theorem sameMPV₂Pos_verticalTensor_blockOp_two_productSectorDecomp
    {M : MPOTensor d D} (H : BNTAlgebraTensorClause M) :
    MPTensor.SameMPV₂Pos
      (verticalTensor (M.blockOp 2)) (productSectorDecomp H).toTensor := by
  classical
  let chi := H.algebraClause.positiveChi.chi
  let P := productSectorDecomp H
  have hBlockedExpansion : ∀ (L : ℕ), 0 < L →
      mpo (mulTensor (verticalTensor M) (verticalTensor M)) L =
        ∑ γ, P.coeff L γ • mpo (H.tensor γ) L := by
    intro L hL
    have hOne := mpo_eq_sum_of_coisometry_reconstruction
      H.weight H.tensor (verticalTensor M) H.verticalCoisometry
      H.coisometry H.reconstruction hL
    have hSecond :
        mpo (mulTensor (verticalTensor M) (verticalTensor M)) L =
          ∑ α, ∑ β,
            ((∑ q, H.weight α q ^ L) * (∑ r, H.weight β r ^ L)) •
              (mpo (H.tensor α) L *
                mpo (H.tensor β) L) := by
      rw [mpo_mulTensor, hOne]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro α _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hProduct (α β : Fin H.labelCount) :
        mpo (H.tensor α) L * mpo (H.tensor β) L =
          ∑ γ, chi.tracePowerCoeff α β γ L • mpo (H.tensor γ) L := by
      change H.operators.operator L α * H.operators.operator L β =
        ∑ γ, chi.tracePowerCoeff α β γ L • H.operators.operator L γ
      simpa only [chi, BNTLabelCoefficientFamily.ofChi_coeff,
        BNTAlgebraTensorClause.operators,
        ← H.algebraClause.positiveChi.tracePower L hL] using
          H.algebraClause.sameLengthProduct L hL α β
    rw [hSecond]
    simp_rw [hProduct, Finset.smul_sum, smul_smul]
    calc
      (∑ α, ∑ β, ∑ γ,
          (((∑ q, H.weight α q ^ L) *
            (∑ r, H.weight β r ^ L)) *
            chi.tracePowerCoeff α β γ L) •
              mpo (H.tensor γ) L) =
          ∑ α, ∑ γ, ∑ β,
            (((∑ q, H.weight α q ^ L) *
              (∑ r, H.weight β r ^ L)) *
              chi.tracePowerCoeff α β γ L) •
                mpo (H.tensor γ) L := by
        apply Finset.sum_congr rfl
        intro α _
        rw [Finset.sum_comm]
      _ = ∑ γ, ∑ α, ∑ β,
            (((∑ q, H.weight α q ^ L) *
              (∑ r, H.weight β r ^ L)) *
              chi.tracePowerCoeff α β γ L) •
                mpo (H.tensor γ) L := by
        rw [Finset.sum_comm]
      _ = ∑ γ, (∑ α, ∑ β,
            ((∑ q, H.weight α q ^ L) *
              (∑ r, H.weight β r ^ L)) *
              chi.tracePowerCoeff α β γ L) •
                mpo (H.tensor γ) L := by
        apply Finset.sum_congr rfl
        intro γ _
        symm
        calc
          (∑ α, ∑ β,
              ((∑ q, H.weight α q ^ L) *
                (∑ r, H.weight β r ^ L)) *
                chi.tracePowerCoeff α β γ L) •
              mpo (H.tensor γ) L =
            ∑ α, (∑ β,
              ((∑ q, H.weight α q ^ L) *
                (∑ r, H.weight β r ^ L)) *
                chi.tracePowerCoeff α β γ L) •
              mpo (H.tensor γ) L := by
                exact map_sum
                  ((smulAddHom ℂ
                    (Matrix (Fin L → Fin D) (Fin L → Fin D) ℂ)).flip
                      (mpo (H.tensor γ) L))
                  (fun α ↦ ∑ β,
                    ((∑ q, H.weight α q ^ L) *
                      (∑ r, H.weight β r ^ L)) *
                      chi.tracePowerCoeff α β γ L)
                  Finset.univ
          _ = ∑ α, ∑ β,
              (((∑ q, H.weight α q ^ L) *
                (∑ r, H.weight β r ^ L)) *
                chi.tracePowerCoeff α β γ L) •
              mpo (H.tensor γ) L := by
                apply Finset.sum_congr rfl
                intro α _
                exact map_sum
                  ((smulAddHom ℂ
                    (Matrix (Fin L → Fin D) (Fin L → Fin D) ℂ)).flip
                      (mpo (H.tensor γ) L))
                  (fun β ↦ ((∑ q, H.weight α q ^ L) *
                    (∑ r, H.weight β r ^ L)) *
                    chi.tracePowerCoeff α β γ L)
                  Finset.univ
      _ = ∑ γ, P.coeff L γ • mpo (H.tensor γ) L := by
        apply Finset.sum_congr rfl
        intro γ _
        congr 1
        change (∑ α, ∑ β,
            ((∑ q, H.weight α q ^ L) *
              (∑ r, H.weight β r ^ L)) *
              chi.tracePowerCoeff α β γ L) =
          ∑ r, productEntry H γ r ^ L
        rw [show (∑ r, productEntry H γ r ^ L) =
            ∑ x : BNTProductMultiplicityIndex chi H.multiplicity γ,
              (H.weight x.1 x.2.2.1 * H.weight x.2.1 x.2.2.2.1 *
                chi.entry x.1 x.2.1 γ x.2.2.2.2) ^ L by
          simpa only [productEntry, chi] using
            (Fintype.equivFin
              (BNTProductMultiplicityIndex chi H.multiplicity γ)).symm.sum_comp
              (fun x : BNTProductMultiplicityIndex chi H.multiplicity γ ↦
                (H.weight x.1 x.2.2.1 * H.weight x.2.1 x.2.2.2.1 *
                  chi.entry x.1 x.2.1 γ x.2.2.2.2) ^ L)]
        simp only [BNTProductMultiplicityIndex,
          Fintype.sum_sigma, Fintype.sum_prod_type,
          DiagonalChiFamily.tracePowerCoeff, mul_pow]
        refine Finset.sum_congr₂ fun α _ β _ ↦ ?_
        rw [mul_assoc, Fintype.sum_mul_sum, Fintype.sum_mul_sum]
        refine Finset.sum_congr₂ fun q _ r _ ↦ ?_
        rw [Finset.mul_sum]
        ring_nf
  intro L hL σ
  let ket : Fin L → Fin D := fun l ↦ (σ l).1
  let bra : Fin L → Fin D := fun l ↦ (σ l).2
  have hEntry := congrFun (congrFun (hBlockedExpansion L hL) ket) bra
  rw [← mpv_pair (mulTensor (verticalTensor M) (verticalTensor M)) ket bra] at hEntry
  simp only [Matrix.sum_apply, Matrix.smul_apply, ← mpv_pair, smul_eq_mul] at hEntry
  exact (sameMPV_verticalTensor_blockOp_two_mulTensor M L σ).trans
    (hEntry.trans (P.mpv_toTensor_eq_sum_coeff σ).symm)

/-- Mutual block-phase matching between two bases of pairwise non-gauge-phase-equivalent normal
tensors induces a bijection between their sector index sets preserving phase equivalence. -/
private theorem exists_bnt_sector_equiv_and_phase
    {M : MPOTensor d D} (H : BNTAlgebraTensorClause M)
    (D₂ : CPSVVerticalDecomposition (M.blockOp 2))
    (hForwardMatch : ∀ γ : Fin H.labelCount,
      ∃ δ : Fin D₂.labelCount,
        MPSTensor.MPVBlockPhaseEquiv (H.tensor γ) (D₂.tensor δ))
    (hReverseMatch : ∀ δ : Fin D₂.labelCount,
      ∃ γ : Fin H.labelCount,
        MPSTensor.MPVBlockPhaseEquiv (D₂.tensor δ) (H.tensor γ)) :
    ∃ sigma : Fin H.labelCount ≃ Fin D₂.labelCount,
      ∀ γ : Fin H.labelCount,
        MPSTensor.MPVBlockPhaseEquiv (H.tensor γ) (D₂.tensor (sigma γ)) := by
  have : ∀ γ, NeZero (H.bondDim γ) := fun γ ↦
    ⟨(H.isBasisOfNormalTensors.blocks_dim_pos γ).ne'⟩
  have : ∀ δ, NeZero (D₂.bondDim δ) := fun δ ↦
    ⟨(D₂.isBasisOfNormalTensors.blocks_dim_pos δ).ne'⟩
  choose f hfPhase using hForwardMatch
  choose q hqPhase using hReverseMatch
  have hfInjective : Function.Injective f := by
    intro γ₁ γ₂ hEq
    by_contra hNe
    have h₂ : MPSTensor.MPVBlockPhaseEquiv (H.tensor γ₂) (D₂.tensor (f γ₁)) := by
      rw [hEq]
      exact hfPhase γ₂
    have hPhase := (hfPhase γ₁).trans h₂.symm
    obtain ⟨hDim, hGauge⟩ :=
      hPhase.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
        (H.isBasisOfNormalTensors.blocks_normal γ₁)
        (H.isBasisOfNormalTensors.blocks_normal γ₂)
    exact H.isBasisOfNormalTensors.blocks_not_gaugePhaseEquiv γ₁ γ₂ hNe hDim hGauge
  have hqInjective : Function.Injective q := by
    intro δ₁ δ₂ hEq
    by_contra hNe
    have h₂ : MPSTensor.MPVBlockPhaseEquiv (D₂.tensor δ₂) (H.tensor (q δ₁)) := by
      rw [hEq]
      exact hqPhase δ₂
    have hPhase := (hqPhase δ₁).trans h₂.symm
    obtain ⟨hDim, hGauge⟩ :=
      hPhase.dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
        (D₂.isBasisOfNormalTensors.blocks_normal δ₁)
        (D₂.isBasisOfNormalTensors.blocks_normal δ₂)
    exact D₂.isBasisOfNormalTensors.blocks_not_gaugePhaseEquiv δ₁ δ₂ hNe hDim hGauge
  have hCard : Fintype.card (Fin H.labelCount) = Fintype.card (Fin D₂.labelCount) :=
    Nat.le_antisymm (Fintype.card_le_of_injective f hfInjective)
      (Fintype.card_le_of_injective q hqInjective)
  have hfBijective : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfInjective, hCard⟩
  exact ⟨Equiv.ofBijective f hfBijective, hfPhase⟩

/-- Relabeling the sector expansion of `Q` along the phase-matching bijection `sigma` identifies
the two-site MPV state of `productSectorDecomp H` with a phase-weighted sum over `H.tensor`
for all positive chain lengths. -/
private theorem eventually_mpvState_sum_eq_of_phase
    {M : MPOTensor d D} (H : BNTAlgebraTensorClause M)
    (D₂ : CPSVVerticalDecomposition (M.blockOp 2))
    (Q : MPSTensor.SectorDecomposition (Fin D × Fin D))
    (hQCount : Q.basisCount = D₂.labelCount)
    (hQDecomp : ∀ (L : ℕ) (σ : Fin L → Fin D × Fin D),
      Q.toTensor.mpv σ = ∑ δ : Fin D₂.labelCount,
        Q.coeff L (Fin.cast hQCount.symm δ) * (D₂.tensor δ).mpv σ)
    (hPQ : MPTensor.SameMPV₂Pos (productSectorDecomp H).toTensor Q.toTensor)
    (sigma : Fin H.labelCount ≃ Fin D₂.labelCount)
    (zeta : Fin H.labelCount → ℂ)
    (hzetaMPV : ∀ (γ : Fin H.labelCount) (N : ℕ), 0 < N →
      ∀ σ : Fin N → Fin D × Fin D,
        MPTensor.mpv (D₂.tensor (sigma γ)) σ =
          zeta γ ^ N * MPTensor.mpv (H.tensor γ) σ) :
    ∀ᶠ L in atTop,
      ∑ γ : Fin H.labelCount,
          (productSectorDecomp H).coeff L γ •
            MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L =
        ∑ γ : Fin H.labelCount,
          (zeta γ ^ L * Q.coeff L (Fin.cast hQCount.symm (sigma γ))) •
            MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L := by
  refine Filter.eventually_atTop.mpr ⟨1, ?_⟩
  intro L hL
  have hLPos : 0 < L := Nat.zero_lt_of_lt hL
  have hPState : MPSTensor.mpvState (α := Fin D × Fin D) (productSectorDecomp H).toTensor L =
      ∑ γ : Fin H.labelCount, (productSectorDecomp H).coeff L γ •
        MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L := by
    refine MPSTensor.mpvState_eq_sum_of_decomp (α := Fin D × Fin D)
      (productSectorDecomp H).toTensor H.tensor (N := L)
      ((productSectorDecomp H).coeff L) ?_
    intro σ
    exact (productSectorDecomp H).mpv_toTensor_eq_sum_coeff σ
  have hQState : MPSTensor.mpvState (α := Fin D × Fin D) Q.toTensor L =
      ∑ δ : Fin D₂.labelCount, Q.coeff L (Fin.cast hQCount.symm δ) •
        MPSTensor.mpvState (α := Fin D × Fin D) (D₂.tensor δ) L := by
    refine MPSTensor.mpvState_eq_sum_of_decomp (α := Fin D × Fin D)
      Q.toTensor D₂.tensor (N := L) (fun δ ↦ Q.coeff L (Fin.cast hQCount.symm δ)) ?_
    intro σ
    exact hQDecomp L σ
  have hPQState : MPSTensor.mpvState (α := Fin D × Fin D) (productSectorDecomp H).toTensor L =
      MPSTensor.mpvState (α := Fin D × Fin D) Q.toTensor L := by
    apply PiLp.ext
    intro σ
    simpa [MPSTensor.mpvState_apply] using hPQ L hLPos σ
  have hQSubst :
      (∑ δ : Fin D₂.labelCount, Q.coeff L (Fin.cast hQCount.symm δ) •
          MPSTensor.mpvState (α := Fin D × Fin D) (D₂.tensor δ) L) =
        ∑ γ : Fin H.labelCount,
          (zeta γ ^ L * Q.coeff L (Fin.cast hQCount.symm (sigma γ))) •
            MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L := by
    calc
      (∑ δ : Fin D₂.labelCount, Q.coeff L (Fin.cast hQCount.symm δ) •
          MPSTensor.mpvState (α := Fin D × Fin D) (D₂.tensor δ) L) =
        ∑ δ : Fin D₂.labelCount,
          (zeta (sigma.symm δ) ^ L * Q.coeff L (Fin.cast hQCount.symm δ)) •
            MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor (sigma.symm δ)) L := by
          apply Finset.sum_congr rfl
          intro δ _
          have hMpvState : MPSTensor.mpvState (α := Fin D × Fin D) (D₂.tensor δ) L =
            zeta (sigma.symm δ) ^ L •
              MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor (sigma.symm δ)) L := by
            apply PiLp.ext
            intro σ
            have hMpv := hzetaMPV (sigma.symm δ) L hLPos σ
            rw [sigma.apply_symm_apply δ] at hMpv
            simpa only [MPSTensor.mpvState_apply, PiLp.smul_apply, smul_eq_mul] using hMpv
          rw [hMpvState, smul_smul]
          congr 1
          ring
      _ = ∑ γ : Fin H.labelCount,
          (zeta γ ^ L * Q.coeff L (Fin.cast hQCount.symm (sigma γ))) •
            MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L := by
          simpa only [Equiv.apply_symm_apply] using
            (Equiv.sum_comp sigma.symm
              (fun γ : Fin H.labelCount ↦
                (zeta γ ^ L * Q.coeff L (Fin.cast hQCount.symm (sigma γ))) •
                  MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L))
  calc
    ∑ γ, (productSectorDecomp H).coeff L γ •
        MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L =
        MPSTensor.mpvState (α := Fin D × Fin D) (productSectorDecomp H).toTensor L :=
      hPState.symm
    _ = MPSTensor.mpvState (α := Fin D × Fin D) Q.toTensor L := hPQState
    _ = ∑ δ, Q.coeff L (Fin.cast hQCount.symm δ) •
        MPSTensor.mpvState (α := Fin D × Fin D) (D₂.tensor δ) L := hQState
    _ = ∑ γ, (zeta γ ^ L * Q.coeff L (Fin.cast hQCount.symm (sigma γ))) •
        MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L := hQSubst

/-- A unimodular complex scalar `z` satisfying `p L = z ^ L * q L` for strictly positive real
sequences `p, q` at all sufficiently large lengths `L` must equal `1`. -/
private theorem complex_eq_one_of_norm_eq_one_of_pos_pow_ratio
    {z : ℂ} {p q : ℕ → ℂ} {L₀ : ℕ}
    (hzNorm : ‖z‖ = 1)
    (hpPos : ∀ L, (0 : ℂ) < p L)
    (hqPos : ∀ L, (0 : ℂ) < q L)
    (hCoeff : ∀ L, L₀ ≤ L → p L = z ^ L * q L) :
    z = 1 := by
  let L := max L₀ 1
  have hL : L₀ ≤ L := le_max_left _ _
  have hCoeffL := hCoeff L hL
  have hCoeffSucc := hCoeff (L + 1) (by omega)
  have hCross : z * (p L * q (L + 1)) = p (L + 1) * q L := by
    rw [hCoeffL, hCoeffSucc]
    ring
  have hPosFactor : (0 : ℂ) < p L * q (L + 1) := mul_pos (hpPos L) (hqPos (L + 1))
  have hPosRight : (0 : ℂ) < p (L + 1) * q L := mul_pos (hpPos (L + 1)) (hqPos L)
  have hzPos : (0 : ℂ) < z := by
    apply pos_of_mul_pos_left
    · rw [hCross]
      exact hPosRight
    · exact hPosFactor.le
  obtain ⟨hzRePos, hzIm⟩ := Complex.pos_iff.mp hzPos
  have hzEqReal : (z.re : ℂ) = z :=
    Complex.ext (Complex.ofReal_re z.re) (by rw [Complex.ofReal_im]; exact hzIm)
  have hRealOne : z.re = 1 := by
    rw [← hzEqReal, Complex.norm_real, Real.norm_of_nonneg hzRePos.le] at hzNorm
    exact hzNorm
  rw [← hzEqReal, hRealOne]
  norm_num

/-- The tensor-attached BNT algebra clause determines the two-site multiplicity
spectrum together with exact invertible gauges of the paired normal tensors.

The chosen one-site tensors and multiplicity entries are exactly those stored
in `H`.  No renormalization maps or pre-existing one-site/two-site sector
correspondence are assumed: full support of the two positive vertical
decompositions derives the sector relabelling, and eventual BNT linear
independence derives the power-sum equality.

Source: arXiv:1606.00608, Theorem 4.14(ii) and Appendix C.4, lines 2046--2058
of `Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
noncomputable def toTwoSiteExactSectorGauge
    {M : MPOTensor d D} (H : BNTAlgebraTensorClause M)
    (hCanonical : MPTensor.IsCanonicalForm M)
    (hM : IsMPDO M) :
    TwoSiteExactSectorGauge H := by
  classical
  let chi := H.algebraClause.positiveChi.chi
  let P := productSectorDecomp H
  have hPBlocked : MPTensor.SameMPV₂Pos
      (verticalTensor (M.blockOp 2)) P.toTensor :=
    sameMPV₂Pos_verticalTensor_blockOp_two_productSectorDecomp H
  let D₂ : CPSVVerticalDecomposition (M.blockOp 2) := Classical.choice
    ((isCanonicalForm_blockOp hCanonical 2 (by omega)).hasVerticalBNTGroupingInputs
      (M.blockOp 2) (hM.blockOp 2 (by omega))).exists_cpsvVerticalDecomposition
  let Q : MPSTensor.SectorDecomposition (Fin D × Fin D) := {
    basisCount := D₂.labelCount
    basisDim := D₂.bondDim
    basis := D₂.tensor
    sectors := {
      copies := D₂.multiplicity
      copies_pos := D₂.multiplicity_pos
      weight := D₂.weight
      weight_ne_zero := fun γ r ↦ (D₂.weight_pos γ r).ne' }
  }
  have hQAssembly : MPTensor.SameMPV₂Pos Q.toTensor
      (verticalAssembledTensor D₂.bondDim D₂.multiplicity
        D₂.weight D₂.tensor) := by
    apply sameMPV₂Pos_toTensorFromBlocks_verticalAssembledTensor_of_equiv
      Q.flatWeight Q.flatBasis D₂.multiplicity D₂.weight D₂.tensor
      Q.flatIndexEquiv.symm
    · intro k
      rfl
    · intro k N hN σ
      rfl
  have hQBlocked : MPTensor.SameMPV₂Pos
      (verticalTensor (M.blockOp 2)) Q.toTensor :=
    (sameMPV₂Pos_of_coisometry_reconstruction_bond
      (verticalTensor (M.blockOp 2))
      (verticalAssembledTensor D₂.bondDim D₂.multiplicity
        D₂.weight D₂.tensor)
      D₂.verticalCoisometry D₂.coisometry D₂.reconstruction).trans
        hQAssembly.symm
  have hPBNT : MPSTensor.IsBasisOfNormalTensors P.toTensor
      (fun γ ↦ ⟨H.bondDim γ, H.tensor γ⟩) := {
    blocks_normal := H.isBasisOfNormalTensors.blocks_normal
    spans_mpv := fun L _ ↦
      ⟨P.coeff L, fun σ ↦ P.mpv_toTensor_eq_sum_coeff σ⟩
    eventually_li := H.isBasisOfNormalTensors.eventually_li
  }
  have hD₂BNTOnP : MPSTensor.IsBasisOfNormalTensors P.toTensor
      (fun δ ↦ ⟨D₂.bondDim δ, D₂.tensor δ⟩) :=
    D₂.isBasisOfNormalTensors.of_sameMPV₂Pos hPBlocked
  have hHBNTOnQ : MPSTensor.IsBasisOfNormalTensors Q.toTensor
      (fun γ ↦ ⟨H.bondDim γ, H.tensor γ⟩) :=
    hPBNT.of_sameMPV₂Pos (hPBlocked.symm.trans hQBlocked)
  have : ∀ γ : Fin P.basisCount, NeZero (P.basisDim γ) := fun γ ↦
    ⟨(H.isBasisOfNormalTensors.blocks_dim_pos γ).ne'⟩
  have : ∀ δ : Fin Q.basisCount, NeZero (Q.basisDim δ) := fun δ ↦
    ⟨(D₂.isBasisOfNormalTensors.blocks_dim_pos δ).ne'⟩
  have : ∀ γ, NeZero (H.bondDim γ) := fun γ ↦
    ⟨(H.isBasisOfNormalTensors.blocks_dim_pos γ).ne'⟩
  have : ∀ δ, NeZero (D₂.bondDim δ) := fun δ ↦
    ⟨(D₂.isBasisOfNormalTensors.blocks_dim_pos δ).ne'⟩
  have hSigmaEx := exists_bnt_sector_equiv_and_phase H D₂
    (fun γ ↦ P.exists_phase_match_of_isBasisOfNormalTensors
      D₂.tensor H.isBasisOfNormalTensors.blocks_normal
      H.isBasisOfNormalTensors.blocks_not_gaugePhaseEquiv
      D₂.isBasisOfNormalTensors.blocks_normal hD₂BNTOnP γ)
    (fun δ ↦ Q.exists_phase_match_of_isBasisOfNormalTensors
      H.tensor D₂.isBasisOfNormalTensors.blocks_normal
      D₂.isBasisOfNormalTensors.blocks_not_gaugePhaseEquiv
      H.isBasisOfNormalTensors.blocks_normal hHBNTOnQ δ)
  let sigma : Fin H.labelCount ≃ Fin D₂.labelCount := Classical.choose hSigmaEx
  have hSigmaPhase : ∀ γ : Fin H.labelCount,
      MPSTensor.MPVBlockPhaseEquiv (H.tensor γ) (D₂.tensor (sigma γ)) :=
    Classical.choose_spec hSigmaEx
  have hGaugeExists : ∀ γ : Fin H.labelCount,
      ∃ hdim : H.bondDim γ = D₂.bondDim (sigma γ),
        MPTensor.GaugePhaseEquiv
          (cast (congrArg (MPOTensor D) hdim) (H.tensor γ))
          (D₂.tensor (sigma γ)) := fun γ ↦
    (hSigmaPhase γ).dim_eq_and_gaugePhaseEquiv_of_isNormalTensor
      (H.isBasisOfNormalTensors.blocks_normal γ)
      (D₂.isBasisOfNormalTensors.blocks_normal (sigma γ))
  choose hdim hGaugePhase using hGaugeExists
  choose gauge zeta hzetaNe hTensor using hGaugePhase
  have hzetaMPV : ∀ (γ : Fin H.labelCount) (N : ℕ), 0 < N →
      ∀ σ : Fin N → Fin D × Fin D,
        MPTensor.mpv (D₂.tensor (sigma γ)) σ =
          zeta γ ^ N * MPTensor.mpv (H.tensor γ) σ := by
    intro γ N _hN σ
    rw [MPSTensor.mpv_eq_pow_mul_of_gaugePhase
      (A := cast (congrArg (MPOTensor D) (hdim γ)) (H.tensor γ))
      (B := D₂.tensor (sigma γ)) (gauge γ) (zeta γ) (hTensor γ) N σ,
      MPSTensor.mpv_cast_dim (hdim γ) (H.tensor γ) N σ]
  have hzetaNorm : ∀ γ, ‖zeta γ‖ = 1 := by
    intro γ
    have hHH : Tendsto
        (fun N ↦ ‖MPTensor.mpvOverlap (α := Fin D × Fin D)
          (H.tensor γ) (H.tensor γ) N‖) atTop (nhds (1 : ℝ)) := by
      simpa using (H.isBasisOfNormalTensors.blocks_normal γ).selfOverlap_tendsto_one.norm
    have hDD : Tendsto
        (fun N ↦ ‖MPTensor.mpvOverlap (α := Fin D × Fin D)
          (D₂.tensor (sigma γ)) (D₂.tensor (sigma γ)) N‖)
        atTop (nhds (1 : ℝ)) := by
      simpa using
        (D₂.isBasisOfNormalTensors.blocks_normal (sigma γ)).selfOverlap_tendsto_one.norm
    exact MPSTensor.norm_eq_one_of_selfOverlap_scale_pos hHH hDD
      (MPSTensor.mpvOverlap_self_scale_of_mpv_eq_pow_mul_pos (hzetaMPV γ))
  let a : ℕ → Fin H.labelCount → ℂ := fun L γ ↦ P.coeff L γ
  let b : ℕ → Fin H.labelCount → ℂ := fun L γ ↦ zeta γ ^ L * Q.coeff L (sigma γ)
  have hLI : ∀ᶠ L in atTop,
      LinearIndependent ℂ
        (fun γ : Fin H.labelCount ↦
          MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L) := by
    obtain ⟨L₀, hL₀⟩ := H.isBasisOfNormalTensors.eventually_li
    exact Filter.eventually_atTop.mpr ⟨L₀ + 1, fun L hL ↦ hL₀ L (by omega)⟩
  have hStateExpansionEq : ∀ᶠ L in atTop,
      ∑ γ : Fin H.labelCount,
          a L γ • MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L =
        ∑ γ : Fin H.labelCount,
          b L γ • MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L :=
    eventually_mpvState_sum_eq_of_phase H D₂ Q rfl
      (fun L σ ↦ Q.mpv_toTensor_eq_sum_coeff σ)
      (hPBlocked.symm.trans hQBlocked) sigma zeta hzetaMPV
  have hCoeff : ∀ᶠ L in atTop, ∀ γ : Fin H.labelCount, a L γ = b L γ :=
    MPSTensor.coefficient_eventually_eq_of_eventually_linearIndependent
      (v := fun L γ ↦ MPSTensor.mpvState (α := Fin D × Fin D) (H.tensor γ) L)
      (a := a) (b := b) hLI hStateExpansionEq
  let hCoeffWitness := Filter.eventually_atTop.mp hCoeff
  let L₀ := Classical.choose hCoeffWitness
  have hCoeffAfter : ∀ L, L₀ ≤ L → ∀ γ : Fin H.labelCount,
      a L γ = b L γ := Classical.choose_spec hCoeffWitness
  have hPCoeffPos : ∀ γ L, (0 : ℂ) < P.coeff L γ := fun γ L ↦
    Finset.sum_pos (fun r _ ↦ pow_pos (productEntry_pos H γ r) L)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, productEntry_dim_pos H γ⟩⟩)
  have hQCoeffPos : ∀ δ L, (0 : ℂ) < Q.coeff L δ := fun δ L ↦
    Finset.sum_pos (fun r _ ↦ pow_pos (D₂.weight_pos δ r) L)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, D₂.multiplicity_pos δ⟩⟩)
  have hzetaOne : ∀ γ, zeta γ = 1 := fun γ ↦
    complex_eq_one_of_norm_eq_one_of_pos_pow_ratio (hzetaNorm γ)
      (hPCoeffPos γ) (hQCoeffPos (sigma γ)) (fun L hL ↦ hCoeffAfter L hL γ)
  have hSectorSameMPV : ∀ γ : Fin H.labelCount,
      MPTensor.SameMPV₂Pos (H.tensor γ) (D₂.tensor (sigma γ)) := by
    intro γ L hL σ
    have hMpv := hzetaMPV γ L hL σ
    change (D₂.tensor (sigma γ)).mpv σ = zeta γ ^ L * (H.tensor γ).mpv σ at hMpv
    rw [hzetaOne γ, one_pow, one_mul] at hMpv
    exact hMpv.symm
  have hPowerSums : ∀ γ : Fin H.labelCount, ∀ L : ℕ, L₀ < L →
      (∑ r, D₂.weight (sigma γ) r ^ L) =
        ∑ x : BNTProductMultiplicityIndex chi H.multiplicity γ,
          (H.weight x.1 x.2.2.1 * H.weight x.2.1 x.2.2.2.1 *
            chi.entry x.1 x.2.1 γ x.2.2.2.2) ^ L := by
    intro γ L hL
    have hCoeffL := hCoeffAfter L (le_of_lt hL) γ
    dsimp only [a, b] at hCoeffL
    rw [hzetaOne γ, one_pow, one_mul] at hCoeffL
    change (∑ r, productEntry H γ r ^ L) = (∑ r, D₂.weight (sigma γ) r ^ L) at hCoeffL
    rw [← hCoeffL]
    simpa only [productEntry, chi] using
      (Fintype.equivFin (BNTProductMultiplicityIndex chi H.multiplicity γ)).symm.sum_comp
        (fun x : BNTProductMultiplicityIndex chi H.multiplicity γ ↦
          (H.weight x.1 x.2.2.1 * H.weight x.2.1 x.2.2.2.1 *
            chi.entry x.1 x.2.1 γ x.2.2.2.2) ^ L)
  let comparison :=
    BNTMultiplicitySpectrumComparison.ofEventuallyEqualPowerSums
      chi H.traceScalars H.algebraClause.positiveChi.posEntries
      H.multiplicity H.weight H.weight_pos
      (fun α ↦ (BNTAlgebraTensorClause.traceScalars_traceScalar H α).symm)
      (fun γ ↦ D₂.multiplicity (sigma γ))
      (fun γ r ↦ D₂.weight (sigma γ) r)
      (fun γ r ↦ D₂.weight_pos (sigma γ) r)
      hPowerSums
  exact {
    decomposition := D₂
    relabel := sigma
    sector_sameMPV := hSectorSameMPV
    spectrum_eq := by
      intro γ
      have hSpectrum := comparison.spectrum_eq γ
      dsimp only [comparison,
        BNTMultiplicitySpectrumComparison.ofEventuallyEqualPowerSums] at hSpectrum
      convert hSpectrum using 1 <;> rfl
    bondDim_eq := hdim
    gauge := gauge
    tensor_eq := by
      intro γ i
      have hExact := hTensor γ i
      rw [hzetaOne γ, one_smul] at hExact
      exact hExact }

/-- The exact sector gauges determine the two-site multiplicity spectrum under
literal CPSV canonical form.

Source: arXiv:1606.00608, Appendix C.4, lines 2046--2058 of
`Papers/1606.00608/MPDO-22-12-17-2.tex`. -/
noncomputable def toTwoSiteMultiplicitySpectrum
    {M : MPOTensor d D} (H : BNTAlgebraTensorClause M)
    (hCanonical : MPTensor.IsCanonicalForm M)
    (hM : IsMPDO M) :
    TwoSiteMultiplicitySpectrum H :=
  (H.toTwoSiteExactSectorGauge hCanonical hM).toTwoSiteMultiplicitySpectrum


end BNTAlgebraTensorClause

end MPOTensor
end

end

section

open scoped Matrix ComplexOrder

noncomputable section

namespace MPOTensor

namespace BNTAlgebraTensorClause.TwoSiteExactSectorGauge

variable {d D : ℕ} {M : MPOTensor d D} {H : BNTAlgebraTensorClause M}

/-- A positive scalar Gram identity normalizes an exact sector gauge to a
unitary matrix with the same conjugation action.

Source: arXiv:1606.00608, Proposition 4.13, lines 1903--1908, applied at
Appendix C.4, lines 2053--2057. -/
theorem exists_unitary_sector_conjugacy_of_gauge_gram_eq_pos_smul_one
    (S : TwoSiteExactSectorGauge H) (γ : Fin H.labelCount)
    (ω : ℝ) (hω : 0 < ω)
    (hGram :
      (S.gauge γ : Matrix (Fin (S.decomposition.bondDim (S.relabel γ)))
          (Fin (S.decomposition.bondDim (S.relabel γ))) ℂ)ᴴ * S.gauge γ =
        (ω : ℂ) • 1) :
    ∃ U : Matrix.unitaryGroup
        (Fin (S.decomposition.bondDim (S.relabel γ))) ℂ,
      ∀ i : Fin D × Fin D,
        S.decomposition.tensor (S.relabel γ) i =
          (U : Matrix (Fin (S.decomposition.bondDim (S.relabel γ)))
            (Fin (S.decomposition.bondDim (S.relabel γ))) ℂ) *
          (cast (congrArg (MPOTensor D) (S.bondDim_eq γ))
            (H.tensor γ)) i *
          (U : Matrix (Fin (S.decomposition.bondDim (S.relabel γ)))
            (Fin (S.decomposition.bondDim (S.relabel γ))) ℂ)ᴴ := by
  let U : Matrix.unitaryGroup
      (Fin (S.decomposition.bondDim (S.relabel γ))) ℂ :=
    ⟨(Real.sqrt ω : ℂ)⁻¹ •
        (S.gauge γ : Matrix (Fin (S.decomposition.bondDim (S.relabel γ)))
          (Fin (S.decomposition.bondDim (S.relabel γ))) ℂ),
      Matrix.smul_mem_unitaryGroup_of_conjTranspose_mul_self_eq_smul_one
        hω hGram⟩
  refine ⟨U, fun i ↦ ?_⟩
  rw [S.tensor_eq γ i]
  simpa [U] using
    (Matrix.normalized_conj_eq_conj_inv_of_gram_eq_smul_one
      ((cast (congrArg (MPOTensor D) (S.bondDim_eq γ))
        (H.tensor γ)) i) (S.gauge γ) hω hGram).symm

end BNTAlgebraTensorClause.TwoSiteExactSectorGauge

end MPOTensor
end

end
