/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.RFPCharacterization
public import TNLean.MPS.MPDO.Coefficients.VerticalTransportCoefficientCovariance
import TNLean.MPS.Operator.PairAlphabet
import TNLean.MPS.CanonicalForm.NormalBlocks.Blocking
import TNLean.MPS.CanonicalForm.PhysicalReindex
import TNLean.MPS.MPDO.Vertical.ReversibleChannels
import TNLean.MPS.MPDO.RFP.EndpointRecovery
import TNLean.MPS.MPDO.Vertical.VerticalCanonicalForm
import QICLean.Algebra.Polynomial.TailPowerSumUniqueness

/-!
# Rigidity of positive fusion spectra under blocking

The question after arXiv:1606.00608, Theorem 4.14, concerns the coefficients
of the normal tensors in a vertical canonical form. Independence of a BNT
is only eventual, and one can block the physical tensor before taking its
vertical form.

A positive trace-power presentation determines the whole multiset of roots
from the tail. In particular the comparison of coefficients under explicit
vertical transport holds at *every* positive length. For physical blocking
the all-insertion channels of Definition 4.1 give a matching with scale one.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder
open MPTensor MPSTensor

namespace MPOTensor

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {d D D' : ℕ} {M : MPTensor (ι × ι) (Fin D)} {N : MPTensor (κ × κ) (Fin D')}

namespace BNTAlgebraTensorClause

/-- Eventual independence for the actual operators carried by a tensor-attached clause. -/
theorem exists_linearIndependentAt (H : BNTAlgebraTensorClause M) :
    ∃ L₀, ∀ L > L₀, H.operators.LinearIndependentAt L := by
  obtain ⟨L₀, h⟩ := H.isBasisOfNormalTensors.eventually_li
  refine ⟨L₀, fun L hL ↦ ?_⟩
  have hli : LinearIndependent ℂ (fun a ↦ mpvState (H.tensor a) L) := h L hL
  change LinearIndependent ℂ (fun a ↦ mpo (H.tensor a) L)
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  apply hli c
  ext w
  have hw := congrArg (fun A ↦ A (fun k ↦ (w k).1) (fun k ↦ (w k).2)) hc
  simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    mpvState_apply, mpv_eq_mpo, WithLp.ofLp_zero, Pi.zero_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.zero_apply] using hw

/-- Under explicit vertical transport, every fusion spectrum, with multiplicities,
transforms by the corresponding quotient of the three scales. -/
theorem chi_eq_of_explicitVerticalTransport
    {Λ : Type*} [Fintype Λ] {O : ℕ → Type*} [∀ L, Ring (O L)] [∀ L, Algebra ℂ (O L)]
    {op : BNTLabelOperatorFamily Λ O} {C : BNTLabelCoefficientFamily Λ}
    (K : BNTAlgebraTensorClause N) (H : PositiveBNTLabelChiTracePowerForm C)
    (hp : op.HasSameLengthProductForm C)
    (T : BNTLabelOperatorFamily.ExplicitVerticalTransport op K.operators)
    (a b c : Fin K.labelCount) :
    (↑(List.ofFn (K.algebraClause.positiveChi.chi.entry a b c)) : Multiset ℂ) =
      ↑(List.ofFn fun j ↦ (T.scale a * T.scale b / T.scale c) *
        H.chi.entry (T.labelEquiv a) (T.labelEquiv b)
          (T.labelEquiv c) j) := by
  obtain ⟨L₀, hli⟩ := K.exists_linearIndependentAt
  have hs := div_ne_zero (mul_ne_zero (T.scale_ne_zero a) (T.scale_ne_zero b))
    (T.scale_ne_zero c)
  refine Multiset.eq_of_notMem_zero_of_forall_sum_map_pow_eq
    (by simpa [List.mem_ofFn'] using fun j ↦ (K.algebraClause.positiveChi.posEntries a b c j).ne')
    (by
      simp only [Multiset.mem_coe, List.mem_ofFn', Set.mem_range, not_exists]
      exact fun j ↦ mul_ne_zero hs (H.posEntries _ _ _ j).ne')
    ⟨L₀ + 1, fun L hL ↦ ?_⟩
  have hpos : 0 < L := by omega
  have h := T.coeff_eq_verticalTransport_of_linearIndependentAt
    hp K.algebraClause.sameLengthProduct hpos (hli L hL) a b c
  rw [K.algebraClause.positiveChi.tracePower L hpos,
    H.tracePower L hpos] at h
  simpa [List.map_ofFn, List.sum_ofFn, Function.comp_def,
    DiagonalChiFamily.tracePowerCoeff, mul_pow, Finset.mul_sum] using h

/-- The scale covariance of the coefficients holds even at lengths where the operators
are linearly dependent. -/
theorem coeff_eq_of_transport
    {Λ : Type*} [Fintype Λ] {O : ℕ → Type*} [∀ L, Ring (O L)] [∀ L, Algebra ℂ (O L)]
    {op : BNTLabelOperatorFamily Λ O} {C : BNTLabelCoefficientFamily Λ}
    (K : BNTAlgebraTensorClause N) (H : PositiveBNTLabelChiTracePowerForm C)
    (hp : op.HasSameLengthProductForm C)
    (T : BNTLabelOperatorFamily.ExplicitVerticalTransport op K.operators)
    {L : ℕ} (hL : 0 < L) (a b c : Fin K.labelCount) :
    K.coeffs.coeff L a b c = ((T.scale a * T.scale b) / T.scale c) ^ L *
      C.coeff L (T.labelEquiv a) (T.labelEquiv b) (T.labelEquiv c) := by
  rw [K.algebraClause.positiveChi.tracePower L hL, H.tracePower L hL]
  have h := congrArg (fun Z : Multiset ℂ ↦ (Z.map (· ^ L)).sum)
    (K.chi_eq_of_explicitVerticalTransport H hp T a b c)
  simpa [List.map_ofFn, List.sum_ofFn, Function.comp_def,
    DiagonalChiFamily.tracePowerCoeff, mul_pow, Finset.mul_sum] using h

end BNTAlgebraTensorClause

variable {P : MPOTensor d D}

omit [DecidableEq ι] in
/-- The unit-weight convention of Section 2.3 survives every positive physical blocking. -/
theorem _root_.MPTensor.CanonicalFormData.IsWeightNormalized.blockOp
    {data : CanonicalFormData M} (h : data.IsWeightNormalized) (m : ℕ) (hm : 0 < m) :
    ∃ C : CanonicalFormData (M.blockOp m), C.IsWeightNormalized := by
  let C : CanonicalFormData (M.blockOp m) :=
    (data.block m hm).reindexPhysical
      (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ ↦ ι) (fun _ ↦ ι)).symm
  refine ⟨C, fun i ↦ ?_, fun hne ↦ ?_⟩
  · change ‖data.weights i ^ m‖ ≤ 1
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (h.weight_norm_le_one i)
  · have hM : M ≠ 0 := by
      intro hz
      apply hne
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      funext ⟨σ, τ⟩
      rw [MPTensor.blockOp_succ_apply, hz, Pi.zero_apply, Matrix.zero_mul]
      rfl
    obtain ⟨i, hi⟩ := h.weight_unit_exists hM
    refine ⟨i, ?_⟩
    change ‖data.weights i ^ m‖ = 1
    rw [norm_pow, hi, one_pow]

/-- Every positive physical blocking of an exact fixed point is itself an exact fixed point. -/
theorem IsRFPViaTS.blockOp_of_pos (h : IsRFPViaTS P) (m : ℕ) (hm : 0 < m) :
    IsRFPViaTS (P.blockOp m) := by
  rw [isRFPViaTS_blockOp_iff]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨C, R, hc, hr, hc', hr'⟩ := h.exists_block_channels n
  obtain ⟨C', R', hC, hR, hC', hR'⟩ := h.exists_block_channels (n + 1 + n)
  exact ⟨⟨R ∘ₗ C', isChannel_comp hC hr, fun X ↦ (congrArg R (hC' X)).trans (hr' X)⟩,
    ⟨R' ∘ₗ C, isChannel_comp hc hR, fun X ↦ (congrArg R' (hc' X)).trans (hR' X)⟩⟩

/-- One-site vertical form and vertical form after arbitrary positive physical blocking agree
up to a permutation and unitary intertwiners. Compare the two-site argument of CPSV,
Appendix C.4, lines 1955–2010. -/
theorem IsRFPViaTS.matched_blockOp (h : IsRFPViaTS P) (m : ℕ) (hm : 0 < m)
    (A : CPSVVerticalDecomposition P) (B : CPSVVerticalDecomposition (P.blockOp m)) :
    A.Matched B := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨C, R, hC, hR, hc, hr⟩ := h.exists_block_channels n
  let e := Equiv.funUnique (Fin 1) (Fin d)
  have hletter : ∀ {α : Type} (Q : MPTensor (α × α) (Fin D)) (v : Fin D × Fin D),
      physClose1 Q (Matrix.single v.2 v.1 1) = verticalTensor Q v := fun Q v ↦ by
    ext i j
    simp [physClose1_apply, verticalTensor, Matrix.trace_mul_single]
  have h₁ : ∀ X, Matrix.equivReindexMap e (physCloseN P 1 X) = physClose1 P X :=
    fun X ↦ DFunLike.congr_fun (physCloseN_one_eq_physClose1 P) X
  have h₂ : ∀ X, Matrix.equivReindexMap e.symm (physClose1 P X) = physCloseN P 1 X :=
    fun X ↦ by
      rw [← h₁]
      exact (Matrix.reindexLinearEquiv ℂ ℂ e e).symm_apply_apply _
  refine A.matched_of_isChannel B (T := R ∘ₗ Matrix.equivReindexMap e.symm)
    (S := Matrix.equivReindexMap e ∘ₗ C)
    (isChannel_comp (Matrix.equivReindexMap_isChannel _) hR)
    (isChannel_comp hC (Matrix.equivReindexMap_isChannel _)) (fun v ↦ ?_) fun v ↦ ?_
  · rw [LinearMap.comp_apply, ← hletter, h₂, hr, ← physClose1_blockOp_eq_physCloseN, hletter]
  · rw [LinearMap.comp_apply, ← hletter, physClose1_blockOp_eq_physCloseN, hc, h₁, hletter]

variable {Q : MPTensor (κ × κ) (Fin D)}

/-- Every matched vertical decomposition of an RFP carries a genuine algebra clause. -/
theorem BNTAlgebraTensorClause.exists_of_matched (H : BNTAlgebraTensorClause M)
    (B : CPSVVerticalDecomposition Q) (h : B.Matched H.toCPSVVerticalDecomposition) :
    ∃ K : BNTAlgebraTensorClause Q, K.toCPSVVerticalDecomposition = B := by
  obtain ⟨e, he⟩ := h
  let χ := H.algebraClause.positiveChi.chi
  let χ' : DiagonalChiFamily (Fin B.labelCount) :=
    { dim := fun a b c ↦ χ.dim (e a) (e b) (e c)
      entry := fun a b c ↦ χ.entry (e a) (e b) (e c) }
  let C : BNTLabelCoefficientFamily (Fin B.labelCount) :=
    ⟨fun L a b c ↦ H.coeffs.coeff L (e a) (e b) (e c)⟩
  have hop (L : ℕ) (a : Fin B.labelCount) : mpo (B.tensor a) L = mpo (H.tensor (e a)) L := by
    obtain ⟨U, hU, hU', hint⟩ := (he a).1
    ext σ τ
    simpa only [mpv_pair] using sameMPV_of_unitary_intertwiner hU hU' hint L
      (fun k ↦ (σ k, τ k))
  have htr (a : Fin B.labelCount) : ∑ q, B.weight a q = ∑ q, H.weight (e a) q := (he a).2.symm
  refine ⟨⟨B, C, ⟨⟨χ', fun a b c ↦ H.algebraClause.positiveChi.posEntries (e a) (e b) (e c),
    fun L hL a b c ↦ H.algebraClause.positiveChi.tracePower L hL (e a) (e b) (e c)⟩,
    ?_, ?_⟩⟩, rfl⟩
  · intro L hL a b
    simp only [verticalBNTOperatorFamily_operator, hop, C]
    exact (H.algebraClause.sameLengthProduct L hL (e a) (e b)).trans
      (e.sum_comp (fun c ↦ H.coeffs.coeff L (e a) (e b) c • mpo (H.tensor c) L)).symm
  · intro c
    simp only [verticalBNTTraceScalarFamily_traceScalar, htr, C]
    have ht := H.algebraClause.idempotent (e c)
    simp only [verticalBNTTraceScalarFamily_traceScalar] at ht
    rw [ht, ← e.sum_comp]
    exact Finset.sum_congr rfl fun a _ ↦ (e.sum_comp _).symm

/-- Blocking preserves existence as well as uniqueness of the positive power-sum law. -/
theorem IsRFPViaTS.hasBNTAlgebraTensorClause_blockOp (h : IsRFPViaTS P)
    (hC : P.IsCanonicalForm) (hM : IsMPDO P) (m : ℕ) (hm : 0 < m) :
    HasBNTAlgebraTensorClause (P.blockOp m) := by
  obtain ⟨H⟩ := (isRFPViaTS_iff_hasBNTAlgebraTensorClause hC hM).mp h
  obtain ⟨B⟩ := verticalCF_of_canonicalForm (isCanonicalForm_blockOp hC m hm) (hM.blockOp m hm)
  obtain ⟨K, -⟩ := H.exists_of_matched B
    (h.matched_blockOp m hm H.toCPSVVerticalDecomposition B).symm
  exact ⟨K⟩

/-- Matched presentations yield the same coefficients up to a single permutation. -/
theorem BNTAlgebraTensorClause.coeff_eq_of_matched
    (H : BNTAlgebraTensorClause M) (K : BNTAlgebraTensorClause Q)
    (h : K.toCPSVVerticalDecomposition.Matched H.toCPSVVerticalDecomposition) :
    ∃ e : Fin K.labelCount ≃ Fin H.labelCount, ∀ L, 0 < L → ∀ a b c,
      K.coeffs.coeff L a b c = H.coeffs.coeff L (e a) (e b) (e c) := by
  obtain ⟨e, he⟩ := h
  have hop : ∀ L (a : Fin K.labelCount), K.operators.operator L a =
      H.operators.operator L (e a) := by
    intro L a
    obtain ⟨U, hU, hU', hint⟩ := (he a).1
    ext σ τ
    change mpo (K.tensor a) L σ τ = mpo (H.tensor (e a)) L σ τ
    simpa only [mpv_pair] using
      sameMPV_of_unitary_intertwiner hU hU' hint L (fun k ↦ (σ k, τ k))
  let T : BNTLabelOperatorFamily.ExplicitVerticalTransport H.operators K.operators :=
    { labelEquiv := e
      scale := fun _ ↦ 1
      scale_ne_zero := fun _ ↦ one_ne_zero
      algebraEquiv := fun _ _ ↦ AlgEquiv.refl
      operator_eq := fun L _ a ↦ by simp [hop] }
  refine ⟨e, fun L hL a b c ↦ ?_⟩
  simpa [T] using K.coeff_eq_of_transport H.algebraClause.positiveChi
    H.algebraClause.sameLengthProduct T hL a b c

/-- For a fixed tensor the positive spectra and their coefficient sequences
are independent of the choice of vertical canonical form up to relabeling. -/
theorem BNTAlgebraTensorClause.coeff_eq_of_same_tensor
    (H K : BNTAlgebraTensorClause M) :
    ∃ e : Fin K.labelCount ≃ Fin H.labelCount, ∀ L, 0 < L → ∀ a b c,
      K.coeffs.coeff L a b c = H.coeffs.coeff L (e a) (e b) (e c) :=
  H.coeff_eq_of_matched K (K.toCPSVVerticalDecomposition.matched_of_isChannel
    H.toCPSVVerticalDecomposition isChannel_id isChannel_id (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- Every presentation of every physical blocking of an RFP gives the same array of
coefficients up to one length-independent permutation. -/
theorem IsRFPViaTS.coeff_eq_blockOp (h : IsRFPViaTS P) (m : ℕ) (hm : 0 < m)
    (H : BNTAlgebraTensorClause P) (K : BNTAlgebraTensorClause (P.blockOp m)) :
    ∃ e : Fin K.labelCount ≃ Fin H.labelCount, ∀ L, 0 < L → ∀ a b c,
      K.coeffs.coeff L a b c = H.coeffs.coeff L (e a) (e b) (e c) :=
  H.coeff_eq_of_matched K (h.matched_blockOp m hm H.toCPSVVerticalDecomposition
    K.toCPSVVerticalDecomposition).symm

end MPOTensor
