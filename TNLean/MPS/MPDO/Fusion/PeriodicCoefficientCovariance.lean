/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.Fusion.BlockedCoefficientRigidity
public import TNLean.MPS.MPDO.Coefficients.BNTCoefficientRescaling
public import TNLean.MPS.MPDO.Fusion.PeriodicSectorTransport
public import TNLean.MPS.MPDO.RFP.PeriodicTransfer
import TNLean.MPS.MPDO.RFP.ConsecutiveRings
import TNLean.MPS.MPDO.RFP.RFPViaTSGlobal
import TNLean.MPS.MPDO.Vertical.VerticalCanonicalForm
import QICLean.Algebra.Kronecker.TensorMap
import QICLean.Algebra.Polynomial.TailPowerSumUniqueness

/-!
# Fusion coefficients for proportional periodic families

The bare coefficients can change under a nonunitary virtual similarity.
This file identifies the invariant combination. The three sector traces
absorb all dependence on a horizontal canonical realization, including
changes of bond dimension and overall multiplicity. We transport a local
fusion identity using a common refinement map, then use the tail comparison
of positive power sums to cover all heights.

Source context: arXiv:1606.00608, Proposition 4.13 and Theorem 4.14.
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker
open MPTensor MPSTensor Matrix

namespace MPOTensor

variable {d D E : ℕ} {M : MPOTensor d D} {N : MPOTensor d E} {z : ℂ}

local notation "Mat " n:arg => Matrix (Fin n) (Fin n) ℂ
local notation "Pair " n:arg => Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ

private theorem refine_verticalTensor {T : Mat d →ₗ[ℂ] Pair d}
    (hT : ∀ X, T (physClose1 M X) = physClose2 M X) (i j : Fin D) :
    T (verticalTensor M (i, j)) =
      ∑ k, verticalTensor M (i, k) ⊗ₖ verticalTensor M (k, j) := by
  have h : physClose1 M (Matrix.single j i 1) = verticalTensor M (i, j) := by
    ext
    simp [Matrix.trace_mul_single]
  rw [← h, hT]
  ext
  simp [Matrix.trace_mul_single, Matrix.sum_apply, Matrix.mul_apply]

namespace BNTFusionTensorClause

private noncomputable def pairReadout {m n : ℕ} (F : Mat d →ₗ[ℂ] Mat m) (G : Mat d →ₗ[ℂ] Mat n) :
    Pair d →ₗ[ℂ] Mat (m * n) :=
  Matrix.equivReindexMap finProdFinEquiv ∘ₗ Matrix.idTensorMapLM G ∘ₗ Matrix.tensorMapIdLM F

private theorem pairReadout_apply {m n : ℕ} (F : Mat d →ₗ[ℂ] Mat m) (G : Mat d →ₗ[ℂ] Mat n)
    {T : Mat d →ₗ[ℂ] Pair d}
    (hT : ∀ i j, T (verticalTensor M (i, j)) =
      ∑ k, verticalTensor M (i, k) ⊗ₖ verticalTensor M (k, j)) (i j : Fin D) :
    pairReadout F G (T (verticalTensor M (i, j))) =
      mulTensor (fun v ↦ F (verticalTensor M v)) (fun v ↦ G (verticalTensor M v)) (i, j) := by
  simp only [hT, pairReadout, LinearMap.comp_apply, map_sum, Matrix.tensorMapIdLM_apply,
    Matrix.tensorMapId_kronecker, Matrix.idTensorMapLM_apply, Matrix.idTensorMap_kronecker]
  ext
  simp [Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply,
    Matrix.sum_apply]

private noncomputable def sumReadout (H : BNTFusionTensorClause M)
    (F : ∀ a, Mat d →ₗ[ℂ] Mat (H.bondDim a)) (a b : Fin H.labelCount) :
    Mat d →ₗ[ℂ] Mat (H.bondDim a * H.bondDim b) :=
  compressLM (H.fusionCoisometry a b)ᴴ (H.fusionCoisometry a b) ∘ₗ
    { toFun := fun X ↦ Matrix.blockDiagonal' fun c ↦ H.chi.matrix a b c ⊗ₖ F c X
      map_add' := fun X Y ↦ by
        simp only [map_add, Matrix.kronecker_add]
        exact Matrix.blockDiagonal'_add _ _
      map_smul' := fun r X ↦ by
        simp only [map_smul, RingHom.id_apply, Matrix.kronecker_smul]
        exact Matrix.blockDiagonal'_smul r (fun c ↦ H.chi.matrix a b c ⊗ₖ F c X) }

/-- Read the second tensor with the original physical maps. The resulting
representatives obey the original local fusion identities, before any
normalization of their transfer maps. -/
theorem exists_fusion_of_readout (H : BNTFusionTensorClause M)
    (F : ∀ a, Mat d →ₗ[ℂ] Mat (H.bondDim a)) (hF : ∀ a v, F a (verticalTensor M v) = H.tensor a v)
    (hN : N.IsCanonicalForm) (hM : IsRFPViaTS M)
    (h : ∀ n, 0 < n → mpo N n = z • mpo M n) :
    (verticalBNTOperatorFamily (fun a v ↦ F a (verticalTensor N v))).HasSameLengthProductForm
      (BNTLabelCoefficientFamily.ofChi H.chi) := by
  obtain ⟨_, T, _, _, _, hT⟩ := hM
  have ht (a b) : ∀ v, (pairReadout (F a) (F b) ∘ₗ T) (verticalTensor M v) =
      H.sumReadout F a b (verticalTensor M v) := by
    rintro ⟨i, j⟩
    rw [LinearMap.comp_apply, pairReadout_apply _ _ (refine_verticalTensor hT)]
    simp only [sumReadout, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      compressLM_apply, hF]
    exact H.fusionReconstruction a b i j
  let P : BNTFusionCoisometryFamily (Fin H.labelCount) E :=
    { bondDim := H.bondDim
      tensor := fun a v ↦ F a (verticalTensor N v)
      chi := H.chi
      posEntries := H.chi_pos
      fusionCoisometry := H.fusionCoisometry
      coisometry := H.fusionCoisometry_mul_conjTranspose
      reconstruction := by
        intro a b i j
        have he := map_verticalTensor_of_proportional hN h (ht a b) (i, j)
        rw [LinearMap.comp_apply, pairReadout_apply _ _
          (refine_verticalTensor (physClose_congr_of_proportional hN h (F := T)
            (G := LinearMap.id) hT))] at he
        exact he }
  exact P.toOperatorFamily_hasSameLengthProductForm

/-- In a fixed vertical decomposition the algebra and local fusion clauses
determine the same coefficients, with the original labels. -/
theorem coeff_eq_of_algebraClause (P : BNTFusionTensorClause M)
    {C : BNTLabelCoefficientFamily (Fin P.labelCount)}
    (hA : BNTAlgebraClause C (verticalBNTOperatorFamily P.tensor)
      (verticalBNTTraceScalarFamily P.weight))
    {L : ℕ} (hL : 0 < L) (a b c : Fin P.labelCount) :
    C.coeff L a b c = (BNTLabelCoefficientFamily.ofChi P.chi).coeff L a b c := by
  let K : BNTAlgebraTensorClause M := ⟨P.toCPSVVerticalDecomposition, C, hA⟩
  let I : BNTLabelOperatorFamily.ExplicitVerticalTransport
      P.toBNTAlgebraTensorClause.operators K.operators :=
    { labelEquiv := Equiv.refl _
      scale := fun _ ↦ 1
      scale_ne_zero := fun _ ↦ one_ne_zero
      algebraEquiv := fun _ _ ↦ AlgEquiv.refl
      operator_eq := fun _ _ _ ↦ by rw [one_pow, one_smul]; rfl }
  have he := K.coeff_eq_of_transport P.toBNTAlgebraTensorClause.algebraClause.positiveChi
    P.toBNTAlgebraTensorClause.algebraClause.sameLengthProduct I hL a b c
  simp only [I, one_mul, div_one, one_pow] at he
  exact he

end BNTFusionTensorClause

namespace BNTAlgebraTensorClause

/-- Reading a local fusion decomposition through another realization leaves
the entire product table unchanged in the original normalization. -/
private theorem product_of_readout (H : BNTAlgebraTensorClause M)
    (F : ∀ a, Mat d →ₗ[ℂ] Mat (H.bondDim a)) (hF : ∀ a v, F a (verticalTensor M v) = H.tensor a v)
    (hM : M.IsCanonicalForm) (hP : IsMPDO M) (hr : IsRFPViaTS M)
    (hN : N.IsCanonicalForm) (h : ∀ n, 0 < n → mpo N n = z • mpo M n) :
    (verticalBNTOperatorFamily (fun a v ↦ F a (verticalTensor N v))).HasSameLengthProductForm
      H.coeffs := by
  obtain ⟨D₂⟩ := verticalCF_of_canonicalForm (isCanonicalForm_blockOp hM 2 two_pos)
    (hP.blockOp 2 two_pos)
  obtain ⟨A, C, hA⟩ := H
  obtain ⟨P, hP⟩ := (hr.matched A D₂).exists_bntFusionTensorClause hM hP
  subst A
  intro L hL a b
  simp only [P.coeff_eq_of_algebraClause hA hL]
  exact P.exists_fusion_of_readout F hF hN hr h L hL a b

private theorem labels_nonempty (H : BNTAlgebraTensorClause M) (hM : mpo M 1 ≠ 0) :
    Nonempty (Fin H.labelCount) := by
  by_contra hem
  have hv := H.toCPSVVerticalDecomposition.verticalTensor_eq_zero (not_nonempty_iff.mp hem)
  apply hM
  ext σ τ
  have hz : M (σ 0, τ 0) = 0 := Matrix.ext fun i j ↦ congrFun₂ (hv (i, j)) (σ 0) (τ 0)
  simp [mpoMatrixEntry, List.ofFn_succ, evalWord_cons, hz]

/-- For two canonical MPDOs with proportional periodic families the structure
coefficients agree after weighting each vertical representative by the trace
of its multiplicity matrix. This includes changes of horizontal gauge, bond
dimension and redundant copies. -/
theorem coeff_rescale_sectorTrace_of_proportional (H : BNTAlgebraTensorClause M)
    (K : BNTAlgebraTensorClause N) (hM : M.IsCanonicalForm) (hN : N.IsCanonicalForm)
    (hP : IsMPDO M) (hne : mpo M 1 ≠ 0)
    (hz : z ≠ 0) (h : ∀ n, 0 < n → mpo N n = z • mpo M n) :
    ∃ e : Fin K.labelCount ≃ Fin H.labelCount, ∀ L, 0 < L → ∀ a b c,
      (K.coeffs.rescale K.sectorTrace).coeff L a b c =
        (H.coeffs.rescale H.sectorTrace).coeff L (e a) (e b) (e c) := by
  have hr := HasBNTAlgebraTensorClause.isRFPViaTS ⟨H⟩ hM hP
  have hne' : mpo N 1 ≠ 0 := by rw [h 1 one_pos]; exact smul_ne_zero hz hne
  obtain ⟨e, F, hF, he⟩ := H.toCPSVVerticalDecomposition.exists_readout_of_proportional
    K.toCPSVVerticalDecomposition hM hN (H.labels_nonempty hne) (K.labels_nonempty hne') hz h
  let op := verticalBNTOperatorFamily (fun a v ↦ F a (verticalTensor N v))
  let T : BNTLabelOperatorFamily.ExplicitVerticalTransport op K.operators :=
    { labelEquiv := e
      scale := fun a ↦ H.sectorTrace (e a) / K.sectorTrace a
      scale_ne_zero := fun a ↦ div_ne_zero (H.sectorTrace_pos _).ne' (K.sectorTrace_pos _).ne'
      algebraEquiv := fun _ _ ↦ AlgEquiv.refl
      operator_eq := fun L _ a ↦ he a L }
  have hf := H.product_of_readout F hF hM hP hr hN h
  refine ⟨e, fun L hL a b c ↦ ?_⟩
  rw [BNTLabelCoefficientFamily.rescale_coeff, BNTLabelCoefficientFamily.rescale_coeff,
    K.coeff_eq_of_transport H.algebraClause.positiveChi hf T hL, ← mul_assoc, ← mul_pow]
  congr 2
  change K.sectorTrace a * K.sectorTrace b / K.sectorTrace c *
    (H.sectorTrace (e a) / K.sectorTrace a * (H.sectorTrace (e b) / K.sectorTrace b) /
      (H.sectorTrace (e c) / K.sectorTrace c)) =
        H.sectorTrace (e a) * H.sectorTrace (e b) / H.sectorTrace (e c)
  have hk (i) := (K.sectorTrace_pos i).ne'
  have hh (i) := (H.sectorTrace_pos i).ne'
  field_simp [hk a, hk b, hk c, hh (e c)]

/-- The sector-trace rescaling is an invariant of the normalized periodic
states, whenever the two presentations are canonical MPDOs carrying the
algebra clause of Theorem 4.14. No equality of the bond dimensions is required. -/
theorem coeff_rescale_sectorTrace_of_normalizedMPO (H : BNTAlgebraTensorClause M)
    (K : BNTAlgebraTensorClause N) (hM : M.IsCanonicalForm) (hN : N.IsCanonicalForm)
    (hP : IsMPDO M) (hQ : IsMPDO N) (ht : (mpo M 1).trace ≠ 0)
    (h : ∀ n, 0 < n → normalizedMPO N n = normalizedMPO M n) :
    ∃ e : Fin K.labelCount ≃ Fin H.labelCount, ∀ L, 0 < L → ∀ a b c,
      (K.coeffs.rescale K.sectorTrace).coeff L a b c =
        (H.coeffs.rescale H.sectorTrace).coeff L (e a) (e b) (e c) := by
  have hr := HasBNTAlgebraTensorClause.isRFPViaTS ⟨H⟩ hM hP
  have hR := HasBNTAlgebraTensorClause.isRFPViaTS ⟨K⟩ hN hQ
  have hne : mpo M 1 ≠ 0 := fun he ↦ ht (by rw [he, Matrix.trace_zero])
  have ht' : (mpo N 1).trace ≠ 0 := by
    intro he
    have hh := h 1 one_pos
    rw [normalizedMPO, he, _root_.inv_zero, zero_smul, normalizedMPO] at hh
    exact smul_ne_zero (inv_ne_zero ht) hne hh.symm
  refine H.coeff_rescale_sectorTrace_of_proportional K hM hN hP hne (div_ne_zero ht' ht)
    fun n hn ↦ ?_
  have hh := h n hn
  rw [normalizedMPO, normalizedMPO, hr.trace_mpo_eq hn, hR.trace_mpo_eq hn] at hh
  rw [div_eq_mul_inv, mul_smul, ← hh, smul_inv_smul₀ ht']

/-- Multiplying each vertical representative by the trace of its multiplicity
matrix gives the positive splitting probabilities of each output label. -/
noncomputable def splittingChi (H : BNTAlgebraTensorClause M) :=
  H.algebraClause.positiveChi.chi.rescale H.sectorTrace

theorem splittingChi_pos (H : BNTAlgebraTensorClause M) : H.splittingChi.PosEntries :=
  fun a b c j ↦ mul_pos (div_pos (mul_pos (H.sectorTrace_pos a) (H.sectorTrace_pos b))
    (H.sectorTrace_pos c)) (H.algebraClause.positiveChi.posEntries a b c j)

theorem splittingChi_sum (H : BNTAlgebraTensorClause M) (c : Fin H.labelCount) :
    ∑ a, ∑ b, ∑ j, H.splittingChi.entry a b c j = 1 := by
  have h : H.sectorTrace c = ∑ a, ∑ b,
      H.coeffs.coeff 1 a b c * (H.sectorTrace a * H.sectorTrace b) :=
    H.algebraClause.idempotent c
  calc
    _ = (∑ a, ∑ b, H.coeffs.coeff 1 a b c * (H.sectorTrace a * H.sectorTrace b)) /
        H.sectorTrace c := by
      simp only [splittingChi, DiagonalChiFamily.rescale, ← Finset.mul_sum,
        H.algebraClause.positiveChi.tracePower 1 one_pos, DiagonalChiFamily.tracePowerCoeff,
        pow_one, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring!
    _ = 1 := by rw [← h, div_self (H.sectorTrace_pos c).ne']

private theorem splittingChi_powers (H : BNTAlgebraTensorClause M)
    {L : ℕ} (hL : 0 < L) (a b c : Fin H.labelCount) :
    H.splittingChi.tracePowerCoeff a b c L = (H.coeffs.rescale H.sectorTrace).coeff L a b c := by
  rw [splittingChi, DiagonalChiFamily.tracePowerCoeff_rescale,
    BNTLabelCoefficientFamily.rescale_coeff, H.algebraClause.positiveChi.tracePower L hL]

/-- Two consecutive normalized full rings, starting at any size at least two,
determine the entire table of splitting probabilities, up to one relabeling
and permutations within each triple. The virtual dimensions may differ. -/
theorem splittingChi_eq_of_consecutive (H : BNTAlgebraTensorClause M)
    (K : BNTAlgebraTensorClause N) (hM : M.IsCanonicalForm) (hN : N.IsCanonicalForm)
    (hP : IsMPDO M) (hQ : IsMPDO N)
    (ht : (mpo M 1).trace ≠ 0) (ht' : (mpo N 1).trace ≠ 0) {m : ℕ} (hm : 0 < m)
    (h₁ : normalizedMPO N (m + 1) = normalizedMPO M (m + 1))
    (h₂ : normalizedMPO N (m + 2) = normalizedMPO M (m + 2)) :
    ∃ e : Fin K.labelCount ≃ Fin H.labelCount, ∀ a b c,
      (↑(List.ofFn (K.splittingChi.entry a b c)) : Multiset ℂ) =
        ↑(List.ofFn (H.splittingChi.entry (e a) (e b) (e c))) := by
  have hr := HasBNTAlgebraTensorClause.isRFPViaTS ⟨H⟩ hM hP
  have hR := HasBNTAlgebraTensorClause.isRFPViaTS ⟨K⟩ hN hQ
  obtain ⟨e, he⟩ := H.coeff_rescale_sectorTrace_of_normalizedMPO K hM hN hP hQ ht
    (hr.normalizedMPO_eq_of_consecutive hR hN hm ht' h₁ h₂)
  refine ⟨e, fun a b c ↦ ?_⟩
  refine Multiset.eq_of_notMem_zero_of_forall_sum_map_pow_eq
    (by simpa [List.mem_ofFn'] using fun j ↦ (K.splittingChi_pos a b c j).ne')
    (by simpa [List.mem_ofFn'] using fun j ↦ (H.splittingChi_pos (e a) (e b) (e c) j).ne')
    ⟨1, fun L hL ↦ ?_⟩
  have h := he L hL a b c
  rw [← K.splittingChi_powers hL, ← H.splittingChi_powers hL] at h
  simpa [List.map_ofFn, List.sum_ofFn, Function.comp_def,
    DiagonalChiFamily.tracePowerCoeff] using h

end BNTAlgebraTensorClause

end MPOTensor
