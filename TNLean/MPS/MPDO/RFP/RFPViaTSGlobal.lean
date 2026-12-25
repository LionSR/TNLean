/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.DensityOperator.RFPViaTS
public import QICLean.Algebra.Kronecker.TensorMap
public import TNLean.MPS.CanonicalForm.Definitions
import QICLean.Channel.KrausMap.LocalizedKrausCPTP
import TNLean.MPS.CanonicalForm.VerticalForm.FirstSiteSlice

/-!
# Global action of the MPDO renormalization maps

The maps in Definition 4.1 of arXiv:1606.00608 act on one or two neighboring
physical sites. Tensoring them with the identity on the remaining sites gives
trace-preserving completely positive maps whose local closure identities extend
to a chain of any length. These are the channel identities used in the
argument establishing saturation of the area law in arXiv:1606.00608,
Appendix C, lines 1333--1341.

The argument uses the data-processing inequality for local channels of
`QICLean.Entropy.StrongSubadditivity.MutualInformationDataProcessing` and is completed by
`MPOTensor.isSourceZCL_and_isSAL_of_isRFPViaTS_of_trace_ne_zero`. See
`docs/paper-gaps/cpsv16_rfp_sal_data_processing.tex`.

## Main definitions

* `MPOTensor.refineFirstSite`: apply the one-to-two map to the first site.
* `MPOTensor.coarsenFirstTwoSites`: apply the two-to-one map to the first two sites.

## Main results

* `MPOTensor.refineFirstSite_isChannel` and
  `MPOTensor.coarsenFirstTwoSites_isChannel`: the localized maps are channels.
* `MPOTensor.refineFirstSite_physCloseN` and
  `MPOTensor.coarsenFirstTwoSites_physCloseN`: the localized maps respectively
  insert and remove one tensor in every physical closure.
* `MPOTensor.refineFirstSite_mpo` and `MPOTensor.coarsenFirstTwoSites_mpo`:
  the localized maps respectively insert and remove one tensor in every periodic MPO.
* `MPOTensor.exists_global_renormalization_maps`: a renormalization fixed point
  supplies localized channels with the global physical-closure identities.
* `MPOTensor.IsRFPViaTS.trace_mpo_ne_zero`: a nonzero MPDO tensor in canonical form satisfying
  Definition 4.1 has nonzero trace at every positive chain length.

## References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Definition 4.1 and Appendix C, lines 1333--1341

## One-length positivity for an operational renormalization fixed point

Once the all-boundary channels of arXiv:1606.00608, Definition 4.1, exist,
positivity of the one-site periodic operator implies positivity at every
positive length. Thus the global MPDO positivity condition reduces to one
matrix inequality in this class. The refinement channel supplies the proof;
this reduction does not apply to tensors without the channel identities.
-/

@[expose] public section

section RFPViaTSGlobal

section

open scoped Matrix

namespace MPOTensor

variable {d D : ℕ}

/-! ### Localized renormalization maps -/

/-- Apply a one-to-two physical map to the first site and leave the remaining
`N` sites unchanged.

Source: arXiv:1606.00608, Appendix C, lines 1337--1341. -/
noncomputable def refineFirstSite
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (N : ℕ) :
    Matrix (Fin (N + 1) → Fin d) (Fin (N + 1) → Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin (N + 2) → Fin d) (Fin (N + 2) → Fin d) ℂ :=
  Matrix.equivReindexMap (finAddTwoArrowEquiv (Fin d) N).symm ∘ₗ
    Matrix.tensorMapIdLM (δ := Fin N → Fin d) T ∘ₗ
      Matrix.equivReindexMap (finSuccArrowEquiv (Fin d) N)

/-- Apply a two-to-one physical map to the first two sites and leave the
remaining `N` sites unchanged.

Source: arXiv:1606.00608, Appendix C, lines 1337--1341. -/
noncomputable def coarsenFirstTwoSites
    (S : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    Matrix (Fin (N + 2) → Fin d) (Fin (N + 2) → Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin (N + 1) → Fin d) (Fin (N + 1) → Fin d) ℂ :=
  Matrix.equivReindexMap (finSuccArrowEquiv (Fin d) N).symm ∘ₗ
    Matrix.tensorMapIdLM (δ := Fin N → Fin d) S ∘ₗ
      Matrix.equivReindexMap (finAddTwoArrowEquiv (Fin d) N)

/-- Localizing a one-to-two channel at the first site again gives a
trace-preserving completely positive map.

Source: arXiv:1606.00608, Appendix C, lines 1337--1341. -/
theorem refineFirstSite_isChannel
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hT : IsChannel T) (N : ℕ) :
    IsChannel (refineFirstSite T N) := by
  exact isChannel_comp
    (isChannel_comp
      (Matrix.equivReindexMap_isChannel (finSuccArrowEquiv (Fin d) N))
      (Matrix.tensorMapIdLM_isChannel hT))
    (Matrix.equivReindexMap_isChannel (finAddTwoArrowEquiv (Fin d) N).symm)

/-- Localizing a two-to-one channel at the first two sites again gives a
trace-preserving completely positive map.

Source: arXiv:1606.00608, Appendix C, lines 1337--1341. -/
theorem coarsenFirstTwoSites_isChannel
    {S : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d) (Fin d) ℂ}
    (hS : IsChannel S) (N : ℕ) :
    IsChannel (coarsenFirstTwoSites S N) := by
  exact isChannel_comp
    (isChannel_comp
      (Matrix.equivReindexMap_isChannel (finAddTwoArrowEquiv (Fin d) N))
      (Matrix.tensorMapIdLM_isChannel hS))
    (Matrix.equivReindexMap_isChannel (finSuccArrowEquiv (Fin d) N).symm)

/-! ### Action on physical closures -/

/-- The first-factor slice of a regrouped closure is the one-site closure with
the remaining word absorbed into the virtual boundary matrix. -/
private theorem firstSiteSlice_physCloseN (M : MPOTensor d D) (N : ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) (u v : Fin N → Fin d) :
    Matrix.bipartiteSlice
        (Matrix.equivReindexMap (finSuccArrowEquiv (Fin d) N)
          (physCloseN M (N + 1) X)) u v =
      physClose1 M (evalWord M (List.ofFn u) (List.ofFn v) * X) := by
  ext i j
  simp [Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, List.ofFn_succ,
    evalWord_cons, Matrix.mul_assoc]

/-- The first-factor slice of a regrouped closure is the two-site closure with
the remaining word absorbed into the virtual boundary matrix. -/
private theorem firstTwoSitesSlice_physCloseN (M : MPOTensor d D) (N : ℕ)
    (X : Matrix (Fin D) (Fin D) ℂ) (u v : Fin N → Fin d) :
    Matrix.bipartiteSlice
        (Matrix.equivReindexMap (finAddTwoArrowEquiv (Fin d) N)
          (physCloseN M (N + 2) X)) u v =
      physClose2 M (evalWord M (List.ofFn u) (List.ofFn v) * X) := by
  ext i j
  simp [Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv,
    Matrix.reindex_apply, Matrix.submatrix_apply, List.ofFn_succ,
    evalWord_cons, Matrix.mul_assoc]

/-- If `T` sends every one-site physical closure to the corresponding two-site
closure, then its localization at the first site inserts one copy of the tensor
in a closure of arbitrary length.

This is the global channel identity used when `T` is applied to the first spin
of the first interval in the proof of saturation of the area law.

Source: arXiv:1606.00608, Appendix C, lines 1337--1341. -/
theorem refineFirstSite_physCloseN (M : MPOTensor d D)
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hT : ∀ X, T (physClose1 M X) = physClose2 M X)
    (N : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) :
    refineFirstSite T N (physCloseN M (N + 1) X) =
      physCloseN M (N + 2) X := by
  ext σ τ
  change Matrix.tensorMapId T
      (Matrix.equivReindexMap (finSuccArrowEquiv (Fin d) N)
        (physCloseN M (N + 1) X))
      (finAddTwoArrowEquiv (Fin d) N σ) (finAddTwoArrowEquiv (Fin d) N τ) = _
  rw [Matrix.tensorMapId_apply]
  simp only [finAddTwoArrowEquiv_apply]
  rw [firstSiteSlice_physCloseN, hT]
  simp [List.ofFn_succ, evalWord_cons, Matrix.mul_assoc, Fin.tail_def]

/-- If `S` sends every two-site physical closure to the corresponding one-site
closure, then its localization at the first two sites removes one copy of the
tensor from a closure of arbitrary length.

This is the global channel identity used when `S` is applied to the first two
spins of the second interval in the proof of saturation of the area law.

Source: arXiv:1606.00608, Appendix C, lines 1337--1341. -/
theorem coarsenFirstTwoSites_physCloseN (M : MPOTensor d D)
    (S : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ X, S (physClose2 M X) = physClose1 M X)
    (N : ℕ) (X : Matrix (Fin D) (Fin D) ℂ) :
    coarsenFirstTwoSites S N (physCloseN M (N + 2) X) =
      physCloseN M (N + 1) X := by
  ext σ τ
  change Matrix.tensorMapId S
      (Matrix.equivReindexMap (finAddTwoArrowEquiv (Fin d) N)
        (physCloseN M (N + 2) X))
      (finSuccArrowEquiv (Fin d) N σ) (finSuccArrowEquiv (Fin d) N τ) = _
  rw [Matrix.tensorMapId_apply]
  simp only [finSuccArrowEquiv_apply]
  rw [firstTwoSitesSlice_physCloseN, hS]
  simp [List.ofFn_succ, evalWord_cons, Matrix.mul_assoc, Fin.tail_def]

/-- The localized refinement map inserts one site in every periodic MPO
operator whenever the one-to-two closure identity of Definition 4.1 holds.

Source: arXiv:1606.00608, Appendix C, lines 1337--1341. -/
theorem refineFirstSite_mpo (M : MPOTensor d D)
    (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hT : ∀ X, T (physClose1 M X) = physClose2 M X) (N : ℕ) :
    refineFirstSite T N (mpo M (N + 1)) = mpo M (N + 2) := by
  rw [← physCloseN_identity_eq_mpo M (N + 1),
    refineFirstSite_physCloseN M T hT N,
    physCloseN_identity_eq_mpo]

/-- The localized coarse-graining map removes one site from every periodic MPO
operator whenever the two-to-one closure identity of Definition 4.1 holds.

Source: arXiv:1606.00608, Appendix C, lines 1337--1341. -/
theorem coarsenFirstTwoSites_mpo (M : MPOTensor d D)
    (S : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin d) (Fin d) ℂ)
    (hS : ∀ X, S (physClose2 M X) = physClose1 M X) (N : ℕ) :
    coarsenFirstTwoSites S N (mpo M (N + 2)) = mpo M (N + 1) := by
  rw [← physCloseN_identity_eq_mpo M (N + 2),
    coarsenFirstTwoSites_physCloseN M S hS N,
    physCloseN_identity_eq_mpo]

/-- A renormalization fixed point in the sense of Definition 4.1 has one pair
of trace-preserving completely positive maps whose localizations insert and
remove a tensor in physical closures of every length.

This is the global channel statement used to prove saturation of the area law
in arXiv:1606.00608, Appendix C. The parameter `N` counts the sites on which the
identity channel acts; even when `N = 0`, the input closure contains one or two
physical sites, so no empty-chain operator is involved.

Source: arXiv:1606.00608, Definition 4.1 and Appendix C,
lines 1333--1341. -/
theorem exists_global_renormalization_maps (M : MPOTensor d D)
    (h : IsRFPViaTS M) :
    ∃ (S : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ →ₗ[ℂ]
        Matrix (Fin d) (Fin d) ℂ)
      (T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ]
        Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
      IsChannel S ∧ IsChannel T ∧
      (∀ N X, coarsenFirstTwoSites S N (physCloseN M (N + 2) X) =
        physCloseN M (N + 1) X) ∧
      (∀ N X, refineFirstSite T N (physCloseN M (N + 1) X) =
        physCloseN M (N + 2) X) := by
  obtain ⟨S, T, hS, hT, hSclose, hTclose⟩ := h
  exact ⟨S, T, hS, hT, coarsenFirstTwoSites_physCloseN M S hSclose,
    refineFirstSite_physCloseN M T hTclose⟩

/-- The trace of the periodic operator of a renormalization fixed point is the same at every
positive length: the refinement channel preserves the trace.

Source: arXiv:1606.00608, Definition 4.1, lines 657--660, and Proposition `propsimple`,
lines 1333--1340. -/
theorem IsRFPViaTS.trace_mpo_eq {M : MPOTensor d D} (hRFP : IsRFPViaTS M) {N : ℕ} (hN : 0 < N) :
    Matrix.trace (mpo M N) = Matrix.trace (mpo M 1) := by
  rw [trace_mpo_eq_trace_physTraceTransfer_pow, trace_mpo_eq_trace_physTraceTransfer_pow, pow_one,
    IsIdempotentElem.pow_eq (isIdempotentElem_iff.mpr (physTraceTransfer_sq_of_isRFPViaTS M hRFP))
      hN.ne']

/-- A nonzero MPDO tensor in canonical form satisfying Definition 4.1 has nonzero trace at every
positive chain length.

By Lemma L of the source the generated density operators do not all vanish, so by positivity one of
them has nonzero trace. Definition 4.1 makes the physical-trace transfer idempotent, so the trace
is the same at every positive length. The zero tensor generates no density operator; it is excluded
by the density-operator language of the source.

Source: arXiv:1606.00608, canonical-form standing assumptions at lines
623--628 and 849--850, Definition 4.1 at lines 657--660, and Proposition
`propsimple` at lines 1333--1340. -/
theorem IsRFPViaTS.trace_mpo_ne_zero {M : MPOTensor d D} (hRFP : IsRFPViaTS M)
    (hC : MPTensor.IsCanonicalForm M) (hM : IsMPDO M) (hne : M ≠ 0) :
    ∀ N, 0 < N → Matrix.trace (mpo M N) ≠ 0 := by
  have hV : ∃ v, (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ * verticalTensor M v * 1 ≠ 0 := by
    by_contra! h
    refine hne (funext fun ij ↦ Matrix.ext fun a b ↦ ?_)
    simpa using congrFun₂ (h (a, b)) ij.1 ij.2
  obtain ⟨L, hpos⟩ := hC.exists_sum_trace_compress_pos hM 1 hV
  have hSeedTrace : Matrix.trace (mpo M (L + 1)) ≠ 0 := by
    convert hpos.ne' using 1
    simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.trace, Matrix.diag,
      firstSiteSlice]
    rw [Finset.sum_comm, ← (Fin.consEquiv fun _ : Fin (L + 1) ↦ Fin d).sum_comp,
      Fintype.sum_prod_type]
    rfl
  intro N hN
  rwa [hRFP.trace_mpo_eq hN, ← hRFP.trace_mpo_eq L.succ_pos]

end MPOTensor

end

section

open scoped ComplexOrder

namespace MPOTensor

variable {d D : ℕ} {M : MPOTensor d D}

/-- Positivity at length one propagates to every positive length through the
refinement channel of arXiv:1606.00608, Definition 4.1 and Appendix C. -/
theorem IsRFPViaTS.isMPDO_of_mpo_one_posSemidef (hRFP : IsRFPViaTS M)
    (h₁ : (mpo M 1).PosSemidef) : IsMPDO M := by
  obtain ⟨S, T, hS, hT, hSclose, hTclose⟩ := hRFP
  have hpos : ∀ n : ℕ, (mpo M (n + 1)).PosSemidef := by
    intro n
    induction n with
    | zero => exact h₁
    | succ n ih =>
      rw [← refineFirstSite_mpo M T hTclose n]
      exact (refineFirstSite_isChannel hT n).map_posSemidef ih
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact hpos k

/-- In the operational RFP class, global MPDO positivity is equivalent to
one-site positivity. This is a finite consequence of arXiv:1606.00608,
Definition 4.1, rather than a positivity test for arbitrary MPO tensors. -/
theorem IsRFPViaTS.isMPDO_iff_mpo_one_posSemidef (hRFP : IsRFPViaTS M) :
    IsMPDO M ↔ (mpo M 1).PosSemidef := by
  exact ⟨fun h ↦ h 1 one_pos, hRFP.isMPDO_of_mpo_one_posSemidef⟩

end MPOTensor

end

end RFPViaTSGlobal
