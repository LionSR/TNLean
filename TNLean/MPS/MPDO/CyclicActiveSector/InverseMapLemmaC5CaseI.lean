/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.MPDO.PhysicalSector.PhysicalSectorTraceMatrix
public import TNLean.MPS.Operator.DensityOperator.AreaLaw
public import TNLean.MPS.Operator.DensityOperator.ZCL
import TNLean.MPS.MPDO.PhysicalSector.InverseMapActiveSectorPrimitivity
import TNLean.MPS.MPDO.CyclicActiveSector.LemmaC5CaseI

/-!
# The literal normal Case-I coefficient theorem from saturation of the area law

Saturation of the area law supplies the Hayashi decomposition and its MPDO positivity.
After one positive rephasing, the inverse-map factorization has a primitive trace matrix on the
nonzero-weight sectors, and the neighboring operators at the other sectors vanish.  Literal zero
correlation length and normality then leave a single sector `k₀`, with
`tr η_{k₀,k₀} = 1` and all other traces zero.  This is a normalized rank-one trace matrix.

**Scope restriction (normal Case I):** Every theorem in this module assumes
injectivity, saturation of the area law, literal zero correlation length, and
normality, proving only the normal Case-I conclusion. None replaces literal
zero correlation length by a scale-invariant condition or passes to the
coefficient-rescaled Case-II result. See
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>.

**Local fix (inactive sectors):** the vanishing of the neighboring operators at zero-weight sectors
belongs to the chosen zero-weight reparameterization and coherent rephasing
rather than to the raw inverse-map factors; CPSV16 does not specify this
inactive-sector convention. See
`docs/paper-gaps/cpgsv17_mpdo_sal_zcl_eta_local_structure.tex` and
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>.

Source: arXiv:1606.00608, Appendix C.2, Case I, Lemmas C.4--C.5 and the
corollary, lines 1374--1505.
-/

@[expose] public section

open scoped Matrix ComplexOrder BigOperators

namespace MPOTensor

variable {d D : ℕ}

/-- An injective normal MPO tensor satisfying saturation of the area law and literal zero
correlation length has a physical-sector factorization with positive semidefinite neighboring
operators and one distinguished sector `k₀`: the trace of `η_{k₀,k₀}` is one, and all other
neighboring operators have trace zero.

Source: arXiv:1606.00608, Appendix C.2, Case I, Lemmas C.4--C.5 and the
corollary, lines 1374--1505. -/
theorem exists_neighboringOperator_trace_eq_ite_of_isSAL_of_literal_ZCL
    (K : MPOTensor d D) (hK : Kraus.IsInjective K) (hSAL : IsSAL K)
    (hZCL_sq : physTraceTransfer K * physTraceTransfer K = physTraceTransfer K)
    (hK_normal : MPTensor.IsNormalTensor K) :
    ∃ (F : PhysicalSectorFactorization K) (k₀ : Fin F.sectorCount),
      (∀ k h, (F.neighboringOperator k h).PosSemidef) ∧
        ∀ k h, (F.neighboringOperator k h).trace = if k = k₀ ∧ h = k₀ then 1 else 0 := by
  classical
  obtain ⟨hη⟩ := exists_etaStructure_reducedBlockState_of_isSAL K hSAL
  obtain ⟨beta, alpha, hm⟩ :=
    exists_normalizedFourSiteTail_entry_ne_zero
      K ((Classical.choose_spec hSAL).1 4 (by omega))
  let F := zeroWeightReparameterizedInverseMapPhysicalSectorFactorization
    K hK (normalizedFourSiteTail K)
      (isThreeSiteClosure_reducedBlockState K) hη alpha beta hm
  obtain ⟨z, hpos, hspan, hnonzero, htriangle, hinactive, ⟨k₀⟩⟩ :=
    exists_rephased_inverseMap_activeSectorTraceMatrix_primitivity_witnesses
      K hK (normalizedFourSiteTail K)
        (isThreeSiteClosure_reducedBlockState K) hη alpha beta hm
          (Classical.choose hSAL)
  have : Nonempty ((F.rephase z).ActiveSector hη.p) := ⟨k₀⟩
  obtain ⟨hsub, hone⟩ := activeSectorTraceMatrix_eq_one_of_literal_ZCL K (F.rephase z) hη.p hpos
    ((F.rephase z).activeSectorTraceMatrix_isPrimitive hη.p hpos hspan hnonzero htriangle)
    hZCL_sq hinactive hK_normal
  have hzero : ∀ k, k ≠ k₀.val → hη.p k = 0 := fun k hk ↦ by
    by_contra hp
    exact hk (congrArg Subtype.val (Subsingleton.elim (⟨k, hp⟩ : (F.rephase z).ActiveSector hη.p)
      k₀))
  refine ⟨F.rephase z, k₀.val, hpos, fun k h ↦ ?_⟩
  split_ifs with hkh
  · obtain ⟨rfl, rfl⟩ := hkh
    exact (Complex.eq_re_of_ofReal_le (r := 0)
      (by simpa using (hpos k₀ k₀).trace_nonneg)).trans (congrArg Complex.ofReal (hone k₀ k₀))
  · have hp : hη.p k = 0 ∨ hη.p h = 0 :=
      (not_and_or.mp hkh).imp (hzero k) (hzero h)
    exact (congrArg Matrix.trace
      (rephase_zeroWeightReparameterized_neighboringOperator_eq_zero_of_incident
        K hK (normalizedFourSiteTail K) (isThreeSiteClosure_reducedBlockState K)
          hη alpha beta hm z k h hp)).trans (Matrix.trace_zero _ _)

/-- In normal Case I, the physical-sector factorization has positive semidefinite
neighboring operators whose complex traces form a normalized rank-one matrix.
The factorization itself retains the source isometry, the sector equivalence,
the left and right factor tensors, and the exact physical-slice factorization.

Source: arXiv:1606.00608, Appendix C.2, the corollary after Lemma C.5, lines
1503--1506. -/
theorem exists_physicalSectorFactorization_rank_one_coefficients_of_isSAL_of_literal_ZCL
    (K : MPOTensor d D) (hK : Kraus.IsInjective K) (hSAL : IsSAL K)
    (hZCL_sq : physTraceTransfer K * physTraceTransfer K = physTraceTransfer K)
    (hK_normal : MPTensor.IsNormalTensor K) :
    ∃ F : PhysicalSectorFactorization K, ∃ a b : Fin F.sectorCount → ℝ,
      (∀ k h, (F.neighboringOperator k h).PosSemidef) ∧
        (∀ k h, (F.neighboringOperator k h).trace = (a k * b h : ℂ)) ∧
          (∑ k, a k * b k) = 1 := by
  obtain ⟨F, k₀, hpos, htrace⟩ :=
    exists_neighboringOperator_trace_eq_ite_of_isSAL_of_literal_ZCL K hK hSAL hZCL_sq hK_normal
  refine ⟨F, Pi.single k₀ 1, Pi.single k₀ 1, hpos, fun k h ↦ ?_, by simp [Pi.single_apply]⟩
  rw [htrace]
  by_cases hk : k = k₀ <;> by_cases hh : h = k₀ <;> simp [hk, hh]

end MPOTensor
