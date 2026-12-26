/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.PhysicalSector.PhysicalSectorTraceMatrix
public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorPruning
public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorRephasing
import QICLean.Algebra.Matrix.MatrixAux
import QICLean.Channel.Schmidt.MaximalOverlap
import TNLean.MPS.MPDO.PhysicalSector.NeighboringTraceObstruction
import TNLean.MPS.MPDO.PhysicalSector.InverseMapActiveSectorPrimitivity
import TNLean.MPS.MPDO.Entropy.SourceZCLMarginal
import QICLean.Algebra.PerronFrobenius.RankOne
import QICLean.Algebra.Combinatorics.FinSum

/-!
# Zero correlation length on an active-sector trace matrix

This file gives the source-zero-correlation-length relations for an arbitrary
active restriction of a positive physical-sector trace matrix.  It has no
area-law or inverse-map hypothesis.

## Main results

* `PhysicalSectorFactorization.activeSectorTraceMatrix_smul_relations`: the square--cube and
  positive-power trace relations for any scalar making the physical-trace transfer idempotent.
* `PhysicalSectorFactorization.activeSectorTraceMatrix_normalized_relations_of_isSourceZCL`:
  one positive normalization of the active trace matrix satisfies the
  square--cube and positive-power trace relations.

## Reference

* arXiv:1606.00608, Appendix C.2, equations `Tkn` and `SALZCL`, lines
  1473--1497.

## Zero correlation length on the active inverse-map trace matrix

The positive normalization furnished by source zero correlation length gives
the square--cube and positive-power trace relations on the same active,
positively rephased trace matrix that is primitive under saturation of the area law.

The argument writes the physical-trace transfer as a rectangular product
indexed only by sectors of nonzero Hayashi weight.  The opposite rectangular
product is the complexification of the active trace matrix because its
neighboring operators are positive semidefinite.

### Main results

* `exists_rephased_inverseMap_activeSectorTraceMatrix_normalized_relations`:
  the inverse-map construction has one rephasing for which positivity,
  primitivity, and both normalized relations hold.
* `exists_activeTraceMatrix_relations_of_isSAL_of_isSourceZCL`:
  the corresponding existence statement from saturation of the area law and source
  zero correlation length.

### References

* [Cirac--Perez-Garcia--Schuch--Verstraete 2017] arXiv:1606.00608,
  Appendix C.2, Lemmas C.4--C.5, lines 1406--1497

**Local fix (inactive sectors):** the physical factorization retains the zero-weight sectors;
the trace matrix is restricted to the nonzero-weight subtype. See
`docs/paper-gaps/cpgsv17_mpdo_sal_zcl_eta_local_structure.tex`. Applies to
`exists_rephased_inverseMap_activeSectorTraceMatrix_normalized_relations`,
`exists_activeTraceMatrix_relations_of_isSAL_of_isSourceZCL`.

**Local fix (periodicity):** The inherited primitivity proof uses closed walks of lengths two
and three in place of blocking periodic components. See the same paper-gap note. Applies to
`exists_rephased_inverseMap_activeSectorTraceMatrix_normalized_relations`,
`exists_activeTraceMatrix_relations_of_isSAL_of_isSourceZCL`.
-/

@[expose] public section

section

open scoped Matrix ComplexOrder BigOperators

namespace MPOTensor.PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D}

/-- For positive semidefinite neighboring operators, the products of the traces of the right and
the left sector tensors, summed over the virtual index, give the active trace matrix.

Source: arXiv:1606.00608, Appendix C.2, equation `Tkn`, lines 1480--1482. -/
theorem rightTrace_mul_leftTrace_eq_map_activeSectorTraceMatrix
    (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    (Matrix.of fun (k : F.ActiveSector p) alpha ↦ (F.rightTensor k alpha).trace) *
        (Matrix.of fun beta (h : F.ActiveSector p) ↦ (F.leftTensor h beta).trace) =
      (F.activeSectorTraceMatrix p).map Complex.ofRealHom := by
  ext k h
  change _ = ((F.neighboringOperator k h).trace.re : ℂ)
  rw [← (hpos k h).isHermitian.trace_eq_ofReal_re]
  change ∑ j, (F.rightTensor (k : Fin F.sectorCount) j).trace *
    (F.leftTensor (h : Fin F.sectorCount) j).trace = _
  simp only [neighboringOperator, Matrix.trace, Matrix.diag, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]

/-- Suppose that the sectors of zero weight do not contribute to the physical trace, that all
neighboring operators are positive semidefinite, and that `c • physTraceTransfer K` is idempotent.
Then the active trace matrix `T` satisfies `(c T)² = (c T)³` and `tr ((c T)^N) = tr (c T)` for
`N ≥ 1`.

The physical-trace transfer restricted to the nonzero-weight sectors is a rectangular product
`L * Q`, and positivity identifies `Q * L` with the complexification of `T`.

Source: arXiv:1606.00608, Appendix C.2, equations `Tkn` and `SALZCL`, lines 1473--1497. -/
theorem activeSectorTraceMatrix_smul_relations
    (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ)
    (hinactive : ∀ k, p k = 0 → ∀ beta alpha,
      (F.leftTensor k beta).trace * (F.rightTensor k alpha).trace = 0)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef) (c : ℝ)
    (hidem : IsIdempotentElem ((c : ℂ) • MPOTensor.physTraceTransfer K)) :
    (c • F.activeSectorTraceMatrix p) ^ 2 = (c • F.activeSectorTraceMatrix p) ^ 3 ∧
      ∀ N : ℕ, 0 < N → Matrix.trace ((c • F.activeSectorTraceMatrix p) ^ N) =
        Matrix.trace (c • F.activeSectorTraceMatrix p) := by
  classical
  let L := Matrix.of fun beta (h : F.ActiveSector p) ↦ (F.leftTensor h beta).trace
  let Q := Matrix.of fun (k : F.ActiveSector p) alpha ↦ (F.rightTensor k alpha).trace
  have hphys : MPOTensor.physTraceTransfer K = L * Q := by
    rw [F.physTraceTransfer_eq_leftTraceMatrix_mul_rightTraceMatrix]
    ext beta alpha
    exact Finset.sum_eq_sum_subtype_ne_zero p _ fun k hk ↦ hinactive k hk beta alpha
  have hrect : IsIdempotentElem (((c : ℂ) • L) * Q) := by
    rwa [Matrix.smul_mul, ← hphys]
  have hmap : (c • F.activeSectorTraceMatrix p).map (⇑Complex.ofRealHom) =
      Q * ((c : ℂ) • L) := by
    rw [Matrix.mul_smul, F.rightTrace_mul_leftTrace_eq_map_activeSectorTraceMatrix p hpos]
    ext k h
    simp
  refine ⟨Matrix.map_injective Complex.ofReal_injective ?_, fun N hN ↦
    Complex.ofReal_injective ?_⟩
  · change Matrix.map _ (⇑Complex.ofRealHom) = Matrix.map _ (⇑Complex.ofRealHom)
    rw [Matrix.map_pow, Matrix.map_pow, hmap]
    exact Matrix.pow_two_eq_pow_three_of_rectangular_idempotent _ Q hrect
  · change Complex.ofRealHom _ = Complex.ofRealHom _
    rw [AddMonoidHom.map_trace Complex.ofRealHom, AddMonoidHom.map_trace Complex.ofRealHom,
      Matrix.map_pow, hmap]
    exact Matrix.trace_pow_eq_trace_of_rectangular_idempotent _ Q hrect N hN

/-- If the tensor of `activeSectorTraceMatrix_smul_relations` has source zero correlation length,
one positive normalization of the active trace matrix satisfies
\[
  \widehat T^2=\widehat T^3,
  \qquad
  \operatorname{tr}(\widehat T^N)=\operatorname{tr}(\widehat T)
  \quad (N\geq1).
\]

Source: arXiv:1606.00608, Appendix C.2, equations `Tkn` and `SALZCL`, lines
1473--1497.  The conclusion does not assert idempotence, rank one, or
semisimplicity of the trace matrix. -/
theorem activeSectorTraceMatrix_normalized_relations_of_isSourceZCL
    (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ)
    (hinactive : ∀ k, p k = 0 → ∀ beta alpha,
      (F.leftTensor k beta).trace * (F.rightTensor k alpha).trace = 0)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    (hZCL : IsSourceZCL K) :
    ∃ lam : ℝ, 0 < lam ∧
      let T := F.activeSectorTraceMatrix p
      ((lam⁻¹ • T) ^ 2 = (lam⁻¹ • T) ^ 3) ∧
        ∀ N : ℕ, 0 < N →
          Matrix.trace ((lam⁻¹ • T) ^ N) = Matrix.trace (lam⁻¹ • T) := by
  obtain ⟨lam, hlam, hidem⟩ := hZCL.normalized_idempotent
  exact ⟨lam, hlam, F.activeSectorTraceMatrix_smul_relations p hinactive hpos lam⁻¹
    (by simpa only [Complex.ofReal_inv] using hidem)⟩

end MPOTensor.PhysicalSectorFactorization

end

section

open scoped Matrix ComplexOrder BigOperators

namespace MPOTensor

attribute [local instance] Classical.decEq Classical.propDecidable

variable {d D : ℕ}
  {rho : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ}

/-- The inverse-map physical-sector factorization admits one coherent
rephasing for which the neighboring operators are positive semidefinite, the
active trace matrix is primitive, and a common positive source normalization
gives the square--cube and positive-power trace relations.

Source: arXiv:1606.00608, Appendix C.2, Lemmas C.4--C.5 (`propSN` and
`SALZCL`), lines 1406--1497.  No idempotence, rank-one, or semisimplicity
conclusion is made. -/
theorem exists_rephased_inverseMap_activeSectorTraceMatrix_normalized_relations
    (K : MPOTensor d D) (hK : Kraus.IsInjective K)
    (R : Matrix (Fin D) (Fin D) ℂ) (hρ : IsThreeSiteClosure K R rho)
    (hη : EtaStructure rho) (alpha beta : Fin D) (hm : R beta alpha ≠ 0)
    (hM : IsMPDO K) (hZCL : IsSourceZCL K) :
    let F := zeroWeightReparameterizedInverseMapPhysicalSectorFactorization
      K hK R hρ hη alpha beta hm
    ∃ (z : Fin F.sectorCount → Circle) (lam : ℝ), 0 < lam ∧
      (∀ k h, ((F.rephase z).neighboringOperator k h).PosSemidef) ∧
        Matrix.IsPrimitive ((F.rephase z).activeSectorTraceMatrix hη.p) ∧
          let T := (F.rephase z).activeSectorTraceMatrix hη.p
          ((lam⁻¹ • T) ^ 2 = (lam⁻¹ • T) ^ 3) ∧
            ∀ N : ℕ, 0 < N →
              Matrix.trace ((lam⁻¹ • T) ^ N) = Matrix.trace (lam⁻¹ • T) := by
  let F := zeroWeightReparameterizedInverseMapPhysicalSectorFactorization
    K hK R hρ hη alpha beta hm
  change ∃ (z : Fin F.sectorCount → Circle) (lam : ℝ), 0 < lam ∧
    (∀ k h, ((F.rephase z).neighboringOperator k h).PosSemidef) ∧
      Matrix.IsPrimitive ((F.rephase z).activeSectorTraceMatrix hη.p) ∧
        let T := (F.rephase z).activeSectorTraceMatrix hη.p
        ((lam⁻¹ • T) ^ 2 = (lam⁻¹ • T) ^ 3) ∧
          ∀ N : ℕ, 0 < N →
            Matrix.trace ((lam⁻¹ • T) ^ N) = Matrix.trace (lam⁻¹ • T)
  obtain ⟨z, hpos, hspan, hnonzero, htriangle, hinactive, _⟩ :=
    exists_rephased_inverseMap_activeSectorTraceMatrix_primitivity_witnesses
      K hK R hρ hη alpha beta hm hM
  have hprim : Matrix.IsPrimitive ((F.rephase z).activeSectorTraceMatrix hη.p) :=
    (F.rephase z).activeSectorTraceMatrix_isPrimitive
      hη.p hpos hspan hnonzero htriangle
  obtain ⟨lam, hlam, hrel⟩ :=
    (F.rephase z).activeSectorTraceMatrix_normalized_relations_of_isSourceZCL
      hη.p (fun k hk beta _ ↦ by rw [hinactive k hk beta, Matrix.trace_zero, zero_mul]) hpos hZCL
  exact ⟨z, lam, hlam, hpos, hprim, hrel⟩

/-- Every injective MPO tensor satisfying saturation of the area law and source zero
correlation length admits a positive physical-sector factorization whose
active trace matrix is primitive and whose common positive normalization
satisfies the square--cube and positive-power trace relations.

The weights are nonnegative and sum to one.  Zero-weight sectors remain in
the physical factorization and are omitted only from the auxiliary trace
matrix.

Source: arXiv:1606.00608, Appendix C.2, Lemmas C.4--C.5 (`propSN` and
`SALZCL`), lines 1406--1497.  The conclusion does not include the invalid
rank-one inference at lines 1498--1499. -/
theorem exists_activeTraceMatrix_relations_of_isSAL_of_isSourceZCL
    (K : MPOTensor d D) (hK : Kraus.IsInjective K) (hSAL : IsSAL K)
    (hZCL : IsSourceZCL K) :
    ∃ (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ) (lam : ℝ),
      0 < lam ∧
        (∀ k, 0 ≤ p k) ∧
          (∑ k, p k) = 1 ∧
            (∀ k h, (F.neighboringOperator k h).PosSemidef) ∧
              Matrix.IsPrimitive (F.activeSectorTraceMatrix p) ∧
                let T := F.activeSectorTraceMatrix p
                ((lam⁻¹ • T) ^ 2 = (lam⁻¹ • T) ^ 3) ∧
                  ∀ N : ℕ, 0 < N →
                    Matrix.trace ((lam⁻¹ • T) ^ N) =
                      Matrix.trace (lam⁻¹ • T) := by
  obtain ⟨hη⟩ := exists_etaStructure_reducedBlockState_of_isSAL K hSAL
  obtain ⟨beta, alpha, hm⟩ :=
    exists_normalizedFourSiteTail_entry_ne_zero
      K ((Classical.choose_spec hSAL).1 4 (by omega))
  let F₀ := zeroWeightReparameterizedInverseMapPhysicalSectorFactorization
    K hK (normalizedFourSiteTail K)
      (isThreeSiteClosure_reducedBlockState K) hη alpha beta hm
  obtain ⟨z, lam, hlam, hpos, hprim, hrel⟩ :=
    exists_rephased_inverseMap_activeSectorTraceMatrix_normalized_relations
      K hK (normalizedFourSiteTail K)
        (isThreeSiteClosure_reducedBlockState K) hη alpha beta hm
          (Classical.choose hSAL) hZCL
  exact ⟨F₀.rephase z, hη.p, lam, hlam, hη.hp_nonneg, hη.hp_sum,
    hpos, hprim, hrel⟩

end MPOTensor

end
