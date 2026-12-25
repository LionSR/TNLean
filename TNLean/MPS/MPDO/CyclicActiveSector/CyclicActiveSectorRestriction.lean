/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorChainDecomposition
public import TNLean.MPS.MPDO.PhysicalSector.PhysicalSectorTraceMatrix
public import TNLean.MPS.Operator.DensityOperator.ZCL
import TNLean.MPS.MPDO.PhysicalSector.ActiveSectorTraceMatrixZCL
import QICLean.Algebra.PerronFrobenius.Idempotent
import QICLean.Algebra.Combinatorics.IndexInduction
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues
import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorVirtualSpanning
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Cyclic-active physical sectors

For a physical-sector factorization, a sector is cyclic-active when it lies
on a nonempty closed directed walk of nonzero neighboring operators.  This is
stronger than reflexive reachability: the sector must have an outgoing
nonzero edge followed by a return path.

For an injective tensor the virtual matrices of every other sector vanish, so
these sectors can be deleted.  If the neighboring operators are positive
semidefinite, the restricted trace matrix is nonempty and primitive.  Source
zero correlation length then makes the square of a positive normalization of
this restricted matrix a product of a positive column and a positive row.

**Scope restriction (cyclic-active restriction):** All results on
`cyclicActiveSectorTraceMatrix` concern only the positive-length cyclic
support.  They replace the SAL-dependent statement about the full trace matrix
in CPSV16 Lemma `propSN`, and the one-step factorization printed at source line
1613 becomes a factorization of $(\lambda^{-1}T_C)^2$.  The restricted matrix is
not identified with the unreduced Beigi trace matrix.  See
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`.

## References

* Beigi, J. Phys. A 45 (2012) 025306, Lemma 2.1 and Section III.
* arXiv:1606.00608, Appendix C.2, equations `formK` and `etarl`, lines
  1434--1450.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

namespace MPOTensor.PhysicalSectorFactorization

variable {d D N : ℕ} {K : MPOTensor d D}

attribute [local instance] Classical.decEq Classical.propDecidable

/-- A sector lies on a positive-length closed walk in the directed support of
the neighboring operators.

Equivalently, it has an outgoing nonzero neighboring operator whose target
can return through a possibly empty directed path.  The explicit outgoing
edge excludes the empty reflexive walk.

Source: Beigi, J. Phys. A 45 (2012) 025306, directed-cycle discussion in
Section III; arXiv:1606.00608, Appendix C.2, lines 1441--1450. -/
def IsCyclicActiveSector (F : PhysicalSectorFactorization K)
    (k : Fin F.sectorCount) : Prop :=
  ∃ h : Fin F.sectorCount,
    F.neighboringOperator k h ≠ 0 ∧
      Relation.ReflTransGen
        (fun a b ↦ F.neighboringOperator a b ≠ 0) h k

/-- The indicator weight of the sectors lying on a positive-length closed
directed walk.

Source: Beigi, J. Phys. A 45 (2012) 025306, directed-cycle discussion in
Section III; arXiv:1606.00608, Appendix C.2, lines 1441--1450. -/
noncomputable def cyclicActiveWeight (F : PhysicalSectorFactorization K)
    (k : Fin F.sectorCount) : ℝ :=
  by
    classical
    exact if F.IsCyclicActiveSector k then 1 else 0

/-- The cyclic-active indicator is nonzero precisely on sectors which lie on
a positive-length closed walk.

Source: Beigi, J. Phys. A 45 (2012) 025306, directed-cycle discussion in Section III. -/
@[simp] theorem cyclicActiveWeight_ne_zero_iff
    (F : PhysicalSectorFactorization K) (k : Fin F.sectorCount) :
    F.cyclicActiveWeight k ≠ 0 ↔ F.IsCyclicActiveSector k := by
  classical
  simp [cyclicActiveWeight]

/-- The subtype of sectors lying on a positive-length closed directed walk.

Source: Beigi, J. Phys. A 45 (2012) 025306, directed-cycle discussion in Section III. -/
abbrev CyclicActiveSector (F : PhysicalSectorFactorization K) :=
  F.ActiveSector F.cyclicActiveWeight

/-- The real trace matrix restricted to cyclic-active sectors.

Source: arXiv:1606.00608, Appendix C.2, equation `Tkn`, lines 1480--1482. -/
noncomputable abbrev cyclicActiveSectorTraceMatrix
    (F : PhysicalSectorFactorization K) :
    Matrix F.CyclicActiveSector F.CyclicActiveSector ℝ :=
  F.activeSectorTraceMatrix F.cyclicActiveWeight

private theorem exists_incoming_of_edge_reaches
    {V : Type*} {r : V → V → Prop} {k h : V}
    (hkh : r k h) (hreturn : Relation.ReflTransGen r h k) :
    ∃ j, r j k := by
  induction hreturn with
  | refl => exact ⟨h, hkh⟩
  | tail hab hbc ih => exact ⟨_, hbc⟩

private theorem exists_rightTensor_entry_ne_zero_of_neighboringOperator_ne_zero
    (F : PhysicalSectorFactorization K) {k h : Fin F.sectorCount}
    (hkh : F.neighboringOperator k h ≠ 0) :
    ∃ alpha x y, F.rightTensor k alpha x y ≠ 0 := by
  classical
  obtain ⟨x, y, hxy⟩ := Matrix.exists_entry_ne_zero_of_ne_zero _ hkh
  rw [F.neighboringOperator_apply] at hxy
  obtain ⟨alpha, _, halpha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  exact ⟨alpha, x.1, y.1, left_ne_zero_of_mul halpha⟩

private theorem exists_leftTensor_entry_ne_zero_of_neighboringOperator_ne_zero
    (F : PhysicalSectorFactorization K) {k h : Fin F.sectorCount}
    (hkh : F.neighboringOperator k h ≠ 0) :
    ∃ beta x y, F.leftTensor h beta x y ≠ 0 := by
  classical
  obtain ⟨x, y, hxy⟩ := Matrix.exists_entry_ne_zero_of_ne_zero _ hkh
  rw [F.neighboringOperator_apply] at hxy
  obtain ⟨beta, _, hbeta⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
  exact ⟨beta, x.2, y.2, right_ne_zero_of_mul hbeta⟩

/-- Every cyclic-active sector contains a nonzero virtual matrix.

Source: Beigi, J. Phys. A 45 (2012) 025306, Lemma 2.1 and Section III. -/
theorem exists_sectorVirtualMatrix_ne_zero_of_isCyclicActiveSector
    (F : PhysicalSectorFactorization K) {k : Fin F.sectorCount}
    (hk : F.IsCyclicActiveSector k) :
    ∃ x y : F.SectorIndex k, F.sectorVirtualMatrix k x y ≠ 0 := by
  obtain ⟨h, hkh, hreturn⟩ := hk
  obtain ⟨j, hjk⟩ := exists_incoming_of_edge_reaches
    (r := fun a b ↦ F.neighboringOperator a b ≠ 0) hkh hreturn
  obtain ⟨beta, xL, yL, hleft⟩ :=
    F.exists_leftTensor_entry_ne_zero_of_neighboringOperator_ne_zero hjk
  obtain ⟨alpha, xR, yR, hright⟩ :=
    F.exists_rightTensor_entry_ne_zero_of_neighboringOperator_ne_zero hkh
  refine ⟨(xL, xR), (yL, yR), ?_⟩
  intro hzero
  have hentry := congrFun (congrFun hzero beta) alpha
  exact mul_ne_zero hleft hright hentry

/-- If the sector virtual matrices span the full matrix algebra, every sector
containing a nonzero virtual matrix lies on a directed two-cycle.

Source: arXiv:1606.00608, Appendix C.2, Lemma `propSN`, lines 1451--1471. -/
theorem isCyclicActiveSector_of_sectorVirtualMatrix_ne_zero
    (F : PhysicalSectorFactorization K)
    (hspan : Submodule.span ℂ (Set.range F.sectorVirtualMatrixFamily) = ⊤)
    {k : Fin F.sectorCount} {x y : F.SectorIndex k}
    (hA : F.sectorVirtualMatrix k x y ≠ 0) :
    F.IsCyclicActiveSector k := by
  classical
  let A := F.sectorVirtualMatrix k x y
  obtain ⟨Y, htraceY⟩ : ∃ Y : Matrix (Fin D) (Fin D) ℂ,
      Matrix.trace (A * Y) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hA ((Matrix.trace_mul_right_eq_zero_iff A).mp hall)
  have hYmem : Y ∈ Submodule.span ℂ (Set.range F.sectorVirtualMatrixFamily) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hYmem
  have hsum : Matrix.trace
      (A * ∑ q, c q • F.sectorVirtualMatrixFamily q) ≠ 0 := by
    rw [hc]
    exact htraceY
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul] at hsum
  obtain ⟨q, hq⟩ : ∃ q : F.SectorEntryIndex,
      c q * Matrix.trace (A * F.sectorVirtualMatrixFamily q) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hsum (Finset.sum_eq_zero fun q _ ↦ hall q)
  have htrace : Matrix.trace (A * F.sectorVirtualMatrixFamily q) ≠ 0 :=
    right_ne_zero_of_mul hq
  have hAB : A * F.sectorVirtualMatrixFamily q ≠ 0 := by
    intro hzero
    exact htrace (by rw [hzero, Matrix.trace_zero])
  have hBA : F.sectorVirtualMatrixFamily q * A ≠ 0 := by
    intro hzero
    apply htrace
    rw [Matrix.trace_mul_comm, hzero, Matrix.trace_zero]
  have hkq : F.neighboringOperator k q.1 ≠ 0 := by
    intro hzero
    apply hAB
    exact F.sectorVirtualMatrix_mul_eq_zero_of_neighboringOperator_eq_zero
      k q.1 hzero x y q.2.1 q.2.2
  have hqk : F.neighboringOperator q.1 k ≠ 0 := by
    intro hzero
    apply hBA
    exact F.sectorVirtualMatrix_mul_eq_zero_of_neighboringOperator_eq_zero
      q.1 k hzero q.2.1 q.2.2 x y
  exact ⟨q.1, hkq, Relation.ReflTransGen.single hqk⟩

/-- For an injective tensor, every virtual matrix outside cyclic-active
support vanishes.

Source: arXiv:1606.00608, Appendix C.2, Lemma `propSN`, lines 1451--1471. -/
theorem sectorVirtualMatrix_eq_zero_of_not_isCyclicActiveSector
    (F : PhysicalSectorFactorization K) (hK : Kraus.IsInjective K)
    (k : Fin F.sectorCount) (hk : ¬F.IsCyclicActiveSector k)
    (x y : F.SectorIndex k) :
    F.sectorVirtualMatrix k x y = 0 := by
  by_contra hxy
  exact hk (F.isCyclicActiveSector_of_sectorVirtualMatrix_ne_zero
    (F.sectorVirtualMatrixFamily_span_eq_top hK) hxy)

/-- Source ZCL gives the square--cube and constant-trace-power relations for
one positive normalization of the cyclic-active trace matrix.  The sectors outside cyclic-active
support do not contribute to the physical trace, because their virtual matrices vanish.  The
result concerns the restricted trace matrix only, not the unreduced Beigi matrix.

Source: arXiv:1606.00608, Appendix C.2, equations `Tkn` and `SALZCL`, lines
1473--1497, used at Proposition `4to2`, lines 1606--1616. -/
theorem cyclicActiveSectorTraceMatrix_normalized_relations_of_isSourceZCL
    (F : PhysicalSectorFactorization K) (hK : Kraus.IsInjective K)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    (hZCL : IsSourceZCL K) :
    ∃ lam : ℝ, 0 < lam ∧
      let T := F.cyclicActiveSectorTraceMatrix
      ((lam⁻¹ • T) ^ 2 = (lam⁻¹ • T) ^ 3) ∧
        ∀ m : ℕ, 0 < m →
          Matrix.trace ((lam⁻¹ • T) ^ m) = Matrix.trace (lam⁻¹ • T) := by
  refine F.activeSectorTraceMatrix_normalized_relations_of_isSourceZCL F.cyclicActiveWeight
    (fun k hk beta alpha ↦ ?_) hpos hZCL
  have hk' : ¬ F.IsCyclicActiveSector k := fun h ↦ (F.cyclicActiveWeight_ne_zero_iff k).2 h hk
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum]
  exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ congrFun (congrFun
    (F.sectorVirtualMatrix_eq_zero_of_not_isCyclicActiveSector hK k hk' (x, y) (x, y)) beta) alpha

/-- Injectivity reduces full virtual spanning to the cyclic-active sectors.

Source: arXiv:1606.00608, Appendix C.2, Lemma `propSN`, lines 1451--1471. -/
theorem cyclicActiveSectorOneSiteMatrixFamily_span_eq_top
    (F : PhysicalSectorFactorization K) (hK : Kraus.IsInjective K) :
    Submodule.span ℂ
      (Set.range (F.activeSectorOneSiteMatrixFamily F.cyclicActiveWeight)) = ⊤ := by
  apply F.activeSectorOneSiteMatrixFamily_span_eq_top F.cyclicActiveWeight
    (F.sectorVirtualMatrixFamily_span_eq_top hK)
  intro k hk x y
  apply F.sectorVirtualMatrix_eq_zero_of_not_isCyclicActiveSector hK
  intro hactive
  exact (F.cyclicActiveWeight_ne_zero_iff k).2 hactive hk

/-- An injective tensor with nonzero virtual dimension has a cyclic-active
sector.

Source: arXiv:1606.00608, Appendix C.2, Lemma `propSN`, lines 1451--1471. -/
theorem nonempty_cyclicActiveSector
    (F : PhysicalSectorFactorization K) [NeZero D] (hK : Kraus.IsInjective K) :
    Nonempty F.CyclicActiveSector := by
  classical
  have hspan := F.sectorVirtualMatrixFamily_span_eq_top hK
  have hone_mem : (1 : Matrix (Fin D) (Fin D) ℂ) ∈
      Submodule.span ℂ (Set.range F.sectorVirtualMatrixFamily) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).mp hone_mem
  have hsum : (∑ q, c q • F.sectorVirtualMatrixFamily q) ≠ 0 := by
    rw [hc]
    exact one_ne_zero
  obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hmatrix : F.sectorVirtualMatrixFamily q ≠ 0 := by
    intro hzero
    rw [hzero, smul_zero] at hq
    exact hq rfl
  have hactive := F.isCyclicActiveSector_of_sectorVirtualMatrix_ne_zero
    hspan hmatrix
  exact ⟨⟨q.1, (F.cyclicActiveWeight_ne_zero_iff q.1).2 hactive⟩⟩

/-- Every cyclic-active sector contains a nonzero virtual matrix, in the
indicator-weight indexing used by the restricted trace matrix.

Source: arXiv:1606.00608, Appendix C.2, Lemma `propSN`, lines 1451--1471. -/
theorem cyclicActiveSector_exists_sectorVirtualMatrix_ne_zero
    (F : PhysicalSectorFactorization K) (k : F.CyclicActiveSector) :
    ∃ x y : F.SectorIndex k, F.sectorVirtualMatrix k x y ≠ 0 :=
  F.exists_sectorVirtualMatrix_ne_zero_of_isCyclicActiveSector
    ((F.cyclicActiveWeight_ne_zero_iff k).1 k.property)

/-- Every edge between cyclic-active sectors closes through a third
cyclic-active sector when the tensor is injective.

Source: arXiv:1606.00608, Appendix C.2, Lemma `propSN`, lines 1451--1471. -/
theorem exists_cyclicActive_two_edge_return
    (F : PhysicalSectorFactorization K) (hK : Kraus.IsInjective K)
    {k h : F.CyclicActiveSector}
    (hkh : F.neighboringOperator k h ≠ 0) :
    ∃ j : F.CyclicActiveSector,
      F.neighboringOperator h j ≠ 0 ∧ F.neighboringOperator j k ≠ 0 := by
  obtain ⟨j, hhj, hjk⟩ :=
    F.exists_two_edge_return_of_neighboringOperator_ne_zero_of_endpoints
      (F.sectorVirtualMatrixFamily_span_eq_top hK)
      (F.cyclicActiveSector_exists_sectorVirtualMatrix_ne_zero k)
      (F.cyclicActiveSector_exists_sectorVirtualMatrix_ne_zero h) hkh
  have hjactive : F.IsCyclicActiveSector j :=
    ⟨k, hjk, Relation.ReflTransGen.head hkh
      (Relation.ReflTransGen.single hhj)⟩
  exact ⟨⟨j, (F.cyclicActiveWeight_ne_zero_iff j).2 hjactive⟩, hhj, hjk⟩

/-- The trace matrix on cyclic-active sectors is primitive for an injective
tensor with positive semidefinite neighboring operators.

The proof first removes sectors whose virtual matrices vanish, then applies
the directed-cut argument to obtain one strongly connected component.  The
trace pairing supplies closed walks of lengths two and three, hence
aperiodicity.

Source: arXiv:1606.00608, Appendix C.2, Lemma `propSN`, lines 1451--1471;
Beigi, J. Phys. A 45 (2012) 025306, Section III. -/
theorem cyclicActiveSectorTraceMatrix_isPrimitive
    (F : PhysicalSectorFactorization K) (hK : Kraus.IsInjective K)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef) :
    Matrix.IsPrimitive F.cyclicActiveSectorTraceMatrix :=
  F.activeSectorTraceMatrix_isPrimitive F.cyclicActiveWeight hpos
    (F.cyclicActiveSectorOneSiteMatrixFamily_span_eq_top hK)
    F.cyclicActiveSector_exists_sectorVirtualMatrix_ne_zero
    (F.exists_cyclicActive_two_edge_return hK)

/-- Source ZCL gives a strictly positive rank-one factorization of the
normalized two-step trace coefficient on cyclic-active sectors, together with the
square--cube and trace-power relations for the same `λ`:
\[
  (\lambda^{-1}T_C)^2 = (\lambda^{-1}T_C)^3 = a b^{\mathsf T},
  \qquad a_q>0,\quad b_h>0,\quad a\mathbin{\cdot}b=1.
\]

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
theorem exists_normalized_cyclicActiveSectorTraceMatrix_pos_factorization_of_isSourceZCL
    (F : PhysicalSectorFactorization K) (hK : Kraus.IsInjective K)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    (hZCL : IsSourceZCL K) :
    ∃ lam : ℝ, 0 < lam ∧
      ((lam⁻¹ • F.cyclicActiveSectorTraceMatrix) ^ 2 =
        (lam⁻¹ • F.cyclicActiveSectorTraceMatrix) ^ 3) ∧
      (∀ m : ℕ, 0 < m → Matrix.trace ((lam⁻¹ • F.cyclicActiveSectorTraceMatrix) ^ m) =
        Matrix.trace (lam⁻¹ • F.cyclicActiveSectorTraceMatrix)) ∧
      ∃ a b : F.CyclicActiveSector → ℝ,
        (∀ q, 0 < a q) ∧ (∀ h, 0 < b h) ∧
          (lam⁻¹ • F.cyclicActiveSectorTraceMatrix) ^ 2 =
            Matrix.vecMulVec a b ∧
          a ⬝ᵥ b = 1 := by
  have : NeZero D := ⟨hZCL.bondDim_ne_zero⟩
  obtain ⟨lam, hlam, hpow, htr⟩ :=
    F.cyclicActiveSectorTraceMatrix_normalized_relations_of_isSourceZCL
      hK hpos hZCL
  let : Nonempty F.CyclicActiveSector := F.nonempty_cyclicActiveSector hK
  have hprimitive :
      Matrix.IsPrimitive (lam⁻¹ • F.cyclicActiveSectorTraceMatrix) :=
    (F.cyclicActiveSectorTraceMatrix_isPrimitive hK hpos)
      |>.smul_of_pos (inv_pos.mpr hlam)
  obtain ⟨a, b, ha, hb, hab, hdot⟩ :=
    hprimitive.exists_pos_pow_two_eq_vecMulVec_of_pow_two_eq_pow_three hpow
  exact ⟨lam, hlam, hpow, htr, a, b, ha, hb, hab, hdot⟩

end MPOTensor.PhysicalSectorFactorization
