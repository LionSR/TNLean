/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.CommutingForm.FixedBondProductEtaTensor
public import TNLean.MPS.MPDO.CyclicActiveSector.CyclicActiveSectorRestriction
import QICLean.Algebra.PerronFrobenius.Idempotent
import TNLean.MPS.MPDO.CyclicActiveSector.CyclicActiveFourthRegionContraction
import TNLean.MPS.MPDO.CyclicActiveSector.SelectedFixedProductSectorVisibility
import TNLean.MPS.CanonicalForm.SimpleMPO.PhysicalSupportSALTransport
import TNLean.MPS.MPDO.CyclicActiveSector.CyclicActiveThreeBoundaryTrace
import TNLean.MPS.MPDO.Entropy.SourceZCLMarginal
import QICLean.Spectral.Eigenvalue.HermitianExtremalEigenvalues

/-!
# Coefficients of adjacent cyclic-active suffix marginals

This file extracts the square--cube relation for the cyclic-active trace
matrix from equality of the normalized marginals obtained by discarding one
and two adjacent suffix sites.

**Scope restriction (cyclic-active coefficient extraction):** The trace-matrix
positivity and square--cube theorems
`cyclicActiveSectorTraceMatrix_pow_two_pos_of_adjacent_marginals`,
`exists_normalized_cyclicActiveSectorTraceMatrix_pow_two_eq_pow_three_of_adjacent_marginals`,
and
`exists_normalized_selectedFixedProduct_cyclicActiveSectorTraceMatrix_pow_two_eq_pow_three`
concern only the restricted cyclic-active trace matrix
`F.cyclicActiveSectorTraceMatrix` and stop at the square--cube relation
preceding rank-one reconstruction. The first two take recurrent retained-path
visibility and neighboring positivity as explicit hypotheses, while the third
does not assume injectivity or source zero correlation length for the selected
fixed-product tensor. The remaining `CommutingForm` lemmas
(`selectedFixedProduct_reducedBlockState_eq_changePhysicalBasis`,
`selectedFixedProduct_reducedBlockState_succ_succ_eq_succ_of_isSourceZCL`,
`selectedFixedProduct_reducedBlockState_add_three_eq_succ_of_isSourceZCL`, and
`exists_pos_trace_mpo_selectedFixedProduct_of_isSourceZCL`) transport exact
reduced states and trace positivity without cyclic-active restriction, with
the three-suffix marginal replacement used later to expose the two-step
cyclic-active coefficient. See
`docs/paper-gaps/cpsv16_commuting_form_to_sal.tex`.

## Reference

* arXiv:1606.00608, Appendix C.2, Proposition 4to2, lines 1606--1617.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder Kronecker

/- These `simp` lemmas search for an `IsEmpty` instance on every index type they meet, which
dominates the elaboration of this file. -/
attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero IsEmpty.exists_iff IsEmpty.forall_iff
  Matrix.trace_eq_zero_of_isEmpty Matrix.dotProduct_of_isEmpty

namespace MPOTensor.PhysicalSectorFactorization

variable {d D : ℕ} {K : MPOTensor d D}

private theorem reducedBlockState_eq_of_mpo_eq_smul
    {E : ℕ} (M : MPOTensor d D) (C : MPOTensor d E)
    (N L : ℕ) (hL : L ≤ N) (c : ℂ) (hc : c ≠ 0)
    (hmpo : mpo M N = c • mpo C N) :
    M.reducedBlockState N L hL = C.reducedBlockState N L hL := by
  have hnormalized : normalizedMPO M N = normalizedMPO C N := by
    rw [normalizedMPO, normalizedMPO, hmpo, Matrix.trace_smul,
      smul_smul, smul_eq_mul]
    congr 1
    field_simp
  unfold reducedBlockState
  rw [hnormalized]

private def appendSectorFiberEquiv
    (F : PhysicalSectorFactorization K)
    {L R : ℕ} {k : Fin L → Fin F.sectorCount}
    {t : Fin R → Fin F.sectorCount} :
    F.SectorChainFiber k × F.SectorChainFiber t ≃
      F.SectorChainFiber (Fin.append k t) where
  toFun xz := F.appendSectorFiber xz.1 xz.2
  invFun w :=
    (fun i ↦ by
      simpa using w (Fin.castAdd R i),
    fun i ↦ by
      simpa using w (Fin.natAdd L i))
  left_inv xz := by
    apply Prod.ext
    · funext i
      simp [appendSectorFiber]
    · funext i
      simp [appendSectorFiber]
  right_inv w := by
    funext i
    refine Fin.addCases (motive := fun i' : Fin (L + R) ↦
      F.appendSectorFiber
        (fun j ↦ by simpa using w (Fin.castAdd R j))
        (fun j ↦ by simpa using w (Fin.natAdd L j)) i' = w i')
      (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp [appendSectorFiber]
    · simp [appendSectorFiber]

private theorem trace_suffixSectorContraction_eq_sum_prod_trace
    (F : PhysicalSectorFactorization K) (R : ℕ) [NeZero R]
    {L : ℕ} (k : Fin L → Fin F.sectorCount) :
    Matrix.trace (F.suffixSectorContraction R k) =
      ∑ t : Fin R → Fin F.sectorCount,
        ∏ i : Fin (L + R),
          Matrix.trace (F.neighboringOperator
            (Fin.append k t i) (Fin.append k t (i + 1))) := by
  classical
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, suffixSectorContraction]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  calc
    (∑ x : F.SectorChainFiber k, ∑ z : F.SectorChainFiber t,
        F.cyclicNeighboringProduct (Fin.append k t)
          (F.appendSectorFiber x z) (F.appendSectorFiber x z)) =
        ∑ xz : F.SectorChainFiber k × F.SectorChainFiber t,
          F.cyclicNeighboringProduct (Fin.append k t)
            (F.appendSectorFiber xz.1 xz.2)
            (F.appendSectorFiber xz.1 xz.2) := by
      simp only [Fintype.sum_prod_type]
    _ = Matrix.trace (F.cyclicNeighboringProduct (Fin.append k t)) := by
      rw [Matrix.trace]
      apply Fintype.sum_equiv (F.appendSectorFiberEquiv)
      intro xz
      simp only [Matrix.diag_apply]
      rfl
    _ = _ := F.trace_cyclicNeighboringProduct_eq_prod_trace (Fin.append k t)

private noncomputable def retainedTraceProduct
    (F : PhysicalSectorFactorization K) {n : ℕ}
    (k : Fin (n + 1) → Fin F.sectorCount) : ℂ :=
  ∏ i : Fin n,
    Matrix.trace (F.neighboringOperator (k i.castSucc) (k i.succ))

/-- The complex matrix of traces of all neighboring operators. -/
private noncomputable def sectorTraceMatrix (F : PhysicalSectorFactorization K) :
    Matrix (Fin F.sectorCount) (Fin F.sectorCount) ℂ :=
  Matrix.of fun q h ↦ (F.neighboringOperator q h).trace

/-- A cyclic product over a word extending `k` by one letter. -/
private theorem prod_cyclic_extend_one {S : Type*} (T : S → S → ℂ) {n : ℕ}
    (k : Fin (n + 1) → S) (s : Fin (n + 2) → S) (hs : ∀ i : Fin (n + 1), s i.castSucc = k i) :
    ∏ i, T (s i) (s (i + 1)) =
      (∏ i : Fin n, T (k i.castSucc) (k i.succ)) *
        (T (k (Fin.last n)) (s (Fin.last _)) * T (s (Fin.last _)) (k 0)) := by
  have h0 : s 0 = k 0 := hs 0
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.last_add_one, h0]
  simp only [Fin.coeSucc_eq_succ, Fin.succ_last, Fin.succ_castSucc, hs, mul_assoc]

/-- A cyclic product over a word extending `k` by two letters. -/
private theorem prod_cyclic_extend_two {S : Type*} (T : S → S → ℂ) {n : ℕ}
    (k : Fin (n + 1) → S) (s : Fin (n + 3) → S)
    (hs : ∀ i : Fin (n + 1), s i.castSucc.castSucc = k i) :
    ∏ i, T (s i) (s (i + 1)) =
      (∏ i : Fin n, T (k i.castSucc) (k i.succ)) *
        (T (k (Fin.last n)) (s (Fin.last _).castSucc) *
          (T (s (Fin.last _).castSucc) (s (Fin.last _)) * T (s (Fin.last _)) (k 0))) := by
  have h0 : s 0 = k 0 := hs 0
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.last_add_one, h0]
  simp only [Fin.coeSucc_eq_succ, Fin.succ_last, Fin.succ_castSucc, hs, mul_assoc]

private theorem trace_suffixSectorContraction_one_eq
    (F : PhysicalSectorFactorization K) {n : ℕ} (k : Fin (n + 1) → Fin F.sectorCount) :
    Matrix.trace (F.suffixSectorContraction 1 k) =
      F.retainedTraceProduct k * (F.sectorTraceMatrix ^ 2) (k (Fin.last n)) (k 0) := by
  rw [F.trace_suffixSectorContraction_eq_sum_prod_trace, pow_two, Matrix.mul_apply,
    Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) _) _ _ fun t ↦ ?_
  have hlast : (Fin.append k t : Fin (n + 1 + 1) → _) (Fin.last (n + 1)) = t 0 :=
    Fin.append_right k t 0
  refine (prod_cyclic_extend_one F.sectorTraceMatrix k
    (Fin.append k t : Fin (n + 1 + 1) → Fin F.sectorCount) fun i ↦ Fin.append_left k t i).trans ?_
  rw [hlast]
  rfl

private theorem trace_suffixSectorContraction_two_eq
    (F : PhysicalSectorFactorization K) {n : ℕ} (k : Fin (n + 1) → Fin F.sectorCount) :
    Matrix.trace (F.suffixSectorContraction 2 k) =
      F.retainedTraceProduct k * (F.sectorTraceMatrix ^ 3) (k (Fin.last n)) (k 0) := by
  rw [F.trace_suffixSectorContraction_eq_sum_prod_trace, pow_succ', pow_two]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv _) _ _ fun t ↦ ?_
  have hlast : (Fin.append k t : Fin (n + 1 + 2) → _) (Fin.last (n + 2)) = t 1 :=
    Fin.append_right k t 1
  have hprev : (Fin.append k t : Fin (n + 1 + 2) → _) (Fin.last (n + 1)).castSucc = t 0 :=
    Fin.append_right k t 0
  refine (prod_cyclic_extend_two F.sectorTraceMatrix k
    (Fin.append k t : Fin (n + 1 + 2) → Fin F.sectorCount) fun i ↦ Fin.append_left k t i).trans ?_
  rw [hlast, hprev]
  rfl

/-- The target of an edge from which one can return to the source lies on a closed walk. -/
private theorem isCyclicActiveSector_of_edge_of_reflTransGen
    (F : PhysicalSectorFactorization K) {q r : Fin F.sectorCount}
    (hqr : F.neighboringOperator q r ≠ 0)
    (hrq : Relation.ReflTransGen (fun a b ↦ F.neighboringOperator a b ≠ 0) r q) :
    F.IsCyclicActiveSector r := by
  rcases hrq.cases_head with rfl | ⟨a, hra, haq⟩
  · exact ⟨r, hqr, .refl⟩
  · exact ⟨a, hra, haq.tail hqr⟩

private theorem reflTransGen_of_sectorTraceMatrix_pow_ne_zero
    (F : PhysicalSectorFactorization K) (m : ℕ) {q h : Fin F.sectorCount}
    (hne : (F.sectorTraceMatrix ^ m) q h ≠ 0) :
    Relation.ReflTransGen (fun a b ↦ F.neighboringOperator a b ≠ 0) q h := by
  induction m generalizing q with
  | zero =>
      rw [pow_zero, Matrix.one_apply] at hne
      rw [(ite_ne_right_iff.mp hne).1]
  | succ m ih =>
      rw [pow_succ', Matrix.mul_apply] at hne
      obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      refine .head (fun hzero ↦ left_ne_zero_of_mul hr ?_) (ih (right_ne_zero_of_mul hr))
      simp [sectorTraceMatrix, hzero]

/-- Between cyclic-active sectors joined by a return walk, powers of the full trace matrix and
of the cyclic-active trace matrix agree, since every intermediate sector lies on a closed walk. -/
private theorem sectorTraceMatrix_pow_apply
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef) (m : ℕ)
    (q h : F.CyclicActiveSector)
    (hreach : Relation.ReflTransGen
      (fun a b : Fin F.sectorCount ↦ F.neighboringOperator a b ≠ 0) h q) :
    (F.sectorTraceMatrix ^ m) q h = ((F.cyclicActiveSectorTraceMatrix ^ m) q h : ℂ) := by
  classical
  induction m generalizing q with
  | zero =>
      simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
      split_ifs <;> simp
  | succ m ih =>
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum]
      symm
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun r hr ↦ ?_)
        fun r ↦ ?_
      · by_contra hne
        have hqr : F.neighboringOperator q r ≠ 0 := fun hzero ↦
          left_ne_zero_of_mul hne (by simp [sectorTraceMatrix, hzero])
        exact hr ⟨⟨r, (F.cyclicActiveWeight_ne_zero_iff r).2
          (F.isCyclicActiveSector_of_edge_of_reflTransGen hqr
            ((F.reflTransGen_of_sectorTraceMatrix_pow_ne_zero m
              (right_ne_zero_of_mul hne)).trans hreach))⟩, rfl⟩
      · have htr := F.neighboringOperator_trace_eq_cyclicActiveSectorTraceMatrix hpos q r
        change _ = (F.neighboringOperator q r).trace * _
        rw [Complex.ofReal_mul, ← htr]
        by_cases hqr : F.neighboringOperator q r = 0
        · simp [hqr]
        · rw [ih r (hreach.tail hqr)]

private theorem normalized_trace_twoSuffix_eq_oneSuffix_of_reducedBlockState_eq
    (F : PhysicalSectorFactorization K) (L : ℕ)
    (hmarg :
      F.sectorCoordinateTensor.reducedBlockState (L + 2) L (by omega) =
        F.sectorCoordinateTensor.reducedBlockState (L + 1) L (by omega))
    (k : Fin L → Fin F.sectorCount) :
    ((Matrix.trace (mpo F.sectorCoordinateTensor (L + 2)))⁻¹ : ℂ) *
        Matrix.trace (F.suffixSectorContraction 2 k) =
      ((Matrix.trace (mpo F.sectorCoordinateTensor (L + 1)))⁻¹ : ℂ) *
        Matrix.trace (F.suffixSectorContraction 1 k) := by
  classical
  have hblocks :
      ((Matrix.trace (mpo F.sectorCoordinateTensor (L + 2)))⁻¹ : ℂ) •
          Matrix.blockDiagonal'
            (fun k : Fin L → Fin F.sectorCount ↦ F.suffixSectorContraction 2 k) =
        ((Matrix.trace (mpo F.sectorCoordinateTensor (L + 1)))⁻¹ : ℂ) •
          Matrix.blockDiagonal'
            (fun k : Fin L → Fin F.sectorCount ↦ F.suffixSectorContraction 1 k) := by
    rw [← F.reindex_reducedBlockState_add_eq_suffixSectorContraction L 2,
      ← F.reindex_reducedBlockState_add_eq_suffixSectorContraction L 1]
    exact congrArg
      (Matrix.reindex (F.sectorCoordinateChainEquiv L)
        (F.sectorCoordinateChainEquiv L)) hmarg
  have hk :
      ((Matrix.trace (mpo F.sectorCoordinateTensor (L + 2)))⁻¹ : ℂ) •
          F.suffixSectorContraction 2 k =
        ((Matrix.trace (mpo F.sectorCoordinateTensor (L + 1)))⁻¹ : ℂ) •
          F.suffixSectorContraction 1 k := by
    ext x y
    have hxy := congrFun (congrFun hblocks ⟨k, x⟩) ⟨k, y⟩
    simpa [Matrix.blockDiagonal'_apply_eq] using hxy
  have htrace := congrArg Matrix.trace hk
  simpa [Matrix.trace_smul] using htrace

private theorem exists_retainedTraceProduct_ne_zero_of_reflTransGen
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (q h : F.CyclicActiveSector)
    (hreach : Relation.ReflTransGen
      (fun a b : F.CyclicActiveSector ↦ F.neighboringOperator a b ≠ 0) h q) :
    ∃ n : ℕ, ∃ k : Fin (n + 1) → Fin F.sectorCount,
      k 0 = h ∧ k (Fin.last n) = q ∧ F.retainedTraceProduct k ≠ 0 := by
  classical
  have hreachRaw : Relation.ReflTransGen
      (fun a b : Fin F.sectorCount ↦ F.neighboringOperator a b ≠ 0) h q := by
    induction hreach with
    | refl => exact .refl
    | tail hab hbc ih => exact ih.tail hbc
  obtain ⟨l, hchain, hlast⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen hreachRaw
  let n := l.length
  let k : Fin (n + 1) → Fin F.sectorCount := fun i ↦ (h.val :: l).get i
  have hk0 : k 0 = h := by simp [k]
  have hklast : k (Fin.last n) = q := by
    change (h.val :: l).get (Fin.last n) = q
    simpa [n, List.get_eq_getElem, List.getLast_eq_getElem] using hlast
  have hedge : ∀ j : Fin n,
      F.neighboringOperator (k j.castSucc) (k j.succ) ≠ 0 := by
    intro j
    have hj1 : (j : ℕ) + 1 < (h.val :: l).length := by
      simp [n]
    have hj0 : (j : ℕ) < (h.val :: l).length := by omega
    have hj := (List.isChain_iff_getElem.mp hchain) (j : ℕ) hj1
    have hleft : k j.castSucc = (h.val :: l)[(j : ℕ)]'hj0 := by
      simp [k, List.get_eq_getElem]
    have hright : k j.succ = (h.val :: l)[(j : ℕ) + 1]'hj1 := by
      simp [k, List.get_eq_getElem]
    rw [hleft, hright]
    exact hj
  refine ⟨n, k, hk0, hklast, ?_⟩
  rw [retainedTraceProduct]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
    ne_of_gt ((hpos _ _).trace_pos_of_ne_zero (hedge j))

private theorem cyclicActiveSectorTraceMatrix_isIrreducible_of_reflTransGen
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (hreach : ∀ q h : F.CyclicActiveSector,
      Relation.ReflTransGen
        (fun a b : F.CyclicActiveSector ↦ F.neighboringOperator a b ≠ 0) q h) :
    Matrix.IsIrreducible F.cyclicActiveSectorTraceMatrix := by
  classical
  let : Quiver F.CyclicActiveSector :=
    Matrix.toQuiver F.cyclicActiveSectorTraceMatrix
  refine ⟨F.activeSectorTraceMatrix_nonneg F.cyclicActiveWeight hpos, ?_⟩
  have hconnected : Quiver.IsStronglyConnected F.CyclicActiveSector := by
    intro q h
    have hqh := hreach q h
    induction hqh with
    | refl => exact ⟨Quiver.Path.nil⟩
    | tail hab hbc ih =>
        exact ⟨ih.some.cons (PLift.up
          ((F.activeSectorTraceMatrix_pos_iff F.cyclicActiveWeight hpos _ _).2 hbc))⟩
  cases isEmpty_or_nonempty F.CyclicActiveSector with
  | inl hempty =>
      intro q
      exact isEmptyElim q
  | inr hnonempty =>
      let q : F.CyclicActiveSector := Classical.choice hnonempty
      have hqactive : F.IsCyclicActiveSector q :=
        (F.cyclicActiveWeight_ne_zero_iff q).1 q.property
      obtain ⟨h, hqh, hhq⟩ := hqactive
      have hhactive : F.IsCyclicActiveSector h :=
        F.isCyclicActiveSector_of_edge_of_reflTransGen hqh hhq
      let h' : F.CyclicActiveSector :=
        ⟨h, (F.cyclicActiveWeight_ne_zero_iff h).2 hhactive⟩
      exact hconnected.isSStronglyConnected_of_hom
        (PLift.up
          ((F.activeSectorTraceMatrix_pos_iff F.cyclicActiveWeight hpos q h').2 hqh))

private theorem reflTransGen_val (F : PhysicalSectorFactorization K) {q h : F.CyclicActiveSector}
    (hreach : Relation.ReflTransGen
      (fun a b : F.CyclicActiveSector ↦ F.neighboringOperator a b ≠ 0) q h) :
    Relation.ReflTransGen
      (fun a b : Fin F.sectorCount ↦ F.neighboringOperator a b ≠ 0) q h :=
  hreach.lift Subtype.val fun _ _ hab ↦ hab

/-- Along a walk with nonzero traces, equality of adjacent marginals relates the cube of the
cyclic-active trace matrix to its square at the endpoints of the walk. -/
private theorem cyclicActiveSectorTraceMatrix_pow_three_apply_of_adjacent_marginals
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef) {n : ℕ}
    (hmarg : F.sectorCoordinateTensor.reducedBlockState (n + 3) (n + 1) (by omega) =
      F.sectorCoordinateTensor.reducedBlockState (n + 2) (n + 1) (by omega))
    {z₂ z₁ : ℝ} (hz₂ : 0 < z₂) (hz₁ : 0 < z₁)
    (htrace₂ : Matrix.trace (mpo F.sectorCoordinateTensor (n + 3)) = (z₂ : ℂ))
    (htrace₁ : Matrix.trace (mpo F.sectorCoordinateTensor (n + 2)) = (z₁ : ℂ))
    {q h : F.CyclicActiveSector}
    (hreach : Relation.ReflTransGen
      (fun a b : F.CyclicActiveSector ↦ F.neighboringOperator a b ≠ 0) h q)
    {k : Fin (n + 1) → Fin F.sectorCount} (hk0 : k 0 = h) (hklast : k (Fin.last n) = q)
    (hkne : F.retainedTraceProduct k ≠ 0) :
    (F.cyclicActiveSectorTraceMatrix ^ 3) q h =
      z₂ / z₁ * (F.cyclicActiveSectorTraceMatrix ^ 2) q h := by
  have hnorm :=
    F.normalized_trace_twoSuffix_eq_oneSuffix_of_reducedBlockState_eq (n + 1) hmarg k
  rw [F.trace_suffixSectorContraction_two_eq, F.trace_suffixSectorContraction_one_eq, hklast, hk0,
    F.sectorTraceMatrix_pow_apply hpos 3 q h (F.reflTransGen_val hreach),
    F.sectorTraceMatrix_pow_apply hpos 2 q h (F.reflTransGen_val hreach),
    htrace₂, htrace₁] at hnorm
  have hz₂' : (z₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₂.ne'
  have hz₁' : (z₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₁.ne'
  field_simp at hnorm
  have hreal : z₁ * (F.cyclicActiveSectorTraceMatrix ^ 3) q h =
      z₂ * (F.cyclicActiveSectorTraceMatrix ^ 2) q h := by
    have := hnorm
    norm_cast at this
    linarith
  field_simp
  linarith

/-- Adjacent normalized marginal equality makes the square of the
cyclic-active trace matrix strictly positive, provided every ordered pair of
cyclic-active sectors is visible in a retained block.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
theorem cyclicActiveSectorTraceMatrix_pow_two_pos_of_adjacent_marginals
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (hreach : ∀ q h : F.CyclicActiveSector,
      Relation.ReflTransGen
        (fun a b : F.CyclicActiveSector ↦ F.neighboringOperator a b ≠ 0) q h)
    (hmarg : ∀ L, 0 < L →
      F.sectorCoordinateTensor.reducedBlockState (L + 2) L (by omega) =
        F.sectorCoordinateTensor.reducedBlockState (L + 1) L (by omega))
    (htrace : ∀ N, 2 ≤ N → ∃ z : ℝ, 0 < z ∧
      Matrix.trace (mpo F.sectorCoordinateTensor N) = (z : ℂ)) :
    ∀ q h, 0 < (F.cyclicActiveSectorTraceMatrix ^ 2) q h := by
  classical
  apply (F.cyclicActiveSectorTraceMatrix_isIrreducible_of_reflTransGen hpos
    hreach).pow_two_pos_of_pow_two_support_eq_pow_three_support
  intro q h
  obtain ⟨n, k, hk0, hklast, hkne⟩ :=
    F.exists_retainedTraceProduct_ne_zero_of_reflTransGen hpos q h (hreach h q)
  obtain ⟨z₂, hz₂, htrace₂⟩ := htrace (n + 3) (by omega)
  obtain ⟨z₁, hz₁, htrace₁⟩ := htrace (n + 2) (by omega)
  rw [F.cyclicActiveSectorTraceMatrix_pow_three_apply_of_adjacent_marginals hpos
    (hmarg (n + 1) (by omega)) hz₂ hz₁ htrace₂ htrace₁ (hreach h q) hk0 hklast hkne]
  exact (mul_pos_iff_of_pos_left (div_pos hz₂ hz₁)).symm

/-- Adjacent normalized marginal equality determines a common positive
normalization for which the square and cube of the cyclic-active trace matrix
coincide.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1617. -/
theorem exists_normalized_cyclicActiveSectorTraceMatrix_pow_two_eq_pow_three_of_adjacent_marginals
    (F : PhysicalSectorFactorization K)
    (hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef)
    (hreach : ∀ q h : F.CyclicActiveSector,
      Relation.ReflTransGen
        (fun a b : F.CyclicActiveSector ↦ F.neighboringOperator a b ≠ 0) q h)
    (hmarg : ∀ L, 0 < L →
      F.sectorCoordinateTensor.reducedBlockState (L + 2) L (by omega) =
        F.sectorCoordinateTensor.reducedBlockState (L + 1) L (by omega))
    (htrace : ∀ N, 2 ≤ N → ∃ z : ℝ, 0 < z ∧
      Matrix.trace (mpo F.sectorCoordinateTensor N) = (z : ℂ)) :
    ∃ lam : ℝ, 0 < lam ∧
      (lam⁻¹ • F.cyclicActiveSectorTraceMatrix) ^ 2 =
        (lam⁻¹ • F.cyclicActiveSectorTraceMatrix) ^ 3 := by
  classical
  let T := F.cyclicActiveSectorTraceMatrix
  have hirr : Matrix.IsIrreducible F.cyclicActiveSectorTraceMatrix :=
    F.cyclicActiveSectorTraceMatrix_isIrreducible_of_reflTransGen hpos hreach
  have hTtwo : ∀ q h, 0 < (T ^ 2) q h :=
    F.cyclicActiveSectorTraceMatrix_pow_two_pos_of_adjacent_marginals
      hpos hreach hmarg htrace
  obtain ⟨z₅, hz₅, htrace₅⟩ := htrace 5 (by omega)
  obtain ⟨z₄, hz₄, htrace₄⟩ := htrace 4 (by omega)
  let lam := z₅ / z₄
  have hlam : 0 < lam := div_pos hz₅ hz₄
  refine ⟨lam, hlam, ?_⟩
  have hscale : T ^ 3 = lam • T ^ 2 := by
    ext q h
    have hTtwohq := hTtwo h q
    rw [pow_two, Matrix.mul_apply] at hTtwohq
    obtain ⟨r, -, hprod⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun r _ ↦
        mul_nonneg (hirr.nonneg h r) (hirr.nonneg r q))).1 hTtwohq
    have hhr : 0 < T h r :=
      pos_of_mul_pos_left hprod (hirr.nonneg r q)
    have hrq : 0 < T r q :=
      pos_of_mul_pos_right hprod (hirr.nonneg h r)
    let k : Fin 3 → Fin F.sectorCount := ![h.val, r.val, q.val]
    have hk0 : k 0 = h := by simp [k]
    have hklast : k (Fin.last 2) = q := by simp [k]
    have hkne : F.retainedTraceProduct k ≠ 0 := by
      rw [retainedTraceProduct]
      have htracehr :
          Matrix.trace (F.neighboringOperator h r) ≠ 0 := by
        rw [F.neighboringOperator_trace_eq_cyclicActiveSectorTraceMatrix hpos]
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hhr)
      have htracerq :
          Matrix.trace (F.neighboringOperator r q) ≠ 0 := by
        rw [F.neighboringOperator_trace_eq_cyclicActiveSectorTraceMatrix hpos]
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hrq)
      simp only [Fin.prod_univ_two]
      dsimp [k]
      change Matrix.trace (F.neighboringOperator h r) *
        Matrix.trace (F.neighboringOperator r q) ≠ 0
      exact mul_ne_zero htracehr htracerq
    exact F.cyclicActiveSectorTraceMatrix_pow_three_apply_of_adjacent_marginals hpos
      (hmarg 3 (by omega)) hz₅ hz₄ htrace₅ htrace₄ (hreach h q) hk0 hklast hkne
  rw [smul_pow, smul_pow, hscale, smul_smul]
  congr 1
  field_simp

end MPOTensor.PhysicalSectorFactorization

namespace MPOTensor.CommutingForm

variable {d D : ℕ} {K : MPOTensor d D}

/-- At every realized chain length, the selected fixed-product tensor and
the source tensor in the selected physical coordinates have the same
normalized reduced states.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1597--1613. -/
theorem selectedFixedProduct_reducedBlockState_eq_changePhysicalBasis
    (data : CommutingForm K)
    (N L : ℕ) (hN : 2 ≤ N) (hL : L ≤ N) :
    let F :=
      data.fixedProductTensorDataPhysicalSectorFactorization
    F.sectorCoordinateTensor.reducedBlockState N L hL =
      MPOTensor.reducedBlockState (PhysicalSectorFactorization.changePhysicalBasis
        F.physicalCoordinateMatrix K) N L hL := by
  let F :=
    data.fixedProductTensorDataPhysicalSectorFactorization
  let M :=
    PhysicalSectorFactorization.changePhysicalBasis
      F.physicalCoordinateMatrix K
  obtain ⟨c, hc, hclosed⟩ :=
    data.exists_positive_scalar_mpo_changePhysicalBasis_eq_smul_selected N hN
  exact (PhysicalSectorFactorization.reducedBlockState_eq_of_mpo_eq_smul
    M F.sectorCoordinateTensor N L hL (c : ℂ)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hc)) hclosed).symm

private theorem selectedFixedProduct_reducedBlockState_eq_of_source_eq
    (data : CommutingForm K)
    (N₁ N₂ L : ℕ) (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂)
    (hL₁ : L ≤ N₁) (hL₂ : L ≤ N₂)
    (hsource :
      K.reducedBlockState N₁ L hL₁ =
        K.reducedBlockState N₂ L hL₂) :
    let F :=
      data.fixedProductTensorDataPhysicalSectorFactorization
    F.sectorCoordinateTensor.reducedBlockState N₁ L hL₁ =
      F.sectorCoordinateTensor.reducedBlockState N₂ L hL₂ := by
  let F :=
    data.fixedProductTensorDataPhysicalSectorFactorization
  let U := F.physicalCoordinateMatrix
  let M : MPOTensor _ D := PhysicalSectorFactorization.changePhysicalBasis U K
  calc
    F.sectorCoordinateTensor.reducedBlockState N₁ L hL₁ =
        M.reducedBlockState N₁ L hL₁ :=
      data.selectedFixedProduct_reducedBlockState_eq_changePhysicalBasis
        N₁ L hN₁ hL₁
    _ = singleKrausMap (Matrix.piKronecker fun _ : Fin L ↦ U)
        (K.reducedBlockState N₁ L hL₁) :=
      reducedBlockState_changePhysicalBasis_of_isometry
        U F.physicalCoordinateMatrix_isometry K N₁ L hL₁
    _ = singleKrausMap (Matrix.piKronecker fun _ : Fin L ↦ U)
        (K.reducedBlockState N₂ L hL₂) := by rw [hsource]
    _ = M.reducedBlockState N₂ L hL₂ := by
      symm
      exact reducedBlockState_changePhysicalBasis_of_isometry
        U F.physicalCoordinateMatrix_isometry K N₂ L hL₂
    _ = F.sectorCoordinateTensor.reducedBlockState N₂ L hL₂ :=
      (data.selectedFixedProduct_reducedBlockState_eq_changePhysicalBasis
        N₂ L hN₂ hL₂).symm

/-- Source zero correlation length transports adjacent normalized marginal
stability to the selected fixed-product tensor in its physical-sector
coordinates.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1603--1613. -/
theorem selectedFixedProduct_reducedBlockState_succ_succ_eq_succ_of_isSourceZCL
    (data : CommutingForm K) (hZCL : IsSourceZCL K)
    (L : ℕ) (hL : 0 < L) :
    let F :=
      data.fixedProductTensorDataPhysicalSectorFactorization
    F.sectorCoordinateTensor.reducedBlockState (L + 2) L (by omega) =
      F.sectorCoordinateTensor.reducedBlockState (L + 1) L (by omega) := by
  apply data.selectedFixedProduct_reducedBlockState_eq_of_source_eq
      (hN₁ := by omega) (hN₂ := by omega)
  exact K.reducedBlockState_succ_succ_eq_succ_of_isSourceZCL hZCL L

/-- Source zero correlation length transports the three-suffix/one-suffix
normalized marginal identity to the selected fixed-product tensor.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1606--1613. -/
theorem selectedFixedProduct_reducedBlockState_add_three_eq_succ_of_isSourceZCL
    (data : CommutingForm K) (hZCL : IsSourceZCL K)
    (L : ℕ) (hL : 0 < L) :
    let F :=
      data.fixedProductTensorDataPhysicalSectorFactorization
    F.sectorCoordinateTensor.reducedBlockState (L + 3) L (by omega) =
      F.sectorCoordinateTensor.reducedBlockState (L + 1) L (by omega) := by
  apply data.selectedFixedProduct_reducedBlockState_eq_of_source_eq
      (hN₁ := by omega) (hN₂ := by omega)
  exact K.reducedBlockState_add_three_eq_succ_of_isSourceZCL hZCL L

/-- Every selected fixed-product periodic operator of length at least two has
a strictly positive real trace under source zero correlation length.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1597--1613. -/
theorem exists_pos_trace_mpo_selectedFixedProduct_of_isSourceZCL
    (data : CommutingForm K) (hZCL : IsSourceZCL K)
    (N : ℕ) (hN : 2 ≤ N) :
    let F :=
      data.fixedProductTensorDataPhysicalSectorFactorization
    ∃ z : ℝ, 0 < z ∧
      Matrix.trace (mpo F.sectorCoordinateTensor N) = (z : ℂ) := by
  let F :=
    data.fixedProductTensorDataPhysicalSectorFactorization
  let U := F.physicalCoordinateMatrix
  let M : MPOTensor _ D := PhysicalSectorFactorization.changePhysicalBasis U K
  let : NeZero N := ⟨by omega⟩
  have hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef :=
    data.fixedProductTensorDataPhysicalSectorFactorization_neighboring_pos
  obtain ⟨c, _, hclosed⟩ :=
    data.exists_positive_scalar_mpo_changePhysicalBasis_eq_smul_selected N hN
  have hsourceTraceNe : Matrix.trace (mpo K N) ≠ 0 :=
    trace_mpo_ne_zero_of_isSourceZCL K hZCL (by omega)
  have hchangeTraceNe : Matrix.trace (mpo M N) ≠ 0 := by
    rw [trace_mpo_changePhysicalBasis_of_isometry
      U F.physicalCoordinateMatrix_isometry K N]
    exact hsourceTraceNe
  have hclosedTrace := congrArg Matrix.trace hclosed
  rw [Matrix.trace_smul] at hclosedTrace
  have hselectedTraceNe :
      Matrix.trace (mpo F.sectorCoordinateTensor N) ≠ 0 := by
    intro hzero
    apply hchangeTraceNe
    rw [hclosedTrace, hzero, smul_eq_mul, mul_zero]
  have hselectedPos :
      0 < Matrix.trace (mpo F.sectorCoordinateTensor N) :=
    (F.mpo_sectorCoordinateTensor_posSemidef hpos).trace_pos_of_ne_zero
      (fun hzero ↦ hselectedTraceNe (by rw [hzero, Matrix.trace_zero]))
  obtain ⟨hre, him⟩ := Complex.pos_iff.mp hselectedPos
  refine ⟨(Matrix.trace (mpo F.sectorCoordinateTensor N)).re, hre, ?_⟩
  apply Complex.ext
  · rfl
  · simpa using him.symm

/-- For the selected fixed-product realization of a source-ZCL tensor with a commuting form,
the cyclic-active trace matrix admits a positive normalization whose
square equals its cube.

Source: arXiv:1606.00608, Appendix C.2, Proposition `4to2`, lines
1597--1619. -/
theorem exists_normalized_selectedFixedProduct_cyclicActiveSectorTraceMatrix_pow_two_eq_pow_three
    (hK : Kraus.IsInjective K) (data : CommutingForm K)
    (hZCL : IsSourceZCL K) :
    let F :=
      data.fixedProductTensorDataPhysicalSectorFactorization
    ∃ lam : ℝ, 0 < lam ∧
      (lam⁻¹ • F.cyclicActiveSectorTraceMatrix) ^ 2 =
        (lam⁻¹ • F.cyclicActiveSectorTraceMatrix) ^ 3 := by
  classical
  let F :=
    data.fixedProductTensorDataPhysicalSectorFactorization
  have hpos : ∀ q h, (F.neighboringOperator q h).PosSemidef :=
    data.fixedProductTensorDataPhysicalSectorFactorization_neighboring_pos
  have hreach : ∀ q h : F.CyclicActiveSector,
      Relation.ReflTransGen
        (fun a b : F.CyclicActiveSector ↦ F.neighboringOperator a b ≠ 0) q h := by
    intro q h
    exact data.selectedFixedProduct_cyclicActive_reflTransGen_neighboringOperator_ne_zero
      hK q h
  have hmarg : ∀ L, 0 < L →
      F.sectorCoordinateTensor.reducedBlockState (L + 2) L (by omega) =
        F.sectorCoordinateTensor.reducedBlockState (L + 1) L (by omega) := by
    intro L hL
    exact data.selectedFixedProduct_reducedBlockState_succ_succ_eq_succ_of_isSourceZCL
      hZCL L hL
  have htrace : ∀ N, 2 ≤ N → ∃ z : ℝ, 0 < z ∧
      Matrix.trace (mpo F.sectorCoordinateTensor N) = (z : ℂ) := by
    intro N hN
    exact data.exists_pos_trace_mpo_selectedFixedProduct_of_isSourceZCL hZCL N hN
  exact F.exists_normalized_cyclicActiveSectorTraceMatrix_pow_two_eq_pow_three_of_adjacent_marginals
    hpos hreach hmarg htrace

end MPOTensor.CommutingForm
