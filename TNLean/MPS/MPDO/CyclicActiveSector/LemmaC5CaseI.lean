/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.MPDO.PhysicalSector.PhysicalSectorTraceMatrix
public import TNLean.MPS.CanonicalForm.Definitions
public import TNLean.MPS.Operator.DensityOperator.ZCL
public import TNLean.MPS.Operator.Simple.SectorEtaOperator
import QICLean.Algebra.Matrix.MatrixCyclicTracePower
import QICLean.Analysis.TraceInequality.MatrixTraceInequalities
import TNLean.MPS.CanonicalForm.NormalBlocks.NormalTensorGauge
import TNLean.MPS.MPDO.PhysicalSector.ActiveSectorTraceMatrixZCL
public import TNLean.MPS.Operator.PhysicalSector.PhysicalSectorProductRealization
import QICLean.Algebra.Kronecker.PiKronecker
import TNLean.MPS.CanonicalForm.VerticalForm.Purity
import TNLean.MPS.Operator.Simple.SectorEtaPositivity
import QICLean.Channel.Schmidt.MaximalOverlap
import TNLean.MPS.MPDO.PhysicalSector.NeighboringTraceObstruction
import QICLean.Algebra.Combinatorics.FinSum
import QICLean.Algebra.PerronFrobenius.Idempotent
import QICLean.Algebra.PerronFrobenius.RankOne
import QICLean.Algebra.PerronFrobenius.Substochastic

/-!
# Lemma C.5 Case I: a normal tensor has one active sector

Let `T_{kh} = Re tr η_{kh}` be the active-sector trace matrix of a normal tensor with literal zero
correlation length, and let `S_{kh} = Re tr η_{kh}²`.  Then there is exactly one active sector and
`T = 1` (`activeSectorTraceMatrix_eq_one_of_literal_ZCL`), which gives the rank-one coefficients of
Lemma `SALZCL` (arXiv:1606.00608, Appendix C.2, lines 1473--1499).

Three facts are combined.

* The self-overlap of `K` on `N` sites is `tr S^N`
  (`mpvOverlap_self_eq_ofReal_trace_activeSectorTraceSqMatrix_pow`), and it tends to one because
  `K` is normal.
* Positivity of `η_{kh}` gives `0 ≤ S_{kh} ≤ T_{kh}²`, hence `tr S^N ≤ ∑ k, ((T^N)_{kk})²`.
* Literal zero correlation length gives `T² = T³`.  Since `T` is primitive, `T² = a bᵀ` with
  positive `a` and `b` such that `∑ k, a_k b_k = 1`, and `T^N = T²` for `N ≥ 2`.

So `1 ≤ ∑ k, (a_k b_k)²`, where the positive numbers `a_k b_k` sum to one; this forces a single
index (`Matrix.IsPrimitive.subsingleton_of_trace_pow_tendsto_one`).  The source argues from trace
powers alone, which is not sufficient; see
<https://sirui-lu.com/QICLean/paper-gaps/cpgsv17_pf_rank_one.pdf>.

## Source fidelity

* Lemma C.4 (`propSN`): arXiv:1606.00608, Appendix C.2, lines 1406--1471
* Lemma C.5 (`SALZCL`): lines 1473--1499
* Cyclic direct-sum form: lines 1580--1593
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder

/-- Let `T` be a primitive real matrix with `T² = T³`, and let `0 ≤ S_{ij} ≤ T_{ij}²`.  If
`tr S^N → 1`, then there is only one index.

Indeed `tr S^N ≤ ∑ i, ((T^N)_{ii})² = ∑ i, (a_i b_i)²` for `N ≥ 2`, where `T² = a bᵀ` with
`a, b > 0` and `∑ i, a_i b_i = 1`; with two or more indices the last sum of squares is less than
one. -/
theorem Matrix.IsPrimitive.subsingleton_of_trace_pow_tendsto_one
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {S T : Matrix n n ℝ}
    (hT : T.IsPrimitive) (hT23 : T ^ 2 = T ^ 3) (hS : ∀ i j, 0 ≤ S i j)
    (hST : ∀ i j, S i j ≤ T i j ^ 2)
    (hlim : Filter.Tendsto (fun N ↦ Matrix.trace (S ^ N)) Filter.atTop (nhds 1)) :
    Subsingleton n := by
  obtain ⟨a, b, ha, hb, hab, hdot⟩ :=
    hT.exists_pos_pow_two_eq_vecMulVec_of_pow_two_eq_pow_three hT23
  have hx : ∀ i, 0 < a i * b i := fun i ↦ mul_pos (ha i) (hb i)
  have hle : 1 ≤ ∑ i, (a i * b i) ^ 2 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc (S ^ N) i i ≤ ((T ⊙ T) ^ N) i i :=
          Matrix.pow_apply_le_pow_apply_of_nonneg_of_le hS
            (fun i j ↦ (hST i j).trans_eq (sq _)) N i i
      _ ≤ ((T ^ N) i i) ^ 2 := Matrix.pow_hadamard_self_apply_le_sq_pow_apply hT.nonneg N i i
      _ = (a i * b i) ^ 2 := by
          rw [Matrix.pow_eq_pow_two_of_pow_two_eq_pow_three hT23 N hN, hab,
            Matrix.vecMulVec_apply]
  by_contra hn
  have : Nontrivial n := not_subsingleton_iff_nontrivial.mp hn
  have hlt : ∀ i, a i * b i < 1 := fun i ↦ by
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← hdot]
    exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (hx j)
      fun k _ _ ↦ (hx k).le
  refine hle.not_gt (lt_of_lt_of_eq (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun i _ ↦ ?_) hdot)
  rw [sq]
  exact mul_lt_of_lt_one_right (hx i) (hlt i)

namespace MPOTensor

section caseI

variable {d D : ℕ} (K : MPOTensor d D)

/-- The active-sector trace-**squared** matrix:
`S_{kh} = Re(tr(η_{kh}²))`.

This is the matrix `S` defined in the Lemma C.5 Case-I proof.
Each entry is bounded above by `T_{kh}²`, where `T` is the active-sector trace matrix.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1473--1499. -/
noncomputable def activeSectorTraceSqMatrix
    (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ) :
    Matrix (F.ActiveSector p) (F.ActiveSector p) ℝ :=
  fun k h ↦ ((F.neighboringOperator k h ^ 2).trace).re

/-- `S_{kh} ≤ T_{kh}²` entrywise. This is the matrix form of the inequality
`Re(tr(A²)) ≤ (Re(tr A))²` for a positive semidefinite matrix `A`.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1474--1476. -/
theorem activeSectorTraceSqMatrix_le_activeSectorTraceMatrix_sq
    (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    (k h : F.ActiveSector p) :
    activeSectorTraceSqMatrix K F p k h ≤
      ((F.activeSectorTraceMatrix p) k h) ^ 2 := by
  dsimp [activeSectorTraceSqMatrix, PhysicalSectorFactorization.activeSectorTraceMatrix]
  simpa using (hpos k h).trace_sq_re_le_trace_re_sq

/-- The squared active-sector trace matrix is entrywise nonnegative.

For a PSD matrix `η`, the trace of `η²` is real and nonnegative (because
`η² = η*ηᴴ` and the Frobenius inner product is nonnegative). -/
theorem activeSectorTraceSqMatrix_nonneg
    (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    (k h : F.ActiveSector p) :
    0 ≤ activeSectorTraceSqMatrix K F p k h := by
  exact (Complex.nonneg_iff.mp ((hpos k h).pow 2).trace_nonneg).1

section overlapFormula

/-- The trace of the doubled MPO is invariant under a physical basis change `U` with
`Uᴴ * U = 1` (an isometry; a unitary in the square case, e.g. `F.physicalIsometry`).

Source: arXiv:1606.00608, Appendix C.2, lines 1434--1448. -/
theorem trace_mpo_conjugatePhysical_mul_self
    (U : Matrix (Fin d) (Fin d) ℂ) (hU : Uᴴ * U = 1) {N : ℕ} :
    Matrix.trace (mpo (conjugatePhysical K U) N * mpo (conjugatePhysical K U) N) =
      Matrix.trace (mpo K N * mpo K N) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [Matrix.trace, Matrix.mul_apply, mpoMatrixEntry]
  have : NeZero N := ⟨hN.ne'⟩
  set W : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
    Matrix.piKronecker fun _ : Fin N ↦ U
  have hW : Wᴴ * W = 1 := Matrix.IsIsometry.piKronecker fun _ ↦ hU
  rw [mpo_conjugatePhysical_eq]
  change Matrix.trace ((W * mpo K N * Wᴴ) * (W * mpo K N * Wᴴ)) = _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ W (mpo K N * Wᴴ), hW, Matrix.one_mul]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [hW, Matrix.mul_one]

/-- A neighboring operator vanishes whenever its target sector is inactive, since the
left sector tensor of an inactive sector vanishes identically.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1473--1499. -/
theorem neighboringOperator_eq_zero_of_inactive_right
    (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ)
    (hinactive : ∀ k, p k = 0 → ∀ beta, F.leftTensor k beta = 0)
    (k h : Fin F.sectorCount) (hh : p h = 0) :
    F.neighboringOperator k h = 0 := by
  ext x y
  simp [PhysicalSectorFactorization.neighboringOperator, hinactive h hh]

/-- The cyclic product of neighboring-operator trace-squares vanishes as soon as one
sector along the cycle is inactive: that sector is the target of some edge in the cycle,
whose neighboring operator (and hence trace-square) vanishes by
`neighboringOperator_eq_zero_of_inactive_right`.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1473--1499. -/
theorem prod_traceSq_eq_zero_of_not_forall_active
    (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ)
    (hinactive : ∀ k, p k = 0 → ∀ beta, F.leftTensor k beta = 0)
    {N : ℕ} [NeZero N] (k : Fin N → Fin F.sectorCount)
    (hk : ¬ ∀ i, p (k i) ≠ 0) :
    ∏ i : Fin N, Matrix.trace ((F.neighboringOperator (k i) (k (i + 1))) ^ 2) = 0 := by
  rw [not_forall] at hk
  obtain ⟨j, hj⟩ := hk
  rw [not_ne_iff] at hj
  apply Finset.prod_eq_zero (Finset.mem_univ (j - 1))
  rw [sub_add_cancel j 1,
    neighboringOperator_eq_zero_of_inactive_right K F p hinactive (k (j - 1)) (k j) hj]
  simp

/-- **Reduction to the active sector.** The full-sector sum of cyclic trace-square
products equals the sum restricted to cyclic labelings by the active sector, since every
term with an inactive label vanishes.

This is the reconciliation between the active-sector-restricted index type
`F.ActiveSector p` and the full-sector index type `Fin F.sectorCount` needed to
assemble the overlap formula.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1473--1499. -/
theorem sum_prod_traceSq_eq_sum_active
    (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ)
    (hinactive : ∀ k, p k = 0 → ∀ beta, F.leftTensor k beta = 0)
    {N : ℕ} [NeZero N] :
    (∑ k : Fin N → Fin F.sectorCount, ∏ i : Fin N,
        Matrix.trace ((F.neighboringOperator (k i) (k (i + 1))) ^ 2)) =
      ∑ k : Fin N → F.ActiveSector p, ∏ i : Fin N,
        Matrix.trace ((F.neighboringOperator (k i : Fin F.sectorCount)
          (k (i + 1) : Fin F.sectorCount)) ^ 2) := by
  rw [show (∑ k : Fin N → Fin F.sectorCount, ∏ i : Fin N,
      Matrix.trace ((F.neighboringOperator (k i) (k (i + 1))) ^ 2)) =
    ∑ k ∈ Finset.univ.filter (fun k : Fin N → Fin F.sectorCount => ∀ i, p (k i) ≠ 0),
      ∏ i : Fin N, Matrix.trace ((F.neighboringOperator (k i) (k (i + 1))) ^ 2) from ?_]
  · refine Finset.sum_bij'
      (fun k hk i => (⟨k i, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hk i⟩ : F.ActiveSector p))
      (fun k' _ i => (k' i : Fin F.sectorCount))
      ?hi ?hj ?left_inv ?right_inv ?h
    case hi => intro k _; exact Finset.mem_univ _
    case hj =>
      intro k' _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun i => (k' i).property
    case left_inv => intro k _; rfl
    case right_inv => intro k' _; rfl
    case h => intro k _; rfl
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : ∀ i, p (k i) ≠ 0
    · simp [hk]
    · rw [ite_eq_right hk, prod_traceSq_eq_zero_of_not_forall_active K F p hinactive k hk]

/-- The trace of the square of the cyclic tensor product of neighboring operators is the product of
the traces of their squares.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1473--1499. -/
theorem PhysicalSectorFactorization.trace_cyclicNeighboringProduct_sq_eq_prod_trace_sq
    {K : MPOTensor d D} (F : PhysicalSectorFactorization K) {N : ℕ} [NeZero N]
    (k : Fin N → Fin F.sectorCount) :
    Matrix.trace ((F.cyclicNeighboringProduct k) ^ 2) =
      ∏ i : Fin N, Matrix.trace ((F.neighboringOperator (k i) (k (i + 1))) ^ 2) := by
  have h : F.cyclicNeighboringProduct k = (Matrix.piKronecker fun i ↦
      F.neighboringOperator (k i) (k (i + 1))).submatrix (F.cyclicEdgeEquiv k)
        (F.cyclicEdgeEquiv k) := by
    ext x y
    simp [PhysicalSectorFactorization.cyclicNeighboringProduct]
  rw [h, sq, Matrix.submatrix_mul_equiv, Matrix.piKronecker_mul, Matrix.trace_submatrix_equiv,
    Matrix.trace_piKronecker]
  simp only [sq]

/-- **The overlap formula.** The doubled-index MPS self-overlap equals the real cast of
`tr(S^N)`, where `S` is the active-sector trace-squared matrix.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1473--1499; the self-overlap
formulation `<V_alpha|V_alpha> = tr(E_alpha^N)` is in Appendix A, proof of Lemma
`equalMPS`, line 1099. -/
theorem mpvOverlap_self_eq_ofReal_trace_activeSectorTraceSqMatrix_pow
    (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    (hinactive : ∀ k, p k = 0 → ∀ beta, F.leftTensor k beta = 0)
    {N : ℕ} [NeZero N] :
    MPTensor.mpvOverlap K K N =
      Complex.ofReal (Matrix.trace ((activeSectorTraceSqMatrix K F p) ^ N)) := by
  have hK : IsMPDO K := F.isMPDO_of_neighboringOperator_pos hpos
  rw [mpvOverlap_self_eq_trace_sq K hK (NeZero.pos N)]
  rw [← trace_mpo_conjugatePhysical_mul_self K F.physicalIsometry
    F.physicalIsometry_isometry (N := N)]
  rw [← Matrix.trace_mul_self_eq_of_reindex_eq (F.physicalConfigEquiv N) _ _
    (F.mpo_sectorCoordinateTensor_eq_reindex_conjugatePhysical N).symm]
  rw [← Matrix.trace_mul_self_eq_of_reindex_eq (F.sectorCoordinateChainEquiv N) _ _
    (F.reindex_mpo_sectorCoordinateTensor_eq_blockDiagonal (N := N))]
  rw [show Matrix.blockDiagonal' (fun k => F.cyclicNeighboringProduct k) *
      Matrix.blockDiagonal' (fun k => F.cyclicNeighboringProduct k) =
      Matrix.blockDiagonal' (fun k => (F.cyclicNeighboringProduct k) ^ 2) from ?_]
  · rw [Matrix.trace_blockDiagonal']
    simp_rw [F.trace_cyclicNeighboringProduct_sq_eq_prod_trace_sq]
    rw [sum_prod_traceSq_eq_sum_active K F p hinactive]
    have hcast : ∀ k : Fin N → F.ActiveSector p, (∏ i : Fin N,
        Matrix.trace ((F.neighboringOperator (k i : Fin F.sectorCount)
          (k (i + 1) : Fin F.sectorCount)) ^ 2)) =
        ((∏ i : Fin N, activeSectorTraceSqMatrix K F p (k i) (k (i + 1)) : ℝ) : ℂ) := by
      intro k
      rw [Complex.ofReal_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [((hpos (k i) (k (i + 1))).pow 2).isHermitian.trace_eq_ofReal_re]
      rfl
    simp_rw [hcast]
    rw [← Complex.ofReal_sum]
    congr 1
    exact (trace_pow_eq_sum_cyclic_product (activeSectorTraceSqMatrix K F p)).symm
  · rw [← Matrix.blockDiagonal'_mul]
    simp [sq]

end overlapFormula

section singletonSector

/-- **The Case-I trace matrix.** Let the neighboring operators of a normal tensor with literal zero
correlation length be positive semidefinite, with vanishing left tensors in the sectors of zero
weight and primitive active-sector trace matrix.  Then there is exactly one active sector, and the
trace matrix is the scalar one.

Source: arXiv:1606.00608, Appendix C.2, Lemma C.5, lines 1473--1499; normal-tensor
self-overlap limit (`equalMPS`) at lines 1080--1100. -/
theorem activeSectorTraceMatrix_eq_one_of_literal_ZCL
    (F : PhysicalSectorFactorization K) (p : Fin F.sectorCount → ℝ)
    (hpos : ∀ k h, (F.neighboringOperator k h).PosSemidef)
    (hprim : (F.activeSectorTraceMatrix p).IsPrimitive)
    (hZCL_sq : physTraceTransfer K * physTraceTransfer K = physTraceTransfer K)
    (hinactive : ∀ k, p k = 0 → ∀ beta, F.leftTensor k beta = 0)
    (hK_normal : MPTensor.IsNormalTensor K) [Nonempty (F.ActiveSector p)] :
    Subsingleton (F.ActiveSector p) ∧ ∀ k h, F.activeSectorTraceMatrix p k h = 1 := by
  have : NeZero D := ⟨hK_normal.bondDim_ne_zero⟩
  have hT23 : F.activeSectorTraceMatrix p ^ 2 = F.activeSectorTraceMatrix p ^ 3 := by
    simpa using (F.activeSectorTraceMatrix_smul_relations p
      (fun k hk beta _ ↦ by rw [hinactive k hk beta, Matrix.trace_zero, zero_mul]) hpos 1
      (by simpa [IsIdempotentElem] using hZCL_sq)).1
  have hlim : Filter.Tendsto (fun N ↦ Matrix.trace (activeSectorTraceSqMatrix K F p ^ N))
      Filter.atTop (nhds 1) := by
    refine Filter.tendsto_ofReal_iff.mp (hK_normal.selfOverlap_tendsto_one.congr' ?_)
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have : NeZero N := ⟨hN.ne'⟩
    exact mpvOverlap_self_eq_ofReal_trace_activeSectorTraceSqMatrix_pow K F p hpos hinactive
  have hsub : Subsingleton (F.ActiveSector p) :=
    hprim.subsingleton_of_trace_pow_tendsto_one hT23 (activeSectorTraceSqMatrix_nonneg K F p hpos)
      (activeSectorTraceSqMatrix_le_activeSectorTraceMatrix_sq K F p hpos) hlim
  refine ⟨hsub, fun k h ↦ ?_⟩
  obtain rfl := Subsingleton.elim k h
  have hsq : (F.activeSectorTraceMatrix p ^ 2) k k = F.activeSectorTraceMatrix p k k ^ 2 := by
    rw [sq, sq, Matrix.mul_apply, Fintype.sum_subsingleton _ k]
  have hcube : (F.activeSectorTraceMatrix p ^ 3) k k =
      F.activeSectorTraceMatrix p k k ^ 2 * F.activeSectorTraceMatrix p k k := by
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_subsingleton _ k, hsq]
  have hne := (hprim.pow_two_pos_of_pow_two_eq_pow_three hT23 k k).ne'
  rw [hsq] at hne
  exact mul_left_cancel₀ hne (by rw [mul_one, ← hcube, ← hT23, hsq])

end singletonSector

end caseI

end MPOTensor
