/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.NonCartesianSectors.NonCartesianActiveSectorCandidate
public import TNLean.MPS.Operator.DensityOperator.PhysicalClosure
public import TNLean.MPS.Operator.PhysicalSector.NeighboringPreparation
import TNLean.MPS.MPDO.BNTSectors.BNTChannelComposition
import TNLean.MPS.MPDO.BNTSectors.BNTFactorizationChannels

/-!
# The trace-norm obstruction to the CPSV16 blocking channels

This module studies the four-letter tensor of `NonCartesianActiveSectorCandidate` at the lengths
used in CPSV16, Appendix C.2. For one explicit virtual boundary, the trace norms of the three- and
four-site closures are strictly larger than that of the two-site closure. Consequently no
trace-preserving completely positive map can send every \(\mathcal K_2(X)\) to
\(\mathcal K_3(X)\) or to \(\mathcal K_4(X)\).

A physical-sector factorization with normalized rank-one neighboring traces would make the two-site
blocking a renormalization fixed point, and so give the second of these maps. Hence the tensor has
no such factorization.

## Main results

* `MPOTensor.CPSVBlockingChannelCounterexample.not_exists_two_to_three_site_map`,
  `MPOTensor.CPSVBlockingChannelCounterexample.not_exists_two_to_four_site_map`: the two channels
  do not exist.
* `MPOTensor.NonCartesianActiveSectorCandidate.not_exists_neighboringTraceFactorization`: no
  physical-sector factorization has normalized rank-one neighboring traces.

The source assertion being tested is arXiv:1606.00608, Appendix C.2, Proposition `prop2to5`, lines
1810--1817, under the standing hypotheses at lines 1628--1665. The twice-applied blocking
conclusion occurs at lines 1821--1825.
-/

@[expose] public section

open scoped Matrix BigOperators ComplexOrder MatrixOrder

noncomputable section

namespace MPOTensor.CPSVBlockingChannelCounterexample

open NonCartesianActiveSectorCandidate

/-- The virtual boundary that separates the two- and three-site trace norms. -/
private def obstructionBoundary : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-1, 2 / 5; -5, 0]

/-- The endpoint pairing
\(D_{ik}=r_k X\ell_i\) for `obstructionBoundary`. -/
private def endpointPairing : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1 / 10, -1 / 5, -3 / 10;
     1 / 10, 0, -1 / 10, -1 / 5;
     -4 / 5, -9 / 10, -1, -11 / 10;
     3 / 10, 1 / 5, 1 / 10, 0]

/-- The displayed endpoint pairing is the transpose of \(R X L\). -/
private lemma endpointPairing_eq :
    (rightPairing * obstructionBoundary * leftPairing)ᵀ =
      Matrix.map endpointPairing Complex.ofReal := by
  have hRX : rightPairing * obstructionBoundary =
      !![-1 / 10, 1 / 10; -1 / 5, 1 / 10; -3 / 10, 1 / 10; -2 / 5, 1 / 10] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [rightPairing, obstructionBoundary] <;> norm_num
  rw [hRX]
  ext i j
  rw [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [leftPairing, endpointPairing] <;> norm_num

/-- The rank-one matrix \(\lvert l_i)(r_k\rvert\) joining two sector labels. -/
private def leftRightMatrix (i k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (fun beta ↦ leftPairing beta i)
    (fun alpha ↦ rightPairing k alpha)

/-- Multiplication of the paper's rank-one matrices inserts the neighboring
coefficient \(T_{jk}=(r_j\mathbin|l_k)\). -/
private lemma leftRightMatrix_mul_leftRightMatrix (i j k l : Fin 4) :
    leftRightMatrix i j * leftRightMatrix k l =
      (traceMatrix j k : ℂ) • leftRightMatrix i l := by
  simp only [leftRightMatrix]
  rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
  have hcoeff := congrFun (congrFun rightPairing_mul_leftPairing j) k
  congr 1

/-- Closing \(\lvert l_i)(r_k\rvert\) against the chosen virtual boundary
gives the endpoint coefficient \((r_k|X|l_i)\). -/
private lemma trace_leftRightMatrix_mul_obstructionBoundary (i k : Fin 4) :
    Matrix.trace (leftRightMatrix i k * obstructionBoundary) =
      (endpointPairing i k : ℂ) := by
  rw [Matrix.trace_mul_comm, leftRightMatrix, Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm]
  have hEndpoint := congrFun (congrFun endpointPairing_eq i) k
  rw [Matrix.mul_assoc] at hEndpoint
  simpa [dotProduct, Matrix.mulVec, Matrix.mul_apply] using hEndpoint

/-- The product of the sector matrices along `p` is the product of the transition coefficients
times the rank-one matrix joining the two ends. -/
private lemma prod_sectorMatrix {n : ℕ} (p : Fin (n + 1) → Fin 4) :
    (List.ofFn fun i ↦ sectorMatrix (p i)).prod =
      ((∏ i : Fin n, traceMatrix (p i.castSucc) (p i.succ) : ℝ) : ℂ) •
        leftRightMatrix (p 0) (p (Fin.last n)) := by
  induction n with
  | zero => simp [leftRightMatrix, sectorMatrix]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun i ↦ p i.succ, Matrix.mul_smul]
    change _ • (leftRightMatrix (p 0) (p 0) * _) = _
    rw [leftRightMatrix_mul_leftRightMatrix, smul_smul, Fin.prod_univ_succ, Complex.ofReal_mul,
      mul_comm]
    rfl

/-- The closure on `n + 1` sites is diagonal; its entry at `p` is the product of the `n`
transition coefficients and one endpoint pairing. -/
private lemma physCloseN_obstructionBoundary (n : ℕ) :
    physCloseN tensor (n + 1) obstructionBoundary = Matrix.diagonal fun p ↦
      (((∏ i : Fin n, traceMatrix (p i.castSucc) (p i.succ)) *
        endpointPairing (p 0) (p (Fin.last n)) : ℝ) : ℂ) := by
  ext p q
  rw [physCloseN_apply]
  by_cases h : p = q
  · subst h
    rw [Matrix.diagonal_apply_eq, evalWord_ofFn]
    simp only [tensor, ↓reduceIte]
    rw [prod_sectorMatrix, Matrix.smul_mul, Matrix.trace_smul,
      trace_leftRightMatrix_mul_obstructionBoundary, smul_eq_mul, Complex.ofReal_mul]
  · rw [evalWord_ofFn_eq_zero_of_ne _ (fun i j hij ↦ by simp [tensor, hij]) h,
      Matrix.diagonal_apply_ne _ h, zero_mul, Matrix.trace_zero]

/-- Summing the products of `n` transition coefficients over all paths gives the entries of the
`n`-th power of the transition matrix. -/
private lemma sum_prod_traceMatrix (n : ℕ) (h : Fin 4 → Fin 4 → ℝ) :
    ∑ p : Fin (n + 1) → Fin 4, (∏ i : Fin n, traceMatrix (p i.castSucc) (p i.succ)) *
        h (p 0) (p (Fin.last n)) = ∑ i, ∑ k, (traceMatrix ^ n) i k * h i k := by
  induction n generalizing h with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ ↦ Fin 4).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hstep := ih fun i k ↦ traceMatrix a i * h a k
    simp only [pow_succ', Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) (hstep.trans
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring))
    rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
      ← Fin.succ_castSucc, ← Fin.succ_last]
    ring

/-- A channel taking one real diagonal matrix to another does not increase the sum of the
absolute values of the entries. -/
private lemma sum_abs_le_of_isChannel {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {T : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (hT : IsChannel T) {f : ι → ℝ}
    {g : κ → ℝ} (h : T (Matrix.diagonal fun i ↦ (f i : ℂ)) = Matrix.diagonal fun j ↦ (g j : ℂ)) :
    ∑ j, |g j| ≤ ∑ i, |f i| := by
  let P := T (Matrix.diagonal fun i ↦ ((|f i| : ℝ) : ℂ))
  have hP (c : ℝ) (hc : ∀ i, 0 ≤ |f i| + c * f i) (j : κ) : 0 ≤ (P j j).re + c * g j := by
    have hpos : (Matrix.diagonal fun i ↦ ((|f i| : ℝ) : ℂ) + (c : ℂ) * (f i : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦
        show (0 : ℂ) ≤ _ by exact_mod_cast hc i
    have hj := (hT.map_posSemidef hpos).diag_nonneg (i := j)
    rw [← Matrix.diagonal_add, map_add, show (Matrix.diagonal fun i ↦ (c : ℂ) * (f i : ℂ)) =
      (c : ℂ) • Matrix.diagonal fun i ↦ (f i : ℂ) by ext; simp [Matrix.diagonal_apply], map_smul,
      h] at hj
    simpa [P] using (Complex.le_def.mp hj).1
  calc ∑ j, |g j| ≤ ∑ j, (P j j).re := Finset.sum_le_sum fun j _ ↦ abs_le.mpr
        ⟨by linarith [hP 1 (fun i ↦ by linarith [neg_abs_le (f i)]) j],
          by linarith [hP (-1) (fun i ↦ by linarith [le_abs_self (f i)]) j]⟩
    _ = (Matrix.trace P).re := by simp [Matrix.trace]
    _ = ∑ i, |f i| := by rw [hT.tp]; simp [Matrix.trace]

/-- The absolute values of the entries of the closure on `n + 1` sites add up to
\(\sum_{ik}(T^n)_{ik}\lvert D_{ik}\rvert\). -/
private lemma sum_abs_obstruction (n : ℕ) :
    ∑ p : Fin (n + 1) → Fin 4, |(∏ i : Fin n, traceMatrix (p i.castSucc) (p i.succ)) *
        endpointPairing (p 0) (p (Fin.last n))| =
      ∑ i, ∑ k, (traceMatrix ^ n) i k * |endpointPairing i k| := by
  simp only [abs_mul, Finset.abs_prod, abs_of_pos (traceMatrix_pos _ _)]
  exact sum_prod_traceMatrix n fun i k ↦ |endpointPairing i k|

/-- If \(T^n=T^2\), no channel sends the two-site closures to the closures on `n + 1` sites: the
absolute values of the entries add up to \(337/250\) on two sites and to \(27/20\) on `n + 1`
sites. -/
private lemma not_exists_two_site_map {n : ℕ} (hn : traceMatrix ^ n = traceMatrix ^ 2) :
    ¬ ∃ T : Matrix (Fin 2 → Fin 4) (Fin 2 → Fin 4) ℂ →ₗ[ℂ]
        Matrix (Fin (n + 1) → Fin 4) (Fin (n + 1) → Fin 4) ℂ,
      IsChannel T ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        T (physCloseN tensor 2 X) = physCloseN tensor (n + 1) X := by
  rintro ⟨T, hT, hclose⟩
  have hle := hclose obstructionBoundary
  rw [physCloseN_obstructionBoundary 1, physCloseN_obstructionBoundary n] at hle
  have hsum := sum_abs_le_of_isChannel hT hle
  rw [sum_abs_obstruction, sum_abs_obstruction, hn, traceMatrix_sq, pow_one] at hsum
  norm_num [traceMatrix, endpointPairing, Fin.sum_univ_four, Matrix.cons_val_two,
    Matrix.cons_val_three] at hsum

/-- No trace-preserving completely positive map sends all two-site closures
of the candidate tensor to the corresponding three-site closures.

This is the finite-dimensional channel obstruction used below when the tensor
is placed inside a witness satisfying the standing hypotheses of CPSV16,
Appendix C.2, Proposition `prop2to5`, lines 1628--1665 and 1810--1817. -/
theorem not_exists_two_to_three_site_map :
    ¬ ∃ T : Matrix (Fin 2 → Fin 4) (Fin 2 → Fin 4) ℂ →ₗ[ℂ]
        Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℂ,
      IsChannel T ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        T (physCloseN tensor 2 X) = physCloseN tensor 3 X :=
  not_exists_two_site_map (n := 2) rfl

/-- No trace-preserving completely positive map sends all two-site closures
of the candidate tensor to the corresponding four-site closures.

After lifting to the ambient simple-biCF witness, this also rules out the
twice-blocked refinement conclusion used for the logical implication
`(ii) ⇒ (v)` of CPSV16, Theorem 4.9.  The closing proof at lines 1821--1825
prints the cyclic label `(iii) ⇒ (v)` for this step. -/
theorem not_exists_two_to_four_site_map :
    ¬ ∃ T : Matrix (Fin 2 → Fin 4) (Fin 2 → Fin 4) ℂ →ₗ[ℂ]
        Matrix (Fin 4 → Fin 4) (Fin 4 → Fin 4) ℂ,
      IsChannel T ∧
      ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
        T (physCloseN tensor 2 X) = physCloseN tensor 4 X :=
  not_exists_two_site_map (n := 3) traceMatrix_sq_eq_cube.symm

end MPOTensor.CPSVBlockingChannelCounterexample

namespace MPOTensor.NonCartesianActiveSectorCandidate

/-- The candidate admits no physical-sector factorization satisfying the neighboring trace
factorization required in CPSV16 Proposition C.7: by that proposition the two-site blocking would
be a renormalization fixed point, and its refinement map would send the two-site closures to the
four-site closures. -/
theorem not_exists_neighboringTraceFactorization :
    ¬∃ F : PhysicalSectorFactorization tensor, Nonempty F.NeighboringTraceFactorization := by
  rintro ⟨F, ⟨H⟩⟩
  exact CPSVBlockingChannelCounterexample.not_exists_two_to_four_site_map
    H.blockTwo_isRFPViaTS.exists_isChannel_two_to_four

end MPOTensor.NonCartesianActiveSectorCandidate

end
