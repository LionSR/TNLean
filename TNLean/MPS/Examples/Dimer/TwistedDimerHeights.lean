/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dimer.TwistedDimerBNTAlgebraClause
public import TNLean.MPS.MPDO.Coefficients.DiagonalRatio
public import TNLean.MPS.MPDO.Fusion.PeriodicCoefficientCovariance
import TNLean.MPS.Examples.Dimer.TwistedDimerViaTS
import TNLean.MPS.Examples.Dimer.TwistedDimerFactorStates
import TNLean.MPS.Examples.Dimer.TwistedDimerHorizontalCF
import TNLean.MPS.Examples.Dimer.TwistedDimerDensityOperator

/-!
# The height is determined by the multiplication table of the twisted dimer

The two flags of the existing twisted dimer give a stronger obstruction
than fixed rescalings of the normal tensors in arXiv:1606.00608, Theorem
4.14(ii). Even independent rescalings and permutations of the operators
at each height cannot identify the tables at two distinct positive heights.
The same holds for any physical blockings and any canonical fixed-point
realizations of the same normalized rings.
-/

@[expose] public section

open scoped ComplexOrder

namespace MPOTensor.TwistedDimer

open BNTLabelCoefficientFamily

/-- The three possible values of the diagonal ratio at any positive height. -/
theorem diagonalRatio_eq_pow (L : ℕ) (a b : Fin 2) :
    twoLabelCoeffs.diagonalRatio L a b =
      (↑(if a = b then (1 : ℝ) else if a = 0 then 49 else 1 / 49) : ℂ) ^ L := by
  simp only [diagonalRatio, twoLabelCoeffs_coeff]
  fin_cases a <;> fin_cases b <;>
    norm_num [IsSameChannel, alpha, beta, ← mul_pow, ← div_pow, pow_right_comm _ L 2]

private theorem height_eq {L K : ℕ} (hL : 0 < L) (a b : Fin 2)
    (h : twoLabelCoeffs.diagonalRatio L 0 1 = twoLabelCoeffs.diagonalRatio K a b) :
    L = K := by
  rw [diagonalRatio_eq_pow, diagonalRatio_eq_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h
  have hu : (1 : ℝ) < 49 ^ L := one_lt_pow₀ (by norm_num) hL.ne'
  norm_num at h
  split_ifs at h
  · exact (hu.ne h.symm).elim
  · exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 49)).injective h
  · exact (hu.not_ge (h.le.trans (pow_le_one₀ (by norm_num) (by norm_num)))).elim

/-- Physical grouping and changes of canonical realization preserve all
the ratios, after one identification of flags. -/
theorem exists_diagonalRatio_eq {E m : ℕ} {M : MPOTensor 8 E}
    (hM : M.IsCanonicalForm) (hP : IsMPDO M) (hr : IsRFPViaTS M)
    (h : ∀ n, 0 < n → normalizedMPO M n = normalizedMPO T n)
    (hm : 0 < m) (H : BNTAlgebraTensorClause (M.blockOp m)) :
    ∃ e : Fin H.labelCount ≃ Fin 2, ∀ L, 0 < L → ∀ a b,
      H.coeffs.diagonalRatio L a b = twoLabelCoeffs.diagonalRatio L (e a) (e b) := by
  obtain ⟨A⟩ := (isRFPViaTS_iff_hasBNTAlgebraTensorClause hM hP).mp hr
  obtain ⟨f, hf⟩ := hr.coeff_eq_blockOp m hm A H
  let B := T_bntAlgebraTensorClause
  have ht : (mpo T 1).trace ≠ 0 := by rw [trace_mpo_T one_pos]; exact one_ne_zero
  obtain ⟨e, he⟩ := B.coeff_rescale_sectorTrace_of_normalizedMPO A T_isCanonicalForm hM
    T_isMPDO hP ht h
  refine ⟨f.trans e, fun L hL a b ↦ ?_⟩
  change _ = B.coeffs.diagonalRatio L (e (f a)) (e (f b))
  have ha : H.coeffs.diagonalRatio L a b = A.coeffs.diagonalRatio L (f a) (f b) := by
    simp only [diagonalRatio, hf L hL]
  rw [ha, ← diagonalRatio_rescale A.coeffs A.sectorTrace (fun i ↦ (A.sectorTrace_pos i).ne'),
    ← diagonalRatio_rescale B.coeffs B.sectorTrace (fun i ↦ (B.sectorTrace_pos i).ne')]
  simp only [diagonalRatio, he L hL]

/-- A canonical realization of the exact periodic operators automatically
has the same channels. Every chosen vertical decomposition after any
physical grouping carries a fusion law with the indicated ratios. -/
theorem exists_fusion_of_same_mpo {E m : ℕ} {M : MPOTensor 8 E}
    (hM : M.IsCanonicalForm) (h : ∀ n, 0 < n → mpo M n = mpo T n)
    (hm : 0 < m) (P : CPSVVerticalDecomposition (M.blockOp m)) :
    IsRFPViaTS M ∧ ∃ H : BNTAlgebraTensorClause (M.blockOp m),
      H.toCPSVVerticalDecomposition = P ∧
      ∃ e : Fin H.labelCount ≃ Fin 2, ∀ L, 0 < L → ∀ a b,
        H.coeffs.diagonalRatio L a b = twoLabelCoeffs.diagonalRatio L (e a) (e b) := by
  have hP : IsMPDO M := by
    intro n hn
    rw [h n hn]
    exact T_isMPDO n hn
  have hr := isRFPViaTS_T.of_proportional (z := 1) hM fun n hn ↦ by rw [one_smul, h n hn]
  obtain ⟨A⟩ := (isRFPViaTS_iff_hasBNTAlgebraTensorClause hM hP).mp hr
  obtain ⟨H, hH⟩ := A.exists_of_matched P
    (hr.matched_blockOp m hm A.toCPSVVerticalDecomposition P).symm
  exact ⟨hr, H, hH, exists_diagonalRatio_eq hM hP hr
    (fun n hn ↦ by rw [normalizedMPO, normalizedMPO, h n hn]) hm H⟩

/-- Even if the individual operators are scaled independently at the
two heights and the labels permuted, equivalent tables have the same
height. The two realizations and the two physical blockings may differ. -/
theorem height_eq_of_diagonal_equiv {D E m n L K : ℕ} {M : MPOTensor 8 D} {N : MPOTensor 8 E}
    (hM : M.IsCanonicalForm) (hP : IsMPDO M) (hr : IsRFPViaTS M)
    (h : ∀ k, 0 < k → normalizedMPO M k = normalizedMPO T k)
    (hN : N.IsCanonicalForm) (hQ : IsMPDO N) (hr' : IsRFPViaTS N)
    (h' : ∀ k, 0 < k → normalizedMPO N k = normalizedMPO T k)
    (hm : 0 < m) (hn : 0 < n)
    (A : BNTAlgebraTensorClause (M.blockOp m)) (B : BNTAlgebraTensorClause (N.blockOp n))
    (hL : 0 < L) (hK : 0 < K) (e : Fin A.labelCount ≃ Fin B.labelCount)
    (s : Fin A.labelCount → ℂ) (hs : ∀ i, s i ≠ 0)
    (he : ∀ a b c, A.coeffs.coeff L a b c =
      (s a * s b / s c) * B.coeffs.coeff K (e a) (e b) (e c)) :
    L = K := by
  obtain ⟨f, hf⟩ := exists_diagonalRatio_eq hM hP hr h hm A
  obtain ⟨g, hg⟩ := exists_diagonalRatio_eq hN hQ hr' h' hn B
  have hrat := diagonalRatio_eq e s hs he (f.symm 0) (f.symm 1)
  rw [hf L hL, hg K hK, f.apply_symm_apply, f.apply_symm_apply] at hrat
  exact height_eq hL _ _ hrat

end MPOTensor.TwistedDimer
