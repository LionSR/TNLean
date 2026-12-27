/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Dimer.VacuumDimer
public import TNLean.MPS.MPDO.Coefficients.RescalingCriterion
public import TNLean.MPS.MPDO.Fusion.PeriodicCoefficientCovariance

/-!
# Genuine length dependence in a normalized fixed point

This answers the question immediately following arXiv:1606.00608,
Theorem 4.14. Both canonical forms of the displayed tensor have a
unit weight. Every choice of vertical form after arbitrary positive
physical blocking retains a coefficient with two distinct roots.
Its Hankel determinant on any three equally spaced positive heights
is strictly positive, and remains nonzero under every fixed nonzero
complex rescaling of the labels.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace MPOTensor.VacuumDimer

open RescalingStableLengthDependentRFP

/-- The vertical multiplicity entries obey the same unit-weight convention
as the horizontal canonical weights. -/
theorem vertical_weightNormalized :
    (∀ i j, ‖presentation.weight i j‖ ≤ 1) ∧ ∃ i j, presentation.weight i j = 1 := by
  refine ⟨?_, ⟨(0 : Fin 2), (0 : Fin 1), rfl⟩⟩
  change ∀ i : Fin 2, ∀ _ : Fin 1, ‖OrthogonalVacuum.weights (25 / 32 : ℂ) i‖ ≤ 1
  intro i _
  fin_cases i
  · exact (norm_one (α := ℂ)).le
  · change ‖(25 / 32 : ℂ)‖ ≤ 1
    norm_num [norm_div]

/-- Strict log-convexity of the dimer self-coefficient on every arithmetic progression. -/
theorem strict_hankel {n r : ℕ} (hr : 0 < r) :
    (1 + (lambda : ℂ) ^ (n + r)) ^ 2 <
      (1 + (lambda : ℂ) ^ n) * (1 + (lambda : ℂ) ^ (n + r + r)) := by
  have h : 0 < lambda := by norm_num [lambda]
  have ht := pow_lt_one₀ h.le (by norm_num [lambda] : lambda < 1) hr.ne'
  have hp : 0 < lambda ^ n * (1 - lambda ^ r) ^ 2 :=
    mul_pos (pow_pos h _) (pow_pos (sub_pos.mpr ht) _)
  apply sub_pos.mp
  convert (show (0 : ℂ) < Complex.ofReal (lambda ^ n * (1 - lambda ^ r) ^ 2) by
    exact_mod_cast hp) using 1
  push_cast
  rw [pow_add, pow_add]
  ring

/-- Multiplying by a nonzero geometric sequence preserves nonvanishing of
equally spaced Hankel determinants. -/
private theorem hankel_rescale {f : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0) {n r : ℕ}
    (h : f (n + r) ^ 2 ≠ f n * f (n + r + r)) :
    (z ^ (n + r) * f (n + r)) ^ 2 ≠
      z ^ n * f n * (z ^ (n + r + r) * f (n + r + r)) := by
  intro he
  apply h
  apply mul_left_cancel₀ (pow_ne_zero (n + r + (n + r)) hz)
  rw [pow_add, ← sq, ← mul_pow, he, pow_add, pow_add]
  ring

/-- Every presentation of the original tensor has a length-dependent coefficient. -/
theorem not_lengthIndependent (K : BNTAlgebraTensorClause tensor) :
    ¬ K.coeffs.LengthIndependent := by
  obtain ⟨e, he⟩ := presentation.coeff_eq_of_same_tensor K
  obtain ⟨a, ha⟩ := e.surjective (1 : Fin 2)
  intro hi
  have h := hi 2 (by decide) a a a
  rw [he 2 (by decide), he 1 one_pos, ha] at h
  change coeffs.coeff 2 1 1 1 = coeffs.coeff 1 1 1 1 at h
  norm_num [coeffs_apply, lambda] at h

/-- In every blocked clause one label has the indicated self-product
coefficient at all positive lengths. -/
theorem blocked_coeff {m : ℕ} (hm : 0 < m) (K : BNTAlgebraTensorClause (tensor.blockOp m)) :
    ∃ a, ∀ L, 0 < L → K.coeffs.coeff L a a a = 1 + (lambda : ℂ) ^ L := by
  obtain ⟨e, he⟩ := isRFPViaTS.coeff_eq_blockOp m hm presentation K
  obtain ⟨a, ha⟩ := e.surjective (1 : Fin 2)
  refine ⟨a, fun L hL ↦ ?_⟩
  rw [he L hL, ha]
  change coeffs.coeff L 1 1 1 = _
  simp [coeffs_apply]

/-- Every canonical fixed-point realization of the *same normalized states*,
even at another bond dimension, has a label with the same two-root
coefficient up to a single geometric factor. -/
theorem coeff_of_same_states {E : ℕ} {N : MPOTensor 5 E}
    (hC : N.IsCanonicalForm) (hP : IsMPDO N) (K : BNTAlgebraTensorClause N)
    (h : ∀ n, 0 < n → normalizedMPO N n = normalizedMPO tensor n) :
    ∃ a, ∀ L, 0 < L → K.coeffs.coeff L a a a =
      ((25 / 32 : ℂ) / K.sectorTrace a) ^ L * (1 + (lambda : ℂ) ^ L) := by
  have ht : (mpo tensor 1).trace ≠ 0 := by rw [trace_mpo one_pos]; norm_num
  obtain ⟨e, he⟩ := presentation.coeff_rescale_sectorTrace_of_normalizedMPO K
    horizontal.isCanonicalForm hC isMPDO hP ht h
  obtain ⟨a, ha⟩ := e.surjective (1 : Fin 2)
  refine ⟨a, fun L hL ↦ ?_⟩
  have hf := he L hL a a a
  have hp : presentation.sectorTrace (1 : Fin 2) = 25 / 32 :=
    Fin.sum_univ_one (fun _ ↦ (25 / 32 : ℂ))
  have hz := (K.sectorTrace_pos a).ne'
  rw [BNTLabelCoefficientFamily.rescale_coeff, BNTLabelCoefficientFamily.rescale_coeff,
    ha, hp, mul_div_cancel_right₀ _ hz,
    mul_div_cancel_right₀ _ (by norm_num : (25 / 32 : ℂ) ≠ 0)] at hf
  apply mul_left_cancel₀ (pow_ne_zero L hz)
  rw [hf, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hz]
  change _ * coeffs.coeff L 1 1 1 = _
  simp [coeffs_apply]

/-- Neither changing the bond dimension nor reblocking nor a choice of
nonzero complex representatives can remove the length dependence for this
normalized periodic family. -/
theorem hankel_of_same_states {E : ℕ} {N : MPOTensor 5 E} (hC : N.IsCanonicalForm)
    (hP : IsMPDO N) (hrfp : IsRFPViaTS N)
    (h : ∀ n, 0 < n → normalizedMPO N n = normalizedMPO tensor n)
    {m : ℕ} (hm : 0 < m) (K : BNTAlgebraTensorClause (N.blockOp m)) :
    ∃ a, ∀ s : Fin K.labelCount → ℂ, (∀ i, s i ≠ 0) → ∀ n r : ℕ, 0 < n → 0 < r →
      ((K.coeffs.rescale s).coeff (n + r) a a a) ^ 2 ≠
        (K.coeffs.rescale s).coeff n a a a * (K.coeffs.rescale s).coeff (n + r + r) a a a := by
  obtain ⟨P⟩ := (isRFPViaTS_iff_hasBNTAlgebraTensorClause hC hP).mp hrfp
  obtain ⟨b, hb⟩ := coeff_of_same_states hC hP P h
  obtain ⟨e, he⟩ := hrfp.coeff_eq_blockOp m hm P K
  obtain ⟨a, ha⟩ := e.surjective b
  refine ⟨a, fun s hs n r hn hr ↦ ?_⟩
  simp only [BNTLabelCoefficientFamily.rescale_coeff]
  refine hankel_rescale (f := fun L ↦ K.coeffs.coeff L a a a)
    (div_ne_zero (mul_ne_zero (hs a) (hs a)) (hs a)) ?_
  rw [he n hn, he (n + r) (by omega), he (n + r + r) (by omega), ha,
    hb n hn, hb (n + r) (by omega), hb (n + r + r) (by omega)]
  exact hankel_rescale (f := fun L ↦ 1 + (lambda : ℂ) ^ L)
    (div_ne_zero (by norm_num) (P.sectorTrace_pos b).ne') (strict_hankel hr).ne

/-- After arbitrary physical blocking, no fixed change of representative
can make even three equally spaced positive heights agree. -/
theorem blocked_rescaled_hankel {m : ℕ} (hm : 0 < m)
    (K : BNTAlgebraTensorClause (tensor.blockOp m)) :
    ∃ a, ∀ s : Fin K.labelCount → ℂ, (∀ i, s i ≠ 0) → ∀ n r : ℕ, 0 < n → 0 < r →
      ((K.coeffs.rescale s).coeff (n + r) a a a) ^ 2 ≠
        (K.coeffs.rescale s).coeff n a a a * (K.coeffs.rescale s).coeff (n + r + r) a a a :=
  hankel_of_same_states horizontal.isCanonicalForm isMPDO isRFPViaTS (fun _ _ ↦ rfl) hm K

/-- **The question after CPSV, Theorem 4.14, lines 995–997.**
An actual fixed point has length-dependent BNT coefficients even with
the global scale convention on both axes. There is no exceptional
vertical presentation and no positive blocking which removes the dependence. -/
theorem exists_normalized_rfp_with_genuine_length_dependence :
    ∃ (M : MPOTensor 5 5) (C : M.CanonicalFormData) (H : BNTAlgebraTensorClause M),
      C.IsWeightNormalized ∧ (∀ i j, ‖H.weight i j‖ ≤ 1) ∧ (∃ i j, H.weight i j = 1) ∧
      IsMPDO M ∧ (∀ N, 0 < N → (mpo M N).trace = 2) ∧ IsRFPViaTS M ∧
      (∀ N (hN : 2 < N), ¬ (pairBondMatrix (M.reducedBlockState N 2 hN.le)).IsPPT) ∧
      (∀ K : BNTAlgebraTensorClause M, ¬ K.coeffs.LengthIndependent) ∧
      ∀ m, 0 < m →
        (∃ B : (M.blockOp m).CanonicalFormData, B.IsWeightNormalized) ∧
        IsRFPViaTS (M.blockOp m) ∧ IsMPDO (M.blockOp m) ∧
        HasBNTAlgebraTensorClause (M.blockOp m) ∧
        ∀ K : BNTAlgebraTensorClause (M.blockOp m), ∃ a,
          ∀ s : Fin K.labelCount → ℂ, (∀ i, s i ≠ 0) → ∀ n r : ℕ, 0 < n → 0 < r →
            ((K.coeffs.rescale s).coeff (n + r) a a a) ^ 2 ≠
              (K.coeffs.rescale s).coeff n a a a *
                (K.coeffs.rescale s).coeff (n + r + r) a a a := by
  refine ⟨tensor, horizontal, presentation, weightNormalized, vertical_weightNormalized.1,
    vertical_weightNormalized.2, isMPDO, fun _ hN ↦ trace_mpo hN, isRFPViaTS,
    fun _ hN ↦ not_isPPT hN, not_lengthIndependent, fun m hm ↦ ?_⟩
  exact ⟨weightNormalized.blockOp m hm, isRFPViaTS.blockOp_of_pos m hm, isMPDO.blockOp m hm,
    isRFPViaTS.hasBNTAlgebraTensorClause_blockOp horizontal.isCanonicalForm isMPDO m hm,
    blocked_rescaled_hankel hm⟩

end MPOTensor.VacuumDimer
