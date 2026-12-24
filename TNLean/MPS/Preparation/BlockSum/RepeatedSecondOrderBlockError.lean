/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.FixedPointApproximation.SecondOrderOverlap
public import TNLean.MPS.Preparation.BlockSum.RelativePositivePart
import TNLean.MPS.Preparation.BlockSum.RelativePolarCompression
import QICLean.Analysis.Norm.NormedRingTelescoping
import QICLean.Analysis.Norm.UnitNormalizationDistance
import QICLean.Analysis.Real.PowerExponential
import TNLean.MPS.CanonicalForm.FixedPointApproximation.ApproximationError
import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockError
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockOverlap
import TNLean.MPS.Preparation.BlockSum.RepeatedOverlappingBlockWeights

/-!
# The approximation error for repeated overlapping blocks

Malz, Styliaris, Wei, and Cirac (arXiv:2307.01696, Supplemental Material, Lemma 1'(ii)) bound the
error of the approximating state of a tensor that is not normal by `O((N/q) e^{-γ q/ξ_diag})` for
`0 < γ < 1/2`. This file proves that, for every number of blocks `M ≥ 1` and every `0 < γ < 2`, the
corrected approximating state for a direct sum of normal left-canonical tensors with arbitrary
nonzero complex copy weights has error at most `C y exp(C y)` and `C' y`, where
`y = M exp(-γ q/ξ)` (`exists_approximationError_le_repeatedOverlappingBlockSum` and
`exists_approximationError_le_mul_repeatedOverlappingBlockSum`). The constants are
independent of all nonzero complex copy weights, even when their power sums nearly cancel.
Both overlap and target-norm errors are estimated relative to `∑ⱼ |βⱼ|²`; this positive
quantity is never bounded below uniformly.

The range `γ < 2` comes from quadratic estimates, stated with `2γ`, `0 < γ < 1`, in place of `γ`.
For `M ≥ 2`, the relative-row overlaps have the quadratic rate by
`exists_norm_relative_row_overlap_sub_ite_le_exp_sq`, and the relative target-norm error
decays as `exp(-γ Mq/ξ) ≤ exp(-2γ q/ξ)`. For `M = 1`, a quadratic projection estimate in
pair coordinates (`norm_mpvState_sq_sub_norm_sum_mpvOverlap_sq_div_le`) bounds the error by
`O(exp(-2γ q/ξ))` using `‖(P - P_∞) C⁻¹‖ ≤ K exp(-γ q/ξ)` directly
(`exists_approximationError_le_repeatedOverlappingBlockSum_sq_one`). Short block lengths and
the range `C y ≥ 1` use the trivial error bound.

The range `1/2 ≤ γ < 2` is a project refinement of arXiv:2307.01696, Supplemental Material,
Lemma 1′(ii), eq. `eq:fid_err_gen_non_normal`.

**Local fix (corrected multiplicity state):** the approximating state uses the rank-one copy
isometries `L_j` of the corrected block form in place of eq. (S7). Documented in
`docs/paper-gaps/mswc24_repeated_block_corrected_state.tex`.

**Local fix (mixed-transfer rate):** the correlation length `ξ` bounds both the subleading
eigenvalues of the diagonal transfer maps and all eigenvalues of the mixed transfer maps of
distinct blocks, in place of `ξ_diag`. Documented in
`docs/paper-gaps/mswc24_block_form_mixed_overlap.tex`.
-/

@[expose] public section

open MPTensor
open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
  InnerProductSpace

namespace MPSTensor

variable {d D b : ℕ} {m Dj : Fin b → ℕ}
  {Aj : (j : Fin b) → MPSTensor d (Dj j)}
  {ι : (j : Fin b) → Fin (m j) → Fin (Dj j) → Fin D}

/-- **Spectral rate of the relative-row overlaps.** For normal left-canonical blocks
with normalized positive definite fixed points and a common strict spectral bound for
the diagonal and mixed transfer maps, the relative-row overlap differs from its limit
by at most `C y exp(C y)`, where `y = M exp(-2γ q/ξ)`, once `q ≥ q₀`, `q ≠ 0`,
`M ≥ 2` and `C y < 1`. Both `C` and `q₀` are independent of the nonzero complex copy
weights; no lower bound on their moduli or their power sums is imposed.

This is an intermediate estimate for the corrected multiplicity state and corrected
mixed-transfer rate of arXiv:2307.01696, Supplemental Material, Lemma 1′(ii),
eq. `eq:fid_err_gen_non_normal`. It does not assert a normalized-state error bound or
an estimate for `M = 1`. The strict exponential-base hypothesis excludes the degenerate
convention `correlationLength 0 = 0`. -/
theorem exists_norm_relative_row_overlap_sub_ite_le_exp_sq
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' →
      ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ}
    (hσ : ∀ j, (σ j).PosDef) (htr : ∀ j, (σ j).trace = 1)
    (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    {lam₂ : ℂ} (hl : ‖lam₂‖ < 1)
    (hlam : ∀ j μ', Module.End.HasEigenvalue (Kraus.mapLM (Aj j)) μ' →
      μ' ≠ 1 → ‖μ'‖ ≤ ‖lam₂‖)
    (hmix : ∀ j j', j ≠ j' → ∀ μ',
      Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' → ‖μ'‖ ≤ ‖lam₂‖)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1)
    (hx1 : Real.exp (-γ / correlationLength lam₂) < 1) (j j' : Fin b) :
    ∃ C : ℝ, 0 < C ∧ ∃ q₀ : ℕ, ∀ (μ : CopyWeights b m) (q : ℕ),
      q₀ ≤ q → q ≠ 0 → ∀ M : ℕ, 2 ≤ M →
      let y := (M : ℝ) * Real.exp (-(2 * γ) * q / correlationLength lam₂)
      C * y < 1 →
      ‖mpvOverlap (ofPhysicalMatrixLM
          (relativeRow (repeatedBlockSum Aj ι μ) ι μ q j j'))
          (fixedPointTensor (σ j)) M - (if j = j' then 1 else 0)‖ ≤
        C * y * Real.exp (C * y) := by
  classical
  obtain ⟨K, hK, q₀, hrow⟩ := exists_norm_relativeRow_sub_le hι hdisj hN hA hσ htr hfix
    hl hlam hmix hγ0 hγ hx1
  obtain ⟨C₀, hC₀, hgen⟩ := exists_norm_relative_row_overlap_sub_ite_le_sq hι hdisj σ
    (fun k => (hσ k).posSemidef) htr hfix j j'
  refine ⟨C₀ * K ^ 2 + 1, by positivity, q₀, fun μ q hq hq0 M hM => ?_⟩
  dsimp only
  intro hsmall
  let δ := K * Real.exp (-γ / correlationLength lam₂) ^ q
  let y := (M : ℝ) * Real.exp (-(2 * γ) * q / correlationLength lam₂)
  have hy0 : 0 ≤ y := by positivity
  have hC : C₀ * K ^ 2 ≤ C₀ * K ^ 2 + 1 := by linarith
  have hy : (M : ℝ) * δ ^ 2 = K ^ 2 * y := by
    dsimp only [δ, y]
    rw [Real.exp_neg_mul_div_eq_pow, exp_neg_two_mul_div_correlationLength,
      mul_pow, ← pow_mul, ← pow_mul, mul_comm q 2]
    ring
  have hsmall' : C₀ * (M * δ ^ 2) < 1 := by
    rw [hy]
    calc
      _ = (C₀ * K ^ 2) * y := by ring
      _ ≤ (C₀ * K ^ 2 + 1) * y := mul_le_mul_of_nonneg_right hC hy0
      _ < 1 := hsmall
  have h := hgen μ q hq0 δ M hM (hrow μ q hq hq0).2 hsmall'
  rw [hy] at h
  refine h.trans ?_
  calc
    _ = (C₀ * K ^ 2) * y * Real.exp ((C₀ * K ^ 2) * y) := by ring_nf
    _ ≤ (C₀ * K ^ 2 + 1) * y * Real.exp ((C₀ * K ^ 2 + 1) * y) := by
      have h0 : 0 ≤ C₀ * K ^ 2 := by positivity
      exact mul_mul_exp_mul_le (h0.trans hC) hy0 hC hC

private lemma norm_lt_one_of_exp_neg_div_correlationLength_lt_one {lam₂ : ℂ} {γ : ℝ}
    (hγ0 : 0 < γ) (hx1 : Real.exp (-γ / correlationLength lam₂) < 1) : ‖lam₂‖ < 1 := by
  rw [neg_div_correlationLength, Real.exp_lt_one_iff] at hx1
  have hlog : Real.log ‖lam₂‖ < 0 := by
    by_contra h
    nlinarith [not_lt.mp h]
  rcases (norm_nonneg lam₂).lt_or_eq with hpos | h0
  · exact (Real.log_neg_iff hpos).mp hlog
  · rw [← h0, Real.log_zero] at hlog; exact absurd hlog (lt_irrefl 0)

private lemma norm_sum_star_mul_sum_div_sub_one_le {b : ℕ} {β : Fin b → ℂ} {w : Fin b → Fin b → ℂ}
    {bb : ℝ} (hbb : 0 < bb) (hbb_eq : bb = ∑ l, ‖β l‖ ^ 2)
    (hβle : ∀ j, ‖β j‖ ≤ Real.sqrt bb) :
    ‖(∑ j, star (β j) * ∑ j', β j' * w j j') / (bb : ℂ) - 1‖ ≤
      ∑ p : Fin b × Fin b, ‖w p.fst p.snd - (if p.fst = p.snd then 1 else 0)‖ := by
  have hbbC : (bb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbb.ne'
  have hrw : (∑ j, star (β j) * ∑ j', β j' * w j j') / (bb : ℂ) - 1 =
      (∑ p : Fin b × Fin b, star (β p.fst) * β p.snd *
        (w p.fst p.snd - (if p.fst = p.snd then 1 else 0))) / (bb : ℂ) := by
    rw [eq_div_iff hbbC, sub_mul, div_mul_cancel₀ _ hbbC, one_mul]
    simp only [hbb_eq, Complex.ofReal_sum, Fintype.sum_prod_type, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  rw [hrw, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hbb, div_le_iff₀ hbb]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [norm_mul, norm_mul, norm_star, mul_comm _ bb]
  gcongr
  calc ‖β p.fst‖ * ‖β p.snd‖ ≤ Real.sqrt bb * Real.sqrt bb := by
        gcongr
        · exact hβle p.fst
        · exact hβle p.snd
    _ = bb := Real.mul_self_sqrt hbb.le

/-- **Second-order normalized-state error for at least two blocks.** Under the hypotheses
of `exists_approximationError_le_repeatedOverlappingBlockSum`, the corrected approximating
state satisfies `ε ≤ C y exp(C y)`, `y = M exp(-2γ q/ξ)`, for every `M ≥ 2` and every
block length `q`. The constant precedes all nonzero complex copy weights; the only
condition on their power sums is `β ≠ 0`, needed to define a normalized seed.

Project refinement of arXiv:2307.01696, Supplemental Material, Lemma 1′(ii),
eq. `eq:fid_err_gen_non_normal`, for the corrected state and mixed-transfer rate.
The statement is explicitly restricted to `M ≥ 2`; no one-block estimate is assumed. -/
theorem exists_approximationError_le_repeatedOverlappingBlockSum_sq_of_two_le
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' →
      ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    {lam₂ : ℂ}
    (hlam : ∀ j μ', Module.End.HasEigenvalue (Kraus.mapLM (Aj j)) μ' →
      μ' ≠ 1 → ‖μ'‖ ≤ ‖lam₂‖)
    (hmix : ∀ j j', j ≠ j' → ∀ μ',
      Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' → ‖μ'‖ ≤ ‖lam₂‖)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : CopyWeights b m, ∀ (q M : ℕ) [NeZero M],
      2 ≤ M → bntWeight μ (M * q) ≠ 0 →
      1 - ‖copyApproxOverlap (repeatedBlockSum Aj ι μ) q M
          (ghzAmplitude (bntWeight μ (M * q))) (copyIsometry ι μ q) σ‖ ≤
        C * (M * Real.exp (-(2 * γ) * q / correlationLength lam₂)) *
            Real.exp (C * (M * Real.exp (-(2 * γ) * q / correlationLength lam₂))) := by
  set x := Real.exp (-γ / correlationLength lam₂) with hx_def
  have hx0 : 0 < x := Real.exp_pos _
  have hxq : ∀ q : ℕ, Real.exp (-(2 * γ) * q / correlationLength lam₂) =
      (x ^ 2) ^ q := fun q => by
    rw [Real.exp_neg_mul_div_eq_pow, exp_neg_two_mul_div_correlationLength]
  simp_rw [hxq]
  have htriv : ∀ (C : ℝ), 1 ≤ C → ∀ (μ : CopyWeights b m) (q M : ℕ) [NeZero M],
      1 ≤ C * ((M : ℝ) * (x ^ 2) ^ q) →
      1 - ‖copyApproxOverlap (repeatedBlockSum Aj ι μ) q M
          (ghzAmplitude (bntWeight μ (M * q))) (copyIsometry ι μ q) σ‖ ≤
        C * (M * (x ^ 2) ^ q) * Real.exp (C * (M * (x ^ 2) ^ q)) := fun C _ μ q M _ hu => by
    have h2 : 1 ≤ Real.exp (C * (M * (x ^ 2) ^ q)) := Real.one_le_exp (by linarith only [hu])
    nlinarith only [hu, h2,
      norm_nonneg (copyApproxOverlap (repeatedBlockSum Aj ι μ) q M
        (ghzAmplitude (bntWeight μ (M * q))) (copyIsometry ι μ q) σ)]
  rcases le_or_gt 1 x with hx1 | hx1
  · -- For `e^{-γ/ξ} ≥ 1` the rate is at least `1` and the bound is trivial.
    refine ⟨1, one_pos, fun μ q M _ _ _ => htriv 1 le_rfl μ q M ?_⟩
    have := one_le_pow₀ (one_le_pow₀ hx1 (n := 2)) (n := q)
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
    rw [one_mul]
    exact one_le_mul_of_one_le_of_one_le hM this
  have hl : ‖lam₂‖ < 1 := norm_lt_one_of_exp_neg_div_correlationLength_lt_one hγ0 hx1
  have hz := fun j j' => exists_norm_relative_row_overlap_sub_ite_le_exp_sq hι hdisj
    hN hA hσ htr hfix hl hlam hmix hγ0 hγ hx1 j j'
  choose C₀ hC₀ q₀ hgen using hz
  set Q := ∑ p : Fin b × Fin b, q₀ p.1 p.2
  have hQ : ∀ p : Fin b × Fin b, q₀ p.1 p.2 ≤ Q := fun p =>
    Finset.single_le_sum (f := fun p : Fin b × Fin b => q₀ p.1 p.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  obtain ⟨Kt, hKt, hnorm⟩ :=
    exists_abs_sum_norm_sq_sum_mpv_sub_le hN hA hσ htr hfix hl hlam hmix hγ0 hγ
  set Cz : Fin b × Fin b → ℝ := fun p => C₀ p.1 p.2
  have hCz : ∀ p, 0 < Cz p := fun p => hC₀ p.1 p.2
  set S := ∑ p, Cz p
  have hS : 0 ≤ S := Finset.sum_nonneg fun p _ => (hCz p).le
  have hx2 : 0 < x ^ 2 := pow_pos hx0 2
  have hx21 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1.le
  have hxq₀ : 0 < (x ^ 2) ^ Q := pow_pos hx2 Q
  have hCS : ∀ p, Cz p ≤ S := fun p =>
    Finset.single_le_sum (fun p _ => (hCz p).le) (Finset.mem_univ p)
  have hSsum : S = ∑ p, Cz p := rfl
  clear_value S Q
  obtain ⟨Cf, hCf0, hCf, hCfQ⟩ : ∃ Cf : ℝ, 0 < Cf ∧ S + Kt + 1 ≤ Cf ∧ ((x ^ 2) ^ Q)⁻¹ ≤ Cf := by
    have h := inv_pos.2 hxq₀
    exact ⟨S + Kt + 1 + ((x ^ 2) ^ Q)⁻¹, by linarith only [hS, hKt, h], by linarith only [h],
      by linarith only [hS, hKt]⟩
  have hCf1 : 1 ≤ Cf := by linarith only [hS, hKt, hCf]
  have hSC : S ≤ Cf := by linarith only [hKt, hCf]
  refine ⟨Cf, hCf0, fun μ q M _ hM2 hβ => ?_⟩
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  set u := (M : ℝ) * (x ^ 2) ^ q
  have hu : 0 ≤ u := by positivity
  have hqu : (x ^ 2) ^ q ≤ u := le_mul_of_one_le_left (pow_nonneg hx2.le q) hM
  -- Short blocks: the trivial bound.
  by_cases hshort : q = 0 ∨ q < Q
  · refine htriv Cf hCf1 μ q M ?_
    have hxle : (x ^ 2) ^ Q ≤ (x ^ 2) ^ q := by
      rcases hshort with h | h
      · subst h; exact pow_le_one₀ hx2.le hx21
      · exact pow_le_pow_of_le_one hx2.le hx21 h.le
    have h1 : 1 ≤ ((x ^ 2) ^ Q)⁻¹ * (x ^ 2) ^ q := by
      rw [inv_mul_eq_div, le_div_iff₀ hxq₀, one_mul]; exact hxle
    exact h1.trans (mul_le_mul hCfQ hqu (pow_nonneg hx2.le q) hCf0.le)
  rw [not_or, not_lt] at hshort
  obtain ⟨hq0, hq⟩ := hshort
  by_cases hbig : 1 ≤ Cf * u
  · exact htriv Cf hCf1 μ q M hbig
  have hsmall : Cf * u < 1 := lt_of_not_ge hbig
  -- The ingredients.
  set A := repeatedBlockSum Aj ι μ
  set β := bntWeight μ (M * q)
  set bb : ℝ := ∑ l, ‖β l‖ ^ 2
  have hbb : 0 < bb := sum_norm_sq_pos_of_ne_zero hβ
  have hsb : 0 < Real.sqrt bb := Real.sqrt_pos.2 hbb
  have hβle : ∀ j, ‖β j‖ ≤ Real.sqrt bb := fun j =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖β j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j))
  set P := Matrix.polarPos (physicalMatrix (Kraus.block A q))
  set w : Fin b → Fin b → ℂ := fun j j' =>
    mpvOverlap (ofPhysicalMatrixLM (relativeRow A ι μ q j j')) (fixedPointTensor (σ j)) M
  set z : Fin b → ℂ := fun j =>
    mpvOverlap (ofPhysicalMatrixLM ((copyIsometry ι μ q j)ᴴ * P)) (fixedPointTensor (σ j)) M
  have hzw : ∀ j, z j = ∑ j', β j' * w j j' := fun j =>
    mpvOverlap_conjTranspose_copyIsometry_mul_polarPos hι hdisj μ hq0 j
      _ M
  set v := copyApproxVector A q M (ghzAmplitude β) (copyIsometry ι μ q) σ
  set num := ∑ τ, star (v τ) * mpv A (Kraus.blockConfigEquiv (Fin d) M q τ)
  set Sz := ∑ j, star (β j) * z j
  have hnum : num = ((Real.sqrt bb : ℝ) : ℂ)⁻¹ * Sz := by
    simp only [num, v, sum_star_copyApproxVector_mul_mpv, Sz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ghzAmplitude, star_div₀, Complex.star_def, Complex.conj_ofReal, bb]
    ring
  set t := ‖mpvState A (M * q)‖
  have hov : t⁻¹ * ‖num‖ ≤
      ‖copyApproxOverlap A q M (ghzAmplitude β) (copyIsometry ι μ q) σ‖ := by
    rw [copyApproxOverlap_eq]
    exact inv_mul_norm_le_norm_of_sum_norm_sq_le_one v _
      (sum_norm_sq_copyApproxVector_le A q M hβ
        (fun j => conjTranspose_copyIsometry_mul_self hι hdisj (μ.weight_fun_ne_zero j) q)
        (fun j k h => conjTranspose_copyIsometry_mul_eq_zero hdisj μ q h)
        (fun j => (hσ j).posSemidef) htr) (norm_nonneg _)
  -- The overlaps of the blocks, relative to the weights.
  have hwj : ∀ p : Fin b × Fin b, ‖w p.1 p.2 - (if p.1 = p.2 then 1 else 0)‖ ≤
      Cz p * u * Real.exp (Cz p * u) := fun p => by
    have hsmallp : Cz p * u < 1 :=
      (mul_le_mul_of_nonneg_right ((hCS p).trans hSC) hu).trans_lt hsmall
    have h := hgen p.1 p.2 μ q ((hQ p).trans hq) hq0 M hM2
    simp only [hxq] at h
    exact h hsmallp
  -- The rescaled overlap: `∑ⱼ conj(βⱼ) zⱼ = b (1 + O(∑ |w - δ|))`.
  set δ' := ∑ p : Fin b × Fin b, ‖w p.fst p.snd - (if p.fst = p.snd then 1 else 0)‖
  have hSz : ‖Sz / (bb : ℂ) - 1‖ ≤ δ' := by
    simpa only [Sz, hzw] using norm_sum_star_mul_sum_div_sub_one_le hbb rfl hβle
  have hNq : M * q ≠ 0 := Nat.mul_ne_zero (NeZero.ne M) hq0
  have ht2 : |(t / Real.sqrt bb) ^ 2 - 1| ≤ Kt * x ^ (M * q) := by
    have h := hnorm (Real.sqrt bb) β hβle (M * q)
    have hT : t ^ 2 = ∑ s : Fin (M * q) → Fin d, ‖∑ j, β j * mpv (Aj j) s‖ ^ 2 := by
      simp only [t, EuclideanSpace.norm_sq_eq, mpvState_apply, A,
        mpv_repeatedBlockSum hι hdisj μ hNq]
      rfl
    rw [← hT, Real.sq_sqrt hbb.le] at h
    have he : (t / Real.sqrt bb) ^ 2 - 1 = (t ^ 2 - bb) / bb := by
      rw [div_pow, Real.sq_sqrt hbb.le]
      field_simp
    rw [he, abs_div, abs_of_pos hbb, div_le_iff₀ hbb]
    linarith only [h]
  have hmain := one_sub_norm_div_le_of_norm_sub_le
    (div_nonneg (norm_nonneg _) hsb.le) (by simpa using hSz) (by simpa using ht2)
  rw [div_eq_inv_mul] at hmain
  have hkey : (t / Real.sqrt bb)⁻¹ * ‖Sz / (bb : ℂ)‖ = t⁻¹ * ‖num‖ := by
    rw [hnum, norm_mul, norm_div, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsb, abs_of_pos hbb, inv_div]
    rcases eq_or_ne t 0 with ht | ht
    · simp [ht]
    · field_simp; rw [Real.sq_sqrt hbb.le, mul_comm]
  rw [hkey] at hmain
  clear_value t num Sz bb β v z w P u Cz
  -- At least two blocks make the target-norm error quadratic in x^q.
  have hη : Kt * x ^ (M * q) ≤ Kt * u := by
    have hpow : x ^ (M * q) ≤ (x ^ 2) ^ q := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hx0.le hx1.le (Nat.mul_le_mul_right q hM2)
    exact mul_le_mul_of_nonneg_left (hpow.trans hqu) hKt
  have hexp : 1 ≤ Real.exp (Cf * u) := Real.one_le_exp (mul_nonneg hCf0.le hu)
  have hδ : δ' ≤ S * u * Real.exp (Cf * u) := by
    calc
      _ ≤ ∑ p : Fin b × Fin b, Cz p * u * Real.exp (Cf * u) := by
        refine Finset.sum_le_sum fun p _ => (hwj p).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((hCS p).trans hSC) hu))
          (mul_nonneg (hCz p).le hu)
      _ = S * u * Real.exp (Cf * u) := by rw [← Finset.sum_mul, ← Finset.sum_mul, ← hSsum]
  calc
    _ ≤ δ' + Kt * x ^ (M * q) := by linarith only [hmain, hov]
    _ ≤ S * u * Real.exp (Cf * u) + Kt * u * Real.exp (Cf * u) :=
      add_le_add hδ (hη.trans (le_mul_of_one_le_right (mul_nonneg hKt hu) hexp))
    _ = (S + Kt) * u * Real.exp (Cf * u) := by ring
    _ ≤ Cf * u * Real.exp (Cf * u) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hCf]) hu) (Real.exp_pos _).le

/-! ### One block of sites -/

/-- The unnormalized maximally entangled vector `∑_a |a, a⟩` in pair coordinates. -/
private def tracePairVec (n : ℕ) : Fin n × Fin n → ℂ :=
  fun p => if p.1 = p.2 then 1 else 0

/-- Right-multiplying a pair-coordinate matrix by `∑_a |a, a⟩` gives the one-site periodic
coefficients of the tensor read from its rows. -/
private theorem mulVec_tracePairVec_eq_mpv {n' n : ℕ}
    (M : Matrix (Fin n' × Fin n') (Fin n × Fin n) ℂ) (p : Fin n' × Fin n') :
    (M *ᵥ tracePairVec n) p =
      mpv (ofPhysicalMatrixLM M) (fun _ : Fin 1 => (virtualPairEquiv n').symm p) := by
  simp only [Matrix.mulVec, dotProduct, tracePairVec, Fintype.sum_prod_type, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mpv_eq, coeff_eq, List.ofFn_succ,
    List.ofFn_zero, Kraus.evalWord_cons, Kraus.evalWord_nil, Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun a _ => ?_
  change M p (a, a) = M (virtualPairEquiv n' ((virtualPairEquiv n').symm p)) (a, a)
  rw [Equiv.apply_symm_apply]

/-- Pulling back `∑_a |a, a⟩` along a single copy pair embedding recovers the block trace
vector. -/
private theorem conjTranspose_pairEmbedding_mulVec_tracePairVec {D' : ℕ} {ι' : Fin D' → Fin D}
    (hι' : Function.Injective ι') :
    (pairEmbedding ι')ᴴ *ᵥ tracePairVec D = tracePairVec D' := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, pairEmbedding_apply,
    tracePairVec]
  rw [Finset.sum_eq_single (ι' r.1, ι' r.2)]
  · simp [hι'.eq_iff]
  · intro p _ hp
    simp [hp]
  · simp only [Finset.mem_univ, not_true_eq_false, ↓reduceIte, star_one, mul_ite, mul_one, mul_zero,
      ite_eq_right_iff, one_ne_zero, imp_false, IsEmpty.forall_iff]

/-- Pulling back `∑_a |a, a⟩` along a copy isometry scales the block trace vector by
`β_j / c_j`. -/
private theorem conjTranspose_copyIsometry_mulVec_tracePairVec
    (hι : ∀ j k, Function.Injective (ι j k))
    (μ : (j : Fin b) → Fin (m j) → ℂ) (q : ℕ) (j : Fin b) :
    (copyIsometry ι μ q j)ᴴ *ᵥ tracePairVec D =
      (bntWeight μ q j / (copyNorm μ q j : ℂ)) • tracePairVec (Dj j) := by
  rw [conjTranspose_copyIsometry]
  have hsum : (∑ k, (μ j k ^ q / (copyNorm μ q j : ℂ)) • (pairEmbedding (ι j k))ᴴ) *ᵥ
      tracePairVec D =
      ∑ k, (μ j k ^ q / (copyNorm μ q j : ℂ)) •
        ((pairEmbedding (ι j k))ᴴ *ᵥ tracePairVec D) := by
    ext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [hsum]
  simp_rw [conjTranspose_pairEmbedding_mulVec_tracePairVec (hι j _)]
  rw [← Finset.sum_smul, ← Finset.sum_div, bntWeight]

/-- Adjointness of `mulVec` in the first slot of the Euclidean inner product. -/
private theorem inner_mulVec_left {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (L : Matrix n₁ n₂ ℂ) (v : n₂ → ℂ) (u : n₁ → ℂ) :
    ⟪WithLp.toLp 2 (L *ᵥ v), WithLp.toLp 2 u⟫_ℂ = star v ⬝ᵥ (Lᴴ *ᵥ u) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

/-- Squared Euclidean norm of an orthogonal sum along the copy isometries. -/
private theorem norm_sq_sum_smul_copyIsometry_mulVec
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' →
      ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (μ : CopyWeights b m) (q : ℕ) (c : Fin b → ℂ)
    (v : (j : Fin b) → Fin (Dj j) × Fin (Dj j) → ℂ) :
    ‖WithLp.toLp 2 (∑ j, c j • (copyIsometry ι μ q j *ᵥ v j))‖ ^ 2 =
      ∑ j, ‖c j‖ ^ 2 * ∑ r, ‖v j r‖ ^ 2 := by
  set s := WithLp.toLp 2 (∑ j, c j • (copyIsometry ι μ q j *ᵥ v j))
  have hLp : s = ∑ j, c j • WithLp.toLp 2 (copyIsometry ι μ q j *ᵥ v j) := by
    ext p
    simp [s, Finset.sum_apply]
  apply Complex.ofReal_injective
  have hinner : ((‖s‖ ^ 2 : ℝ) : ℂ) = ⟪s, s⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hinner, hLp, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, inner_mulVec_left, Matrix.mulVec_mulVec,
    Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [conjTranspose_copyIsometry_mul_self hι hdisj (μ.weight_fun_ne_zero j) q,
      Matrix.one_mulVec]
    have hc : star (c j) * c j = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have hv : star (v j) ⬝ᵥ v j = ∑ r, ((‖v j r‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      push_cast; rfl
    rw [starRingEnd_apply, ← mul_assoc, mul_comm (c j), hc, hv]
  · intro k _ hkj
    rw [conjTranspose_copyIsometry_mul_eq_zero hdisj μ q (Ne.symm hkj), Matrix.zero_mulVec,
      dotProduct_zero, mul_zero, mul_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, mul_eq_zero, map_eq_zero, or_self_left,
      IsEmpty.forall_iff]

/-- Applying `(P - P_∞) C⁻¹` to `η = ∑_j β_j L_j e_j` gives `P e - W`, where `W` is the
unnormalized one-block corrected seed before the partial isometry. -/
private theorem polarPos_sub_copyPosLimit_mul_copyScaleInv_mulVec
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' →
      ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (μ : CopyWeights b m) {q : ℕ} (hq : q ≠ 0)
    (σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ) :
    let P := Matrix.polarPos (physicalMatrix (Kraus.block (repeatedBlockSum Aj ι μ) q))
    let β := bntWeight μ q
    let η := ∑ j, β j • (copyIsometry ι μ q j *ᵥ tracePairVec (Dj j))
    let W := ∑ j, β j • (copyIsometry ι μ q j *ᵥ
      (((CFC.sqrt (σ j))ᵀ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)) *ᵥ
        tracePairVec (Dj j)))
    ((P - copyPosLimit ι μ q σ) * copyScaleInv ι μ q) *ᵥ η = P *ᵥ tracePairVec D - W := by
  dsimp only
  set P := Matrix.polarPos (physicalMatrix (Kraus.block (repeatedBlockSum Aj ι μ) q))
  set β := bntWeight μ q
  set η := ∑ j, β j • (copyIsometry ι μ q j *ᵥ tracePairVec (Dj j))
  set F : (j : Fin b) → Matrix (Fin (Dj j) × Fin (Dj j)) (Fin (Dj j) × Fin (Dj j)) ℂ :=
    fun j => (CFC.sqrt (σ j))ᵀ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)
  set W := ∑ j, β j • (copyIsometry ι μ q j *ᵥ (F j *ᵥ tracePairVec (Dj j)))
  have hCiη : copyScaleInv ι μ q *ᵥ η =
      (∑ j, copyIsometry ι μ q j * (copyIsometry ι μ q j)ᴴ) *ᵥ tracePairVec D := by
    have hL : copyScaleInv ι μ q *ᵥ η =
        ∑ j, β j •
          ((copyScaleInv ι μ q * copyIsometry ι μ q j) *ᵥ tracePairVec (Dj j)) := by
      simp only [η, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have hR : (∑ j, copyIsometry ι μ q j * (copyIsometry ι μ q j)ᴴ) *ᵥ tracePairVec D =
        ∑ j, copyIsometry ι μ q j *ᵥ ((copyIsometry ι μ q j)ᴴ *ᵥ tracePairVec D) := by
      ext p
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact congrFun (Matrix.mulVec_mulVec (tracePairVec D) (copyIsometry ι μ q j)
        (copyIsometry ι μ q j)ᴴ).symm p
    rw [hL, hR]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [copyScaleInv_mul_copyIsometry hι hdisj μ q j,
      conjTranspose_copyIsometry_mulVec_tracePairVec hι μ q j,
      Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, div_eq_mul_inv]
  have hPη : (P * copyScaleInv ι μ q) *ᵥ η = P *ᵥ tracePairVec D := by
    rw [← Matrix.mulVec_mulVec, hCiη, Matrix.mulVec_mulVec,
      polarPos_mul_sum_copyIsometry hι hdisj μ hq]
  have hPinfL : ∀ j, copyPosLimit ι μ q σ * (copyScaleInv ι μ q * copyIsometry ι μ q j) =
      copyIsometry ι μ q j * F j := fun j => by
    have hc0 : (copyNorm μ q j : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (copyNorm_pos (μ.weight_fun_ne_zero j) q).ne'
    rw [copyScaleInv_mul_copyIsometry hι hdisj μ q j, Matrix.mul_smul]
    have hmul : copyPosLimit ι μ q σ * copyIsometry ι μ q j =
        (copyNorm μ q j : ℂ) • (copyIsometry ι μ q j * F j) := by
      rw [copyPosLimit, Matrix.sum_mul, Finset.sum_eq_single j]
      · rw [Matrix.smul_mul, Matrix.mul_assoc,
          conjTranspose_copyIsometry_mul_self hι hdisj (μ.weight_fun_ne_zero j) q, Matrix.mul_one]
      · intro k _ hkj
        rw [Matrix.smul_mul, Matrix.mul_assoc,
          conjTranspose_copyIsometry_mul_eq_zero hdisj μ q hkj, Matrix.mul_zero, smul_zero]
      · simp only [Finset.mem_univ, not_true_eq_false, Complex.coe_smul, Matrix.smul_mul,
          smul_eq_zero, IsEmpty.forall_iff]
    rw [hmul, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hPinfη : (copyPosLimit ι μ q σ * copyScaleInv ι μ q) *ᵥ η = W := by
    simp only [η, W, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      hPinfL]
  rw [Matrix.sub_mul, Matrix.sub_mulVec, hPη, hPinfη]

/-- **One-block quadratic projection inequality.** For a direct sum of blocks with arbitrary nonzero
complex copy weights and `q ≥ 1`, let `P` be the positive part of the `q`-site blocked tensor,
`β_j = ∑_k μ_{j,k}^q`, and `B = ∑_j |β_j|² > 0`. The squared distance of the one-site polar
vector from the line spanned by the corrected seed satisfies

  `‖φ_q(A)‖² - |∑_j conj(β_j) ⟨φ_1(F_j)|φ_1(L_jᴴ P)⟩|² / B`
    `≤ ‖(P - P_∞) C⁻¹‖² (∑_j D_j) B`.

No lower bound on the copy weights or on `B` is needed. -/
theorem norm_mpvState_sq_sub_norm_sum_mpvOverlap_sq_div_le
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' →
      ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (μ : CopyWeights b m) {q : ℕ} (hq : q ≠ 0)
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ}
    (hσ : ∀ j, (σ j).PosSemidef) (htr : ∀ j, (σ j).trace = 1)
    (hβ : bntWeight μ q ≠ 0) :
    let A := repeatedBlockSum Aj ι μ
    let P := Matrix.polarPos (physicalMatrix (Kraus.block A q))
    let β := bntWeight μ q
    let B := ∑ j, ‖β j‖ ^ 2
    ‖mpvState A q‖ ^ 2 -
        ‖∑ j, star (β j) * mpvOverlap (ofPhysicalMatrixLM ((copyIsometry ι μ q j)ᴴ * P))
          (fixedPointTensor (σ j)) 1‖ ^ 2 / B ≤
      ‖(P - copyPosLimit ι μ q σ) * copyScaleInv ι μ q‖ ^ 2 *
        ((∑ j, (Dj j : ℝ)) * B) := by
  dsimp only
  set A := repeatedBlockSum Aj ι μ
  set P := Matrix.polarPos (physicalMatrix (Kraus.block A q))
  set β := bntWeight μ q
  set B : ℝ := ∑ j, ‖β j‖ ^ 2
  have hB : 0 < B := sum_norm_sq_pos_of_ne_zero hβ
  have : NeZero D := by
    obtain ⟨j₀, _⟩ := Function.ne_iff.1 hβ
    have : NeZero (Dj j₀) := Matrix.neZero_of_trace_eq_one (htr j₀)
    exact ⟨fun h => by subst h; exact (ι j₀ ⟨0, μ.mult_pos j₀⟩ 0).elim0⟩
  set f : (j : Fin b) → Fin (Dj j) × Fin (Dj j) → ℂ := fun j =>
    ((CFC.sqrt (σ j))ᵀ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)) *ᵥ
      tracePairVec (Dj j)
  set u : EuclideanSpace ℂ (Fin D × Fin D) := WithLp.toLp 2 (P *ᵥ tracePairVec D)
  set W : EuclideanSpace ℂ (Fin D × Fin D) :=
    WithLp.toLp 2 (∑ j, β j • (copyIsometry ι μ q j *ᵥ f j))
  set η : EuclideanSpace ℂ (Fin D × Fin D) :=
    WithLp.toLp 2 (∑ j, β j • (copyIsometry ι μ q j *ᵥ tracePairVec (Dj j)))
  have hfeq : ∀ j r, f j r =
      mpv (fixedPointTensor (σ j)) (fun _ : Fin 1 => (virtualPairEquiv (Dj j)).symm r) :=
    fun j r => by
      have h := mulVec_tracePairVec_eq_mpv
        ((CFC.sqrt (σ j))ᵀ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)) r
      have hfp : ofPhysicalMatrixLM
          ((CFC.sqrt (σ j))ᵀ ⊗ₖ (1 : Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ)) =
          fixedPointTensor (σ j) := ofPhysicalMatrix_sqrt_transpose_kronecker_one (σ j)
      rwa [hfp] at h
  have hf : ∀ j, ∑ r, ‖f j r‖ ^ 2 = 1 := fun j => by
    have : NeZero (Dj j) := Matrix.neZero_of_trace_eq_one (htr j)
    let e : (Fin (Dj j) × Fin (Dj j)) ≃ (Fin 1 → Fin (Dj j * Dj j)) :=
      (virtualPairEquiv (Dj j)).symm.trans (Equiv.funUnique (Fin 1) _).symm
    have h1 : ∑ r, ‖f j r‖ ^ 2 = ‖mpvState (fixedPointTensor (σ j)) 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv e _ _ fun r => ?_
      rw [hfeq j r, mpvState_apply]
      rfl
    rw [h1]
    have h2 := ofReal_norm_mpvState_sq (fixedPointTensor (σ j)) 1
    rw [mpvOverlap_fixedPointTensor_self (hσ j) (htr j) 1] at h2
    exact Complex.ofReal_injective (by simpa using h2)
  have hW2 : ‖W‖ ^ 2 = B := by
    rw [norm_sq_sum_smul_copyIsometry_mulVec hι hdisj μ q β f]
    simp only [hf, mul_one, B]
  have hη2 : ‖η‖ ^ 2 ≤ (∑ j, (Dj j : ℝ)) * B := by
    rw [norm_sq_sum_smul_copyIsometry_mulVec hι hdisj μ q β (fun j => tracePairVec (Dj j))]
    have htrv : ∀ j, ∑ r, ‖tracePairVec (Dj j) r‖ ^ 2 = (Dj j : ℝ) := fun j => by
      rw [Fintype.sum_prod_type]
      simp [tracePairVec, apply_ite norm]
    simp_rw [htrv]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm (‖β j‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun j => (Dj j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ j))
      (sq_nonneg _)
  have hu : ‖u‖ ^ 2 = ‖mpvState A q‖ ^ 2 := by
    let e : (Fin D × Fin D) ≃ (Fin 1 → Fin (D * D)) :=
      (virtualPairEquiv D).symm.trans (Equiv.funUnique (Fin 1) _).symm
    have h1 : ‖u‖ ^ 2 = ‖mpvState (polarPosTensor (Kraus.block A q)) 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Fintype.sum_equiv e _ _ fun p => ?_
      change ‖(P *ᵥ tracePairVec D) p‖ ^ 2 = _
      rw [mulVec_tracePairVec_eq_mpv, mpvState_apply]
      rfl
    rw [h1, norm_mpvState_polarPosTensor_block, mul_one]
  have hWu : ⟪W, u⟫_ℂ =
      ∑ j, star (β j) * mpvOverlap (ofPhysicalMatrixLM ((copyIsometry ι μ q j)ᴴ * P))
        (fixedPointTensor (σ j)) 1 := by
    have hWLp : W = ∑ j, β j • WithLp.toLp 2 (copyIsometry ι μ q j *ᵥ f j) := by
      ext p; simp [W, Finset.sum_apply]
    rw [hWLp, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, starRingEnd_apply, inner_mulVec_left, Matrix.mulVec_mulVec]
    congr 1
    let e : (Fin (Dj j) × Fin (Dj j)) ≃ (Fin 1 → Fin (Dj j * Dj j)) :=
      (virtualPairEquiv (Dj j)).symm.trans (Equiv.funUnique (Fin 1) _).symm
    rw [mpvOverlap]
    refine Fintype.sum_equiv e _ _ fun r => ?_
    rw [Pi.star_apply, hfeq j r, mulVec_tracePairVec_eq_mpv, mul_comm]
    rfl
  set Δ := (P - copyPosLimit ι μ q σ) * copyScaleInv ι μ q
  have hdiff : u - W = WithLp.toLp 2 (Δ *ᵥ η.ofLp) := by
    ext p
    have h := congrFun (polarPos_sub_copyPosLimit_mul_copyScaleInv_mulVec (Aj := Aj)
      hι hdisj μ hq σ) p
    simpa only [u, W, η, Δ, PiLp.sub_apply, WithLp.ofLp_toLp, Pi.sub_apply] using h.symm
  have hdist : ‖u - W‖ ^ 2 ≤ ‖Δ‖ ^ 2 * ((∑ j, (Dj j : ℝ)) * B) := by
    have h1 : ‖WithLp.toLp 2 (Δ *ᵥ η.ofLp)‖ ≤ ‖Δ‖ * ‖η‖ := Matrix.l2_opNorm_mulVec Δ η
    rw [← hdiff] at h1
    calc ‖u - W‖ ^ 2 ≤ (‖Δ‖ * ‖η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖Δ‖ ^ 2 * ‖η‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hη2 (sq_nonneg _)
  have hproj := norm_sq_sub_norm_inner_sq_div_le (u := u) hB hW2
  rw [hu, hWu] at hproj
  exact hproj.trans hdist

/-- If `t² ≥ 1/2` and `t² - s² ≤ X` with `X ≥ 0` and `s ≥ 0`, then `1 - s/t ≤ 2 X`. -/
theorem one_sub_div_le_two_mul_of_sq_sub_sq_le {s t X : ℝ} (hs : 0 ≤ s) (ht0 : 0 ≤ t)
    (ht : 1 / 2 ≤ t ^ 2) (hX0 : 0 ≤ X) (hX : t ^ 2 - s ^ 2 ≤ X) : 1 - s / t ≤ 2 * X := by
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · rw [← h] at ht; norm_num at ht
  rcases le_or_gt t s with hts | hts
  · have : 1 ≤ s / t := (one_le_div htpos).mpr hts
    linarith only [hX0, this]
  · have hr0 : 0 ≤ s / t := div_nonneg hs ht0
    have hr1 : s / t < 1 := (div_lt_one htpos).mpr hts
    have h1 : 1 - s / t ≤ 1 - (s / t) ^ 2 := by nlinarith only [hr0, hr1]
    have h2 : 1 - (s / t) ^ 2 = (t ^ 2 - s ^ 2) / t ^ 2 := by
      field_simp
    have h3 : (t ^ 2 - s ^ 2) / t ^ 2 ≤ 2 * X := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [ht, hX0, hX]
    linarith only [h1, h2, h3]

/-- **Second-order normalized-state error for one block (`M = 1`).** Under the hypotheses of
`exists_approximationError_le_repeatedOverlappingBlockSum_sq_of_two_le`, the corrected
approximating state for a single block of `q` sites satisfies `ε ≤ C exp(-2γ q/ξ)` for every
block length `q` and every choice of nonzero complex copy weights with `β_j = ∑_k μ_{j,k}^q` not
all zero. The constant is independent of the copy weights. -/
theorem exists_approximationError_le_repeatedOverlappingBlockSum_sq_one
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' →
      ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    {lam₂ : ℂ}
    (hlam : ∀ j μ', Module.End.HasEigenvalue (Kraus.mapLM (Aj j)) μ' →
      μ' ≠ 1 → ‖μ'‖ ≤ ‖lam₂‖)
    (hmix : ∀ j j', j ≠ j' → ∀ μ',
      Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' → ‖μ'‖ ≤ ‖lam₂‖)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : CopyWeights b m) (q : ℕ), bntWeight μ q ≠ 0 →
      1 - ‖copyApproxOverlap (repeatedBlockSum Aj ι μ) q 1
          (ghzAmplitude (bntWeight μ q)) (copyIsometry ι μ q) σ‖ ≤
        C * Real.exp (-(2 * γ) * q / correlationLength lam₂) := by
  set x := Real.exp (-γ / correlationLength lam₂) with hx_def
  have hx0 : 0 < x := Real.exp_pos _
  have hxq : ∀ q : ℕ, Real.exp (-(2 * γ) * q / correlationLength lam₂) =
      (x ^ 2) ^ q := fun q => by
    rw [Real.exp_neg_mul_div_eq_pow, exp_neg_two_mul_div_correlationLength]
  simp_rw [hxq]
  have htriv : ∀ (C : ℝ), ∀ (μ : CopyWeights b m) (q : ℕ), 1 ≤ C * (x ^ 2) ^ q →
      1 - ‖copyApproxOverlap (repeatedBlockSum Aj ι μ) q 1
          (ghzAmplitude (bntWeight μ q)) (copyIsometry ι μ q) σ‖ ≤ C * (x ^ 2) ^ q :=
    fun C μ q hu => by
      linarith only [hu, norm_nonneg (copyApproxOverlap (repeatedBlockSum Aj ι μ) q 1
        (ghzAmplitude (bntWeight μ q)) (copyIsometry ι μ q) σ)]
  rcases le_or_gt 1 x with hx1 | hx1
  · refine ⟨1, one_pos, fun μ q _ => htriv 1 μ q ?_⟩
    rw [one_mul]
    exact one_le_pow₀ (one_le_pow₀ hx1 (n := 2)) (n := q)
  have hl : ‖lam₂‖ < 1 := norm_lt_one_of_exp_neg_div_correlationLength_lt_one hγ0 hx1
  obtain ⟨K, hK, q₀, hrow⟩ := exists_norm_relativeRow_sub_le hι hdisj hN hA hσ htr hfix
    hl hlam hmix hγ0 hγ hx1
  obtain ⟨Kt, hKt, hnorm⟩ := exists_abs_sum_norm_sq_sum_mpv_sub_le hN hA hσ htr hfix
    hl hlam hmix hγ0 hγ
  set Dstar : ℝ := ∑ j, (Dj j : ℝ)
  have hDstar : 0 ≤ Dstar := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hx2 : 0 < x ^ 2 := pow_pos hx0 2
  have hx21 : x ^ 2 ≤ 1 := pow_le_one₀ hx0.le hx1.le
  have hxq₀ : 0 < (x ^ 2) ^ q₀ := pow_pos hx2 q₀
  obtain ⟨Cf, hCf0, h2Cf, hle, hCf⟩ : ∃ Cf : ℝ, 0 < Cf ∧ 2 * Dstar * K ^ 2 ≤ Cf ∧
      4 * Kt ^ 2 ≤ Cf ∧ ((x ^ 2) ^ q₀)⁻¹ ≤ Cf := by
    have h1 : 0 ≤ 2 * Dstar * K ^ 2 := by positivity
    have h2 : 0 ≤ 4 * Kt ^ 2 := by positivity
    have h3 := inv_pos.2 hxq₀
    exact ⟨2 * Dstar * K ^ 2 + 4 * Kt ^ 2 + ((x ^ 2) ^ q₀)⁻¹, by linarith only [h1, h2, h3],
      by linarith only [h2, h3], by linarith only [h1, h3], by linarith only [h1, h2]⟩
  refine ⟨Cf, hCf0, fun μ q hβ => ?_⟩
  have hxq0 : 0 ≤ (x ^ 2) ^ q := pow_nonneg hx2.le q
  by_cases hshort : q = 0 ∨ q < q₀
  · refine htriv Cf μ q ?_
    have hxle : (x ^ 2) ^ q₀ ≤ (x ^ 2) ^ q := by
      rcases hshort with h | h
      · subst h; exact pow_le_one₀ hx2.le hx21
      · exact pow_le_pow_of_le_one hx2.le hx21 h.le
    have h1 : 1 ≤ ((x ^ 2) ^ q₀)⁻¹ * (x ^ 2) ^ q := by
      rw [inv_mul_eq_div, le_div_iff₀ hxq₀, one_mul]; exact hxle
    exact h1.trans (mul_le_mul_of_nonneg_right hCf hxq0)
  rw [not_or, not_lt] at hshort
  obtain ⟨hq0, hq⟩ := hshort
  by_cases hbig : 1 ≤ Cf * (x ^ 2) ^ q
  · exact htriv Cf μ q hbig
  have hsmall : Cf * (x ^ 2) ^ q < 1 := lt_of_not_ge hbig
  -- Set up the unnormalized overlap and target norm at `M = 1`.
  set A := repeatedBlockSum Aj ι μ
  set β := bntWeight μ q
  set bb : ℝ := ∑ l, ‖β l‖ ^ 2
  have hbb : 0 < bb := sum_norm_sq_pos_of_ne_zero hβ
  have hsb : 0 < Real.sqrt bb := Real.sqrt_pos.2 hbb
  have hβle : ∀ j, ‖β j‖ ≤ Real.sqrt bb := fun j =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖β j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j))
  set P := Matrix.polarPos (physicalMatrix (Kraus.block A q))
  set Sz := ∑ j, star (β j) * mpvOverlap (ofPhysicalMatrixLM ((copyIsometry ι μ q j)ᴴ * P))
    (fixedPointTensor (σ j)) 1
  set v := copyApproxVector A q 1 (ghzAmplitude β) (copyIsometry ι μ q) σ
  set num := ∑ τ, star (v τ) * mpv A (Kraus.blockConfigEquiv (Fin d) 1 q τ)
  have hnum : num = ((Real.sqrt bb : ℝ) : ℂ)⁻¹ * Sz := by
    simp only [num, v, sum_star_copyApproxVector_mul_mpv, Sz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [ghzAmplitude, star_div₀, Complex.star_def, Complex.conj_ofReal, bb]
    ring
  set t := ‖mpvState A q‖
  have ht1 : ‖mpvState A (1 * q)‖ = t := by
    change ‖mpvState A (1 * q)‖ = ‖mpvState A q‖
    rw [one_mul]
  have hov : t⁻¹ * ‖num‖ ≤
      ‖copyApproxOverlap A q 1 (ghzAmplitude β) (copyIsometry ι μ q) σ‖ := by
    rw [copyApproxOverlap_eq, ht1]
    exact inv_mul_norm_le_norm_of_sum_norm_sq_le_one v _
      (sum_norm_sq_copyApproxVector_le A q 1 hβ
        (fun j => conjTranspose_copyIsometry_mul_self hι hdisj (μ.weight_fun_ne_zero j) q)
        (fun j k h => conjTranspose_copyIsometry_mul_eq_zero hdisj μ q h)
        (fun j => (hσ j).posSemidef) htr) (norm_nonneg _)
  -- Relative target-norm lower bound `(t / √bb)² ≥ 1/2`.
  have ht2_err : |(t / Real.sqrt bb) ^ 2 - 1| ≤ Kt * x ^ q := by
    have h := hnorm (Real.sqrt bb) β hβle q
    have hT : t ^ 2 = ∑ s : Fin q → Fin d, ‖∑ j, β j * mpv (Aj j) s‖ ^ 2 := by
      simp only [t, EuclideanSpace.norm_sq_eq, mpvState_apply, A,
        mpv_repeatedBlockSum hι hdisj μ hq0]
      rfl
    rw [← hT, Real.sq_sqrt hbb.le] at h
    have he : (t / Real.sqrt bb) ^ 2 - 1 = (t ^ 2 - bb) / bb := by
      rw [div_pow, Real.sq_sqrt hbb.le]; field_simp
    rw [he, abs_div, abs_of_pos hbb, div_le_iff₀ hbb]
    linarith only [h]
  have hKt_half : Kt * x ^ q ≤ 1 / 2 := by
    have h4 : 4 * Kt ^ 2 * (x ^ 2) ^ q < 1 :=
      (mul_le_mul_of_nonneg_right hle hxq0).trans_lt hsmall
    have hsq : (Kt * x ^ q) ^ 2 < (1 / 2) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm q 2, pow_mul]; linarith only [h4]
    exact ((pow_lt_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).1 hsq).le
  have ht2 : 1 / 2 ≤ (t / Real.sqrt bb) ^ 2 := by
    linarith only [(abs_le.1 ht2_err).1, hKt_half]
  -- Relative quadratic projection bound after dividing by `bb`.
  have hproj : t ^ 2 - ‖Sz‖ ^ 2 / bb ≤
      ‖(P - copyPosLimit ι μ q σ) * copyScaleInv ι μ q‖ ^ 2 * (Dstar * bb) :=
    norm_mpvState_sq_sub_norm_sum_mpvOverlap_sq_div_le (Aj := Aj) hι hdisj μ hq0
      (fun j => (hσ j).posSemidef) htr hβ
  have hPnorm : ‖(P - copyPosLimit ι μ q σ) * copyScaleInv ι μ q‖ ≤ K * x ^ q :=
    (hrow μ q hq hq0).1
  clear_value t num Sz bb v P Dstar
  have hnum_sq : ‖num‖ ^ 2 = ‖Sz‖ ^ 2 / bb := by
    rw [hnum, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsb,
      mul_pow, inv_pow, Real.sq_sqrt hbb.le, div_eq_inv_mul]
  have hdiff_div : (t / Real.sqrt bb) ^ 2 - (‖num‖ / Real.sqrt bb) ^ 2 ≤
      Dstar * K ^ 2 * (x ^ 2) ^ q := by
    have hlhs : (t / Real.sqrt bb) ^ 2 - (‖num‖ / Real.sqrt bb) ^ 2 =
        (t ^ 2 - ‖Sz‖ ^ 2 / bb) / bb := by
      rw [div_pow, div_pow, Real.sq_sqrt hbb.le, hnum_sq, sub_div]
    rw [hlhs, div_le_iff₀ hbb]
    refine hproj.trans ?_
    have hsq : ‖(P - copyPosLimit ι μ q σ) * copyScaleInv ι μ q‖ ^ 2 ≤
        K ^ 2 * (x ^ 2) ^ q := by
      calc _ ≤ (K * x ^ q) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPnorm 2
        _ = K ^ 2 * (x ^ 2) ^ q := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q 2]
    calc _ ≤ (K ^ 2 * (x ^ 2) ^ q) * (Dstar * bb) :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = Dstar * K ^ 2 * (x ^ 2) ^ q * bb := by ring
  have ht0 : 0 ≤ t := ht1 ▸ norm_nonneg _
  have hmain := one_sub_div_le_two_mul_of_sq_sub_sq_le (div_nonneg (norm_nonneg num) hsb.le)
    (div_nonneg ht0 hsb.le) ht2 (mul_nonneg (mul_nonneg hDstar (sq_nonneg K)) hxq0) hdiff_div
  have hratio : (‖num‖ / Real.sqrt bb) / (t / Real.sqrt bb) = t⁻¹ * ‖num‖ := by
    rw [div_div_div_cancel_right₀ hsb.ne', div_eq_inv_mul]
  rw [hratio] at hmain
  calc 1 - ‖copyApproxOverlap A q 1 (ghzAmplitude β) (copyIsometry ι μ q) σ‖
      ≤ 1 - t⁻¹ * ‖num‖ := by linarith only [hov]
    _ ≤ 2 * (Dstar * K ^ 2 * (x ^ 2) ^ q) := hmain
    _ = (2 * Dstar * K ^ 2) * (x ^ 2) ^ q := by ring
    _ ≤ Cf * (x ^ 2) ^ q := mul_le_mul_of_nonneg_right h2Cf hxq0

/-! ### The error bound for every number of blocks -/

/-- **Approximation error for repeated blocks with overlapping states** (arXiv:2307.01696,
Supplemental Material, Lemma 1'(ii), eq. (S12), for the corrected approximating state at the
corrected rate). Let `Aⁱ = ⊕ⱼ diag(μ_{j,1}, …, μ_{j,m_j}) ⊗ A_jⁱ` (eq. (S2)), the copy `k` of
block `j` placed on the bond coordinates `ι_{j,k}` with a nonzero complex weight, let every block
`A_j` be normal in the gauge `∑ᵢ (A_jⁱ)† A_jⁱ = 1`, `E_{A_j}(σ_j) = σ_j`, `σ_j > 0`,
`Tr σ_j = 1` (eq. (5)), let `λ₂` bound the moduli of the eigenvalues other than `1` of every
transfer map `E_{A_j}` and the moduli of all eigenvalues of the mixed transfer maps
`E_{jj'}(X) = ∑ᵢ A_jⁱ X (A_{j'}ⁱ)†` of distinct blocks, so that `ξ = -1/log|λ₂|` bounds `ξ_diag`
and `ξ_off-diag`, and let `0 < γ < 2`. There is `C > 0` such that for all weights, every block
length `q`, and every number of blocks `M ≥ 1` with `N = qM` and `βⱼ = ∑ₖ μ_{j,k}^N` not all zero
(eq. (S4)), the error `ε = 1 - |⟨φ~_N|φ_N⟩|` of the corrected approximating state
`V^{⊗M} ∑ⱼ αⱼ L_j^{⊗M} |Ω_j⟩` satisfies `ε ≤ C y e^{C y}` with `y = M e^{-γ q/ξ}`.

The `q`-site states of distinct blocks need not be orthogonal, no condition `q = o(N)` is needed,
and `C` does not depend on the weights: the sums `βⱼ` may cancel and `∑ⱼ |βⱼ|²` may be arbitrarily
small. The normalization `|μ_{j,k}| ≤ 1` of the source is not needed. The source states the bound
for `0 < γ < 1/2`; the range `γ < 2` combines the quadratic estimates for one block
(`exists_approximationError_le_repeatedOverlappingBlockSum_sq_one`) and for at least two blocks
(`exists_approximationError_le_repeatedOverlappingBlockSum_sq_of_two_le`). -/
theorem exists_approximationError_le_repeatedOverlappingBlockSum
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' →
      ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    {lam₂ : ℂ}
    (hlam : ∀ j μ', Module.End.HasEigenvalue (Kraus.mapLM (Aj j)) μ' →
      μ' ≠ 1 → ‖μ'‖ ≤ ‖lam₂‖)
    (hmix : ∀ j j', j ≠ j' → ∀ μ',
      Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' → ‖μ'‖ ≤ ‖lam₂‖)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : CopyWeights b m, ∀ (q M : ℕ) [NeZero M],
      bntWeight μ (M * q) ≠ 0 →
      1 - ‖copyApproxOverlap (repeatedBlockSum Aj ι μ) q M
          (ghzAmplitude (bntWeight μ (M * q))) (copyIsometry ι μ q) σ‖ ≤
        C * (M * Real.exp (-γ * q / correlationLength lam₂)) *
            Real.exp (C * (M * Real.exp (-γ * q / correlationLength lam₂))) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_approximationError_le_repeatedOverlappingBlockSum_sq_one
    hι hdisj hN hA hσ htr hfix hlam hmix (half_pos hγ0) (by linarith : γ / 2 < 1)
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_approximationError_le_repeatedOverlappingBlockSum_sq_of_two_le
      hι hdisj hN hA hσ htr hfix hlam hmix (half_pos hγ0) (by linarith : γ / 2 < 1)
  simp only [show 2 * (γ / 2) = γ by ring] at h₁ h₂
  set C := max C₁ C₂
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC, fun μ q M _ hβ => ?_⟩
  set y := (M : ℝ) * Real.exp (-γ * q / correlationLength lam₂)
  have hy0 : 0 ≤ y := by positivity
  rcases Nat.lt_or_ge M 2 with hM | hM
  · obtain rfl : M = 1 := by have := NeZero.ne M; omega
    rw [one_mul] at hβ ⊢
    have hy1 : y = Real.exp (-γ * q / correlationLength lam₂) := by simp [y]
    calc _ ≤ C₁ * y := by rw [hy1]; exact h₁ μ q hβ
      _ ≤ C * y := mul_le_mul_of_nonneg_right (le_max_left _ _) hy0
      _ ≤ C * y * Real.exp (C * y) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  · exact (h₂ μ q M hM hβ).trans (by gcongr <;> exact le_max_right _ _)

/-- **Approximation error for repeated blocks with overlapping states, `O`-form**
(arXiv:2307.01696, Supplemental Material, Lemma 1'(ii), eq. (S12), for the corrected
approximating state at the corrected rate): in the setting of
`exists_approximationError_le_repeatedOverlappingBlockSum`, there is `C` with
`ε ≤ C M e^{-γ q/ξ}`, which is `C (N/q) e^{-γ q/ξ}` for `q ≥ 1`, for all nonzero complex weights
with `βⱼ = ∑ₖ μ_{j,k}^N` not all zero. -/
theorem exists_approximationError_le_mul_repeatedOverlappingBlockSum
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' →
      ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    {lam₂ : ℂ}
    (hlam : ∀ j μ', Module.End.HasEigenvalue (Kraus.mapLM (Aj j)) μ' →
      μ' ≠ 1 → ‖μ'‖ ≤ ‖lam₂‖)
    (hmix : ∀ j j', j ≠ j' → ∀ μ',
      Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' → ‖μ'‖ ≤ ‖lam₂‖)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : CopyWeights b m, ∀ (q M : ℕ) [NeZero M],
      bntWeight μ (M * q) ≠ 0 →
      1 - ‖copyApproxOverlap (repeatedBlockSum Aj ι μ) q M
          (ghzAmplitude (bntWeight μ (M * q))) (copyIsometry ι μ q) σ‖ ≤
        C * (M * Real.exp (-γ * q / correlationLength lam₂)) := by
  obtain ⟨C, hC, h⟩ := exists_approximationError_le_repeatedOverlappingBlockSum
    hι hdisj hN hA hσ htr hfix hlam hmix hγ0 hγ
  refine ⟨C * Real.exp C + 1, by positivity, fun μ q M _ hβ => ?_⟩
  refine le_mul_of_le_mul_exp_of_le hC.le zero_le_one (by positivity) (h μ q M hβ) ?_
  linarith [norm_nonneg (copyApproxOverlap (repeatedBlockSum Aj ι μ) q M
    (ghzAmplitude (bntWeight μ (M * q))) (copyIsometry ι μ q) σ)]

end MPSTensor
