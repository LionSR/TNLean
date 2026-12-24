/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.CanonicalWordTrim
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeCalibration
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import QICLean.Probability.Measure.FiniteProductSectionProbability
import QICLean.Analysis.Parameter.ViableRefinementParameters
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.Analysis.Parameter.ViableNodeSamplingParameters
import QICLean.Probability.Measurable.ViableSubspaceTensorProjectionMeasurable

/-!
# Iterated factor-`D` sample-improve-trim macro-rounds for degenerate ground spaces

At constant spectral gap `γ > 0`, the fourth-order soft-truncated `Generate` MPO family
(`SoftLDTreeFamily`, `w = min 1 (γ / 4)`, `etaLD = 3 w < γ`) has constant cardinality `D` in `L`
and polynomial open-MPO bond `Bop = L^{Õ(γ⁻²)}`. Raising `Bop` to `c = ⌈log_D s⌉ = Θ(log L)`
would blow up the MPO bond quasipolynomially, while ALVV's sample-once interleaved-trimming
schedule (`lines 1801–1805`) is obstructed when soft-truncation error `1 / 10000` exceeds the
squared initial sample overlap `α²`.

This module implements and analyzes the **Iterated Factor-`D` Sample-Improve-Trim** repair:
running `R = c + 1` sequential macro-rounds `j = 0, …, c` at each long merge node with decreasing
sample sizes `s_j = D^{c - j} s`, input dimensions `Q_j ≤ D² s_j`, and **`power = 1` ONLY**:
- `dgMacroSampleSize`, `dgMacroInputDim`, `dgFactorDMacroStep`, `dgFactorDMacroLoop`, and
  `finrank_dgFactorDMacroLoop_le`: deterministic schedule reducing dimension from `(D s)² ≤ D² s₀`
  by a factor of `D` per round down to `D s` at `j = c + 1`.
- `viable_factorD_sampling_failure_le_exp` and `rankUnitaryHaar_not_isViable_factorD_sample_le`:
  uniform Lemma `l:rs` failure bound `≤ β'` for any `Q ≤ D² s_j` and any `s_j ≥ s`.
- `rankUnitaryHaar_factorD_macroStep_failure_le`: single macro-round failure `≤ ENNReal.ofReal β'`
  (`3/100`-viable for `G` → `1/4`-viable for `Thi` → `(1 - 3/(32 D²))`-viable → `power = 1`
  soft-`Generate` gives `< 1/3000`-viable for `Tlo` → `< 1/400`-viable for `G` → collective trim
  gives `3/200`-viable for `G`).
- `measurable_projectionMatrix_dgFactorDMacroLoop` and
  `pi_rankUnitaryHaar_dgFactorDMacroLoop_failure_le`: joint Borel measurability and `Measure.pi`
  induction giving total `R`-round failure `≤ R * ENNReal.ofReal β'`.
- `softLDTree_count_ge_pow_twenty` and `clog_add_one_mul_sub_beta_le`: proves `20 ^ 20 ≤ D` and
  `(c + 1) * (β / (L + r + 10)) ≤ β`.

**Local fix (iterated factor-`D` macro-rounds):** replaces the sample-once interleaved-trimming
schedule of ALVV, arXiv:1602.08828v2, proof of Theorem 6.1 (`t:alg1`, lines 1801–1805), by
`c + 1` fresh factor-`D` sample-improve-trim rounds using `power = 1` soft-`Generate` MPOs; see
`docs/paper-gaps/alvv16_approximation_parameters.tex`.
-/

@[expose] public section

open ManyBody (interval)
open MeasureTheory
open scoped ENNReal TensorProduct

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section MacroScheduleAndLoop

/-- Target sample dimension `s_j = D ^ (c - j) * s` at macro-round `j` (`0 ≤ j ≤ c`). -/
def dgMacroSampleSize (D c s j : ℕ) : ℕ := D ^ (c - j) * s

/-- Input subspace dimension budget `Q_j = D ^ 2 * s_j` entering macro-round `j`. -/
def dgMacroInputDim (D c s j : ℕ) : ℕ := D ^ 2 * dgMacroSampleSize D c s j

/-- One factor-`D` sample-improve-trim macro-round: canonical Haar sample of `sCur` vectors,
single-round (`power = 1`) application of `F`, and collective trimming at radius `xi`. -/
noncomputable def dgFactorDMacroStep (L q p r : ℕ) {N : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (sCur : ℕ) (xi : ℝ)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (u : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) :=
  canonicalSampledIntervalWordTrim L q p r F 1 sCur xi W u

/-- Sequential `m`-round iterated factor-`D` macro-loop (`m ≤ R`) using independent Haar
coordinates `u : Fin R → rankUnitaryProduct ...` and sample-size schedule `sSched`. -/
noncomputable def dgFactorDMacroLoop (L q p r : ℕ) {N R : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (sSched : ℕ → ℕ) (xi : ℝ)
    (W₀ : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (u : Fin R → Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    (m : ℕ) → m ≤ R → Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))
  | 0, _ => W₀
  | m + 1, hm =>
      dgFactorDMacroStep L q p r F (sSched m) xi
        (dgFactorDMacroLoop L q p r F sSched xi W₀ u m (Nat.le_of_succ_le hm))
        (u ⟨m, hm⟩)

/-- Unconditional dimension bound after `m` macro-rounds under the decreasing schedule
`s_j = D ^ (c - j) * s`: for `m ≤ c`, `dim W_m ≤ D² s_m`, and at `m = c + 1`,
`dim W_{c+1} ≤ D s`. -/
theorem finrank_dgFactorDMacroLoop_le {L q p r N D c s : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (hN : N ≤ D) (xi : ℝ)
    (W₀ : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hW₀ : Module.finrank ℂ W₀ ≤ dgMacroInputDim D c s 0)
    (u : Fin (c + 1) → Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
    (∀ (m : ℕ) (hm : m ≤ c),
      Module.finrank ℂ (dgFactorDMacroLoop L q p r F (dgMacroSampleSize D c s) xi W₀ u m
        (Nat.le_succ_of_le hm)) ≤ dgMacroInputDim D c s m) ∧
    Module.finrank ℂ (dgFactorDMacroLoop L q p r F (dgMacroSampleSize D c s) xi W₀ u (c + 1)
      le_rfl) ≤ D * s := by
  have hstep (j : ℕ) (hj : j < c + 1) :
      Module.finrank ℂ (dgFactorDMacroLoop L q p r F (dgMacroSampleSize D c s) xi W₀ u
        (j + 1) hj) ≤ D * dgMacroSampleSize D c s j := by
    dsimp only [dgFactorDMacroLoop, dgFactorDMacroStep]
    refine (finrank_canonicalSampledIntervalWordTrim_le F 1 (dgMacroSampleSize D c s j) xi _
      _).trans ?_
    rw [pow_one]
    exact Nat.mul_le_mul_right _ hN
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · cases m with
    | zero => exact hW₀
    | succ j =>
      refine (hstep j (by omega)).trans (le_of_eq ?_)
      dsimp only [dgMacroInputDim, dgMacroSampleSize]
      have hsub : c - j = (c - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
  · refine (hstep c (Nat.lt_succ_self c)).trans (le_of_eq ?_)
    simp [dgMacroSampleSize]

/-- Joint Borel measurability of the orthogonal projection of `dgFactorDMacroLoop`. -/
theorem measurable_projectionMatrix_dgFactorDMacroLoop
    {X : Type*} [MeasurableSpace X] {L q p r N R : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (sSched : ℕ → ℕ) (xi : ℝ)
    (W₀ : X → Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hW₀ : Measurable (fun x ↦ (Matrix.toEuclideanCLM
      (n := interval L p r → Fin q) (𝕜 := ℂ)).symm (W₀ x).starProjection))
    (m : ℕ) (hm : m ≤ R) :
    Measurable (fun x : X × (Fin R → Matrix.rankUnitaryProduct
        (Fintype.card (interval L p r → Fin q))) ↦
      (Matrix.toEuclideanCLM (n := interval L p r → Fin q) (𝕜 := ℂ)).symm
        (dgFactorDMacroLoop L q p r F sSched xi (W₀ x.1) x.2 m hm).starProjection) := by
  induction m with
  | zero => exact hW₀.comp measurable_fst
  | succ m ih =>
    have hprev := ih (Nat.le_of_succ_le hm)
    have hstep := measurable_projectionMatrix_canonicalSampledIntervalWordTrim F 1 (sSched m) xi
      (fun x : X × (Fin R → Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) ↦
        dgFactorDMacroLoop L q p r F sSched xi (W₀ x.1) x.2 m (Nat.le_of_succ_le hm)) hprev
    have hcoord : Measurable (fun x : X × (Fin R → Matrix.rankUnitaryProduct
        (Fintype.card (interval L p r → Fin q))) ↦ x.2 ⟨m, hm⟩) :=
      (measurable_pi_apply (⟨m, hm⟩ : Fin R)).comp measurable_snd
    simpa only [dgFactorDMacroLoop, dgFactorDMacroStep, Function.comp_def, id_eq] using
      hstep.comp (measurable_id.prodMk hcoord)

private lemma dgFactorDMacroLoop_update_of_le {L q p r N R : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (sSched : ℕ → ℕ) (xi : ℝ)
    (W₀ : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (u : Fin R → Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)))
    (k : Fin R) (v : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q)))
    (m : ℕ) (hm : m ≤ R) (hmk : m ≤ k.val) :
    dgFactorDMacroLoop L q p r F sSched xi W₀ (Function.update u k v) m hm =
      dgFactorDMacroLoop L q p r F sSched xi W₀ u m hm := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [dgFactorDMacroLoop]
    have hne : (⟨m, hm⟩ : Fin R) ≠ k := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [ih (Nat.le_of_succ_le hm) (by omega), Function.update_of_ne hne]

end MacroScheduleAndLoop

section FactorDSamplingAndMacroStep

private lemma real_log_le_half {y : ℝ} (hy : 0 < y) : Real.log y ≤ y / 2 := by
  have h1 := Real.log_le_sub_one_of_pos (half_pos hy)
  rw [Real.log_div hy.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h1
  have hlog2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  linarith only [h1, hlog2]

/-- **Factor-`D` sampling failure exponent bound.** For `2 ≤ D`, `1 ≤ r`, `1 ≤ s ≤ sCur`, and
`1 ≤ Q ≤ D² sCur`, the Lemma `l:rs` failure expression is bounded by
`exp (12 r log D + 2 r log sCur - sCur / 16)`; at the uniform sample size
`s = ⌈4096 r (1 + log r + log D + log (1 / β'))⌉₊`, this is at most `exp (-sCur / 64) ≤ β'` for
**every** `sCur ≥ s`. -/
theorem viable_factorD_sampling_failure_le_exp {D r sCur Q : ℕ} {beta' : ℝ}
    (hD : 2 ≤ D) (hr : 1 ≤ r) (hbeta' : 0 < beta') (hbeta'1 : beta' ≤ 1)
    (hsCur : Nat.ceil (4096 * (r : ℝ) *
      (1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta'))) ≤ sCur)
    (hdim : Q ≤ D ^ 2 * sCur) :
    (if Q ≤ sCur then 0 else
      (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (sCur : ℝ) / (8 * Q))) ^ (2 * r) * (Q : ℝ) *
        Real.exp (-(sCur / 16 : ℝ))) ≤ beta' := by
  let A : ℝ := 1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')
  let s := Nat.ceil (4096 * (r : ℝ) * A)
  have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hD0 : (0 : ℝ) < D := by linarith only [hDR]
  have hr0 : (0 : ℝ) < r := by linarith only [hrR]
  have hlogr : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg hrR
  have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by linarith only [hDR])
  have hlogb : 0 ≤ Real.log (1 / beta') := Real.log_nonneg ((one_le_div hbeta').2 hbeta'1)
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith only [hlogr, hlogD, hlogb]
  have hs_lo : 4096 * (r : ℝ) * A ≤ (sCur : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hsCur)
  have hsCur1 : (1 : ℝ) ≤ sCur := by nlinarith only [hrR, hA1, hs_lo]
  have hsCur0 : (0 : ℝ) < sCur := by linarith only [hsCur1]
  by_cases hfull : Q ≤ sCur
  · rw [ite_eq_left hfull]; exact hbeta'.le
  · rw [ite_eq_right hfull]
    have hQ1 : 1 ≤ Q := by omega
    have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
    have hQ0 : (0 : ℝ) < Q := by linarith only [hQR]
    set x : ℝ := (1 - (1 / 4 : ℝ)) * (sCur : ℝ) / (8 * Q)
    have hx_lo : 3 / (32 * (D : ℝ) ^ 2) ≤ x := by
      dsimp only [x]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdimR : (Q : ℝ) ≤ (D : ℝ) ^ 2 * (sCur : ℝ) := by exact_mod_cast hdim
      linarith only [hdimR]
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
    have hsqrt_x : 1 / (4 * (D : ℝ)) ≤ Real.sqrt x := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ hx_lo)
      rw [div_pow, one_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_nonneg hD0.le 2]
    have h2div : 2 / Real.sqrt x ≤ 8 * (D : ℝ) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hx0)]
      have := mul_le_mul_of_nonneg_left hsqrt_x (by positivity : 0 ≤ 8 * (D : ℝ))
      have hsimp : 8 * (D : ℝ) * (1 / (4 * (D : ℝ))) = 2 := by field_simp [hD0.ne']; norm_num
      linarith only [this, hsimp]
    set base : ℝ := 1 + 2 / Real.sqrt x
    have hbase_pos : 0 < base := by dsimp only [base]; positivity
    have hbase_le : base ≤ 16 * (D : ℝ) := by dsimp only [base]; linarith only [h2div, hDR]
    have hlog2D : Real.log 2 ≤ Real.log (D : ℝ) := Real.log_le_log (by norm_num) hDR
    have hlog_base : Real.log base ≤ 5 * Real.log (D : ℝ) := by
      have h1 := Real.log_le_log hbase_pos hbase_le
      rw [Real.log_mul (by norm_num) hD0.ne',
        show Real.log (16 : ℝ) = 4 * Real.log 2 by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num] at h1
      linarith only [h1, hlog2D]
    have hlogQ : Real.log (Q : ℝ) ≤ 2 * Real.log (D : ℝ) + Real.log (sCur : ℝ) := by
      have hdimR : (Q : ℝ) ≤ (D : ℝ) ^ 2 * (sCur : ℝ) := by exact_mod_cast hdim
      have h1 := Real.log_le_log hQ0 hdimR
      rw [Real.log_mul (pow_ne_zero 2 hD0.ne') hsCur0.ne', Real.log_pow] at h1
      push_cast at h1; exact h1
    have hlogsCur_pos : 0 ≤ Real.log (sCur : ℝ) := Real.log_nonneg hsCur1
    have hpoly : (2 * (r : ℝ)) * Real.log base + Real.log (Q : ℝ) ≤
        12 * (r : ℝ) * Real.log (D : ℝ) + 2 * (r : ℝ) * Real.log (sCur : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_base (by positivity : 0 ≤ 2 * (r : ℝ))
      nlinarith only [h1, hlogQ, hrR, hlogD, hlogsCur_pos]
    have hlogD_term : 12 * (r : ℝ) * Real.log (D : ℝ) ≤ (sCur : ℝ) / 64 := by
      have hDA : Real.log (D : ℝ) ≤ A := by dsimp only [A]; linarith only [hlogr, hlogb]
      nlinarith only [hs_lo, hDA, hrR]
    have hlogs_term : 2 * (r : ℝ) * Real.log (sCur : ℝ) ≤ (sCur : ℝ) / 32 := by
      have hsplit : Real.log (sCur : ℝ) =
          Real.log (64 * (r : ℝ)) + Real.log ((sCur : ℝ) / (64 * (r : ℝ))) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp [hr0.ne']
      have hlog64 : Real.log (64 : ℝ) ≤ 6 := by
        rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; push_cast; linarith only [this]
      have hlog64r : Real.log (64 * (r : ℝ)) ≤ 6 + Real.log (r : ℝ) := by
        rw [Real.log_mul (by norm_num) hr0.ne']; linarith only [hlog64]
      have hhalf := real_log_le_half (show 0 < (sCur : ℝ) / (64 * (r : ℝ)) by positivity)
      have h1 : 2 * (r : ℝ) * Real.log (sCur : ℝ) ≤
          2 * (r : ℝ) * (6 + Real.log (r : ℝ)) + (sCur : ℝ) / 64 := by
        have hmul := mul_le_mul_of_nonneg_left (by linarith only [hsplit, hlog64r, hhalf] :
          Real.log (sCur : ℝ) ≤ 6 + Real.log (r : ℝ) + (sCur : ℝ) / (64 * (r : ℝ)) / 2)
          (by positivity : 0 ≤ 2 * (r : ℝ))
        have hcancel : 2 * (r : ℝ) * ((sCur : ℝ) / (64 * (r : ℝ)) / 2) = (sCur : ℝ) / 64 := by
          field_simp [hr0.ne']
        linarith only [hmul, hcancel]
      have h2 : 2 * (r : ℝ) * (6 + Real.log (r : ℝ)) ≤ (sCur : ℝ) / 64 := by
        have h6r : 6 + Real.log (r : ℝ) ≤ 6 * A := by
          dsimp only [A]; linarith only [hlogr, hlogD, hlogb]
        nlinarith only [hs_lo, h6r, hrR]
      linarith only [h1, h2]
    have hterm_exp : base ^ (2 * r) * (Q : ℝ) * Real.exp (-(sCur / 16 : ℝ)) ≤
        Real.exp (-((sCur : ℝ) / 64)) := by
      apply (Real.log_le_iff_le_exp (by positivity)).mp
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
        Real.log_mul (pow_ne_zero _ hbase_pos.ne') hQ0.ne', Real.log_pow, Real.log_exp]
      push_cast
      linarith only [hpoly, hlogD_term, hlogs_term]
    have htail : Real.exp (-((sCur : ℝ) / 64)) ≤ beta' := by
      have hle : Real.log (1 / beta') ≤ (sCur : ℝ) / 64 := by
        have hbA : Real.log (1 / beta') ≤ A := by dsimp only [A]; linarith only [hlogr, hlogD]
        nlinarith only [hs_lo, hbA, hrR, hA1]
      calc Real.exp (-((sCur : ℝ) / 64)) ≤ Real.exp (-Real.log (1 / beta')) :=
            Real.exp_le_exp.mpr (by linarith only [hle])
        _ = beta' := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hbeta']
    exact hterm_exp.trans htail

/-- **Factor-`D` canonical Haar sampling failure bound (`Q ≤ D² sCur`, `sCur ≥ s`).** -/
theorem rankUnitaryHaar_not_isViable_factorD_sample_le {L q p r D rDim sCur : ℕ} {beta' : ℝ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (hD : 2 ≤ D) (hr : 1 ≤ rDim) (hbeta' : 0 < beta') (hbeta'1 : beta' ≤ 1)
    (hsCur : Nat.ceil (4096 * (rDim : ℝ) *
      (1 + Real.log (rDim : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta'))) ≤ sCur)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (T : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q) ⊗[ℂ] F))
    (hTdim : Module.finrank ℂ T ≤ rDim)
    (hWT : Submodule.IsViable (1 / 4 : ℝ) W T)
    (hWdim : Module.finrank ℂ W ≤ D ^ 2 * sCur) :
    Matrix.rankUnitaryHaar (Fintype.card (interval L p r → Fin q))
      {u | ¬Submodule.IsViable (1 - 3 / (32 * (D : ℝ) ^ 2))
        (canonicalIntervalRangeSample L q p r sCur W u) T} ≤ ENNReal.ofReal beta' := by
  set Q := Module.finrank ℂ W
  by_cases hQs : Q ≤ sCur
  · have hempty : {u | ¬Submodule.IsViable (1 - 3 / (32 * (D : ℝ) ^ 2))
        (canonicalIntervalRangeSample L q p r sCur W u) T} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      apply hu
      rw [canonicalIntervalRangeSample_eq_self_of_finrank_le W hQs u]
      have hD2 : (4 : ℝ) ≤ (D : ℝ) ^ 2 := by exact_mod_cast (show 4 ≤ D ^ 2 by nlinarith only [hD])
      have hfrac : 3 / (32 * (D : ℝ) ^ 2) ≤ 3 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hD2]
      exact hWT.of_le (by linarith only [hfrac])
    rw [hempty, measure_empty]; exact zero_le
  · have hmin : min sCur Q = sCur := min_eq_left (by omega)
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
    have hc_le : 3 / (32 * (D : ℝ) ^ 2) ≤
        (1 - (1 / 4 : ℝ)) * ((min sCur Q : ℕ) : ℝ) / (8 * (Q : ℝ)) := by
      rw [hmin, div_le_div_iff₀ (by positivity) (by positivity)]
      have hdimR : (Q : ℝ) ≤ (D : ℝ) ^ 2 * (sCur : ℝ) := by exact_mod_cast hWdim
      linarith only [hdimR]
    have hsub : {u | ¬Submodule.IsViable (1 - 3 / (32 * (D : ℝ) ^ 2))
          (canonicalIntervalRangeSample L q p r sCur W u) T} ⊆
        {u | ¬Submodule.IsViable (1 - (1 - (1 / 4 : ℝ)) * ((min sCur Q : ℕ) : ℝ) / (8 * (Q : ℝ)))
          (canonicalIntervalRangeSample L q p r sCur W u) T} :=
      fun u hbad hgood ↦ hbad (hgood.of_le (by linarith only [hc_le]))
    have hfail := (measure_mono hsub).trans
      (rankUnitaryHaar_not_isViable_canonicalIntervalRangeSample_le L q p r sCur W hWT)
    refine hfail.trans (ENNReal.ofReal_le_ofReal ?_)
    have hbase1 : (1 : ℝ) ≤ 1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (sCur : ℝ) / (8 * (Q : ℝ))) :=
      le_add_of_nonneg_right (by positivity)
    have hmono : (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (sCur : ℝ) / (8 * (Q : ℝ)))) ^
          (2 * Module.finrank ℂ T) * (Q : ℝ) * Real.exp (-((sCur : ℝ) / 16)) ≤
        (1 + 2 / Real.sqrt ((1 - (1 / 4 : ℝ)) * (sCur : ℝ) / (8 * (Q : ℝ)))) ^
          (2 * rDim) * (Q : ℝ) * Real.exp (-((sCur : ℝ) / 16)) := by
      gcongr
    have hbound := viable_factorD_sampling_failure_le_exp hD hr hbeta' hbeta'1 hsCur hWdim
    rw [ite_eq_right hQs] at hbound
    rw [hmin]
    exact hmono.trans hbound

/-- **Single factor-`D` macro-round failure bound (`≤ ENNReal.ofReal β'`).**
Starting from a `3/100`-viable subspace `W` of dimension `≤ D² sCur` (`sCur ≥ s`), one round of
Haar sampling (`sCur` vectors), single-step (`power = 1`) soft-`Generate` improvement
(`D⁶ Δ ≤ 10⁻⁵`), and collective trimming against a `1/10000`-close DG reference subspace fails
to be `3/200`-viable for `G` on a set of Haar measure at most `ENNReal.ofReal β'`. -/
theorem rankUnitaryHaar_factorD_macroStep_failure_le {L q p r N D rDim Dref sCur : ℕ}
    {beta' Delta : ℝ}
    (hrL : r - p - 1 ≤ L) (hD : 2 ≤ D) (hr : 1 ≤ rDim) (hDref : 1 ≤ Dref)
    (hbeta' : 0 < beta') (hbeta'1 : beta' ≤ 1)
    (hsCur : Nat.ceil (4096 * (rDim : ℝ) *
      (1 + Real.log (rDim : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta'))) ≤ sCur)
    (G Thi Tlo Uref : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (hThiDim : Module.finrank ℂ Thi ≤ rDim)
    (hGThi : Submodule.IsCloseTo (1 / 10000 : ℝ) G Thi)
    (hTloG : Submodule.IsCloseTo (1 / 10000 : ℝ) Tlo G)
    (hGU : Submodule.IsCloseTo (1 / 10000 : ℝ) G Uref)
    (hUG : Submodule.IsCloseTo (1 / 10000 : ℝ) Uref G)
    (hU : ∀ v ∈ Uref, IsOpenMPS L q Dref (fun x ↦ v x))
    (hDelta : 0 ≤ Delta) (htrade : (D : ℝ) ^ 6 * Delta ≤ 1 / 100000)
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (himprove : ∀ (S : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))) (delta : ℝ),
      Submodule.IsViable delta S
        (Thi.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap) →
      delta < 1 →
      Submodule.IsViable (Delta / (1 - delta) ^ 2)
        (⨆ i, S.map (wordFamily F 1 i).toLinearMap)
        (Tlo.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap))
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hWG : Submodule.IsViable (3 / 100 : ℝ) W
      (G.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap))
    (hWdim : Module.finrank ℂ W ≤ D ^ 2 * sCur) :
    let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
    Matrix.rankUnitaryHaar (Fintype.card (interval L p r → Fin q))
      {u | ¬Submodule.IsViable (3 / 200 : ℝ) (dgFactorDMacroStep L q p r F sCur xi W u)
        (G.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap)} ≤
      ENNReal.ofReal beta' := by
  intro xi
  set RC := Entropy.regionTensorCoordinates q (interval L p r)
  have hWT : Submodule.IsViable (1 / 4 : ℝ) W (Thi.map RC.toLinearEquiv.toLinearMap) :=
    (Submodule.IsCloseTo.trans hWG ((Submodule.isCloseTo_map_iff RC).mpr hGThi)
      (by norm_num)).of_le (by norm_num)
  have hTdim : Module.finrank ℂ (Thi.map RC.toLinearEquiv.toLinearMap) ≤ rDim := by
    rw [LinearEquiv.finrank_map_eq]; exact hThiDim
  have hxi_rad := Real.viable_node_trimming_radius_budget hrL hDref
  have hsub : {u | ¬Submodule.IsViable (3 / 200 : ℝ) (dgFactorDMacroStep L q p r F sCur xi W u)
        (G.map RC.toLinearEquiv.toLinearMap)} ⊆
      {u | ¬Submodule.IsViable (1 - 3 / (32 * (D : ℝ) ^ 2))
        (canonicalIntervalRangeSample L q p r sCur W u)
        (Thi.map RC.toLinearEquiv.toLinearMap)} := by
    intro u hbad hsample
    apply hbad
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have halpha_pos : 0 < 3 / (32 * (D : ℝ) ^ 2) := by positivity
    have himp := himprove _ (1 - 3 / (32 * (D : ℝ) ^ 2)) hsample (by linarith only [halpha_pos])
    rw [sub_sub_cancel] at himp
    have herr_tlo : Delta / (3 / (32 * (D : ℝ) ^ 2)) ^ 2 ≤ 1 / 3000 := by
      have hD2 : (4 : ℝ) ≤ (D : ℝ) ^ 2 := by
        exact_mod_cast (show 4 ≤ D ^ 2 by nlinarith only [hD])
      have hD46 : 4 * (D : ℝ) ^ 4 ≤ (D : ℝ) ^ 6 := by nlinarith only [hD2, pow_nonneg hDpos.le 4]
      have hrew : Delta / (3 / (32 * (D : ℝ) ^ 2)) ^ 2 =
          (1024 / 9 : ℝ) * ((D : ℝ) ^ 4 * Delta) := by
        field_simp [hDpos.ne']; ring
      rw [hrew]
      nlinarith only [hD46, hDelta, htrade]
    have hVG : Submodule.IsViable (1 / 400 : ℝ)
        (⨆ i, (canonicalIntervalRangeSample L q p r sCur W u).map (wordFamily F 1 i).toLinearMap)
        (G.map RC.toLinearEquiv.toLinearMap) :=
      (Submodule.IsCloseTo.trans (himp.of_le herr_tlo)
        ((Submodule.isCloseTo_map_iff RC).mpr hTloG) (by norm_num)).of_le (by norm_num)
    unfold dgFactorDMacroStep canonicalSampledIntervalWordTrim intervalFamilyTrimStep
    exact (isViable_intervalTrimSubspace_of_reference hDref (by norm_num) (by norm_num)
      hxi_rad.1 hGU hUG hU _ hVG).of_le (by linarith only [hxi_rad.2])
  exact (measure_mono hsub).trans
    (rankUnitaryHaar_not_isViable_factorD_sample_le hD hr hbeta' hbeta'1 hsCur W _ hTdim hWT hWdim)

/-- **Product-Haar failure bound for the `m`-round factor-`D` macro-loop (`≤ m * β'`).**
Induction on `m ≤ R` via `MeasureTheory.Measure.pi_le_of_update_sections`. -/
theorem pi_rankUnitaryHaar_dgFactorDMacroLoop_failure_le {L q p r N R : ℕ}
    (F : Fin N → EuclideanSpace ℂ (interval L p r → Fin q) →L[ℂ]
      EuclideanSpace ℂ (interval L p r → Fin q))
    (sSched : ℕ → ℕ) (xi : ℝ)
    (G : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (W₀ : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hW₀ : Submodule.IsViable (3 / 100 : ℝ) W₀
      (G.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap))
    (beta' : ℝ≥0∞)
    (hstep : ∀ (j : ℕ) (hj : j < R)
      (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q))),
      (∃ u, W = dgFactorDMacroLoop L q p r F sSched xi W₀ u j (Nat.le_of_succ_le hj)) →
      Submodule.IsViable (3 / 100 : ℝ) W
        (G.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap) →
      Matrix.rankUnitaryHaar (Fintype.card (interval L p r → Fin q))
        {v | ¬Submodule.IsViable (3 / 200 : ℝ) (dgFactorDMacroStep L q p r F (sSched j) xi W v)
          (G.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap)} ≤
        beta')
    (m : ℕ) (hm : m ≤ R) :
    Measure.pi (fun _ : Fin R ↦
        Matrix.rankUnitaryHaar (Fintype.card (interval L p r → Fin q)))
      {u | ¬Submodule.IsViable (if m = 0 then (3 / 100 : ℝ) else (3 / 200 : ℝ))
        (dgFactorDMacroLoop L q p r F sSched xi W₀ u m hm)
        (G.map (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap)} ≤
      (m : ℝ≥0∞) * beta' := by
  set RC := Entropy.regionTensorCoordinates q (interval L p r)
  set μ := Measure.pi (fun _ : Fin R ↦
    Matrix.rankUnitaryHaar (Fintype.card (interval L p r → Fin q)))
  induction m with
  | zero =>
    simp only [↓reduceIte, dgFactorDMacroLoop, hW₀, not_true_eq_false, Set.ofPred_false,
      measure_empty, Nat.cast_zero, zero_mul, le_refl]
  | succ m ih =>
    have hprev_le := ih (Nat.le_of_succ_le hm)
    let δm : ℝ := if m = 0 then (3 / 100 : ℝ) else (3 / 200 : ℝ)
    have hδm_le : δm ≤ 3 / 100 := by dsimp only [δm]; split_ifs <;> norm_num
    let BadPrev : Set (Fin R → Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :=
      {u | ¬Submodule.IsViable δm
        (dgFactorDMacroLoop L q p r F sSched xi W₀ u m (Nat.le_of_succ_le hm))
        (G.map RC.toLinearEquiv.toLinearMap)}
    let Guard : Set (Fin R → Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :=
      {u | Submodule.IsViable δm
          (dgFactorDMacroLoop L q p r F sSched xi W₀ u m (Nat.le_of_succ_le hm))
          (G.map RC.toLinearEquiv.toLinearMap) ∧
        ¬Submodule.IsViable (3 / 200 : ℝ)
          (dgFactorDMacroLoop L q p r F sSched xi W₀ u (m + 1) hm)
          (G.map RC.toLinearEquiv.toLinearMap)}
    have hmeas_loop (k : ℕ) (hk : k ≤ R) (δ : ℝ) :
        MeasurableSet {u : Fin R → Matrix.rankUnitaryProduct
            (Fintype.card (interval L p r → Fin q)) |
          Submodule.IsViable δ (dgFactorDMacroLoop L q p r F sSched xi W₀ u k hk)
            (G.map RC.toLinearEquiv.toLinearMap)} := by
      have hm_proj := (measurable_projectionMatrix_dgFactorDMacroLoop (X := Unit) F sSched xi
        (fun _ ↦ W₀) measurable_const k hk).comp
          ((measurable_const (a := ())).prodMk measurable_id)
      exact Submodule.measurableSet_isViable_of_measurable_projectionMatrix _ hm_proj δ _
    have hGuard_meas : MeasurableSet Guard :=
      (hmeas_loop m (Nat.le_of_succ_le hm) δm).inter (hmeas_loop (m + 1) hm (3 / 200)).compl
    have hGuard_le : μ Guard ≤ beta' := by
      refine Measure.pi_le_of_update_sections
        (fun _ : Fin R ↦ Matrix.rankUnitaryHaar (Fintype.card (interval L p r → Fin q)))
        ⟨m, hm⟩ hGuard_meas beta' fun u ↦ ?_
      set Wm := dgFactorDMacroLoop L q p r F sSched xi W₀ u m (Nat.le_of_succ_le hm)
      have hupd (v : Matrix.rankUnitaryProduct (Fintype.card (interval L p r → Fin q))) :
          dgFactorDMacroLoop L q p r F sSched xi W₀ (Function.update u ⟨m, hm⟩ v) m
            (Nat.le_of_succ_le hm) = Wm :=
        dgFactorDMacroLoop_update_of_le F sSched xi W₀ u ⟨m, hm⟩ v m (Nat.le_of_succ_le hm) le_rfl
      by_cases hWm : Submodule.IsViable δm Wm (G.map RC.toLinearEquiv.toLinearMap)
      · refine (measure_mono ?_).trans
          (hstep m hm Wm ⟨u, rfl⟩ (hWm.of_le hδm_le))
        intro v hv
        have hv2 := hv.2
        dsimp only [dgFactorDMacroLoop] at hv2
        rw [hupd v, Function.update_self] at hv2
        exact hv2
      · have hempty : {v | Function.update u ⟨m, hm⟩ v ∈ Guard} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro v hv
          have hv1 := hv.1
          rw [hupd v] at hv1
          exact hWm hv1
        rw [hempty, measure_empty]; exact zero_le
    have hsub : {u | ¬Submodule.IsViable (if m + 1 = 0 then (3 / 100 : ℝ) else (3 / 200 : ℝ))
          (dgFactorDMacroLoop L q p r F sSched xi W₀ u (m + 1) hm)
          (G.map RC.toLinearEquiv.toLinearMap)} ⊆ BadPrev ∪ Guard := by
      intro u hu
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hu
      by_cases hprev : Submodule.IsViable δm
          (dgFactorDMacroLoop L q p r F sSched xi W₀ u m (Nat.le_of_succ_le hm))
          (G.map RC.toLinearEquiv.toLinearMap)
      · exact Or.inr ⟨hprev, hu⟩
      · exact Or.inl hprev
    calc μ _ ≤ μ (BadPrev ∪ Guard) := measure_mono hsub
      _ ≤ μ BadPrev + μ Guard := measure_union_le _ _
      _ ≤ (m : ℝ≥0∞) * beta' + beta' := add_le_add hprev_le hGuard_le
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * beta' := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

end FactorDSamplingAndMacroStep

section RoundCountUnionBound

/-- Every fourth-order soft-`Generate` family-size bound satisfies `20 ^ 20 ≤ D`. -/
theorem softLDTree_count_ge_pow_twenty {q : ℕ} {w etaLD : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (heta : 0 ≤ etaLD) :
    let ell := softLDTreeEll q w etaLD
    let k := ell ^ 2
    20 ^ 20 ≤ ((4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell))) ^ 2 := by
  intro ell k
  have hell100 : 100 ≤ ell := (softLDTree_parameter_summary (L := 2) hq hw heta).1
  have hk : 10000 ≤ k := by dsimp only [k]; nlinarith only [hell100]
  have hqk : 20 ≤ q * k := by nlinarith only [hq, hk]
  have hexp : 20 ≤ 36 * ell + 4 * (k / ell) := by omega
  have hDc : 20 ^ 20 ≤ (4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell)) :=
    calc 20 ^ 20 ≤ (q * k) ^ 20 := Nat.pow_le_pow_left hqk 20
      _ ≤ (q * k) ^ (36 * ell + 4 * (k / ell)) := Nat.pow_le_pow_right (by omega) hexp
      _ ≤ (4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell)) :=
          Nat.le_mul_of_pos_left _ (by omega)
  have h1 : 1 ≤ (4 * k + 1) * (q * k) ^ (36 * ell + 4 * (k / ell)) := by
    have : 1 ≤ 20 ^ 20 := by decide
    omega
  exact hDc.trans (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))

private lemma add_two_le_pow_twenty (m : ℕ) (hm : 1 ≤ m) : m + 2 ≤ 20 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ j =>
      have hk := ih (by omega)
      have hpow : 20 ^ (j + 2) = 20 * 20 ^ (j + 1) := by rw [pow_succ']
      omega

/-- **Macro-round union-bound absorption `(c + 1) * β' ≤ β`.**
When `20 ^ 20 ≤ D`, `1 ≤ r`, `0 < β < 1`, and `log (1 / β) ≤ 2 (L + 2)` (in particular for
`β = 1 / L²` at `L ≥ 2`), splitting the per-node budget into `β' = β / (L + r + 10)` ensures
`c + 1 = Nat.clog D s + 1 ≤ L + r + 10`, hence `(c + 1) * β' ≤ β`. -/
theorem clog_add_one_mul_sub_beta_le {L r D : ℕ} {beta : ℝ}
    (hD : 20 ^ 20 ≤ D) (hr : 1 ≤ r) (hbeta : 0 < beta) (hbeta1 : beta < 1)
    (hlogb : Real.log (1 / beta) ≤ 2 * ((L : ℝ) + 2)) :
    let beta' := beta / ((L : ℝ) + (r : ℝ) + 10)
    let s := Nat.ceil (4096 * (r : ℝ) *
      (1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')))
    let c := Nat.clog D s
    0 < beta' ∧ beta' < 1 ∧ c + 1 ≤ L + r + 10 ∧
      ((c + 1 : ℕ) : ℝ) * beta' ≤ beta ∧
      ((c + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal beta' ≤ ENNReal.ofReal beta := by
  intro beta' s c
  have hden_pos : (0 : ℝ) < (L : ℝ) + (r : ℝ) + 10 := by positivity
  have hbeta'0 : 0 < beta' := div_pos hbeta hden_pos
  have hbeta'1 : beta' < 1 := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    exact (div_lt_one hden_pos).mpr (by linarith only [hbeta1, hL0, hr0])
  have hD2 : 2 ≤ D := (by decide : 2 ≤ 20 ^ 20).trans hD
  have hs_ub := (Real.viable_node_uniform_sampling_size hD2 hr hbeta'0 hbeta'1.le).2.1
  change (s : ℝ) ≤ 4097 * (r : ℝ) *
      (1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')) at hs_ub
  have hlogr_le : Real.log (r : ℝ) ≤ (r : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r by exact_mod_cast (by omega : 0 < r))
    linarith only [this]
  have hlogD_le : Real.log (D : ℝ) ≤ (D : ℝ) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D by exact_mod_cast (by omega : 0 < D))
    linarith only [this]
  have hlogb'_le : Real.log (1 / beta') ≤ 2 * ((L : ℝ) + 2) + ((L : ℝ) + (r : ℝ) + 10) := by
    have heq : 1 / beta' = (1 / beta) * ((L : ℝ) + (r : ℝ) + 10) := by
      dsimp only [beta']; rw [one_div_div, div_eq_mul_one_div, mul_comm]
    rw [heq, Real.log_mul (by positivity) hden_pos.ne']
    have hlogden := Real.log_le_sub_one_of_pos hden_pos
    linarith only [hlogb, hlogden]
  set M : ℕ := L + r + 10
  have hM11 : 11 ≤ M := by omega
  have hMR : (M : ℝ) = (L : ℝ) + (r : ℝ) + 10 := by dsimp only [M]; push_cast; ring
  have hs_le_nat : s ≤ 4097 * 4 * M ^ 2 * D := by
    have hinner : 1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta') ≤
        4 * (M : ℝ) * (D : ℝ) := by
      have hDR1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
      have hMR1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      have hsum : 1 + Real.log (r : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta') ≤
          3 * (M : ℝ) + (D : ℝ) := by
        linarith only [hlogr_le, hlogD_le, hlogb'_le, hMR, Nat.cast_nonneg (α := ℝ) L,
          Nat.cast_nonneg (α := ℝ) r]
      nlinarith only [hsum, hDR1, hMR1]
    have hrM : (r : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show r ≤ M by omega)
    have hR : (s : ℝ) ≤ ((4097 * 4 * M ^ 2 * D : ℕ) : ℝ) := by
      push_cast
      calc (s : ℝ) ≤ 4097 * (r : ℝ) * (4 * (M : ℝ) * (D : ℝ)) :=
            hs_ub.trans (mul_le_mul_of_nonneg_left hinner (by positivity))
        _ ≤ 4097 * (M : ℝ) * (4 * (M : ℝ) * (D : ℝ)) := by gcongr
        _ = 16388 * (M : ℝ) ^ 2 * (D : ℝ) := by ring
    exact_mod_cast hR
  have hs_le_pow : s ≤ D ^ (L + r + 9) := by
    have hm1 : 1 ≤ L + r + 8 := by omega
    have hM_le : M ≤ 20 ^ (L + r + 8) := by
      have := add_two_le_pow_twenty (L + r + 8) hm1
      dsimp only [M]; omega
    have h4097 : 4097 * 4 ≤ 20 ^ 4 := by decide
    have hbig : 4097 * 4 * M ^ 2 ≤ D ^ (L + r + 8) := by
      calc 4097 * 4 * M ^ 2 ≤ 20 ^ 4 * (20 ^ (L + r + 8)) ^ 2 :=
            Nat.mul_le_mul h4097 (Nat.pow_le_pow_left hM_le 2)
        _ = 20 ^ (4 + 2 * (L + r + 8)) := by rw [← pow_mul, ← pow_add, mul_comm (L + r + 8) 2]
        _ ≤ 20 ^ (20 * (L + r + 8)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = (20 ^ 20) ^ (L + r + 8) := by rw [pow_mul]
        _ ≤ D ^ (L + r + 8) := Nat.pow_le_pow_left hD _
    calc s ≤ 4097 * 4 * M ^ 2 * D := hs_le_nat
      _ ≤ D ^ (L + r + 8) * D := Nat.mul_le_mul_right D hbig
      _ = D ^ (L + r + 9) := (pow_succ D (L + r + 8)).symm
  have hc_le : c + 1 ≤ L + r + 10 := by
    have hc9 : c ≤ L + r + 9 := (Nat.clog_le_iff_le_pow (by omega : 1 < D)).mpr hs_le_pow
    omega
  have hmulR : ((c + 1 : ℕ) : ℝ) * beta' ≤ beta := by
    have hle : ((c + 1 : ℕ) : ℝ) ≤ (L : ℝ) + (r : ℝ) + 10 := by exact_mod_cast hc_le
    dsimp only [beta']
    rw [mul_div_assoc', div_le_iff₀ hden_pos]
    exact (mul_le_mul_of_nonneg_right hle hbeta.le).trans_eq (mul_comm _ _)
  refine ⟨hbeta'0, hbeta'1, hc_le, hmulR, ?_⟩
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hmulR

end RoundCountUnionBound

end TNLean.MPS.AreaLaw.ALVV
