/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Real.ExplicitThresholds
import TNLean.PEPS.AreaLaw.Collar.Defs
import QICLean.ManyBody.Entropy.MutualInformationPerturbation

/-!
# Scale arithmetic and truncation entropy transfer

Elementary consequences of the scales `scanner:scales` (`ScaleFacts`) and the Lemma 2.1
continuity cost for transferring regional entropies from `Ω` to `\widetilde Ω`.

## Main results

* `TNLean.PEPS.AreaLaw.Scan.eventually_scaleFacts`, with the explicit threshold
  `TNLean.PEPS.AreaLaw.Scan.ScannerExponents.scaleFactsThreshold`
* `TNLean.PEPS.AreaLaw.Scan.eventually_continuityCost_le`, with the explicit threshold
  `TNLean.PEPS.AreaLaw.Scan.continuityCostThreshold`
* `TNLean.PEPS.AreaLaw.Scan.abs_regionEntropy_sub_le_of_truncationEntropyThreshold_le`,
  `TNLean.PEPS.AreaLaw.Scan.eventually_abs_regionEntropy_sub_le_of_truncation`: the transfer of
  regional entropies across the truncation, beyond `truncationEntropyThreshold`

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  section file `08-scanner.tex`, lines 32–59 (scales) and 399–404 (entropy transfer).
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`. Independently
  formalized from the manuscript; no upstream Lean proof text is reused.
-/

namespace TNLean.PEPS.AreaLaw.Scan

open Filter


/-- A positive power of `n` eventually exceeds any bound. -/
lemma eventually_le_natCast_rpow {y : ℝ} (hy : 0 < y) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b ≤ (n : ℝ) ^ y :=
  eventually_atTop.2 ⟨_, fun _ => Real.le_natCast_rpow_of_natRpowThreshold_le hy⟩

/-- `⌊x⌋₊ ≥ x / 2` once `x ≥ 2`. -/
lemma half_le_floor {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ ⌊x⌋₊ := by
  have := Nat.lt_floor_add_one x
  linarith

/-- The explicit threshold of the elementary scale facts: `n ≥ 2`, `n^μ ≥ 2`, `n^{1-ℓ} ≥ 2` and
`n^{1-ℓ-μ} ≥ 48` (`08-scanner.tex`, lines 32–42, 469, 480, 519–520). -/
noncomputable def ScannerExponents.scaleFactsThreshold (X : ScannerExponents) : ℕ :=
  max 2 (max (Real.natRpowThreshold X.mu 2)
    (max (Real.natRpowThreshold (1 - X.ell) 2)
      (Real.natRpowThreshold (1 - X.ell - X.mu) 48)))

/-- The elementary scale facts hold, with `C₁ = 32`, at every `n` from the explicit threshold
`X.scaleFactsThreshold` on (`08-scanner.tex`, lines 32–42, 469, 480, 519–520). -/
theorem scaleFacts_of_scaleFactsThreshold_le (X : ScannerExponents) {n : ℕ}
    (hthr : X.scaleFactsThreshold ≤ n) : ScaleFacts X n 32 := by
  have hμ : 0 < X.mu := X.kappa_pos.trans X.kappa_lt_mu
  have hℓ : 0 < 1 - X.ell := sub_pos.2 X.ell_lt_one
  have hℓμ : 0 < 1 - X.ell - X.mu := by linarith [X.mu_lt_one_sub_ell]
  simp only [ScannerExponents.scaleFactsThreshold, max_le_iff] at hthr
  obtain ⟨hn, hm, hL, hK⟩ := hthr
  replace hm := Real.le_natCast_rpow_of_natRpowThreshold_le hμ hm
  replace hL := Real.le_natCast_rpow_of_natRpowThreshold_le hℓ hL
  replace hK := Real.le_natCast_rpow_of_natRpowThreshold_le hℓμ hK
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn2]
  have hn1 : (1 : ℝ) ≤ n := by linarith only [hn2]
  have hm_le : (X.m n : ℝ) ≤ (n : ℝ) ^ X.mu := Nat.floor_le (by positivity)
  have hm_ge : (n : ℝ) ^ X.mu / 2 ≤ X.m n := half_le_floor hm
  have hL_le : (X.L n : ℝ) ≤ (n : ℝ) ^ (1 - X.ell) := Nat.floor_le (by positivity)
  have hL_ge : (n : ℝ) ^ (1 - X.ell) / 2 ≤ X.L n := half_le_floor hL
  have hm_pos : (0 : ℝ) < X.m n := by linarith only [hm, hm_ge]
  have hsplit : (n : ℝ) ^ (1 - X.ell) = (n : ℝ) ^ (1 - X.ell - X.mu) * (n : ℝ) ^ X.mu := by
    rw [← Real.rpow_add hn0]; ring_nf
  have hratio : 3 * (8 * X.m n) ≤ (X.L n : ℝ) := by
    have h1 : 3 * (8 * X.m n) ≤ 3 * (8 * (n : ℝ) ^ X.mu) := by gcongr
    have h2 : 3 * (8 * (n : ℝ) ^ X.mu) ≤ (n : ℝ) ^ (1 - X.ell) / 2 := by
      rw [hsplit]
      have := mul_le_mul_of_nonneg_right hK (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ X.mu)
      linarith only [this]
    linarith only [hm_le, hL_ge, h2]
  have hdiv : (X.L n : ℝ) < X.K n * (8 * X.m n) + 8 * X.m n := by
    have h := Nat.lt_div_mul_add (a := X.L n) (b := 8 * X.m n) (by
      have : 0 < X.m n := by exact_mod_cast hm_pos
      omega)
    unfold ScannerExponents.K
    exact_mod_cast h
  have hK1 : (2 : ℝ) < X.K n := by
    by_contra h
    push Not at h
    have : (X.K n : ℝ) * (8 * X.m n) ≤ 2 * (8 * X.m n) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    nlinarith only [hratio, hdiv, this]
  have hKpos : (0 : ℝ) < X.K n := by linarith only [hK1]
  have hmK : (n : ℝ) ^ (1 - X.ell) ≤ 32 * (X.m n * X.K n) := by
    have : (24 : ℝ) * X.m n ≤ X.L n := by nlinarith only [hratio]
    nlinarith only [hm, hm_ge, hL_ge, hratio, hdiv]
  have hnL : (n : ℝ) = (n : ℝ) ^ X.ell * (n : ℝ) ^ (1 - X.ell) := by
    rw [← Real.rpow_add hn0]; simp
  have hκ1 : (1 : ℝ) ≤ (n : ℝ) ^ X.kappa := Real.one_le_rpow hn1 X.kappa_pos.le
  have hκe : (n : ℝ) ^ X.kappa ≤ (n : ℝ) ^ X.e :=
    Real.rpow_le_rpow_of_exponent_le hn1 X.kappa_le_e
  refine
    { two_le_n := hn
      one_le_K := by exact_mod_cast (show (1 : ℝ) ≤ X.K n by linarith only [hK1])
      one_le_m := by exact_mod_cast (show (1 : ℝ) ≤ X.m n by linarith only [hm, hm_ge])
      one_le_D := Nat.one_le_iff_ne_zero.2 (by
        unfold ScannerExponents.D
        exact (Nat.ceil_pos.2 (by positivity)).ne')
      L_le_n := Nat.floor_le_of_le (by
        simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [X.ell_pos] :
          1 - X.ell ≤ 1))
      eps_pos := by unfold ScannerExponents.eps; positivity
      eps_lt_one := Real.rpow_lt_one_of_one_lt_of_neg (by linarith only [
          hn2]) (by linarith only [X.nu_pos])
      one_le_C₁ := by norm_num
      pow_e_div_m_le := ?_
      D_le := ?_
      coefficient_le := ?_ }
  · rw [Real.rpow_sub hn0, div_le_iff₀ hm_pos]
    have ht : 0 ≤ (n : ℝ) ^ X.e / (n : ℝ) ^ X.mu := by positivity
    have hc : (n : ℝ) ^ X.e / (n : ℝ) ^ X.mu * (n : ℝ) ^ X.mu = (n : ℝ) ^ X.e :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hm_ge ht, hm_ge, hκ1, hκe, ht, hc]
  · have : (X.D n : ℝ) < (n : ℝ) ^ X.kappa + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hκ1, hκe, this]
  · rw [div_le_iff₀ (by positivity)]
    calc n * (X.D n : ℝ) ^ 2
        = (X.D n : ℝ) ^ 2 * ((n : ℝ) ^ X.ell * (n : ℝ) ^ (1 - X.ell)) := by
          rw [← hnL]; ring
      _ ≤ (X.D n : ℝ) ^ 2 * ((n : ℝ) ^ X.ell * (32 * (X.m n * X.K n))) := by
          gcongr
      _ = _ := by ring

/-- The elementary scale facts hold for all sufficiently large `n` (`08-scanner.tex`,
lines 32–42, 469, 480, 519–520), with `C₁ = 32`. -/
theorem eventually_scaleFacts (X : ScannerExponents) :
    ∃ C₁ : ℝ, ∀ᶠ n in atTop, ScaleFacts X n C₁ :=
  ⟨32, eventually_atTop.2 ⟨_, fun _ => scaleFacts_of_scaleFactsThreshold_le X⟩⟩

/-- The explicit threshold `max 1 ⌈C (1 + C lq)⌉₊` beyond which the continuity cost of
Lemma 2.1 at trace distance `n^{-500}` is at most `n^{-247}` (`08-scanner.tex`,
lines 400–403). -/
noncomputable def continuityCostThreshold (C lq : ℝ) : ℕ :=
  max 1 ⌈C * (1 + C * lq)⌉₊

/-- The continuity cost `C √t (1 + C n² log q)` of Lemma 2.1 at trace distance
`t ≤ n^{-500}` is at most `n^{-247}` for every `n ≥ continuityCostThreshold C lq`
(`08-scanner.tex`, lines 400–403). -/
lemma continuityCost_le_of_continuityCostThreshold_le (C lq : ℝ) (hC : 0 ≤ C) (hlq : 0 ≤ lq)
    {n : ℕ} (hthr : continuityCostThreshold C lq ≤ n) :
    ∀ t : ℝ, t ≤ (n : ℝ) ^ (-500 : ℝ) →
      C * √t * (1 + C * (n : ℝ) ^ 2 * lq) ≤ (n : ℝ) ^ (-247 : ℝ) := by
  intro t ht
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hthr
  have hnC : C * (1 + C * lq) ≤ n := Nat.ceil_le.mp ((le_max_right _ _).trans hthr)
  have hn0 : (0 : ℝ) < n := by linarith
  have hs : √t ≤ (n : ℝ) ^ (-250 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    rw [show (-250 : ℝ) * ((2 : ℕ) : ℝ) = -500 by norm_num]
    exact ht
  have hsplit :
      (n : ℝ) ^ (-247 : ℝ) = (n : ℝ) ^ (-250 : ℝ) * ((n : ℝ) * (n : ℝ) ^ 2) := by
    rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_add hn0]; norm_num
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  have h1 : 1 + C * (n : ℝ) ^ 2 * lq ≤ (1 + C * lq) * (n : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg hC hlq, hn2]
  have hp : (0 : ℝ) ≤ (n : ℝ) ^ (-250 : ℝ) := by positivity
  calc C * √t * (1 + C * (n : ℝ) ^ 2 * lq)
      ≤ C * (n : ℝ) ^ (-250 : ℝ) * ((1 + C * lq) * (n : ℝ) ^ 2) := by
        have : 0 ≤ 1 + C * (n : ℝ) ^ 2 * lq := by positivity
        gcongr
    _ = (n : ℝ) ^ (-250 : ℝ) * ((C * (1 + C * lq)) * (n : ℝ) ^ 2) := by ring
    _ ≤ (n : ℝ) ^ (-250 : ℝ) * ((n : ℝ) * (n : ℝ) ^ 2) := by gcongr
    _ = _ := hsplit.symm

/-- The continuity cost `C √t (1 + C n² log q)` of Lemma 2.1 at trace distance
`t ≤ n^{-500}` is at most `n^{-247}` for all sufficiently large `n`. -/
lemma eventually_continuityCost_le (C lq : ℝ) (hC : 0 ≤ C) (hlq : 0 ≤ lq) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, t ≤ (n : ℝ) ^ (-500 : ℝ) →
      C * √t * (1 + C * (n : ℝ) ^ 2 * lq) ≤ (n : ℝ) ^ (-247 : ℝ) :=
  eventually_atTop.2 ⟨_, fun _ => continuityCost_le_of_continuityCostThreshold_le C lq hC hlq⟩

/-- The continuity cost of Lemma 2.1 remains at most `n^{-247}` when the trace-distance
bound has a fixed nonnegative coefficient `A`, for every
`n ≥ continuityCostThreshold (C √(1 + A)) lq`. The threshold is chosen before `t`.
Source: `08-scanner.tex`, lines 400–403, where the distance is `O(n^{-500})`. -/
lemma continuityCost_le_of_fixed_coefficient_of_threshold_le (A C lq : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hlq : 0 ≤ lq) {n : ℕ}
    (hthr : continuityCostThreshold (C * √(1 + A)) lq ≤ n) :
    ∀ t : ℝ, t ≤ A * (n : ℝ) ^ (-500 : ℝ) →
      C * √t * (1 + C * (n : ℝ) ^ 2 * lq) ≤ (n : ℝ) ^ (-247 : ℝ) := by
  intro t ht
  have hn := continuityCost_le_of_continuityCostThreshold_le (C * √(1 + A)) lq
    (mul_nonneg hC (Real.sqrt_nonneg _)) hlq hthr
  have hB : 0 < 1 + A := by positivity
  have hsB : 1 ≤ √(1 + A) := Real.one_le_sqrt.mpr (le_add_of_nonneg_right hA)
  have ht' : t / (1 + A) ≤ (n : ℝ) ^ (-500 : ℝ) :=
    (div_le_iff₀ hB).2 (by nlinarith only [Real.rpow_nonneg (Nat.cast_nonneg n) (-500 : ℝ), ht])
  have hsqrt : √t = √(1 + A) * √(t / (1 + A)) := by
    rw [← Real.sqrt_mul hB.le, mul_div_cancel₀ t hB.ne']
  have hC' : C ≤ C * √(1 + A) := le_mul_of_one_le_right hC hsB
  calc
    C * √t * (1 + C * (n : ℝ) ^ 2 * lq)
        = C * √(1 + A) * √(t / (1 + A)) * (1 + C * (n : ℝ) ^ 2 * lq) := by
          rw [hsqrt, ← mul_assoc]
    _ ≤ C * √(1 + A) * √(t / (1 + A)) *
        (1 + C * √(1 + A) * (n : ℝ) ^ 2 * lq) := by gcongr
    _ ≤ (n : ℝ) ^ (-247 : ℝ) := hn _ ht'

/-- The continuity cost of Lemma 2.1 remains at most `n^{-247}` when the trace-distance
bound has any fixed nonnegative coefficient. The threshold is chosen before `t`.
Source: `08-scanner.tex`, lines 400–403, where the distance is `O(n^{-500})`. -/
lemma eventually_continuityCost_le_of_fixed_coefficient (A C lq : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hlq : 0 ≤ lq) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, t ≤ A * (n : ℝ) ^ (-500 : ℝ) →
      C * √t * (1 + C * (n : ℝ) ^ 2 * lq) ≤ (n : ℝ) ^ (-247 : ℝ) :=
  eventually_atTop.2
    ⟨_, fun _ => continuityCost_le_of_fixed_coefficient_of_threshold_le A C lq hA hC hlq⟩

/-- The explicit threshold `continuityCostThreshold (max 4 C_vol √(1 + √(2 / g))) (log q)`
beyond which the quantitative truncation `t ≤ √(2 min(n^{-1000}, g/4) / g)` costs at most
`n^{-247}` in the entropy of every region of at most `C_vol n²` sites (`08-scanner.tex`,
lines 399–404, and Lemma 2.1). -/
noncomputable def truncationEntropyThreshold (q : ℕ) (g Cvol : ℝ) : ℕ :=
  continuityCostThreshold (max 4 Cvol * √(1 + √(2 / g))) (Real.log q)

end TNLean.PEPS.AreaLaw.Scan

open ManyBody (abs_regionEntropy_sub_le_sqrt_traceDistance_card)

section TargetEntropyTransfer

open Filter

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan

/-- The same actual trace-distance estimate controls the target entropy, uniformly over all
regions of the supplied quadratic volume bound, at every `n` from the explicit threshold
`truncationEntropyThreshold q g Cvol` on. Source: `08-scanner.tex`, lines 399–404. -/
theorem abs_regionEntropy_sub_le_of_truncationEntropyThreshold_le
    (q : ℕ) (hq : 1 ≤ q) (g Cvol : ℝ) (hg : 0 < g) {n : ℕ}
    (hthr : truncationEntropyThreshold q g Cvol ≤ n) :
    ∀ (Λ : Finset (ℤ × ℤ)) (Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
    ‖Ω‖ = 1 → ‖Ωt‖ = 1 → ∀ X : Finset ↥Λ,
    (X.card : ℝ) ≤ Cvol * (n : ℝ) ^ 2 →
    Matrix.traceDistance (Matrix.vecMulVec Ωt (star Ωt))
        (Matrix.vecMulVec Ω (star Ω)) ≤
      Real.sqrt (2 * min ((n : ℝ) ^ (-1000 : ℝ)) (g / 4) / g) →
    |ManyBody.regionEntropy Ωt X - ManyBody.regionEntropy Ω X| ≤
      (n : ℝ) ^ (-247 : ℝ) := by
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hcost := continuityCost_le_of_fixed_coefficient_of_threshold_le
    (Real.sqrt (2 / g)) (max 4 Cvol) (Real.log q)
    (Real.sqrt_nonneg _) (le_trans (by norm_num) (le_max_left _ _)) hlq hthr
  intro Λ Ω Ωt hΩ hΩt X hcard hdist
  set t := Matrix.traceDistance (Matrix.vecMulVec Ωt (star Ωt))
    (Matrix.vecMulVec Ω (star Ω)) with ht
  have hhalf : Real.sqrt ((n : ℝ) ^ (-1000 : ℝ)) = (n : ℝ) ^ (-500 : ℝ) := by
    have h1 : (n : ℝ) ^ (-1000 : ℝ) = ((n : ℝ) ^ (-500 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (-500 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      norm_num
    rw [h1, Real.sqrt_sq (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  have htbound : t ≤ Real.sqrt (2 / g) * (n : ℝ) ^ (-500 : ℝ) := by
    refine hdist.trans ?_
    have hmin : min ((n : ℝ) ^ (-1000 : ℝ)) (g / 4) ≤ (n : ℝ) ^ (-1000 : ℝ) := min_le_left _ _
    have h2g : (0 : ℝ) ≤ 2 / g := div_nonneg (by norm_num) hg.le
    have hle : 2 * min ((n : ℝ) ^ (-1000 : ℝ)) (g / 4) / g ≤ 2 * (n : ℝ) ^ (-1000 : ℝ) / g := by
      rw [show 2 * min ((n : ℝ) ^ (-1000 : ℝ)) (g / 4) / g
            = (2 / g) * min ((n : ℝ) ^ (-1000 : ℝ)) (g / 4) by ring,
        show 2 * (n : ℝ) ^ (-1000 : ℝ) / g = (2 / g) * (n : ℝ) ^ (-1000 : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left hmin h2g
    calc Real.sqrt (2 * min ((n : ℝ) ^ (-1000 : ℝ)) (g / 4) / g)
        ≤ Real.sqrt (2 * (n : ℝ) ^ (-1000 : ℝ) / g) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (2 / g) * (n : ℝ) ^ (-500 : ℝ) := by
          rw [show 2 * (n : ℝ) ^ (-1000 : ℝ) / g = (2 / g) * (n : ℝ) ^ (-1000 : ℝ) by ring,
            Real.sqrt_mul h2g, hhalf]
  have hcard' : (X.card : ℝ) ≤ (max 4 Cvol) * (n : ℝ) ^ 2 :=
    hcard.trans (mul_le_mul_of_nonneg_right (le_max_right 4 Cvol) (sq_nonneg _))
  have hcont := abs_regionEntropy_sub_le_sqrt_traceDistance_card Λ q Ωt Ω hΩt hΩ X
  refine hcont.trans ?_
  calc
    4 * Real.sqrt t * (1 + (X.card : ℝ) * Real.log q) ≤
        (max 4 Cvol) * Real.sqrt t *
          (1 + (max 4 Cvol) * (n : ℝ) ^ 2 * Real.log q) := by
      gcongr
      exact le_max_left 4 Cvol
    _ ≤ (n : ℝ) ^ (-247 : ℝ) := hcost t htbound

/-- The same actual trace-distance estimate controls the target entropy,
uniformly over all regions of the supplied quadratic volume bound.
Source: `08-scanner.tex`, lines 399–404. -/
theorem eventually_abs_regionEntropy_sub_le_of_truncation
    (q : ℕ) (hq : 1 ≤ q) (g Cvol : ℝ) (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (Λ : Finset (ℤ × ℤ)) (Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
      ‖Ω‖ = 1 → ‖Ωt‖ = 1 → ∀ X : Finset ↥Λ,
      (X.card : ℝ) ≤ Cvol * (n : ℝ) ^ 2 →
      Matrix.traceDistance (Matrix.vecMulVec Ωt (star Ωt))
          (Matrix.vecMulVec Ω (star Ω)) ≤
        Real.sqrt (2 * min ((n : ℝ) ^ (-1000 : ℝ)) (g / 4) / g) →
      |ManyBody.regionEntropy Ωt X - ManyBody.regionEntropy Ω X| ≤
        (n : ℝ) ^ (-247 : ℝ) :=
  eventually_atTop.2
    ⟨_, fun _ => abs_regionEntropy_sub_le_of_truncationEntropyThreshold_le q hq g Cvol hg⟩

end TNLean.PEPS.AreaLaw.Scan

end

end TargetEntropyTransfer
