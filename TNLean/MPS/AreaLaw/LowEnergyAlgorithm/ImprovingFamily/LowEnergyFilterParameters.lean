/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Parameter.PolynomialFilterParameters

/-!
# Interior low-energy filter parameters

At fixed low-density bandwidth, one scalar choice controls the actual
physical truncation threshold and polynomial family. The exact logarithmic
bound retains the capped width `g = min w 1`. These estimates support ALVV,
arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041.

## An explicit low-energy count at the source scale

The cap on the effective spectral width is absorbed into a constant
controlled by the fixed density bandwidth. The resulting count retains
its logarithmic correction and does not identify the capped width with
the uncapped one. These are scalar estimates supporting ALVV,
arXiv:1602.08828v2, Theorem `t:aisgapless`, lines 1027–1041.
-/

section

namespace Real

/-- The prescribed physical threshold is bounded uniformly over smaller
bandwidths. Auxiliary to ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`,
lines 1027–1041. The comparison error is fixed at `1/400`. -/
theorem low_energy_threshold_le
    (etaLD eta w : ℝ) (hLD : 0 < etaLD) (heta : 0 ≤ eta)
    (hetaup : eta ≤ etaLD) (hw : 0 < w) :
    let g := min w 1
    let C := 288 * exp (11 / 8)
    let T := 21 + etaLD + 8 * log (800 * C * (6 + etaLD))
    21 + eta + 8 * log (C / min 1 ((1 / 400 : ℝ) * w ^ 2 / (2 * (6 + eta)))) ≤
      T + 16 * log (1 / g) := by
  intro g C T
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hgw : g ≤ w := min_le_left _ _
  have hC : 0 < C := by positivity
  let z := g ^ 2 / (800 * (6 + etaLD))
  have hz : 0 < z := by dsimp only [z]; positivity
  have hz1 : z ≤ 1 := by
    dsimp only [z]
    apply (div_le_iff₀ (by positivity : 0 < 800 * (6 + etaLD))).mpr
    nlinarith only [sq_nonneg (1 - g), mul_nonneg hg.le (sub_nonneg.mpr hg1), hLD]
  have hzw : z ≤ (1 / 400 : ℝ) * w ^ 2 / (2 * (6 + eta)) := by
    calc
      z ≤ w ^ 2 / (800 * (6 + etaLD)) := by dsimp only [z]; gcongr
      _ ≤ w ^ 2 / (800 * (6 + eta)) := by gcongr
      _ = (1 / 400 : ℝ) * w ^ 2 / (2 * (6 + eta)) := by
        field_simp
        ring
  have hzmin := le_min hz1 hzw
  have hmin : 0 < min 1 ((1 / 400 : ℝ) * w ^ 2 / (2 * (6 + eta))) :=
    hz.trans_le hzmin
  have hlog := log_le_log (div_pos hC hmin)
    (div_le_div_of_nonneg_left hC.le hz hzmin)
  calc
    _ ≤ 21 + etaLD + 8 * log (C / z) := by linarith only [hetaup, hlog]
    _ = T + 16 * log (1 / g) := by
      have heq : C / z = (800 * C * (6 + etaLD)) * (1 / g) ^ 2 := by
        dsimp only [z]
        field_simp
      rw [heq, log_mul (by positivity : 800 * C * (6 + etaLD) ≠ 0)
        (pow_ne_zero 2 (one_div_ne_zero hg.ne')), log_pow]
      dsimp only [T]
      ring

/-- At comparison error `1/400`, a filter parameter below `10⁻⁵` keeps the
composed original-window viability error strictly below `1/100` whenever
`delta ≤ 1/4`. Auxiliary to ALVV, arXiv:1602.08828v2, Theorem `t:aisgapless`,
lines 1027–1041, and Lemma `l:close`, lines 484–489. -/
theorem low_energy_original_window_error_lt
    {Delta delta : ℝ} (hDelta : Delta < 1 / 100000) (hdelta : delta ≤ 1 / 4) :
    2 * (Delta / (1 - 2 * (delta + (1 / 400 : ℝ))) ^ 2 + (1 / 400 : ℝ)) < 1 / 100 := by
  have hbase : (99 / 200 : ℝ) ≤ 1 - 2 * (delta + 1 / 400) := by linarith only [hdelta]
  have hsq : (99 / 200 : ℝ) ^ 2 ≤ (1 - 2 * (delta + 1 / 400)) ^ 2 := by
    nlinarith only [hbase]
  have hpos : 0 < (1 - 2 * (delta + (1 / 400 : ℝ))) ^ 2 := by nlinarith only [hsq]
  have hdiv : Delta / (1 - 2 * (delta + (1 / 400 : ℝ))) ^ 2 < 1 / 400 := by
    rw [div_lt_iff₀ hpos]
    linarith only [hDelta, hsq]
  linarith only [hdiv]

/-- At fixed density bandwidth, one constant controls the square-degree
filter above any prescribed scalar threshold, and the larger count needed
after adding at most two window lengths
to the target region. The strict width margin gives the strict tradeoff
at exponent `22*ell`. ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1027–1041. -/
theorem exists_low_energy_joint_scalar_parameters_above (etaLD M : ℝ) (hLD : 0 < etaLD) :
    let T := 21 + etaLD + 8 * log (800 * (288 * exp (11 / 8)) * (6 + etaLD))
    let CH := (3 * T + 52) / 2
    ∃ A : ℝ, 1 ≤ A ∧ 21 ≤ A ∧ M ≤ A ∧
      (∀ (q : ℕ) (g : ℝ), 2 ≤ q → 0 < g → g ≤ 1 →
        let u := 1 + log (q : ℝ) + log (1 / g)
        let ell : ℕ := ⌈A * u ^ 2 / g⌉₊
        let D := (q * ell ^ 2) ^ (22 * ell)
        21 ≤ ell ∧ log (D : ℝ) ≤
          22 * (A + 1) * (6 + 2 * log (A + 1)) / g * u ^ 3) ∧
      ∀ (q : ℕ) (eta w E0 t : ℝ), 2 ≤ q → 0 < w → 3 * w < eta → eta ≤ etaLD →
      t = 21 + eta + 8 * log ((288 * exp (11 / 8)) /
        min 1 ((1 / 400 : ℝ) * w ^ 2 / (2 * (6 + eta)))) →
      19 + eta ≤ t → 0 ≤ E0 → E0 ≤ 4 →
      let g := min w 1
      let u := 1 + log (q : ℝ) + log (1 / g)
      let ell : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D := (q * ell ^ 2) ^ (22 * ell)
      let R := 3 * t + 4 * (ell : ℝ) - (E0 + eta - 2 * w)
      let Delta := (2 * exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * sqrt (w / R))) ^ 2
      21 ≤ ell ∧ 0 < R ∧ R ≤ 2 * CH * (ell : ℝ) ∧ 0 < Delta ∧
      log (D : ℝ) ≤ 22 * (A + 1) * (6 + 2 * log (A + 1)) / g * u ^ 3 ∧
      (D : ℝ) ^ 12 * Delta < 1 / 100000 := by
  intro T CH
  have hT : 0 < T := by
    have hC : 1 ≤ 288 * exp (11 / 8) := by
      have he := one_le_exp_iff.mpr (show (0 : ℝ) ≤ 11 / 8 by norm_num)
      linarith only [he]
    have hlog : 0 ≤ log (800 * (288 * exp (11 / 8)) * (6 + etaLD)) :=
      log_nonneg (by nlinarith only [hC, hLD])
    dsimp only [T]
    linarith only [hLD, hlog]
  obtain ⟨A, hA, hA21, hAM, _hAlog, hall⟩ :=
    exists_dg_scalar_parameters CH M (by dsimp only [CH]; positivity)
  refine ⟨A, hA, hA21, hAM, ?_, ?_⟩
  · intro q g hq hg hg1 u ell D
    obtain ⟨_hlower, _hupper, hscale, _hcount, hlogD, _htrade, _htail⟩ :=
      hall q g hq hg hg1
    have hell : (21 : ℝ) ≤ (ell : ℝ) := hA21.trans hscale
    exact ⟨by exact_mod_cast hell, hlogD⟩
  intro q eta w E0 t hq hw hbuffer heta ht hcut hE0 hE04 g u ell D R Delta
  have hg : 0 < g := lt_min hw zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  have hgw : g ≤ w := min_le_left _ _
  obtain ⟨hellLower, _hellUpper, hellA, _hcount, hlogD, htrade, _htail⟩ :=
    hall q g hq hg hg1
  have hellR : (21 : ℝ) ≤ (ell : ℝ) := hA21.trans hellA
  have hell : 21 ≤ ell := by exact_mod_cast hellR
  have hb : 0 ≤ log (1 / g) := log_nonneg ((one_le_div hg).mpr hg1)
  have hlogq : 0 ≤ log (q : ℝ) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hu : 1 + log (1 / g) ≤ u := by dsimp only [u]; linarith only [hlogq]
  have hellb : log (1 / g) ≤ (ell : ℝ) := by
    calc
      log (1 / g) ≤ u ^ 2 := by nlinarith only [hu, hb, sq_nonneg (u - 1)]
      _ ≤ A * u ^ 2 / g := (le_div_iff₀ hg).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_right (hg1.trans hA) (sq_nonneg u)])
      _ ≤ (ell : ℝ) := hellLower
  have hR : 0 < R := by
    dsimp only [R]
    linarith only [hcut, hw, hbuffer, hE04, hellR]
  have htup : t ≤ T + 16 * log (1 / g) := by
    rw [ht]
    exact low_energy_threshold_le etaLD eta w hLD
      (by linarith only [hw, hbuffer]) heta hw
  have hRup : R ≤ 2 * CH * (ell : ℝ) := by
    have hmul := mul_nonneg hT.le (show 0 ≤ (ell : ℝ) - 1 by linarith only [hellR])
    dsimp only [CH, R]
    nlinarith only [htup, hellb, hmul, hE0, hbuffer, hw]
  have hDelta : 0 < Delta := by dsimp only [Delta]; positivity
  have hbase : 0 < q * ell ^ 2 := by positivity
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast (show 0 < D from Nat.pow_pos hbase)
  refine ⟨hell, hR, hRup, hDelta, hlogD, ?_⟩
  have hDelEq : Delta = 4 * exp (-4 * (ell : ℝ) ^ 2 * sqrt (w / R)) := by
    dsimp only [Delta]
    rw [mul_pow, ← exp_nat_mul, Nat.cast_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    change 4 * exp (2 * (-2 * (ell : ℝ) ^ 2 * sqrt (w / R))) = _
    congr 1
    congr 1
    ring
  have hsqrt : sqrt ((4 * g / 5) / R) < sqrt (w / R) :=
    sqrt_lt_sqrt (by positivity)
      (div_lt_div_of_pos_right (by linarith only [hgw, hg]) hR)
  have hDelLt : Delta < 4 * exp (-(4 * (ell : ℝ) ^ 2 * sqrt ((4 * g / 5) / R))) := by
    rw [hDelEq]
    have hsquare : 0 < (ell : ℝ) ^ 2 := by positivity
    have hproduct := mul_lt_mul_of_pos_left hsqrt hsquare
    exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr
      (by nlinarith only [hproduct])) (by norm_num)
  calc
    (D : ℝ) ^ 12 * Delta < (D : ℝ) ^ 12 *
        (4 * exp (-(4 * (ell : ℝ) ^ 2 * sqrt ((4 * g / 5) / R)))) :=
      mul_lt_mul_of_pos_left hDelLt (pow_pos hDpos 12)
    _ ≤ 1 / 100000 := htrade R hR hRup

/-- The joint low-energy scale with no additional lower threshold.
This is the native count used in ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1027–1041. -/
theorem exists_low_energy_joint_scalar_parameters (etaLD : ℝ) (hLD : 0 < etaLD) :
    let T := 21 + etaLD + 8 * log (800 * (288 * exp (11 / 8)) * (6 + etaLD))
    let CH := (3 * T + 52) / 2
    ∃ A : ℝ, 1 ≤ A ∧ 21 ≤ A ∧
      (∀ (q : ℕ) (g : ℝ), 2 ≤ q → 0 < g → g ≤ 1 →
        let u := 1 + log (q : ℝ) + log (1 / g)
        let ell : ℕ := ⌈A * u ^ 2 / g⌉₊
        let D := (q * ell ^ 2) ^ (22 * ell)
        21 ≤ ell ∧ log (D : ℝ) ≤
          22 * (A + 1) * (6 + 2 * log (A + 1)) / g * u ^ 3) ∧
      ∀ (q : ℕ) (eta w E0 t : ℝ), 2 ≤ q → 0 < w → 3 * w < eta → eta ≤ etaLD →
      t = 21 + eta + 8 * log ((288 * exp (11 / 8)) /
        min 1 ((1 / 400 : ℝ) * w ^ 2 / (2 * (6 + eta)))) →
      19 + eta ≤ t → 0 ≤ E0 → E0 ≤ 4 →
      let g := min w 1
      let u := 1 + log (q : ℝ) + log (1 / g)
      let ell : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D := (q * ell ^ 2) ^ (22 * ell)
      let R := 3 * t + 4 * (ell : ℝ) - (E0 + eta - 2 * w)
      let Delta := (2 * exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * sqrt (w / R))) ^ 2
      21 ≤ ell ∧ 0 < R ∧ R ≤ 2 * CH * (ell : ℝ) ∧ 0 < Delta ∧
      log (D : ℝ) ≤ 22 * (A + 1) * (6 + 2 * log (A + 1)) / g * u ^ 3 ∧
      (D : ℝ) ^ 12 * Delta < 1 / 100000 := by
  intro T CH
  obtain ⟨A, hA, hA21, _hAM, hcount, hscalar⟩ :=
    exists_low_energy_joint_scalar_parameters_above etaLD 0 hLD
  exact ⟨A, hA, hA21, hcount, hscalar⟩

/-- At fixed density bandwidth, one constant controls the square-degree
filter for every smaller physical bandwidth. The prescribed threshold and
its physical lower bound precede this scalar estimate. The exact count
retains the capped width. ALVV, arXiv:1602.08828v2, Theorem
`t:aisgapless`, lines 1027–1041. -/
theorem exists_low_energy_scalar_parameters (etaLD : ℝ) (hLD : 0 < etaLD) :
    let T := 21 + etaLD + 8 * log (800 * (288 * exp (11 / 8)) * (6 + etaLD))
    let CH := (3 * T + 52) / 2
    ∃ A : ℝ, 1 ≤ A ∧ 21 ≤ A ∧
      ∀ (q : ℕ) (eta w E0 t : ℝ), 2 ≤ q → 0 < w → 3 * w < eta → eta ≤ etaLD →
      t = 21 + eta + 8 * log ((288 * exp (11 / 8)) /
        min 1 ((1 / 400 : ℝ) * w ^ 2 / (2 * (6 + eta)))) →
      19 + eta ≤ t → 0 ≤ E0 → E0 ≤ 4 →
      let g := min w 1
      let u := 1 + log (q : ℝ) + log (1 / g)
      let ell : ℕ := ⌈A * u ^ 2 / g⌉₊
      let D := (q * ell ^ 2) ^ (18 * ell + 2 * (ell ^ 2 / ell))
      let R := 3 * t + 4 * (ell : ℝ) - (E0 + eta - 2 * w)
      let Delta := (2 * exp (-2 * ((ell ^ 2 : ℕ) : ℝ) * sqrt (w / R))) ^ 2
      21 ≤ ell ∧ 0 < R ∧ R ≤ 2 * CH * (ell : ℝ) ∧ 0 < Delta ∧
      log (D : ℝ) ≤ 22 * (A + 1) * (6 + 2 * log (A + 1)) / g * u ^ 3 ∧
      (D : ℝ) ^ 12 * Delta < 1 / 100000 := by
  intro T CH
  obtain ⟨A, hA, hA21, _hcount, hall⟩ := exists_low_energy_joint_scalar_parameters etaLD hLD
  refine ⟨A, hA, hA21, ?_⟩
  intro q eta w E0 t hq hw hbuffer heta ht hcut hE0 hE04 g u ell D R Delta
  obtain ⟨hell, hR, hRup, hDelta, hlogD, htrade⟩ :=
    hall q eta w E0 t hq hw hbuffer heta ht hcut hE0 hE04
  change 21 ≤ ell at hell
  let Daux := (q * ell ^ 2) ^ (22 * ell)
  have hdiv : ell ^ 2 / ell = ell := by
    rw [pow_two, Nat.mul_div_cancel ell (by omega : 0 < ell)]
  have hbase : 1 ≤ q * ell ^ 2 := by
    have hsq : 1 ≤ ell ^ 2 := one_le_pow₀ (show 1 ≤ ell by omega)
    nlinarith only [Nat.mul_le_mul_left q hsq, hq]
  have hDle : D ≤ Daux := by
    dsimp only [D, Daux]
    rw [hdiv]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast (show 0 < D from Nat.pow_pos (by omega : 0 < q * ell ^ 2))
  have hDcastle : (D : ℝ) ≤ (Daux : ℝ) := by exact_mod_cast hDle
  refine ⟨hell, hR, hRup, hDelta,
    (log_le_log hDpos hDcastle).trans hlogD, ?_⟩
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hDpos.le hDcastle 12) hDelta.le).trans_lt htrade

end Real

end

section

namespace Real

/-- The source bandwidth condition controls the inverse capped width and
identifies its logarithm exactly. Auxiliary to ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, line 1027. -/
theorem low_energy_cap_bound (etaLD w : ℝ) (hw : 0 < w)
    (hband : 6 * w ≤ etaLD) :
    1 / min w 1 ≤ max 1 (etaLD / 6) / w ∧
      log (1 / min w 1) = max (log (1 / w)) 0 := by
  by_cases hw1 : w ≤ 1
  · rw [min_eq_left hw1]
    refine ⟨div_le_div_of_nonneg_right (le_max_left _ _) hw.le, ?_⟩
    exact (max_eq_left (log_nonneg ((one_le_div hw).mpr hw1))).symm
  · rw [min_eq_right (le_of_not_ge hw1)]
    have hlog : log (1 / w) ≤ 0 :=
      log_nonpos (by positivity) ((div_le_one hw).mpr (le_of_not_ge hw1))
    refine ⟨?_, by simp only [div_one, log_one, max_eq_right hlog]⟩
    simpa only [div_one] using (one_le_div hw).mpr
      ((show w ≤ etaLD / 6 by linarith only [hband]).trans (le_max_right _ _))

/-- The capped logarithmic count gives an explicit bound in `log L / mu`.
Its bandwidth-dependent constant is visible, and the logarithmic correction
is retained. The count is an input to this scalar auxiliary and is constructed
in the physical family theorem. ALVV, arXiv:1602.08828v2,
Theorem `t:aisgapless`, lines 1027–1041. -/
theorem low_energy_count_le_source_scale (L q : ℕ) (mu etaLD K D : ℝ)
    (hL : 2 ≤ L) (hq : 1 ≤ q) (hmu : 0 < mu) (hK : 0 ≤ K)
    (hband : 6 * (mu / (3 * log (L : ℝ))) ≤ etaLD)
    (hcount : let g := min (mu / (3 * log (L : ℝ))) 1
      log D ≤ K / g * (1 + log (q : ℝ) + log (1 / g)) ^ 3) :
    log D ≤ 3 * K * max 1 (etaLD / 6) * (log (L : ℝ) / mu) *
      (1 + log (q : ℝ) + max (log (3 * log (L : ℝ) / mu)) 0) ^ 3 := by
  have hlogL : 0 < log (L : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < L by omega))
  let w := mu / (3 * log (L : ℝ))
  have hw : 0 < w := by dsimp only [w]; positivity
  obtain ⟨hinv, hlog⟩ := low_energy_cap_bound etaLD w hw hband
  have hwInv : 1 / w = 3 * log (L : ℝ) / mu := by
    dsimp only [w]
    field_simp
  have hu : 0 ≤ 1 + log (q : ℝ) + log (1 / min w 1) := by
    have hqlog : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast hq)
    have hglog : 0 ≤ log (1 / min w 1) :=
      log_nonneg ((one_le_div (lt_min hw zero_lt_one)).mpr (min_le_right _ _))
    linarith only [hqlog, hglog]
  change log D ≤ K / min w 1 * (1 + log (q : ℝ) + log (1 / min w 1)) ^ 3 at hcount
  calc
    log D ≤ K * (1 / min w 1) * (1 + log (q : ℝ) + log (1 / min w 1)) ^ 3 := by
      simpa only [div_eq_mul_inv, one_mul] using hcount
    _ ≤ K * (max 1 (etaLD / 6) / w) *
        (1 + log (q : ℝ) + log (1 / min w 1)) ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hK)
        (pow_nonneg hu 3)
    _ = _ := by
      rw [hlog, hwInv]
      simp only [div_eq_mul_inv, one_mul] at hwInv ⊢
      rw [hwInv]
      ring

end Real

end
