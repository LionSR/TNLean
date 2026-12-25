/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Collar.Scales.SourceDensityScale
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.SourceRoughBudgetPower

/-!
# The stronger density power on the interval of width `n^(-ν)`

The interval of charge parameters has width `n^(-ν)`, while the selected density is bounded
by `n^(-8ν)`, whose eighth root is `n^(-ν)`, as the selected-energy estimate requires. All
coefficients precede the size threshold; the replica remainder is absorbed afterwards.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 457–490 and 839–911, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace TNLean.PEPS.AreaLaw.Scan

/-- Exact density exponent margins at rate `8*nu`, with the interval
exponent still equal to `nu`. -/
theorem final_eightNuDensity_margins :
    -(8 * (Exponents.scannerNu : ℝ)) -
        ((Exponents.boxError : ℝ) - (Exponents.scannerMu : ℝ) +
          (Exponents.scannerNu : ℝ)) = (120499 / 500000 : ℝ) ∧
    -(8 * (Exponents.scannerNu : ℝ)) -
        (((Exponents.scannerOmega : ℝ) -
          (1 - (Exponents.scannerEll : ℝ) - (Exponents.scannerMu : ℝ))) / 4 +
            (Exponents.scannerNu : ℝ)) = (35697 / 200000 : ℝ) := by
  norm_num [Exponents.scannerNu, Exponents.boxError, Exponents.scannerMu,
    Exponents.scannerOmega, Exponents.scannerEll]

/-- The explicit threshold of the final selected-density bound `n^(-8ν)`: the final
principal-density threshold at rate `8ν` for the coefficient
`2 · 2 (C₁ + 1) (6 C_e + 13 + 6 log q + 2 C_t)` (`08-scanner.tex`, lines 457–490 and
839–865). -/
noncomputable def finalSelectedDensityThreshold (q : ℕ) (Ce C₁ Ct Cl : ℝ) : ℕ :=
  finalPrincipalDensityThreshold (2 * (2 * (C₁ + 1) * (6 * Ce + 13 + 6 * Real.log q + 2 * Ct)))
    Cl (8 * Exponents.scannerNu)

/-- The budget of the selected density is at most `n^(-8ν)` at every `n` from the explicit
threshold `finalSelectedDensityThreshold q Ce C₁ Ct Cl` on, for all replica counts beyond one
that may depend on the physical data. Source: `08-scanner.tex`, lines 457–490 and 839–865. -/
theorem final_selectedDensity_le_eightNu_of_finalSelectedDensityThreshold_le
    {q : ℕ} (hq : 1 ≤ q) (Ce C₁ Ct Cl : ℝ)
    (hCe : 0 ≤ Ce) (hC : 0 < C₁) (hCt : 0 ≤ Ct) {n : ℕ}
    (hthr : finalSelectedDensityThreshold q Ce C₁ Ct Cl ≤ n) :
    let L := ⌊(n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
    let m := ⌊(n : ℝ) ^ (Exponents.scannerMu : ℝ)⌋₊
    let K := L / (8 * m)
    let D := ⌈(n : ℝ) ^ (Exponents.scannerKappa : ℝ)⌉₊
    let e := (Exponents.boxError : ℝ)
    ∀ W : ℝ, 1 ≤ W → W ≤ (n : ℝ) ^ (Exponents.scannerOmega : ℝ) →
    let a := W / (K : ℝ)
    let ε := (n : ℝ) ^ (-(Exponents.scannerNu : ℝ))
    ∀ St logd z Bsh G : ℝ, 0 < z → 1 - (n : ℝ) ^ (-100 : ℝ) ≤ z →
      St ≤ Ce * (n : ℝ) ^ (1 + e) + (n : ℝ) ^ (-247 : ℝ) →
      |logd - St| ≤ (n : ℝ) ^ (3 / 5 : ℝ) - Real.log z →
      Bsh ≤ Ce * ((n : ℝ) * (L : ℝ) ^ e + n) + (n : ℝ) ^ (-247 : ℝ) →
      G ≤ Ct * Real.log (n : ℝ) ^ Cl →
      let Brough := 2 * logd - Real.log z + W *
        (Bsh / z + (1 + 3 * (n : ℝ) * D * Real.log q))
      ∀ R : ℕ → ℝ, Tendsto R atTop (𝓝 0) →
        ∀ᶠ k : ℕ in atTop, (2 * (C₁ + 1) / (W * ((n * m : ℕ) : ℝ) * ε)) *
          (Brough + ((2 * n * m : ℕ) : ℝ) * G * W * a ^ (1 / 4 : ℝ) + R k) ≤
            (n : ℝ) ^ (-(8 * (Exponents.scannerNu : ℝ))) := by
  let Cr := 6 * Ce + 13 + 6 * Real.log q
  let C := 2 * (C₁ + 1) * (Cr + 2 * Ct)
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hCr : 0 ≤ Cr := by dsimp only [Cr]; positivity
  have hC0 : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨hK, hprincipalN⟩ :=
    final_principalDensity_le_rpow_of_finalPrincipalDensityThreshold_le (C := 2 * C) (Cl := Cl)
      (by positivity) (by linarith [final_eightNuDensity_margins.1])
      (by linarith [final_eightNuDensity_margins.2]) hthr
  have hn2 : 2 ≤ n := (two_le_finalPrincipalDensityThreshold _ _ _).trans hthr
  intro L m K D e W hW hWupper a ε St logd z Bsh G hz hmass
    hSt hlogd hBsh hG Brough R hR
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hm : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    have hK0 : K = 0 := by simp only [K, hm0, Nat.mul_zero, Nat.div_zero]
    change 1 ≤ K at hK
    omega
  have hL : L ≤ n := by
    apply Nat.floor_le_of_le
    simpa using Real.rpow_le_rpow_of_exponent_le hn1
      (by norm_num [Exponents.scannerEll] :
        1 - (Exponents.scannerEll : ℝ) ≤ 1)
  have hD : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hκ1 : (1 : ℝ) ≤ (n : ℝ) ^ (Exponents.scannerKappa : ℝ) :=
    Real.one_le_rpow hn1 (by norm_num [Exponents.scannerKappa])
  have hDpower : (D : ℝ) ≤ 2 * (n : ℝ) ^ e := by
    have hceil : (D : ℝ) < (n : ℝ) ^ (Exponents.scannerKappa : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hκe : (n : ℝ) ^ (Exponents.scannerKappa : ℝ) ≤ (n : ℝ) ^ e :=
      Real.rpow_le_rpow_of_exponent_le hn1
        (by norm_num [e, Exponents.scannerKappa, Exponents.boxError])
    linarith
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hε : 0 < ε := Real.rpow_pos_of_pos hnpos _
  have hrough : Brough ≤ Cr * W * (n : ℝ) ^ (1 + e) :=
    roughBudget_le_source_power hn2 hq (by norm_num [e, Exponents.boxError])
      hCe hW hL hD hDpower hz hmass hSt hlogd hBsh
  let η := (n : ℝ) ^ (-(8 * (Exponents.scannerNu : ℝ)))
  have hη : 0 < η := Real.rpow_pos_of_pos hnpos _
  have hhalf : C * ((n : ℝ) ^ e / (m : ℝ) +
      a ^ (1 / 4 : ℝ) * Real.log (n : ℝ) ^ Cl) / ε ≤ η / 2 := by
    have hdouble := hprincipalN W hW hWupper
    change 2 * C * ((n : ℝ) ^ e / (m : ℝ) +
      a ^ (1 / 4 : ℝ) * Real.log (n : ℝ) ^ Cl) / ε ≤ η at hdouble
    have hdouble' : 2 * (C * ((n : ℝ) ^ e / (m : ℝ) +
        a ^ (1 / 4 : ℝ) * Real.log (n : ℝ) ^ Cl) / ε) ≤ η := by
      convert hdouble using 1; ring
    linarith only [hdouble']
  exact eventually_selectedDensity_budget_le (by omega) hm hWpos ha hε hC hCr hCt hrough hG
    hη hhalf hR

end TNLean.PEPS.AreaLaw.Scan
