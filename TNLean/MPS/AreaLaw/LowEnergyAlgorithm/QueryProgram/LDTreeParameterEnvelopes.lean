/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.ALVVQuery
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeBasisEnvelopes
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import QICLean.Analysis.Parameter.ViableNodeSamplingParameters

/-!
# Quasipolynomial soft-`Generate` and sampling parameter envelopes

This module builds on `LDTreeBasisEnvelopes` to establish simultaneous
uniform-in-`(L, μ)` quasipolynomial envelopes `exp(C * Λ³ * (log(Λ + 2))⁵)` (`Λ ≥ log(L + 2)`,
`Λ ≥ log(L + 2) / μ`) for the leaf dimension `q ^ width`,
soft-`Generate` family size `D`, MPO bond `Bop`, word-image MPO bond
`Bop ^ power`, node sample count `s`, and node dimension `count = D ^ power * s`:

- `softLDGenerate_leaf_width_le_count`: proves `q ^ (4 * ell) ≤ softLDGenerateCount q w etaLD`.
- `softLDGenerate_count_pow_s_le`: proves `D ^ (Nat.clog D s) * s ≤ D * s ^ 2` for `D, s ≥ 2`.
- `ldTree_softGenerate_and_sampling_le_quasipoly`: simultaneous `exp(C * Λ³ * (log(Λ + 2))⁵)`
  envelope for all six merge-tree cardinality and operator-bond parameters.

Source: ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient` (lines 1424–1437) and
Theorem 6.3 (`t:alg2`, lines 1869–1878).
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section SoftGenerateAndSamplingEnvelopes

/-- The short-leaf Hilbert space dimension `q ^ (4 * ell)` is bounded by the soft-`Generate`
family cardinality `softLDGenerateCount q w etaLD`. -/
theorem softLDGenerate_leaf_width_le_count {q : ℕ} {w etaLD : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hLD : 0 ≤ etaLD) :
    q ^ (4 * softLDTreeEll q w etaLD) ≤ softLDGenerateCount q w etaLD := by
  obtain ⟨hell100, hDc2, _, _, _, _, _, _⟩ := softLDTree_parameter_summary (L := 2) hq hw hLD
  set ell := softLDTreeEll q w etaLD
  have hk1 : 1 ≤ ell ^ 2 := Nat.one_le_pow 2 ell (by omega)
  have hq4 : q ^ (4 * ell) ≤ (4 * ell ^ 2 + 1) *
      (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell)) :=
    (Nat.pow_le_pow_right (by omega) (show 4 * ell ≤ 8 * ell by omega)).trans
      (precenter_count_ge_collar_factor q 4 (ell ^ 2) ell (by omega) hk1)
  set Dc := (4 * ell ^ 2 + 1) * (q * ell ^ 2) ^ (36 * ell + 4 * (ell ^ 2 / ell))
  have hDc1 : 1 ≤ Dc := by change 2 ≤ Dc at hDc2; omega
  have hsq : Dc ≤ Dc ^ 2 := by
    calc Dc = Dc * 1 := (mul_one Dc).symm
      _ ≤ Dc * Dc := Nat.mul_le_mul_left Dc hDc1
      _ = Dc ^ 2 := (sq Dc).symm
  exact hq4.trans hsq

/-- For any base `D ≥ 2` and sample count `s ≥ 2`, `D ^ (Nat.clog D s) * s ≤ D * s ^ 2`. -/
theorem softLDGenerate_count_pow_s_le {D s : ℕ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    D ^ Nat.clog D s * s ≤ D * s ^ 2 := by
  have hpos : 0 < Nat.clog D s := Nat.clog_pos (by omega : 1 < D) (by omega : 1 < s)
  have hlt : D ^ (Nat.clog D s - 1) < s :=
    (Nat.lt_clog_iff_pow_lt (by omega : 1 < D)).mp (Nat.sub_lt hpos Nat.zero_lt_one)
  have hDpow : D ^ Nat.clog D s ≤ D * s := by
    calc D ^ Nat.clog D s = D ^ (Nat.clog D s - 1 + 1) := by congr 1; omega
      _ = D ^ (Nat.clog D s - 1) * D := pow_succ _ _
      _ ≤ s * D := Nat.mul_le_mul_right D hlt.le
      _ = D * s := mul_comm _ _
  calc D ^ Nat.clog D s * s ≤ (D * s) * s := Nat.mul_le_mul_right s hDpow
    _ = D * s ^ 2 := by ring

/-- **Simultaneous quasipolynomial envelope for soft-`Generate` and sampling parameters.** Under
polynomial low density `rG ≤ C_r (L + 1)^{p_r}`, `β = 1 / L²`, and shrinking buffer
`μ / (12 log(L + 2)) ≤ w ≤ μ / (3 log L)`, a single constant `C > 0` independent of `(L, rG, μ, w)`
bounds, for every `Λ ≥ max (log(L + 2)) (log(L + 2) / μ)`,
`q ^ width`, `D`, `Bop`, `Bop ^ power`, `s`, and `count = D ^ power * s` by
`exp(C * Λ³ * (log(Λ + 2))⁵)`. ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`). -/
theorem ldTree_softGenerate_and_sampling_le_quasipoly {etaLD C_r : ℝ} {q p_r : ℕ}
    (hq : 2 ≤ q) (hLD : 0 < etaLD) (hCr : 1 ≤ C_r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L rG : ℕ) (μ w Λ : ℝ), 2 ≤ L → 0 < μ → μ ≤ etaLD →
        Real.log ((L : ℝ) + 2) ≤ Λ → Real.log ((L : ℝ) + 2) / μ ≤ Λ → 1 ≤ rG →
        (rG : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
        0 < w → μ / (12 * Real.log ((L : ℝ) + 2)) ≤ w → w ≤ μ / (3 * Real.log (L : ℝ)) →
        let Q := Λ ^ 3 * (Real.log (Λ + 2)) ^ 5
        let width := 4 * softLDTreeEll q w etaLD
        let D := softLDGenerateCount q w etaLD
        let Bop := softLDGenerateMPOBond L q w etaLD
        let s := Nat.ceil (4096 * (rG : ℝ) *
          (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
        let power := Nat.clog D s
        let count := D ^ power * s
        ((q ^ width : ℕ) : ℝ) ≤ Real.exp (C * Q) ∧
          (D : ℝ) ≤ Real.exp (C * Q) ∧
          (Bop : ℝ) ≤ Real.exp (C * Q) ∧
          ((Bop ^ power : ℕ) : ℝ) ≤ Real.exp (C * Q) ∧
          (s : ℝ) ≤ Real.exp (C * Q) ∧
          (count : ℝ) ≤ Real.exp (C * Q) := by
  obtain ⟨C_D, C_B, _, hCD, hCB, _, hasymp⟩ := softLDTree_shrinking_asymptotics etaLD hLD.le
  let P := Nat.ceil ((12 + 2 * Real.log C_r + 2 * (p_r : ℝ)) * (etaLD / 54) + 2)
  let cS : ℝ := Real.log (q : ℝ) + Real.log 13 + Real.log (etaLD + 3) + 21
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have hcS_pos : 0 < cS := by
    have h1 : 0 ≤ Real.log (13 : ℝ) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (etaLD + 3) := Real.log_nonneg (by linarith only [hLD])
    dsimp only [cS]; linarith only [hlogq_nn, h1, h2]
  let cD : ℝ := C_D * cS ^ 3
  let cBop : ℝ := C_B * Real.log (q : ℝ) * cS ^ 5
  let cR : ℝ := Real.log C_r + (p_r : ℝ)
  let cSs : ℝ := 12 + 2 * cR + cD
  let cCnt : ℝ := cD + 2 * cSs
  have hcCr_nn : 0 ≤ Real.log C_r := Real.log_nonneg hCr
  have hcD_nn : 0 ≤ cD := by positivity
  have hcBop_nn : 0 ≤ cBop := by positivity
  have hcR_nn : 0 ≤ cR := by positivity
  have hcSs_nn : 0 ≤ cSs := by positivity
  have hcCnt_nn : 0 ≤ cCnt := by positivity
  let C : ℝ := max (1 + max cBop ((P : ℝ) * cBop)) cCnt
  have hCpos : 0 < C := lt_of_lt_of_le
    (by linarith only [le_trans hcBop_nn (le_max_left cBop ((P : ℝ) * cBop))]) (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro L rG μ w Λ hL hμ hμLD hΛ hΛμ hrG1 hrG hw hw_lo hw_hi Q width D Bop s power count
  have hlog1 : 1 ≤ Real.log ((L : ℝ) + 2) := one_le_log_add_two hL
  have hΛ1 : 1 ≤ Λ := hlog1.trans hΛ
  have hLLL1 : 1 ≤ Real.log (Λ + 2) := one_le_log_add_two_of_one_le hΛ1
  have hLL_le_LL2 : Λ ≤ Λ ^ 2 := by nlinarith only [hΛ1]
  have hLL2_le_LL3 : Λ ^ 2 ≤ Λ ^ 3 := by nlinarith only [hΛ1, hLL_le_LL2]
  have hQ1 : 1 ≤ Q := by
    have h1 : 1 ≤ Λ ^ 3 := one_le_pow₀ hΛ1
    have h2 : 1 ≤ (Real.log (Λ + 2)) ^ 5 := one_le_pow₀ hLLL1
    dsimp only [Q]; nlinarith only [h1, h2]
  have hLL_le_Q : Λ ≤ Q := by
    have h1 : Λ ≤ Λ ^ 3 := hLL_le_LL2.trans hLL2_le_LL3
    have h2 : (1 : ℝ) ≤ (Real.log (Λ + 2)) ^ 5 := one_le_pow₀ hLLL1
    nlinarith only [h1, h2, hΛ1]
  obtain ⟨hlogD_as, _, _, hBop_as⟩ := hasymp L q μ w hL hq hμ hμLD hw hw_lo
  clear hasymp
  set S := fourthOrderLogScale q (min w 1) etaLD
  have hS_le : S ≤ cS * Real.log (Λ + 2) :=
    fourthOrderLogScale_le_mul_log_log hq hLD hw hΛ1 (le_trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [(div_le_iff₀ hμ).mp hΛμ]) hw_lo)
  have hS_nn : 0 ≤ S := by
    have := (softLDTree_scalar_calibration hq hw hLD.le).2.2.2.1; linarith only [this]
  have hlogD_le : Real.log (D : ℝ) ≤ cD * Q := by
    have hS3 : S ^ 3 ≤ (cS * Real.log (Λ + 2)) ^ 3 := pow_le_pow_left₀ hS_nn hS_le 3
    have hLLL35 : (Real.log (Λ + 2)) ^ 3 ≤ (Real.log (Λ + 2)) ^ 5 := by
      have hsq : (1 : ℝ) ≤ (Real.log (Λ + 2)) ^ 2 := one_le_pow₀ hLLL1
      calc (Real.log (Λ + 2)) ^ 3 = (Real.log (Λ + 2)) ^ 3 * 1 := (mul_one _).symm
        _ ≤ (Real.log (Λ + 2)) ^ 3 * (Real.log (Λ + 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (Real.log (Λ + 2)) ^ 5 := by ring
    calc Real.log (D : ℝ) ≤ C_D * (Real.log ((L : ℝ) + 2) / μ) * S ^ 3 := hlogD_as
      _ ≤ C_D * Λ * S ^ 3 := by gcongr
      _ ≤ C_D * Λ * (cS * Real.log (Λ + 2)) ^ 3 :=
          mul_le_mul_of_nonneg_left hS3 (by positivity)
      _ = cD * (Λ * (Real.log (Λ + 2)) ^ 3) := by dsimp only [cD]; ring
      _ ≤ cD * Q := mul_le_mul_of_nonneg_left
          (mul_le_mul (hLL_le_LL2.trans hLL2_le_LL3) hLLL35 (by positivity) (by positivity)) hcD_nn
  obtain ⟨_, _, hD2, _, _, _, _, _⟩ := softLDTree_parameter_summary (L := L) hq hw hLD.le
  change 2 ≤ D at hD2
  have hD_exp : (D : ℝ) ≤ Real.exp (cD * Q) :=
    (Real.log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < D))).mp hlogD_le
  have hBop_exp : (Bop : ℝ) ≤ Real.exp (cBop * Q) := by
    have hS5 : S ^ 5 ≤ (cS * Real.log (Λ + 2)) ^ 5 := pow_le_pow_left₀ hS_nn hS_le 5
    have hratio : (Real.log ((L : ℝ) + 2)) ^ 3 / μ ^ 2 ≤ Λ ^ 3 := by
      calc (Real.log ((L : ℝ) + 2)) ^ 3 / μ ^ 2
          = Real.log ((L : ℝ) + 2) * (Real.log ((L : ℝ) + 2) / μ) ^ 2 := by ring
        _ ≤ Λ * Λ ^ 2 := by gcongr
        _ = Λ ^ 3 := by ring
    have hbound : C_B * ((Real.log ((L : ℝ) + 2)) ^ 3 / μ ^ 2) * Real.log (q : ℝ) * S ^ 5 ≤
        cBop * Q := by
      calc C_B * ((Real.log ((L : ℝ) + 2)) ^ 3 / μ ^ 2) * Real.log (q : ℝ) * S ^ 5
          ≤ C_B * Λ ^ 3 * Real.log (q : ℝ) * S ^ 5 := by gcongr
        _ ≤ C_B * Λ ^ 3 * Real.log (q : ℝ) * (cS * Real.log (Λ + 2)) ^ 5 :=
            mul_le_mul_of_nonneg_left hS5 (by positivity)
        _ = cBop * Q := by dsimp only [cBop, Q]; ring
    exact hBop_as.trans (Real.exp_le_exp.mpr hbound)
  have hpower_le : power ≤ P :=
    clog_softLDGenerateCount_s_le hL hq hLD hLD hw
      (hw_hi.trans (div_le_div_of_nonneg_right hμLD
        (mul_nonneg zero_le_three (Real.log_natCast_nonneg L)))) hCr hrG1 hrG
  have hBop1 : 1 ≤ Bop := one_le_pow₀ (by omega)
  have hBopPow_exp : ((Bop ^ power : ℕ) : ℝ) ≤ Real.exp (((P : ℝ) * cBop) * Q) := by
    have h1 : ((Bop ^ power : ℕ) : ℝ) ≤ (Bop : ℝ) ^ P := by
      simpa only [Nat.cast_pow] using
        (Nat.cast_le (α := ℝ)).mpr (Nat.pow_le_pow_right hBop1 hpower_le)
    exact h1.trans (pow_le_exp_of_le_exp (Nat.cast_nonneg Bop) hBop_exp P)
  have hqw_exp : ((q ^ width : ℕ) : ℝ) ≤ Real.exp (cD * Q) :=
    ((Nat.cast_le (α := ℝ)).mpr (softLDGenerate_leaf_width_le_count hq hw hLD.le)).trans hD_exp
  have hs : s = Nat.ceil (4096 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2)))) := rfl
  have hcount : count = D ^ Nat.clog D s * s := rfl
  clear hBop_as hBop1 hpower_le hlogD_as hS_le hS_nn
  clear_value S count power s Bop D width Q cBop cD P
  have hrG_exp : (rG : ℝ) ≤ Real.exp (cR * Q) := by
    have h1 : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r :=
      hrG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith only []) p_r) (by linarith only [hCr]))
    have h2 : C_r * ((L : ℝ) + 2) ^ p_r = 
        Real.exp (Real.log C_r + (p_r : ℝ) * Real.log ((L : ℝ) + 2)) := by
      rw [Real.exp_add, Real.exp_log (by linarith only [hCr]), Real.exp_natCast_mul,
        Real.exp_log (by positivity)]
    rw [h2] at h1
    exact h1.trans (Real.exp_le_exp.mpr (by
      dsimp only [cR]
      nlinarith only [hcCr_nn, hΛ.trans hLL_le_Q, hQ1, Nat.cast_nonneg (α := ℝ) p_r]))
  have hbeta0 : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
  have hbeta1 : 1 / (L : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow 2 L (by omega)
  have hs_le_real : (s : ℝ) ≤ 4097 * (rG : ℝ) *
      (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))) :=
    hs ▸ (Real.viable_node_uniform_sampling_size hD2 hrG1 hbeta0 hbeta1).2.1
  have hlogrG_nn : 0 ≤ Real.log (rG : ℝ) := Real.log_nonneg (by exact_mod_cast hrG1)
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  have hlogB_nn : 0 ≤ Real.log (1 / (1 / (L : ℝ) ^ 2)) := Real.log_nonneg (by
    rw [one_div_one_div]; exact_mod_cast Nat.one_le_pow 2 L (by omega))
  have hs_exp : (s : ℝ) ≤ Real.exp (cSs * Q) := by
    have hApos : 0 < 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) +
        Real.log (1 / (1 / (L : ℝ) ^ 2)) := by linarith only [hlogrG_nn, hlogD_nn, hlogB_nn]
    have h4097 : (4097 : ℝ) ≤ Real.exp (9 * Q) := by
      have h := log_le_three_mul_of_le_pow_twenty 4097 3 (by norm_num) (by norm_num)
      norm_num at h
      exact ((Real.log_le_iff_le_exp (by norm_num)).mp h).trans
        (Real.exp_le_exp.mpr (by nlinarith only [hQ1]))
    have hlogrG : Real.log (rG : ℝ) ≤ cR * Q :=
      (Real.log_le_iff_le_exp (by exact_mod_cast (by omega : 0 < rG))).mpr hrG_exp
    have hlogB : Real.log (1 / (1 / (L : ℝ) ^ 2)) ≤ 2 * Q := by
      rw [one_div_one_div, Real.log_pow]
      have : Real.log (L : ℝ) ≤ Λ :=
        (Real.log_le_log (by positivity) (by linarith only [])).trans hΛ
      push_cast; linarith only [this, hLL_le_Q]
    have hAexp : 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2)) ≤
        Real.exp ((3 + cR + cD) * Q) := by
      have h1 : 1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2)) ≤
          (3 + cR + cD) * Q := by nlinarith only [hlogrG, hlogD_le, hlogB, hQ1]
      exact h1.trans (by linarith only [Real.add_one_le_exp ((3 + cR + cD) * Q)])
    have hprod := mul_le_exp_of_le_exp hApos.le
      (mul_le_exp_of_le_exp (Nat.cast_nonneg rG) h4097 hrG_exp) hAexp
    refine hs_le_real.trans (hprod.trans (Real.exp_le_exp.mpr ?_))
    dsimp only [cSs]; nlinarith only [hQ1]
  have hs2 : 2 ≤ s := by
    have hrGR : (1 : ℝ) ≤ rG := by exact_mod_cast hrG1
    have hceil : 4096 * (rG : ℝ) *
        (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))) ≤ (s : ℝ) :=
      hs ▸ Nat.le_ceil _
    exact_mod_cast (show (2 : ℝ) ≤ s by nlinarith only [hrGR, hlogrG_nn, hlogD_nn, hlogB_nn, hceil])
  have hcount_exp : (count : ℝ) ≤ Real.exp (cCnt * Q) := by
    have hcast : (count : ℝ) ≤ (D : ℝ) * (s : ℝ) ^ 2 := by
      rw [hcount]
      simpa only [Nat.cast_mul, Nat.cast_pow] using
        (Nat.cast_le (α := ℝ)).mpr (softLDGenerate_count_pow_s_le hD2 hs2)
    have hmul := mul_le_exp_of_le_exp (sq_nonneg _) hD_exp
      (pow_le_exp_of_le_exp (Nat.cast_nonneg s) hs_exp 2)
    refine hcast.trans (hmul.trans (Real.exp_le_exp.mpr ?_))
    dsimp only [cCnt]; rw [Nat.cast_ofNat]
  have hmono : ∀ {x c : ℝ}, x ≤ Real.exp (c * Q) → c ≤ C → x ≤ Real.exp (C * Q) := fun hx hc ↦
    hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by linarith only [hQ1])))
  have hcCnt_le : cCnt ≤ C := le_max_right _ _
  have hcD_le : cD ≤ C := (by dsimp only [cCnt]; linarith only [hcSs_nn] : cD ≤ cCnt).trans hcCnt_le
  have hcSs_le : cSs ≤ C :=
    (by dsimp only [cCnt]; linarith only [hcD_nn, hcSs_nn] : cSs ≤ cCnt).trans hcCnt_le
  have hcBop_le : cBop ≤ C :=
    ((le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)).trans (le_max_left _ _)
  have hcPBop_le : (P : ℝ) * cBop ≤ C :=
    ((le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)).trans (le_max_left _ _)
  exact ⟨hmono hqw_exp hcD_le, hmono hD_exp hcD_le, hmono hBop_exp hcBop_le,
    hmono hBopPow_exp hcPBop_le, hmono hs_exp hcSs_le, hmono hcount_exp hcCnt_le⟩

end SoftGenerateAndSamplingEnvelopes

end TNLean.MPS.AreaLaw.ALVV
