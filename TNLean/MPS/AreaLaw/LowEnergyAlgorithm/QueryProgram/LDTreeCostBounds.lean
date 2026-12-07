/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeStep3Envelopes
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram

/-!
# Quasipolynomial query-cost bounds for the ALVV low-density algorithm

This module combines the merge-tree envelopes of `LDTreeParameterEnvelopes` with the Step 3
envelopes of `LDTreeStep3Envelopes` to prove a uniform quasipolynomial upper bound
`exp(C * LL³ * (log(LL + 2))⁵)` (`LL = log(L + 2)`) on both the certified output MPS bond `Bout`
and the total declared query cost `ldAlgorithmCostBound`:

- `ldTree_node_bonds_le_quasipoly`: bounds `q ^ width`, `D`, `Bop`, `Bop ^ power`, `s`, `count`,
  `ldTreeNodeBond`, `ldTreeMergeBond`, and `ldTreeWordImageBond` simultaneously by `exp(C * Q)`.
- `ldMergeNodeCost_le_mul_pow`: elementary degree-`10` envelope `ldMergeNodeCost ≤ 11 * E ^ 10`
  whenever every node dimension and bond is at most `E ≥ 1`.
- `ldAlgorithmCostBound_le_quasipoly`: uniform `exp(C * LL³ * (log(LL + 2))⁵)` bound on both
  `Bout` and `ldAlgorithmCostBound`.

**Scope restriction (cost model):** declared polynomial query costs follow
`docs/paper-gaps/alvv16_cost_model.tex`.

Source: ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`, lines 1869–1878).
-/

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section CostHelpers

private lemma one_le_log_add_two_cb {L : ℕ} (hL : 2 ≤ L) :
    (1 : ℝ) ≤ Real.log ((L : ℝ) + 2) := by
  have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
  have he4 : Real.exp 1 ≤ 4 := by linarith only [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log ((L : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) (he4.trans h4)

private lemma one_le_log_log_add_two_cb {L : ℕ} (hL : 2 ≤ L) :
    (1 : ℝ) ≤ Real.log (Real.log ((L : ℝ) + 2) + 2) := by
  have hLL := one_le_log_add_two_cb hL
  have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.log ((L : ℝ) + 2) + 2) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith only [he3, hLL])

private lemma add_le_exp_cb {a b c1 c2 Q : ℝ} (hQ : 1 ≤ Q)
    (ha : a ≤ Real.exp (c1 * Q)) (hb : b ≤ Real.exp (c2 * Q)) :
    a + b ≤ Real.exp ((1 + max c1 c2) * Q) := by
  have h1 : a ≤ Real.exp (max c1 c2 * Q) :=
    ha.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)))
  have h2 : b ≤ Real.exp (max c1 c2 * Q) :=
    hb.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
  have h2e : (2 : ℝ) ≤ Real.exp Q :=
    (by linarith only [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hQ)
  calc a + b ≤ 2 * Real.exp (max c1 c2 * Q) := by linarith only [h1, h2]
    _ ≤ Real.exp Q * Real.exp (max c1 c2 * Q) :=
        mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
    _ = Real.exp ((1 + max c1 c2) * Q) := by rw [← Real.exp_add]; congr 1; ring

private lemma mul_le_exp_cb {a b c1 c2 Q : ℝ} (hb0 : 0 ≤ b)
    (ha : a ≤ Real.exp (c1 * Q)) (hb : b ≤ Real.exp (c2 * Q)) :
    a * b ≤ Real.exp ((c1 + c2) * Q) := by
  calc a * b ≤ Real.exp (c1 * Q) * Real.exp (c2 * Q) :=
        mul_le_mul ha hb hb0 (Real.exp_pos _).le
    _ = Real.exp ((c1 + c2) * Q) := by rw [← Real.exp_add]; congr 1; ring

private lemma pow_le_exp_cb {a c Q : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ Real.exp (c * Q)) (k : ℕ) :
    a ^ k ≤ Real.exp (((k : ℝ) * c) * Q) := by
  calc a ^ k ≤ (Real.exp (c * Q)) ^ k := pow_le_pow_left₀ ha0 ha k
    _ = Real.exp (((k : ℝ) * c) * Q) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma ceil_le_exp_cb {x c Q : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hQ : 1 ≤ Q)
    (h : x ≤ Real.exp (c * Q)) :
    ((Nat.ceil x : ℕ) : ℝ) ≤ Real.exp ((1 + c) * Q) := by
  have h1 : ((Nat.ceil x : ℕ) : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le
  have h2 : (1 : ℝ) ≤ Real.exp (0 * Q) := by simp
  have h3 := add_le_exp_cb hQ h h2
  rw [max_eq_left hc] at h3
  exact h1.trans h3

end CostHelpers

section NodeBondAndDeclaredCost

/-- **Simultaneous quasipolynomial envelope for all merge-tree dimensions and MPS/MPO bonds.** -/
theorem ldTree_node_bonds_le_quasipoly {K' etaLD μ C_r : ℝ} {q p_r : ℕ}
    (hK' : 0 < K') (hq : 2 ≤ q) (hμ : 0 < μ) (hμLD : μ ≤ etaLD) (hCr : 1 ≤ C_r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L rG : ℕ) (w : ℝ), 2 ≤ L → 1 ≤ rG →
        (rG : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
        0 < w → μ / (12 * Real.log ((L : ℝ) + 2)) ≤ w → w ≤ μ / (3 * Real.log (L : ℝ)) →
        let LL := Real.log ((L : ℝ) + 2)
        let Q := LL ^ 3 * (Real.log (LL + 2)) ^ 5
        let width := 4 * softLDTreeEll q w etaLD
        let D := softLDGenerateCount q w etaLD
        let Bop := softLDGenerateMPOBond L q w etaLD
        let Etree := uniformLDBasisLogBound K' L q rG etaLD (3 * w) (1 / 10000)
        let Dref := rG ^ 2 * ⌊Real.exp Etree⌋₊
        let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        let s := Nat.ceil (4096 * (rG : ℝ) *
          (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
        let power := Nat.clog D s
        let count := D ^ power * s
        ((q ^ width : ℕ) : ℝ) ≤ Real.exp (C * Q) ∧
          (D : ℝ) ≤ Real.exp (C * Q) ∧
          (Bop : ℝ) ≤ Real.exp (C * Q) ∧
          ((Bop ^ power : ℕ) : ℝ) ≤ Real.exp (C * Q) ∧
          (s : ℝ) ≤ Real.exp (C * Q) ∧
          (count : ℝ) ≤ Real.exp (C * Q) ∧
          (ldTreeNodeBond q width count xi : ℝ) ≤ Real.exp (C * Q) ∧
          (ldTreeMergeBond q width count xi : ℝ) ≤ Real.exp (C * Q) ∧
          (ldTreeWordImageBond q width D Bop power s count xi : ℝ) ≤ Real.exp (C * Q) := by
  have hLD : 0 < etaLD := lt_of_lt_of_le hμ hμLD
  obtain ⟨C_s, hCs, hsoft⟩ := ldTree_softGenerate_and_sampling_le_quasipoly (etaLD := etaLD)
    (μ := μ) (C_r := C_r) (q := q) (p_r := p_r) hq hμ hμLD hCr
  obtain ⟨C_Et, hCEt, hEt_bound⟩ := uniformLDBasisLogBound_le_quasipoly (p_r := p_r) hK' hLD hq hCr
    (A_v := max 1 (4 / μ)) (A_e := 10) (le_max_left _ _) (by norm_num)
  let cR : ℝ := Real.log C_r + (p_r : ℝ)
  let cDref : ℝ := 2 * cR + C_Et
  let cXi : ℝ := 9 + cDref
  let cBnode : ℝ := 1 + 2 * C_s + 2 * cXi
  let cBmerge : ℝ := 2 * C_s + cBnode
  let cBword : ℝ := 2 * C_s + cBmerge
  have hcCr_nn : 0 ≤ Real.log C_r := Real.log_nonneg hCr
  have hcR_nn : 0 ≤ cR := by positivity
  have hcDref_nn : 0 ≤ cDref := by positivity
  have hcXi_nn : 0 ≤ cXi := by positivity
  have hcBnode_nn : 0 ≤ cBnode := by positivity
  have hcBmerge_nn : 0 ≤ cBmerge := by positivity
  refine ⟨cBword, by positivity, ?_⟩
  intro L rG w hL hrG1 hrG hw hw_lo hw_hi LL Q width D Bop Etree Dref xi s power count
  have hLL1 : 1 ≤ LL := one_le_log_add_two_cb hL
  have hLLL1 : 1 ≤ Real.log (LL + 2) := one_le_log_log_add_two_cb hL
  have hLL_le_LL2 : LL ≤ LL ^ 2 := by nlinarith only [hLL1]
  have hLL2_le_LL3 : LL ^ 2 ≤ LL ^ 3 := by nlinarith only [hLL1, hLL_le_LL2]
  have hQ1 : 1 ≤ Q := by
    have h1 : 1 ≤ LL ^ 3 := one_le_pow₀ hLL1
    have h2 : 1 ≤ (Real.log (LL + 2)) ^ 5 := one_le_pow₀ hLLL1
    dsimp only [Q]; nlinarith only [h1, h2]
  have hLL_le_Q : LL ≤ Q := by
    have h1 : LL ≤ LL ^ 3 := hLL_le_LL2.trans hLL2_le_LL3
    have h2 : (1 : ℝ) ≤ (Real.log (LL + 2)) ^ 5 := one_le_pow₀ hLLL1
    nlinarith only [h1, h2, hLL1]
  have hLL2LLL4_le_Q : LL ^ 2 * (Real.log (LL + 2)) ^ 4 ≤ Q := by
    have h45 : (Real.log (LL + 2)) ^ 4 ≤ (Real.log (LL + 2)) ^ 5 := by
      have : 1 ≤ (Real.log (LL + 2)) ^ 4 := one_le_pow₀ hLLL1
      nlinarith only [hLLL1, this]
    exact mul_le_mul hLL2_le_LL3 h45 (by positivity) (by positivity)
  have hL2_exp : (L : ℝ) + 2 ≤ Real.exp (1 * Q) := by
    rw [one_mul]
    calc (L : ℝ) + 2 = Real.exp LL := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp Q := Real.exp_le_exp.mpr hLL_le_Q
  obtain ⟨hqw_s, hD_s, hBop_s, hBopPow_s, hs_s, hcnt_s⟩ :=
    hsoft L rG w hL hrG1 hrG hw hw_lo hw_hi
  have hrG_exp : (rG : ℝ) ≤ Real.exp (cR * Q) := by
    have h1 : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r :=
      hrG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p_r)
        (by linarith only [hCr]))
    have h2 : C_r * ((L : ℝ) + 2) ^ p_r = Real.exp (Real.log C_r + (p_r : ℝ) * LL) := by
      rw [Real.exp_add, Real.exp_log (by linarith only [hCr]), Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    rw [h2] at h1
    exact h1.trans (Real.exp_le_exp.mpr (by
      dsimp only [cR]; nlinarith only [hcCr_nn, hLL_le_Q, hQ1, Nat.cast_nonneg (α := ℝ) p_r]))
  have hEt_le : Etree ≤ C_Et * Q := by
    have h3w : 1 / (3 * w) ≤ max 1 (4 / μ) * LL := by
      have hlo : μ / (4 * LL) ≤ 3 * w := by
        have h3 := mul_le_mul_of_nonneg_left hw_lo (by norm_num : (0 : ℝ) ≤ 3)
        calc μ / (4 * LL) = 3 * (μ / (12 * Real.log ((L : ℝ) + 2))) := by dsimp only [LL]; ring
          _ ≤ 3 * w := h3
      have h1 : 1 / (3 * w) ≤ (4 / μ) * LL := by
        have := one_div_le_one_div_of_le (by positivity) hlo
        rw [one_div_div] at this
        linarith only [this, show 4 * LL / μ = (4 / μ) * LL by ring]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hLL1]))
    have h10 : Real.log (1 / (1 / 10000 : ℝ)) ≤ 10 * LL ^ 2 := by
      rw [one_div_one_div]
      have h1 : Real.log (10000 : ℝ) ≤ 10 := by
        have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
        have h10e : (10000 : ℝ) ≤ Real.exp 10 := by
          calc (10000 : ℝ) ≤ (2.718 : ℝ) ^ 10 := by norm_num
            _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
            _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h10e
      nlinarith only [h1, hLL1, hLL_le_LL2]
    calc Etree ≤ C_Et * LL ^ 2 * (Real.log (LL + 2)) ^ 4 :=
          hEt_bound L rG (3 * w) (1 / 10000) hL (by positivity) (by norm_num) (by norm_num)
            hrG h3w h10
      _ = C_Et * (LL ^ 2 * (Real.log (LL + 2)) ^ 4) := by ring
      _ ≤ C_Et * Q := mul_le_mul_of_nonneg_left hLL2LLL4_le_Q hCEt.le
  have hDref_exp : (Dref : ℝ) ≤ Real.exp (cDref * Q) := by
    have hfl : ((⌊Real.exp Etree⌋₊ : ℕ) : ℝ) ≤ Real.exp (C_Et * Q) :=
      (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr hEt_le)
    have hcast : (Dref : ℝ) = (rG : ℝ) ^ 2 * ((⌊Real.exp Etree⌋₊ : ℕ) : ℝ) := by
      dsimp only [Dref]; push_cast; rfl
    rw [hcast]
    have h := mul_le_exp_cb (Nat.cast_nonneg _)
      (pow_le_exp_cb (Nat.cast_nonneg rG) hrG_exp 2) hfl
    refine h.trans (Real.exp_le_exp.mpr ?_); dsimp only [cDref]; rw [Nat.cast_ofNat]
  have hinvXi_exp : 1 / xi ≤ Real.exp (cXi * Q) := by
    have h1000 : (1000 : ℝ) ≤ Real.exp (8 * Q) := by
      have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have h8e : (1000 : ℝ) ≤ Real.exp 8 := by
        calc (1000 : ℝ) ≤ (2.718 : ℝ) ^ 8 := by norm_num
          _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he 8
          _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
      exact h8e.trans (Real.exp_le_exp.mpr (by nlinarith only [hQ1]))
    have hsq : Real.sqrt ((L : ℝ) + 1) ≤ Real.exp (1 * Q) :=
      (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [Nat.cast_nonneg (α := ℝ) L]⟩).trans
        hL2_exp
    rw [show 1 / xi = 1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1) by
      dsimp only [xi]; rw [one_div_one_div]]
    have h := mul_le_exp_cb (Real.sqrt_nonneg _)
      (mul_le_exp_cb (Nat.cast_nonneg Dref) h1000 hDref_exp) hsq
    refine h.trans (Real.exp_le_exp.mpr ?_); dsimp only [cXi]; linarith only []
  have hBnode_exp : (ldTreeNodeBond q width count xi : ℝ) ≤ Real.exp (cBnode * Q) := by
    have hdiv : (count : ℝ) / xi ^ 2 ≤ Real.exp ((C_s + 2 * cXi) * Q) := by
      rw [div_eq_mul_one_div, ← one_div_pow]
      have h := mul_le_exp_cb (sq_nonneg _) hcnt_s
        (pow_le_exp_cb (by positivity) hinvXi_exp 2)
      refine h.trans (Real.exp_le_exp.mpr ?_); rw [Nat.cast_ofNat]
    have hceil : ((⌈(count : ℝ) / xi ^ 2⌉₊ : ℕ) : ℝ) ≤ Real.exp ((1 + C_s + 2 * cXi) * Q) := by
      have h := ceil_le_exp_cb (by positivity) (by positivity) hQ1 hdiv
      refine h.trans (Real.exp_le_exp.mpr ?_); rw [add_assoc]
    have htrim : ((count * ⌈(count : ℝ) / xi ^ 2⌉₊ : ℕ) : ℝ) ≤ Real.exp (cBnode * Q) := by
      rw [Nat.cast_mul]
      refine (mul_le_exp_cb (Nat.cast_nonneg _) hcnt_s hceil).trans (Real.exp_le_exp.mpr ?_)
      dsimp only [cBnode]; linarith only []
    dsimp only [ldTreeNodeBond]
    rw [Nat.cast_max]
    exact max_le (hqw_s.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by dsimp only [cBnode]; linarith only [hCs, hcXi_nn]) (by linarith only [hQ1])))) htrim
  have hBnode1 : 1 ≤ ldTreeNodeBond q width count xi :=
    (Nat.one_le_pow width q (by omega)).trans (le_max_left _ _)
  have hBmerge_exp : (ldTreeMergeBond q width count xi : ℝ) ≤ Real.exp (cBmerge * Q) := by
    dsimp only [ldTreeMergeBond]
    rw [max_eq_right hBnode1, Nat.cast_mul, Nat.cast_mul]
    have h := mul_le_exp_cb (Nat.cast_nonneg _)
      (mul_le_exp_cb (Nat.cast_nonneg _) hcnt_s hcnt_s) hBnode_exp
    refine h.trans (Real.exp_le_exp.mpr ?_); dsimp only [cBmerge]; linarith only []
  have hBword_exp : (ldTreeWordImageBond q width D Bop power s count xi : ℝ) ≤
      Real.exp (cBword * Q) := by
    dsimp only [ldTreeWordImageBond]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    have hcnt_eq : ((D ^ power : ℕ) : ℝ) * (s : ℝ) = (count : ℝ) := by
      dsimp only [count]; rw [Nat.cast_mul]
    rw [hcnt_eq]
    have h := mul_le_exp_cb (by positivity) hcnt_s
      (mul_le_exp_cb (Nat.cast_nonneg _) hBopPow_s hBmerge_exp)
    refine h.trans (Real.exp_le_exp.mpr ?_); dsimp only [cBword]; linarith only []
  have hmono : ∀ {x c : ℝ}, x ≤ Real.exp (c * Q) → c ≤ cBword → x ≤ Real.exp (cBword * Q) :=
    fun hx hc ↦
      hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by linarith only [hQ1])))
  have hCs_le : C_s ≤ cBword := by
    dsimp only [cBword, cBmerge, cBnode]; linarith only [hCs, hcXi_nn]
  have hBn_le : cBnode ≤ cBword := by dsimp only [cBword, cBmerge]; linarith only [hCs]
  have hBm_le : cBmerge ≤ cBword := by dsimp only [cBword]; linarith only [hCs]
  exact ⟨hmono hqw_s hCs_le, hmono hD_s hCs_le, hmono hBop_s hCs_le, hmono hBopPow_s hCs_le,
    hmono hs_s hCs_le, hmono hcnt_s hCs_le, hmono hBnode_exp hBn_le, hmono hBmerge_exp hBm_le,
    hBword_exp⟩

/-- **Polynomial-degree envelope for one internal merge-tree node.** Whenever a common upper bound
`E ≥ 1` dominates `L, q, Dmax, Bop, Bop ^ power, s, count, Bnode, Bmerge, Bword` with
`Dmax ^ power * s = count` and `1 ≤ Bnode`, the five node queries satisfy
`ldMergeNodeCost ≤ 11 * E ^ 10`. -/
theorem ldMergeNodeCost_le_mul_pow {L q width Dmax Bop power s count : ℕ} {xi E : ℝ}
    (hE : 1 ≤ E) (hBnode1 : 1 ≤ ldTreeNodeBond q width count xi) (hcnt : Dmax ^ power * s = count)
    (hL : (L : ℝ) ≤ E) (hq : (q : ℝ) ≤ E) (hD : (Dmax : ℝ) ≤ E) (hBop : (Bop : ℝ) ≤ E)
    (hBopPow : ((Bop ^ power : ℕ) : ℝ) ≤ E) (hs : (s : ℝ) ≤ E) (hcount : (count : ℝ) ≤ E)
    (hBnode : (ldTreeNodeBond q width count xi : ℝ) ≤ E)
    (hBmerge : (ldTreeMergeBond q width count xi : ℝ) ≤ E)
    (hBword : (ldTreeWordImageBond q width Dmax Bop power s count xi : ℝ) ≤ E) :
    (ldMergeNodeCost L q width Dmax Bop power s count xi : ℝ) ≤ 11 * E ^ 10 := by
  have h1E10 : (1 : ℝ) ≤ E ^ 10 := one_le_pow₀ hE
  have hMerge : (mergeSubspacesCost L q count count (ldTreeNodeBond q width count xi)
      (ldTreeNodeBond q width count xi) : ℝ) ≤ 2 * E ^ 10 := by
    dsimp only [mergeSubspacesCost]; rw [max_self, max_eq_right hBnode1]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h6 : (count : ℝ) * (count : ℝ) * (L : ℝ) * (q : ℝ) *
        (ldTreeNodeBond q width count xi : ℝ) ^ 2 ≤ E ^ 6 := by
      calc (count : ℝ) * (count : ℝ) * (L : ℝ) * (q : ℝ) *
              (ldTreeNodeBond q width count xi : ℝ) ^ 2
          ≤ E * E * E * E * E ^ 2 := by gcongr
        _ = E ^ 6 := by ring
    linarith only [h6, h1E10, pow_le_pow_right₀ hE (show 6 ≤ 10 by omega)]
  have hSamp : (sampleSubspaceCost L q (count * count) (ldTreeMergeBond q width count xi) s : ℝ) ≤
      3 * E ^ 10 := by
    dsimp only [sampleSubspaceCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h10 : (L : ℝ) * (q : ℝ) * (ldTreeMergeBond q width count xi : ℝ) ^ 2 *
        ((count : ℝ) * (count : ℝ)) ^ 3 ≤ E ^ 10 := by
      calc (L : ℝ) * (q : ℝ) * (ldTreeMergeBond q width count xi : ℝ) ^ 2 *
              ((count : ℝ) * (count : ℝ)) ^ 3
          ≤ E * E * E ^ 2 * (E * E) ^ 3 := by gcongr
        _ = E ^ 10 := by ring
    have h7 : (s : ℝ) * (L : ℝ) * (q : ℝ) * (ldTreeMergeBond q width count xi : ℝ) ^ 2 *
        ((count : ℝ) * (count : ℝ)) ≤ E ^ 7 := by
      calc (s : ℝ) * (L : ℝ) * (q : ℝ) * (ldTreeMergeBond q width count xi : ℝ) ^ 2 *
              ((count : ℝ) * (count : ℝ))
          ≤ E * E * E * E ^ 2 * (E * E) := by gcongr
        _ = E ^ 7 := by ring
    linarith only [h10, h7, h1E10, pow_le_pow_right₀ hE (show 7 ≤ 10 by omega)]
  have hGen : (generateMPOCost L q Dmax Bop : ℝ) ≤ 2 * E ^ 10 := by
    dsimp only [generateMPOCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h6 : (Dmax : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2 ≤ E ^ 6 := by
      calc (Dmax : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * (Bop : ℝ) ^ 2
          ≤ E * E * E ^ 2 * E ^ 2 := by gcongr
        _ = E ^ 6 := by ring
    linarith only [h6, h1E10, pow_le_pow_right₀ hE (show 6 ≤ 10 by omega)]
  have hWord : (applyWordFamilyCost L q Dmax Bop power s
      (ldTreeMergeBond q width count xi) : ℝ) ≤ 2 * E ^ 10 := by
    dsimp only [applyWordFamilyCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have hcntR : (Dmax : ℝ) ^ power * (s : ℝ) = (count : ℝ) := by exact_mod_cast hcnt
    have hbp : ((Bop : ℝ) ^ power) = ((Bop ^ power : ℕ) : ℝ) := by push_cast; rfl
    rw [hcntR, hbp]
    have h8 : (count : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((Bop ^ power : ℕ) : ℝ) ^ 2 *
        (ldTreeMergeBond q width count xi : ℝ) ^ 2 ≤ E ^ 8 := by
      calc (count : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((Bop ^ power : ℕ) : ℝ) ^ 2 *
              (ldTreeMergeBond q width count xi : ℝ) ^ 2
          ≤ E * E * E ^ 2 * E ^ 2 * E ^ 2 := by gcongr
        _ = E ^ 8 := by ring
    linarith only [h8, h1E10, pow_le_pow_right₀ hE (show 8 ≤ 10 by omega)]
  have hTrim : (collectiveTrimCost L q count
      (ldTreeWordImageBond q width Dmax Bop power s count xi) : ℝ) ≤ 2 * E ^ 10 := by
    dsimp only [collectiveTrimCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h8 : (L : ℝ) * (q : ℝ) *
        ((count : ℝ) * (ldTreeWordImageBond q width Dmax Bop power s count xi : ℝ)) ^ 3 ≤
        E ^ 8 := by
      calc (L : ℝ) * (q : ℝ) *
              ((count : ℝ) * (ldTreeWordImageBond q width Dmax Bop power s count xi : ℝ)) ^ 3
          ≤ E * E * (E * E) ^ 3 := by gcongr
        _ = E ^ 8 := by ring
    linarith only [h8, h1E10, pow_le_pow_right₀ hE (show 8 ≤ 10 by omega)]
  dsimp only [ldMergeNodeCost]
  simp only [Nat.cast_add]
  linarith only [hMerge, hSamp, hGen, hWord, hTrim]

/-- **Uniform quasipolynomial bound on `Bout` and `ldAlgorithmCostBound`.** Under polynomial low
density `rG ≤ C_r (L + 1)^{p_r}`, polynomial inverse precision `1 / δ ≤ C_δ (L + 1)^{p_δ}`,
`β = 1 / L²`, shrinking buffer `μ / (12 LL) ≤ w ≤ μ / (3 log L)`, and Step 3 window margins
`μ / (8 LL) ≤ c₁ - c₀` and `μ / 2 ≤ etaLD - c₁`, a single constant `C > 0` independent of
`(L, rG, w, c₀, c₁, δ)` bounds both the Step 3 output MPS bond `Bout` and the total declared
query cost `ldAlgorithmCostBound` by `exp(C * LL³ * (log(LL + 2))⁵)`. ALVV, arXiv:1602.08828v2,
Theorem 6.3 (`t:alg2`, lines 1869–1878). -/
theorem ldAlgorithmCostBound_le_quasipoly {K' etaLD μ C_r C_δ : ℝ} {q p_r p_δ : ℕ}
    (hK' : 0 < K') (hq : 2 ≤ q) (hμ : 0 < μ) (hμLD : μ ≤ etaLD)
    (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L rG : ℕ) (w c₀ c₁ δ : ℝ), 2 ≤ L → 1 ≤ rG →
        (rG : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
        0 < w → μ / (12 * Real.log ((L : ℝ) + 2)) ≤ w → w ≤ μ / (3 * Real.log (L : ℝ)) →
        0 ≤ c₀ → c₀ < c₁ → c₁ < etaLD →
        μ / (8 * Real.log ((L : ℝ) + 2)) ≤ c₁ - c₀ → μ / 2 ≤ etaLD - c₁ →
        0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
        let LL := Real.log ((L : ℝ) + 2)
        let Q := LL ^ 3 * (Real.log (LL + 2)) ^ 5
        let width := 4 * softLDTreeEll q w etaLD
        let D := softLDGenerateCount q w etaLD
        let Bop := softLDGenerateMPOBond L q w etaLD
        let Etree := uniformLDBasisLogBound K' L q rG etaLD (3 * w) (1 / 10000)
        let Dref := rG ^ 2 * ⌊Real.exp Etree⌋₊
        let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        let s := Nat.ceil (4096 * (rG : ℝ) *
          (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
        let power := Nat.clog D s
        let count := D ^ power * s
        let delta' := ldOutputAccuracy c₀ (L : ℝ) δ
        let τ := ldAffineRefinementSteps L etaLD c₀ c₁ delta'
        let Bout := ldAffineRefinementOutputBond K' L q count rG etaLD c₀ c₁ delta'
        (Bout : ℝ) ≤ Real.exp (C * Q) ∧
          (ldAlgorithmCostBound L q width D Bop power s count τ xi Bout : ℝ) ≤
            Real.exp (C * Q) := by
  obtain ⟨C1, hC1, hnode⟩ := ldTree_node_bonds_le_quasipoly (K' := K') (etaLD := etaLD)
    (μ := μ) (C_r := C_r) (q := q) (p_r := p_r) hK' hq hμ hμLD hCr
  obtain ⟨C3, hC3, hstep3⟩ := ldTree_step3_parameters_le_quasipoly (K' := K') (etaLD := etaLD)
    (μ := μ) (C_r := C_r) (C_δ := C_δ) (cCnt := C1) (q := q) (p_r := p_r) (p_δ := p_δ)
    hK' hq hμ hμLD hCr hCδ hC1.le
  let cQ2 : ℝ := Real.log ((q ^ 2 + 2 : ℕ) : ℝ)
  let C0 : ℝ := max (max 1 cQ2) (max C1 C3)
  have hC0_pos : 0 < C0 := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨3 + 12 * C0, by positivity, ?_⟩
  intro L rG w c₀ c₁ δ hL hrG1 hrG hw hw_lo hw_hi hc₀ hc₀₁ hc₁ hsep htop hδ hδ1 hδ_hi
    LL Q width D Bop Etree Dref xi s power count delta' τ Bout
  have hLL1 : 1 ≤ LL := one_le_log_add_two_cb hL
  have hLLL1 : 1 ≤ Real.log (LL + 2) := one_le_log_log_add_two_cb hL
  have hQ1 : 1 ≤ Q := by
    have h1 : 1 ≤ LL ^ 3 := one_le_pow₀ hLL1
    have h2 : 1 ≤ (Real.log (LL + 2)) ^ 5 := one_le_pow₀ hLLL1
    dsimp only [Q]; nlinarith only [h1, h2]
  have hLL_le_Q : LL ≤ Q := by
    have hLL2 : LL ≤ LL ^ 2 := by nlinarith only [hLL1]
    have h1 : LL ≤ LL ^ 3 := by nlinarith only [hLL1, hLL2]
    have h2 : (1 : ℝ) ≤ (Real.log (LL + 2)) ^ 5 := one_le_pow₀ hLLL1
    nlinarith only [h1, h2, hLL1]
  set E : ℝ := Real.exp (C0 * Q)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hmono : ∀ {x c : ℝ}, x ≤ Real.exp (c * Q) → c ≤ C0 → x ≤ E := fun hx hc ↦
    hx.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (by linarith only [hQ1])))
  have h1_le : (1 : ℝ) ≤ C0 := (le_max_left _ _).trans (le_max_left _ _)
  have hQ2_le : cQ2 ≤ C0 := (le_max_right _ _).trans (le_max_left _ _)
  have hC1_le : C1 ≤ C0 := (le_max_left _ _).trans (le_max_right _ _)
  have hC3_le : C3 ≤ C0 := (le_max_right _ _).trans (le_max_right _ _)
  have hL_E : (L : ℝ) ≤ E := hmono ((by linarith : (L : ℝ) ≤ (L : ℝ) + 2).trans (by
    rw [one_mul]; calc (L : ℝ) + 2 = Real.exp LL := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp Q := Real.exp_le_exp.mpr hLL_le_Q)) h1_le
  have hQ2_E : ((q ^ 2 + 2 : ℕ) : ℝ) ≤ E := by
    have h : ((q ^ 2 + 2 : ℕ) : ℝ) ≤ Real.exp (cQ2 * Q) := by
      have hcQ2_nn : 0 ≤ cQ2 := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q ^ 2 + 2))
      calc ((q ^ 2 + 2 : ℕ) : ℝ) = Real.exp cQ2 :=
            (Real.exp_log (by exact_mod_cast (by omega : 0 < q ^ 2 + 2))).symm
        _ ≤ Real.exp (cQ2 * Q) := Real.exp_le_exp.mpr (by nlinarith only [hcQ2_nn, hQ1])
    exact hmono h hQ2_le
  have hq_E : (q : ℝ) ≤ E :=
    (by exact_mod_cast (show q ≤ q ^ 2 + 2 by nlinarith only [hq]) :
      (q : ℝ) ≤ ((q ^ 2 + 2 : ℕ) : ℝ)).trans hQ2_E
  obtain ⟨hqw1, hD1, hBop1, hBopPow1, hs1, hcnt1, hBnode1, hBmerge1, hBword1⟩ :=
    hnode L rG w hL hrG1 hrG hw hw_lo hw_hi
  obtain ⟨hτ3, hBout3⟩ := hstep3 L rG count c₀ c₁ δ hL hrG1 hrG hcnt1 hc₀ hc₀₁ hc₁ hsep htop
    hδ hδ1 hδ_hi
  have hqw_E : ((q ^ width : ℕ) : ℝ) ≤ E := hmono hqw1 hC1_le
  have hD_E : (D : ℝ) ≤ E := hmono hD1 hC1_le
  have hBop_E : (Bop : ℝ) ≤ E := hmono hBop1 hC1_le
  have hBopPow_E : ((Bop ^ power : ℕ) : ℝ) ≤ E := hmono hBopPow1 hC1_le
  have hs_E : (s : ℝ) ≤ E := hmono hs1 hC1_le
  have hcnt_E : (count : ℝ) ≤ E := hmono hcnt1 hC1_le
  have hBnode_E : (ldTreeNodeBond q width count xi : ℝ) ≤ E := hmono hBnode1 hC1_le
  have hBmerge_E : (ldTreeMergeBond q width count xi : ℝ) ≤ E := hmono hBmerge1 hC1_le
  have hBword_E : (ldTreeWordImageBond q width D Bop power s count xi : ℝ) ≤ E :=
    hmono hBword1 hC1_le
  have hτ_E : (τ : ℝ) ≤ E := hmono hτ3 hC3_le
  have hBout_E : (Bout : ℝ) ≤ E := hmono hBout3 hC3_le
  have hBref_E : ((max (ldTreeNodeBond q width count xi) Bout : ℕ) : ℝ) ≤ E := by
    rw [Nat.cast_max]; exact max_le hBnode_E hBout_E
  have hBn_ge1 : 1 ≤ ldTreeNodeBond q width count xi :=
    (Nat.one_le_pow width q (by omega)).trans (le_max_left _ _)
  have hNodeCost : (ldMergeNodeCost L q width D Bop power s count xi : ℝ) ≤ 11 * E ^ 10 :=
    ldMergeNodeCost_le_mul_pow hE1 hBn_ge1 rfl hL_E hq_E hD_E hBop_E hBopPow_E hs_E hcnt_E
      hBnode_E hBmerge_E hBword_E
  have h1E10 : (1 : ℝ) ≤ E ^ 10 := one_le_pow₀ hE1
  have h1E11 : (1 : ℝ) ≤ E ^ 11 := one_le_pow₀ hE1
  have h1E12 : (1 : ℝ) ≤ E ^ 12 := one_le_pow₀ hE1
  have hLeafCost : (leafSpaceCost q width : ℝ) ≤ 2 * E ^ 10 := by
    dsimp only [leafSpaceCost]
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    rw [mul_comm 2 width, pow_mul]
    have h2 : ((q : ℝ) ^ width) ^ 2 ≤ E ^ 2 := by
      have : (q : ℝ) ^ width ≤ E := by exact_mod_cast hqw_E
      exact pow_le_pow_left₀ (by positivity) this 2
    linarith only [h2, h1E10, pow_le_pow_right₀ hE1 (show 2 ≤ 10 by omega)]
  have hTreePart : ((max 1 L : ℕ) : ℝ) *
      ((leafSpaceCost q width : ℝ) + (ldMergeNodeCost L q width D Bop power s count xi : ℝ)) ≤
      13 * E ^ 12 := by
    rw [max_eq_right (by omega : 1 ≤ L)]
    have hsum : (leafSpaceCost q width : ℝ) +
        (ldMergeNodeCost L q width D Bop power s count xi : ℝ) ≤ 13 * E ^ 10 := by
      linarith only [hLeafCost, hNodeCost]
    calc (L : ℝ) * ((leafSpaceCost q width : ℝ) +
            (ldMergeNodeCost L q width D Bop power s count xi : ℝ))
        ≤ E * (13 * E ^ 10) := mul_le_mul hL_E hsum (by positivity) (by linarith only [hE1])
      _ = 13 * E ^ 11 := by ring
      _ ≤ 13 * E ^ 12 := by
          have := pow_le_pow_right₀ hE1 (show 11 ≤ 12 by omega); linarith only [this]
  have hAffCost : (applyAffineFilterCost L q (q ^ 2 + 2) count
      (max (ldTreeNodeBond q width count xi) Bout) : ℝ) ≤ 2 * E ^ 11 := by
    dsimp only [applyAffineFilterCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have h8 : (count : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 2) ^ 2 *
        ((max (ldTreeNodeBond q width count xi) Bout : ℕ) : ℝ) ^ 2 ≤ E ^ 8 := by
      have hq2' : (q : ℝ) ^ 2 + 2 ≤ E := by exact_mod_cast hQ2_E
      calc (count : ℝ) * (L : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 + 2) ^ 2 *
              ((max (ldTreeNodeBond q width count xi) Bout : ℕ) : ℝ) ^ 2
          ≤ E * E * E ^ 2 * E ^ 2 * E ^ 2 := by gcongr
        _ = E ^ 8 := by ring
    linarith only [h8, h1E11, pow_le_pow_right₀ hE1 (show 8 ≤ 11 by omega)]
  have hTrim3Cost : (collectiveTrimCost L q count
      ((q ^ 2 + 2) * max (ldTreeNodeBond q width count xi) Bout) : ℝ) ≤ 2 * E ^ 11 := by
    dsimp only [collectiveTrimCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    have h11 : (L : ℝ) * (q : ℝ) *
        ((count : ℝ) * (((q : ℝ) ^ 2 + 2) *
          ((max (ldTreeNodeBond q width count xi) Bout : ℕ) : ℝ))) ^ 3 ≤ E ^ 11 := by
      have hq2' : (q : ℝ) ^ 2 + 2 ≤ E := by exact_mod_cast hQ2_E
      calc (L : ℝ) * (q : ℝ) *
              ((count : ℝ) * (((q : ℝ) ^ 2 + 2) *
                ((max (ldTreeNodeBond q width count xi) Bout : ℕ) : ℝ))) ^ 3
          ≤ E * E * (E * (E * E)) ^ 3 := by gcongr
        _ = E ^ 11 := by ring
    linarith only [h11, h1E11]
  have hStep3Part : (τ : ℝ) * ((applyAffineFilterCost L q (q ^ 2 + 2) count
      (max (ldTreeNodeBond q width count xi) Bout) : ℝ) +
      (collectiveTrimCost L q count
        ((q ^ 2 + 2) * max (ldTreeNodeBond q width count xi) Bout) : ℝ)) ≤ 4 * E ^ 12 := by
    have hsum : (applyAffineFilterCost L q (q ^ 2 + 2) count
        (max (ldTreeNodeBond q width count xi) Bout) : ℝ) +
        (collectiveTrimCost L q count
          ((q ^ 2 + 2) * max (ldTreeNodeBond q width count xi) Bout) : ℝ) ≤ 4 * E ^ 11 := by
      linarith only [hAffCost, hTrim3Cost]
    calc (τ : ℝ) * _ ≤ E * (4 * E ^ 11) :=
          mul_le_mul hτ_E hsum (by positivity) (by linarith only [hE1])
      _ = 4 * E ^ 12 := by ring
  have hRitzPart : (ritzExtractCost L q count Bout : ℝ) ≤ 2 * E ^ 12 := by
    dsimp only [ritzExtractCost]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have h8 : (L : ℝ) * (q : ℝ) ^ 2 * (Bout : ℝ) ^ 2 * (count : ℝ) ^ 3 ≤ E ^ 8 := by
      calc (L : ℝ) * (q : ℝ) ^ 2 * (Bout : ℝ) ^ 2 * (count : ℝ) ^ 3
          ≤ E * E ^ 2 * E ^ 2 * E ^ 3 := by gcongr
        _ = E ^ 8 := by ring
    linarith only [h8, h1E12, pow_le_pow_right₀ hE1 (show 8 ≤ 12 by omega)]
  have h19 : (19 : ℝ) ≤ Real.exp (3 * Q) := by
    have he : (2.718 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have h3 : (19 : ℝ) ≤ Real.exp 3 := by
      calc (19 : ℝ) ≤ (2.718 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    exact h3.trans (Real.exp_le_exp.mpr (by nlinarith only [hQ1]))
  have hTotal : (ldAlgorithmCostBound L q width D Bop power s count τ xi Bout : ℝ) ≤
      Real.exp ((3 + 12 * C0) * Q) := by
    have h19E : (ldAlgorithmCostBound L q width D Bop power s count τ xi Bout : ℝ) ≤
        19 * E ^ 12 := by
      dsimp only [ldAlgorithmCostBound]
      simp only [Nat.cast_add, Nat.cast_mul]
      linarith only [hTreePart, hStep3Part, hRitzPart]
    calc (ldAlgorithmCostBound L q width D Bop power s count τ xi Bout : ℝ)
        ≤ 19 * E ^ 12 := h19E
      _ ≤ Real.exp (3 * Q) * (Real.exp (C0 * Q)) ^ 12 :=
          mul_le_mul_of_nonneg_right h19 (pow_nonneg (Real.exp_pos _).le 12)
      _ = Real.exp ((3 + 12 * C0) * Q) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hBout_final : (Bout : ℝ) ≤ Real.exp ((3 + 12 * C0) * Q) :=
    hBout_E.trans (Real.exp_le_exp.mpr (by nlinarith only [hC0_pos, hQ1]))
  exact ⟨hBout_final, hTotal⟩

end NodeBondAndDeclaredCost

end TNLean.MPS.AreaLaw.ALVV
