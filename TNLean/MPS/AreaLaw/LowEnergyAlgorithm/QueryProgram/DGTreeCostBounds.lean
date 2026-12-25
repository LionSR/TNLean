/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGAffineFilterRefinement
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeProgram
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeNodeCostBounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.EnergyEstimateCostBounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.MergeRounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeParameterEnvelopes

/-!
# Polynomial `n^{Õ(γ⁻²)}` declared-cost bounds for `dgAlgorithmProgram`

This module combines the parameter envelopes of `DGTreeParameterEnvelopes` with the node-level
and Step 3 assembly of `DGTreeNodeCostBounds` to bound `dgAlgorithmCostBound`, together with the
cost of the energy estimates (`EnergyEstimateCostBounds`):

- `dgAlgorithmCostDegree_le`: bounds the total polynomial degree
  `P_cost = 3 ⌈110 ℓ² log q⌉₊ + 40 p_r + 6 p_δ + 46` by
  `7 × 10²⁹ * ((1 + 4 / γ)² * log q * S⁴ + p_r + p_δ + 1)`.
- `dgAlgorithmCostBound_le_poly_of_bounds`: per-chain-length witness step over opaque parameters
  deriving the full declared-cost bound from polynomial parameter envelopes.
- `dgAlgorithmCostBound_le_poly`: simultaneous polynomial bounds on `Bout` and the full declared
  query cost, energy estimates included, by `C_cost * (L + 2)^{P_cost}`.

**Scope restriction (cost model):** bounds apply to declared textbook polynomial query costs in
exact arithmetic rather than bit-level running time; see `docs/paper-gaps/alvv16_cost_model.tex`.

Source: ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818).
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section DegenerateGroundCostBounds

/-- **Explicit `Õ(γ⁻²)` upper bound on the polynomial degree `P_cost` of `dgAlgorithmProgram`.**
Supporting ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`). -/
theorem dgAlgorithmCostDegree_le {q p_r p_δ : ℕ} {γ : ℝ} (hq : 2 ≤ q) (hγ : 0 < γ) :
    let w := min (1 : ℝ) (γ / 4)
    let etaLD := 3 * w
    let S := fourthOrderLogScale q w etaLD
    let ell := softLDTreeEll q w etaLD
    let P_B := Nat.ceil (110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ))
    ((3 * P_B + 40 * p_r + 6 * p_δ + 46 : ℕ) : ℝ) ≤
      (7e29 : ℝ) * ((1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 + (p_r : ℝ) + (p_δ : ℝ) + 1) := by
  intro w etaLD S ell P_B
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have heta0 : 0 ≤ etaLD := by dsimp only [etaLD]; positivity
  obtain ⟨hPB_le, _, _, _⟩ := softLDGenerateMPOBond_dg_le_poly hq hγ
  have hX0 : 0 ≤ (1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 := by
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have : 0 ≤ S := by
      have := (softLDTree_scalar_calibration hq hw heta0).2.2.2.1
      rw [min_eq_left (min_le_left (1 : ℝ) (γ / 4))] at this; linarith only [this]
    positivity
  have hcast : ((3 * P_B + 40 * p_r + 6 * p_δ + 46 : ℕ) : ℝ) =
      3 * (P_B : ℝ) + 40 * (p_r : ℝ) + 6 * (p_δ : ℝ) + 46 := by push_cast; ring
  rw [hcast]
  nlinarith only [hPB_le, hX0, Nat.cast_nonneg (α := ℝ) p_r, Nat.cast_nonneg (α := ℝ) p_δ]

/-- **Per-chain-length assembly step for `dgAlgorithmCostBound_le_poly`.**
Given opaque chain parameters satisfying their polynomial envelopes, derives the node and loop
MPS bond bounds via `dgTree_node_and_loop_bonds_le_poly` and adds the bounds
`max_mul_energyEstimateCost_le_mul_pow` for the energy estimates and
`dgAlgorithmCostBound_assemble_poly` for the rest. Supporting ALVV, arXiv:1602.08828v2,
Theorem `t:alg1`. -/
theorem dgAlgorithmCostBound_le_poly_of_bounds
    {L q width D Bop c s τ Bout Dref rG P_B p_r p_δ : ℕ}
    {xi C_B C_E C_F C_r C_s C_ref0 C_Bn C_Bl C_τ C_out : ℝ}
    (hL : 2 ≤ L) (hq : 2 ≤ q) (hD2 : 2 ≤ D) (hs2 : 2 ≤ s)
    (hCr : 1 ≤ C_r) (hCs1 : 1 ≤ C_s) (hCref0 : 0 < C_ref0)
    (hCB1 : 1 ≤ C_B) (hCE1 : 1 ≤ C_E) (hCF1 : 1 ≤ C_F)
    (hCBn_qw : ((q ^ width : ℕ) : ℝ) ≤ C_Bn)
    (hCBn_tr : ((D : ℝ) * C_s) * (((D : ℝ) * C_s) * (1000 * (C_r ^ 2 * C_ref0)) ^ 2 + 1) ≤ C_Bn)
    (hCBl_l : ((D : ℝ) * C_s) ^ 2 * C_Bn ≤ C_Bl)
    (hCBl_r : ((D : ℝ) * ((D : ℝ) * C_s ^ 2)) *
      ((D : ℝ) * ((D : ℝ) * C_s ^ 2) * (1000 * (C_r ^ 2 * C_ref0)) ^ 2 + 1) ≤ C_Bl)
    (hq2_C : ((q ^ 2 + 2 : ℕ) : ℝ) ≤ C_E) (hD_C : (D : ℝ) ≤ C_E) (hCr_C : C_r + 11 ≤ C_E)
    (hDs_C : (D : ℝ) * C_s ≤ C_E) (hD2s0_C : (D : ℝ) ^ 2 * ((D : ℝ) * C_s ^ 2) ≤ C_E)
    (hBn_C : C_Bn ≤ C_E) (hBl_C : C_Bl ≤ C_E) (hτ_C : C_τ ≤ C_E)
    (hleaf_C : (leafSpaceCost q width : ℝ) ≤ C_E)
    (hBn_F : C_Bn ≤ C_F) (hCout_F : C_out ≤ C_F)
    (hrG_le : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r)
    (hBop_le : (Bop : ℝ) ≤ C_B * ((L : ℝ) + 2) ^ P_B)
    (hR : (regionalEnergyMPOBond L q : ℝ) ^ 2 ≤ C_B * ((L : ℝ) + 2) ^ P_B)
    (hs_le : (s : ℝ) ≤ C_s * ((L : ℝ) + 2) ^ (p_r + 1))
    (hτ_le : (τ : ℝ) ≤ C_τ * ((L : ℝ) + 2) ^ 2)
    (hBout_le : (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12))
    (hDref_le : (Dref : ℝ) ≤ (C_r ^ 2 * C_ref0) * ((L : ℝ) + 2) ^ ((2 * p_r : ℝ) + 1))
    (hxi_eq : xi = 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)))
    (hc_eq : c = Nat.clog D s) (hc_le : c + 1 ≤ L + rG + 10) :
    ((max 1 L * energyEstimateCost L q D Bop (D * s) (dgTreeNodeBond q width D s xi) +
      dgAlgorithmCostBound L q width D Bop c s τ xi Bout : ℕ) : ℝ) ≤
      (17 * C_B ^ 3 * C_E ^ 40 + 6 * C_E ^ 10 * C_F ^ 3) *
        ((L : ℝ) + 2) ^ (3 * P_B + 40 * p_r + 6 * p_δ + 46) := by
  let C_Ds : ℝ := (D : ℝ) * C_s
  let C_s0 : ℝ := (D : ℝ) * C_s ^ 2
  let C_xi : ℝ := 1000 * (C_r ^ 2 * C_ref0)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hL)
  have hL2nn : (0 : ℝ) ≤ (L : ℝ) + 2 := by linarith only [hLpos]
  have hDs_le : ((D * s : ℕ) : ℝ) ≤ C_Ds * ((L : ℝ) + 2) ^ (p_r + 1) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg D)).trans_eq
      (by dsimp only [C_Ds]; ring)
  have hs0_le : (dgMacroSampleSize D c s 0 : ℝ) ≤ C_s0 * ((L : ℝ) + 2) ^ (2 * p_r + 2) := by
    have hnat : dgMacroSampleSize D c s 0 ≤ D * s ^ 2 := by
      dsimp only [dgMacroSampleSize]; rw [Nat.sub_zero, hc_eq]
      exact (merge_single_base_printed_node_bounds hD2 hs2).2.2.1
    have h1 : (dgMacroSampleSize D c s 0 : ℝ) ≤ (D : ℝ) * (s : ℝ) ^ 2 := by exact_mod_cast hnat
    have hs2p := pow_le_mul_add_two_pow (a := p_r + 1) (Nat.cast_nonneg s) hs_le 2
    rw [show 2 * (p_r + 1) = 2 * p_r + 2 by ring] at hs2p
    exact h1.trans ((mul_le_mul_of_nonneg_left hs2p (Nat.cast_nonneg D)).trans_eq
      (by dsimp only [C_s0]; ring))
  have hinv_xi : 1 / xi ≤ C_xi * ((L : ℝ) + 2) ^ (2 * p_r + 2) := by
    have hexp : ((L : ℝ) + 2) ^ ((2 * p_r : ℝ) + (1 : ℝ)) = ((L : ℝ) + 2) ^ (2 * p_r + 1) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have hDref_nat : (Dref : ℝ) ≤ (C_r ^ 2 * C_ref0) * ((L : ℝ) + 2) ^ (2 * p_r + 1) := by
      rwa [hexp] at hDref_le
    have hsq : Real.sqrt ((L : ℝ) + 1) ≤ 1 * ((L : ℝ) + 2) ^ 1 := by
      rw [one_mul, pow_one]
      exact Real.sqrt_le_iff.mpr ⟨hL2nn, by nlinarith only [Nat.cast_nonneg (α := ℝ) L]⟩
    have heq : 1 / xi = 1000 * ((Dref : ℝ) * Real.sqrt ((L : ℝ) + 1)) := by
      rw [hxi_eq, one_div_one_div, mul_assoc]
    rw [heq]
    have h1 := mul_le_mul_add_two_pow (a := 2 * p_r + 1) (b := 1)
      (mul_nonneg (sq_nonneg C_r) hCref0.le) (Real.sqrt_nonneg _) hDref_nat hsq
    calc 1000 * ((Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
        ≤ 1000 * (C_r ^ 2 * C_ref0 * 1 * ((L : ℝ) + 2) ^ (2 * p_r + 1 + 1)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = C_xi * ((L : ℝ) + 2) ^ (2 * p_r + 2) := by
          rw [show 2 * p_r + 1 + 1 = 2 * p_r + 2 by ring]; dsimp only [C_xi]; ring
  have hxi0 : (0 : ℝ) ≤ 1 / xi := by rw [hxi_eq, one_div_one_div]; positivity
  have hCDs0 : 0 ≤ C_Ds := mul_nonneg (Nat.cast_nonneg D) (by linarith only [hCs1])
  have hCs00 : 0 ≤ C_s0 := mul_nonneg (Nat.cast_nonneg D) (sq_nonneg C_s)
  obtain ⟨hBn1, hBn_poly, hBl_poly⟩ := dgTree_node_and_loop_bonds_le_poly hq hCDs0 hCs00 hxi0
    hDs_le hs0_le hinv_xi hCBn_qw hCBn_tr hCBl_l hCBl_r
  have hc1_le : ((c + 1 : ℕ) : ℝ) ≤ (C_r + 11) * ((L : ℝ) + 2) ^ (p_r + 1) := by
    have h0 : ((c + 1 : ℕ) : ℝ) ≤ (L : ℝ) + (rG : ℝ) + 10 := by exact_mod_cast hc_le
    have h2 : (L : ℝ) + 10 ≤ 11 * ((L : ℝ) + 2) ^ (p_r + 1) :=
      (show (L : ℝ) + 10 ≤ 11 * ((L : ℝ) + 2) ^ 1 by rw [pow_one]; linarith only [hLpos]).trans
        (mul_le_mul_of_nonneg_left (pow_add_two_mono (Nat.le_add_left 1 p_r)) (by norm_num))
    have h3 : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ (p_r + 1) :=
      hrG_le.trans
        (mul_le_mul_of_nonneg_left (pow_add_two_mono (Nat.le_succ p_r)) (by linarith only [hCr]))
    linarith only [h0, h2, h3]
  have hrest := dgAlgorithmCostBound_assemble_poly hL hD2 hCB1 hCE1 hCF1 hq2_C hD_C hCr_C hDs_C
    hD2s0_C hBn_C hBl_C hτ_C hleaf_C hBn_F hCout_F hBn1 hc1_le hDs_le hs0_le hBn_poly hBl_poly
    hBop_le hτ_le hBout_le
  have hCE0 : 0 ≤ C_E := by linarith only [hCE1]
  have hE1 : 1 ≤ C_E * ((L : ℝ) + 2) ^ (p_r + 1) := le_mul_add_two_pow_of_const hCE0 hCE1
  have henergy : ((max 1 L * energyEstimateCost L q D Bop (D * s)
      (dgTreeNodeBond q width D s xi) : ℕ) : ℝ) ≤
        5 * (C_B * ((L : ℝ) + 2) ^ P_B) ^ 3 * (C_E * ((L : ℝ) + 2) ^ (p_r + 1)) ^ 35 := by
    refine max_mul_energyEstimateCost_le_mul_pow hE1
      (le_mul_add_two_pow_of_const (by linarith only [hCB1]) hCB1) ?_
      (le_mul_add_two_pow_of_const hCE0 (le_trans ?_ hq2_C))
      (le_mul_add_two_pow_of_const hCE0 hD_C)
      (hDs_le.trans (mul_le_mul_of_nonneg_right hDs_C (by positivity))) ?_ hBop_le hR
    · calc (L : ℝ) ≤ 1 * ((L : ℝ) + 2) ^ 1 := by rw [one_mul, pow_one]; linarith only []
        _ ≤ _ := mul_le_mul hCE1 (pow_add_two_mono (Nat.le_add_left 1 p_r)) (by positivity) hCE0
    · exact_mod_cast (show q ≤ q ^ 2 + 2 by nlinarith only)
    · refine hBn_poly.trans ?_
      rw [mul_pow, ← pow_mul, show (p_r + 1) * 6 = 6 * p_r + 6 by ring]
      exact mul_le_mul_of_nonneg_right (hBn_C.trans (le_self_pow₀ hCE1 (by decide)))
        (by positivity)
  have henergy' : 5 * (C_B * ((L : ℝ) + 2) ^ P_B) ^ 3 *
      (C_E * ((L : ℝ) + 2) ^ (p_r + 1)) ^ 35 ≤
        5 * C_B ^ 3 * C_E ^ 40 * ((L : ℝ) + 2) ^ (3 * P_B + 40 * p_r + 6 * p_δ + 46) := by
    have hCB0 : 0 ≤ C_B := by linarith only [hCB1]
    calc _ = 5 * C_B ^ 3 * C_E ^ 35 * ((L : ℝ) + 2) ^ (3 * P_B + 35 * p_r + 35) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hCE1 (by decide))
          (by positivity)) (pow_add_two_mono (by omega)) (by positivity) (by positivity)
  rw [Nat.cast_add]
  linarith only [henergy, henergy', hrest]

/-- **Simultaneous polynomial `n^{Õ(γ⁻²)}` cost and output-bond bound for `dgAlgorithmProgram`.**
Proves that at `w = min 1 (γ / 4)`, `etaLD = 3 w`, and `β = 1 / L²`:
- `P_cost = 3 ⌈110 ℓ² log q⌉₊ + 40 p_r + 6 p_δ + 46` satisfies
  `P_cost ≤ 7 × 10²⁹ * ((1 + 4 / γ)² * log q * S⁴ + p_r + p_δ + 1)`;
- `Bout ≤ C_out * (L + 2)^{6 p_r + 2 p_δ + 12}`; and
- the cost of the energy estimates and `dgAlgorithmCostBound` is together at most
  `C_cost * (L + 2)^{P_cost}`, uniformly over all `L ≥ 2`, `rG`, and `δ`.

ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818). -/
theorem dgAlgorithmCostBound_le_poly {K' γ C_r C_δ : ℝ} {q p_r p_δ : ℕ}
    (hK' : 0 < K') (hq : 2 ≤ q) (hγ : 0 < γ) (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) :
    let w := min (1 : ℝ) (γ / 4)
    let etaLD := 3 * w
    let S := fourthOrderLogScale q w etaLD
    let ell := softLDTreeEll q w etaLD
    let D := softLDGenerateCount q w etaLD
    let P_B := Nat.ceil (110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ))
    let P_cost := 3 * P_B + 40 * p_r + 6 * p_δ + 46
    (P_cost : ℝ) ≤
        (7e29 : ℝ) * ((1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 + (p_r : ℝ) + (p_δ : ℝ) + 1) ∧
      ∃ C_out C_cost : ℝ, 0 < C_out ∧ 0 < C_cost ∧
        ∀ (L rG : ℕ) (δ : ℝ), 2 ≤ L → 1 ≤ rG →
          (rG : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r →
          0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
          let Bop := softLDGenerateMPOBond L q w etaLD
          let Dref := dgReferenceBond K' L q rG γ (1 / 10000)
          let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
          let beta' := (1 / (L : ℝ) ^ 2) / ((L : ℝ) + (rG : ℝ) + 10)
          let s := Nat.ceil (4096 * (rG : ℝ) *
            (1 + Real.log (rG : ℝ) + Real.log (D : ℝ) + Real.log (1 / beta')))
          let c := Nat.clog D s
          let delta' := dgStep3TargetCloseness δ γ L
          let τ := ldAffineRefinementSteps L γ 0 (γ / 2) delta'
          let Bout := dgAffineRefinementOutputBond K' L q (D * s) rG γ δ
          (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (6 * p_r + 2 * p_δ + 12) ∧
            ((max 1 L * energyEstimateCost L q D Bop (D * s) (dgTreeNodeBond q 1 D s xi) +
              dgAlgorithmCostBound L q 1 D Bop c s τ xi Bout : ℕ) : ℝ) ≤
              C_cost * ((L : ℝ) + 2) ^ P_cost := by
  intro w etaLD S ell D P_B P_cost
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have heta0 : 0 ≤ etaLD := by dsimp only [etaLD]; positivity
  have hD2 : 2 ≤ D := (softLDTree_parameter_summary (L := 2) hq hw heta0).2.2.1
  have hD20 : 20 ^ 20 ≤ D := softLDTree_count_ge_pow_twenty hq hw heta0
  obtain ⟨_, C_B0, hCB01, hBop_poly0⟩ := softLDGenerateMPOBond_dg_le_poly hq hγ
  have hPB : 60 * Real.log (q : ℝ) ≤ P_B := by
    have hell : (1 : ℝ) ≤ (ell : ℝ) ^ 2 := one_le_pow₀ (by
      exact_mod_cast (show 1 ≤ ell from le_trans (by decide)
        (softLDTree_parameter_summary (L := 2) hq hw heta0).1))
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    exact le_trans (by nlinarith only [hell, hlogq]) (Nat.le_ceil _)
  obtain ⟨C_B, hCB1, hBop_poly, hR_poly⟩ : ∃ C_B : ℝ, 1 ≤ C_B ∧
      (∀ L : ℕ, (softLDGenerateMPOBond L q w etaLD : ℝ) ≤ C_B * ((L : ℝ) + 2) ^ P_B) ∧
      ∀ L : ℕ, (regionalEnergyMPOBond L q : ℝ) ^ 2 ≤ C_B * ((L : ℝ) + 2) ^ P_B :=
    ⟨max C_B0 (Real.exp (320 * Real.log (q : ℝ))), hCB01.trans (le_max_left _ _),
      fun L ↦ (hBop_poly0 L).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun L ↦ (sq_regionalEnergyMPOBond_le hPB).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  obtain ⟨C_s, C_τ, C_out, hCs1, hCτ1, hCout1, hstep3_poly⟩ :=
    dgTree_step3_bout_le_poly (K' := K') (γ := γ) (C_r := C_r) (C_δ := C_δ) (q := q)
      (p_r := p_r) (p_δ := p_δ) hK' hq hγ hCr hCδ
  obtain ⟨C_ref0, hCref0_pos, href0_poly⟩ := dg_reference_bond_le_rpow (K := K') (γ := γ)
    (C_r := C_r) (C_ε := 10000) (α := 1) (q := q) (p_r := p_r) (p_ε := 0)
    hK' (by omega) hγ hCr (by norm_num) zero_lt_one
  have hPcost_le := dgAlgorithmCostDegree_le (q := q) (p_r := p_r) (p_δ := p_δ) hq hγ
  obtain ⟨C_Bn, hCBn_qw, hCBn_tr⟩ : ∃ C_Bn : ℝ,
      ((q ^ 1 : ℕ) : ℝ) ≤ C_Bn ∧
      ((D : ℝ) * C_s) * (((D : ℝ) * C_s) * (1000 * (C_r ^ 2 * C_ref0)) ^ 2 + 1) ≤ C_Bn :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C_Bl, hCBl_l, hCBl_r⟩ : ∃ C_Bl : ℝ,
      ((D : ℝ) * C_s) ^ 2 * C_Bn ≤ C_Bl ∧
      ((D : ℝ) * ((D : ℝ) * C_s ^ 2)) *
        ((D : ℝ) * ((D : ℝ) * C_s ^ 2) * (1000 * (C_r ^ 2 * C_ref0)) ^ 2 + 1) ≤ C_Bl :=
    ⟨max _ _, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C_E, hCE1, hq2_C, hD_C, hCr_C, hDs_C, hD2s0_C, hBn_C, hBl_C, hτ_C, hleaf_C⟩ :
      ∃ C_E : ℝ, 1 ≤ C_E ∧ ((q ^ 2 + 2 : ℕ) : ℝ) ≤ C_E ∧ (D : ℝ) ≤ C_E ∧ C_r + 11 ≤ C_E ∧
        (D : ℝ) * C_s ≤ C_E ∧ (D : ℝ) ^ 2 * ((D : ℝ) * C_s ^ 2) ≤ C_E ∧ C_Bn ≤ C_E ∧
        C_Bl ≤ C_E ∧ C_τ ≤ C_E ∧ (leafSpaceCost q 1 : ℝ) ≤ C_E := by
    refine ⟨max (max (max ((q ^ 2 + 2 : ℕ) : ℝ) (D : ℝ))
        (max (C_r + 11) (max ((D : ℝ) * C_s) ((D : ℝ) ^ 2 * ((D : ℝ) * C_s ^ 2)))))
      (max (max C_Bn C_Bl) (max C_τ (max (leafSpaceCost q 1 : ℝ) 1))), ?_⟩
    exact ⟨le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))),
      le_max_of_le_left (le_max_of_le_left (le_max_left _ _)),
      le_max_of_le_left (le_max_of_le_left (le_max_right _ _)),
      le_max_of_le_left (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))),
      le_max_of_le_right (le_max_of_le_left (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_left (le_max_right _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))⟩
  obtain ⟨C_F, hCF1, hBn_F, hCout_F⟩ : ∃ C_F : ℝ, 1 ≤ C_F ∧ C_Bn ≤ C_F ∧ C_out ≤ C_F :=
    ⟨max C_Bn C_out, le_trans hCout1 (le_max_right _ _), le_max_left _ _, le_max_right _ _⟩
  have hCcost_pos : 0 < 17 * C_B ^ 3 * C_E ^ 40 + 6 * C_E ^ 10 * C_F ^ 3 :=
    add_pos
      (mul_pos (mul_pos (by norm_num) (pow_pos (by linarith only [hCB1]) 3))
        (pow_pos (by linarith only [hCE1]) 40))
      (mul_pos (mul_pos (by norm_num) (pow_pos (by linarith only [hCE1]) 10))
        (pow_pos (by linarith only [hCF1]) 3))
  refine ⟨hPcost_le, C_out, 17 * C_B ^ 3 * C_E ^ 40 + 6 * C_E ^ 10 * C_F ^ 3,
    by linarith only [hCout1], hCcost_pos, ?_⟩
  intro L rG δ hL hrG1 hrG hδ0 hδ1 hδinv Bop Dref xi beta' s c delta' τ Bout
  obtain ⟨hs_le, hτ_le, hBout_le⟩ := hstep3_poly L rG δ hL hrG1 hrG hδ0 hδ1 hδinv
  have hrG_le : (rG : ℝ) ≤ C_r * ((L : ℝ) + 2) ^ p_r :=
    hrG.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) p_r)
      (by linarith only [hCr]))
  have hbeta0 : (0 : ℝ) < 1 / (L : ℝ) ^ 2 := by positivity
  have hbeta1 : (1 : ℝ) / (L : ℝ) ^ 2 < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1 < L ^ 2 by nlinarith only [hL]))
  obtain ⟨hbeta'0, hbeta'1, hc_le, _, _⟩ :=
    clog_add_one_mul_sub_beta_le hD20 hrG1 hbeta0 hbeta1 (dg_log_inv_beta_le hL)
  have hs2 : 2 ≤ s :=
    two_le_uniform_sample_size (le_trans (by decide : 1 ≤ 2) hD2) hrG1 hbeta'0 hbeta'1.le
  exact ⟨hBout_le, dgAlgorithmCostBound_le_poly_of_bounds hL hq hD2 hs2 hCr hCs1 hCref0_pos
    hCB1 hCE1 hCF1 hCBn_qw hCBn_tr hCBl_l hCBl_r hq2_C hD_C hCr_C hDs_C hD2s0_C hBn_C hBl_C
    hτ_C hleaf_C hBn_F hCout_F hrG_le (hBop_poly L) (hR_poly L) hs_le hτ_le hBout_le
    (href0_poly L rG (1 / 10000) hL hrG1 hrG_le (by norm_num) (by norm_num) (by norm_num)).2
    rfl rfl hc_le⟩

end DegenerateGroundCostBounds

end TNLean.MPS.AreaLaw.ALVV
