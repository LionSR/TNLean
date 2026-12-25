/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram

/-!
# The cost of the energy estimates

The merge tree computes, besides the spaces, an estimate of the least energy of every interval.
This module bounds the declared cost of these estimates over all merges, in the two regimes of
ALVV, arXiv:1602.08828v2: polynomially in the length of the chain for a gapped degenerate ground
space (Theorem 6.1, `t:alg1`), and by the cost of the rest of the program for low density
(Theorem 6.3, `t:alg2`).

## Main results

* `TNLean.MPS.AreaLaw.ALVV.sq_regionalEnergyMPOBond_le`
* `TNLean.MPS.AreaLaw.ALVV.max_mul_energyEstimateCost_le_mul_pow`
* `TNLean.MPS.AreaLaw.ALVV.exists_energyEstimateCost_add_ldAlgorithmCostBound_le_exp`

**Scope restriction (cost model):** the bounds are on declared costs in exact arithmetic; see
`docs/paper-gaps/alvv16_cost_model.tex`.
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

/-- The squared bond dimension of the energy operators is at most `q³²⁰ (L + 2)^P` once
`P ≥ 60 log q`. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`). -/
theorem sq_regionalEnergyMPOBond_le {L q P : ℕ} (hP : 60 * Real.log (q : ℝ) ≤ P) :
    (regionalEnergyMPOBond L q : ℝ) ^ 2 ≤
      Real.exp (320 * Real.log (q : ℝ)) * ((L : ℝ) + 2) ^ P := by
  have hlog : 0 ≤ Real.log ((L : ℝ) + 2) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) L])
  calc (regionalEnergyMPOBond L q : ℝ) ^ 2
      ≤ Real.exp ((30 * Real.log ((L : ℝ) + 2) + 160) * Real.log q) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) 2
    _ = Real.exp (320 * Real.log (q : ℝ) +
          60 * Real.log (q : ℝ) * Real.log ((L : ℝ) + 2)) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    _ ≤ Real.exp (320 * Real.log (q : ℝ) + P * Real.log ((L : ℝ) + 2)) := by gcongr
    _ = _ := by rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by positivity)]

/-- **The cost of all energy estimates in terms of the parameters.** If `L, q, D, d ≤ E`, the bond
dimension of the spaces is at most `E⁶`, and the bond dimension of the family and the squared bond
dimension of the energy operators are at most `B`, then the estimates at all merges cost at most
`5 B³ E³⁵`. Supporting ALVV, arXiv:1602.08828v2, Theorems 6.1 and 6.3. -/
theorem max_mul_energyEstimateCost_le_mul_pow {L q D Bop d b : ℕ} {E B : ℝ} (hE : 1 ≤ E)
    (hB : 1 ≤ B) (hL : (L : ℝ) ≤ E) (hq : (q : ℝ) ≤ E) (hD : (D : ℝ) ≤ E) (hd : (d : ℝ) ≤ E)
    (hb : (b : ℝ) ≤ E ^ 6) (hBop : (Bop : ℝ) ≤ B)
    (hR : (regionalEnergyMPOBond L q : ℝ) ^ 2 ≤ B) :
    ((max 1 L * energyEstimateCost L q D Bop d b : ℕ) : ℝ) ≤ 5 * B ^ 3 * E ^ 35 := by
  have hb' : ((max 1 b : ℕ) : ℝ) ≤ E ^ 6 := by
    rw [Nat.cast_max, Nat.cast_one]; exact max_le (one_le_pow₀ hE) hb
  have hL' : ((max 1 L : ℕ) : ℝ) ≤ E := by
    rw [Nat.cast_max, Nat.cast_one]; exact max_le hE hL
  have h {j k : ℕ} (hj : j ≤ 3) (hk : k ≤ 35) : B ^ j * E ^ k ≤ B ^ 3 * E ^ 35 :=
    mul_le_mul (pow_le_pow_right₀ hB hj) (pow_le_pow_right₀ hE hk) (by positivity)
      (by positivity)
  have h1 := h (j := 0) (k := 1) (by decide) (by decide)
  have h2 := h (j := 1) (k := 4) (by decide) (by decide)
  have h3 := h (j := 2) (k := 23) (by decide) (by decide)
  rw [Nat.cast_mul]
  simp only [energyEstimateCost, energyEstimateBond, applyWordFamilyCost, compressedEnergyCost,
    pow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
  calc _ ≤ E * (E * E ^ 2 * B + (1 + E * (E * E) * E * E ^ 2 * B ^ 2 * (E * E * E ^ 6) ^ 2) +
        (1 + E * E ^ 2 * B * (E * (E * E) * (B * (E * E * E ^ 6))) ^ 2 *
          (E * (E * E)) ^ 3)) := by gcongr
    _ = 2 * (B ^ 0 * E ^ 1) + B ^ 1 * E ^ 4 + B ^ 2 * E ^ 23 + B ^ 3 * E ^ 35 := by ring
    _ ≤ 5 * B ^ 3 * E ^ 35 := by linarith only [h1, h2, h3]

/-- The parameters of a low-density merge tree are at most its cost. Supporting ALVV,
arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`). -/
private theorem parameters_le_ldAlgorithmCostBound {L q width D Bop power s count τ : ℕ} {xi : ℝ}
    {Bout : ℕ} (hL : 1 ≤ L) (hq : 1 ≤ q) (hD : 1 ≤ D) (hBop : 1 ≤ Bop) (hcount : 1 ≤ count) :
    let T := ldAlgorithmCostBound L q width D Bop power s count τ xi Bout
    1 ≤ T ∧ L ≤ T ∧ q ≤ T ∧ D ≤ T ∧ Bop ≤ T ∧ count ≤ T ∧ ldTreeNodeBond q width count xi ≤ T := by
  intro T
  set b := ldTreeNodeBond q width count xi with hb
  have hT : mergeSubspacesCost L q count count b b + generateMPOCost L q D Bop ≤ T := by
    have h1 : mergeSubspacesCost L q count count b b + generateMPOCost L q D Bop ≤
        ldMergeNodeCost L q width D Bop power s count xi := by
      simp only [ldMergeNodeCost, ← hb]; omega
    refine h1.trans ((Nat.le_add_left _ (leafSpaceCost q width)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < max 1 L)).trans ?_))
    simp only [T, ldAlgorithmCostBound]; omega
  have hmono {a b c d e a' b' c' d' e' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c')
      (h4 : d ≤ d') (h5 : e ≤ e') : a * b * c * d * e ≤ a' * b' * c' * d' * e' := by gcongr
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
  have hBop2 : 1 ≤ Bop ^ 2 := Nat.one_le_pow _ _ hBop
  have hm2 : 1 ≤ (max 1 (max b b)) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  simp only [mergeSubspacesCost, generateMPOCost] at hT
  have hcL := hmono hcount hcount le_rfl hq hm2 (c := L)
  have hcq := hmono hcount hcount hL le_rfl hm2 (d := q)
  have hcc := hmono le_rfl hcount hL hq hm2 (a := count)
  have hcb := hmono hcount hcount hL hq
    ((le_max_left b b).trans ((le_max_right 1 _).trans (Nat.le_self_pow two_ne_zero _)))
  have hgD : D * 1 * 1 * 1 ≤ D * L * q ^ 2 * Bop ^ 2 := by gcongr
  have hgB : 1 * 1 * 1 * Bop ≤ D * L * q ^ 2 * Bop ^ 2 := by
    gcongr; exact Nat.le_self_pow two_ne_zero _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The energy estimates do not change the quasipolynomial order of the cost.** If the
low-density merge tree and the refinement cost at most `exp (C Q)` with `Q ≥ log (L + 2)`, then
together with the energy estimates they cost at most `exp (C' Q)`, where `C'` depends only on `C`
and `q`. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`, lines 1869–1878). -/
theorem exists_energyEstimateCost_add_ldAlgorithmCostBound_le_exp (q : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ C' : ℝ, C ≤ C' ∧ ∀ (L width D Bop power s count τ Bout : ℕ) (xi Q : ℝ),
      1 ≤ L → 1 ≤ q → 1 ≤ D → 1 ≤ Bop → 1 ≤ count → 1 ≤ Q → Real.log ((L : ℝ) + 2) ≤ Q →
      (ldAlgorithmCostBound L q width D Bop power s count τ xi Bout : ℝ) ≤ Real.exp (C * Q) →
      ((max 1 L * energyEstimateCost L q D Bop count (ldTreeNodeBond q width count xi) +
        ldAlgorithmCostBound L q width D Bop power s count τ xi Bout : ℕ) : ℝ) ≤
          Real.exp (C' * Q) := by
  set c := C + 380 * Real.log (q : ℝ)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hc : 0 < c := by positivity
  refine ⟨6 + 38 * c, by simp only [c]; linarith only [hC, hlogq], ?_⟩
  intro L width D Bop power s count τ Bout xi Q hL hq hD hBop hcount hQ hLQ hT
  obtain ⟨h1T, hLT, hqT, hDT, hBT, hcT, hbT⟩ := parameters_le_ldAlgorithmCostBound (s := s)
    (width := width) (power := power) (τ := τ) (xi := xi) (Bout := Bout) hL hq hD hBop hcount
  set T := ldAlgorithmCostBound L q width D Bop power s count τ xi Bout
  set E := Real.exp (c * Q)
  have hTE : (T : ℝ) ≤ E := hT.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by simp only [c]; linarith only [hlogq]) (by linarith only [hQ])))
  have hle {n : ℕ} (hn : n ≤ T) : (n : ℝ) ≤ E := (Nat.cast_le.mpr hn).trans hTE
  have hE : 1 ≤ E := by simpa using hle h1T
  have hR : (regionalEnergyMPOBond L q : ℝ) ^ 2 ≤ E := by
    calc (regionalEnergyMPOBond L q : ℝ) ^ 2
        ≤ Real.exp ((30 * Real.log ((L : ℝ) + 2) + 160) * Real.log q) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) 2
      _ = Real.exp ((60 * Real.log ((L : ℝ) + 2) + 320) * Real.log q) := by
          rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      _ ≤ E := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : (60 * Real.log ((L : ℝ) + 2) + 320) * Real.log q ≤
              (380 * Q) * Real.log q :=
            mul_le_mul_of_nonneg_right (by linarith only [hLQ, hQ]) hlogq
          have h2 : 0 ≤ C * Q := by positivity
          simp only [c]; linarith only [h1, h2]
  have henergy := max_mul_energyEstimateCost_le_mul_pow hE hE (hle hLT) (hle hqT) (hle hDT)
    (hle hcT) ((hle hbT).trans (le_self_pow₀ hE (by decide))) (hle hBT) hR
  have h6 : (6 : ℝ) ≤ Real.exp (6 * Q) :=
    (show (6 : ℝ) ≤ 6 * Q + 1 by linarith only [hQ]).trans (Real.add_one_le_exp _)
  rw [Nat.cast_add]
  calc _ ≤ 5 * E ^ 3 * E ^ 35 + E ^ 38 :=
        add_le_add henergy (hTE.trans (le_self_pow₀ hE (by decide)))
    _ = 6 * E ^ 38 := by ring
    _ ≤ Real.exp (6 * Q) * E ^ 38 := by gcongr
    _ = Real.exp ((6 + 38 * c) * Q) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring

end TNLean.MPS.AreaLaw.ALVV
