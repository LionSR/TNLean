/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.DegenerateGround.DGAffineFilterRefinement
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.DGTreeProgram
public import TNLean.Algebra.PolyGrowth
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.MergeRounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The polynomial cost of the algorithm for gapped degenerate ground spaces

The bond dimension of the output and the declared cost of `dgAlgorithmProgram`, with its energy
estimates, are polynomial in the length `L` of the chain, with explicit exponents and one constant
for all instances (`dgAlgorithmCostBound_le_poly`).

The instances form a type `DGCostData`. Each parameter has an explicit growth degree in `L + 2`
uniformly on it, and the cost is a polynomial in the parameters, whose degree is computed from
theirs (`isPolyBigO_dgAlgorithm_cost`).

**Scope restriction (cost model):** bounds apply to declared textbook polynomial query costs in
exact arithmetic rather than bit-level running time; see `docs/paper-gaps/alvv16_cost_model.tex`.

Source: ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818).
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section EnergyOperators

/-- **Polynomial `n^{Õ(γ⁻²)}` MPO bond bound for fourth-order soft-`Generate` in the gapped
regime (`w = min 1 (γ / 4)`, `etaLD = 3 w`).** Proves `Bop ≤ C_B * (L + 2)^{P_B}` with explicit
degree `P_B = ⌈110 ℓ² log q⌉₊ ≤ 2 × 10²⁹ * (1 + 4 / γ)² * log q * S⁴`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:alg1`. -/
theorem softLDGenerateMPOBond_dg_le_poly {q : ℕ} {γ : ℝ} (hq : 2 ≤ q) (hγ : 0 < γ) :
    let w := min (1 : ℝ) (γ / 4)
    let etaLD := 3 * w
    let S := fourthOrderLogScale q w etaLD
    let ell := softLDTreeEll q w etaLD
    let P_B := Nat.ceil (110 * (ell : ℝ) ^ 2 * Real.log (q : ℝ))
    (P_B : ℝ) ≤ (2e29 : ℝ) * (1 + 4 / γ) ^ 2 * Real.log (q : ℝ) * S ^ 4 ∧
      ∃ C_B : ℝ, 1 ≤ C_B ∧
        ∀ L : ℕ, (softLDGenerateMPOBond L q w etaLD : ℝ) ≤ C_B * ((L : ℝ) + 2) ^ P_B := by
  intro w etaLD S ell P_B
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have hw1 : w ≤ 1 := min_le_left 1 (γ / 4)
  have hg : min w 1 = w := min_eq_left hw1
  have heta0 : 0 ≤ etaLD := by positivity
  have hS20 : 20 ≤ S := by
    simpa only [hg] using (softLDTree_scalar_calibration hq hw heta0).2.2.2.1
  have hq2 : (1 / 2 : ℝ) ≤ Real.log q := by
    have h := Real.log_le_log two_pos (by exact_mod_cast hq : (2 : ℝ) ≤ q)
    linarith only [h, Real.log_two_gt_d9]
  have hX : 1 ≤ 1 + 4 / γ := le_add_of_nonneg_right (by positivity)
  have hinvw : 1 / w ≤ 1 + 4 / γ := by
    rcases min_choice (1 : ℝ) (γ / 4) with h | h <;> dsimp only [w] <;> rw [h]
    · simpa only [div_one] using hX
    · rw [one_div_div]; linarith only
  have hS1 : 1 ≤ S := le_trans (by norm_num) hS20
  have hell : (ell : ℝ) ≤ 37e12 * S ^ 2 * (1 + 4 / γ) := by
    calc (ell : ℝ) ≤ 1000000000000 * (etaLD + 3) ^ 2 * S ^ 2 / w + 1 := by
          dsimp only [ell, softLDTreeEll, S]
          rw [hg]
          exact (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 1000000000000 * (3 * 1 + 3) ^ 2 * S ^ 2 * (1 + 4 / γ) +
            1e12 * (S ^ 2 * (1 + 4 / γ)) := by
          rw [div_eq_mul_one_div]
          have h := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hS1) hX
          gcongr
          · exact mul_le_mul_of_nonneg_left hw1 zero_le_three
          · linarith only [h]
      _ = _ := by ring
  refine ⟨?_, Real.exp (1111 * (ell : ℝ) ^ 2 * S * Real.log q), Real.one_le_exp (by positivity),
    fun L ↦ ?_⟩
  · calc (P_B : ℝ) ≤ 110 * (ell : ℝ) ^ 2 * Real.log q + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 110 * (37e12 * S ^ 2 * (1 + 4 / γ)) ^ 2 * Real.log q +
            2 * ((1 + 4 / γ) ^ 2 * Real.log q * S ^ 4) := by
          have h1 := one_le_pow₀ (n := 2) hX
          have h2 := one_le_pow₀ (n := 4) hS1
          have h3 : 1 * (1 / 2) * 1 ≤ (1 + 4 / γ) ^ 2 * Real.log q * S ^ 4 := by gcongr
          gcongr
          linarith only [h3]
      _ = (110 * 37e12 ^ 2 + 2) * ((1 + 4 / γ) ^ 2 * Real.log q * S ^ 4) := by ring
      _ ≤ 2e29 * ((1 + 4 / γ) ^ 2 * Real.log q * S ^ 4) := by gcongr; norm_num
      _ = _ := by ring
  · have hsum : (softLDGenerateMPOBond L q w etaLD : ℝ) ≤ _ :=
      (softLDTree_parameter_summary (L := L) hq hw heta0).2.2.2.2.2.2.2
    rw [hg] at hsum
    have hlogL : 0 ≤ Real.log ((L : ℝ) + 2) :=
      Real.log_nonneg (by linarith only [L.cast_nonneg (α := ℝ)])
    refine hsum.trans ?_
    calc _
        = Real.exp (1111 * (ell : ℝ) ^ 2 * S * Real.log q +
            110 * (ell : ℝ) ^ 2 * Real.log q * Real.log ((L : ℝ) + 2)) := by
          congr 1; dsimp only [S, ell]; ring
      _ ≤ Real.exp (1111 * (ell : ℝ) ^ 2 * S * Real.log q + P_B * Real.log ((L : ℝ) + 2)) := by
          gcongr; exact Nat.le_ceil _
      _ = _ := by rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by positivity)]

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

end EnergyOperators

/-- The data of the algorithm for a gapped degenerate ground space on which the constants in its
cost do not depend: the length `L`, the bound `r` of the ground-space dimension and the accuracy
`δ`, with `r` and `1 / δ` polynomial in `L`. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.1
(`t:alg1`, lines 1777–1818). -/
structure DGCostData (C_r C_δ : ℝ) (p_r p_δ : ℕ) where
  /-- The length of the chain. -/
  L : ℕ
  /-- A bound of the dimension of the ground space. -/
  r : ℕ
  /-- The accuracy. -/
  δ : ℝ
  two_le_L : 2 ≤ L
  one_le_r : 1 ≤ r
  r_le : (r : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r
  δ_pos : 0 < δ
  δ_inv_le : 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ

namespace DGCostData

variable {C_r C_δ : ℝ} {p_r p_δ : ℕ}

local notation "𝒫" => DGCostData C_r C_δ p_r p_δ

/-- The scale `L + 2` of the cost. -/
def scale (p : 𝒫) : ℝ := (p.L : ℝ) + 2

theorem one_le_scale (p : 𝒫) : 1 ≤ p.scale :=
  one_le_two.trans (le_add_of_nonneg_left p.L.cast_nonneg)

theorem isPolyBigO_L : IsPolyBigO scale 1 fun p : 𝒫 ↦ (p.L : ℝ) :=
  .of_le one_le_scale 1 (fun p ↦ p.L.cast_nonneg) fun p ↦ by
    rw [one_mul, pow_one]; exact le_add_of_nonneg_right zero_le_two

theorem r_le_scale (hCr : 0 ≤ C_r) (p : 𝒫) : (p.r : ℝ) ≤ C_r * p.scale ^ p_r :=
  p.r_le.trans (by dsimp only [scale]; gcongr; norm_num)

/-- A reference bond dimension at accuracy `ε`, with `1 / ε` polynomial in the length, has degree
`2 p_r + 1`, and so the trimming radius `1 / (z Dref √(L + 1))` has inverse of degree
`c + 2 p_r + 2` if `z` has degree `c`. -/
theorem isPolyBigO_trimRadius_inv {K γ : ℝ} {q a c : ℕ} (hK : 0 < K) (hq : 1 ≤ q) (hγ : 0 < γ)
    (hCr : 1 ≤ C_r) {ε z : 𝒫 → ℝ} (hε0 : ∀ p, 0 < ε p) (hε1 : ∀ p, ε p ≤ 1)
    (hε : IsPolyBigO scale a fun p ↦ 1 / ε p) (hz : IsPolyBigO scale c z) :
    IsPolyBigO scale (c + 2 * p_r + 2) fun p ↦
      z p * (dgReferenceBond K p.L q p.r γ (ε p) : ℝ) * Real.sqrt ((p.L : ℝ) + 1) := by
  have hX := one_le_scale (C_r := C_r) (C_δ := C_δ) (p_r := p_r) (p_δ := p_δ)
  obtain ⟨C_ε, hCε, hε⟩ := hε.exists_le hX
  obtain ⟨C, hC, href⟩ := dg_reference_bond_le_rpow (p_r := p_r) hK hq hγ hCr hCε zero_lt_one
  have hD : IsPolyBigO scale (2 * p_r + 1)
      fun p : 𝒫 ↦ (dgReferenceBond K p.L q p.r γ (ε p) : ℝ) :=
    .of_le hX (C_r ^ 2 * C) (fun _ ↦ Nat.cast_nonneg _) fun p ↦
      (href p.L p.r (ε p) p.two_le_L p.one_le_r (p.r_le_scale (zero_le_one.trans hCr))
        (hε0 p) (hε1 p) (hε p)).2.trans_eq (by
          rw [← Real.rpow_natCast _ (2 * p_r + 1)]; push_cast; rfl)
  have hL := (isPolyBigO_L (C_r := C_r) (C_δ := C_δ) (p_r := p_r) (p_δ := p_δ)).add_const hX 1
  have hs := hL.sqrt fun p ↦ le_add_of_nonneg_left p.L.cast_nonneg
  poly_growth

/-- The sample size has degree `p_r + 1`, for every exponent `m` of the failure probability.
Supporting ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`). -/
theorem isPolyBigO_sampleSize (hCr : 0 ≤ C_r) {m : ℕ} (hm : 1 ≤ m) (D : ℕ) :
    IsPolyBigO scale (p_r + 1) fun p : 𝒫 ↦ (⌈4096 * (p.r : ℝ) * (1 + Real.log (p.r : ℝ) +
      Real.log (D : ℝ) +
      Real.log (1 / ((1 / (p.L : ℝ) ^ (m + 1)) / ((m * (p.L + p.r + 10) : ℕ) : ℝ))))⌉₊ : ℝ) := by
  have hX := one_le_scale (C_r := C_r) (C_δ := C_δ) (p_r := p_r) (p_δ := p_δ)
  have hL := isPolyBigO_L (C_r := C_r) (C_δ := C_δ) (p_r := p_r) (p_δ := p_δ)
  have hr : IsPolyBigO scale p_r fun p : 𝒫 ↦ (p.r : ℝ) :=
    .of_le hX C_r (fun p ↦ p.r.cast_nonneg) (r_le_scale hCr)
  have h1 := hr.log hX fun p ↦ by exact_mod_cast p.one_le_r
  have hb : IsPolyBigO scale (p_r + 1 + (m + 1)) fun p : 𝒫 ↦
      ((m * (p.L + p.r + 10) : ℕ) : ℝ) * (p.L : ℝ) ^ (m + 1) := by
    push_cast
    poly_growth
  have h2 := hb.log hX fun p ↦ one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
    (one_le_pow₀ (by exact_mod_cast one_le_two.trans p.two_le_L))
  simp only [div_div_eq_mul_div, div_one, one_mul]
  poly_growth

/-- The closeness `δ'` of Step 3. -/
noncomputable abbrev closeness (γ : ℝ) (p : 𝒫) : ℝ := dgStep3TargetCloseness p.δ γ p.L

/-- The error `ζ` allowed in each trimming of Step 3. -/
noncomputable abbrev budget (γ : ℝ) (p : 𝒫) : ℝ :=
  ldAffinePerStepBudget p.L γ 0 (γ / 2) (p.closeness γ)

/-- The number of steps and the inverse error per step of the refinement. Supporting ALVV,
arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.1 (`t:alg1`). -/
theorem isPolyBigO_refinement {γ : ℝ} (hγ : 0 < γ) (hCδ : 1 ≤ C_δ) :
    IsPolyBigO scale 2 (fun p : 𝒫 ↦
        (ldAffineRefinementSteps p.L γ 0 (γ / 2) (p.closeness γ) : ℝ)) ∧
      IsPolyBigO scale (p_δ + 3) (fun p : 𝒫 ↦ 1 / p.budget γ) ∧
      ∀ p : 𝒫, 0 < p.budget γ ∧ p.budget γ ≤ 1 := by
  have hX := one_le_scale (C_r := C_r) (C_δ := C_δ) (p_r := p_r) (p_δ := p_δ)
  have hL := isPolyBigO_L (C_r := C_r) (C_δ := C_δ) (p_r := p_r) (p_δ := p_δ)
  have hd0 (p : 𝒫) : 0 < p.closeness γ := by
    have := p.δ_pos
    dsimp only [closeness, dgStep3TargetCloseness]; positivity
  have hd1 (p : 𝒫) : p.closeness γ ≤ 1 / 2 := min_le_left _ _
  have hd : IsPolyBigO scale (p_δ + 1) fun p : 𝒫 ↦ 1 / p.closeness γ :=
    .of_le hX _ (fun p ↦ (one_div_pos.mpr (hd0 p)).le) fun p ↦
      inv_dgStep3TargetCloseness_le_poly hγ hCδ p.δ_pos p.δ_inv_le
  have hlog : IsPolyBigO scale 1 fun p : 𝒫 ↦ Real.log (4 * (1 / p.closeness γ)) :=
    ((IsPolyBigO.const 4).mul hd).log hX fun p ↦ by
      rw [mul_one_div, one_le_div (hd0 p)]; linarith only [hd1 p]
  have hτ : IsPolyBigO scale 2 fun p : 𝒫 ↦
      (ldAffineRefinementSteps p.L γ 0 (γ / 2) (p.closeness γ) : ℝ) := by
    simp only [ldAffineRefinementSteps, affineFilterScale, div_eq_mul_inv _ (2 * (γ / 2 - 0)),
      div_eq_mul_one_div (4 : ℝ)]
    push_cast
    poly_growth
  have heq (p : 𝒫) : 1 / p.budget γ =
      256 * (ldAffineRefinementSteps p.L γ 0 (γ / 2) (p.closeness γ) : ℝ) *
        (1 / p.closeness γ) := by
    simp [budget, ldAffinePerStepBudget, ldAffineAmplificationBound, div_eq_mul_inv]
  refine ⟨hτ, by simp only [heq]; poly_growth, fun p ↦ ?_⟩
  have h1 : 1 ≤ 1 / p.budget γ := by
    have h2 : (1 : ℝ) ≤ ldAffineRefinementSteps p.L γ 0 (γ / 2) (p.closeness γ) := by
      exact_mod_cast le_max_left 1 _
    have h3 := (one_le_div (hd0 p)).mpr ((hd1 p).trans one_half_lt_one.le)
    rw [heq]
    exact one_le_mul_of_one_le_of_one_le (by linarith only [h2]) h3
  have h0 := one_div_pos.mp (zero_lt_one.trans_le h1)
  exact ⟨h0, (one_le_div h0).mp h1⟩

end DGCostData

/-- **The cost is a polynomial in the parameters.** Let `t ≥ 1` bound the degrees of the sample size
and of the number of rounds, `2 t` those of the first sample and of the inverse trimming radius, `P`
those of the bond dimension of the family and of the squared bond dimension of the energy operators,
and `F ≥ 6 t` that of the bond dimension of the output. Then the declared cost of the algorithm with
its energy estimates has degree at most `max (3 P + 40 t) (3 F + 10 t)`. Supporting ALVV,
arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818). -/
theorem isPolyBigO_dgAlgorithm_cost {ι : Type*} {X : ι → ℝ} (hX : ∀ i, 1 ≤ X i) (q D : ℕ)
    {t P F : ℕ} (ht : 1 ≤ t) (hF : 6 * t ≤ F) {L Bop c s τ Bout : ι → ℕ} {xi : ι → ℝ}
    (hL : IsPolyBigO X 1 fun i ↦ (L i : ℝ)) (hBop : IsPolyBigO X P fun i ↦ (Bop i : ℝ))
    (hR : IsPolyBigO X P fun i ↦ (regionalEnergyMPOBond (L i) q : ℝ) ^ 2)
    (hc : IsPolyBigO X t fun i ↦ (c i : ℝ)) (hs : IsPolyBigO X t fun i ↦ (s i : ℝ))
    (hs0 : IsPolyBigO X (2 * t) fun i ↦ (dgMacroSampleSize D (c i) (s i) 0 : ℝ))
    (hxi : IsPolyBigO X (2 * t) fun i ↦ 1 / xi i) (hτ : IsPolyBigO X 2 fun i ↦ (τ i : ℝ))
    (hBout : IsPolyBigO X F fun i ↦ (Bout i : ℝ)) :
    IsPolyBigO X (max (3 * P + 40 * t) (3 * F + 10 * t)) fun i ↦
      ((max 1 (L i) * energyEstimateCost (L i) q D (Bop i) (D * s i)
          (dgTreeNodeBond q 1 D (s i) (xi i)) +
        dgAlgorithmCostBound (L i) q 1 D (Bop i) (c i) (s i) (τ i) (xi i) (Bout i) : ℕ) : ℝ) := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ι → ℕ, ∀ i, dgMacroSampleSize D (c i) (s i) 0 = s₀ i :=
    ⟨_, fun _ ↦ rfl⟩
  simp only [hs₀] at hs0
  obtain ⟨node, hnode_eq⟩ : ∃ node : ι → ℕ, ∀ i, dgTreeNodeBond q 1 D (s i) (xi i) = node i :=
    ⟨_, fun _ ↦ rfl⟩
  have hnode : IsPolyBigO X (6 * t) fun i ↦ (node i : ℝ) := by
    simp only [← hnode_eq, dgTreeNodeBond]
    push_cast
    poly_growth
  obtain ⟨loop, hloop_eq⟩ : ∃ loop : ι → ℕ, ∀ i, dgTreeLoopBond q 1 D (c i) (s i) (xi i) = loop i :=
    ⟨_, fun _ ↦ rfl⟩
  have hloop : IsPolyBigO X (8 * t) fun i ↦ (loop i : ℝ) := by
    simp only [← hloop_eq, dgTreeLoopBond, hnode_eq, hs₀]
    push_cast
    poly_growth
  simp only [energyEstimateCost, energyEstimateBond, applyWordFamilyCost, compressedEnergyCost,
    dgAlgorithmCostBound, dgMergeNodeCost, dgMacroStepCost, dgTreeWordImageBond, leafSpaceCost,
    applyAffineFilterCost, ritzExtractCost, mergeSubspacesCost, sampleSubspaceCost, generateMPOCost,
    collectiveTrimCost, hnode_eq, hloop_eq, hs₀]
  push_cast
  poly_growth

/-- **Simultaneous polynomial `n^{Õ(γ⁻²)}` cost and output-bond bound for `dgAlgorithmProgram`.**
Proves that at `w = min 1 (γ / 4)`, `etaLD = 3 w`, and `β = 1 / L ^ (m + 1)` for `m ≥ 1`:
- `P_cost = 3 ⌈110 ℓ² log q⌉₊ + 40 p_r + 6 p_δ + 46` satisfies
  `P_cost ≤ 7 × 10²⁹ * ((1 + 4 / γ)² * log q * S⁴ + p_r + p_δ + 1)`;
- `Bout ≤ C_out * (L + 2)^{6 p_r + 2 p_δ + 12}`; and
- the cost of the energy estimates and `dgAlgorithmCostBound` is together at most
  `C_cost * (L + 2)^{P_cost}`, uniformly over all `L ≥ 2`, `rG`, and `δ`.

ALVV, arXiv:1602.08828v2, Theorem 6.1 (`t:alg1`, lines 1777–1818). -/
theorem dgAlgorithmCostBound_le_poly {K' γ C_r C_δ : ℝ} {q p_r p_δ m : ℕ}
    (hK' : 0 < K') (hq : 2 ≤ q) (hm : 1 ≤ m) (hγ : 0 < γ) (hCr : 1 ≤ C_r) (hCδ : 1 ≤ C_δ) :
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
          0 < δ → 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ →
          let Bop := softLDGenerateMPOBond L q w etaLD
          let Dref := dgReferenceBond K' L q rG γ (1 / 10000)
          let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
          let beta' := (1 / (L : ℝ) ^ (m + 1)) / ((m * (L + rG + 10) : ℕ) : ℝ)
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
  let P := DGCostData C_r C_δ p_r p_δ
  have hX : ∀ p : P, 1 ≤ p.scale := DGCostData.one_le_scale
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  have heta0 : 0 ≤ etaLD := by dsimp only [etaLD]; positivity
  have hD2 : 2 ≤ D := (softLDTree_parameter_summary (L := 2) hq hw heta0).2.2.1
  let s (p : P) : ℕ := ⌈4096 * (p.r : ℝ) * (1 + Real.log (p.r : ℝ) + Real.log (D : ℝ) +
    Real.log (1 / ((1 / (p.L : ℝ) ^ (m + 1)) / ((m * (p.L + p.r + 10) : ℕ) : ℝ))))⌉₊
  have hs : IsPolyBigO DGCostData.scale (p_r + 1) fun p ↦ (s p : ℝ) :=
    DGCostData.isPolyBigO_sampleSize (zero_le_one.trans hCr) hm D
  obtain ⟨hτ, hζ, hζ01⟩ := DGCostData.isPolyBigO_refinement (C_r := C_r) (p_r := p_r)
    (p_δ := p_δ) hγ hCδ
  -- the trimming radii of the tree and of the refinement
  have hxi := DGCostData.isPolyBigO_trimRadius_inv (C_δ := C_δ) (p_r := p_r) (p_δ := p_δ) hK'
    (one_le_two.trans hq) hγ hCr (ε := fun _ ↦ 1 / 10000) (fun _ ↦ by norm_num)
    (fun _ ↦ by norm_num) (.const _) (.const 1000)
  have hxiR := DGCostData.isPolyBigO_trimRadius_inv hK' (one_le_two.trans hq) hγ hCr
    (fun p ↦ pow_pos (hζ01 p).1 2) (fun p ↦ pow_le_one₀ (hζ01 p).1.le (hζ01 p).2)
    (by simpa only [one_div_pow] using hζ.pow 2) hζ
  let xi (p : P) : ℝ :=
    1 / (1000 * (dgReferenceBond K' p.L q p.r γ (1 / 10000) : ℝ) * Real.sqrt ((p.L : ℝ) + 1))
  let Bout (p : P) : ℕ := dgAffineRefinementOutputBond K' p.L q (D * s p) p.r γ p.δ
  have hBout : IsPolyBigO DGCostData.scale (6 * p_r + 2 * p_δ + 12) fun p ↦ (Bout p : ℝ) := by
    have hinv : IsPolyBigO DGCostData.scale (2 * p_r + p_δ + 5) fun p : P ↦
        1 / dgAffineRefinementTrimRadius K' p.L q p.r γ p.δ :=
      (hxiR.of_abs_le fun p ↦ le_of_eq (by
        rw [dgAffineRefinementTrimRadius, one_div_div, mul_assoc, one_div_mul_eq_div]
        rfl)).mono hX (by omega)
    simp only [Bout, dgAffineRefinementOutputBond]
    push_cast
    poly_growth
  -- the bond dimensions of the operators
  obtain ⟨_, C_B, _, hBop⟩ := softLDGenerateMPOBond_dg_le_poly hq hγ
  have hPB : 60 * Real.log (q : ℝ) ≤ P_B := by
    have hell : (1 : ℝ) ≤ (ell : ℝ) ^ 2 := one_le_pow₀ (by
      exact_mod_cast (show 1 ≤ ell from le_trans (by decide)
        (softLDTree_parameter_summary (L := 2) hq hw heta0).1))
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    exact le_trans (by nlinarith only [hell, hlogq]) (Nat.le_ceil _)
  -- the rounds
  have hs2 (p : P) : 2 ≤ s p := by
    have hL1 : (1 : ℝ) ≤ p.L := by exact_mod_cast one_le_two.trans p.two_le_L
    have hM1 : (1 : ℝ) ≤ ((m * (p.L + p.r + 10) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    refine two_le_uniform_sample_size (one_le_two.trans hD2) p.one_le_r (by positivity) ?_
    exact div_le_one_of_le₀ ((div_le_one_of_le₀ (one_le_pow₀ hL1) (by positivity)).trans hM1)
      (by positivity)
  have hs0 : IsPolyBigO DGCostData.scale (2 * (p_r + 1)) fun p : P ↦
      (dgMacroSampleSize D (Nat.clog D (s p)) (s p) 0 : ℝ) := by
    have h : IsPolyBigO DGCostData.scale (2 * (p_r + 1)) fun p : P ↦ (D : ℝ) * (s p : ℝ) ^ 2 := by
      poly_growth
    refine h.of_abs_le fun p ↦ ?_
    rw [Nat.abs_cast, abs_of_nonneg (by positivity)]
    exact_mod_cast (merge_single_base_printed_node_bounds hD2 (hs2 p)).2.2.1
  have hc : IsPolyBigO DGCostData.scale (p_r + 1) fun p : P ↦ (Nat.clog D (s p) : ℝ) :=
    hs.of_abs_le fun p ↦ by
      rw [Nat.abs_cast, Nat.abs_cast]
      exact_mod_cast Nat.clog_le_of_le_pow (Nat.lt_pow_self hD2).le
  have hcost := isPolyBigO_dgAlgorithm_cost hX q D (P := P_B) (le_add_self : 1 ≤ p_r + 1)
    (by omega) DGCostData.isPolyBigO_L
    (.of_le hX C_B (fun _ ↦ Nat.cast_nonneg _) fun p ↦ hBop p.L)
    (.of_le hX _ (fun _ ↦ sq_nonneg _) fun p ↦ sq_regionalEnergyMPOBond_le hPB) hc hs hs0 (xi := xi)
    ((hxi.of_abs_le fun p ↦ le_of_eq (by simp only [xi, one_div_one_div])).mono hX (by omega))
    hτ hBout
  obtain ⟨C_out, hCout, hBout⟩ := hBout.exists_le hX
  obtain ⟨C_cost, hCcost, hcost⟩ := (hcost.mono hX (b := P_cost) (by omega)).exists_le hX
  exact ⟨dgAlgorithmCostDegree_le hq hγ, C_out, C_cost, zero_lt_one.trans_le hCout,
    zero_lt_one.trans_le hCcost, fun L rG δ hL hr1 hr hδ hδinv ↦
      ⟨hBout ⟨L, rG, δ, hL, hr1, hr, hδ, hδinv⟩, hcost ⟨L, rG, δ, hL, hr1, hr, hδ, hδinv⟩⟩⟩

end TNLean.MPS.AreaLaw.ALVV
