/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeProgram
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.LDTreeBasisEnvelopes
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.LDFilterTrimRefinement
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import QICLean.Spectral.LowEnergy.WindowExtraction

/-!
# The quasipolynomial cost of the ALVV low-density algorithm

The bond dimension of the output and the declared cost of the low-density algorithm, with its energy
estimates, are at most `exp (C Λ³ (log (Λ + 2))⁵)` for every scale `Λ` with `log (L + 2) ≤ Λ` and
`log (L + 2) / μ ≤ Λ`, with one constant `C` for all instances (`ldAlgorithm_cost_le_quasipoly`).

The constant is not computed. The instances form a type `LDCostData`; each parameter is shown to be
at most `exp (O(Λ))`, `exp (O(Λ²))` or `exp (O(Λ³ (log (Λ + 2))⁵))` uniformly on it, and the cost is
a polynomial in the parameters (`isExpBigO_ldAlgorithm_cost`).

**Scope restriction (cost model):** the bounds are on declared costs in exact arithmetic, not on the
running time of an implementation; see `docs/paper-gaps/alvv16_cost_model.tex`.

Source: ALVV, arXiv:1602.08828v2, Figure `fig:algo1` and Theorem 6.3 (`t:alg2`, lines 1869–1878).
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

open Asymptotics TNLean.MPS.AreaLaw

/-- The data of the low-density algorithm on which the constant in its cost does not depend: the
length `L`, the bound `r` of the number of low energy states, the margin `μ`, the buffer `w`, the
cutoffs `c₀ < c₁`, the accuracy `δ`, and a scale `Λ` with `log (L + 2) ≤ Λ` and
`log (L + 2) / μ ≤ Λ`. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`, lines
1869–1878). -/
structure LDCostData (etaLD C_r C_δ : ℝ) (p_r p_δ : ℕ) where
  /-- The length of the chain. -/
  L : ℕ
  /-- A bound of the number of eigenvalues within `etaLD` of the least one. -/
  r : ℕ
  /-- The margin. -/
  μ : ℝ
  /-- The buffer lost at each level of the tree. -/
  w : ℝ
  /-- The cutoff of the output. -/
  c₀ : ℝ
  /-- The cutoff at the root of the tree. -/
  c₁ : ℝ
  /-- The accuracy of the output energies. -/
  δ : ℝ
  /-- The scale of the cost. -/
  Λ : ℝ
  two_le_L : 2 ≤ L
  μ_pos : 0 < μ
  μ_le : μ ≤ etaLD
  log_le : Real.log ((L : ℝ) + 2) ≤ Λ
  log_div_le : Real.log ((L : ℝ) + 2) / μ ≤ Λ
  one_le_r : 1 ≤ r
  r_le : (r : ℝ) ≤ C_r * ((L : ℝ) + 1) ^ p_r
  w_pos : 0 < w
  le_w : μ / (12 * Real.log ((L : ℝ) + 2)) ≤ w
  w_le : w ≤ μ / (3 * Real.log (L : ℝ))
  c₀_nonneg : 0 ≤ c₀
  c₀_lt : c₀ < c₁
  c₁_lt : c₁ < etaLD
  le_sub : μ / (8 * Real.log ((L : ℝ) + 2)) ≤ c₁ - c₀
  le_top : μ / 2 ≤ etaLD - c₁
  δ_pos : 0 < δ
  δ_inv_le : 1 / δ ≤ C_δ * ((L : ℝ) + 1) ^ p_δ

namespace LDCostData

variable {etaLD C_r C_δ : ℝ} {p_r p_δ q : ℕ}

local notation "𝒫" => LDCostData etaLD C_r C_δ p_r p_δ

/-- The exponent `Λ³ (log (Λ + 2))⁵` of the cost. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3
(`t:alg2`). -/
noncomputable def exponent (p : 𝒫) : ℝ := p.Λ ^ 3 * Real.log (p.Λ + 2) ^ 5

theorem one_le_log (p : 𝒫) : 1 ≤ Real.log ((p.L : ℝ) + 2) := one_le_log_add_two p.two_le_L

theorem one_le_Λ (p : 𝒫) : 1 ≤ p.Λ := p.one_le_log.trans p.log_le

theorem monomial_isBigO_exponent {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 5) :
    (fun p : 𝒫 ↦ p.Λ ^ a * Real.log (p.Λ + 2) ^ b) =O[⊤] exponent :=
  isBigO_top_monomial one_le_Λ ha hb

theorem one_le_exponent (p : 𝒫) : 1 ≤ p.exponent :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ p.one_le_Λ)
    (one_le_pow₀ (one_le_log_add_two_of_one_le p.one_le_Λ))

theorem sq_isBigO_exponent : (fun p : 𝒫 ↦ p.Λ ^ 2) =O[⊤] exponent := by
  simpa using monomial_isBigO_exponent (by decide : 2 ≤ 3) (Nat.zero_le 5)

theorem Λ_isBigO_sq : (fun p : 𝒫 ↦ p.Λ) =O[⊤] fun p : 𝒫 ↦ p.Λ ^ 2 := by
  simpa using isBigO_top_monomial (one_le_Λ (etaLD := etaLD) (C_r := C_r) (C_δ := C_δ)
    (p_r := p_r) (p_δ := p_δ)) one_le_two (le_refl 0)

theorem isExpBigO_L : IsExpBigO (fun p : 𝒫 ↦ p.Λ) fun p ↦ (p.L : ℝ) :=
  ⟨1, zero_le_one, fun p ↦ by
    rw [Nat.abs_cast, one_mul]
    exact (le_add_of_nonneg_right zero_le_two).trans
      ((Real.log_le_iff_le_exp (by positivity)).mp p.log_le)⟩

theorem isExpBigO_r : IsExpBigO (fun p : 𝒫 ↦ p.Λ) fun p ↦ (p.r : ℝ) :=
  .of_le_polynomial one_le_Λ isExpBigO_L (fun p ↦ p.r.cast_nonneg) r_le

/-- An inverse `1 / f` is `O(Λ)` if `f ≥ μ / (c log (L + 2))`. -/
theorem one_div_isBigO {f : 𝒫 → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ p : 𝒫, p.μ / (c * Real.log ((p.L : ℝ) + 2)) ≤ f p) :
    (fun p ↦ 1 / f p) =O[⊤] fun p : 𝒫 ↦ p.Λ :=
  isBigO_top_of_abs_le c fun p ↦ by
    have hl := zero_lt_one.trans_le p.one_le_log
    have hμ := p.μ_pos
    have h0 : 0 < p.μ / (c * Real.log ((p.L : ℝ) + 2)) := by positivity
    rw [abs_of_pos (one_div_pos.mpr (h0.trans_le (h p))),
      abs_of_pos (zero_lt_one.trans_le p.one_le_Λ)]
    calc 1 / f p ≤ 1 / (p.μ / (c * Real.log ((p.L : ℝ) + 2))) := one_div_le_one_div_of_le h0 (h p)
      _ = c * (Real.log ((p.L : ℝ) + 2) / p.μ) := by rw [one_div_div, mul_div_assoc]
      _ ≤ c * p.Λ := mul_le_mul_of_nonneg_left p.log_div_le hc.le

/-- The family and the bond dimension of `Generate` are at most `exp (O(Λ³ (log (Λ + 2))⁵))`.
Supporting ALVV, arXiv:1602.08828v2, Theorems `t:aisgaplessefficient` (lines 1424–1437) and 6.3
(`t:alg2`). -/
theorem isExpBigO_generate (hq : 2 ≤ q) (hLD : 0 < etaLD) :
    IsExpBigO (exponent : 𝒫 → ℝ) (fun p ↦ (softLDGenerateCount q p.w etaLD : ℝ)) ∧
      IsExpBigO (exponent : 𝒫 → ℝ) fun p ↦ (softLDGenerateMPOBond p.L q p.w etaLD : ℝ) := by
  obtain ⟨C_D, C_B, _, hCD, hCB, _, hasymp⟩ := softLDTree_shrinking_asymptotics etaLD hLD.le
  have hlog (p : 𝒫) := one_le_log_add_two_of_one_le p.one_le_Λ
  let S (p : 𝒫) := fourthOrderLogScale q (min p.w 1) etaLD
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast one_le_two.trans hq
  have hg0 (p : 𝒫) : 0 < min p.w 1 := lt_min p.w_pos one_pos
  have hS0 (p : 𝒫) : 0 ≤ S p := by
    linarith only [(softLDTree_scalar_calibration hq p.w_pos hLD.le).2.2.2.1]
  have hinv : (fun p : 𝒫 ↦ (q : ℝ) / min p.w 1) =O[⊤] fun p : 𝒫 ↦ p.Λ := by
    simp only [div_eq_mul_one_div (q : ℝ)]
    refine IsBigO.const_mul_left ?_ _
    refine (isBigO_top_of_abs_le 1 fun p ↦ ?_).trans
      ((one_div_isBigO (by norm_num) le_w).add (isBigO_top_const one_le_Λ 1))
    have h1 := one_div_pos.mpr p.w_pos
    rw [one_mul, abs_of_pos (one_div_pos.mpr (hg0 p)), abs_of_pos (by positivity)]
    rcases min_choice p.w 1 with h | h <;> rw [h]
    · linarith only
    · linarith only [h1, div_one (1 : ℝ)]
  have hS : S =O[⊤] fun p : 𝒫 ↦ Real.log (p.Λ + 2) :=
    (((isExpBigO_log_of_isBigO_pow one_le_Λ (n := 1) (by simpa using hinv)).log fun p ↦
      (one_le_div (hg0 p)).mpr ((min_le_right _ _).trans hq1)).add
        (isBigO_top_const hlog _)).add (isBigO_top_const hlog _)
  have hΛ : (fun p : 𝒫 ↦ p.Λ) =O[⊤] fun p : 𝒫 ↦ p.Λ ^ 1 := by
    simp only [pow_one]; exact isBigO_refl _ _
  constructor
  · refine (IsExpBigO.exp one_le_exponent (((hΛ.const_mul_left C_D).mul (hS.pow 3)).trans
      (monomial_isBigO_exponent (by decide) (by decide)))).of_abs_le fun p ↦ ?_
    rw [Nat.abs_cast, Real.abs_exp]
    refine (hasymp p.L q p.μ p.w p.two_le_L hq p.μ_pos p.μ_le p.w_pos p.le_w).2.1.trans
      (Real.exp_le_exp.mpr ?_)
    have := hS0 p
    have := p.log_div_le
    gcongr
  · refine (IsExpBigO.exp one_le_exponent (((((isBigO_refl (fun p : 𝒫 ↦ p.Λ ^ 3) ⊤).const_mul_left
      C_B).mul (isBigO_refl (fun _ : 𝒫 ↦ Real.log (q : ℝ)) ⊤)).mul (hS.pow 5)).trans
        ?_)).of_abs_le fun p ↦ ?_
    · exact isBigO_top_of_abs_le |Real.log q| fun p ↦ by
        simp only [exponent, abs_mul]; exact le_of_eq (by ring)
    rw [Nat.abs_cast, Real.abs_exp]
    refine (hasymp p.L q p.μ p.w p.two_le_L hq p.μ_pos p.μ_le p.w_pos p.le_w).2.2.2.trans
      (Real.exp_le_exp.mpr ?_)
    have h1 := hS0 p
    have h2 := Real.log_nonneg hq1
    have h3 := zero_le_one.trans p.one_le_log
    have h4 := p.μ_pos
    have h6 := p.log_le
    have h7 := p.log_div_le
    have h8 := zero_le_one.trans p.one_le_Λ
    have h5 : Real.log ((p.L : ℝ) + 2) ^ 3 / p.μ ^ 2 ≤ p.Λ ^ 3 := by
      calc _ = Real.log ((p.L : ℝ) + 2) * (Real.log ((p.L : ℝ) + 2) / p.μ) ^ 2 := by ring
        _ ≤ p.Λ * p.Λ ^ 2 := by gcongr
        _ = p.Λ ^ 3 := by ring
    gcongr

/-- The accuracy `δ'` of the refinement of Step 3. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3
(`t:alg2`). -/
noncomputable abbrev accuracy (p : 𝒫) : ℝ := ldOutputAccuracy p.c₀ (p.L : ℝ) p.δ

theorem accuracy_pos_lt (p : 𝒫) : 0 < p.accuracy ∧ p.accuracy < 1 :=
  let h := Matrix.low_density_output_accuracy p.c₀_nonneg (Nat.cast_nonneg p.L) p.δ_pos
  ⟨h.2.1, h.2.2.1⟩

theorem isExpBigO_accuracy_inv : IsExpBigO (fun p : 𝒫 ↦ p.Λ) fun p ↦ 1 / p.accuracy := by
  have hL : IsExpBigO (fun p : 𝒫 ↦ p.Λ) fun p ↦ (p.L : ℝ) := isExpBigO_L
  have hδ : IsExpBigO (fun p : 𝒫 ↦ p.Λ) fun p ↦ 1 / p.δ :=
    .of_le_polynomial one_le_Λ isExpBigO_L (fun p ↦ (one_div_pos.mpr p.δ_pos).le) δ_inv_le
  have hc : IsExpBigO (fun p : 𝒫 ↦ p.Λ) fun p ↦ p.c₀ :=
    (IsExpBigO.const one_le_Λ etaLD).of_abs_le fun p ↦
      abs_le_abs_of_nonneg p.c₀_nonneg (p.c₀_lt.trans p.c₁_lt).le
  have h1 (p : 𝒫) : 1 ≤ p.Λ := p.one_le_Λ
  have key : IsExpBigO (fun p : 𝒫 ↦ p.Λ) fun p ↦ 2 + 3 * ((2 * (p.L : ℝ) + p.c₀ + 1) * (1 / p.δ) +
    3 * p.c₀ * p.L * (1 / p.δ) ^ 2 + 1) := by exp_growth
  refine key.of_abs_le fun p ↦ ?_
  have hδ0 := p.δ_pos
  have hc0 := p.c₀_nonneg
  have h2 : 3 * ((2 * (p.L : ℝ) + p.c₀ + 1) * (1 / p.δ) + 3 * p.c₀ * p.L * (1 / p.δ) ^ 2 + 1) =
      3 * ((1 + (3 * p.c₀ / p.δ + 1)) * (p.L : ℝ) + p.c₀ + p.δ + 1) / p.δ := by
    field_simp; ring
  have h3 : 0 < 3 * ((1 + (3 * p.c₀ / p.δ + 1)) * (p.L : ℝ) + p.c₀ + p.δ + 1) / p.δ := by
    positivity
  rw [h2, abs_of_pos (one_div_pos.mpr p.accuracy_pos_lt.1), abs_of_pos (by linarith only [h3])]
  dsimp only [accuracy, ldOutputAccuracy]
  rcases min_choice (1 / 2 : ℝ)
    (p.δ / (3 * ((1 + (3 * p.c₀ / p.δ + 1)) * (p.L : ℝ) + p.c₀ + p.δ + 1))) with h | h <;> rw [h]
  · linarith only [h3, show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  · rw [one_div_div]; linarith only

/-- The number of steps of the refinement is at most `exp (O(Λ))` and the inverse error per step at
most `exp (O(Λ²))`. Supporting ALVV, arXiv:1602.08828v2, Figure `fig:algo1` (lines 1634–1640) and
Theorem 6.3 (`t:alg2`). -/
theorem isExpBigO_refinement (hLD : 0 < etaLD) :
    IsExpBigO (fun p : 𝒫 ↦ p.Λ)
        (fun p ↦ (ldAffineRefinementSteps p.L etaLD p.c₀ p.c₁ p.accuracy : ℝ)) ∧
      IsExpBigO (fun p : 𝒫 ↦ p.Λ ^ 2)
        fun p ↦ 1 / ldAffinePerStepBudget p.L etaLD p.c₀ p.c₁ p.accuracy := by
  have h1 (p : 𝒫) : 1 ≤ p.Λ := p.one_le_Λ
  have hsq (p : 𝒫) : 1 ≤ p.Λ ^ 2 := one_le_pow₀ p.one_le_Λ
  have hL : IsExpBigO (fun p : 𝒫 ↦ p.Λ) fun p ↦ (p.L : ℝ) := isExpBigO_L
  have hd : (fun p : 𝒫 ↦ 1 / (p.c₁ - p.c₀)) =O[⊤] fun p : 𝒫 ↦ p.Λ :=
    one_div_isBigO (by norm_num) le_sub
  have hacc : IsExpBigO (fun p : 𝒫 ↦ p.Λ) fun p ↦ 1 / p.accuracy := isExpBigO_accuracy_inv
  have hlog1 (p : 𝒫) : 1 ≤ 4 * (1 / p.accuracy) := by
    have := (one_lt_one_div p.accuracy_pos_lt.1 p.accuracy_pos_lt.2)
    linarith only [this]
  have hlog := ((IsExpBigO.const h1 4).mul hacc).log hlog1
  have hd' := IsExpBigO.of_isBigO h1 hd
  have hlog' := IsExpBigO.of_isBigO h1 hlog
  let A (p : 𝒫) := affineFilterScale p.L etaLD
  let y (p : 𝒫) := A p * (1 / 2) * (1 / (p.c₁ - p.c₀)) * Real.log (4 * (1 / p.accuracy))
  have hA2 (p : 𝒫) : 2 ≤ A p := by
    dsimp only [A, affineFilterScale]; linarith only [hLD, p.L.cast_nonneg (α := ℝ)]
  have hy0 (p : 𝒫) : 0 ≤ y p := by
    have h2 := hA2 p
    have h3 := sub_pos.mpr p.c₀_lt
    have h4 := Real.log_nonneg (hlog1 p)
    positivity
  have hsteps (p : 𝒫) : ldAffineRefinementSteps p.L etaLD p.c₀ p.c₁ p.accuracy = max 1 ⌈y p⌉₊ := by
    dsimp only [ldAffineRefinementSteps, y, A]
    congr 3
    · rw [← div_div]; ring
    · rw [div_eq_mul_one_div]
  have hτ : IsExpBigO (fun p : 𝒫 ↦ p.Λ)
      (fun p ↦ (ldAffineRefinementSteps p.L etaLD p.c₀ p.c₁ p.accuracy : ℝ)) := by
    simp only [hsteps, y, A, affineFilterScale, Nat.cast_max, Nat.cast_one]
    exp_growth
  refine ⟨hτ, ?_⟩
  have hamp : IsExpBigO (fun p : 𝒫 ↦ p.Λ ^ 2)
      fun p ↦ ldAffineAmplificationBound p.L etaLD p.c₀ p.c₁ p.accuracy := by
    refine IsExpBigO.exp hsq ((isBigO_top_of_abs_le 1 fun p ↦ ?_).trans
      (((((hd.mul hlog).const_mul_left etaLD).congr_right fun p ↦ (sq p.Λ).symm)).add
        (isBigO_top_const hsq etaLD)))
    have h2 := hA2 p
    have h3 := one_div_pos.mpr (sub_pos.mpr p.c₀_lt)
    have h4 := Real.log_nonneg (hlog1 p)
    have h5 := p.c₀_nonneg
    have h6 := (p.c₀_lt.trans p.c₁_lt).le
    have hx : 0 ≤ 1 / (p.c₁ - p.c₀) * Real.log (4 * (1 / p.accuracy)) := by positivity
    have hstep : ((max 1 ⌈y p⌉₊ : ℕ) : ℝ) ≤ y p + 1 := by
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith only [hy0 p]) (Nat.ceil_lt_add_one (hy0 p)).le
    rw [hsteps, one_mul, abs_of_nonneg (div_nonneg (by positivity) (by linarith only [h2])),
      abs_of_nonneg (by positivity), div_le_iff₀ (by linarith only [h2])]
    calc 2 * p.c₀ * ((max 1 ⌈y p⌉₊ : ℕ) : ℝ) ≤ 2 * p.c₀ * (y p + 1) := by gcongr
      _ = p.c₀ * (1 / (p.c₁ - p.c₀) * Real.log (4 * (1 / p.accuracy))) * A p + p.c₀ * 2 := by
        dsimp only [y]; ring
      _ ≤ etaLD * (1 / (p.c₁ - p.c₀) * Real.log (4 * (1 / p.accuracy))) * A p + etaLD * A p := by
        gcongr
      _ = _ := by ring
  have hτ2 := hτ.trans_isBigO hsq Λ_isBigO_sq
  have hacc2 := hacc.trans_isBigO hsq Λ_isBigO_sq
  refine (show IsExpBigO (fun p : 𝒫 ↦ p.Λ ^ 2) fun p ↦
      256 * (ldAffineRefinementSteps p.L etaLD p.c₀ p.c₁ p.accuracy : ℝ) *
        ldAffineAmplificationBound p.L etaLD p.c₀ p.c₁ p.accuracy * (1 / p.accuracy) by
    exp_growth).of_abs_le fun p ↦ le_of_eq (by rw [ldAffinePerStepBudget, one_div_div, mul_one_div])

theorem budget_pos_le (hLD : 0 < etaLD) (p : 𝒫) :
    0 < ldAffinePerStepBudget p.L etaLD p.c₀ p.c₁ p.accuracy ∧
      ldAffinePerStepBudget p.L etaLD p.c₀ p.c₁ p.accuracy ≤ 1 := by
  obtain ⟨hd0, hd1⟩ := p.accuracy_pos_lt
  have hτ1 : (1 : ℝ) ≤ ldAffineRefinementSteps p.L etaLD p.c₀ p.c₁ p.accuracy := by
    exact_mod_cast le_max_left 1 _
  have hc := p.c₀_nonneg
  have hamp : 1 ≤ ldAffineAmplificationBound p.L etaLD p.c₀ p.c₁ p.accuracy :=
    Real.one_le_exp (by dsimp only [affineFilterScale]; positivity)
  have h : 1 ≤ 256 * (ldAffineRefinementSteps p.L etaLD p.c₀ p.c₁ p.accuracy : ℝ) *
      ldAffineAmplificationBound p.L etaLD p.c₀ p.c₁ p.accuracy :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hτ1]) hamp
  exact ⟨div_pos hd0 (zero_lt_one.trans_le h),
    (div_le_one (zero_lt_one.trans_le h)).mpr (hd1.le.trans h)⟩

/-- A trimming radius `1 / (z r² ⌊exp E⌋ √(L + 1))` has inverse at most
`exp (O(Λ³ (log (Λ + 2))⁵))` if `E = O(Λ² (log (Λ + 2))⁴)` and `1 / z` does. -/
theorem isExpBigO_trimRadius_inv {E z : 𝒫 → ℝ}
    (hE : E =O[⊤] fun p ↦ p.Λ ^ 2 * Real.log (p.Λ + 2) ^ 4) (hz : IsExpBigO exponent z) :
    IsExpBigO exponent fun p ↦
      z p * ((p.r ^ 2 * ⌊Real.exp (E p)⌋₊ : ℕ) : ℝ) * Real.sqrt ((p.L : ℝ) + 1) := by
  have hQ (p : 𝒫) : 1 ≤ p.exponent := p.one_le_exponent
  have hΛQ : (fun p : 𝒫 ↦ p.Λ) =O[⊤] exponent := Λ_isBigO_sq.trans sq_isBigO_exponent
  have hr := isExpBigO_r.trans_isBigO hQ hΛQ
  have hE' := (IsExpBigO.exp hQ
    (hE.trans (monomial_isBigO_exponent (by decide) (by decide)))).natFloor
  have hL : IsExpBigO (exponent : 𝒫 → ℝ) fun p ↦ Real.sqrt ((p.L : ℝ) + 1) :=
    ((isExpBigO_L.trans_isBigO hQ hΛQ).add hQ (.const hQ 1)).of_abs_le fun p ↦ by
      have h0 := p.L.cast_nonneg (α := ℝ)
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [h0]⟩
  push_cast
  exp_growth

end LDCostData

/-- **The cost is a polynomial in the parameters**: if the numbers on which it depends are at most
`exp (O(Q))`, so is the declared cost of the low-density algorithm with its energy estimates.
Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`, lines 1869–1878). -/
theorem isExpBigO_ldAlgorithm_cost {ι : Type*} {Q : ι → ℝ} (hQ : ∀ i, 1 ≤ Q i) (q : ℕ)
    {L D Bop power s τ Bout : ι → ℕ} {xi : ι → ℝ}
    (hlogL : (fun i ↦ Real.log ((L i : ℝ) + 2)) =O[⊤] Q)
    (hL : IsExpBigO Q fun i ↦ (L i : ℝ)) (hD : IsExpBigO Q fun i ↦ (D i : ℝ))
    (hBop : IsExpBigO Q fun i ↦ (Bop i : ℝ)) (hDp : IsExpBigO Q fun i ↦ (D i : ℝ) ^ power i)
    (hBp : IsExpBigO Q fun i ↦ (Bop i : ℝ) ^ power i) (hs : IsExpBigO Q fun i ↦ (s i : ℝ))
    (hτ : IsExpBigO Q fun i ↦ (τ i : ℝ)) (hBout : IsExpBigO Q fun i ↦ (Bout i : ℝ))
    (hxi : IsExpBigO Q fun i ↦ 1 / xi i) :
    IsExpBigO Q fun i ↦ ((max 1 (L i) *
        energyEstimateCost (L i) q (D i) (Bop i) (D i ^ power i * s i)
          (ldTreeNodeBond q 1 (D i ^ power i * s i) (xi i)) +
      ldAlgorithmCostBound (L i) q 1 (D i) (Bop i) (power i) (s i) (D i ^ power i * s i) (τ i)
        (xi i) (Bout i) : ℕ) : ℝ) := by
  have hE : IsExpBigO Q fun i ↦ (regionalEnergyMPOBond (L i) q : ℝ) :=
    (IsExpBigO.exp hQ ((((hlogL.const_mul_left 30).add (isBigO_top_const hQ 160)).const_mul_left
      (Real.log q)).congr_left fun i ↦ mul_comm _ _)).natFloor
  obtain ⟨node, hnode_eq⟩ : ∃ node : ι → ℕ, ∀ i,
      ldTreeNodeBond q 1 (D i ^ power i * s i) (xi i) = node i := ⟨_, fun _ ↦ rfl⟩
  have hnode : IsExpBigO Q fun i ↦ (node i : ℝ) := by
    simp only [← hnode_eq]
    simp only [ldTreeNodeBond]
    push_cast
    exp_growth
  simp only [energyEstimateCost, energyEstimateBond, applyWordFamilyCost, compressedEnergyCost,
    ldAlgorithmCostBound, ldMergeNodeCost, ldTreeWordImageBond, ldTreeMergeBond, leafSpaceCost,
    applyAffineFilterCost, ritzExtractCost, mergeSubspacesCost, sampleSubspaceCost, generateMPOCost,
    collectiveTrimCost, hnode_eq]
  push_cast
  exp_growth

/-- **The bond dimension of the output and the cost of the low-density algorithm.** One constant
`C > 0` bounds both by `exp (C Λ³ (log (Λ + 2))⁵)` for all data `p`. The cost includes the energy
estimates; the leaves of the tree are single sites. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3
(`t:alg2`, lines 1869–1878). -/
theorem ldAlgorithm_cost_le_quasipoly (K : ℝ) {etaLD : ℝ} (C_r C_δ : ℝ) {q : ℕ} (p_r p_δ : ℕ)
    (hq : 2 ≤ q) (hLD : 0 < etaLD) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : LDCostData etaLD C_r C_δ p_r p_δ,
      let D := softLDGenerateCount q p.w etaLD
      let Bop := softLDGenerateMPOBond p.L q p.w etaLD
      let Dref := p.r ^ 2 *
        ⌊Real.exp (uniformLDBasisLogBound K p.L q p.r etaLD (3 * p.w) (1 / 10000))⌋₊
      let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((p.L : ℝ) + 1))
      let s := ⌈4096 * (p.r : ℝ) * (1 + Real.log (p.r : ℝ) + Real.log (D : ℝ) +
        Real.log (1 / (1 / (p.L : ℝ) ^ 2)))⌉₊
      let power := Nat.clog D s
      let count := D ^ power * s
      let τ := ldAffineRefinementSteps p.L etaLD p.c₀ p.c₁ p.accuracy
      let Bout := ldAffineRefinementOutputBond K p.L q count p.r etaLD p.c₀ p.c₁ p.accuracy
      (Bout : ℝ) ≤ Real.exp (C * p.exponent) ∧
        ((max 1 p.L * energyEstimateCost p.L q D Bop count (ldTreeNodeBond q 1 count xi) +
          ldAlgorithmCostBound p.L q 1 D Bop power s count τ xi Bout : ℕ) : ℝ) ≤
            Real.exp (C * p.exponent) := by
  let P := LDCostData etaLD C_r C_δ p_r p_δ
  have hQ : ∀ p : P, 1 ≤ p.exponent := LDCostData.one_le_exponent
  have hΛ : ∀ p : P, 1 ≤ p.Λ := LDCostData.one_le_Λ
  have hsqQ : (fun p : P ↦ p.Λ ^ 2) =O[⊤] LDCostData.exponent := LDCostData.sq_isBigO_exponent
  have hΛQ := LDCostData.Λ_isBigO_sq.trans hsqQ
  have hLΛ : IsExpBigO (fun p : P ↦ p.Λ) fun p ↦ (p.L : ℝ) := LDCostData.isExpBigO_L
  have hrΛ : IsExpBigO (fun p : P ↦ p.Λ) fun p ↦ (p.r : ℝ) := LDCostData.isExpBigO_r
  have hL := hLΛ.trans_isBigO hQ hΛQ
  have hr := hrΛ.trans_isBigO hQ hΛQ
  obtain ⟨hD, hBop⟩ := LDCostData.isExpBigO_generate (C_r := C_r) (C_δ := C_δ)
    (p_r := p_r) (p_δ := p_δ) hq hLD
  obtain ⟨hτ, hζ⟩ := LDCostData.isExpBigO_refinement (C_r := C_r) (C_δ := C_δ)
    (p_r := p_r) (p_δ := p_δ) hLD
  have hD2 (p : P) : 2 ≤ softLDGenerateCount q p.w etaLD :=
    (softLDTree_parameter_summary (L := 2) hq p.w_pos hLD.le).2.2.1
  -- the reference bond dimensions of the tree and of the refinement
  have hE1 := uniformLDBasisLogBound_isBigO K q hLD hΛ hLΛ hrΛ
    (fun p : P ↦ mul_pos three_pos p.w_pos)
    (LDCostData.one_div_isBigO (c := 4) (by norm_num) fun p ↦ by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left p.le_w zero_le_three)
      ring)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (.const (fun p : P ↦ one_le_pow₀ (hΛ p)) (1 / (1 / 10000)))
  have hE2 := uniformLDBasisLogBound_isBigO K q hLD hΛ hLΛ hrΛ
    (fun p : P ↦ sub_pos.mpr p.c₁_lt)
    (LDCostData.one_div_isBigO (c := 2) (by norm_num) fun p ↦ by
      refine le_trans ?_ p.le_top
      have := p.μ_pos
      exact div_le_div_of_nonneg_left this.le two_pos
        (le_mul_of_one_le_right zero_le_two p.one_le_log))
    (fun p ↦ pow_pos (p.budget_pos_le hLD).1 2)
    (fun p ↦ pow_le_one₀ (p.budget_pos_le hLD).1.le (p.budget_pos_le hLD).2)
    (by simpa only [one_div_pow] using hζ.pow 2)
  let xi (p : P) : ℝ := 1 / (1000 * ((p.r ^ 2 * ⌊Real.exp (uniformLDBasisLogBound K p.L q p.r etaLD
    (3 * p.w) (1 / 10000))⌋₊ : ℕ) : ℝ) * Real.sqrt ((p.L : ℝ) + 1))
  have hxi := LDCostData.isExpBigO_trimRadius_inv hE1 (.const hQ 1000)
  have hxiR := LDCostData.isExpBigO_trimRadius_inv hE2 (hζ.trans_isBigO hQ hsqQ)
  -- the sample size and the words
  let s (p : P) := ⌈4096 * (p.r : ℝ) * (1 + Real.log (p.r : ℝ) +
    Real.log (softLDGenerateCount q p.w etaLD : ℝ) + Real.log (1 / (1 / (p.L : ℝ) ^ 2)))⌉₊
  let count (p : P) := softLDGenerateCount q p.w etaLD ^
    Nat.clog (softLDGenerateCount q p.w etaLD) (s p) * s p
  have hs := isExpBigO_sampleSize hQ (fun p : P ↦ one_le_two.trans p.two_le_L)
    (fun p ↦ p.one_le_r) (fun p ↦ one_le_two.trans (hD2 p)) hL hr hD
  obtain ⟨N, hN⟩ := clog_softLDGenerateCount_s_le hq hLD (fun p : P ↦ p.two_le_L)
    (fun p ↦ p.w_pos) (fun p ↦ p.w_le.trans (div_le_div_of_nonneg_right p.μ_le
      (mul_nonneg zero_le_three (Real.log_natCast_nonneg _)))) (fun p ↦ p.one_le_r) fun p ↦ p.r_le
  have hpow {b : P → ℕ} (hb : IsExpBigO LDCostData.exponent fun p ↦ (b p : ℝ))
      (hb1 : ∀ p, 1 ≤ b p) : IsExpBigO LDCostData.exponent fun p ↦
        (b p : ℝ) ^ Nat.clog (softLDGenerateCount q p.w etaLD) (s p) :=
    (hb.pow N).of_abs_le fun p ↦ by
      simpa only [abs_pow, Nat.abs_cast] using
        pow_le_pow_right₀ (Nat.one_le_cast.mpr (hb1 p) : (1 : ℝ) ≤ b p) (hN p)
  have hDp := hpow hD fun p ↦ one_le_two.trans (hD2 p)
  have hBp := hpow hBop fun p ↦ Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hcount : IsExpBigO LDCostData.exponent fun p ↦ (count p : ℝ) := by
    simpa only [count, Nat.cast_mul, Nat.cast_pow] using hDp.mul hs
  obtain ⟨C₁, hC₁, h1⟩ : IsExpBigO LDCostData.exponent fun p : P ↦
      (ldAffineRefinementOutputBond K p.L q (count p) p.r etaLD p.c₀ p.c₁ p.accuracy : ℝ) := by
    have hinv : IsExpBigO LDCostData.exponent fun p : P ↦
        1 / ldAffineRefinementTrimRadius K p.L q p.r etaLD p.c₀ p.c₁ p.accuracy :=
      hxiR.of_abs_le fun p ↦ le_of_eq (by
        rw [ldAffineRefinementTrimRadius, one_div_div, mul_assoc, one_div_mul_eq_div]; rfl)
    simp only [ldAffineRefinementOutputBond]
    push_cast
    exp_growth
  obtain ⟨C₂, hC₂, h2⟩ := isExpBigO_ldAlgorithm_cost hQ q
    ((isBigO_top_of_abs_le 1 fun p : P ↦ by
      rw [one_mul, abs_of_pos (zero_lt_one.trans_le p.one_le_log)]
      exact p.log_le.trans (le_abs_self _)).trans hΛQ) hL hD hBop hDp hBp hs
    (hτ.trans_isBigO hQ hΛQ) ⟨C₁, hC₁, h1⟩ (xi := xi)
    (by simpa only [xi, one_div_one_div] using hxi)
  refine ⟨C₁ + C₂ + 1, by positivity, fun p ↦ ⟨?_, ?_⟩⟩
  · refine (le_abs_self _).trans ((h1 p).trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (by linarith only [hC₂]) (zero_le_one.trans (hQ p))
  · refine (le_abs_self _).trans ((h2 p).trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (by linarith only [hC₁]) (zero_le_one.trans (hQ p))

end TNLean.MPS.AreaLaw.ALVV
