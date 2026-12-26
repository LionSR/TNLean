/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.ALVVQuery
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.ExpGrowth
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.LowDensity.UniformBandwidthLDTreeParameters
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.ShortRegionViableFamily
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The reference bond dimension and the word length of the ALVV merge tree

Two estimates for the cost of the low-density algorithm, uniform in all data of the instance:

- `uniformLDBasisLogBound_isBigO`: the logarithm of the reference bond dimension is
  `O(Λ² (log (Λ + 2))⁴)` if `log L`, `log r` and `1 / v` are `O(Λ)` and `log (1 / ε) = O(Λ²)`. This
  covers the merge tree and the refinement of Step 3.
- `clog_softLDGenerateCount_s_le`: the word length `Nat.clog D s` is bounded, because the number `D`
  of operators grows faster than every fixed power of `L`.

Source: ALVV, arXiv:1602.08828v2, Theorem `t:aisgaplessefficient` (lines 1424–1437) and
Theorem 6.3 (`t:alg2`, lines 1869–1878).
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

open Asymptotics TNLean.MPS.AreaLaw

section ElementaryBounds

/-- For `L ≥ 2`, `1 ≤ log (L + 2)`. -/
theorem one_le_log_add_two {L : ℕ} (hL : 2 ≤ L) :
    (1 : ℝ) ≤ Real.log ((L : ℝ) + 2) := by
  have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1)
    ((by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans h4)

/-- If `1 ≤ x`, then `1 ≤ log (x + 2)`. -/
theorem one_le_log_add_two_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.log (x + 2) :=
  (Real.le_log_iff_exp_le (by linarith only [hx])).mpr
    (by linarith only [Real.exp_one_lt_d9, hx])

/-- An upper bound on a natural number, together with its nonnegativity. -/
theorem natCast_nonneg_le {n : ℕ} {b : ℝ} (h : (n : ℝ) ≤ b) : 0 ≤ (n : ℝ) ∧ (n : ℝ) ≤ b :=
  ⟨n.cast_nonneg, h⟩

/-- Products of two-sided bounds: if `0 ≤ a ≤ b` and `0 ≤ c ≤ d` then `0 ≤ a * c ≤ b * d`.
Carrying both inequalities avoids proving nonnegativity again for every factor. -/
theorem mul_nonneg_le {a b c d : ℝ} (h : 0 ≤ a ∧ a ≤ b) (k : 0 ≤ c ∧ c ≤ d) :
    0 ≤ a * c ∧ a * c ≤ b * d :=
  ⟨mul_nonneg h.1 k.1, mul_le_mul h.2 k.2 k.1 (h.1.trans h.2)⟩

/-- Powers of two-sided bounds: if `0 ≤ a ≤ b` then `0 ≤ a ^ n ≤ b ^ n`. -/
theorem pow_nonneg_le {a b : ℝ} (h : 0 ≤ a ∧ a ≤ b) (n : ℕ) : 0 ≤ a ^ n ∧ a ^ n ≤ b ^ n :=
  ⟨pow_nonneg h.1 n, pow_le_pow_left₀ h.1 h.2 n⟩

private lemma rpow_quarter_three_quarters_le_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) ≤ x + y := by
  have hm : 0 ≤ max x y := le_trans hx (le_max_left x y)
  calc x ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ)
      ≤ (max x y) ^ (1 / 4 : ℝ) * (max x y) ^ (3 / 4 : ℝ) :=
        mul_le_mul (Real.rpow_le_rpow hx (le_max_left x y) (by norm_num))
          (Real.rpow_le_rpow hy (le_max_right x y) (by norm_num))
          (Real.rpow_nonneg hy _) (Real.rpow_nonneg hm _)
    _ = max x y := by
        by_cases h0 : max x y = 0
        · simp [h0]
        · rw [← Real.rpow_add (lt_of_le_of_ne hm (Ne.symm h0))]; norm_num
    _ ≤ x + y := max_le (by linarith only [hy]) (by linarith only [hx])

end ElementaryBounds

section Scales

variable {ι : Type*} {Λ : ι → ℝ}

/-- Monomials in `Λ ≥ 1` and `log (Λ + 2)` are ordered by their exponents. -/
theorem isBigO_top_monomial (hΛ : ∀ i, 1 ≤ Λ i) {a b c d : ℕ} (hac : a ≤ c) (hbd : b ≤ d) :
    (fun i ↦ Λ i ^ a * Real.log (Λ i + 2) ^ b) =O[⊤]
      fun i ↦ Λ i ^ c * Real.log (Λ i + 2) ^ d :=
  isBigO_top_of_abs_le 1 fun i ↦ by
    have h1 := one_le_log_add_two_of_one_le (hΛ i)
    have h2 := hΛ i
    rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    gcongr

/-- An `O(Λ ^ n)` family is at most `exp (O(log (Λ + 2)))`. -/
theorem isExpBigO_log_of_isBigO_pow (hΛ : ∀ i, 1 ≤ Λ i) {f : ι → ℝ} {n : ℕ}
    (hf : f =O[⊤] fun i ↦ Λ i ^ n) : IsExpBigO (fun i ↦ Real.log (Λ i + 2)) f := by
  obtain ⟨c, hc⟩ := isBigO_top.mp hf
  have hlog i := one_le_log_add_two_of_one_le (hΛ i)
  have hself : IsExpBigO (fun i ↦ Real.log (Λ i + 2)) Λ := ⟨1, zero_le_one, fun i ↦ by
    have := hΛ i
    rw [one_mul, Real.exp_log (by linarith only [this]), abs_of_nonneg (by linarith only [this])]
    linarith only⟩
  exact ((IsExpBigO.const hlog c).mul (hself.pow n)).of_abs_le fun i ↦
    (hc i).trans (by rw [Real.norm_eq_abs, abs_mul]; gcongr; exact le_abs_self c)

/-- **Uniform bound on the basis exponent.** If `L` and `r` are at most `exp (O(Λ))`,
`1 / v = O(Λ)` and `log (1 / ε) = O(Λ²)`, then
`uniformLDBasisLogBound K L q r etaLD v ε = O(Λ² (log (Λ + 2))⁴)`. This covers the reference bonds
of the merge tree (`v = 3 w`, `ε = 1 / 10000`) and of Step 3 (`v = etaLD - c₁`, `ε = ζ²`).
Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`, lines 1869–1878). -/
theorem uniformLDBasisLogBound_isBigO (K : ℝ) {etaLD : ℝ} (q : ℕ) (hLD : 0 < etaLD)
    {L r : ι → ℕ} {v eps : ι → ℝ} (hΛ : ∀ i, 1 ≤ Λ i)
    (hL : IsExpBigO Λ fun i ↦ (L i : ℝ)) (hr : IsExpBigO Λ fun i ↦ (r i : ℝ))
    (hv0 : ∀ i, 0 < v i) (hv : (fun i ↦ 1 / v i) =O[⊤] Λ)
    (heps0 : ∀ i, 0 < eps i) (heps1 : ∀ i, eps i ≤ 1)
    (heps : IsExpBigO (fun i ↦ Λ i ^ 2) fun i ↦ 1 / eps i) :
    (fun i ↦ uniformLDBasisLogBound K (L i) q (r i) etaLD (v i) (eps i)) =O[⊤]
      fun i ↦ Λ i ^ 2 * Real.log (Λ i + 2) ^ 4 := by
  have hlog i := one_le_log_add_two_of_one_le (hΛ i)
  have hsq i : 1 ≤ Λ i ^ 2 := one_le_pow₀ (hΛ i)
  have hΛsq : Λ =O[⊤] fun i ↦ Λ i ^ 2 := by
    simpa using isBigO_top_monomial hΛ (one_le_two : 1 ≤ 2) (le_refl 0)
  let g i := min (min (v i) (etaLD / 2) / 6) 1
  have hg0 i : 0 < g i := lt_min (div_pos (lt_min (hv0 i) (half_pos hLD)) (by norm_num)) one_pos
  have hg1 i : 1 ≤ 1 / g i := (one_le_div (hg0 i)).mpr (min_le_right _ _)
  have hg : (fun i ↦ 1 / g i) =O[⊤] Λ := by
    refine (isBigO_top_of_abs_le 1 fun i ↦ ?_).trans
      ((hv.const_mul_left 6).add (isBigO_top_const hΛ (1 + 12 / etaLD)))
    have hvi := hv0 i
    have h6 : 0 ≤ 6 * (1 / v i) := by positivity
    have h12 : 0 ≤ 12 / etaLD := by positivity
    rw [one_mul, abs_of_nonneg (one_div_nonneg.mpr (hg0 i).le),
      abs_of_nonneg (by positivity)]
    dsimp only [g]
    rcases min_choice (min (v i) (etaLD / 2) / 6) 1 with h | h <;> rw [h]
    · rcases min_choice (v i) (etaLD / 2) with h' | h' <;> rw [h']
      · rw [one_div_div, div_eq_mul_one_div]; linarith only [h12]
      · rw [show 1 / (etaLD / 2 / 6) = 12 / etaLD by ring]; linarith only [h6]
    · rw [div_one]; linarith only [h6, h12]
  have hloglog : (fun i ↦ Real.log (1 / g i)) =O[⊤] fun i ↦ Real.log (Λ i + 2) :=
    (isExpBigO_log_of_isBigO_pow hΛ (n := 1) (by simpa using hg)).log hg1
  let u i := 1 + Real.log (q : ℝ) + Real.log (1 / g i) + Real.log (1 + etaLD)
  have hu : u =O[⊤] fun i ↦ Real.log (Λ i + 2) :=
    ((isBigO_top_const hlog _).add hloglog).add (isBigO_top_const hlog _)
  let a i := 16 + Real.log (1 / g i) +
    Real.log (1024 * ((L i : ℝ) + 1) * ((r i : ℝ) + 1) / eps i) + Real.log (1 + etaLD)
  have harg i : 1 ≤ 1024 * ((L i : ℝ) + 1) * ((r i : ℝ) + 1) * (1 / eps i) := by
    have h1 : (1 : ℝ) ≤ 1024 * ((L i : ℝ) + 1) := by linarith only [(L i).cast_nonneg (α := ℝ)]
    have h2 : (1 : ℝ) ≤ (r i : ℝ) + 1 := by linarith only [(r i).cast_nonneg (α := ℝ)]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2)
      ((one_le_div (heps0 i)).mpr (heps1 i))
  have ha1 i : 1 ≤ a i := by
    have h1 := Real.log_nonneg (hg1 i)
    have h2 := Real.log_nonneg (harg i)
    have h3 : 0 ≤ Real.log (1 + etaLD) := Real.log_nonneg (by linarith only [hLD])
    rw [← div_eq_mul_one_div] at h2
    dsimp only [a]; linarith only [h1, h2, h3]
  have ha : a =O[⊤] fun i ↦ Λ i ^ 2 := by
    have hL' := hL.trans_isBigO hsq hΛsq
    have hr' := hr.trans_isBigO hsq hΛsq
    have h1 := (IsExpBigO.of_isBigO hsq (hg.trans hΛsq)).log hg1
    have h2 : IsExpBigO (fun i ↦ Λ i ^ 2)
        fun i ↦ 1024 * ((L i : ℝ) + 1) * ((r i : ℝ) + 1) * (1 / eps i) := by exp_growth
    have h3 := h2.log harg
    simp only [← div_eq_mul_one_div] at h3
    exact (((isBigO_top_const hsq _).add h1).add h3).add (isBigO_top_const hsq _)
  have hloga : (fun i ↦ 1 + Real.log (a i)) =O[⊤] fun i ↦ Real.log (Λ i + 2) :=
    (isBigO_top_const hlog _).add ((isExpBigO_log_of_isBigO_pow hΛ ha).log ha1)
  have hmix : (fun i ↦ (1 / g i) ^ (1 / 4 : ℝ) * a i ^ (3 / 4 : ℝ)) =O[⊤] fun i ↦ Λ i ^ 2 := by
    refine (isBigO_top_of_abs_le 1 fun i ↦ ?_).trans ((hg.trans hΛsq).add ha)
    have h1 := zero_le_one.trans (hg1 i)
    have h2 := zero_le_one.trans (ha1 i)
    rw [one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact rpow_quarter_three_quarters_le_add h1 h2
  have hsum : (fun i ↦ u i ^ 3 / g i + etaLD * u i +
      (1 / g i) ^ (1 / 4 : ℝ) * a i ^ (3 / 4 : ℝ) * u i) =O[⊤]
        fun i ↦ Λ i ^ 2 * Real.log (Λ i + 2) ^ 3 := by
    refine (IsBigO.add ?_ ?_).add ?_
    · simp only [div_eq_mul_one_div (_ ^ 3)]
      exact (((hu.pow 3).mul hg).congr_right fun i ↦ by ring).trans
        (isBigO_top_monomial hΛ (a := 1) (b := 3) one_le_two le_rfl)
    · exact ((hu.const_mul_left etaLD).congr_right fun i ↦ by ring).trans
        (isBigO_top_monomial hΛ (a := 0) (b := 1) (Nat.zero_le 2) (by decide))
    · exact ((hmix.mul hu).congr_right fun i ↦ by ring).trans
        (isBigO_top_monomial hΛ (a := 2) (b := 1) le_rfl (by decide))
  exact ((hsum.const_mul_left K).mul hloga).congr_right fun i ↦ by ring

end Scales

section WordLength

variable {ι : Type*} {X : ι → ℝ} {etaLD : ℝ} {q : ℕ}

/-- The sample size of a node is at most `exp (O(X))` if the length of the chain, the number of low
energy states and the number of operators are. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3
(`t:alg2`). -/
theorem isExpBigO_sampleSize {L r D : ι → ℕ} (hX : ∀ i, 1 ≤ X i) (hL1 : ∀ i, 1 ≤ L i)
    (hr1 : ∀ i, 1 ≤ r i) (hD1 : ∀ i, 1 ≤ D i) (hL : IsExpBigO X fun i ↦ (L i : ℝ))
    (hr : IsExpBigO X fun i ↦ (r i : ℝ)) (hD : IsExpBigO X fun i ↦ (D i : ℝ)) :
    IsExpBigO X fun i ↦ (⌈4096 * (r i : ℝ) * (1 + Real.log (r i : ℝ) + Real.log (D i : ℝ) +
      Real.log (1 / (1 / (L i : ℝ) ^ 2)))⌉₊ : ℝ) := by
  have h1 := IsExpBigO.of_isBigO hX (hr.log fun i ↦ by exact_mod_cast hr1 i)
  have h2 := IsExpBigO.of_isBigO hX (hD.log fun i ↦ by exact_mod_cast hD1 i)
  have h3 := IsExpBigO.of_isBigO hX
    ((hL.pow 2).log fun i ↦ by exact_mod_cast Nat.one_le_pow 2 _ (hL1 i))
  simp only [one_div_one_div]
  exp_growth

/-- The short-leaf Hilbert space dimension `q ^ (4 * ell)` is bounded by the soft-`Generate`
family cardinality `softLDGenerateCount q w etaLD`. -/
theorem softLDGenerate_leaf_width_le_count {q : ℕ} {w etaLD : ℝ}
    (hq : 2 ≤ q) (hw : 0 < w) (hLD : 0 ≤ etaLD) :
    q ^ (4 * softLDTreeEll q w etaLD) ≤ softLDGenerateCount q w etaLD := by
  have hell100 := (softLDTree_parameter_summary (L := 2) hq hw hLD).1
  set ell := softLDTreeEll q w etaLD
  exact ((Nat.pow_le_pow_right (by omega) (show 4 * ell ≤ 8 * ell by omega)).trans
    (precenter_count_ge_collar_factor q 4 (ell ^ 2) ell (by omega)
      (Nat.one_le_pow 2 ell (by omega)))).trans (Nat.le_self_pow two_ne_zero _)

/-- **Constant word length.** For `r ≤ C_r (L + 1)^{p_r}` and `w ≤ etaLD / (3 log L)`, the word
length `Nat.clog D s` is bounded by a constant independent of `L`: since
`log D ≥ 2 ℓ ≥ 2 / w ≥ 6 log L / etaLD`, all of `L`, `r`, `s` are at most `exp (O(log D))`, that is,
at most a fixed power of `D`. Supporting ALVV, arXiv:1602.08828v2, Theorem 6.3 (`t:alg2`). -/
theorem clog_softLDGenerateCount_s_le {C_r : ℝ} {p_r : ℕ} {L r : ι → ℕ} {w : ι → ℝ}
    (hq : 2 ≤ q) (hLD : 0 < etaLD) (hL : ∀ i, 2 ≤ L i) (hw : ∀ i, 0 < w i)
    (hw_hi : ∀ i, w i ≤ etaLD / (3 * Real.log (L i : ℝ))) (hr1 : ∀ i, 1 ≤ r i)
    (hr : ∀ i, (r i : ℝ) ≤ C_r * ((L i : ℝ) + 1) ^ p_r) :
    ∃ P : ℕ, ∀ i, Nat.clog (softLDGenerateCount q (w i) etaLD)
      ⌈4096 * (r i : ℝ) * (1 + Real.log (r i : ℝ) +
        Real.log (softLDGenerateCount q (w i) etaLD : ℝ) +
        Real.log (1 / (1 / (L i : ℝ) ^ 2)))⌉₊ ≤ P := by
  have hell i : 100 ≤ softLDTreeEll q (w i) etaLD :=
    (softLDTree_parameter_summary (L := 2) hq (hw i) hLD.le).1
  have hDell i : 2 * (softLDTreeEll q (w i) etaLD : ℝ) ≤
      Real.log (softLDGenerateCount q (w i) etaLD : ℝ) := by
    have h1 : ((2 : ℝ) ^ (4 * softLDTreeEll q (w i) etaLD)) ≤ softLDGenerateCount q (w i) etaLD :=
      mod_cast (Nat.pow_le_pow_left hq _).trans
        (softLDGenerate_leaf_width_le_count hq (hw i) hLD.le)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    nlinarith only [h2, Real.log_two_gt_d9, (softLDTreeEll q (w i) etaLD).cast_nonneg (α := ℝ)]
  have hLX i : Real.log (L i : ℝ) ≤
      etaLD * Real.log (softLDGenerateCount q (w i) etaLD : ℝ) := by
    obtain ⟨hg0, _, _, hS20, _, hell_lo, _⟩ := softLDTree_scalar_calibration hq (hw i) hLD.le
    have h1 : 1 / w i ≤ softLDTreeEll q (w i) etaLD := by
      refine (one_div_le_one_div_of_le hg0 (min_le_left _ _)).trans (le_trans ?_ hell_lo)
      rw [div_le_div_iff_of_pos_right hg0]
      have h2 : (1 : ℝ) ≤ fourthOrderLogScale q (min (w i) 1) etaLD ^ 2 :=
        one_le_pow₀ (by linarith only [hS20])
      have h3 : (1 : ℝ) ≤ (etaLD + 3) ^ 2 := one_le_pow₀ (by linarith only [hLD])
      nlinarith only [h2, h3]
    have hlogL : 0 < Real.log (L i : ℝ) := Real.log_pos (by exact_mod_cast hL i)
    have h2 : 3 * Real.log (L i : ℝ) ≤ etaLD * (1 / w i) := by
      rw [mul_one_div, le_div_iff₀ (hw i)]
      linarith only [(le_div_iff₀ (by positivity)).mp (hw_hi i)]
    nlinarith only [h1, h2, hDell i, hLD, hlogL]
  generalize hD : (fun i ↦ softLDGenerateCount q (w i) etaLD) = D at *
  simp only [funext_iff] at hD
  simp only [hD] at hDell hLX ⊢
  have hX i : 1 ≤ Real.log (D i : ℝ) :=
    (by linarith only [show (100 : ℝ) ≤ softLDTreeEll q (w i) etaLD by exact_mod_cast hell i] :
      _ ≤ 2 * (softLDTreeEll q (w i) etaLD : ℝ)).trans (hDell i)
  have hD0 i : 0 < (D i : ℝ) := by
    by_contra h
    have h0 : (D i : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    linarith only [hX i, congrArg Real.log h0, Real.log_zero]
  have hL0 i : (0 : ℝ) < L i := by exact_mod_cast zero_lt_two.trans_le (hL i)
  have hLexp : IsExpBigO (fun i ↦ Real.log (D i : ℝ)) fun i ↦ (L i : ℝ) :=
    ⟨etaLD, hLD.le, fun i ↦ by
      rw [Nat.abs_cast]; exact (Real.log_le_iff_le_exp (hL0 i)).mp (hLX i)⟩
  have hDexp : IsExpBigO (fun i ↦ Real.log (D i : ℝ)) fun i ↦ (D i : ℝ) :=
    ⟨1, zero_le_one, fun i ↦ by rw [Nat.abs_cast, one_mul, Real.exp_log (hD0 i)]⟩
  have hrexp := IsExpBigO.of_le_polynomial hX hLexp (fun i ↦ (r i).cast_nonneg) hr
  obtain ⟨C, hC, hs⟩ := isExpBigO_sampleSize hX (fun i ↦ one_le_two.trans (hL i)) hr1
    (fun i ↦ by exact_mod_cast hD0 i) hLexp hrexp hDexp
  refine ⟨⌈C⌉₊, fun i ↦ Nat.clog_le_of_le_pow ?_⟩
  have h1 := hs i
  rw [Nat.abs_cast] at h1
  rw [← Nat.cast_le (α := ℝ)]
  refine h1.trans ?_
  rw [Nat.cast_pow, ← Real.exp_log (pow_pos (hD0 i) _), Real.log_pow]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (zero_le_one.trans (hX i)))

end WordLength

end TNLean.MPS.AreaLaw.ALVV
