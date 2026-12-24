/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.MatrixMultiplicationCost
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFDetectabilityCost
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFRelativeRefinementProgram
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFTreeProgramSpec

/-!
# The frustration-free ground state at cost `n^{1 + o(1)} M(n)` for superpolynomially small errors

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, claims a randomized algorithm that finds the unique
ground state of a gapped frustration-free chain within an error `δ = n^{-ω(1)}` in time
`O(n^{1 + o(1)} M(n))`, where `M(n)` is the time to multiply two `n × n` matrices. This module
proves the bound for every accuracy with

  `log (1 / δ) ≤ C_δ (log (n + 2)) ^ a`,  `a < 4 / 3`.

For `a = 1` these are all the accuracies `δ = n^{-p}` with fixed `p`. For `1 < a < 4 / 3` they
include accuracies below every inverse power of `n`.

The algorithm runs the merge tree and the refinement of a whole subspace to the constant accuracy
`1 / 8`, and then refines the resulting vector with a trimming radius that follows its distance from
the ground state. The accuracy enters the bond dimension only through the area law, which
supplies an approximation of the ground state of bond `exp (Õ (log^{3/4} (n / δ)))`; this is
`n^{o(1)}` in the stated range.

**Scope restriction (accuracies below `exp (-C log^a n)` for every `a < 4 / 3`):** the source prints
`δ = n^{-ω(1)}` without a lower bound. See
`docs/paper-gaps/alvv16_unique_ground_state_tree.tex`.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.exists_ffRelativeRefinement_success_matMulCost`: the theorem.
* `TNLean.MPS.AreaLaw.ALVV.exists_ffRelativeRefinement_success_matMulCost_of_poly`: the case of an
  inverse polynomial error.
-/

public section

open Cslib Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section Envelopes

/-- Young's inequality in the form `C x ^ β ≤ α x + C'` for `β < 1`. -/
private theorem exists_mul_rpow_le_add {C α β : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : ℝ, 0 ≤ x → C * x ^ β ≤ α * x + C' := by
  set y := (C / α ^ β) ^ (1 / (1 - β))
  have hαβ : 0 < α ^ β := Real.rpow_pos_of_pos hα β
  have hy : 0 ≤ y := by positivity
  have hyβ : y ^ (1 - β) = C / α ^ β := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith only [hβ1]),
      Real.rpow_one]
  refine ⟨y, hy, fun x hx ↦ ?_⟩
  have h := Real.geom_mean_le_arith_mean2_weighted hβ0 (by linarith only [hβ1] : 0 ≤ 1 - β)
    (mul_nonneg hα.le hx) hy (by ring)
  rw [hyβ, Real.mul_rpow hα.le hx] at h
  have h1 : α ^ β * x ^ β * (C / α ^ β) = C * x ^ β := by field_simp
  rw [h1] at h
  have h2 : β * (α * x) ≤ 1 * (α * x) :=
    mul_le_mul_of_nonneg_right hβ1.le (mul_nonneg hα.le hx)
  have h3 : (1 - β) * y ≤ 1 * y := mul_le_mul_of_nonneg_right (by linarith only [hβ0]) hy
  linarith only [h, h2, h3]

/-- `1 ≤ log (L + 2)` for `L ≥ 2`. -/
private theorem one_le_log_add_two {L : ℕ} (hL : 2 ≤ L) : 1 ≤ Real.log ((L : ℝ) + 2) := by
  have h4 : (4 : ℝ) ≤ (L : ℝ) + 2 := by exact_mod_cast (show 4 ≤ L + 2 by omega)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1)
    ((by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 4).trans h4)

/-- **The reference bond is subpolynomial for quasi-polynomial accuracies.** If
`log (1 / ε) ≤ C_ε (log (L + 2)) ^ a` with `1 ≤ a < 4 / 3`, then the area law supplies a reference
vector of bond `O((L + 2) ^ α)` within the squared error `ε`, for every `α > 0`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
private theorem dgReferenceBond_le_rpow_of_log_le {K γ C_ε a α : ℝ} {q : ℕ} (hK : 0 < K)
    (hq : 1 ≤ q) (hγ : 0 < γ) (hCε : 0 ≤ C_ε) (ha1 : 1 ≤ a) (ha : a < 4 / 3) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (ε : ℝ), 2 ≤ L → 0 < ε → ε ≤ 1 →
      Real.log (1 / ε) ≤ C_ε * Real.log ((L : ℝ) + 2) ^ a →
      (dgReferenceBond K L q 1 γ ε : ℝ) ≤ C * ((L : ℝ) + 2) ^ α := by
  set g := min γ 1
  have hg : 0 < g := lt_min hγ zero_lt_one
  have hlogg : 0 ≤ Real.log (1 / g) := Real.log_nonneg ((one_le_div hg).2 (min_le_right γ 1))
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  set u := 1 + Real.log (q : ℝ) + Real.log (1 / g)
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hlogq, hlogg]
  have ha0 : 0 < a := by linarith only [ha1]
  -- an exponent `s` with `(3 / 4 + s) a < 1`
  set s := (1 / a - 3 / 4) / 2
  have hs : 0 < s := by
    have h : 3 / 4 < 1 / a := by rw [lt_div_iff₀ ha0]; linarith only [ha]
    dsimp only [s]; linarith only [h]
  set β := a * (3 / 4 + s)
  have hβ : β = 3 / 8 * a + 1 / 2 := by dsimp only [β, s]; field_simp; ring
  set M := K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * u) * (1 + 1 / s)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  set C_b := 16 + Real.log (1 / g) + Real.log 32 + 1 + C_ε
  have hlog32 : 0 ≤ Real.log (32 : ℝ) := Real.log_nonneg (by norm_num)
  have hCb : 0 ≤ C_b := by dsimp only [C_b]; linarith only [hlogg, hlog32, hCε]
  obtain ⟨C', _, hyoung⟩ := exists_mul_rpow_le_add (C := M * C_b ^ (3 / 4 + s)) (α := α) (β := β)
    (by positivity) hα (by rw [hβ]; linarith only [ha0]) (by rw [hβ]; linarith only [ha])
  refine ⟨Real.exp C', Real.exp_pos _, fun L ε hL hε hε1 hεlog ↦ ?_⟩
  set ℓ := Real.log ((L : ℝ) + 2)
  have hℓ : 1 ≤ ℓ := one_le_log_add_two hL
  have hℓa : 1 ≤ ℓ ^ a := Real.one_le_rpow hℓ ha0.le
  have hℓℓa : ℓ ≤ ℓ ^ a := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hℓ ha1
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set b := 16 + Real.log (1 / g) + Real.log (32 * ((1 : ℕ) : ℝ) * ((L : ℝ) + 1) / ε)
  have hb1 : 1 ≤ b := by
    have h1 : 0 ≤ Real.log (32 * ((1 : ℕ) : ℝ) * ((L : ℝ) + 1) / ε) :=
      Real.log_nonneg ((one_le_div hε).2 (by push_cast; linarith only [hε1, hL0]))
    dsimp only [b]; linarith only [hlogg, h1]
  have hbC : b ≤ C_b * ℓ ^ a := by
    have h1 : Real.log (32 * ((1 : ℕ) : ℝ) * ((L : ℝ) + 1) / ε) ≤
        Real.log 32 + ℓ + C_ε * ℓ ^ a := by
      rw [Nat.cast_one, mul_one, div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity)]
      have h2 := Real.log_le_log (by positivity) (by linarith only : (L : ℝ) + 1 ≤ (L : ℝ) + 2)
      linarith only [hεlog, h2]
    have h3 := mul_le_mul_of_nonneg_left hℓa
      (by linarith only [hlogg, hlog32] : 0 ≤ 16 + Real.log (1 / g) + Real.log 32)
    dsimp only [b, C_b]
    linarith only [h1, h3, hℓℓa]
  have hb34 : 1 ≤ b ^ (3 / 4 : ℝ) := Real.one_le_rpow hb1 (by norm_num)
  have hbound : dgReferenceLogBound K L q 1 γ ε ≤ M * b ^ (3 / 4 + s) := by
    have h1 : 1 + Real.log b ≤ (1 + 1 / s) * b ^ s := by
      have h2 := Real.log_le_rpow_div (by linarith only [hb1] : 0 ≤ b) hs
      have h3 : 1 ≤ b ^ s := Real.one_le_rpow hb1 hs.le
      rw [add_mul, one_mul, one_div_mul_eq_div]
      linarith only [h2, h3]
    have h4 : u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u ≤
        (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * u) * b ^ (3 / 4 : ℝ) := by
      have h5 : 0 ≤ u ^ 3 / g := by positivity
      linarith only [mul_le_mul_of_nonneg_left hb34 h5]
    change K * (u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ) * u) * (1 + Real.log b) ≤ _
    have h6 : 0 ≤ 1 + Real.log b := by linarith only [Real.log_nonneg hb1]
    calc _ ≤ K * ((u ^ 3 / g + (1 / g) ^ (1 / 4 : ℝ) * u) * b ^ (3 / 4 : ℝ)) *
          ((1 + 1 / s) * b ^ s) := by gcongr
      _ = M * (b ^ (3 / 4 : ℝ) * b ^ s) := by dsimp only [M]; ring
      _ = _ := by rw [← Real.rpow_add (by linarith only [hb1])]
  have hfinal : dgReferenceLogBound K L q 1 γ ε ≤ α * ℓ + C' := by
    refine hbound.trans (le_trans ?_ (hyoung ℓ (by linarith only [hℓ])))
    calc M * b ^ (3 / 4 + s) ≤ M * (C_b * ℓ ^ a) ^ (3 / 4 + s) := by
          gcongr
      _ = M * C_b ^ (3 / 4 + s) * ℓ ^ β := by
          rw [Real.mul_rpow hCb (by positivity), ← Real.rpow_mul (by linarith only [hℓ])]; ring
  have hcast : (dgReferenceBond K L q 1 γ ε : ℝ) ≤ Real.exp (dgReferenceLogBound K L q 1 γ ε) := by
    rw [dgReferenceBond, one_pow, one_mul]
    exact Nat.floor_le (Real.exp_pos _).le
  calc _ ≤ Real.exp (α * ℓ + C') := hcast.trans (Real.exp_le_exp.mpr hfinal)
    _ = Real.exp C' * ((L : ℝ) + 2) ^ α := by
        rw [Real.exp_add, Real.rpow_def_of_pos (by positivity), mul_comm, mul_comm α]

/-- Sizes of the parameters of the refinement: the bond of the reference vector and the number of
rounds are `O((L + 2) ^ α)`. -/
private theorem exists_relRefinement_envelope {K γ C_δ a α : ℝ} {q : ℕ} (hK : 0 < K) (hq : 1 ≤ q)
    (hγ : 0 < γ) (hCδ : 0 ≤ C_δ) (ha1 : 1 ≤ a) (ha : a < 4 / 3) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (δ : ℝ), 2 ≤ L → 0 < δ → δ < 1 →
      Real.log (1 / δ) ≤ C_δ * Real.log ((L : ℝ) + 2) ^ a →
      (relRefinementReferenceBond K L q γ δ : ℝ) ≤ C * ((L : ℝ) + 2) ^ α ∧
      (relRefinementRounds γ δ : ℝ) ≤ C * ((L : ℝ) + 2) ^ α := by
  obtain ⟨hc, hc64, hκ, hκ1, -⟩ := relRefinement_parameter_bounds hγ
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  set c := relRefinementConst γ
  set κ := 4 / (4 + γ)
  set g := γ / (4 + γ)
  have hg : 0 < g := div_pos hγ (by linarith only [hγ])
  have hc2 : c ^ 2 * κ ≤ 1 :=
    (mul_le_of_le_one_left hκ.le (pow_le_one₀ hc.le (by linarith only [hc64]))).trans hκ1
  have hcκ : 0 < c ^ 2 * κ := by positivity
  set C₁ := Real.log (1 / (c ^ 2 * κ))
  have hC₁ : 0 ≤ C₁ := Real.log_nonneg ((one_le_div hcκ).mpr hc2)
  obtain ⟨CD, hCD, href⟩ := dgReferenceBond_le_rpow_of_log_le (C_ε := C₁ + C_δ) hK hq hγ
    (by linarith only [hC₁, hCδ]) ha1 ha hα
  have ha0 : 0 < a := by linarith only [ha1]
  set CT := C_δ * (a / α) ^ a / (g / 2) + 1
  have hCT : 0 < CT := by positivity
  refine ⟨CD + CT, by positivity, fun L δ hL hδ hδ1 hδlog ↦ ?_⟩
  set ℓ := Real.log ((L : ℝ) + 2)
  have hℓ : 1 ≤ ℓ := one_le_log_add_two hL
  have hℓa : 1 ≤ ℓ ^ a := Real.one_le_rpow hℓ ha0.le
  have hX : (1 : ℝ) ≤ (L : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hZ : 1 ≤ ((L : ℝ) + 2) ^ α := Real.one_le_rpow hX hα.le
  constructor
  · refine (href L (c ^ 2 * (κ * δ)) hL (by positivity) ?_ ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hCT]) (by positivity))
    · rw [← mul_assoc]; exact (mul_le_of_le_one_right hcκ.le hδ1.le).trans hc2
    · rw [← mul_assoc, one_div, mul_inv, ← one_div, ← one_div,
        Real.log_mul (by positivity) (by positivity), add_mul]
      exact add_le_add (le_mul_of_one_le_right hC₁ hℓa) hδlog
  · have h1 : ℓ ^ a ≤ (a / α) ^ a * ((L : ℝ) + 2) ^ α := by
      have h2 := Real.log_le_rpow_div (by linarith only [hX] : (0 : ℝ) ≤ (L : ℝ) + 2)
        (div_pos hα ha0)
      calc ℓ ^ a ≤ (((L : ℝ) + 2) ^ (α / a) / (α / a)) ^ a := by gcongr
        _ = _ := by
            rw [div_eq_mul_inv, inv_div, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ ha0.ne', mul_comm]
    have h3 : Real.log (1 / δ) / (g / 2) ≤
        C_δ * (a / α) ^ a / (g / 2) * ((L : ℝ) + 2) ^ α := by
      calc _ ≤ C_δ * ((a / α) ^ a * ((L : ℝ) + 2) ^ α) / (g / 2) := by
            gcongr; exact hδlog.trans (mul_le_mul_of_nonneg_left h1 hCδ)
        _ = _ := by ring
    have h4 : 0 ≤ Real.log (1 / δ) / (g / 2) :=
      div_nonneg (Real.log_nonneg ((one_le_div hδ).mpr hδ1.le)) (by positivity)
    have h5 := (Nat.ceil_lt_add_one h4).le
    calc (relRefinementRounds γ δ : ℝ) ≤ Real.log (1 / δ) / (g / 2) + 1 := h5
      _ ≤ CT * ((L : ℝ) + 2) ^ α := by dsimp only [CT]; linarith only [h3, hZ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hCD]) (by positivity)

/-- The cost of `t` rounds and of the final query at bond `B ≤ Y`, for `b × b` multiplication at
cost `M b ≤ C_M b ^ ω`. -/
private theorem relRefinement_cost_le {C_M ω : ℝ} (hCM : 1 ≤ C_M) (hω : 2 ≤ ω) {M : ℕ → ℕ}
    (hM : ∀ b : ℕ, (M b : ℝ) ≤ C_M * (b : ℝ) ^ ω) {L q t B : ℕ} {X A Y : ℝ} (hX : 1 ≤ X)
    (hA : 1 ≤ A) (hY : 1 ≤ Y) (hLX : (L : ℝ) ≤ X) (ht : (t : ℝ) ≤ A) (hB : (B : ℝ) ≤ Y) :
    ((t * (applyAffineFilterCost L q (q ^ 2) 1 B + collectiveTrimMatMulCost M L q 1 (q ^ 2 * B)) +
        ritzExtractMatMulCost M L q 1 B : ℕ) : ℝ) ≤
      ((2 + q ^ 6 + q * (C_M * ((q : ℝ) ^ 2) ^ ω)) + (1 + q ^ 2 * (q ^ 4 + 1) ^ 2 * C_M)) *
        (X * A * Y ^ ω) := by
  have hω0 : 0 ≤ ω := by linarith only [hω]
  set T := Y ^ ω
  have hT1 : 1 ≤ T := Real.one_le_rpow hY hω0
  have hT0 : 0 ≤ T := by linarith only [hT1]
  have hCM0 : 0 ≤ C_M := by linarith only [hCM]
  have hX0 : 0 ≤ X := by linarith only [hX]
  have hA0 : 0 ≤ A := by linarith only [hA]
  have hB2 : (B : ℝ) ^ 2 ≤ T := by
    calc (B : ℝ) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg B) hB 2
      _ = Y ^ (2 : ℝ) := by norm_cast
      _ ≤ T := Real.rpow_le_rpow_of_exponent_le hY hω
  have hMB : (M B : ℝ) ≤ C_M * T := (hM B).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg B) hB hω0) hCM0)
  have hMqB : (M (1 * (q ^ 2 * B)) : ℝ) ≤ C_M * ((q : ℝ) ^ 2) ^ ω * T := by
    refine (hM _).trans ?_
    rw [one_mul, Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      mul_assoc]
    have h := Real.rpow_le_rpow (Nat.cast_nonneg B) hB hω0
    gcongr
  have hXT : 1 ≤ X * T := one_le_mul_of_one_le_of_one_le hX hT1
  have hround : ((1 + 1 * L * q ^ 2 * (q ^ 2) ^ 2 * B ^ 2 + (1 + L * q * M (1 * (q ^ 2 * B))) : ℕ) :
      ℝ) ≤ (2 + q ^ 6 + q * (C_M * ((q : ℝ) ^ 2) ^ ω)) * (X * T) := by
    have h1 : (L : ℝ) * (B : ℝ) ^ 2 ≤ X * T := by gcongr
    have h2 : (L : ℝ) * (M (1 * (q ^ 2 * B)) : ℝ) ≤ X * (C_M * ((q : ℝ) ^ 2) ^ ω * T) := by gcongr
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 6)
    have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) q)
    push_cast at h4 ⊢
    linarith only [h3, h4, hXT]
  have hritz : ((1 + L * q ^ 2 * (q ^ 4 + 1) ^ 2 * M B * 1 ^ 3 : ℕ) : ℝ) ≤
      (1 + q ^ 2 * (q ^ 4 + 1) ^ 2 * C_M) * (X * T) := by
    have h1 : (L : ℝ) * (M B : ℝ) ≤ X * (C_M * T) := by gcongr
    have h2 := mul_le_mul_of_nonneg_left h1
      (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2 * ((q : ℝ) ^ 4 + 1) ^ 2)
    push_cast
    linarith only [h2, hXT]
  simp only [applyAffineFilterCost, collectiveTrimMatMulCost, ritzExtractMatMulCost]
  rw [Nat.cast_add, Nat.cast_mul]
  have h1 := mul_le_mul ht hround (Nat.cast_nonneg _) hA0
  have h2 : (1 + q ^ 2 * (q ^ 4 + 1) ^ 2 * C_M) * (X * T) ≤
      A * ((1 + q ^ 2 * (q ^ 4 + 1) ^ 2 * C_M) * (X * T)) :=
    le_mul_of_one_le_left (by positivity) hA
  linarith only [h1, h2, hritz]

end Envelopes

section Headline

/-- **Theorem `t:unique` of ALVV for errors down to `exp (-C_δ log^a n)`, `a < 4 / 3`.** Fix the
local dimension `q ≥ 2`, the gap `γ > 0`, constants `C_δ ≥ 0` and `1 ≤ a < 4 / 3`, a matrix
multiplication exponent `ω ≥ 2`, and `ε > 0`. For every chain of length `L ≥ 2` with terms
`0 ≤ hᵢ ≤ 1`, a unique zero-energy vector `Γ` of norm one, and gap `γ` above it, and every error `δ`
with `log (1 / δ) ≤ C_δ (log (L + 2)) ^ a`, there is an oracle-independent program such that, for
every valid oracle,

* the declared bond of every query is correct;
* the cost is at most `C_cost (L + 2) ^ (1 + ω + ε)` whenever `b × b` matrices are multiplied at
  cost `M b ≤ C_M b ^ ω`; and
* with probability greater than `1 - 1 / L` the output is a unit vector `z` with
  `1 - δ ≤ |⟪z, Γ⟫|` and bond at most `C_out (L + 2) ^ (1 + ε)`.

The cost is the printed `n^{1 + o(1)} M(n)` for `M(n) = n ^ ω`. For `a > 1` the range of `δ`
contains errors below every inverse power of `L`.
ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
theorem exists_ffRelativeRefinement_success_matMulCost
    (q : ℕ) (γ C_δ a ω C_M ε : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) (hCδ : 0 ≤ C_δ) (ha1 : 1 ≤ a)
    (ha : a < 4 / 3) (hω : 2 ≤ ω) (hCM : 1 ≤ C_M) (hε : 0 < ε) :
    ∃ C_out C_cost : ℝ, 0 < C_out ∧ 0 < C_cost ∧
      ∀ (L : ℕ), 2 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q), (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) →
      ∀ (Γ : EuclideanSpace ℂ (Fin L → Fin q)), ‖Γ‖ = 1 →
        Φ.hamiltonian *ᵥ Γ.ofLp = 0 →
        (∀ x : EuclideanSpace ℂ (Fin L → Fin q), Φ.hamiltonian *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → Real.log (1 / δ) ≤ C_δ * Real.log ((L : ℝ) + 2) ^ a →
        ∃ (Bout : ℕ) (prog : IntervalSamplingChoices L q →
            ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q))),
          (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (1 + ε) ∧
          ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
            (∀ U, ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
            (∀ M : ℕ → ℕ, (∀ b : ℕ, (M b : ℝ) ≤ C_M * (b : ℝ) ^ ω) → ∀ U,
              ((FreeM.cost o (ALVVQuery.matMulCost M) (prog U) : ℕ) : ℝ) ≤
                C_cost * ((L : ℝ) + 2) ^ (1 + ω + ε)) ∧
            ∃ Good : Set (IntervalSamplingChoices L q),
              MeasurableSet Good ∧
              1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
              ∀ U ∈ Good,
                let z := FreeM.eval o (prog U) 0
                ‖z‖ = 1 ∧ IsOpenMPS L q Bout (fun x ↦ z x) ∧ 1 - δ ≤ ‖⟪z, Γ⟫_ℂ‖ := by
  obtain ⟨K, hK, href⟩ := exists_dg_isOpenMPS_reference_subspace_of_gap
  have hω0 : 0 < ω := by linarith only [hω]
  set α : ℝ := ε / (2 + ω)
  have hα : 0 < α := by positivity
  have hαε : (2 + ω) * α = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨C₀, C₁, hC₀, hC₁, hconst⟩ := exists_ffDetectability_success_matMulCost q γ 8 0 ω C_M α
    hq hγ (by norm_num) le_rfl hω hCM hα
  obtain ⟨C₂, hC₂, henv⟩ := exists_relRefinement_envelope hK (by omega : 1 ≤ q) hγ hCδ ha1 ha hα
  set c := relRefinementConst γ
  have hc : 0 < c := (relRefinement_parameter_bounds hγ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)).1
  set C_B := C₀ + C₂ * (1 + 2 / c ^ 2) + 1
  have hCB : 1 ≤ C_B := le_add_of_nonneg_left (by positivity)
  set CT := (2 + q ^ 6 + q * (C_M * ((q : ℝ) ^ 2) ^ ω)) + (1 + q ^ 2 * (q ^ 4 + 1) ^ 2 * C_M)
  have hCM0 : 0 < C_M := by linarith only [hCM]
  have hCT : 0 < CT := by positivity
  have hCB0 : 0 < C_B := by linarith only [hCB]
  refine ⟨C_B, C₁ + CT * ((C₂ + 1) * C_B ^ ω), hCB0, by positivity, ?_⟩
  intro L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap δ hδ hδ1 hδlog
  obtain ⟨B₀, prog₀, hB₀, hprog₀⟩ := hconst L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap (1 / 8)
    (by norm_num) (by norm_num) (by simp)
  obtain ⟨hD, hround⟩ := henv L δ hL hδ hδ1 hδlog
  have hΓ0 : Γ ≠ 0 := by rintro rfl; simp at hΓ1
  let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  obtain ⟨hmin0, hGeq, hdim1⟩ := minEigenvalue_eq_zero_of_ff hq Φ h0 hγ Γ hΓ0 hΓ huniq hgap
  obtain ⟨hc', hc64, hκ, hκ1, -⟩ := relRefinement_parameter_bounds hγ hδ hδ1
  have heps : 0 < c ^ 2 * (4 / (4 + γ) * δ) := by positivity
  have heps1 : c ^ 2 * (4 / (4 + γ) * δ) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc.le (by linarith only [hc64]))).trans
      ((mul_le_of_le_one_left hδ.le hκ1).trans hδ1.le)
  obtain ⟨hDref, Uref, hUG, hUref⟩ : 1 ≤ relRefinementReferenceBond K L q γ δ ∧
      ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
        Submodule.IsCloseTo (c ^ 2 * (4 / (4 + γ) * δ)) U (ℂ ∙ Γ) ∧
        ∀ y ∈ U, IsOpenMPS L q (relRefinementReferenceBond K L q γ δ) (fun z ↦ y z) := by
    obtain ⟨h2, U, _, h3, _, h5⟩ := href K le_rfl L q (by omega) Φ h0 h1 γ hγ
      (by simpa only [hmin0, zero_add] using hgap) _ heps heps1
    rw [hdim1] at h2
    simp only [hdim1] at h5
    rw [hGeq] at h3
    exact ⟨h2, U, h3, h5⟩
  set B := relRefinementBond K L q B₀ γ δ
  set ξ := relRefinementRadius K L q γ δ
  set t := relRefinementRounds γ δ
  have hξ : ∀ n, 0 < ξ n := fun n ↦ by
    have hR : 0 < relRefinementRatio γ δ n := hδ.trans_le (le_max_right _ _)
    have hD0 : (0 : ℝ) < relRefinementReferenceBond K L q γ δ := by exact_mod_cast hDref
    change 0 < c * √(4 / (4 + γ) * relRefinementRatio γ δ n) /
      √((relRefinementReferenceBond K L q γ δ : ℝ) * ((L : ℝ) + 1))
    positivity
  set X : ℝ := (L : ℝ) + 2
  have hX : 1 ≤ X := by dsimp only [X]; linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hX0 : 0 < X := by linarith only [hX]
  have hmono {i j : ℝ} (h : i ≤ j) : X ^ i ≤ X ^ j := Real.rpow_le_rpow_of_exponent_le hX h
  have hB : (B : ℝ) ≤ C_B * X ^ (1 + α) := by
    have hXα : X ^ (1 + α) = X ^ α * X := by rw [add_comm, Real.rpow_add_one hX0.ne']
    have h2 : 0 ≤ (relRefinementReferenceBond K L q γ δ : ℝ) * (1 + 2 * ((L : ℝ) + 1) / c ^ 2) := by
      positivity
    have h3 := (Nat.ceil_lt_add_one h2).le
    have h4 : (relRefinementReferenceBond K L q γ δ : ℝ) * (1 + 2 * ((L : ℝ) + 1) / c ^ 2) ≤
        C₂ * (1 + 2 / c ^ 2) * X ^ (1 + α) := by
      have h5 : 1 + 2 * ((L : ℝ) + 1) / c ^ 2 ≤ (1 + 2 / c ^ 2) * X := by
        have h6 : 2 * ((L : ℝ) + 1) / c ^ 2 ≤ 2 / c ^ 2 * X := by
          rw [div_mul_eq_mul_div]; gcongr; dsimp only [X]; linarith only
        linarith only [h6, hX]
      calc _ ≤ (C₂ * X ^ α) * ((1 + 2 / c ^ 2) * X) := by gcongr
        _ = _ := by rw [hXα]; ring
    have h7 : (B₀ : ℝ) ≤ C₀ * X ^ (1 + α) := by simpa only [mul_zero, add_zero] using hB₀
    have h8 : 1 ≤ X ^ (1 + α) := Real.one_le_rpow hX (by positivity)
    have h9 : 0 ≤ C₀ * X ^ (1 + α) := by positivity
    have h10 : 0 ≤ C₂ * (1 + 2 / c ^ 2) * X ^ (1 + α) := by positivity
    have h11 : (B : ℝ) = max (B₀ : ℝ) (⌈(relRefinementReferenceBond K L q γ δ : ℝ) *
      (1 + 2 * ((L : ℝ) + 1) / c ^ 2)⌉₊ : ℝ) := Nat.cast_max _ _
    rw [h11]
    refine max_le ?_ ?_ <;> dsimp only [C_B] <;> linarith only [h3, h4, h7, h8, h9, h10]
  refine ⟨B, fun U ↦ prog₀ U >>= relativeRefinementProgram Φ h0 B ξ t,
    hB.trans (mul_le_mul_of_nonneg_left (hmono ?_) hCB0.le), fun o ho ↦ ?_⟩
  · nlinarith only [hαε, mul_pos hω0 hα, hα]
  obtain ⟨hQ₀, hcost₀, Good, hGood, hprob, hspec⟩ := hprog₀ o ho
  refine ⟨fun U ↦ ?_, fun M hM U ↦ ?_, Good, hGood, hprob, fun U hU ↦ ?_⟩
  · rw [forallQueries_bind]
    exact ⟨hQ₀ U, forallQueries_isBondBounded_relativeRefinementProgram ho (by omega) Φ h0 B hξ t _⟩
  · rw [FreeM.cost_bind, matMulCost_relativeRefinementProgram_eq, Nat.cast_add]
    have h2 := hcost₀ M hM U
    have h3 := relRefinement_cost_le (q := q) hCM hω hM hX (A := (C₂ + 1) * X ^ α)
      (Y := C_B * X ^ (1 + α)) (L := L) (t := t) (B := B)
      (one_le_mul_of_one_le_of_one_le (by linarith only [hC₂]) (Real.one_le_rpow hX hα.le))
      (one_le_mul_of_one_le_of_one_le hCB (Real.one_le_rpow hX (by positivity)))
      (by dsimp only [X]; linarith only)
      (hround.trans (mul_le_mul_of_nonneg_right (by linarith only) (by positivity))) hB
    have h4 : X ^ (1 + ω * (1 + 2 * 0) + α) ≤ X ^ (1 + ω + ε) :=
      hmono (by nlinarith only [hαε, mul_pos hω0 hα, hα])
    have h5 : X * ((C₂ + 1) * X ^ α) * (C_B * X ^ (1 + α)) ^ ω =
        (C₂ + 1) * C_B ^ ω * X ^ (1 + α + (1 + α) * ω) := by
      rw [Real.mul_rpow hCB0.le (by positivity), ← Real.rpow_mul hX0.le,
        Real.rpow_add hX0 (1 + α), add_comm 1 α, Real.rpow_add_one hX0.ne']
      ring
    have h6 : X ^ (1 + α + (1 + α) * ω) ≤ X ^ (1 + ω + ε) :=
      hmono (by nlinarith only [hαε, mul_pos hω0 hα, hα])
    rw [h5] at h3
    have h7 := mul_le_mul_of_nonneg_left h4 hC₁.le
    have h8 := mul_le_mul_of_nonneg_left h6
      (by positivity : 0 ≤ CT * ((C₂ + 1) * C_B ^ ω))
    rw [add_mul]
    refine add_le_add (h2.trans h7) (h3.trans (le_trans (le_of_eq ?_) h8))
    ring
  · intro z
    obtain ⟨hz1, hzB, hzΓ⟩ := hspec U hU
    have hz : z = FreeM.eval o (relativeRefinementProgram Φ h0 B ξ t
        (FreeM.eval o (prog₀ U))) 0 := by dsimp only [z]; rw [FreeM.eval_bind]
    rw [hz]
    exact relativeRefinementProgram_spec ho Φ h0 h1 hγ hδ hδ1 hΓ1 hΓ huniq hgap hDref hUG hUref
      hz1 hzB (by linarith only [hzΓ])

/-- **Theorem `t:unique` of ALVV for inverse polynomial errors.** The bounds
`cost ≤ C_cost (L + 2) ^ (1 + ω + ε)` and `bond ≤ C_out (L + 2) ^ (1 + ε)` hold for every
`δ` with `1 / δ ≤ C_δ (L + 2) ^ p`; the exponent `p` enters the constants only. This is the range in
which the printed proof invokes the area law, lines 1840–1843.
ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
theorem exists_ffRelativeRefinement_success_matMulCost_of_poly
    (q : ℕ) (γ C_δ p ω C_M ε : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) (hCδ : 1 ≤ C_δ) (hp : 0 ≤ p)
    (hω : 2 ≤ ω) (hCM : 1 ≤ C_M) (hε : 0 < ε) :
    ∃ C_out C_cost : ℝ, 0 < C_out ∧ 0 < C_cost ∧
      ∀ (L : ℕ), 2 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q), (∀ i, 0 ≤ Φ.term i) → (∀ i, Φ.term i ≤ 1) →
      ∀ (Γ : EuclideanSpace ℂ (Fin L → Fin q)), ‖Γ‖ = 1 →
        Φ.hamiltonian *ᵥ Γ.ofLp = 0 →
        (∀ x : EuclideanSpace ℂ (Fin L → Fin q), Φ.hamiltonian *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 2) ^ p →
        ∃ (Bout : ℕ) (prog : IntervalSamplingChoices L q →
            ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q))),
          (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (1 + ε) ∧
          ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
            (∀ U, ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
            (∀ M : ℕ → ℕ, (∀ b : ℕ, (M b : ℝ) ≤ C_M * (b : ℝ) ^ ω) → ∀ U,
              ((FreeM.cost o (ALVVQuery.matMulCost M) (prog U) : ℕ) : ℝ) ≤
                C_cost * ((L : ℝ) + 2) ^ (1 + ω + ε)) ∧
            ∃ Good : Set (IntervalSamplingChoices L q),
              MeasurableSet Good ∧
              1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
              ∀ U ∈ Good,
                let z := FreeM.eval o (prog U) 0
                ‖z‖ = 1 ∧ IsOpenMPS L q Bout (fun x ↦ z x) ∧ 1 - δ ≤ ‖⟪z, Γ⟫_ℂ‖ := by
  have hlogC : 0 ≤ Real.log C_δ := Real.log_nonneg hCδ
  obtain ⟨C₀, C₁, hC₀, hC₁, h⟩ := exists_ffRelativeRefinement_success_matMulCost q γ
    (Real.log C_δ + p) 1 ω C_M ε hq hγ (by positivity) le_rfl (by norm_num) hω hCM hε
  refine ⟨C₀, C₁, hC₀, hC₁, fun L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap δ hδ hδ1 hδL ↦
    h L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap δ hδ hδ1 ?_⟩
  have h2 := Real.log_le_log (by positivity) hδL
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)] at h2
  rw [Real.rpow_one, add_mul]
  linarith only [h2, le_mul_of_one_le_right hlogC (one_le_log_add_two hL)]

end Headline

end TNLean.MPS.AreaLaw.ALVV
