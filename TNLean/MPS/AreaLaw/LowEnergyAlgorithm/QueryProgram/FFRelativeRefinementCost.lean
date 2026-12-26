/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.MatrixMultiplicationCost
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFDetectabilityCost
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFRelativeRefinementProgram
public import Mathlib.Analysis.Matrix.Order

/-!
# The frustration-free ground state at cost `n^{1 + o(1)} M(n)` for superpolynomially small errors

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, claims a randomized algorithm that finds the unique
ground state of a gapped frustration-free chain within an error `δ = n^{-ω(1)}` in time
`O(n^{1 + o(1)} M(n))`, where `M(n)` is the time to multiply two `n × n` matrices. This module
proves the bound for every accuracy with

  `log (1 / δ) ≤ C_δ (log (n + 2)) ^ a`,  `a < 3 / 2`.

For `a = 1` these are all the accuracies `δ = n^{-p}` with fixed `p`. For `1 < a < 3 / 2` they
include accuracies below every inverse power of `n`.

The algorithm runs the merge tree and the refinement of a whole subspace to the constant accuracy
`1 / 8`, and then refines the resulting vector with a trimming radius that follows its distance from
the ground state. The accuracy enters the bond dimension only through the area law, which
supplies an approximation of the ground state of bond `exp (Õ (log^{2/3} (n / δ)))`; this is
`n^{o(1)}` in the stated range.

**Scope restriction (accuracies below `exp (-C log^a n)` for every `a < 3 / 2`):** the source prints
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

/-- Sizes of the parameters of the refinement: the bond of the reference vector and the number of
rounds are `O((L + 2) ^ α)`. -/
private theorem exists_relRefinement_envelope {K γ C_δ a α : ℝ} {q : ℕ} (hK : 0 < K) (hq : 1 ≤ q)
    (hγ : 0 < γ) (hCδ : 0 ≤ C_δ) (ha1 : 1 ≤ a) (ha : a < 3 / 2) (hα : 0 < α) :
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
  obtain ⟨CD, hCD, href⟩ := ffReferenceBond_le_rpow_of_log_le (C_ε := C₁ + C_δ) hK hq hγ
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

/-- Output bond bound of the merge-tree and relative-refinement algorithm. -/
noncomputable def ffRelativeRefinementOutputBond (K_dg K_ff : ℝ) (L q : ℕ) (γ δ : ℝ) : ℕ :=
  relRefinementBond K_ff L q (ffDetectabilityOutputBond K_dg L q γ (1 / 8)) γ δ

/-- The explicit merge-tree, constant-accuracy detectability-refinement, and relative-refinement
query program for a frustration-free chain. It depends only on `(K_dg, K_ff, L, q, γ, δ, Φ, U)`
and neither on the oracle nor on the ground vector.
ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
noncomputable def ffRelativeRefinementProgram (K_dg K_ff : ℝ) {L q : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (γ δ : ℝ) (hγ : 0 < γ)
    (U : IntervalSamplingChoices L q) :
    ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)) :=
  let B := ffRelativeRefinementOutputBond K_dg K_ff L q γ δ
  ffDetectabilityProgram K_dg hq Φ h0 γ (1 / 8) hγ U >>=
    relativeRefinementProgram Φ h0 B (relRefinementRadius K_ff L q γ δ) (relRefinementRounds γ δ)

/-- **Theorem `t:unique` of ALVV for errors down to `exp (-C_δ log^a n)`, `a < 3 / 2`.** Fix the
local dimension `q ≥ 2`, the gap `γ > 0`, constants `C_δ ≥ 0` and `1 ≤ a < 3 / 2`, a matrix
multiplication exponent `ω ≥ 2`, and `ε > 0`. There are constants `K_dg, K_ff, C_out, C_cost > 0`
such that for every chain of length `L ≥ 2` with terms `0 ≤ hᵢ ≤ 1`, a unique zero-energy vector
`Γ` of norm one, and gap `γ` above it, and every error `δ` with
`log (1 / δ) ≤ C_δ (log (L + 2)) ^ a`, the explicit merge-tree and relative-refinement program
`ffRelativeRefinementProgram K_dg K_ff` satisfies, for every valid oracle,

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
    (ha : a < 3 / 2) (hω : 2 ≤ ω) (hCM : 1 ≤ C_M) (hε : 0 < ε) :
    ∃ K_dg K_ff C_out C_cost : ℝ, 0 < K_dg ∧ 0 < K_ff ∧ 0 < C_out ∧ 0 < C_cost ∧
      ∀ (L : ℕ), 2 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i), (∀ i, Φ.term i ≤ 1) →
      ∀ (Γ : EuclideanSpace ℂ (Fin L → Fin q)), ‖Γ‖ = 1 →
        Φ.hamiltonian *ᵥ Γ.ofLp = 0 →
        (∀ x : EuclideanSpace ℂ (Fin L → Fin q), Φ.hamiltonian *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → Real.log (1 / δ) ≤ C_δ * Real.log ((L : ℝ) + 2) ^ a →
        let Bout := ffRelativeRefinementOutputBond K_dg K_ff L q γ δ
        let prog := ffRelativeRefinementProgram K_dg K_ff hq Φ h0 γ δ hγ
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
  obtain ⟨K, hK, href⟩ := exists_ff_isOpenMPS_reference_subspace
  have hω0 : 0 < ω := by linarith only [hω]
  set α : ℝ := ε / (2 + ω)
  have hα : 0 < α := by positivity
  have hαε : (2 + ω) * α = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨K_dg, C₀, C₁, hKdg, hC₀, hC₁, hconst⟩ := exists_ffDetectability_success_matMulCost q γ 8 0
    ω C_M α hq hγ (by norm_num) le_rfl hω hCM hα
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
  refine ⟨K_dg, K, C_B, C₁ + CT * ((C₂ + 1) * C_B ^ ω), hKdg, hK, hCB0, by positivity, ?_⟩
  intro L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap δ hδ hδ1 hδlog
  obtain ⟨hB₀, hprog₀⟩ := hconst L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap (1 / 8)
    (by norm_num) (by norm_num) (by simp)
  set B₀ := ffDetectabilityOutputBond K_dg L q γ (1 / 8)
  set prog₀ := ffDetectabilityProgram K_dg hq Φ h0 γ (1 / 8) hγ
  obtain ⟨hD, hround⟩ := henv L δ hL hδ hδ1 hδlog
  obtain ⟨hc', hc64, hκ, hκ1, -⟩ := relRefinement_parameter_bounds hγ hδ hδ1
  have heps : 0 < c ^ 2 * (4 / (4 + γ) * δ) := by positivity
  have heps1 : c ^ 2 * (4 / (4 + γ) * δ) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hc.le (by linarith only [hc64]))).trans
      ((mul_le_of_le_one_left hδ.le hκ1).trans hδ1.le)
  obtain ⟨hDref, Uref, hUG, hUref⟩ :=
    href L q hq Φ h0 h1 γ hγ Γ hΓ1 hΓ huniq hgap _ heps heps1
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
  have hprog (U : IntervalSamplingChoices L q) :
      ffRelativeRefinementProgram K_dg K hq Φ h0 γ δ hγ U =
        prog₀ U >>= relativeRefinementProgram Φ h0 B ξ t := rfl
  refine ⟨hB.trans (mul_le_mul_of_nonneg_left (hmono ?_) hCB0.le), fun o ho ↦ ?_⟩
  · nlinarith only [hαε, mul_pos hω0 hα, hα]
  obtain ⟨hQ₀, hcost₀, Good, hGood, hprob, hspec⟩ := hprog₀ o ho
  refine ⟨fun U ↦ ?_, fun M hM U ↦ ?_, Good, hGood, hprob, fun U hU ↦ ?_⟩
  · rw [hprog, forallQueries_bind]
    exact ⟨hQ₀ U, forallQueries_isBondBounded_relativeRefinementProgram ho (by omega) Φ h0 B hξ t _⟩
  · rw [hprog, FreeM.cost_bind, matMulCost_relativeRefinementProgram_eq, Nat.cast_add]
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
        (FreeM.eval o (prog₀ U))) 0 := by dsimp only [z]; rw [hprog, FreeM.eval_bind]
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
    ∃ K_dg K_ff C_out C_cost : ℝ, 0 < K_dg ∧ 0 < K_ff ∧ 0 < C_out ∧ 0 < C_cost ∧
      ∀ (L : ℕ), 2 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i), (∀ i, Φ.term i ≤ 1) →
      ∀ (Γ : EuclideanSpace ℂ (Fin L → Fin q)), ‖Γ‖ = 1 →
        Φ.hamiltonian *ᵥ Γ.ofLp = 0 →
        (∀ x : EuclideanSpace ℂ (Fin L → Fin q), Φ.hamiltonian *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 2) ^ p →
        let Bout := ffRelativeRefinementOutputBond K_dg K_ff L q γ δ
        let prog := ffRelativeRefinementProgram K_dg K_ff hq Φ h0 γ δ hγ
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
  obtain ⟨K_dg, K_ff, C₀, C₁, hKdg, hKff, hC₀, hC₁, h⟩ :=
    exists_ffRelativeRefinement_success_matMulCost q γ
      (Real.log C_δ + p) 1 ω C_M ε hq hγ (by positivity) le_rfl (by norm_num) hω hCM hε
  refine ⟨K_dg, K_ff, C₀, C₁, hKdg, hKff, hC₀, hC₁,
    fun L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap δ hδ hδ1 hδL ↦
    h L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap δ hδ hδ1 ?_⟩
  have h2 := Real.log_le_log (by positivity) hδL
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity)] at h2
  rw [Real.rpow_one, add_mul]
  linarith only [h2, le_mul_of_one_le_right hlogC (one_le_log_add_two hL)]

end Headline

end TNLean.MPS.AreaLaw.ALVV
