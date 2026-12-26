/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.MatrixMultiplicationCost
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFTreeProgramSpec
public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFDetectabilityProgram
public import Mathlib.Analysis.Matrix.Order
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.FFTreeMergeCostBounds
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTree.IndependentIntervalProbability
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The frustration-free ground state at the cost of `n` matrix multiplications of size `n`

ALVV, arXiv:1602.08828v2, Theorem `t:unique`, claims a randomized algorithm that finds the unique
ground state of a gapped frustration-free chain in time `O(n^{1 + o(1)} M(n))`, where `M(n)` is the
time to multiply two `n × n` matrices. This module proves the bound for the merge tree of the paper
followed by the refinement with the detectability operator.

If `b × b` matrices are multiplied and decomposed at cost at most `C b^ω`, with `ω ≥ 2`, and
the target error satisfies `1 / δ ≤ C (n + 2)^p`, then for every `ε > 0` the cost is
`O(n^{1 + ω (1 + 2 p) + ε})`. For errors that decay more slowly than every power of `n` the exponent
is `1 + ω + ε` for every `ε > 0`, which is the printed `n^{1 + o(1)} M(n)`. For smaller errors the
fixed trimming radius costs the term `2 p ω`; `QueryProgram/FFRelativeRefinementCost.lean` removes
it with a radius that follows the distance from the ground state.

The exponent has two parts. All matrices have size at most `n^{1 + 2 p + o(1)}`, because the
trimming radius is of order `δ / √n` up to factors `n^{o(1)}`, and trimming at radius `ξ` leaves
bond `O(1 / ξ²)` up to the same factors. There are `n^{1 + o(1)}` such matrices, because the merge
tree has logarithmic depth and the refinement has `O(log (1 / δ))` rounds.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.exists_ffDetectability_success_matMulCost`: Theorem
  `t:unique` with a fixed trimming radius.

**Local fix (last step and accuracy):** see
`docs/paper-gaps/alvv16_unique_ground_state_tree.tex`. The convention for declared costs is recorded
in `docs/paper-gaps/alvv16_cost_model.tex`.
-/

@[expose] public section

open ManyBody (interval)
open Cslib Matrix
open scoped InnerProductSpace MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

section Envelopes

/-- **Total cost with all sizes bounded.** Let the numbers of vectors, words, rounds and tree levels
be at most `A`, the matrix sizes at most `Y`, and the length at most `X`. If `M b ≤ C_M b ^ ω` with
`ω ≥ 2`, then the merge tree and the refinement together cost at most a constant times
`X A⁸ Y ^ ω`. Supporting ALVV, arXiv:1602.08828v2, Theorem `t:unique`. -/
private theorem matMul_total_le {M : ℕ → ℕ} {C_M ω : ℝ} (hCM : 1 ≤ C_M) (hω : 2 ≤ ω)
    (hM : ∀ b : ℕ, (M b : ℝ) ≤ C_M * (b : ℝ) ^ ω)
    {L q width D Bop power s count t Bout : ℕ} {xi X A Y : ℝ}
    (hX : 1 ≤ X) (hA : 1 ≤ A) (hY : 1 ≤ Y) (hLX : (L : ℝ) ≤ X) (hL1 : 1 ≤ L)
    (hs : (s : ℝ) ≤ A) (hcount : (count : ℝ) ≤ A) (hcount_eq : D ^ power * s = count)
    (hP : ((Bop ^ power : ℕ) : ℝ) ≤ A) (hclog : (Nat.clog 2 L : ℝ) ≤ A) (ht : (t : ℝ) ≤ A)
    (hBn1 : 1 ≤ ldTreeNodeBond q width count xi)
    (hBn : (ldTreeNodeBond q width count xi : ℝ) ≤ Y)
    (hBm : (ldTreeMergeBond q width count xi : ℝ) ≤ Y)
    (hBw : ((count * ldTreeWordImageBond q width D Bop power s count xi : ℕ) : ℝ) ≤ Y)
    (hBout : (Bout : ℝ) ≤ Y)
    (hBref : ((max (ldTreeNodeBond q width count xi) Bout : ℕ) : ℝ) ≤ Y)
    (hBtrim : ((count * ((q ^ 2 + 2) * max (ldTreeNodeBond q width count xi) Bout) : ℕ) : ℝ) ≤ Y) :
    ((max 1 L * (leafSpaceCost q width +
          Nat.clog 2 L * matMulNodeCost M q width D Bop power s count xi) +
        (t * (applyAffineFilterCost L q (q ^ 2 + 2) count
            (max (ldTreeNodeBond q width count xi) Bout) +
          collectiveTrimMatMulCost M L q count
            ((q ^ 2 + 2) * max (ldTreeNodeBond q width count xi) Bout)) +
        ritzExtractMatMulCost M L q count Bout) : ℕ) : ℝ) ≤
      ((leafSpaceCost q width : ℝ) +
          (5 + 2 * q + 2 * (q * C_M) + q ^ 2 + D * q ^ 2 * Bop ^ 2) +
          (2 + q ^ 2 * (q ^ 2 + 2) ^ 2 + q * C_M) + (1 + q ^ 2 * (q ^ 4 + 1) ^ 2 * C_M)) *
        (X * A ^ 8 * Y ^ ω) := by
  have hω0 : 0 ≤ ω := by linarith only [hω]
  set T := Y ^ ω
  have hT1 : 1 ≤ T := Real.one_le_rpow hY hω0
  have hMle {b : ℕ} (hb : (b : ℝ) ≤ Y) : (M b : ℝ) ≤ C_M * T :=
    (hM b).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg b) hb hω0) (by linarith only [hCM]))
  have hsq {b : ℕ} (hb : (b : ℝ) ≤ Y) : (b : ℝ) ^ 2 ≤ T := by
    calc (b : ℝ) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg b) hb 2
      _ = Y ^ (2 : ℝ) := by norm_cast
      _ ≤ T := Real.rpow_le_rpow_of_exponent_le hY hω
  have hApow {i j : ℕ} (hij : i ≤ j) : A ^ i * T ≤ A ^ j * T :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hij) (by linarith only [hT1])
  set Bn := ldTreeNodeBond q width count xi
  set Bm := ldTreeMergeBond q width count xi
  set Bw := ldTreeWordImageBond q width D Bop power s count xi
  set Br := max Bn Bout
  have hW7 : 1 ≤ A ^ 7 * T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA) hT1
  have hc0 : (0 : ℝ) ≤ count := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hA0 : 0 ≤ A := by linarith only [hA]
  have hT0 : 0 ≤ T := by linarith only [hT1]
  have hCM0 : 0 ≤ C_M := by linarith only [hCM]
  have hnode : (matMulNodeCost M q width D Bop power s count xi : ℝ) ≤
      (5 + 2 * q + 2 * (q * C_M) + q ^ 2 + D * q ^ 2 * Bop ^ 2) * (A ^ 7 * T) := by
    have hmerge : (count : ℝ) * count * 1 * q * (Bn : ℝ) ^ 2 ≤ q * (A ^ 7 * T) := by
      calc (count : ℝ) * count * 1 * q * (Bn : ℝ) ^ 2 ≤ A * A * 1 * q * T := by
            gcongr; exact hsq hBn
        _ = q * (A ^ 2 * T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hApow (by norm_num)) hq0
    have hsamp1 : (1 : ℝ) * q * (M Bm : ℝ) * ((count : ℝ) * count) ^ 3 ≤
        q * C_M * (A ^ 7 * T) := by
      calc (1 : ℝ) * q * (M Bm : ℝ) * ((count : ℝ) * count) ^ 3
          ≤ 1 * q * (C_M * T) * (A * A) ^ 3 := by gcongr; exact hMle hBm
        _ = q * C_M * (A ^ 6 * T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hApow (by norm_num)) (by positivity)
    have hsamp2 : (s : ℝ) * 1 * q * (Bm : ℝ) ^ 2 * ((count : ℝ) * count) ≤
        q * (A ^ 7 * T) := by
      calc (s : ℝ) * 1 * q * (Bm : ℝ) ^ 2 * ((count : ℝ) * count)
          ≤ A * 1 * q * T * (A * A) := by gcongr; exact hsq hBm
        _ = q * (A ^ 3 * T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hApow (by norm_num)) hq0
    have hgen : (D : ℝ) * 1 * q ^ 2 * (Bop : ℝ) ^ 2 ≤
        D * q ^ 2 * Bop ^ 2 * (A ^ 7 * T) := by
      rw [mul_one]; exact le_mul_of_one_le_right (by positivity) hW7
    have hword : (D : ℝ) ^ power * s * 1 * q ^ 2 * ((Bop : ℝ) ^ power) ^ 2 * (Bm : ℝ) ^ 2 ≤
        q ^ 2 * (A ^ 7 * T) := by
      have h1 : (D : ℝ) ^ power * s = count := by exact_mod_cast hcount_eq
      have h2 : (Bop : ℝ) ^ power ≤ A := by simpa only [Nat.cast_pow] using hP
      rw [h1]
      calc (count : ℝ) * 1 * q ^ 2 * ((Bop : ℝ) ^ power) ^ 2 * (Bm : ℝ) ^ 2
          ≤ A * 1 * q ^ 2 * A ^ 2 * T := by gcongr; exact hsq hBm
        _ = q ^ 2 * (A ^ 3 * T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hApow (by norm_num)) (by positivity)
    have htrim : (1 : ℝ) * q * (M (count * Bw) : ℝ) ≤ q * C_M * (A ^ 7 * T) := by
      calc (1 : ℝ) * q * (M (count * Bw) : ℝ) ≤ 1 * q * (C_M * T) := by
            gcongr; exact hMle hBw
        _ = q * C_M * (A ^ 0 * T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hApow (by norm_num)) (by positivity)
    have hBnmax : max 1 (max Bn Bn) = Bn := by rw [max_self, max_eq_right hBn1]
    simp only [matMulNodeCost, mergeSubspacesCost, sampleSubspaceMatMulCost, generateMPOCost,
      applyWordFamilyCost, collectiveTrimMatMulCost]
    rw [hBnmax]
    push_cast
    linarith only [hmerge, hsamp1, hsamp2, hgen, hword, htrim, hW7]
  have hX0 : 0 ≤ X := by linarith only [hX]
  have hXT {i : ℕ} (hi : i ≤ 8) : X * (A ^ i * T) ≤ X * A ^ 8 * T := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hApow hi) hX0
  have hW8 : A ≤ X * A ^ 8 * T := by
    calc A = 1 * (A ^ 1 * 1) := by ring
      _ ≤ X * (A ^ 1 * T) := by gcongr
      _ ≤ _ := hXT (by norm_num)
  have hW8' : 1 ≤ X * A ^ 8 * T := hA.trans hW8
  have htree : (L : ℝ) * ((leafSpaceCost q width : ℝ) +
      (Nat.clog 2 L : ℝ) * (matMulNodeCost M q width D Bop power s count xi : ℝ)) ≤
      ((leafSpaceCost q width : ℝ) +
        (5 + 2 * q + 2 * (q * C_M) + q ^ 2 + D * q ^ 2 * Bop ^ 2)) * (X * A ^ 8 * T) := by
    have h1 : (L : ℝ) * (leafSpaceCost q width : ℝ) ≤
        (leafSpaceCost q width : ℝ) * (X * A ^ 8 * T) := by
      calc (L : ℝ) * (leafSpaceCost q width : ℝ) ≤ X * (leafSpaceCost q width : ℝ) := by gcongr
        _ ≤ X * (leafSpaceCost q width : ℝ) * (A ^ 0 * T) :=
            le_mul_of_one_le_right (by positivity) (by simpa using hT1)
        _ = (leafSpaceCost q width : ℝ) * (X * (A ^ 0 * T)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hXT (by norm_num)) (Nat.cast_nonneg _)
    set CN : ℝ := 5 + 2 * q + 2 * (q * C_M) + q ^ 2 + D * q ^ 2 * Bop ^ 2
    have h2 : (L : ℝ) * ((Nat.clog 2 L : ℝ) *
        (matMulNodeCost M q width D Bop power s count xi : ℝ)) ≤ CN * (X * A ^ 8 * T) := by
      calc (L : ℝ) * ((Nat.clog 2 L : ℝ) *
              (matMulNodeCost M q width D Bop power s count xi : ℝ))
          ≤ X * (A * (CN * (A ^ 7 * T))) := by gcongr
        _ = CN * (X * A ^ 8 * T) := by ring
    linarith only [h1, h2]
  have haffine : (t : ℝ) * ((count : ℝ) * L * q ^ 2 * (q ^ 2 + 2) ^ 2 * (Br : ℝ) ^ 2) ≤
      q ^ 2 * (q ^ 2 + 2) ^ 2 * (X * A ^ 8 * T) := by
    calc (t : ℝ) * ((count : ℝ) * L * q ^ 2 * (q ^ 2 + 2) ^ 2 * (Br : ℝ) ^ 2)
        ≤ A * (A * X * q ^ 2 * (q ^ 2 + 2) ^ 2 * T) := by gcongr; exact hsq hBref
      _ = q ^ 2 * (q ^ 2 + 2) ^ 2 * (X * (A ^ 2 * T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hXT (by norm_num)) (by positivity)
  have htrim : (t : ℝ) * ((L : ℝ) * q * (M (count * ((q ^ 2 + 2) * Br)) : ℝ)) ≤
      q * C_M * (X * A ^ 8 * T) := by
    calc (t : ℝ) * ((L : ℝ) * q * (M (count * ((q ^ 2 + 2) * Br)) : ℝ))
        ≤ A * (X * q * (C_M * T)) := by gcongr; exact hMle hBtrim
      _ = q * C_M * (X * (A ^ 1 * T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hXT (by norm_num)) (by positivity)
  have hritz : (L : ℝ) * q ^ 2 * (q ^ 4 + 1) ^ 2 * (M Bout : ℝ) * (count : ℝ) ^ 3 ≤
      q ^ 2 * (q ^ 4 + 1) ^ 2 * C_M * (X * A ^ 8 * T) := by
    calc (L : ℝ) * q ^ 2 * (q ^ 4 + 1) ^ 2 * (M Bout : ℝ) * (count : ℝ) ^ 3
        ≤ X * q ^ 2 * (q ^ 4 + 1) ^ 2 * (C_M * T) * A ^ 3 := by gcongr; exact hMle hBout
      _ = q ^ 2 * (q ^ 4 + 1) ^ 2 * C_M * (X * (A ^ 3 * T)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hXT (by norm_num)) (by positivity)
  rw [max_eq_right hL1]
  simp only [applyAffineFilterCost, collectiveTrimMatMulCost, ritzExtractMatMulCost]
  push_cast at htree haffine htrim hritz ⊢
  linarith only [htree, haffine, htrim, hritz, ht, hW8, hW8']

/-- The number of levels of the balanced tree is subpolynomial. -/
private theorem clog_le_rpow {α : ℝ} (hα : 0 < α) (L : ℕ) :
    (Nat.clog 2 L : ℝ) ≤ (1 + 2 / α) * ((L : ℝ) + 2) ^ α := by
  have hX : (1 : ℝ) ≤ (L : ℝ) + 2 := by linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hlog := log_le_rpow_div hX hα
  have hone : 1 ≤ ((L : ℝ) + 2) ^ α := Real.one_le_rpow hX hα.le
  have h1 : (Nat.clog 2 L : ℝ) ≤ 1 + 2 * Real.log ((L : ℝ) + 2) := by
    have hle : Nat.clog 2 L ≤ Nat.log 2 L + 1 := Nat.clog_le_of_le_pow
      (Nat.lt_pow_succ_log_self Nat.one_lt_two L).le
    have h2 : (Nat.log 2 L : ℝ) * Real.log 2 ≤ Real.log ((L : ℝ) + 2) := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      have h3 : 2 ^ Nat.log 2 L ≤ L + 2 := by
        rcases Nat.eq_zero_or_pos L with rfl | hL
        · simp
        · exact (Nat.pow_log_le_self 2 hL.ne').trans (by omega)
      exact_mod_cast h3
    have h4 : (Nat.clog 2 L : ℝ) ≤ Nat.log 2 L + 1 := by exact_mod_cast hle
    nlinarith only [h2, h4, Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 L)]
  calc (Nat.clog 2 L : ℝ) ≤ 1 + 2 * ((1 / α) * ((L : ℝ) + 2) ^ α) := by linarith only [h1, hlog]
    _ ≤ (1 + 2 / α) * ((L : ℝ) + 2) ^ α := by
        have h5 : (1 + 2 / α) * ((L : ℝ) + 2) ^ α =
          ((L : ℝ) + 2) ^ α + 2 * ((1 / α) * ((L : ℝ) + 2) ^ α) := by ring
        linarith only [h5, hone]

/-- **Sizes of the parameters.** Write `X = L + 2` and `Z = X ^ α`. For a target error with
`1 / δ ≤ C_δ X ^ p`, the numbers of vectors, words, rounds and tree levels are `O(Z)`, the output
bond is `O(Z⁴ X ^ (1 + 2 p))`, and every matrix has size `O(Z⁶ X ^ (1 + 2 p))`. Supporting ALVV,
arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
private theorem exists_parameter_envelope {K γ C_δ p α : ℝ} {q : ℕ} (hK : 0 < K) (hq : 2 ≤ q)
    (hγ : 0 < γ) (hCδ : 1 ≤ C_δ) (hp : 0 ≤ p) (hα : 0 < α) :
    let width := 4 * ffHalfScaleEll q γ
    let D := ffHalfScaleCount q γ
    let Bop := ffHalfScaleMPOBond q γ
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∀ δ : ℝ, 0 < δ → δ < 1 →
      1 / δ ≤ C_δ * ((L : ℝ) + 2) ^ p →
      let Dref := dgReferenceBond K L q 1 γ (1 / 10000)
      let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
      let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
      let power := Nat.clog D s
      let count := D ^ power * s
      let Bout := ffRefinementBond K L q count γ δ
      let Bn := ldTreeNodeBond q width count xi
      let Z := ((L : ℝ) + 2) ^ α
      let V := ((L : ℝ) + 2) ^ (1 + 2 * p)
      (s : ℝ) ≤ C * Z ∧ (count : ℝ) ≤ C * Z ∧ ((Bop ^ power : ℕ) : ℝ) ≤ C * Z ∧
        (Nat.clog 2 L : ℝ) ≤ C * Z ∧ (ffRefinementRounds γ δ : ℝ) ≤ C * Z ∧
        (Bn : ℝ) ≤ C * (Z ^ 6 * V) ∧ (ldTreeMergeBond q width count xi : ℝ) ≤ C * (Z ^ 6 * V) ∧
        ((count * ldTreeWordImageBond q width D Bop power s count xi : ℕ) : ℝ) ≤
          C * (Z ^ 6 * V) ∧
        (Bout : ℝ) ≤ C * (Z ^ 4 * V) ∧ (Bout : ℝ) ≤ C * (Z ^ 6 * V) ∧
        ((max Bn Bout : ℕ) : ℝ) ≤ C * (Z ^ 6 * V) ∧
        ((count * ((q ^ 2 + 2) * max Bn Bout) : ℕ) : ℝ) ≤ C * (Z ^ 6 * V) := by
  intro width D Bop
  set g := γ / (4 + γ)
  have hg : 0 < g := div_pos hγ (by linarith only [hγ])
  obtain ⟨C1, hC1, hsub⟩ := ff_bop_pow_clog_le_rpow hq hγ hα
  obtain ⟨Cn, _, hCn, _, hnode⟩ := ffMergeTree_bond_and_cost_le_rpow hK hq hγ hα
  let Ca : ℝ := 128 / g ^ 3 * C_δ
  have hCa0 : 0 < Ca := by positivity
  obtain ⟨C4, hC4, href⟩ := dg_reference_bond_le_rpow (K := K) (γ := γ) (C_r := 1)
    (C_ε := max 1 (Ca ^ 2)) (α := α) (q := q) (p_r := 0) (p_ε := ⌈2 * p⌉₊)
    hK (by omega) hγ le_rfl (le_max_left _ _) hα
  let Cl : ℝ := |Real.log (8 / g * C_δ)|
  let Ct : ℝ := (Cl + p / α) / g + 1
  let C5 : ℝ := C1 * C4 ^ 2 * Ca ^ 2 + 1
  let C6 : ℝ := Cn + C1 * C5
  have hCl : 0 ≤ Cl := abs_nonneg _
  have hC10 : 0 < C1 := by linarith only [hC1]
  have hCn0 : 0 < Cn := by linarith only [hCn]
  have hCt : 1 ≤ Ct := le_add_of_nonneg_left (by positivity)
  have hC5 : 1 ≤ C5 := le_add_of_nonneg_left (by positivity)
  have hC50 : 0 < C5 := by linarith only [hC5]
  have hC6 : 0 < C6 := by positivity
  let CC : ℝ := C1 + (1 + 2 / α) + Ct + C1 ^ 2 * Cn + C1 ^ 5 * Cn + C6 + C1 * ((q ^ 2 + 2) * C6)
  have ht0 : 0 ≤ C1 ^ 2 * Cn := by positivity
  have ht1 : 0 ≤ C1 ^ 5 * Cn := by positivity
  have ht2 : 0 ≤ C1 * ((q ^ 2 + 2) * C6) := by positivity
  have ht3 : 0 ≤ 1 + 2 / α := by positivity
  have ht4 : 0 ≤ C1 * C5 := by positivity
  have hC6eq : C6 = Cn + C1 * C5 := rfl
  have hCC : CC = _ := rfl
  refine ⟨CC, by linarith only [hCC, hC1, hCt, ht0, ht1, ht2, ht3, hC6], ?_⟩
  intro L hL δ hδ hδ1 hδL Dref xi s power count Bout Bn Z V
  obtain ⟨_, _, _, hρ, hρ1, hζ, hζ1, _, _⟩ := ffRefinement_parameter_bounds hγ hδ hδ1
  obtain ⟨hs, hc, hP⟩ := hsub L hL
  set X : ℝ := (L : ℝ) + 2
  have hX : 1 ≤ X := by dsimp only [X]; linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hX0 : 0 < X := by linarith only [hX]
  have hZ : 1 ≤ Z := Real.one_le_rpow hX hα.le
  have hZ0 : 0 < Z := by linarith only [hZ]
  have hXV : X ≤ V := by
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ V := Real.rpow_le_rpow_of_exponent_le hX (by linarith only [hp])
  have hV : 1 ≤ V := hX.trans hXV
  have hV0 : 0 < V := by linarith only [hV]
  have hZV {i j : ℕ} (hij : i ≤ j) : Z ^ i * V ≤ Z ^ j * V :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ hij) hV0.le
  have hup {c' x : ℝ} (hx : x ≤ c' * (Z ^ 6 * V)) (hc' : c' ≤ CC) : x ≤ CC * (Z ^ 6 * V) :=
    hx.trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have hupZ {c' x : ℝ} (hx : x ≤ c' * Z) (hc' : c' ≤ CC) : x ≤ CC * Z :=
    hx.trans (mul_le_mul_of_nonneg_right hc' hZ0.le)
  have hC1CC : C1 ≤ CC := by linarith only [hCC, hCt, ht0, ht1, ht2, ht3, hC6]
  have hζinv : 1 / ffRefinementLoss γ δ ≤ Ca * X ^ p := by
    have h1 : 1 / ffRefinementLoss γ δ = 128 / g ^ 3 * (1 / δ) := by
      change 1 / (g ^ 2 * (δ * g / 4) / 32) = 128 / g ^ 3 * (1 / δ)
      have hg0 : g ≠ 0 := hg.ne'
      clear_value g
      field_simp
      norm_num
    rw [h1]
    calc 128 / g ^ 3 * (1 / δ) ≤ 128 / g ^ 3 * (C_δ * X ^ p) := by gcongr
      _ = Ca * X ^ p := by ring
  have hXpp : (X ^ p) ^ 2 * X = V := by
    dsimp only [V]
    rw [← Real.rpow_natCast (X ^ p) 2, ← Real.rpow_mul hX0.le, ← Real.rpow_add_one hX0.ne']
    congr 1; push_cast; ring
  have hround : (ffRefinementRounds γ δ : ℝ) ≤ Ct * Z := by
    have h1 : 2 / ffRefinementCloseness γ δ ≤ 8 / g * C_δ * X ^ p := by
      have h2 : 2 / ffRefinementCloseness γ δ = 8 / g * (1 / δ) := by
        change 2 / (δ * g / 4) = 8 / g * (1 / δ)
        have hg0 : g ≠ 0 := hg.ne'
        clear_value g
        field_simp
        norm_num
      rw [h2, mul_assoc]
      gcongr
    have h3 : Real.log (2 / ffRefinementCloseness γ δ) ≤ Cl + p * Real.log X := by
      refine (Real.log_le_log (by positivity) h1).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hX0]
      linarith only [le_abs_self (Real.log (8 / g * C_δ))]
    have h4 : Real.log (2 / ffRefinementCloseness γ δ) ≤ (Cl + p / α) * Z := by
      have h5 := mul_le_mul_of_nonneg_left (log_le_rpow_div hX hα) hp
      have h6 : Cl ≤ Cl * Z := le_mul_of_one_le_right hCl hZ
      have h7 : p * (1 / α * Z) = p / α * Z := by ring
      calc _ ≤ Cl + p * Real.log X := h3
        _ ≤ (Cl + p / α) * Z := by rw [add_mul, ← h7]; exact add_le_add h6 h5
    have h8 : 0 ≤ Real.log (2 / ffRefinementCloseness γ δ) / g :=
      div_nonneg (Real.log_nonneg ((one_le_div hρ).mpr (by linarith only [hρ1]))) hg.le
    calc (ffRefinementRounds γ δ : ℝ)
        ≤ Real.log (2 / ffRefinementCloseness γ δ) / g + 1 := (Nat.ceil_lt_add_one h8).le
      _ ≤ (Cl + p / α) * Z / g + Z := by gcongr
      _ = Ct * Z := by dsimp only [Ct]; ring
  have hBn : (Bn : ℝ) ≤ Cn * (Z * V) := by
    have h1 := (hnode L hL).1
    have h2 : X ^ (1 + α) = X * Z := by rw [Real.rpow_add hX0, Real.rpow_one]
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCn0.le)
    rw [mul_comm]; gcongr
  have hBmax : ((max 1 Bn : ℕ) : ℝ) ≤ Cn * (Z * V) := by
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (one_le_mul_of_one_le_of_one_le hCn (one_le_mul_of_one_le_of_one_le hZ hV)) hBn
  have hDrefζ : (dgReferenceBond K L q 1 γ (ffRefinementLoss γ δ ^ 2) : ℝ) ≤ C4 * Z := by
    have h1 := (href L 1 (ffRefinementLoss γ δ ^ 2) hL le_rfl (by simp) (by positivity)
      (pow_le_one₀ hζ.le hζ1) (by
        rw [← _root_.one_div_pow]
        calc (1 / ffRefinementLoss γ δ) ^ 2 ≤ (Ca * X ^ p) ^ 2 := by gcongr
          _ = Ca ^ 2 * X ^ (2 * p) := by
              rw [mul_pow, ← Real.rpow_natCast (X ^ p) 2, ← Real.rpow_mul hX0.le]
              push_cast; ring_nf
          _ ≤ max 1 (Ca ^ 2) * X ^ ((⌈2 * p⌉₊ : ℕ) : ℝ) := by
              gcongr
              · exact le_max_right _ _
              · exact Nat.le_ceil _
          _ = _ := by rw [Real.rpow_natCast])).2
    simpa only [one_pow, one_mul, Nat.cast_zero, mul_zero, zero_add] using h1
  have hBout : (Bout : ℝ) ≤ C1 * C5 * (Z ^ 4 * V) := by
    have hdiv : (count : ℝ) / ffRefinementRadius K L q γ δ ^ 2 ≤
        C1 * C4 ^ 2 * Ca ^ 2 * (Z ^ 3 * V) := by
      have h1 : (count : ℝ) / ffRefinementRadius K L q γ δ ^ 2 =
          count * (dgReferenceBond K L q 1 γ (ffRefinementLoss γ δ ^ 2) : ℝ) ^ 2 *
            ((L : ℝ) + 1) * (1 / ffRefinementLoss γ δ) ^ 2 := by
        dsimp only [ffRefinementRadius]
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), div_div_eq_mul_div, one_div, inv_pow]
        ring
      rw [h1]
      calc _ ≤ (C1 * Z) * (C4 * Z) ^ 2 * X * (Ca * X ^ p) ^ 2 := by
            gcongr
            dsimp only [X]; linarith only
        _ = C1 * C4 ^ 2 * Ca ^ 2 * (Z ^ 3 * ((X ^ p) ^ 2 * X)) := by ring
        _ = _ := by rw [hXpp]
    have hceil : ((⌈(count : ℝ) / ffRefinementRadius K L q γ δ ^ 2⌉₊ : ℕ) : ℝ) ≤
        C5 * (Z ^ 3 * V) := by
      have h1 := (Nat.ceil_lt_add_one (by positivity :
        0 ≤ (count : ℝ) / ffRefinementRadius K L q γ δ ^ 2)).le
      have h2 : 1 ≤ Z ^ 3 * V := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hZ) hV
      dsimp only [C5]
      linarith only [h1, h2, hdiv]
    dsimp only [Bout, ffRefinementBond]
    rw [Nat.cast_mul]
    calc _ ≤ (C1 * Z) * (C5 * (Z ^ 3 * V)) := by gcongr
      _ = _ := by ring
  have hBr : ((max Bn Bout : ℕ) : ℝ) ≤ C6 * (Z ^ 4 * V) := by
    rw [Nat.cast_max]
    refine max_le (hBn.trans ?_) (hBout.trans ?_)
    · have h1 : Z * V ≤ Z ^ 4 * V := by simpa only [pow_one] using hZV (by norm_num : 1 ≤ 4)
      calc Cn * (Z * V) ≤ Cn * (Z ^ 4 * V) := by gcongr
        _ ≤ _ := by gcongr; linarith only [hC6eq, ht4]
    · gcongr; linarith only [hC6eq, hCn0]
  have hBm : (ldTreeMergeBond q width count xi : ℝ) ≤ C1 ^ 2 * Cn * (Z ^ 3 * V) := by
    dsimp only [ldTreeMergeBond]
    rw [Nat.cast_mul, Nat.cast_mul]
    calc _ ≤ (C1 * Z) * (C1 * Z) * (Cn * (Z * V)) := by gcongr
      _ = _ := by ring
  have hBw : ((count * ldTreeWordImageBond q width D Bop power s count xi : ℕ) : ℝ) ≤
      C1 ^ 5 * Cn * (Z ^ 6 * V) := by
    dsimp only [ldTreeWordImageBond]
    change ((count * (count * (Bop ^ power * ldTreeMergeBond q width count xi)) : ℕ) : ℝ) ≤ _
    have hcast (a b c : ℕ) : ((a * (a * (b * c)) : ℕ) : ℝ) = a * (a * (b * c)) := by norm_cast
    rw [hcast count]
    calc _ ≤ (C1 * Z) * ((C1 * Z) * ((C1 * Z) * (C1 ^ 2 * Cn * (Z ^ 3 * V)))) := by gcongr
      _ = _ := by ring
  have hBt : ((count * ((q ^ 2 + 2) * max Bn Bout) : ℕ) : ℝ) ≤
      C1 * ((q ^ 2 + 2) * C6) * (Z ^ 5 * V) := by
    have hcast (a b : ℕ) : ((a * ((q ^ 2 + 2) * b) : ℕ) : ℝ) = a * ((q ^ 2 + 2) * b) := by norm_cast
    rw [hcast count]
    calc _ ≤ (C1 * Z) * ((q ^ 2 + 2) * (C6 * (Z ^ 4 * V))) := by gcongr
      _ = _ := by ring
  have hlift {c' x : ℝ} {i : ℕ} (hc0 : 0 ≤ c') (hi : i ≤ 6) (hx : x ≤ c' * (Z ^ i * V)) :
      x ≤ c' * (Z ^ 6 * V) := hx.trans (mul_le_mul_of_nonneg_left (hZV hi) hc0)
  refine ⟨hupZ hs hC1CC, hupZ hc hC1CC, hupZ hP hC1CC, hupZ (clog_le_rpow hα L) ?_,
    hupZ hround ?_,
    hup (hlift hCn0.le (by norm_num : 1 ≤ 6) (by simpa only [pow_one] using hBn)) ?_,
    hup (hlift ht0 (by norm_num) hBm) ?_, hup hBw ?_, ?_, hup (hlift ht4 (by norm_num) hBout) ?_,
    hup (hlift hC6.le (by norm_num) hBr) ?_, hup (hlift ht2 (by norm_num) hBt) ?_⟩
  all_goals try linarith only [hCC, hC6eq, hC10, hCt, hCn0, ht0, ht1, ht2, ht3, ht4]
  exact hBout.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hCC, hC6eq, hC10, hCt, hCn0, ht0, ht1, ht2, ht3, ht4]) (by positivity))

end Envelopes

section Headline

/-- Output bond bound of the merge-tree and detectability-refinement algorithm. -/
noncomputable def ffDetectabilityOutputBond (K : ℝ) (L q : ℕ) (γ δ : ℝ) : ℕ :=
  let D := ffHalfScaleCount q γ
  let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
  let power := Nat.clog D s
  let count := D ^ power * s
  ffRefinementBond K L q count γ δ

/-- The explicit merge-tree and detectability-refinement query program for a frustration-free
chain. It depends only on `(K, L, q, γ, δ, Φ, U)` and neither on the oracle nor on the ground
vector. ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
noncomputable def ffDetectabilityProgram (K : ℝ) {L q : ℕ} (hq : 2 ≤ q)
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i) (γ δ : ℝ) (hγ : 0 < γ)
    (U : IntervalSamplingChoices L q) :
    ALVVProgram L q (Fin 1 → EuclideanSpace ℂ (Fin L → Fin q)) :=
  let width := 4 * ffHalfScaleEll q γ
  have hwidth : 1 ≤ width := by
    have h := (ffHalfScale_parameter_bounds hq hγ).1
    omega
  let D := ffHalfScaleCount q γ
  let Bop := ffHalfScaleMPOBond q γ
  let Dref := dgReferenceBond K L q 1 γ (1 / 10000)
  let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
  let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
  let power := Nat.clog D s
  let count := D ^ power * s
  let Bn := ldTreeNodeBond q width count xi
  let Bout := ffDetectabilityOutputBond K L q γ δ
  let t := ffRefinementRounds γ δ
  let xiR := ffRefinementRadius K L q γ δ
  ffMergeTreeProgram hq Φ h0 γ width hwidth D Bop power s count xi U 0 L (Nat.zero_le L)
    le_rfl >>= detectabilityRefinementProgram Φ h0 count Bn Bout t xiR

/-- **Corrected Theorem `t:unique` of ALVV.** Fix the local dimension `q ≥ 2`, the gap `γ > 0`,
an exponent `p ≥ 0` with `1 / δ ≤ C_δ (L + 2)^p`, a matrix multiplication exponent `ω ≥ 2`, and
`ε > 0`. There are constants `K, C_out, C_cost > 0` such that for every chain of length `L ≥ 2`
with terms `0 ≤ hᵢ ≤ 1`, a unique zero-energy vector `Γ` of norm one, and gap `γ` above it, the
explicit merge-tree and detectability-refinement program `ffDetectabilityProgram K` satisfies, for
every valid oracle,

* the declared bond of every query is correct;
* the cost is at most `C_cost (L + 2)^(1 + ω (1 + 2 p) + ε)` whenever `b × b` matrices are
  multiplied at cost `M b ≤ C_M b^ω`; and
* with probability greater than `1 - 1 / L` the output is a unit vector `z` with
  `1 - δ ≤ |⟪z, Γ⟫|` and bond at most `C_out (L + 2)^(1 + 2 p + ε)`.

The cost of `b × b` multiplication at `b = L` is of order `L^ω`, so for `p = 0`, and for `δ`
decaying more slowly than every power of `L`, this is the printed `n^{1 + o(1)} M(n)`.
ALVV, arXiv:1602.08828v2, Theorem `t:unique`, lines 1829–1855. -/
theorem exists_ffDetectability_success_matMulCost
    (q : ℕ) (γ C_δ p ω C_M ε : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ) (hCδ : 1 ≤ C_δ) (hp : 0 ≤ p)
    (hω : 2 ≤ ω) (hCM : 1 ≤ C_M) (hε : 0 < ε) :
    ∃ K C_out C_cost : ℝ, 0 < K ∧ 0 < C_out ∧ 0 < C_cost ∧
      ∀ (L : ℕ), 2 ≤ L →
      ∀ (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i), (∀ i, Φ.term i ≤ 1) →
      ∀ (Γ : EuclideanSpace ℂ (Fin L → Fin q)), ‖Γ‖ = 1 →
        Φ.hamiltonian *ᵥ Γ.ofLp = 0 →
        (∀ x : EuclideanSpace ℂ (Fin L → Fin q), Φ.hamiltonian *ᵥ x.ofLp = 0 → x ∈ ℂ ∙ Γ) →
        (∀ z ∈ spectrum ℝ Φ.hamiltonian, z = 0 ∨ γ ≤ z) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 / δ ≤ C_δ * ((L : ℝ) + 2) ^ p →
        let Bout := ffDetectabilityOutputBond K L q γ δ
        let prog := ffDetectabilityProgram K hq Φ h0 γ δ hγ
        (Bout : ℝ) ≤ C_out * ((L : ℝ) + 2) ^ (1 + 2 * p + ε) ∧
        ∀ (o : {ι : Type} → ALVVQuery L q ι → ι), ALVVQuery.IsValidOracle o →
          (∀ U, ForallQueries o ALVVQuery.IsBondBounded (prog U)) ∧
          (∀ M : ℕ → ℕ, (∀ b : ℕ, (M b : ℝ) ≤ C_M * (b : ℝ) ^ ω) → ∀ U,
            ((FreeM.cost o (ALVVQuery.matMulCost M) (prog U) : ℕ) : ℝ) ≤
              C_cost * ((L : ℝ) + 2) ^ (1 + ω * (1 + 2 * p) + ε)) ∧
          ∃ Good : Set (IntervalSamplingChoices L q),
            MeasurableSet Good ∧
            1 - 1 / (L : ℝ) < (intervalSamplingMeasure L q).real Good ∧
            ∀ U ∈ Good,
              let z := FreeM.eval o (prog U) 0
              ‖z‖ = 1 ∧ IsOpenMPS L q Bout (fun x ↦ z x) ∧ 1 - δ ≤ ‖⟪z, Γ⟫_ℂ‖ := by
  obtain ⟨K, hK, href⟩ := exists_dg_isOpenMPS_reference_subspace_of_gap
  have hω0 : 0 < ω := by linarith only [hω]
  let α : ℝ := ε / (8 + 6 * ω)
  have hα : 0 < α := by positivity
  have hαε : (8 + 6 * ω) * α = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨C, hC, henv⟩ := exists_parameter_envelope hK hq hγ hCδ hp hα
  let width := 4 * ffHalfScaleEll q γ
  let D := ffHalfScaleCount q γ
  let Bop := ffHalfScaleMPOBond q γ
  let CT : ℝ := (leafSpaceCost q width : ℝ) +
    (5 + 2 * q + 2 * (q * C_M) + q ^ 2 + D * q ^ 2 * Bop ^ 2) +
    (2 + q ^ 2 * (q ^ 2 + 2) ^ 2 + q * C_M) + (1 + q ^ 2 * (q ^ 4 + 1) ^ 2 * C_M)
  have hC0 : 0 < C := by linarith only [hC]
  have hCM0 : 0 < C_M := by linarith only [hCM]
  have hCT : 0 < CT := by positivity
  refine ⟨K, C, CT * (C ^ 8 * C ^ ω), hK, hC0, by positivity, ?_⟩
  intro L hL Φ h0 h1 Γ hΓ1 hΓ huniq hgap δ hδ hδ1 hδL
  have hΓ0 : Γ ≠ 0 := by rintro rfl; simp at hΓ1
  let : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  obtain ⟨hs, hcount, hP, hclog, hround, hBn, hBm, hBw, hBout4, hBout, hBr, hBt⟩ :=
    henv L hL δ hδ hδ1 hδL
  obtain ⟨_, _, _, _, _, hζ, hζ1, ht1, _⟩ := ffRefinement_parameter_bounds hγ hδ hδ1
  obtain ⟨hmin0, hGeq, hdim1⟩ := minEigenvalue_eq_zero_of_ff hq Φ h0 hγ Γ hΓ0 hΓ huniq hgap
  have hreference (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
      1 ≤ dgReferenceBond K L q 1 γ e ∧ ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)),
        Submodule.IsCloseTo e (ℂ ∙ Γ) U ∧ Submodule.IsCloseTo e U (ℂ ∙ Γ) ∧
        ∀ y ∈ U, IsOpenMPS L q (dgReferenceBond K L q 1 γ e) (fun z ↦ y z) := by
    obtain ⟨h2, U, _, h3, h4, h5⟩ := href K le_rfl L q (by omega) Φ h0 h1 γ hγ
      (by simpa only [hmin0, zero_add] using hgap) e he he1
    rw [hdim1] at h2
    simp only [hdim1] at h5
    rw [hGeq] at h3 h4
    exact ⟨h2, U, h4, h3, h5⟩
  obtain ⟨hDref, hUref⟩ := hreference (1 / 10000) (by norm_num) (by norm_num)
  obtain ⟨hDref', U', _, hUG', hU'⟩ := hreference (ffRefinementLoss γ δ ^ 2) (by positivity)
    (pow_le_one₀ hζ.le hζ1)
  have hbeta0 : 0 < 1 / (L : ℝ) ^ 2 := by positivity
  have hbeta1 : 1 / (L : ℝ) ^ 2 < 1 := by
    have hL2 : (1 : ℝ) < (L : ℝ) ^ 2 := by exact_mod_cast (show 1 < L ^ 2 by nlinarith only [hL])
    exact (div_lt_one (by positivity)).mpr hL2
  have htree {o : {ι : Type} → ALVVQuery L q ι → ι} (ho : ALVVQuery.IsValidOracle o) :=
    valid_oracle_ff_tree_good hq hγ hbeta0 hbeta1 Φ h0 h1 Γ hΓ0 hΓ huniq hgap hDref hUref ho
  obtain ⟨hwidth, ⟨_, hD2, hcount1, _, hleaf, hxi, _⟩, _⟩ :=
    htree (ALVVQuery.isValidOracle_honestOracle L q)
  let Dref := dgReferenceBond K L q 1 γ (1 / 10000)
  let xi := 1 / (1000 * (Dref : ℝ) * Real.sqrt ((L : ℝ) + 1))
  let s := Nat.ceil (4096 * (1 + Real.log (D : ℝ) + Real.log (1 / (1 / (L : ℝ) ^ 2))))
  let power := Nat.clog D s
  let count := D ^ power * s
  let Bn := ldTreeNodeBond q width count xi
  let Bout := ffRefinementBond K L q count γ δ
  let t := ffRefinementRounds γ δ
  let xiR := ffRefinementRadius K L q γ δ
  have hxiR : 0 < xiR := div_pos hζ
    (mul_pos (by exact_mod_cast hDref') (Real.sqrt_pos.mpr (by positivity)))
  have hBn1 : 1 ≤ Bn := (Nat.one_le_pow _ _ (by omega)).trans (le_max_left _ _)
  set X : ℝ := (L : ℝ) + 2
  have hX : 1 ≤ X := by dsimp only [X]; linarith only [Nat.cast_nonneg (α := ℝ) L]
  have hX0 : 0 < X := by linarith only [hX]
  have hZpow (n : ℕ) : (X ^ α) ^ n = X ^ ((n : ℝ) * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, mul_comm α]
  let treeProg := fun U : IntervalSamplingChoices L q ↦
    ffMergeTreeProgram hq Φ h0 γ width hwidth D Bop power s count xi U 0 L (Nat.zero_le L) le_rfl
  have hprog (U : IntervalSamplingChoices L q) :
      ffDetectabilityProgram K hq Φ h0 γ δ hγ U =
        treeProg U >>= detectabilityRefinementProgram Φ h0 count Bn Bout t xiR := rfl
  refine ⟨?_, ?_⟩
  · refine hBout4.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    rw [hZpow, ← Real.rpow_add hX0]
    refine Real.rpow_le_rpow_of_exponent_le hX ?_
    push_cast
    nlinarith only [hαε, hα, mul_pos hω0 hα]
  intro o ho
  obtain ⟨_, _, hGoodMeas, hGoodCompl, hS0dim, hS0close⟩ := htree ho
  have heval (U : IntervalSamplingChoices L q) := eval_ffMergeTreeProgram_of_valid ho hq Φ h0 γ
    width hwidth D Bop power s count xi U 0 L (Nat.zero_le L) le_rfl
  refine ⟨fun U ↦ ?_, fun M hM U ↦ ?_, _, hGoodMeas, ?_, fun U hU ↦ ?_⟩
  · rw [hprog]
    obtain ⟨hQ, hdim, hbond⟩ := forallQueries_isBondBounded_ffMergeTreeProgram_of_valid ho hq Φ
      h0 h1 hγ ⟨Γ, hΓ0, hΓ, huniq, hgap⟩ rfl hwidth le_rfl le_rfl hleaf le_rfl hxi U 0 L
      (Nat.zero_le L) le_rfl
    rw [forallQueries_bind]
    exact ⟨hQ, forallQueries_isBondBounded_detectabilityRefinementProgram ho (by omega) Φ h0 ht1
      hxiR rfl hdim hbond⟩
  · rw [hprog]
    have hnat : FreeM.cost o (ALVVQuery.matMulCost M)
        (treeProg U >>= detectabilityRefinementProgram Φ h0 count Bn Bout t xiR) ≤
        max 1 L * (leafSpaceCost q width +
            Nat.clog 2 L * matMulNodeCost M q width D Bop power s count xi) +
          (t * (applyAffineFilterCost L q (q ^ 2 + 2) count (max Bn Bout) +
            collectiveTrimMatMulCost M L q count ((q ^ 2 + 2) * max Bn Bout)) +
          ritzExtractMatMulCost M L q count Bout) := by
      rw [FreeM.cost_bind, matMulCost_detectabilityRefinementProgram_eq]
      refine Nat.add_le_add_right ?_ _
      exact matMulCost_wordTrimMergeTreeProgram_le M o width hwidth D Bop
        power s count xi U
        (fun p r hpr hrL ↦ ALVVQuery.generateFFMPOFamily p r hpr hrL hq Φ h0 γ D Bop)
        (fun _ _ _ _ ↦ rfl) 0 L (Nat.zero_le L) le_rfl
    have hZ1 : 1 ≤ X ^ α := Real.one_le_rpow hX hα.le
    have hV1 : 1 ≤ X ^ (1 + 2 * p) := Real.one_le_rpow hX (by positivity)
    have htotal := matMul_total_le hCM hω hM hX (one_le_mul_of_one_le_of_one_le hC hZ1)
      (one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ hZ1 (n := 6)) hV1))
      (by dsimp only [X]; linarith only) (by omega) hs hcount rfl hP hclog hround hBn1 hBn hBm hBw
      hBout hBr hBt
    refine (Nat.cast_le.mpr hnat).trans (htotal.trans (le_of_eq ?_))
    have hpow : X * (X ^ α) ^ 8 * ((X ^ α) ^ 6 * X ^ (1 + 2 * p)) ^ ω =
        X ^ (1 + ω * (1 + 2 * p) + ε) := by
      rw [hZpow, hZpow, ← Real.rpow_add hX0, ← Real.rpow_mul hX0.le]
      nth_rewrite 1 [← Real.rpow_one X]
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
      congr 1
      rw [← hαε]; push_cast; ring
    rw [← hpow, Real.mul_rpow hC0.le (by positivity), mul_pow]
    ring
  · exact (one_sub_inv_lt_probMeasure_of_inv_sq_compl_le (μ := intervalSamplingMeasure L q) hL
      hGoodMeas hGoodCompl).2.2.2
  · intro z
    have hclose : Submodule.IsCloseTo (1 / 2 : ℝ)
        (nativeFullIntervalSpace L q (FreeM.eval o (treeProg U))) (ℂ ∙ Γ) := by
      dsimp only [treeProg]; rw [heval]
      exact Submodule.IsCloseTo.of_le (hS0close U hU) (by norm_num)
    have hdim : Module.finrank ℂ (↥(FreeM.eval o (treeProg U))) ≤ count := by
      dsimp only [treeProg]; rw [heval]; exact hS0dim U
    have hz : z = FreeM.eval o (detectabilityRefinementProgram Φ h0 count Bn Bout t xiR
        (FreeM.eval o (treeProg U))) 0 := by dsimp only [z]; rw [hprog, FreeM.eval_bind]
    rw [hz]
    exact detectabilityRefinementProgram_spec ho Φ h0 h1 hγ hδ hδ1 hΓ1 hΓ huniq hgap hDref' hUG'
      hU' Bn hdim hclose

end Headline

end TNLean.MPS.AreaLaw.ALVV
