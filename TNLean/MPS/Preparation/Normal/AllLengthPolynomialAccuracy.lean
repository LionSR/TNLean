/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.CanonicalForm.FixedPointApproximation.ApproximationError
public import TNLean.MPS.Preparation.Circuit.RemainderBlocks
public import QICLean.Circuit.Geometry.Ring
public import QICLean.Circuit.Model.Unitary
public import TNLean.MPS.Transfer.RenormalizationFixedPoint.BlockIsometryState
import TNLean.MPS.Preparation.Normal.LogDepthPreparation
import QICLean.Analysis.Norm.UnitNormalizationDistance
import TNLean.MPS.Preparation.Circuit.BlockStatePreparation
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Normal.BlockApproximationError

/-!
# Polynomial accuracy under uniform and all-length blocking

For the normalized periodic state of a normal tensor, the prescribed block length
`q = ⌈2 ξ (1 + η) log N⌉` gives approximation error at most `C N^(-η)` with a constant
independent of `η` and chain length. Under uniform blocking `N = M q ≥ 2`, the same bound holds
for every rate `0 < γ < 2` with `q = ⌈ξ (1 + η) log N / γ⌉`
(`MPSTensor.exists_approximationError_le_polynomial_of_uniformBlocks`,
`MPSTensor.exists_approximationError_le_polynomial_of_rate`). For every sufficiently large chain
length without a divisibility condition, the last block absorbs the remainder when `q ≤ N` and
exact one-block preparation supplies the periodic state when `q > N`
(`MPSPreparation.exists_isPreparedInDepth_allLengthPolynomialState`).

Source: arXiv:2307.01696, the paragraph following Lemma 1 and the Supplemental Material,
proof of Theorem 1.

**Scope restriction (positive correlation length):** The prescribed logarithmic blocking
assumes `ξ > 0` for both the equal-block and all-length results. The zero-correlation-length
case remains outside this construction; see
`docs/paper-gaps/mswc24_polynomial_accuracy_uniform_blocks.tex`.
-/

@[expose] public section

open MPTensor

open scoped BigOperators ComplexOrder InnerProductSpace

private theorem mul_exp_le_rpow_neg (a : ℝ) {ξ η : ℝ} (hξ : 0 < ξ)
    {N q M : ℕ} (hN : 0 < N) (hM : M ≤ N)
    (hblock : ξ * (1 + η) * Real.log N ≤ a * q) :
    (M : ℝ) * Real.exp (-a * q / ξ) ≤ (N : ℝ) ^ (-η) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hexponent : -a * q / ξ ≤ -(1 + η) * Real.log N :=
    (div_le_iff₀ hξ).mpr (by linarith only [hblock])
  calc
    (M : ℝ) * Real.exp (-a * q / ξ)
        ≤ (N : ℝ) * Real.exp (-a * q / ξ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (Real.exp_pos _).le
    _ = Real.exp (Real.log N + -a * q / ξ) := by
      rw [Real.exp_add, Real.exp_log hNpos]
    _ ≤ Real.exp (Real.log N + -(1 + η) * Real.log N) :=
      Real.exp_le_exp.mpr (add_le_add le_rfl hexponent)
    _ = (N : ℝ) ^ (-η) := by
      rw [Real.rpow_def_of_pos hNpos]
      congr 1
      ring

namespace MPSTensor

/-- With equal blocks of length `q = ⌈2 ξ (1 + η) log N⌉` and `N = M q ≥ 2`,
the actual approximation error is at most `C N^(-η)` for one constant independent
of `η`, `q`, and `M`. Source: arXiv:2307.01696, p. 4, paragraph following Lemma 1. -/
theorem exists_approximationError_le_polynomial_of_uniformBlocks {d D : ℕ}
    (A : MPSTensor d D) (hN : Kraus.IsNormal A) (hA : IsLeftCanonical A)
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef) (htr : σ.trace = 1)
    (hfix : Kraus.mapLM A σ = σ) {lam₂ : ℂ}
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hξ : 0 < correlationLength lam₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∀ (q M : ℕ),
      2 ≤ M * q →
      q = ⌈2 * correlationLength lam₂ * (1 + η) * Real.log (M * q)⌉₊ →
      1 - ‖⟪approximatingMPVState A σ q M, normalizedMPVState A (M * q)⟫_ℂ‖ ≤
        C * ((M * q : ℕ) : ℝ) ^ (-η) := by
  obtain ⟨C, hC, h⟩ := exists_approximationError_le_mul A hN hA hσ htr hfix hlam
    (γ := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro η _ q M hlength hq
  have : NeZero M := ⟨by intro hM; simp [hM] at hlength⟩
  have hceil : 2 * correlationLength lam₂ * (1 + η) * Real.log (M * q) ≤ (q : ℝ) := by
    simpa only [← hq] using
      (Nat.le_ceil (2 * correlationLength lam₂ * (1 + η) * Real.log (M * q) : ℝ))
  have hpos : 0 < M * q := by omega
  exact (h q M).trans (mul_le_mul_of_nonneg_left
    (mul_exp_le_rpow_neg (2 * (1 / 4)) hξ hpos
      (Nat.le_mul_of_pos_right M (Nat.pos_of_mul_pos_left hpos))
      (by push_cast; linarith only [hceil])) hC.le)

/-- Fix `0 < γ < 2`. Equal blocks of length `q = ⌈ξ (1 + η) log N / γ⌉`,
with `N = M q ≥ 2`, give approximation error at most `C N^(-η)` for one constant
independent of `η`, `q`, and `M`. This is the polynomial-accuracy corollary of
arXiv:2307.01696, Lemma 1, eq. (17), using the established second-order estimate
at rate `γ / 2`. -/
theorem exists_approximationError_le_polynomial_of_rate {d D : ℕ}
    (A : MPSTensor d D) (hN : Kraus.IsNormal A) (hA : IsLeftCanonical A)
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef) (htr : σ.trace = 1)
    (hfix : Kraus.mapLM A σ = σ) {lam₂ : ℂ}
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hξ : 0 < correlationLength lam₂) {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∀ (q M : ℕ),
      2 ≤ M * q →
      q = ⌈correlationLength lam₂ * (1 + η) * Real.log (M * q) / γ⌉₊ →
      1 - ‖⟪approximatingMPVState A σ q M, normalizedMPVState A (M * q)⟫_ℂ‖ ≤
        C * ((M * q : ℕ) : ℝ) ^ (-η) := by
  obtain ⟨C, hC, h⟩ := exists_approximationError_le_mul A hN hA hσ htr hfix hlam
    (γ := γ / 2) (by positivity) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro η _ q M hlength hq
  have : NeZero M := ⟨by intro hM; simp [hM] at hlength⟩
  have hceil : correlationLength lam₂ * (1 + η) * Real.log (M * q) / γ ≤ (q : ℝ) := by
    simpa only [← hq] using
      (Nat.le_ceil (correlationLength lam₂ * (1 + η) * Real.log (M * q) / γ : ℝ))
  have hblock : correlationLength lam₂ * (1 + η) * Real.log (M * q) ≤ γ * q := by
    have := (div_le_iff₀ hγ0).mp hceil
    linarith only [this]
  have herror := h q M
  rw [show 2 * (γ / 2) = γ by ring] at herror
  have hpos : 0 < M * q := by omega
  exact herror.trans (mul_le_mul_of_nonneg_left
    (mul_exp_le_rpow_neg γ hξ hpos
      (Nat.le_mul_of_pos_right M (Nat.pos_of_mul_pos_left hpos))
      (by push_cast; exact hblock)) hC.le)

end MPSTensor

open MPSTensor QuantumCircuit

namespace MPSPreparation

/-- The logarithmic block length prescribed after Lemma 1 of arXiv:2307.01696. -/
noncomputable def polynomialBlockLength (ξ η : ℝ) (N : ℕ) : ℕ :=
  ⌈2 * ξ * (1 + η) * Real.log N⌉₊

/-- The actual all-length approximation: apply each block's polar partial isometry to the
fixed-point pairs, or use the exact normalized state when the prescribed block is longer
than the chain. Source: arXiv:2307.01696, eq. (10) and Supplemental Material, proof of
Theorem 1. -/
noncomputable def allLengthPolynomialState {d D : ℕ} (A : MPSTensor d D)
    (σ : Matrix (Fin D) (Fin D) ℂ) (ξ η : ℝ) (N : ℕ) : MPVSpace (Fin d) N :=
  if h : 0 < polynomialBlockLength ξ η N ∧ polynomialBlockLength ξ η N ≤ N then
    blockIsometryState A (fixedPointPair σ) (sum_remainderBlockLengths h.1 h.2)
  else normalizedMPVState A N

private theorem polynomialBlockLength_bounds {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    {N R : ℕ} (hN : 2 ≤ N)
    (hthreshold : ⌈Real.exp ((R : ℝ) / (2 * ξ))⌉₊ ≤ N) :
    R ≤ polynomialBlockLength ξ η N ∧
      (polynomialBlockLength ξ η N : ℝ) ≤
        (2 * ξ + 1 / Real.log 2) * ((1 + η) * Real.log N) := by
  have hlog : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogpos : 0 < Real.log N := hl2.trans_le hlog
  have hRlog : (R : ℝ) ≤ 2 * ξ * Real.log N := by
    have hexp : Real.exp ((R : ℝ) / (2 * ξ)) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hthreshold)
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at h
    linarith only [(div_le_iff₀ (by positivity : 0 < 2 * ξ)).mp h]
  have hQpos : 0 < 2 * ξ * (1 + η) * Real.log N := by positivity
  have hceil := Nat.le_ceil (2 * ξ * (1 + η) * Real.log N)
  constructor
  · have hbound : (R : ℝ) ≤ (polynomialBlockLength ξ η N : ℝ) := by
      have hprod : 0 ≤ 2 * ξ * η * Real.log N := by positivity
      change (R : ℝ) ≤ (⌈2 * ξ * (1 + η) * Real.log N⌉₊ : ℝ)
      linarith only [hRlog, hceil, hprod]
    exact_mod_cast hbound
  · have hupper := Nat.ceil_lt_add_one hQpos.le
    have hlogη : Real.log 2 ≤ (1 + η) * Real.log N := by
      linarith only [hlog, mul_pos hη hlogpos]
    have hone : 1 ≤ 1 / Real.log 2 * ((1 + η) * Real.log N) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hl2]
      simpa only [one_mul] using hlogη
    change (⌈2 * ξ * (1 + η) * Real.log N⌉₊ : ℝ) ≤ _
    linarith only [hupper, hone]

/-- The prescribed logarithmic blocking gives polynomial accuracy at every sufficiently
large length, using one remainder-absorbing block or exact preparation when the prescribed
block exceeds the chain. The constants and threshold precede the accuracy exponent.
Source: arXiv:2307.01696, paragraph following Lemma 1 and Supplemental Material,
proof of Theorem 1. Positive correlation length is assumed. -/
theorem exists_isPreparedInDepth_allLengthPolynomialState {d D : ℕ} (A : MPSTensor d D)
    (hNormal : Kraus.IsNormal A) (hA : IsLeftCanonical A)
    {σ : Matrix (Fin D) (Fin D) ℂ} (hσ : σ.PosDef) (htr : σ.trace = 1)
    (hfix : Kraus.mapLM A σ = σ) {lam₂ : ℂ}
    (hlam : ∀ μ, Module.End.HasEigenvalue (Kraus.mapLM A) μ → μ ≠ 1 → ‖μ‖ ≤ ‖lam₂‖)
    (hξ : 0 < correlationLength lam₂) :
    ∃ (C c : ℝ) (N₀ : ℕ), 0 < C ∧ 0 < c ∧ 2 ≤ N₀ ∧
      ∀ η : ℝ, 0 < η → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        mpvState A N ≠ 0 ∧ ∃ T : ℕ,
          ‖allLengthPolynomialState A σ (correlationLength lam₂) η N‖ = 1 ∧
          (T : ℝ) ≤ c * ((1 + η) * Real.log N) ∧
          IsPreparedInDepth (Geometry.ring N) T
            (fun s => allLengthPolynomialState A σ (correlationLength lam₂) η N s) ∧
          1 - ‖⟪allLengthPolynomialState A σ (correlationLength lam₂) η N,
            normalizedMPVState A N⟫_ℂ‖ ≤ C * (N : ℝ) ^ (-η) := by
  classical
  have : NeZero D := Matrix.neZero_of_trace_eq_one htr
  obtain ⟨_, hlam1⟩ := norm_pos_and_lt_one_of_correlationLength_pos hξ
  obtain ⟨C, hC, herr⟩ := exists_blockApproximationError_le_mul A hNormal hA hσ htr hfix
    hlam hlam1.le (γ := 1 / 4) (by norm_num) (by norm_num)
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at herr
  obtain ⟨Cb, hCb⟩ := exists_isPreparedInDepth_blockIsometryState d D
  obtain ⟨Ce, hCe⟩ := exists_isPreparedInDepth_normalizedMPVState d D
  obtain ⟨Nz, hNz⟩ := exists_mpvState_ne_zero_of_le A hNormal
  obtain ⟨L, hLpos, hL⟩ := hNormal
  have hinj : ∀ n, L ≤ n → Kraus.IsInjective (Kraus.block A n) := fun n hn =>
    (Kraus.isNBlkInjective_iff_isInjective_block A n).mp (Kraus.isNBlkInjective_of_le hLpos hL hn)
  set R := L + 3 * D
  set ξ := correlationLength lam₂
  set a := 2 * ξ + 1 / Real.log 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := by dsimp [a, ξ]; positivity
  set c := (2 * (Cb : ℝ) + Ce + 1) * a
  set N₀ := max (max Nz (max R 2)) ⌈Real.exp ((R : ℝ) / (2 * ξ))⌉₊
  refine ⟨C, c, N₀, hC, by dsimp [c]; positivity, ?_, ?_⟩
  · dsimp [N₀]
    omega
  intro η hη N _ hN
  have hcuts : Nz ≤ N ∧ R ≤ N ∧ 2 ≤ N ∧
      ⌈Real.exp ((R : ℝ) / (2 * ξ))⌉₊ ≤ N := by
    dsimp [N₀] at hN
    omega
  have h0 := hNz N hcuts.1
  refine ⟨h0, ?_⟩
  set q := polynomialBlockLength ξ η N
  obtain ⟨hRq, hqa⟩ := polynomialBlockLength_bounds hξ hη hcuts.2.2.1 hcuts.2.2.2
  have hq0 : 0 < q := by dsimp [q, R] at *; omega
  have hθ : 0 < (1 + η) * Real.log N := by
    have hlog : 0 < Real.log (N : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    positivity
  have hLq : L ≤ q := by dsimp [q, R] at *; omega
  have hDq : 3 * D ≤ q := by dsimp [q, R] at *; omega
  by_cases hqN : q ≤ N
  · let ℓ := remainderBlockLengths q N
    have hsum := sum_remainderBlockLengths hq0 hqN
    have : NeZero (N / q) := ⟨(Nat.div_pos hqN hq0).ne'⟩
    have hℓq : ∀ k, q ≤ ℓ k := le_remainderBlockLengths q N
    have hℓ2 : ∀ k, ℓ k ≤ 2 * q := fun k => (remainderBlockLengths_lt_two_mul hq0 k).le
    have hinjℓ : ∀ k, Kraus.IsInjective (Kraus.block A (ℓ k)) :=
      fun k => hinj _ (hLq.trans (hℓq k))
    have hω : ∑ p, star (fixedPointPair σ p) * fixedPointPair σ p = 1 := by
      rw [fixedPointPair_norm_sq hσ.posSemidef, htr]
    have hstate : allLengthPolynomialState A σ ξ η N =
        blockIsometryState A (fixedPointPair σ) hsum := by
      unfold allLengthPolynomialState
      rw [dite_eq_left (show 0 < polynomialBlockLength ξ η N ∧
        polynomialBlockLength ξ η N ≤ N from ⟨hq0, hqN⟩)]
    refine ⟨Cb * (2 * q), hstate ▸ norm_blockIsometryState A hω hsum hinjℓ, ?_, ?_, ?_⟩
    · push_cast
      have hfirst : 2 * (Cb : ℝ) * q ≤ 2 * Cb * (a * ((1 + η) * Real.log N)) :=
        mul_le_mul_of_nonneg_left hqa (by positivity)
      dsimp [c]
      nlinarith only [hqa]
    · rw [hstate]
      exact hCb A _ hω ℓ hsum (2 * q) (fun k => hDq.trans (hℓq k)) hℓ2 hinjℓ
    · rw [hstate]
      refine (herr (N / q) ℓ hsum q hℓq hinjℓ).trans ?_
      have hceil : 2 * ξ * (1 + η) * Real.log N ≤ (q : ℝ) :=
        Nat.le_ceil (2 * ξ * (1 + η) * Real.log N)
      exact mul_le_mul_of_nonneg_left
        (mul_exp_le_rpow_neg (1 / 2) hξ (by omega) (Nat.div_le_self N q)
          (by linarith)) hC.le
  · have hstate : allLengthPolynomialState A σ ξ η N = normalizedMPVState A N := by
      unfold allLengthPolynomialState
      rw [dite_eq_right (show ¬(0 < polynomialBlockLength ξ η N ∧
        polynomialBlockLength ξ η N ≤ N) from by change ¬(0 < q ∧ q ≤ N); tauto)]
    refine ⟨Ce * N, hstate ▸ norm_normalizedMPVState h0, ?_, ?_, ?_⟩
    · have hNq : (N : ℝ) ≤ q := by exact_mod_cast (show N ≤ q by omega)
      have hfirst := mul_le_mul_of_nonneg_left (hNq.trans hqa) (Nat.cast_nonneg Ce)
      push_cast
      dsimp [c]
      nlinarith only [hqa, hfirst]
    · rw [hstate]
      exact hCe A N (by dsimp [R] at hcuts; omega) (hinj N (by dsimp [R] at hcuts; omega)) h0
    · rw [hstate, inner_self_eq_norm_sq_to_K, norm_normalizedMPVState h0]
      norm_num
      positivity

end MPSPreparation
