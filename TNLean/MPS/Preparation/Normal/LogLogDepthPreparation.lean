/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Model.Measurement
public import TNLean.MPS.Tensor.Overlap
public import QICLean.Circuit.Geometry.Ring
import TNLean.MPS.Preparation.Normal.DepthLogBound
import TNLean.MPS.Preparation.Normal.LogDepthPreparation
import TNLean.MPS.Preparation.Circuit.UnequalTreePreparation
import TNLean.MPS.Preparation.Circuit.RemainderBlocks
import QICLean.Analysis.Real.PowerExponential
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Normal.BlockApproximationError

/-!
# Preparation with measurements in depth `O(log log(N/ε))`

The paragraph "Tree-RG circuit with measurements" of arXiv:2307.01696 teleports the registers of
the tree-RG circuit of eq. (16) next to each other, so that "every isometry in eq. (16) takes
constant time using measurement", and concludes that "this gives a preparation algorithm for
short-range correlated MPS with depth `O(log log(N/ε))`". This file proves it for normal
tensors at every chain length, using unequal blocks as in the Supplemental Material, proof of
Theorem 1, and trees on leaves of unequal widths (`MPSPreparation.UnequalTreePreparation`;
resolving the earlier divisibility restriction recorded in
`docs/paper-gaps/mswc24_tree_measurement_scope.tex`).

**Local fix (nonvanishing periodic state):** in
`exists_isMeasurementConversion_le_log_log_of_mpvState_ne_zero`, the source takes `|φ_N⟩` to be
the normalized periodic state, which presupposes `|φ_N(A)⟩ ≠ 0`; the theorem assumes it, and
`exists_isMeasurementConversion_le_log_log` removes it for every `N ≥ N₀`. Documented in
`docs/paper-gaps/mswc24_depth_upper_bound_nonzero_state.tex`.

## Main results

* `MPSPreparation.natCast_le_add_div_mul_log_of_le_or_le` — absorbs a bounded short-chain depth
  into the `O(log(X + 1))` double-logarithmic depth envelope.
* `MPSPreparation.exists_isMeasurementConversion_le_log_log_of_mpvState_ne_zero`.
* `MPSPreparation.exists_isMeasurementConversion_le_log_log`.

## References

* arXiv:2307.01696 (Malz, Styliaris, Wei, Cirac), eqs. (5), (10)–(12) and (16), Lemma 1'(i),
  paragraph "Tree-RG circuit with measurements", and Supplemental Material, proof of Theorem 1.
-/

@[expose] public section

open Matrix MPSTensor
open scoped BigOperators ComplexOrder InnerProductSpace
open QuantumCircuit

namespace MPSPreparation

/-! ### Every chain length with unequal blocks -/

/-- Combine a double-logarithmic depth bound `T ≤ c₀ * log(X + 1)` and a bounded short-chain
depth `T ≤ Ks` into a single `O(log(X + 1))` bound whenever `log 2 ≤ X`. -/
theorem natCast_le_add_div_mul_log_of_le_or_le {T Ks : ℕ} {c₀ X : ℝ}
    (hc₀ : 0 ≤ c₀) (hX : Real.log 2 ≤ X)
    (hT : (T : ℝ) ≤ c₀ * Real.log (X + 1) ∨ T ≤ Ks) :
    (T : ℝ) ≤ (c₀ + Ks / Real.log (1 + Real.log 2)) * Real.log (X + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hμ : 0 < Real.log (1 + Real.log 2) := Real.log_pos (by linarith)
  have hLX : Real.log (1 + Real.log 2) ≤ Real.log (X + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hLX0 : 0 ≤ Real.log (X + 1) := hμ.le.trans hLX
  have h1 : 0 ≤ c₀ * Real.log (X + 1) := by positivity
  have h2 : (Ks : ℝ) ≤ Ks / Real.log (1 + Real.log 2) * Real.log (X + 1) := by
    calc (Ks : ℝ) = Ks / Real.log (1 + Real.log 2) * Real.log (1 + Real.log 2) := by
          field_simp
      _ ≤ _ := by gcongr
  have h3 : 0 ≤ Ks / Real.log (1 + Real.log 2) * Real.log (X + 1) := by positivity
  rw [add_mul]
  rcases hT with h | h
  · linarith
  · have : (T : ℝ) ≤ Ks := by exact_mod_cast h
    linarith only [h1, h2, this]

/-- **Preparation with measurements in depth `O(log log(N/ε))`, every chain length**
(arXiv:2307.01696, paragraph "Tree-RG circuit with measurements": "this gives a preparation
algorithm for short-range correlated MPS with depth `O(log log(N/ε))`"). For every normal tensor
`A` there is `c`, depending only on `A`, with the following property. For every `N ≥ 2` and
`0 < ε ≤ 1` such that the periodic state `|φ_N(A)⟩` does not vanish, some unit vector `|ψ⟩`
with `ε(ψ, φ_N) = 1 - |⟨ψ|φ_N⟩| ≤ ε` is prepared with measurement rounds in depth at most
`c log(log(N/ε) + 1)`. No outcome is post-selected.

The block length is `q = ⌈a log(N/ε) + b⌉` (the sentence after Lemma 1: "$q = O (\log (N /
\epsilon))$"). If `q ≤ N`, the chain is cut into blocks "all of the same size, `q_N`, except for
the last one, which may be larger" (Supplemental Material, proof of Theorem 1), the error is at
most `ε` by Lemma 1'(i) (`MPSTensor.exists_blockApproximationError_le_mul`), and the trees of the
blocks have `O(log q)` depths
(`exists_isMeasurementConversion_blockIsometryState`). If `N < q`, then `|φ_N⟩`
itself is prepared, by the tree of one block, or in bounded depth on fewer than `4s` sites.

The periodic state is assumed nonzero, as the source's normalization `c_N > 0` presupposes; see
the Local fix of the module docstring. -/
theorem exists_isMeasurementConversion_le_log_log_of_mpvState_ne_zero {d D : ℕ}
    (A : MPSTensor d D) (hA : Kraus.IsNormal A) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], 2 ≤ N → mpvState A N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ, IsMeasurementConversion (Geometry.ring N) T
          (fun σ ↦ ∏ i, v i (σ i)) (fun x => ψ x)) ∧
        1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  classical
  -- Degenerate dimensions: the periodic state vanishes.
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · refine ⟨0, fun ε _ _ N _ _ h0 => absurd ?_ h0⟩
    ext s; simp [mpvState_apply, Matrix.trace]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun ε _ _ N _ _ h0 => absurd ?_ h0⟩
    ext s; exact (s ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩).elim0
  have : NeZero D := ⟨hD.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨B, ζ, σ, t, L, hζ, hmpv, hNB, hLC, hσ, htr, hfix, ht0, ht1, hlam, _, hinj⟩ :=
    exists_normalGaugeData hA
  set s := L + 2 with hsdef
  have hs0 : 0 < s := by omega
  have hinjs : ∀ m, s ≤ m → Kraus.IsInjective (Kraus.block B m) := fun m hm => hinj m (by omega)
  obtain ⟨C, hC⟩ := exists_isMeasurementConversion_blockIsometryState d s (8 * s)
    (by omega)
  obtain ⟨Ks, hKs⟩ := exists_isPreparedInDepth_of_norm_eq_one hd (4 * s)
  -- The quadratic unequal-block bound with `γ = 1/2`.
  obtain ⟨K, r, hK, hr0, _, herr⟩ :=
    exists_blockApproximationError_le_exp B hNB hLC hσ htr hfix hlam ht0 ht1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a := 1 / r with ha
  set b : ℝ := max (Real.log K) 0 / r + 4 * s + 1 with hb
  have ha0 : 0 < a := by positivity
  have hmax : 0 ≤ max (Real.log K) 0 / r := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hμ : 0 < Real.log (1 + Real.log 2) := Real.log_pos (by linarith only [hl2])
  set c₀ := (C : ℝ) * ((1 + Real.logb 2 (a + b + 1)) / Real.log (1 + Real.log 2) +
    1 / Real.log 2)
  have hc₀ : 0 ≤ c₀ := by
    have : 0 ≤ Real.logb 2 (a + b + 1) := Real.logb_nonneg one_lt_two (by linarith only [hb,
        ha0, hmax])
    positivity
  refine ⟨c₀ + Ks / Real.log (1 + Real.log 2), fun ε hε hε1 N _ hN h0 => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log 2 ≤ Real.log (N / ε) :=
    Real.log_le_log two_pos (hN2.trans (le_div_self (by positivity) hε hε1))
  have hlog0 : 0 ≤ Real.log (N / ε) := hl2.le.trans hlog
  -- Each depth bound below is `c₀ log(log(N/ε) + 1)` or a bounded depth.
  have hc : ∀ T : ℕ, ((T : ℝ) ≤ c₀ * Real.log (Real.log (N / ε) + 1) ∨ T ≤ Ks) →
      (T : ℝ) ≤ (c₀ + Ks / Real.log (1 + Real.log 2)) * Real.log (Real.log (N / ε) + 1) :=
    fun _ hT => natCast_le_add_div_mul_log_of_le_or_le hc₀ hlog hT
  -- The error is unchanged by the gauge and the rescaling.
  have hphase := norm_inner_normalizedMPVState_of_mpv_eq hζ (hmpv N)
  have hself : ∀ v : MPVSpace (Fin d) N, ‖v‖ = 1 → 1 - ‖⟪v, v⟫_ℂ‖ ≤ ε := fun v hv => by
    rw [inner_self_eq_norm_sq_to_K, hv]
    norm_num [hε.le]
  have hB0 : mpvState B N ≠ 0 := mpvState_ne_zero_of_mpv_eq hζ (hmpv N) h0
  set Q := a * Real.log (N / ε) + b with hQ
  set q := ⌈Q⌉₊ with hqdef
  have hQq : Q ≤ q := Nat.le_ceil Q
  have hqQ : (q : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have h4s : 4 * s ≤ q := by
    have : ((4 * s : ℕ) : ℝ) ≤ q := by
      push_cast
      have : (0 : ℝ) ≤ a * Real.log (N / ε) + max (Real.log K) 0 / r + 1 := by positivity
      linarith only [hQq, this]
    exact_mod_cast this
  by_cases hqN : q ≤ N
  · -- Long chains: `M - 1` blocks of length `q` and one of length `q' = q + N % q < 2q`.
    have hq0 : 0 < q := by omega
    obtain ⟨m, ℓ, hm, hsum, hℓq, hℓ2⟩ := exists_remainderBlocks hq0 hqN
    have hinjℓ : ∀ k, Kraus.IsInjective (Kraus.block B (ℓ k)) := fun k =>
      hinjs _ ((by omega : s ≤ q).trans (hℓq k))
    have hω : ∑ p, star (fixedPointPair σ p) * fixedPointPair σ p = 1 := by
      rw [fixedPointPair_norm_sq hσ.posSemidef, htr]
    obtain ⟨h, hh1, hh2⟩ := exists_two_pow_le hs0 h4s
    refine ⟨blockIsometryState B (fixedPointPair σ) hsum, C * (h + 1),
      norm_blockIsometryState B hω hsum hinjℓ, hc _ (Or.inl ?_),
      hC B hinjs _ hω h ℓ hsum (fun k => hh1.trans (hℓq k))
        (fun k => (hℓ2 k).trans (by linarith only [hh2])), ?_⟩
    · refine natCast_mul_succ_le_mul_log ha0 hb0 hlog ?_
      have : (2 : ℝ) ^ h ≤ q := by
        have : 2 ^ h ≤ q := by
          calc 2 ^ h ≤ 2 ^ (h + 2) * s := by
                rw [pow_add]; nlinarith only [hs0, Nat.one_le_two_pow (n := h)]
            _ ≤ q := hh1
        exact_mod_cast this
      linarith only [hqQ, this]
    · rw [← hphase]
      refine (herr (m + 1) ℓ hsum q hℓq hinjℓ).trans ?_
      -- `K M e^{-r q} ≤ ε` from `M ≤ N` and `r q ≥ log K + log(N/ε)`.
      have hMN : ((m + 1 : ℕ) : ℝ) ≤ N := by
        rw [← hm]; exact_mod_cast Nat.div_le_self N q
      have hN0 : (0 : ℝ) < N := by linarith only [hN2]
      have hrq : Real.log K + Real.log N - Real.log ε ≤ r * q := by
        have h1 : r * Q ≤ r * q := mul_le_mul_of_nonneg_left hQq hr0.le
        have h2 : r * Q = Real.log (N / ε) + max (Real.log K) 0 + r * (4 * s + 1) := by
          simp only [Q, b, a]; field_simp; ring
        rw [Real.log_div hN0.ne' hε.ne'] at h2
        have : 0 ≤ r * (4 * s + 1) := by positivity
        linarith only [h1, h2, this, le_max_left (Real.log K) 0]
      calc K * (((m + 1 : ℕ) : ℝ) * Real.exp (-(r * q)))
          ≤ K * (N * Real.exp (-(r * q))) := by gcongr
        _ ≤ ε := mul_mul_exp_neg_le_of_log_le hK hN0 hε hrq
  · -- Short chains: `N < q`, and `|φ_N⟩` itself is prepared.
    have hNQ : (N : ℝ) < Q := Nat.lt_ceil.mp (not_le.mp hqN)
    by_cases hN4 : 4 * s ≤ N
    · -- one block of `N` sites, with the pair `ω ∝ P |𝟙⟩`
      have hN1 : ∑ _ : Fin 1, N = N := by simp
      have hid := blockIsometryState_normalizedTracePair B N hN1
      have hinjN := hinjs N (by omega)
      have hω := sum_star_normalizedTracePair_mul B N hinjN hB0
      obtain ⟨h, hh1, hh2⟩ := exists_two_pow_le hs0 hN4
      refine ⟨normalizedMPVState B N, C * (h + 1), norm_normalizedMPVState hB0,
        hc _ (Or.inl ?_), ?_, ?_⟩
      · refine natCast_mul_succ_le_mul_log ha0 hb0 hlog ?_
        have : (2 : ℝ) ^ h ≤ N := by
          have : 2 ^ h ≤ N := by
            calc 2 ^ h ≤ 2 ^ (h + 2) * s := by
                  rw [pow_add]; nlinarith only [hs0, Nat.one_le_two_pow (n := h)]
              _ ≤ N := hh1
          exact_mod_cast this
        linarith only [hNQ, this]
      · rw [← hid]
        exact hC B hinjs _ hω h (fun _ : Fin 1 => N) hN1 (fun _ => hh1)
          (fun _ => by linarith only [hh2])
      · rw [← hphase]
        exact hself _ (norm_normalizedMPVState hB0)
    · -- fewer than `4s` sites: bounded depth
      have hψ := norm_normalizedMPVState h0
      refine ⟨normalizedMPVState A N, Ks, hψ, hc _ (Or.inr le_rfl),
        (hKs N hN (by omega) _ hψ).exists_isMeasurementConversion fun h' => ?_, hself _ hψ⟩
      have : normalizedMPVState A N = 0 := by
        ext x; exact congrFun h' x
      rw [this, norm_zero] at hψ
      exact zero_ne_one hψ

/-- **Preparation with measurements in depth `O(log log(N/ε))`, long chains**
(arXiv:2307.01696, paragraph "Tree-RG circuit with measurements"). For every normal tensor `A`
with `D ≥ 1` there are `c` and `N₀`, depending only on `A`, such that for every `N ≥ N₀` and
`0 < ε ≤ 1`, some unit vector `|ψ⟩` with `1 - |⟨ψ|φ_N⟩| ≤ ε` is prepared with measurement rounds
in depth at most `c log(log(N/ε) + 1)`.

This is `exists_isMeasurementConversion_le_log_log_of_mpvState_ne_zero` together
with `exists_mpvState_ne_zero_of_le`. -/
theorem exists_isMeasurementConversion_le_log_log {d D : ℕ} [NeZero D]
    (A : MPSTensor d D) (hA : Kraus.IsNormal A) :
    ∃ (c : ℝ) (N₀ : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ c * Real.log (Real.log (N / ε) + 1) ∧
        (∃ v : Fin N → Fin d → ℂ, IsMeasurementConversion (Geometry.ring N) T
          (fun σ ↦ ∏ i, v i (σ i)) (fun x => ψ x)) ∧
        1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  obtain ⟨c, hc⟩ := exists_isMeasurementConversion_le_log_log_of_mpvState_ne_zero
    A hA
  obtain ⟨N₀, hN₀⟩ := exists_mpvState_ne_zero_of_le A hA
  exact ⟨c, max N₀ 2, fun ε hε hε1 N _ hN =>
    hc ε hε hε1 N (le_of_max_le_right hN) (hN₀ N (le_of_max_le_left hN))⟩

end MPSPreparation
