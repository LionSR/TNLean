/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Model.Measurement
public import TNLean.MPS.Tensor.Overlap
public import QICLean.Circuit.Geometry.Ring
import TNLean.MPS.Preparation.Normal.LogDepthPreparation
import TNLean.MPS.Preparation.Measurement.CoherentBlockTreePreparation
import TNLean.MPS.Preparation.Circuit.AccuracyScale
import TNLean.MPS.Preparation.Circuit.StateApproximationError
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Circuit.BlockStatePreparation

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
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · exact ⟨0, fun ε hε _ N _ _ h0 => ⟨_, 0, norm_normalizedMPVState h0, by simp,
      (isPreparedInDepth_zero_of_le_one (by omega) _).exists_isMeasurementConversion
        (coe_ne_zero_of_norm_eq_one (norm_normalizedMPVState h0)),
      one_sub_norm_inner_self_le hε.le (norm_normalizedMPVState h0)⟩⟩
  obtain ⟨c, hc⟩ := exists_preparation_of_isNormal A hA log_log_two_add_one_pos
    monotoneOn_log_add_one (hasBlockStateCircuits_isMeasurementConversion hd2 1)
    (exists_isMeasurementConversion_of_norm_eq_one (by omega))
  exact ⟨c, fun ε hε hε1 N _ hN h0 => hc ε hε hε1 N hN h0⟩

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
