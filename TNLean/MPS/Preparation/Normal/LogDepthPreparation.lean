/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Geometry.Ring
public import QICLean.Circuit.Model.Unitary
public import TNLean.MPS.Preparation.Measurement.SupportedBlockApproximation
import TNLean.MPS.Preparation.Circuit.AccuracyScale
import TNLean.MPS.Preparation.Normal.DepthLogBound
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import QICLean.Analysis.Isometry.UnitaryMulVecInner
import TNLean.MPS.Preparation.Circuit.StateApproximationError
import QICLean.Circuit.Model.ProductPreparation
import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import TNLean.MPS.Preparation.Circuit.BlockStatePreparation

/-!
# Preparation of a normal translation-invariant MPS in depth `O(log(N/ε))`, every chain length

This file proves eq. (1) of arXiv:2307.01696: a normal translation-invariant MPS on `N` sites is
prepared with error `ε` by a local circuit of depth `T = O(log(N/ε))`. It combines the depth
count for the approximating state (`MPSPreparation.hasBlockStateCircuits_isPreparedInDepth`)
with the approximation error of Lemma 1' (`MPSPreparation.exists_supported_block_approximation`),
for the block length `q ∝ log(N/ε)` chosen after Lemma 1 of the source ("it follows that
$q = O (\log (N / \epsilon))$").

* `MPSPreparation.exists_isPreparedInDepth_le_log_of_mpvState_ne_zero`: for every normal tensor
  `A` there is `c`, depending only on `A`, such that for `N ≥ 2`, `0 < ε ≤ 1` and
  `|φ_N(A)⟩ ≠ 0`, a unit vector with error at most `ε` is prepared in depth at most
  `c log(N/ε)`. This is eq. (1) of the source.
* `MPSPreparation.exists_isPreparedInDepth_le_log`: the same for every `N ≥ N₀`, without the
  condition `|φ_N(A)⟩ ≠ 0`, which holds for all `N ≥ N₀`
  (`MPSPreparation.exists_mpvState_ne_zero_of_le`).

The case of a block length dividing `N`, with the approximating state of eq. (10) itself, is
`TNLean.MPS.Preparation.Normal.DepthLogBound`.

For a chain at least as long as the block length `q = ⌈a log(N/ε) + b⌉`, the chain is cut into
blocks "all of the same size, `q_N`, except for the last one, which may be larger", as in the
Supplemental Material, proof of Theorem 1: `N = (M - 1) q + q'` with `q ≤ q' < 2q`. A shorter
chain, `N < q`, carries no block of length `q`; there `|φ_N⟩` is prepared exactly, in depth `O(N)`
for `N` beyond the injectivity length, as a single block
(`MPSPreparation.exists_blockIsometryState_eq_smul`), and in bounded depth below it
(`MPSPreparation.exists_isPreparedInDepth_of_norm_eq_one`). Since `N < q ≤ a log(N/ε) + b + 1`,
both depths are `O(log(N/ε))`. This choice of the block length is
`MPSPreparation.exists_depth_le_of_block_error`.

**Local fix (nonvanishing periodic state):** the source takes `|φ_N⟩` to be the normalized
periodic state, which presupposes `|φ_N(A)⟩ ≠ 0`; the main theorem assumes it. It fails for some
normal tensors at small `N`, and holds for every `N ≥ N₀`. Documented in
`docs/paper-gaps/mswc24_depth_upper_bound_nonzero_state.tex`.

The tensor is not assumed to be in the gauge of eq. (5) of the source: a normal tensor is brought
into it by a gauge transformation and a rescaling
(`MPSTensor.exists_hasComplementaryFixedPointGap_gauge_of_isNormal`), which change the normalized
state `|φ_N⟩` only by a phase.

It also contains the following results.

* `MPSPreparation.exists_isUnitaryCircuit_le_log_of_mpvState_ne_zero`,
  `MPSPreparation.exists_isUnitaryCircuit_le_log`: normal MPS are transformed into each other by
  circuits of depth `O(log(N/ε))`.
-/

@[expose] public section

open Matrix MPSTensor
open scoped BigOperators ComplexOrder InnerProductSpace
open QuantumCircuit

section LogDepthPreparation


namespace MPSPreparation

variable {d : ℕ}

/-- **A normal tensor at a prescribed accuracy.** If there are circuits for block states with
rate `f`, and short rings are prepared in bounded depth, then the normalized periodic states of a
normal tensor `A` are prepared with error `ε` in depth at most `c f(log(N/ε))`, for every `N ≥ 2`
with `|φ_N(A)⟩ ≠ 0`. This is the case of one sector of `exists_preparation_of_normal_sectors`,
after the gauge transformation and rescaling of `exists_normalGaugeData`. -/
theorem exists_preparation_of_isNormal {D : ℕ} (A : MPSTensor d D) (hA : Kraus.IsNormal A)
    {Prep : ∀ N : ℕ, ℕ → MPVSpace (Fin d) N → Prop} {f : ℝ → ℝ}
    (hf0 : 0 < f (Real.log 2)) (hf : MonotoneOn f (Set.Ici (Real.log 2)))
    (hprep : HasBlockStateCircuits Prep f 1)
    (hshort : ∀ L, ∃ Ks, ∀ N, 2 ≤ N → N < L → ∀ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 → Prep N Ks ψ) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ N : ℕ, 2 ≤ N → mpvState A N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * f (Real.log (N / ε)) ∧
        Prep N T ψ ∧ 1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · refine ⟨0, fun ε _ _ N _ h0 => absurd ?_ h0⟩
    ext s; simp [mpvState_apply, Matrix.trace]
  have : NeZero D := ⟨hD.ne'⟩
  obtain ⟨B, ζ, σ, -, -, hζ, hmpv, hNB, hLC, hσ, htr, hfix, -⟩ := exists_normalGaugeData hA
  exact exists_preparation_of_normal_sectors (Aj := fun _ : Fin 1 => B) (fun _ => hNB)
    (fun _ => hLC) (σ := fun _ => σ) (fun _ => hσ) (fun _ => htr) (fun _ => hfix)
    (fun j j' hj => absurd (Subsingleton.elim j j') hj) (fun N => mpvState A N ≠ 0)
    (fun N => mpvState A N) (fun N _ => (ζ ^ N)⁻¹) (fun _ h => h)
    (fun N _ _ s => by
      rw [Fin.sum_univ_one, mpvState_apply, hmpv, inv_mul_cancel_left₀ (pow_ne_zero N hζ)])
    hf0 hf hprep hshort

/-- A scalar multiple of a vector prepared in depth `T` is prepared in depth `T`: the scalar is
absorbed by one factor of the product vector. -/
private theorem isPreparedInDepth_smul {N T : ℕ} [NeZero N] {ψ : Cfg d N → ℂ}
    (h : IsPreparedInDepth (Geometry.ring N) T ψ) (a : ℂ) :
    IsPreparedInDepth (Geometry.ring N) T (a • ψ) := by
  obtain ⟨U, hU, v, rfl⟩ := h
  refine ⟨U, hU, fun i => (if i = 0 then a else 1) • v i, ?_⟩
  rw [← mulVec_smul]
  congr 1
  funext σ
  simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_ite_eq',
    Finset.mem_univ, ite_true]

/-- One unitary per block is a circuit for a block state, of linear rate. -/
theorem hasBlockStateCircuits_isPreparedInDepth :
    HasBlockStateCircuits (d := d)
      (fun N T ψ => IsPreparedInDepth (Geometry.ring N) T fun s => ψ s) (fun x => x) 1 := by
  intro D A S L hinj
  obtain ⟨C, hC⟩ := exists_isPreparedInDepth_chainBlockIsometryState_of_isInjectiveOn d D
  have key : PreparesBlockStates (d := d)
      (fun N T ψ => IsPreparedInDepth (Geometry.ring N) T fun s => ψ s)
      A S (L + 3 * D) (fun q => 2 * C * q) 1 := by
    intro M N _ _ ℓ hN q hq hℓq hℓ2 ω hω hωS α hα
    have h := hC ℓ hN (fun _ => A) (fun _ => S) (fun _ => ω 0)
      (fun _ => (hω 0 0).trans (ite_eq_left rfl)) (fun c hc => hωS 0 c hc) (2 * q)
      (fun k => by have := hℓq k; omega) hℓ2
      fun k => by rw [chainBlockTensor_const]; exact hinj _ (by have := hℓq k; omega)
    rw [← blockIsometryState_eq_chainBlockIsometryState] at h
    rw [Fin.sum_univ_one]
    exact (isPreparedInDepth_smul h (α 0)).mono (by nlinarith only [])
  exact ⟨L + 3 * D, _, by omega, exists_linear_cost_le _, key, key⟩

/-- **Preparation in depth `O(log(N/ε))`** (arXiv:2307.01696, eq. (1)). For every normal tensor
`A` there is `c`, depending only on `A`, with the following property. For every `N ≥ 2` and
`0 < ε ≤ 1` such that the periodic state `|φ_N(A)⟩` does not vanish, some unit vector `|ψ⟩` with
`ε(ψ, φ_N) = 1 - |⟨ψ|φ_N⟩| ≤ ε` is prepared from a product state in depth at most
`c log(N/ε)`.

arXiv:2307.01696, eq. (1) (`T=O(\log (N/\eps))`), with the block length
`q = ⌈a log(N/ε) + b⌉` of the sentence after Lemma 1 ("it follows that
$q = O (\log (N / \epsilon))$"). If `q ≤ N`, the chain is cut into blocks "all of the same size,
`q_N`, except for the last one, which may be larger" (Supplemental Material, proof of
Theorem 1), `N = (M - 1) q + q'` with `q ≤ q' < 2q`; the approximating state of these blocks has
error at most `K M e^{-r q} ≤ ε` and depth at most `2 C q`. If `N < q`, then `|φ_N⟩` itself is
prepared as one block, in depth `O(N)`, or in bounded depth when `N` is below the injectivity
length plus `3D`. This is `exists_preparation_of_isNormal` for unitary circuits.

The periodic state is assumed nonzero, as the source's normalization `c_N > 0` presupposes; see
the Local fix of the module docstring. -/
theorem exists_isPreparedInDepth_le_log_of_mpvState_ne_zero {D : ℕ} (A : MPSTensor d D)
    (hA : Kraus.IsNormal A) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], 2 ≤ N → mpvState A N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * Real.log (N / ε) ∧
        IsPreparedInDepth (Geometry.ring N) T (fun s => ψ s) ∧
          1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun ε _ _ N _ _ h0 => absurd ?_ h0⟩
    ext s; exact (s ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩).elim0
  obtain ⟨c, hc⟩ := exists_preparation_of_isNormal A hA (f := fun x => x)
    (Prep := fun N T ψ => IsPreparedInDepth (Geometry.ring N) T fun s => ψ s)
    (Real.log_pos one_lt_two) (monotone_id.monotoneOn _) hasBlockStateCircuits_isPreparedInDepth
    fun L => by
      obtain ⟨K, hK⟩ := exists_isPreparedInDepth_of_norm_eq_one hd L
      refine ⟨K, fun N hN hNL ψ hψ => ?_⟩
      have : NeZero N := ⟨by omega⟩
      exact hK N hN hNL.le ψ hψ
  exact ⟨c, fun ε hε hε1 N _ hN h0 => hc ε hε hε1 N hN h0⟩

/-- **The periodic state of a normal tensor does not vanish on long chains.** For a normal
tensor `A` there is `N₀` with `|φ_N(A)⟩ ≠ 0` for all `N ≥ N₀`: in the gauge of eq. (5) of
arXiv:2307.01696, `‖φ_N‖² = Tr E^N → 1` (Supplemental Material, proof of Lemma 1'(i):
`|c_N - 1| = O(e^{-N/ξ})`). -/
theorem exists_mpvState_ne_zero_of_le {D : ℕ} [NeZero D] (A : MPSTensor d D)
    (hA : Kraus.IsNormal A) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → mpvState A N ≠ 0 := by
  obtain ⟨B, ζ, σ, t, L, hζ, hmpv, hNB, hLC, hσ, htr, hfix, ht0, ht1, hlam, hnorm, -⟩ :=
    exists_normalGaugeData hA
  obtain ⟨K, hK, hc⟩ := exists_abs_norm_mpvState_sq_sub_one_le B hNB hLC hσ htr hfix hlam
    (γ := 1 / 4) (by norm_num) (by norm_num)
  set x := Real.exp (-(1 / 4) / correlationLength (t : ℂ))
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by
    rw [Real.exp_lt_one_iff, neg_div_correlationLength, hnorm]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg ht0 ht1)
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (K + 1) by positivity) hx1
  refine ⟨N₀, fun N hN h0 => ?_⟩
  have hB0 : mpvState B N = 0 := by
    ext s
    rw [mpvState_apply, hmpv]
    have := congrArg (fun v : MPVSpace (Fin d) N => v s) h0
    simp only [mpvState_apply, PiLp.zero_apply] at this
    rw [this, mul_zero, PiLp.zero_apply]
  have h1 := hc N
  rw [hB0, norm_zero] at h1
  have h2 : x ^ N ≤ x ^ N₀ := pow_le_pow_of_le_one hx0 hx1.le hN
  have h3 : K * x ^ N < 1 := by
    calc K * x ^ N ≤ K * x ^ N₀ := mul_le_mul_of_nonneg_left h2 hK
      _ ≤ (K + 1) * x ^ N₀ := by linarith only [pow_nonneg hx0 N₀]
      _ < (K + 1) * (1 / (K + 1)) := by gcongr
      _ = 1 := by field_simp
  norm_num at h1
  linarith only [h3, h1]

/-- **Preparation in depth `O(log(N/ε))`, long chains** (arXiv:2307.01696, eq. (1)). For every
normal tensor `A` with `D ≥ 1` there are `c` and `N₀`, depending only on `A`, such that for every
`N ≥ N₀` and `0 < ε ≤ 1`, some unit vector `|ψ⟩` with `1 - |⟨ψ|φ_N⟩| ≤ ε` is prepared from a
product state in depth at most `c log(N/ε)`.

This is `exists_isPreparedInDepth_le_log_of_mpvState_ne_zero` together with
`exists_mpvState_ne_zero_of_le`; eq. (1) is an asymptotic statement, and no condition on `N` or
`ε` other than `N ≥ N₀` is needed. -/
theorem exists_isPreparedInDepth_le_log {D : ℕ} [NeZero D] (A : MPSTensor d D)
    (hA : Kraus.IsNormal A) :
    ∃ (c : ℝ) (N₀ : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * Real.log (N / ε) ∧
        IsPreparedInDepth (Geometry.ring N) T (fun s => ψ s) ∧
          1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  obtain ⟨c, hc⟩ := exists_isPreparedInDepth_le_log_of_mpvState_ne_zero A hA
  obtain ⟨N₀, hN₀⟩ := exists_mpvState_ne_zero_of_le A hA
  exact ⟨c, max N₀ 2, fun ε hε hε1 N _ hN =>
    hc ε hε hε1 N (le_of_max_le_right hN) (hN₀ N (le_of_max_le_left hN))⟩

end MPSPreparation

end LogDepthPreparation

section CircuitEquivalence

/-!
## Normal MPS are transformed into each other by circuits of depth `O(log(N/ε))`

arXiv:2307.01696, "Discussion and outlook": "Our results also imply that MPS in the same phase
can be transformed into each other using a log-depth circuit". The states of that paper are the
normal MPS, which "all lie in the topologically trivial phase" (main text, before eq. (1)); this
file proves the statement for them, as a consequence of eq. (1)
(`MPSPreparation.exists_isPreparedInDepth_le_log_of_mpvState_ne_zero`).

**Scope restriction (normal tensors):** the source's claim concerns "MPS in the same phase"; this
file treats only the case where both tensors are normal, the trivial phase of the classification
without symmetry. Non-normal states are not treated, and nothing is claimed about phases defined
with a symmetry. Documented in `docs/paper-gaps/mswc24_same_phase_circuit_normal_case.tex`.

Write `|φ_N(A)⟩` for the periodic state of `A` and `|φ_N(A)⟩/‖φ_N(A)‖` for its normalization
when it is nonzero. If `U_A |0⋯0⟩` approximates `|φ_N(A)⟩/‖φ_N(A)‖` and `U_B |0⋯0⟩` approximates
`|φ_N(B)⟩/‖φ_N(B)‖`, up to scalars, then `U_B U_A†` maps the first normalized state close to the
second. The adjoint of a local circuit is a local
circuit of the same depth (`QuantumCircuit.IsUnitaryCircuit.conjTranspose`), depths add in series
(`QuantumCircuit.IsUnitaryCircuit.mul`), and the two product vectors are replaced by `|0⋯0⟩` at
no cost in depth, the one-site unitaries forming a layer of depth `0`
(`QuantumCircuit.IsPreparedInDepth.exists_eq_smul_mulVec_prod_single`).

The error is measured as in eq. (1), by `ε(ψ, φ) = 1 - |⟨ψ|φ⟩|`. It is not a metric, but it
satisfies `ε(x, z) ≤ 2 (ε(x, y) + ε(y, z))` on unit vectors
(`MPSPreparation.one_sub_norm_inner_le_two_mul_add`), since `2 ε(x, y)` is the squared distance
from `x` to the closest unit multiple of `y`.

### Main results

* `MPSPreparation.exists_isUnitaryCircuit_le_log_of_mpvState_ne_zero`: for normal tensors
  `A` and `B` with the same physical dimension there is `c`, depending only on `A` and `B`, such
  that for `N ≥ 2`, `0 < ε ≤ 1`, `|φ_N(A)⟩ ≠ 0` and `|φ_N(B)⟩ ≠ 0`, a local circuit of depth at
  most `c log(N/ε)` maps `|φ_N(A)⟩/‖φ_N(A)‖` to a vector `ψ` with
  `1 - |⟨ψ|φ_N(B)⟩|/‖φ_N(B)‖ ≤ ε`.
* `MPSPreparation.exists_isUnitaryCircuit_le_log`: the same for every `N ≥ N₀`, without the
  conditions `|φ_N(A)⟩ ≠ 0` and `|φ_N(B)⟩ ≠ 0`.
-/

namespace MPSPreparation

/-! ### Transforming normal MPS into each other -/

variable {d : ℕ}

/-- **Normal MPS are transformed into each other in depth `O(log(N/ε))`** (arXiv:2307.01696,
"Discussion and outlook": "MPS in the same phase can be transformed into each other using a
log-depth circuit"; the normal MPS "all lie in the topologically trivial phase", main text before
eq. (1)). For normal tensors `A` and `B` with the same physical dimension there is `c`, depending
only on `A` and `B`, with the following property. For every `N ≥ 2` and `0 < ε ≤ 1` such that
the periodic states `|φ_N(A)⟩` and `|φ_N(B)⟩` do not vanish, some local circuit `U` of depth at
most `c log(N/ε)` maps the normalized state `|φ_N(A)⟩/‖φ_N(A)‖` to a vector `ψ` with
`1 - |⟨ψ|φ_N(B)⟩|/‖φ_N(B)‖ ≤ ε`.

The circuit is `U_B U_A†`, where `U_A |0⋯0⟩` and `U_B |0⋯0⟩` prepare the normalized states
`|φ_N(A)⟩/‖φ_N(A)‖` and `|φ_N(B)⟩/‖φ_N(B)‖`, up to scalars, with error `ε/4` by eq. (1)
(`exists_isPreparedInDepth_le_log_of_mpvState_ne_zero`). The periodic states are assumed
nonzero, as in that theorem; see the Local fix (nonvanishing periodic state) in this
file, documented in
`docs/paper-gaps/mswc24_depth_upper_bound_nonzero_state.tex`. -/
theorem exists_isUnitaryCircuit_le_log_of_mpvState_ne_zero {D D' : ℕ} (A : MPSTensor d D)
    (B : MPSTensor d D') (hA : Kraus.IsNormal A) (hB : Kraus.IsNormal B) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], 2 ≤ N → mpvState A N ≠ 0 →
      mpvState B N ≠ 0 → ∃ (U : Matrix (Cfg d N) (Cfg d N) ℂ) (T : ℕ),
        IsUnitaryCircuit (Geometry.ring N) T U ∧ (T : ℝ) ≤ c * Real.log (N / ε) ∧
        ∃ ψ : MPVSpace (Fin d) N, (fun s => ψ s) = U *ᵥ (fun s => normalizedMPVState A N s) ∧
          1 - ‖⟪ψ, normalizedMPVState B N⟫_ℂ‖ ≤ ε := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun ε _ _ N _ _ h0 _ => absurd ?_ h0⟩
    ext s; exact (s ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩).elim0
  obtain ⟨cA, hcA⟩ := exists_isPreparedInDepth_le_log_of_mpvState_ne_zero A hA
  obtain ⟨cB, hcB⟩ := exists_isPreparedInDepth_le_log_of_mpvState_ne_zero B hB
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨3 * max cA 0 + 3 * max cB 0 + 4 / Real.log 2,
    fun ε hε hε1 N _ hN h0A h0B => ?_⟩
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨ψA, TA, hψA, hTA, hpA, herrA⟩ := hcA (ε / 4) hε4 (by linarith only [hε1]) N hN h0A
  obtain ⟨ψB, TB, hψB, hTB, hpB, herrB⟩ := hcB (ε / 4) hε4 (by linarith only [hε1]) N hN h0B
  -- Both preparations start from `|0⋯0⟩`, up to scalars.
  have hne : ∀ v : MPVSpace (Fin d) N, ‖v‖ = 1 → (fun s => v s) ≠ 0 := fun v hv h0 => by
    have : v = 0 := by ext s; exact congrFun h0 s
    rw [this, norm_zero] at hv
    exact zero_ne_one hv
  obtain ⟨UA, hUA, a, ha⟩ :=
    hpA.exists_eq_smul_mulVec_prod_single (fun _ => ⟨0, hd⟩) (hne ψA hψA)
  obtain ⟨UB, hUB, b, hb⟩ :=
    hpB.exists_eq_smul_mulVec_prod_single (fun _ => ⟨0, hd⟩) (hne ψB hψB)
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hne ψB hψB (by rw [hb, zero_smul])
  set U := UB * star UA
  have hU : IsUnitaryCircuit (Geometry.ring N) (TB + TA) U := hUB.mul hUA.conjTranspose
  have hUu := hU.mem_unitaryGroup
  -- `U` maps `ψA` to the multiple `(a / b) ψB` of `ψB`.
  have hUA' : star UA * UA = 1 := Unitary.star_mul_self_of_mem hUA.mem_unitaryGroup
  have hUψ : U *ᵥ (fun s => ψA s) = fun s => ((a / b) • ψB) s := by
    have : (fun s => ((a / b) • ψB) s) = (a / b) • fun s => ψB s := rfl
    rw [this, hb, ha, mulVec_smul, mulVec_mulVec, Matrix.mul_assoc, hUA', Matrix.mul_one,
      smul_smul, div_mul_cancel₀ _ hb0]
  have hnA := norm_normalizedMPVState h0A
  have hnB := norm_normalizedMPVState h0B
  set φA := normalizedMPVState A N
  set φB := normalizedMPVState B N
  set ψ : MPVSpace (Fin d) N := WithLp.toLp 2 (U *ᵥ fun s => φA s)
  have hψ : (fun s => ψ s) = U *ᵥ fun s => φA s := rfl
  have hχ := Matrix.norm_eq_of_mulVec_eq hUu hUψ.symm
  have hκ : ‖(a / b) • ψB‖ = 1 := hχ.trans hψA
  refine ⟨U, TB + TA, hU, ?_, ψ, hψ, ?_⟩
  · -- `log(4N/ε) ≤ 3 log(N/ε)` and `4 ≤ (4 / log 2) log(N/ε)`.
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hlog : Real.log 2 ≤ Real.log (N / ε) :=
      Real.log_le_log two_pos (hN2.trans (le_div_self (by positivity) hε hε1))
    have h4 : Real.log (N / (ε / 4)) ≤ 3 * Real.log (N / ε) := by
      rw [show (N : ℝ) / (ε / 4) = 4 * (N / ε) by field_simp,
        Real.log_mul (by norm_num) (by positivity),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      linarith only [hlog]
    have hlogpos : 0 ≤ Real.log (N / (ε / 4)) := (hl2.le.trans hlog).trans
      (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hε4
        (by linarith only [hε4])))
    have hA' : (TA : ℝ) ≤ 3 * max cA 0 * Real.log (N / ε) := by
      calc (TA : ℝ) ≤ cA * Real.log (N / (ε / 4)) := hTA
        _ ≤ max cA 0 * Real.log (N / (ε / 4)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlogpos
        _ ≤ max cA 0 * (3 * Real.log (N / ε)) :=
          mul_le_mul_of_nonneg_left h4 (le_max_right _ _)
        _ = 3 * max cA 0 * Real.log (N / ε) := by ring
    have hB' : (TB : ℝ) ≤ 3 * max cB 0 * Real.log (N / ε) := by
      calc (TB : ℝ) ≤ cB * Real.log (N / (ε / 4)) := hTB
        _ ≤ max cB 0 * Real.log (N / (ε / 4)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hlogpos
        _ ≤ max cB 0 * (3 * Real.log (N / ε)) :=
          mul_le_mul_of_nonneg_left h4 (le_max_right _ _)
        _ = 3 * max cB 0 * Real.log (N / ε) := by ring
    have h4' : (4 : ℝ) ≤ 4 / Real.log 2 * Real.log (N / ε) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      linarith only [hlog]
    push_cast
    linarith only [hA', hB', h4']
  · -- The triangle step through `U ψA = (a / b) ψB`.
    have h1 : ⟪ψ, (a / b) • ψB⟫_ℂ = ⟪φA, ψA⟫_ℂ := Matrix.inner_eq_of_mulVec_eq hUu hψ hUψ.symm
    have hψn : ‖ψ‖ = 1 := (Matrix.norm_eq_of_mulVec_eq hUu hψ).trans hnA
    have hab : ‖a / b‖ = 1 := by rwa [norm_smul, hψB, mul_one] at hκ
    have h2 : ‖⟪(a / b) • ψB, φB⟫_ℂ‖ = ‖⟪ψB, φB⟫_ℂ‖ := by
      rw [inner_smul_left, norm_mul, Complex.norm_conj, hab, one_mul]
    have htri := one_sub_norm_inner_le_two_mul_add hψn hκ hnB
    rw [h1, h2, norm_inner_symm φA ψA] at htri
    linarith only [herrA, herrB, htri]

/-- **Normal MPS are transformed into each other in depth `O(log(N/ε))`, long chains**
(arXiv:2307.01696, "Discussion and outlook"). For normal tensors `A` and `B` with the same
physical dimension and bond dimensions at least `1` there are `c` and `N₀`, depending only on `A`
and `B`, such that for every `N ≥ N₀` and `0 < ε ≤ 1` some local circuit of depth at most
`c log(N/ε)` maps the normalized state `|φ_N(A)⟩/‖φ_N(A)‖` to a vector `ψ` with
`1 - |⟨ψ|φ_N(B)⟩|/‖φ_N(B)‖ ≤ ε`.

This is `exists_isUnitaryCircuit_le_log_of_mpvState_ne_zero` together with
`exists_mpvState_ne_zero_of_le`, as `exists_isPreparedInDepth_le_log` is for eq. (1). -/
theorem exists_isUnitaryCircuit_le_log {D D' : ℕ} [NeZero D] [NeZero D']
    (A : MPSTensor d D) (B : MPSTensor d D') (hA : Kraus.IsNormal A) (hB : Kraus.IsNormal B) :
    ∃ (c : ℝ) (N₀ : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∃ (U : Matrix (Cfg d N) (Cfg d N) ℂ) (T : ℕ),
        IsUnitaryCircuit (Geometry.ring N) T U ∧ (T : ℝ) ≤ c * Real.log (N / ε) ∧
        ∃ ψ : MPVSpace (Fin d) N, (fun s => ψ s) = U *ᵥ (fun s => normalizedMPVState A N s) ∧
          1 - ‖⟪ψ, normalizedMPVState B N⟫_ℂ‖ ≤ ε := by
  obtain ⟨c, hc⟩ := exists_isUnitaryCircuit_le_log_of_mpvState_ne_zero A B hA hB
  obtain ⟨NA, hNA⟩ := exists_mpvState_ne_zero_of_le A hA
  obtain ⟨NB, hNB⟩ := exists_mpvState_ne_zero_of_le B hB
  exact ⟨c, max (max NA NB) 2, fun ε hε hε1 N _ hN =>
    hc ε hε hε1 N (le_of_max_le_right hN) (hNA N (le_of_max_le_left (le_of_max_le_left hN)))
      (hNB N (le_of_max_le_right (le_of_max_le_left hN)))⟩

end MPSPreparation

end CircuitEquivalence
