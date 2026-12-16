/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Preparation.Normal.DepthLogBound
import TNLean.MPS.Preparation.Normal.LogDepthPreparation
import TNLean.MPS.Preparation.Circuit.RegisterTreeState
import TNLean.MPS.Preparation.Circuit.UnequalTreePreparation
import TNLean.MPS.Preparation.Circuit.RemainderBlocks
import QICLean.Circuit.Model.Measurement

/-!
# Preparation with measurements in depth `O(log log(N/ε))`

The paragraph "Tree-RG circuit with measurements" of arXiv:2307.01696 teleports the registers of
the tree-RG circuit of eq. (16) next to each other, so that "every isometry in eq. (16) takes
constant time using measurement", and concludes that "this gives a preparation algorithm for
short-range correlated MPS with depth `O(log log(N/ε))`". This file proves it for normal
tensors.

## The protocol

Let `A` be a tensor whose blocked tensor over `s` sites is injective, so that `D² ≤ d^s` and a
register of `s` sites carries `ℂ^{D²}`. Cut the ring of `N = M q` sites, `q = s 2^{k+1}`, into
`M` blocks of `q` sites. The protocol

1. applies a local circuit preparing the pairs `|ω⟩_{R_b L_{b+1}}` of the fixed-point state on
   the last `s` sites of every block and the first `s` sites of the next, as in eq. (12), in one
   round without measurements;
2. applies to every block the tree of unitaries `MPSPreparation.regTreeGate` of the `k + 1`
   layers of eq. (16), on registers of `s` sites, with the measurement circuit of
   `MPSPreparation.exists_rounds_blockLayerOp_regTreeOp`, of depth at most `4s + K` per layer.

After every sequence of outcomes the output is a scalar multiple of the approximating state
`|φ'_N⟩ = V^{⊗M} |Ω⟩` of eq. (10) with blocks of `q` sites
(`MPSPreparation.exists_isMeasurementConversion_approximatingMPVState`): the
tree of every block implements the isometry `V` of the polar decomposition of the blocked
tensor (`MPSPreparation.regTreeOp_apply_blockInputCfg`). The total depth is at most `C (k + 1)`,
with `C` depending only on `d` and `s`.

## The depth

For a normal tensor, the gauge of eq. (5) gives a length `s` from which on the blocked tensors
are injective. With the error bound of Lemma 1'(i) at a slope `a > ξ/2`
(`MPSPreparation.exists_approximationError_le_of_slope`), the error is at most `ε` once
`s 2^{k+1} ≥ a log(N/ε) + b`; if moreover `s 2^{k+1} ≤ 2 (a log(N/ε) + b)`, then
`k ≤ log₂(a log(N/ε) + b)` and the depth `C (k + 1)` is `O(log log(N/ε))`
(`MPSPreparation.exists_isMeasurementConversion_le_logb_log`).

The first results treat equal blocks of length `q = s 2^{k+1}` dividing `N`, with complete
binary trees. The all-length theorems at the end remove that divisibility condition by using
blocks of unequal lengths as in the Supplemental Material, proof of Theorem 1, and trees on leaves
of unequal widths: `MPSPreparation.exists_isMeasurementConversion_le_log_log_of_mpvState_ne_zero`
covers every chain length `N ≥ 2` with `|φ_N(A)⟩ ≠ 0`, and
`MPSPreparation.exists_isMeasurementConversion_le_log_log` covers every `N ≥ N₀` without a
nonvanishing hypothesis.

**Local fix (nonvanishing periodic state):** in
`exists_isMeasurementConversion_le_log_log_of_mpvState_ne_zero`, the source takes `|φ_N⟩` to be
the normalized periodic state, which presupposes `|φ_N(A)⟩ ≠ 0`; the theorem assumes it, and
`exists_isMeasurementConversion_le_log_log` removes it for every `N ≥ N₀`. Documented in
`docs/paper-gaps/mswc24_depth_upper_bound_nonzero_state.tex`.

## Main results

* `MPSPreparation.isZeroOn_regCentralSites_pairLayerOp_mulVec` — the pairs leave `|0⟩` at the
  sites of every block other than its first and its last `s` sites.
* `MPSPreparation.exists_isMeasurementConversion_approximatingMPVState`.
* `MPSPreparation.exists_isMeasurementConversion_approximationError_le`.
* `MPSPreparation.exists_isMeasurementConversion_le_logb_log`.
* `MPSPreparation.exists_isMeasurementConversion_le_log_log_of_mpvState_ne_zero`.
* `MPSPreparation.exists_isMeasurementConversion_le_log_log`.

## References

* arXiv:2307.01696 (Malz, Styliaris, Wei, Cirac), eqs. (5), (10)–(12) and (16), Lemma 1'(i),
  paragraph "Tree-RG circuit with measurements", and Supplemental Material, proof of Theorem 1.
-/

open Matrix MPSTensor
open scoped BigOperators ComplexOrder InnerProductSpace
open QuantumCircuit

namespace MPSPreparation

/-! ### The pairs -/

section Pairs

variable {d s M N : ℕ} [NeZero d] [NeZero N] {k : ℕ}

omit [NeZero N] in
/-- The layer of pairs applied to the all-`|0⟩` state leaves `|0⟩` at every site of every block
other than its first and its last `s` sites. -/
theorem isZeroOn_regCentralSites_pairLayerOp_mulVec (hN : ∑ _ : Fin M, s * 2 ^ (k + 1) = N)
    (hr : ∀ _ : Fin M, s + s ≤ s * 2 ^ (k + 1))
    (W : Fin M → Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ) :
    IsZeroOn (regCentralSites (k := k) (s := s) hN)
      (pairLayerOp hN hr W *ᵥ fun σ : Cfg d N =>
        ∏ i, (Pi.single (⟨0, NeZero.pos d⟩ : Fin d) (1 : ℂ) : Fin d → ℂ) (σ i)) :=
  isZeroOn_pairLayerOp_mulVec_productVector hN hr W

end Pairs

/-! ### The approximating state with measurements -/

/-- Injectivity of the blocked tensor over `s` sites passes to blocks of `s 2^{k+1}` sites. -/
private theorem isInjective_block_mul_two_pow {d D s : ℕ} {A : MPSTensor d D}
    (hA : Kraus.IsInjective (Kraus.block A s)) (k : ℕ) :
    Kraus.IsInjective (Kraus.block A (s * 2 ^ (k + 1))) := by
  have := block_isInjective_mul_of_block_isInjective A
    (m := 2 ^ (k + 1)) (pow_pos two_pos _) hA
  rwa [mul_comm] at this

/-- **The approximating state is prepared with measurements in depth `O(k)`** (arXiv:2307.01696,
paragraph "Tree-RG circuit with measurements", with eqs. (10)–(12) and (16)). For every `d ≥ 1`
and `s ≥ 1` there is `C`, depending only on `d` and `s`, with the following property. Let `A`
be a tensor whose blocked tensor over `s` sites is injective, and let `σ ≥ 0` with `Tr σ = 1`.
For every `k` and every number of blocks `M ≥ 1`, the approximating state `|φ'_N⟩` of eq. (10)
with blocks of `q = s 2^{k+1}` sites, on `N = M q` sites, is prepared with measurement rounds in
depth at most `C (k + 1)`: the pairs of the fixed point are prepared by a local circuit, and the
tree-RG circuit of every block, on registers of `s` sites, is applied with measurements one
layer at a time. No outcome is post-selected. -/
theorem exists_isMeasurementConversion_approximatingMPVState (d s : ℕ)
    [NeZero d] [NeZero s] :
    ∃ C : ℕ, ∀ {D : ℕ} (A : MPSTensor d D), Kraus.IsInjective (Kraus.block A s) →
      ∀ (σ : Matrix (Fin D) (Fin D) ℂ), σ.PosSemidef → σ.trace = 1 →
        ∀ (k M : ℕ) [NeZero M],
          ∃ v : Fin (M * (s * 2 ^ (k + 1))) → Fin d → ℂ,
            IsMeasurementConversion (Geometry.ring (M * (s * 2 ^ (k + 1)))) (C * (k + 1))
              (fun x ↦ ∏ i, v i (x i))
              fun x => approximatingMPVState A σ (s * 2 ^ (k + 1)) M x := by
  classical
  have hd : 0 < d := NeZero.pos d
  have hs : 0 < s := NeZero.pos s
  have : NeZero (s + s) := ⟨by omega⟩
  obtain ⟨K, hK⟩ : ∃ K, ∀ X : Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ,
      X ∈ unitary (Matrix (Cfg d (s + s)) (Cfg d (s + s)) ℂ) →
        IsGateProduct (Geometry.graph (SimpleGraph.pathGraph (s + s))) K X :=
    ⟨_, fun X hX ↦ isGateProduct_pathGraph_unitaryGateCount hX⟩
  refine ⟨2 * K + 4 * s, fun {D} A hA σ hσ htr k M _ => ?_⟩
  set q := s * 2 ^ (k + 1) with hq
  have : NeZero (M * q) :=
    ⟨Nat.mul_ne_zero (NeZero.ne M) (Nat.mul_ne_zero hs.ne' (by positivity))⟩
  have hN : ∑ _ : Fin M, q = M * q := by simp
  have hr : ∀ _ : Fin M, s + s ≤ q := fun _ => by
    have : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right two_pos (by omega)
    rw [hq]; nlinarith
  -- Registers of `s` sites carry the bond legs and `ℂ^{D²}`.
  have hDD : D * D ≤ d ^ s := mul_self_le_pow_of_isInjective_block hA
  obtain ⟨enc⟩ : Nonempty (Fin (D * D) ↪ Cfg d s) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hDD)
  obtain ⟨dig⟩ : Nonempty (Fin D ↪ Cfg d s) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.le_mul_self D).trans hDD)
  have h2 : Kraus.IsInjective (Kraus.block (Kraus.block A s) 2) := isInjective_block_two hA
  have hBq : Kraus.IsInjective (Kraus.block A q) := isInjective_block_mul_two_pow hA k
  -- The pairs of the fixed point.
  obtain ⟨W, hWu, hW⟩ := exists_pairUnitary hd dig.injective (fixedPointPair σ)
    (by rw [fixedPointPair_norm_sq hσ, htr])
  obtain ⟨u, -, hud, huop⟩ := isUnitaryCircuitOn_pairLayerOp hN hr fun _ => hK W hWu
  -- The trees of the blocks.
  set T := regTreeGate dig enc (Kraus.block A s) k with hT
  obtain ⟨R, hRf, hRd, hRE⟩ := exists_rounds_blockLayerOp_regTreeOp (X := T) (hN := hN)
    (K := K) fun j p => hK _ (regTreeGate_mem_unitary dig enc (Kraus.block A s) k j p)
  set v₀ : Fin (M * q) → Fin d → ℂ := fun _ => Pi.single ⟨0, hd⟩ 1
  set φ₀ : Cfg d (M * q) → ℂ := fun x => ∏ i, v₀ i (x i) with hφ₀
  have hv₀ : φ₀ ≠ 0 := fun h => by
    have := congrFun h fun _ => ⟨0, hd⟩
    simp [φ₀, v₀] at this
  have h₀ : u.toCircuit.IsImplementationOn KrausGate.ev {φ₀} (pairLayerOp hN hr fun _ => W) := by
    rw [← huop]
    exact u.isImplementationOn _
  have hall := h₀.comp hRE fun v hv => by
    rw [Set.mem_singleton_iff] at hv
    subst hv
    exact isZeroOn_regCentralSites_pairLayerOp_mulVec hN hr _
  have hdepth : (u.toCircuit.comp R).depth ≤ (2 * K + 4 * s) * (k + 1) := by
    have hu : u.toCircuit.depth ≤ K := hud
    refine (Circuit.depth_comp _ _).trans ?_
    nlinarith
  have hprep := hall.isMeasurementConversion
    ((u.forall_isUnitary.mono fun _ hK ↦ Or.inl hK).comp _ hRf) hdepth hv₀ rfl
  have hψ : (fun x => approximatingMPVState A σ q M x) =
      ((blockLayerOp hN fun _ => regTreeOp T k (k + 1)) * pairLayerOp hN hr fun _ => W) *ᵥ
        φ₀ := by
    funext x
    rw [approximatingMPVState_eq_blockIsometryState A hBq hσ htr M hN]
    exact blockIsometryState_eq_mulVec hd hN hr dig.injective A (fixedPointPair σ)
      (fun _ l r τ => regTreeOp_apply_blockInputCfg A h2 dig.injective enc.injective l r τ) hW x
  rw [hψ]
  exact ⟨v₀, hprep⟩

/-! ### Error `ε` in depth `O(log log(N/ε))` -/

/-- **Error `ε` with measurements in depth `C (k + 1)` for `s 2^{k+1} ≥ a log(N/ε) + b`.**
For every normal tensor `A` there are a register length `s ≥ 1`, a constant `C`, and `a > 0`,
`b ≥ 1`, all depending only on `A`, with the following property. For `ε > 0` and every `k`
such that `s 2^{k+1}` divides `N ≥ 1` and `s 2^{k+1} ≥ a log(N/ε) + b`, some unit vector
`|ψ⟩` on `N` sites with `ε(ψ, φ_N) = 1 - |⟨ψ|φ_N⟩| ≤ ε` is prepared with measurement rounds in
depth at most `C (k + 1)`.

arXiv:2307.01696, paragraph "Tree-RG circuit with measurements", with Lemma 1'(i): the vector
`|ψ⟩` is the approximating state of eq. (10) with blocks of `q = s 2^{k+1}` sites for the tensor
in the gauge of eq. (5) (`MPSPreparation.exists_normalGaugeData`), with `s` a length at which its
blocked tensor is injective, and the slope is `a = ξ`
(`MPSPreparation.exists_approximationError_le_of_slope`). -/
theorem exists_isMeasurementConversion_approximationError_le {d D : ℕ} [NeZero D]
    (A : MPSTensor d D) (hA : Kraus.IsNormal A) :
    ∃ (s C : ℕ) (a b : ℝ), 1 ≤ s ∧ 0 < a ∧ 1 ≤ b ∧ ∀ ε : ℝ, 0 < ε →
      ∀ (N k : ℕ) [NeZero N], s * 2 ^ (k + 1) ∣ N →
        a * Real.log (N / ε) + b ≤ (s * 2 ^ (k + 1) : ℕ) →
          ∃ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 ∧
            (∃ v : Fin N → Fin d → ℂ, IsMeasurementConversion (Geometry.ring N) (C * (k + 1))
              (fun x ↦ ∏ i, v i (x i)) (fun x => ψ x)) ∧
            1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  obtain ⟨B, ζ, σ, t, L, hζ, hmpv, hNB, hLC, hσ, htr, hfix, ht0, ht1, hlam, hnorm, hinj⟩ :=
    exists_normalGaugeData hA
  have hξ : 0 < correlationLength (t : ℂ) :=
    correlationLength_pos (by rwa [hnorm]) (by rwa [hnorm])
  obtain ⟨b₀, hb₀, herr⟩ := exists_approximationError_le_of_slope hζ hmpv hNB hLC hσ htr hfix
    ht0 ht1 (fun μ hμ hne => (hlam μ hμ hne).trans_eq hnorm) (half_lt_self hξ)
  have hBs : Kraus.IsInjective (Kraus.block B (L + 1)) := hinj (L + 1) (by omega)
  have : NeZero d := ⟨fun hd => by
    have h := mul_self_le_pow_of_isInjective_block hBs
    rw [hd, zero_pow (by omega)] at h
    exact absurd h (Nat.not_le.2 (Nat.mul_pos (NeZero.pos D) (NeZero.pos D)))⟩
  obtain ⟨C, hC⟩ := exists_isMeasurementConversion_approximatingMPVState d (L + 1)
  refine ⟨L + 1, C, _, b₀ + 1, by omega, hξ, by linarith, fun ε hε N k _ hdvd hq => ?_⟩
  obtain ⟨M, hM⟩ := hdvd
  rw [mul_comm] at hM
  subst hM
  have : NeZero M := ⟨fun h => NeZero.ne (M * ((L + 1) * 2 ^ (k + 1))) (by rw [h, zero_mul])⟩
  have hBq : Kraus.IsInjective (Kraus.block B ((L + 1) * 2 ^ (k + 1))) :=
    isInjective_block_mul_two_pow hBs k
  refine ⟨approximatingMPVState B σ _ M, norm_approximatingMPVState B hBq hσ.posSemidef htr M,
    hC B hBs σ hσ.posSemidef htr k M, herr ε hε _ M (Nat.one_le_iff_ne_zero.2 (by positivity)) ?_⟩
  push_cast at hq ⊢
  linarith

/-- **Preparation with measurements in depth `O(log log(N/ε))`** (arXiv:2307.01696, paragraph
"Tree-RG circuit with measurements": "this gives a preparation algorithm for short-range
correlated MPS with depth `O(log log(N/ε))`"). In the setting of
`exists_isMeasurementConversion_approximationError_le`, if moreover
`s 2^{k+1} ≤ 2 (a log(N/ε) + b)`, then `k ≤ log₂(a log(N/ε) + b)`: the unit vector `|ψ⟩` with
error at most `ε` against `|φ_N⟩` is prepared with measurement rounds in depth at most
`C (k + 1) ≤ C (log₂(a log(N/ε) + b) + 1)`. -/
theorem exists_isMeasurementConversion_le_logb_log {d D : ℕ} [NeZero D]
    (A : MPSTensor d D) (hA : Kraus.IsNormal A) :
    ∃ (s C : ℕ) (a b : ℝ), 1 ≤ s ∧ 0 < a ∧ 1 ≤ b ∧ ∀ ε : ℝ, 0 < ε →
      ∀ (N k : ℕ) [NeZero N], s * 2 ^ (k + 1) ∣ N →
        a * Real.log (N / ε) + b ≤ (s * 2 ^ (k + 1) : ℕ) →
        ((s * 2 ^ (k + 1) : ℕ) : ℝ) ≤ 2 * (a * Real.log (N / ε) + b) →
          (k : ℝ) ≤ Real.logb 2 (a * Real.log (N / ε) + b) ∧
          ∃ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 ∧
            (∃ v : Fin N → Fin d → ℂ, IsMeasurementConversion (Geometry.ring N) (C * (k + 1))
              (fun x ↦ ∏ i, v i (x i)) (fun x => ψ x)) ∧
            1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  obtain ⟨s, C, a, b, hs, ha, hb, h⟩ :=
    exists_isMeasurementConversion_approximationError_le A hA
  refine ⟨s, C, a, b, hs, ha, hb, fun ε hε N k _ hdvd hq hq2 => ⟨?_, h ε hε N k hdvd hq⟩⟩
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h2k : (2 : ℝ) ^ k ≤ a * Real.log (N / ε) + b := by
    push_cast at hq2
    have : (2 : ℝ) ^ (k + 1) ≤ s * 2 ^ (k + 1) :=
      le_mul_of_one_le_left (by positivity) hs1
    rw [pow_succ] at this hq2
    linarith
  rw [Real.le_logb_iff_rpow_le one_lt_two ((pow_pos two_pos k).trans_le h2k), Real.rpow_natCast]
  exact h2k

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
  have hμ : 0 < Real.log (1 + Real.log 2) := Real.log_pos (by linarith)
  set c₀ := (C : ℝ) * ((1 + Real.logb 2 (a + b + 1)) / Real.log (1 + Real.log 2) +
    1 / Real.log 2)
  have hc₀ : 0 ≤ c₀ := by
    have : 0 ≤ Real.logb 2 (a + b + 1) := Real.logb_nonneg one_lt_two (by linarith)
    positivity
  refine ⟨c₀ + Ks / Real.log (1 + Real.log 2), fun ε hε hε1 N _ hN h0 => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : Real.log 2 ≤ Real.log (N / ε) :=
    Real.log_le_log two_pos (hN2.trans (le_div_self (by positivity) hε hε1))
  have hlog0 : 0 ≤ Real.log (N / ε) := hl2.le.trans hlog
  have hLX : Real.log (1 + Real.log 2) ≤ Real.log (Real.log (N / ε) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hLX0 : 0 ≤ Real.log (Real.log (N / ε) + 1) := hμ.le.trans hLX
  -- Each depth bound below is `c₀ log(log(N/ε) + 1)` or a bounded depth.
  have hc : ∀ T : ℕ, ((T : ℝ) ≤ c₀ * Real.log (Real.log (N / ε) + 1) ∨ T ≤ Ks) →
      (T : ℝ) ≤ (c₀ + Ks / Real.log (1 + Real.log 2)) * Real.log (Real.log (N / ε) + 1) := by
    intro T hT
    have h1 : 0 ≤ c₀ * Real.log (Real.log (N / ε) + 1) := by positivity
    have h2 : (Ks : ℝ) ≤ Ks / Real.log (1 + Real.log 2) * Real.log (Real.log (N / ε) + 1) := by
      calc (Ks : ℝ) = Ks / Real.log (1 + Real.log 2) * Real.log (1 + Real.log 2) := by
            field_simp
        _ ≤ _ := by gcongr
    have h3 : 0 ≤ Ks / Real.log (1 + Real.log 2) * Real.log (Real.log (N / ε) + 1) := by
      positivity
    rw [add_mul]
    rcases hT with h | h
    · linarith
    · have : (T : ℝ) ≤ Ks := by exact_mod_cast h
      linarith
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
      linarith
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
        (fun k => (hℓ2 k).trans (by nlinarith)), ?_⟩
    · refine natCast_mul_succ_le_mul_log ha0 hb0 hlog ?_
      have : (2 : ℝ) ^ h ≤ q := by
        have : 2 ^ h ≤ q := by
          calc 2 ^ h ≤ 2 ^ (h + 2) * s := by
                rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := h)]
            _ ≤ q := hh1
        exact_mod_cast this
      linarith
    · rw [← hphase]
      refine (herr (m + 1) ℓ hsum q hℓq hinjℓ).trans ?_
      -- `K M e^{-r q} ≤ ε` from `M ≤ N` and `r q ≥ log K + log(N/ε)`.
      have hMN : ((m + 1 : ℕ) : ℝ) ≤ N := by
        rw [← hm]; exact_mod_cast Nat.div_le_self N q
      have hN0 : (0 : ℝ) < N := by linarith
      have hrq : Real.log K + Real.log N - Real.log ε ≤ r * q := by
        have h1 : r * Q ≤ r * q := mul_le_mul_of_nonneg_left hQq hr0.le
        have h2 : r * Q = Real.log (N / ε) + max (Real.log K) 0 + r * (4 * s + 1) := by
          simp only [Q, b, a]; field_simp; ring
        rw [Real.log_div hN0.ne' hε.ne'] at h2
        have : 0 ≤ r * (4 * s + 1) := by positivity
        linarith [le_max_left (Real.log K) 0]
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
                  rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := h)]
              _ ≤ N := hh1
          exact_mod_cast this
        linarith
      · rw [← hid]
        exact hC B hinjs _ hω h (fun _ : Fin 1 => N) hN1 (fun _ => hh1)
          (fun _ => by nlinarith)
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
