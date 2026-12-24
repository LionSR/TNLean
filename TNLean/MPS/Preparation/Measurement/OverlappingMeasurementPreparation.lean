/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.BlockSum.RepeatedBlockSum
public import QICLean.Circuit.Model.AsymptoticPreparation
public import TNLean.MPS.Transfer.RenormalizationFixedPoint.BlockIsometryState
public import TNLean.MPS.Preparation.Measurement.SupportedBlockApproximation
import TNLean.MPS.Preparation.Circuit.AccuracyScale
import TNLean.MPS.Preparation.Circuit.GHZSeedCircuit
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPreparation
import TNLean.MPS.Preparation.BlockSum.BlockSumUnitary
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockStates
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Circuit.RemainderBlocks
import QICLean.Analysis.Norm.UnitNormalizationDistance
import QICLean.Analysis.Real.PowerExponential
import TNLean.MPS.CanonicalForm.FixedPointApproximation.PositivePartRate
import TNLean.MPS.Preparation.BlockSum.DiagonalPolar
import TNLean.MPS.Preparation.BlockSum.OrthogonalBlockSum
import TNLean.MPS.Preparation.BlockSum.OverlappingBlockOverlap

/-!
# Normal-sector expansions with measurements in logarithmic depth

arXiv:2307.01696, paragraph "Long-range MPS using measurements", prepares a translation-invariant
MPS that is not normal with measurements: "First create `|χ_{N/q}⟩`, which can be done in
constant depth with measurements ... Subsequently, apply in parallel the isometries
`W : |j⟩ ↦ |ω_j⟩`", and the isometries of the blocked tensor follow; "If instead measurements are
only used for the preparation of `|χ_{N/q}⟩`, the depth is `O(log(N/ε))`", for all
translation-invariant MPS, "short- or long-range correlated". This file proves this for the
canonical form `Aⁱ = ⊕ⱼ diag(μ_{j,1}, …, μ_{j,m_j}) ⊗ A_jⁱ` of eq. (S2), with blocks whose
`q`-site states may overlap, every multiplicity, every nonzero complex weight, and every chain
length `N ≥ 2`:

* for a tensor injective on a set `S` of bond pairs and pairs `ω_j` that are orthonormal and
  supported on `S`, the state `∑ⱼ αⱼ (⊗ₖ V_k) ⊗ₖ |ω_j⟩` is prepared with measurements and a
  circuit in depth `O(L)` for blocks of lengths at most `L`
  (`exists_isOneRoundConversion_blockIsometryState_of_isInjectiveOn`):
  the GHZ-type state of the labels with measurements, the isometry `W` on every pair window,
  and on every block one unitary implementing the isometric factor `V_k` on the pairs of `S`;
* on a chain of one block, the normalized target is such a state
  (`MPSPreparation.exists_blockIsometryState_eq_smul`);
* with the error bound for blocks of unequal lengths
  (`MPSTensor.exists_one_sub_norm_inner_sum_blockIsometryState_le`), a unit vector of error at
  most `ε` is prepared with measurements in depth `O(log(N/ε))` for every `N ≥ 2` at which the
  periodic state does not vanish
  (`MPSPreparation.exists_isOneRoundConversion_le_log_of_mpvState_ne_zero`),
  and for every `N ≥ N₀` at which the weights `βⱼ = ∑ₖ μ_{j,k}^N` are not all zero
  (`MPSPreparation.exists_isOneRoundConversion_le_log`).

The chain is cut as in the Supplemental Material, proof of Theorem 1: blocks "all of the same
size, `q_N`, except for the last one, which may be larger". The isometries are those of the
direct sum `⊕ⱼ A_j` with unit weights, whose blocked tensors are injective on the bond pairs of
the blocks for large block lengths (`MPSTensor.exists_isInjectiveOn_block_blockSum`).

**Local fix (isometry of the unweighted direct sum):** the state prepared is
`∑ⱼ αⱼ (⊗ₖ V_k) ⊗ₖ |ω_j⟩` with `αⱼ = βⱼ / (∑ₗ |βₗ|²)^{1/2}` and `V_k` the isometries of the direct
sum with unit weights, not the isometry of the blocked tensor of `A`, whose positive part does
not have the block form (S5) when the blocks overlap or repeat. Documented in
`docs/paper-gaps/mswc24_measurement_preparation_scope.tex`.

**Local fix (rate of the overlapping blocks):** the block length is chosen at the rate
`e^{-γ q/ξ}` with `ξ` bounding the correlation lengths of the blocks and of the mixed transfer
maps of distinct blocks, whose spectral radius is assumed below one. Documented in
`docs/paper-gaps/mswc24_block_form_mixed_overlap.tex`.

**Local fix (nonvanishing periodic state):** the source normalizes `|φ_N⟩`, which presupposes
`|φ_N(A)⟩ ≠ 0`; the first main theorem assumes it, and the second assumes `βⱼ` not all zero, for
`N ≥ N₀`. Documented in `docs/paper-gaps/mswc24_depth_upper_bound_nonzero_state.tex`.

**Scope restriction (depth of the GHZ-type state):** the GHZ-type state is prepared in depth
`O(q)` rather than in constant depth. Documented in
`docs/paper-gaps/mswc24_measurement_preparation_scope.tex`.

The preparation estimate also holds for any tensor whose positive-length vectors have
an expansion in the same normal family, with arbitrary length-dependent coefficients.
For an arbitrary tensor and every length `N ≥ 2`, on the original sites, see
`MPSPreparation.exists_isOneRoundConversion_le_log_arbitrary`.

## Main declarations

* `exists_isOneRoundConversion_le_log_of_mpv_eq_sum`
  — logarithmic preparation from an exact normal-sector expansion.
* `exists_isOneRoundConversion_blockIsometryState_of_isInjectiveOn`
  — the preparation of `∑ⱼ αⱼ (⊗ₖ V_k) ⊗ₖ |ω_j⟩` in depth `O(L)`.
* `MPSPreparation.exists_blockIsometryState_eq_smul` — a chain of one block.
* `MPSPreparation.exists_isOneRoundConversion_le_log_of_mpvState_ne_zero`,
  `MPSPreparation.exists_isOneRoundConversion_le_log` — error `ε` in
  depth `O(log(N/ε))`.

## References

* [MSWC23] D. Malz, G. Styliaris, Z.-Y. Wei, J. I. Cirac,
  *Preparation of matrix product states with log-depth quantum circuits*,
  arXiv:2307.01696, paragraph "Long-range MPS using measurements", eq. (19), and Supplemental
  Material, eqs. (S2)–(S7), Lemma 1'(ii) and the proof of Theorem 1.
* [PSC21] L. Piroli, G. Styliaris, J. I. Cirac,
  *Quantum circuits assisted by local operations and classical communication:
  transformations and phases of matter*,
  arXiv:2103.13367, paragraph "State transformations with QC and LOCC" and Example 1.

## Translation-invariant MPS are reached from product states by `QCcc`

Piroli, Styliaris and Cirac (arXiv:2103.13367, Theorem `MPS_classification`) state: "In 1D, all
translational invariant MPS with fixed bond dimension are in the same phase as the trivial
state", for the equivalence of sequences of states defined in the paragraph "Phases of matter":
`Ψ` and `Φ` are equivalent when `Ψ ↦ Φ` and `Φ ↦ Ψ`, where `Ψ ↦ Φ` asks for compositions of
channels of `QCcc` of polylogarithmic depth mapping `|ψ_M⟩` to states `σ_M` with
`‖σ_M - |φ_M⟩⟨φ_M|‖₁ → 0`. The proof in the Supplemental Material approximates the blocked MPS
by a renormalization fixed point, with error `O(N e^{-βq})`, and prepares the fixed point with
measurements in depth polynomial in the block length `q`.

This file proves the direction `trivial ↦ MPS`: the normalized periodic states of a
translation-invariant MPS are asymptotically prepared with measurements in depth `C log N`, with
trace-norm error tending to zero
(`MPSPreparation.isAsymptoticallyPreparedWithMeasurementsInDepth_normalizedMPVState`). It
follows from the preparation of a state of error `ε` in depth `c log(N/ε)`
(`MPSPreparation.exists_isOneRoundConversion_le_log_of_mpvState_ne_zero`)
at `ε = 1/N`.

**Scope restriction (one direction, canonical form):** only the direction `trivial ↦ MPS` of the
equivalence is proved; the converse direction `MPS ↦ trivial` needs channels of `QCcc` acting on
arbitrary input states, which the preparation statements here, conversions from product vectors
(`QuantumCircuit.IsOneRoundConversion`), do not include. The tensor is taken in the canonical form
`⊕ⱼ diag(μ_{j,k}) ⊗ A_j` with normal blocks in the gauge `∑ᵢ (A_jⁱ)† A_jⁱ = 1`,
`E_{A_j}(σ_j) = σ_j > 0`, and with the mixed transfer maps of distinct blocks of spectral radius
below one, and the periodic states are assumed nonzero for all large `N`, as a sequence of states
presupposes. Documented in `docs/paper-gaps/psc21_mps_classification_scope.tex`.

### Main results

* `MPSPreparation.isAsymptoticallyPreparedWithMeasurementsInDepth_normalizedMPVState` — the
  direction `trivial ↦ MPS` of arXiv:2103.13367, Theorem `MPS_classification`.

### References

* [PSC21] L. Piroli, G. Styliaris, J. I. Cirac,
  *Quantum circuits assisted by local operations and classical communication:
  transformations and phases of matter*, arXiv:2103.13367, paragraph "Phases of matter",
  Theorem `MPS_classification`, and Supplemental Material, "Proof of Theorem
  MPS_classification".
* [MSWC23] D. Malz, G. Styliaris, Z.-Y. Wei, J. I. Cirac,
  *Preparation of matrix product states with log-depth quantum circuits*, arXiv:2307.01696,
  paragraph "Long-range MPS using measurements".
-/

@[expose] public section

open MPTensor

section

open Matrix MPSTensor
open scoped BigOperators ComplexOrder InnerProductSpace
open QuantumCircuit

namespace MPSPreparation

variable {d : ℕ}

/-! ### Preparation of the state of a tensor injective on a set of bond pairs -/

section Preparation

variable [NeZero d]

/-- **The state of a tensor injective on a set of bond pairs, with measurements, for given
encodings.** Let the labels `j` be encoded injectively in `r₁ ≥ 2` sites by `dig₀`, and the bond
indices by `dig`. There is `C` such that for every tensor `A`, every set `S` of bond pairs, pairs
`ω_j` that are orthonormal and whose products vanish on the bond configurations leaving `S`, unit
amplitudes `α`, and every cutting of a ring into `M ≥ 1` blocks of lengths `3 r₁ ≤ ℓ_k ≤ L` at
which the blocked tensors are injective on `S`, the state `∑ⱼ αⱼ (⊗ₖ V_k) ⊗ₖ |ω_j⟩` is prepared
with measurements and a circuit in depth at most `C L`.

arXiv:2307.01696, paragraph "Long-range MPS using measurements": the GHZ-type state of the labels
with measurements, then the isometry `W : |j⟩ ↦ |ω_j⟩` on the pair windows, then on every block a
unitary implementing the isometric factor `V_k` on the pairs of `S` (arXiv:2307.01696,
eqs. (13)–(15), through `exists_isometric_chain_polarIsoMatrix_of_isInjectiveOn`). -/
private theorem exists_isOneRoundConversion_of_encoding_of_isInjectiveOn
    {D b : ℕ} {r₁ : ℕ} (hr₁ : 2 ≤ r₁) {dig : Fin D → Cfg d r₁} (hdig : Function.Injective dig)
    {dig₀ : Fin b → Cfg d r₁} (hdig₀ : Function.Injective dig₀) (hD : 0 < D) :
    ∃ C : ℕ, ∀ (A : MPSTensor d D) (S : Finset (Fin D × Fin D))
      (ω : Fin b → Fin D × Fin D → ℂ),
      (∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0) →
      ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
      ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N) (L : ℕ),
        (∀ j (c : Fin M → Fin D × Fin D), pairProductState (ω j) c ≠ 0 → ∀ k, c k ∈ S) →
        (∀ k, 3 * r₁ ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
        (∀ k, IsInjectiveOn (Kraus.block A (ℓ k)) (S : Set (Fin D × Fin D))) →
        ∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ∑ j, α j * blockIsometryState A (ω j) hN s) := by
  classical
  obtain ⟨CG, hCG⟩ := exists_isOneRoundConversion_windowGHZState (d := d) hr₁
  obtain ⟨C, hC⟩ := exists_isUnitaryCircuit_registerCfg_of_pairProductState_supported
    hr₁ hdig hdig₀ hD
  refine ⟨CG + C, fun A S ω hω α hα M _ ℓ N _ hN L hωS hℓ hL hinj => ?_⟩
  have hr : ∀ k, r₁ + r₁ ≤ ℓ k := fun k => by have := hℓ k; omega
  obtain ⟨U, T, hU, hT, hj⟩ := hC A S ω hω ℓ hN L hωS hℓ hL hinj
  set α' : Cfg d r₁ → ℂ := Function.extend dig₀ α 0
  have hα' : ∑ u, star (α' u) * α' u = 1 := by
    rw [sum_extend_zero hdig₀ α (fun _ a => star a * a) (by simp)]
    exact hα
  obtain ⟨v, hv⟩ := hCG ℓ hN hr L hℓ hL α' hα'
  refine ⟨CG * L, T, by rw [Nat.add_mul]; exact Nat.add_le_add_left hT _, v, ?_⟩
  have hU' : U *ᵥ windowGHZState hN hr α' =
      fun s => ∑ j, α j * blockIsometryState A (ω j) hN s :=
    mulVec_windowGHZState_of_registerCfg hdig₀ hj α
  have h := hv.mulVec hU
  rwa [zero_add, hU'] at h

/-- **The state of a tensor injective on a set of bond pairs, with measurements.** For `d ≥ 2`
and every bond dimension `D` and number of labels `b` there are `C` and `L₀` such that for every
tensor `A`, every set `S` of bond pairs, pairs `ω_j` that are orthonormal and whose products
vanish on the bond configurations leaving `S`, unit amplitudes `α`, and every cutting of a ring
into `M ≥ 1` blocks of lengths `L₀ ≤ ℓ_k ≤ L` at which the blocked tensors are injective on `S`,
the state `∑ⱼ αⱼ (⊗ₖ V_k) ⊗ₖ |ω_j⟩` is prepared with measurements and a circuit in depth at most
`C L`.

arXiv:2307.01696, paragraph "Long-range MPS using measurements". The labels and the bond indices
are encoded in `r₁ = b + D + 2` sites. -/
theorem exists_isOneRoundConversion_blockIsometryState_of_isInjectiveOn
    (hd : 2 ≤ d) (D b : ℕ) :
    ∃ C L₀ : ℕ, ∀ (A : MPSTensor d D) (S : Finset (Fin D × Fin D))
      (ω : Fin b → Fin D × Fin D → ℂ),
      (∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0) →
      ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
      ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N) (L : ℕ),
        (∀ j (c : Fin M → Fin D × Fin D), pairProductState (ω j) c ≠ 0 → ∀ k, c k ∈ S) →
        (∀ k, L₀ ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
        (∀ k, IsInjectiveOn (Kraus.block A (ℓ k)) (S : Set (Fin D × Fin D))) →
        ∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ∑ j, α j * blockIsometryState A (ω j) hN s) := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · -- No unit pair on the zero space; the hypotheses are contradictory.
    refine ⟨0, 0, fun A S ω hω α hα M _ ℓ N _ hN L _ _ _ _ => absurd hα ?_⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · have := hω ⟨0, hb⟩ ⟨0, hb⟩
      simp at this
  set r₁ := b + D + 2
  have hpow : r₁ < d ^ r₁ :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hd r₁)
  obtain ⟨dig⟩ : Nonempty (Fin D ↪ Cfg d r₁) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨dig₀⟩ : Nonempty (Fin b ↪ Cfg d r₁) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨C, hC⟩ :=
    exists_isOneRoundConversion_of_encoding_of_isInjectiveOn
      (D := D) (b := b) (r₁ := r₁) (by omega) dig.injective dig₀.injective hD
  exact ⟨C, 3 * r₁, fun A S ω hω α hα M _ ℓ N _ hN L hωS hℓ hL hinj =>
    hC A S ω hω α hα ℓ hN L hωS hℓ hL hinj⟩

end Preparation

/-! ### Error `ε` in depth `O(log(N/ε))` -/

/-- Rings of bounded length are prepared with one round of measurements in bounded depth. -/
theorem exists_isOneRoundConversion_of_norm_eq_one (hd : 0 < d) (L : ℕ) :
    ∃ K : ℕ, ∀ N, 2 ≤ N → N < L → ∀ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 →
      ∃ T₁ T₂, T₁ + T₂ ≤ K ∧ ∃ v : Fin N → Fin d → ℂ,
        IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s)) (fun s => ψ s) := by
  obtain ⟨K, hK⟩ := exists_isPreparedInDepth_of_norm_eq_one hd L
  refine ⟨K, fun N hN hNL ψ hψ => ?_⟩
  have : NeZero N := ⟨by omega⟩
  exact exists_isOneRoundConversion_of_isPreparedInDepth (hK N hN hNL.le ψ hψ)
    (coe_ne_zero_of_norm_eq_one hψ)

/-- One round of measurements for the labels and one unitary per block are circuits for block
states of linear rate. -/
theorem hasBlockStateCircuits_isOneRoundConversion (hd : 2 ≤ d) (b : ℕ) :
    HasBlockStateCircuits (d := d) (fun N T ψ => ∃ T₁ T₂, T₁ + T₂ ≤ T ∧
      ∃ v : Fin N → Fin d → ℂ, IsOneRoundConversion (Geometry.ring N) T₁ T₂
        (fun σ ↦ ∏ s, v s (σ s)) (fun s => ψ s)) (fun x => x) b := by
  intro D A S L hinj
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, L₁, hC⟩ := exists_isOneRoundConversion_blockIsometryState_of_isInjectiveOn hd D b
  obtain ⟨C', L₁', hC'⟩ := exists_isOneRoundConversion_blockIsometryState_of_isInjectiveOn hd D 1
  refine ⟨L + L₁ + L₁', fun q => 2 * (C + C') * q, by omega, exists_linear_cost_le _, ?_, ?_⟩
  all_goals
    intro M N _ _ ℓ hN q hq hℓq hℓ2 ω hω hωS α hα
    simp only [sum_smul_blockIsometryState_apply]
  · obtain ⟨T₁, T₂, hT, h⟩ := hC A S ω hω α hα ℓ hN (2 * q) hωS
      (fun k => by have := hℓq k; omega) hℓ2 fun k => hinj _ (by have := hℓq k; omega)
    exact ⟨T₁, T₂, hT.trans (by nlinarith only []), h⟩
  · obtain ⟨T₁, T₂, hT, h⟩ := hC' A S ω hω α hα ℓ hN (2 * q) hωS
      (fun k => by have := hℓq k; omega) hℓ2 fun k => hinj _ (by have := hℓq k; omega)
    exact ⟨T₁, T₂, hT.trans (by nlinarith only []), h⟩

/-- A positive-length MPV expansion in a fixed normal family suffices for logarithmic
measurement preparation. The coefficients can be arbitrary complex functions of length;
only the target vector must be nonzero. The proof uses the unweighted sum of the normal
blocks and is uniform over all sector amplitudes.
Source: arXiv:2307.01696, "Long-range MPS using measurements", eqs. (S2)--(S4). -/
theorem exists_isOneRoundConversion_le_log_of_mpv_eq_sum
    {D b : ℕ} (A : MPSTensor d D) {Dj : Fin b → ℕ}
    {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    (hmix : ∀ j j', j ≠ j' → ∀ μ', Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' →
      ‖μ'‖ < 1) (coeff : ℕ → Fin b → ℂ)
    (hexpand : ∀ (N : ℕ) [NeZero N] (s : Fin N → Fin d),
      mpv A s = ∑ j, coeff N j * mpv (Aj j) s) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      mpvState A N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * Real.log (N / ε) ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ψ s)) ∧
        1 - ‖⟪ψ, normalizedMPVState A N⟫_ℂ‖ ≤ ε := by
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · -- For `d ≤ 1` the target is prepared in depth `0`.
    refine ⟨0, fun ε hε _ N _ _ h0 => ⟨_, 0, norm_normalizedMPVState h0, by simp,
      exists_isOneRoundConversion_of_isPreparedInDepth
        (isPreparedInDepth_zero_of_le_one (by omega) _)
        (coe_ne_zero_of_norm_eq_one (norm_normalizedMPVState h0)),
      one_sub_norm_inner_self_le hε (norm_normalizedMPVState h0)⟩⟩
  obtain ⟨c, hc⟩ := exists_preparation_of_normal_sectors hN hA hσ htr hfix hmix
    (fun N => mpvState A N ≠ 0) (fun N => mpvState A N) coeff (fun _ h => h)
    (fun N _ _ x => by rw [mpvState_apply, hexpand N]) (Real.log_pos one_lt_two)
    (f := fun x => x) (monotone_id.monotoneOn _) (hasBlockStateCircuits_isOneRoundConversion hd2 b)
    (exists_isOneRoundConversion_of_norm_eq_one (by omega))
  exact ⟨c, fun ε hε hε1 N _ hN2 h0 => hc ε hε hε1 N hN2 h0⟩

/-- **Every translation-invariant MPS with measurements, in depth `O(log(N/ε))`.** Let
`Aⁱ = ⊕ⱼ diag(μ_{j,1}, …, μ_{j,m_j}) ⊗ A_jⁱ` (arXiv:2307.01696, Supplemental Material,
eq. (S2)) with nonzero complex weights, every block `A_j` normal in the gauge of eq. (5):
`∑ᵢ (A_jⁱ)† A_jⁱ = 1`, `E_{A_j}(σ_j) = σ_j`, `σ_j > 0`, `Tr σ_j = 1`, and let the mixed transfer
maps `E_{jj'}` of distinct blocks have all eigenvalues of modulus below one. There is `c`,
depending only on `A`, with the following property. For every `N ≥ 2` and `0 < ε ≤ 1` at which
the periodic state `|φ_N(A)⟩` does not vanish, some unit vector `|ψ⟩` with
`1 - |⟨ψ|φ_N⟩| ≤ ε` is prepared with measurements and a circuit in depth at most `c log(N/ε)`.

arXiv:2307.01696, paragraph "Long-range MPS using measurements": "If instead measurements are
only used for the preparation of `|χ_{N/q}⟩`, the depth is `O(log(N/ε))`", for MPS
"short- or long-range correlated". The `q`-site states of distinct blocks need not be
orthogonal, the multiplicities and the weights are arbitrary, and `N` need not be a multiple of
the block length: for `q = ⌈a log(N/ε) + b⌉ ≤ N` the chain is cut into blocks "all of the same
size, `q_N`, except for the last one, which may be larger" (Supplemental Material, proof of
Theorem 1), the state `∑ⱼ αⱼ (⊗ₖ V_k) ⊗ₖ |ω_j⟩` of the direct sum with unit weights has error at
most `ε` (`MPSTensor.exists_one_sub_norm_inner_sum_blockIsometryState_le`) and is prepared in
depth `O(q)`
(`exists_isOneRoundConversion_blockIsometryState_of_isInjectiveOn`);
for `N < q`, `|φ_N⟩` itself is prepared, as the state of one block
(`exists_blockIsometryState_eq_smul`) or, below a fixed length, in bounded depth. The periodic
state is assumed nonzero, as the normalization of the source presupposes. -/
theorem exists_isOneRoundConversion_le_log_of_mpvState_ne_zero
    {D b : ℕ} {m : Fin b → ℕ} {Dj : Fin b → ℕ} {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    {ι : (j : Fin b) → Fin (m j) → Fin (Dj j) → Fin D}
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' → ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (μ : CopyWeights b m) (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    (hmix : ∀ j j', j ≠ j' → ∀ μ', Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' →
      ‖μ'‖ < 1) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      mpvState (repeatedBlockSum Aj ι μ) N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * Real.log (N / ε) ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ψ s)) ∧
        1 - ‖⟪ψ, normalizedMPVState (repeatedBlockSum Aj ι μ) N⟫_ℂ‖ ≤ ε := by
  exact exists_isOneRoundConversion_le_log_of_mpv_eq_sum
    (repeatedBlockSum Aj ι μ) hN hA hσ htr hfix hmix (bntWeight μ)
    (fun N _ s => mpv_repeatedBlockSum hι hdisj μ (NeZero.ne N) s)

/-- **The periodic state does not vanish on long chains.** In the setting of
`exists_isOneRoundConversion_le_log_of_mpvState_ne_zero`, there is `N₀`
such that `|φ_N(A)⟩ ≠ 0` for every `N ≥ N₀` at which the weights `βⱼ = ∑ₖ μ_{j,k}^N` are not all
zero: the squared norm of `∑ⱼ βⱼ |φ_N(A_j)⟩` is `∑ⱼ |βⱼ|²` up to the relative error
`K e^{-γ N/ξ}` (`MPSTensor.exists_abs_sum_norm_sq_sum_mpv_sub_le`; arXiv:2307.01696,
Supplemental Material, proof of Lemma 1'(ii)). -/
theorem exists_mpvState_repeatedBlockSum_ne_zero
    {D b : ℕ} {m : Fin b → ℕ} {Dj : Fin b → ℕ} {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    {ι : (j : Fin b) → Fin (m j) → Fin (Dj j) → Fin D}
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' → ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (μ : CopyWeights b m) (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    (hmix : ∀ j j', j ≠ j' → ∀ μ', Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' →
      ‖μ'‖ < 1) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → bntWeight μ N ≠ 0 → mpvState (repeatedBlockSum Aj ι μ) N ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact ⟨0, fun N _ hβ => absurd (Subsingleton.elim _ _) hβ⟩
  have : NeZero b := ⟨hb.ne'⟩
  have hDj : ∀ j, NeZero (Dj j) := fun j => Matrix.neZero_of_trace_eq_one (htr j)
  obtain ⟨t, ht0, ht1, hlam, hmixle⟩ := exists_forall_eigenvalue_norm_le_of_mixed hN hA hDj hmix
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  obtain ⟨Kt, hKt, hT⟩ := exists_abs_sum_norm_sq_sum_mpv_sub_le hN hA hσ htr hfix
    (lam₂ := (t : ℂ)) (by rw [hnorm]; exact ht1) hlam hmixle (γ := 1 / 4) (by norm_num)
      (by norm_num)
  set x := Real.exp (-(1 / 4) / correlationLength (t : ℂ))
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have hx1 : x < 1 := by
    rw [Real.exp_lt_one_iff, neg_div_correlationLength, hnorm]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg ht0 ht1)
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (Kt + 1) by positivity) hx1
  refine ⟨N₀ + 1, fun N hN hβ h0 => ?_⟩
  set β := bntWeight μ N
  set bb : ℝ := ∑ l, ‖β l‖ ^ 2
  have hbb : 0 < bb := sum_norm_sq_pos_of_ne_zero hβ
  have hβle : ∀ j, ‖β j‖ ≤ Real.sqrt bb := fun j =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖β j‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j))
  have h := hT (Real.sqrt bb) β hβle N
  have hzero : ∑ s : Fin N → Fin d, ‖∑ j, β j * mpv (Aj j) s‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    have := congrArg (fun v : MPVSpace (Fin d) N => v s) h0
    simp only [mpvState_apply, mpv_repeatedBlockSum hι hdisj μ (by omega : N ≠ 0),
      PiLp.zero_apply] at this
    rw [this, norm_zero]
    norm_num
  rw [hzero, zero_sub, abs_neg, abs_of_pos hbb, Real.sq_sqrt hbb.le] at h
  have hxN : x ^ N ≤ x ^ N₀ := pow_le_pow_of_le_one hx0 hx1.le (by omega)
  have : Kt * x ^ N < 1 := by
    calc Kt * x ^ N ≤ Kt * x ^ N₀ := mul_le_mul_of_nonneg_left hxN hKt
      _ ≤ (Kt + 1) * x ^ N₀ :=
          mul_le_mul_of_nonneg_right (by linarith only []) (pow_nonneg hx0 N₀)
      _ < (Kt + 1) * (1 / (Kt + 1)) := by gcongr
      _ = 1 := by field_simp
  nlinarith only [hbb, h, this]

/-- **Every translation-invariant MPS with measurements, in depth `O(log(N/ε))`, long chains.**
In the setting of `exists_isOneRoundConversion_le_log_of_mpvState_ne_zero`
there are `c` and `N₀`, depending only on `A`, such that for every `N ≥ N₀` at which the weights
`βⱼ = ∑ₖ μ_{j,k}^N` of eq. (S4) are not all zero and every `0 < ε ≤ 1`, some unit vector `|ψ⟩`
with `1 - |⟨ψ|φ_N⟩| ≤ ε` is prepared with measurements and a circuit in depth at most
`c log(N/ε)`.

arXiv:2307.01696, paragraph "Long-range MPS using measurements"; the nonvanishing condition on
the weights `βⱼ` holds for blocks whose states may overlap and for every chain length, and
implies `|φ_N(A)⟩ ≠ 0` for `N ≥ N₀` (`exists_mpvState_repeatedBlockSum_ne_zero`). -/
theorem exists_isOneRoundConversion_le_log
    {D b : ℕ} {m : Fin b → ℕ} {Dj : Fin b → ℕ} {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    {ι : (j : Fin b) → Fin (m j) → Fin (Dj j) → Fin D}
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' → ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (μ : CopyWeights b m) (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    (hmix : ∀ j j', j ≠ j' → ∀ μ', Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' →
      ‖μ'‖ < 1) :
    ∃ (c : ℝ) (N₀ : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      bntWeight μ N ≠ 0 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧ (T : ℝ) ≤ c * Real.log (N / ε) ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ψ s)) ∧
        1 - ‖⟪ψ, normalizedMPVState (repeatedBlockSum Aj ι μ) N⟫_ℂ‖ ≤ ε := by
  obtain ⟨c, hc⟩ := exists_isOneRoundConversion_le_log_of_mpvState_ne_zero
    hι hdisj μ hN hA hσ htr hfix hmix
  obtain ⟨N₀, hN₀⟩ := exists_mpvState_repeatedBlockSum_ne_zero hι hdisj μ hN hA hσ htr hfix hmix
  exact ⟨c, max N₀ 2, fun ε hε hε1 N _ hN hβ =>
    hc ε hε hε1 N (le_of_max_le_right hN) (hN₀ N (le_of_max_le_left hN) hβ)⟩

end MPSPreparation

end

section

open Filter Topology MPSTensor QuantumCircuit
open scoped InnerProductSpace ComplexOrder

namespace MPSPreparation

variable {d : ℕ}

/-- **Translation-invariant MPS are reached from product states with measurements in
logarithmic depth** (arXiv:2103.13367, Theorem `MPS_classification`, the direction
`trivial ↦ MPS`). Let `Aⁱ = ⊕ⱼ diag(μ_{j,1}, …, μ_{j,m_j}) ⊗ A_jⁱ` with every block `A_j` normal
in the gauge `∑ᵢ (A_jⁱ)† A_jⁱ = 1`, `E_{A_j}(σ_j) = σ_j`, `σ_j > 0`, `Tr σ_j = 1`, and with the
mixed transfer maps of distinct blocks of spectral radius below one. If the periodic states
`|φ_N(A)⟩` are nonzero for all large `N`, there is `C` such that the normalized periodic states
are asymptotically prepared with measurements in depth `C log N`: unit vectors `|ψ_N⟩`, prepared
with measurements and a circuit in depth at most `C log N`, satisfy
`‖|ψ_N⟩⟨ψ_N| - |φ_N⟩⟨φ_N|‖₁ → 0`.

The depth `C log N` is polylogarithmic in `N`, as the paragraph "Phases of matter" of
arXiv:2103.13367 requires of `f(M)`. The proof takes the error `ε = 1/N` in
`exists_isOneRoundConversion_le_log_of_mpvState_ne_zero`, whose depth
is then `c log(N²) = 2c log N`. The hypotheses beyond the source are those of the module's
scope restriction. -/
theorem isAsymptoticallyPreparedWithMeasurementsInDepth_normalizedMPVState
    {D b : ℕ} {m : Fin b → ℕ} {Dj : Fin b → ℕ} {Aj : (j : Fin b) → MPSTensor d (Dj j)}
    {ι : (j : Fin b) → Fin (m j) → Fin (Dj j) → Fin D}
    (hι : ∀ j k, Function.Injective (ι j k))
    (hdisj : ∀ p p' : (j : Fin b) × Fin (m j), p ≠ p' → ∀ a a', ι p.1 p.2 a ≠ ι p'.1 p'.2 a')
    (μ : CopyWeights b m) (hN : ∀ j, Kraus.IsNormal (Aj j)) (hA : ∀ j, IsLeftCanonical (Aj j))
    {σ : (j : Fin b) → Matrix (Fin (Dj j)) (Fin (Dj j)) ℂ} (hσ : ∀ j, (σ j).PosDef)
    (htr : ∀ j, (σ j).trace = 1) (hfix : ∀ j, Kraus.mapLM (Aj j) (σ j) = σ j)
    (hmix : ∀ j j', j ≠ j' → ∀ μ', Module.End.HasEigenvalue (Kraus.mixedMapLM (Aj j) (Aj j')) μ' →
      ‖μ'‖ < 1)
    (h0 : ∀ᶠ N in atTop, mpvState (repeatedBlockSum Aj ι μ) N ≠ 0) :
    ∃ C : ℝ, IsAsymptoticallyPreparedWithMeasurementsInDepth (fun N => C * Real.log N)
      (fun N => normalizedMPVState (repeatedBlockSum Aj ι μ) N) := by
  obtain ⟨c, hc⟩ := exists_isOneRoundConversion_le_log_of_mpvState_ne_zero
    hι hdisj μ hN hA hσ htr hfix hmix
  refine ⟨2 * c, isAsymptoticallyPreparedWithMeasurementsInDepth_of_one_sub_norm_inner_le
    (ε := fun N => 1 / (N : ℝ)) tendsto_one_div_atTop_nhds_zero_nat
    (h0.mono fun N hN => norm_normalizedMPVState hN) ?_⟩
  filter_upwards [h0, eventually_ge_atTop 2] with N hN0 hN2
  intro _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε1 : 1 / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨ψ, T, hψ1, hT, hprep, herr⟩ := hc (1 / (N : ℝ)) (by positivity) hε1 N hN2 hN0
  refine ⟨ψ, hψ1, ⟨T, ?_, hprep⟩, herr⟩
  have hlog : Real.log (N / (1 / (N : ℝ))) = 2 * Real.log N := by
    have hsq : (N : ℝ) / (1 / (N : ℝ)) = (N : ℝ) ^ 2 := by field_simp
    rw [hsq, Real.log_pow]
    norm_num
  rw [hlog] at hT
  linarith only [hT]

end MPSPreparation

end
