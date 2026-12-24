/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.BlockSum.RepeatedBlockSum
public import QICLean.Circuit.Model.AsymptoticPreparation
public import TNLean.MPS.Transfer.RenormalizationFixedPoint.BlockIsometryState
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
      (∀ j {M : ℕ} (c : Fin M → Fin D × Fin D), pairProductState (ω j) c ≠ 0 → ∀ k, c k ∈ S) →
      ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
      ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N) (L : ℕ),
        (∀ k, 3 * r₁ ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
        (∀ k, IsInjectiveOn (Kraus.block A (ℓ k)) (S : Set (Fin D × Fin D))) →
        ∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ∑ j, α j * blockIsometryState A (ω j) hN s) := by
  classical
  obtain ⟨CG, hCG⟩ := exists_isOneRoundConversion_windowGHZState (d := d) hr₁
  obtain ⟨C, hC⟩ := exists_isUnitaryCircuit_registerCfg_of_isInjectiveOn
    hr₁ hdig hdig₀ hD
  refine ⟨CG + C, fun A S ω hω hωS α hα M _ ℓ N _ hN L hℓ hL hinj => ?_⟩
  have hr : ∀ k, r₁ + r₁ ≤ ℓ k := fun k => by have := hℓ k; omega
  obtain ⟨U, T, hU, hT, hj⟩ := hC A S ω hω hωS ℓ hN L hℓ hL hinj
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
      (∀ j {M : ℕ} (c : Fin M → Fin D × Fin D), pairProductState (ω j) c ≠ 0 → ∀ k, c k ∈ S) →
      ∀ α : Fin b → ℂ, ∑ j, star (α j) * α j = 1 →
      ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N] (hN : ∑ k, ℓ k = N) (L : ℕ),
        (∀ k, L₀ ≤ ℓ k) → (∀ k, ℓ k ≤ L) →
        (∀ k, IsInjectiveOn (Kraus.block A (ℓ k)) (S : Set (Fin D × Fin D))) →
        ∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ∑ j, α j * blockIsometryState A (ω j) hN s) := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · -- No unit pair on the zero space; the hypotheses are contradictory.
    refine ⟨0, 0, fun A S ω hω _ α hα M _ ℓ N _ hN L _ _ _ => absurd hα ?_⟩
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
  exact ⟨C, 3 * r₁, fun A S ω hω hωS α hα M _ ℓ N _ hN L hℓ hL hinj =>
    hC A S ω hω hωS α hα ℓ hN L hℓ hL hinj⟩

end Preparation

/-! ### A chain of one block -/

/-- The isometries on the blocks act linearly on the vector of bond pairs. -/
private theorem blockIsoVector_sum_smul {D M N : ℕ} {ℓ : Fin M → ℕ} {κ : Type*}
    [Fintype κ]
    (B : ∀ k, MPTensor (Fin (ℓ k) → Fin d) (Fin D)) (hN : ∑ k, ℓ k = N) (c : κ → ℂ)
    (x : κ → MPVSpace (Fin (D * D)) M) :
    blockIsoVector B hN (∑ i, c i • x i) = ∑ i, c i • blockIsoVector B hN (x i) := by
  ext s
  simp only [blockIsoVector_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => by ring

/-- **A chain of one block.** Let the blocked direct sum with unit weights, cut into one block of
`N` sites, be injective on the bond pairs of the blocks, and let `|φ⟩ = ∑ⱼ βⱼ |φ_N(A_j)⟩ ≠ 0`.
Then `|φ⟩/‖φ‖ = V ⊗ |ω⟩` for a unit pair `ω` whose product vanishes on the bond configurations
leaving the pairs of the blocks: `|φ_N(A_j)⟩` is `V` applied to the trace of the tensor
`P K_j K_jᴴ` (`MPSTensor.mpvState_eq_blockIsoVector`), which vanishes outside these pairs. -/
theorem exists_blockIsometryState_eq_smul {D b : ℕ} {Dj : Fin b → ℕ}
    {Aj : (j : Fin b) → MPSTensor d (Dj j)} {ι : (j : Fin b) → Fin (Dj j) → Fin D}
    (hι : ∀ j, Function.Injective (ι j)) (hdisj : ∀ j j', j ≠ j' → ∀ a a', ι j a ≠ ι j' a')
    {N : ℕ} [NeZero N] (hN1 : ∑ _ : Fin 1, N = N)
    (hinj : IsInjectiveOn (Kraus.block (blockSum Aj ι fun _ => 1) N)
      (blockPairs ι : Set (Fin D × Fin D)))
    (β : Fin b → ℂ) (φ : MPVSpace (Fin d) N) (hφ : ∀ s, φ s = ∑ j, β j * mpv (Aj j) s)
    (hφ0 : φ ≠ 0) :
    ∃ ω : Fin D × Fin D → ℂ, ∑ p, star (ω p) * ω p = 1 ∧
      (∀ c : Fin 1 → Fin D × Fin D, pairFamilyState (fun _ => ω) c ≠ 0 →
        ∀ k, c k ∈ blockPairs ι) ∧
      blockIsometryState (blockSum Aj ι fun _ => 1) ω hN1 = ((‖φ‖ : ℂ)⁻¹) • φ := by
  classical
  set B := Kraus.block (blockSum Aj ι fun _ => 1) N
  have hN0 : N ≠ 0 := NeZero.ne N
  set y : Fin b → MPVSpace (Fin (D * D)) 1 := fun j =>
    (EuclideanSpace.equiv (ι := Cfg (D * D) 1) (𝕜 := ℂ)).symm fun τ =>
      mpvFamily (n := fun _ => Fin (D * D)) (fun _ => blockPosTensor ι B j) τ
  set Y : MPVSpace (Fin (D * D)) 1 := ∑ j, β j • y j
  have hφY : φ = blockIsoVector (fun _ : Fin 1 => B) hN1 Y := by
    rw [blockIsoVector_sum_smul]
    ext s
    have h := fun j => congrArg (fun v : MPVSpace (Fin d) N => v s)
      (mpvState_eq_blockIsoVector (Aj := Aj) hι hdisj j hN1 hN0 fun _ => hN0)
    simp only [mpvState_apply] at h
    rw [hφ]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h j]
  -- `Y` vanishes outside the pairs of the blocks.
  have hYS : ∀ τ : Cfg (D * D) 1, virtualPairEquiv D (τ 0) ∉ blockPairs ι → Y τ = 0 := by
    intro τ hτ
    have hP := polarPosTensor_eq_zero hinj (x := τ 0) hτ
    have hX : ∀ j, blockPosTensor ι B j (τ 0) = 0 := fun j => by
      ext a c
      have hrow : ∀ r : Fin D × Fin D,
          Matrix.polarPos (physicalMatrix B) (virtualPairEquiv D (τ 0)) r = 0 := fun r => by
        have := congrFun (congrFun hP r.1) r.2
        simpa [polarPosTensor, ofPhysicalMatrix] using this
      change (Matrix.polarPos (physicalMatrix B) *
        (pairEmbedding (ι j) * (pairEmbedding (ι j))ᴴ)) (virtualPairEquiv D (τ 0)) (a, c) = 0
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun r _ => by rw [hrow r, zero_mul]
    simp only [Y, y, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [EuclideanSpace.equiv, mpvFamily, List.ofFn_succ, Fin.isValue, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, PiLp.continuousLinearEquiv_symm_apply,
      PiLp.toLp_apply, hX j, trace_zero, mul_zero]
  have hnorm : ‖φ‖ = ‖Y‖ := by
    rw [hφY]
    exact norm_blockIsoVector_of_isInjectiveOn hN1 (S := fun _ => (blockPairs ι : Set _))
      (fun _ => hinj) Y fun τ ⟨k, hk⟩ => hYS τ (by rwa [Subsingleton.elim k 0] at hk)
  have hY0 : ‖Y‖ ≠ 0 := by rw [← hnorm]; exact norm_ne_zero_iff.2 hφ0
  set e : Fin D × Fin D ≃ Cfg (D * D) 1 :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (Equiv.funUnique (Fin 1) _).symm)
  have he : ∀ p, e p = fun _ => finProdFinEquiv (p.2, p.1) := fun p => rfl
  refine ⟨fun p => ((‖Y‖ : ℂ)⁻¹) * Y (e p), ?_, ?_, ?_⟩
  · have hY2 : ∑ τ, star (Y τ) * Y τ = ((‖Y‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, ofReal_sum_norm_sq]
    have hsum : ∑ p, star (Y (e p)) * Y (e p) = ∑ τ, star (Y τ) * Y τ :=
      e.sum_comp fun τ => star (Y τ) * Y τ
    calc ∑ p, star (((‖Y‖ : ℂ)⁻¹) * Y (e p)) * (((‖Y‖ : ℂ)⁻¹) * Y (e p))
        = ((‖Y‖ : ℂ)⁻¹) ^ 2 * ∑ p, star (Y (e p)) * Y (e p) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
          ring
      _ = 1 := by
          rw [hsum, hY2]
          push_cast
          field_simp
  · intro c hc k
    rw [Subsingleton.elim k 0]
    by_contra hk
    apply hc
    simp only [pairFamilyState, Fin.prod_univ_one]
    have h1 : finRotate 1 0 = 0 := Subsingleton.elim _ _
    rw [h1, hYS, mul_zero]
    simpa [e, virtualPairEquiv] using hk
  · have hpair : pairFamilyVector (fun _ => fun p => ((‖Y‖ : ℂ)⁻¹) * Y (e p)) =
        ((‖Y‖ : ℂ)⁻¹) • Y := by
      ext τ
      rw [pairFamilyVector_apply, PiLp.smul_apply, smul_eq_mul]
      simp only [pairFamilyState, Fin.prod_univ_one]
      have h1 : finRotate 1 0 = 0 := Subsingleton.elim _ _
      have hτ : e ((finProdFinEquiv.symm (τ 0)).2, (finProdFinEquiv.symm (τ 0)).1) = τ := by
        funext k
        rw [Subsingleton.elim k 0, he]
        simp only [Prod.mk.eta, Equiv.apply_symm_apply]
      rw [h1, hτ]
    rw [blockIsometryState_eq_blockIsoVector, hpair, blockIsoVector_smul, ← hφY, hnorm]

/-! ### Error `ε` in depth `O(log(N/ε))` -/

lemma one_sub_norm_inner_self_le {N : ℕ} {v : MPVSpace (Fin d) N} {ε : ℝ}
    (hε : 0 < ε) (hv : ‖v‖ = 1) : 1 - ‖⟪v, v⟫_ℂ‖ ≤ ε := by
  rw [inner_self_eq_norm_sq_to_K, hv]
  norm_num [hε.le]

private lemma exists_isOneRoundConversion_of_isPreparedInDepth_norm_eq_one {N T : ℕ}
    {v : MPVSpace (Fin d) N} (hv : ‖v‖ = 1)
    (hprep : IsPreparedInDepth (Geometry.ring N) T fun s => v s) :
    ∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ w : Fin N → Fin d → ℂ,
      IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, w s (σ s)) (fun s => v s) :=
  exists_isOneRoundConversion_of_isPreparedInDepth hprep fun h => by
    have h0 : v = 0 := by ext s; exact congrFun h s
    rw [h0, norm_zero] at hv
    exact zero_ne_one hv

private lemma le_sum_three_mul_of_or {a b c x t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (h : t ≤ a * x ∨ t ≤ b * x ∨ t ≤ c * x) : t ≤ (a + b + c) * x := by
  rw [add_mul, add_mul]
  have h1 : 0 ≤ a * x := mul_nonneg ha hx
  have h2 : 0 ≤ b * x := mul_nonneg hb hx
  have h3 : 0 ≤ c * x := mul_nonneg hc hx
  rcases h with h | h | h <;> linarith only [h2, h3, h, h1]

/-- `K m e^{-r q} ≤ ε` for `m ≤ N` once the block length `q` is at least
`log(N/ε) / r + max(log K, 0) / r + s`. -/
private lemma mul_mul_exp_neg_le_of_block_length {K N ε r s q m : ℝ} (hK : 0 < K) (hN : 0 < N)
    (hε : 0 < ε) (hr : 0 < r) (hs : 0 ≤ s) (hm : m ≤ N)
    (hq : 1 / r * Real.log (N / ε) + (max (Real.log K) 0 / r + s) ≤ q) :
    K * (m * Real.exp (-(r * q))) ≤ ε := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le)
    hK.le).trans (mul_mul_exp_neg_le_of_log_le hK hN hε ?_)
  have h1 := mul_le_mul_of_nonneg_left hq hr.le
  have h2 : r * (1 / r * Real.log (N / ε) + (max (Real.log K) 0 / r + s)) =
      Real.log (N / ε) + max (Real.log K) 0 + r * s := by field_simp; ring
  rw [Real.log_div hN.ne' hε.ne'] at h2 h1
  linarith only [h1, h2, mul_nonneg hr.le hs, le_max_left (Real.log K) 0]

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
  classical
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · -- For `d ≤ 1` the target is prepared in depth `0`.
    refine ⟨0, fun ε hε _ N _ _ h0 => ⟨_, 0, norm_normalizedMPVState h0, by simp,
      exists_isOneRoundConversion_of_isPreparedInDepth_norm_eq_one (norm_normalizedMPVState h0)
        (isPreparedInDepth_zero_of_le_one (by omega) _),
      one_sub_norm_inner_self_le hε (norm_normalizedMPVState h0)⟩⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · -- Without blocks the periodic state vanishes.
    refine ⟨0, fun ε _ _ N _ _ h0 => absurd ?_ h0⟩
    ext s
    rw [mpvState_apply, hexpand N]
    simp
  have : NeZero b := ⟨hb.ne'⟩
  have hd : 0 < d := by omega
  have hDj : ∀ j, NeZero (Dj j) := fun j => Matrix.neZero_of_trace_eq_one (htr j)
  -- The direct sum of the blocks with unit weights, on the bond dimension `D' = ∑ⱼ Dⱼ`.
  set D' := ∑ j, Dj j
  set ι' : (j : Fin b) → Fin (Dj j) → Fin D' := flatCoord Dj
  have hι' : ∀ j, Function.Injective (ι' j) := fun j => flatCoord_injective j
  have hdisj' : ∀ j j', j ≠ j' → ∀ a a', ι' j a ≠ ι' j' a' := fun j j' h a a' =>
    flatCoord_ne h a a'
  set AJ := MPSTensor.blockSum Aj ι' fun _ => 1
  set ω : Fin b → Fin D' × Fin D' → ℂ := fun j => embedPair (ι' j) (fixedPointPair (σ j))
  have hω : ∀ j j', ∑ p, star (ω j p) * ω j' p = if j = j' then 1 else 0 := fun j j' => by
    split_ifs with h
    · subst h
      rw [inner_embedPair_self (hι' j), fixedPointPair_norm_sq (hσ j).posSemidef, htr j]
    · exact inner_embedPair_eq_zero_of_disjoint (hdisj' j j' h) _ _
  have hωS : ∀ j {M : ℕ} (c : Fin M → Fin D' × Fin D'), pairProductState (ω j) c ≠ 0 →
      ∀ k, c k ∈ blockPairs ι' := fun j M c hc k =>
    mem_blockPairs_of_pairProductState_embedPair_ne_zero j _ hc k
  -- A common rate.
  obtain ⟨t, ht0, ht1, hlam, hmixle⟩ :=
    exists_forall_eigenvalue_norm_le_of_mixed hN hA hDj hmix
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  -- The constants.
  obtain ⟨L₀, hL₀⟩ := exists_isInjectiveOn_block_blockSum hι' hdisj' hN hA hσ htr hfix
    (lam₂ := (t : ℂ)) (by rw [hnorm]; exact ht1) hlam hmixle
  obtain ⟨K, hK, herr⟩ := exists_one_sub_norm_inner_sum_blockIsometryState_le hι' hdisj' hN hA hσ
    htr hfix hlam hmixle (γ := 1 / 4) (by norm_num) (by norm_num)
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨Cp, Lp, hCp⟩ :=
    exists_isOneRoundConversion_blockIsometryState_of_isInjectiveOn
      hd2 D' b
  obtain ⟨Ce, hCe⟩ := exists_isPreparedInDepth_chainBlockIsometryState_of_isInjectiveOn d D'
  set Lmin := L₀ + Lp + 3 * D' + 1
  obtain ⟨Ks, hKs⟩ := exists_isPreparedInDepth_of_norm_eq_one hd Lmin
  set r := -(1 / 4 * Real.log t) with hr
  have hr0 : 0 < r := by
    have := Real.log_neg ht0 ht1
    rw [hr]; linarith only [this]
  have hexp : ∀ q : ℕ, Real.exp (-(1 / 4) * q / correlationLength (t : ℂ)) =
      Real.exp (-(r * q)) := fun q => by
    congr 1
    rw [mul_div_right_comm, neg_div_correlationLength, hnorm, hr]
    ring
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set a := 1 / r
  set bq : ℝ := max (Real.log K) 0 / r + Lmin
  have ha0 : 0 < a := by positivity
  have hmax : 0 ≤ max (Real.log K) 0 / r := by positivity
  have hb1 : 1 ≤ bq := by
    have : (1 : ℝ) ≤ Lmin := by exact_mod_cast (show 1 ≤ Lmin by omega)
    linarith only [hmax, this]
  set c₀ := a + bq / Real.log 2
  have hc₀ : 0 ≤ c₀ := by positivity
  refine ⟨4 * Cp * c₀ + Ce * c₀ + Ks / Real.log 2, fun ε hε hε1 N _ hN2 h0 => ?_⟩
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlog : Real.log 2 ≤ Real.log (N / ε) :=
    Real.log_le_log two_pos (hN2'.trans (le_div_self (by positivity) hε hε1))
  have hlog0 : 0 ≤ Real.log (N / ε) := hl2.le.trans hlog
  set Q := a * Real.log (N / ε) + bq
  have hQ1 : 1 ≤ Q := by
    have : 0 ≤ a * Real.log (N / ε) := by positivity
    linarith only [hb1, this]
  have hQc : Q ≤ c₀ * Real.log (N / ε) := by
    have hbl : bq ≤ bq / Real.log 2 * Real.log (N / ε) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hb1)
    simp only [c₀, add_mul]
    linarith only [hbl]
  have hc : ∀ T : ℕ, ((T : ℝ) ≤ 4 * Cp * c₀ * Real.log (N / ε) ∨
      (T : ℝ) ≤ Ce * c₀ * Real.log (N / ε) ∨ (T : ℝ) ≤ Ks / Real.log 2 * Real.log (N / ε)) →
      (T : ℝ) ≤ (4 * Cp * c₀ + Ce * c₀ + Ks / Real.log 2) * Real.log (N / ε) := fun _ =>
    le_sum_three_mul_of_or (by positivity) (by positivity) (by positivity) hlog0
  -- The target as a combination of the states of the blocks.
  set β := coeff N
  have hφ : ∀ s, mpvState A N s = ∑ j, β j * mpv (Aj j) s := fun s => by
    rw [mpvState_apply, hexpand N]
  have hnormφ : normalizedMPVState A N =
      ((‖mpvState A N‖ : ℂ)⁻¹) • mpvState A N :=
    rfl
  set q := ⌈Q⌉₊
  have hQq : Q ≤ q := Nat.le_ceil Q
  have hqQ : (q : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by linarith only [hQ1])
  have hq0 : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by linarith only [hQ1, hQq])
  have hLq : Lmin ≤ q := by
    have : (Lmin : ℝ) ≤ q := by
      have : 0 ≤ a * Real.log (N / ε) + max (Real.log K) 0 / r := by positivity
      linarith only [hQq, this]
    exact_mod_cast this
  have hqr : 1 / r * Real.log (N / ε) + (max (Real.log K) 0 / r + Lmin) ≤ (q : ℝ) := hQq
  have hNQ' : ¬q ≤ N → (N : ℝ) < Q := fun h => Nat.lt_ceil.mp (not_le.mp h)
  clear_value q Q c₀ bq a
  by_cases hqN : q ≤ N
  · -- Long chains: `M - 1` blocks of length `q` and one of length `q' = q + N % q < 2q`.
    obtain ⟨m', ℓ, hm, hsum, hℓq, hℓ2⟩ := exists_remainderBlocks hq0 hqN
    have hinjℓ : ∀ k, IsInjectiveOn (Kraus.block AJ (ℓ k))
        (blockPairs ι' : Set (Fin D' × Fin D')) := fun k => hL₀ _ (by have := hℓq k; omega)
    have hβ : β ≠ 0 := by
      intro hβ0
      apply h0
      ext s
      rw [hφ s, PiLp.zero_apply]
      simp [hβ0]
    set α := ghzAmplitude β
    have hα : ∑ j, star (α j) * α j = 1 := ghzAmplitude_norm_sq hβ
    set ψ := ∑ j, α j • blockIsometryState AJ (ω j) hsum
    have hψ : (fun s => ψ s) = fun s => ∑ j, α j * blockIsometryState AJ (ω j) hsum s := by
      funext s
      simp only [ψ, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    refine ⟨ψ, Cp * (2 * q), norm_sum_smul_blockIsometryState hι' hdisj'
      (fun j => (hσ j).posSemidef) htr hα hsum hinjℓ, hc _ (Or.inl ?_), ?_, ?_⟩
    · push_cast
      have : (0 : ℝ) ≤ Cp := Nat.cast_nonneg _
      nlinarith only [hQ1, hQc, hqQ]
    · rw [hψ]
      exact hCp AJ (blockPairs ι') ω hω hωS α hα ℓ hsum (2 * q)
        (fun k => by have := hℓq k; omega) hℓ2 hinjℓ
    · rw [hnormφ]
      refine (herr β hβ (m' + 1) ℓ hsum q hℓq hinjℓ _ hφ).trans ?_
      rw [hexp]
      -- `K M e^{-r q} ≤ ε` from `M ≤ N` and `r q ≥ log K + log(N/ε)`.
      have hMN : ((m' + 1 : ℕ) : ℝ) ≤ N := by
        rw [← hm]; exact_mod_cast Nat.div_le_self N q
      exact mul_mul_exp_neg_le_of_block_length hK (by linarith only [hN2']) hε hr0
        (Nat.cast_nonneg _) hMN hqr
  · -- Short chains: `N < a log(N/ε) + b`, and `|φ_N⟩` is prepared exactly.
    have hNQ : (N : ℝ) < Q := hNQ' hqN
    have hψ1 := norm_normalizedMPVState h0
    by_cases hNL : Lmin ≤ N
    · have hN1 : ∑ _ : Fin 1, N = N := by simp
      have hinjN : IsInjectiveOn (Kraus.block AJ N) (blockPairs ι' : Set (Fin D' × Fin D')) :=
        hL₀ N (by omega)
      obtain ⟨ω₁, hω₁, hω₁S, heq⟩ := exists_blockIsometryState_eq_smul hι' hdisj' hN1 hinjN β _
        hφ h0
      have hprep : IsPreparedInDepth (Geometry.ring N) (Ce * N) fun s =>
          normalizedMPVState A N s := by
        rw [hnormφ, ← heq, blockIsometryState_eq_chainBlockIsometryState]
        exact hCe (fun _ : Fin 1 => N) hN1 (fun _ => AJ) (fun _ => blockPairs ι')
          (fun _ => ω₁) (fun _ => hω₁) hω₁S N (fun _ => by omega) (fun _ => le_rfl)
          fun _ => by rw [chainBlockTensor_const]; exact hinjN
      refine ⟨normalizedMPVState A N, Ce * N, hψ1,
        hc _ (Or.inr (Or.inl ?_)),
        exists_isOneRoundConversion_of_isPreparedInDepth_norm_eq_one hψ1 hprep,
        one_sub_norm_inner_self_le hε hψ1⟩
      push_cast
      have : (0 : ℝ) ≤ Ce := Nat.cast_nonneg _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hNQ.le.trans hQc) this
    · refine ⟨normalizedMPVState A N, Ks, hψ1,
        hc _ (Or.inr (Or.inr ?_)),
        exists_isOneRoundConversion_of_isPreparedInDepth_norm_eq_one hψ1
          (hKs N hN2 (by omega) _ hψ1),
        one_sub_norm_inner_self_le hε hψ1⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)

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
