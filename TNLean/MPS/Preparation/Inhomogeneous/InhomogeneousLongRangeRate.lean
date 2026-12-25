/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Circuit.Model.Measurement
public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousPreparation
import TNLean.MPS.Preparation.Circuit.AccuracyScale
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRange
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousSequence
import TNLean.MPS.Preparation.Inhomogeneous.MergedBlocks
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Circuit.BlockStatePreparation

/-!
# Preparation of inhomogeneous long-range correlated states

arXiv:2307.01696 defines the inhomogeneous short-range class by approximation: after blocking
`O(log N)` sites, the positive-part states are close to pair products, with error tending to
zero. Its closing remark on measurements extends the construction to long-range correlations,
where a pair product is replaced by a coherent sum of locally orthonormal ones (eq. (19)).

* `IsCoherentPairApproximable` is this approximation on one partition. Local orthonormality
  bounds the number of labels by `D²`, so constants are uniform in that number.
* `exists_isOneRoundConversion_inhomogeneousLongRange_sequence`: qualitative approximation on
  logarithmic blocks of eventual length at least `2 ⌈log_d D⌉` gives preparation in
  depth `O(log N)`, with the approximation error.
* For an accuracy `ε` prescribed independently of `N`, a rate is needed
  (`InhomogeneousRateObstruction`); a uniform rate `K N^k exp(-r q)` gives depth
  `O(1 + log(N/ε))`. `InhomogeneousLongRangeClass` and `InhomogeneousLongRangeWindow` derive
  such a rate from local conditions.

The bound `2 ⌈log_d D⌉` is the length of the two registers which hold the bond indices of a block
in the source's circuit. It implies the source's condition `D ^ 2 ≤ d ^ q` for the polar
decompositions and exceeds the least such `q` by at most one site. See
`docs/paper-gaps/mswc24_inhomogeneous_long_range.tex`.
-/

@[expose] public section

open Matrix MPSTensor QuantumCircuit
open scoped BigOperators InnerProductSpace

namespace MPSPreparation

/-- A nonzero chain has a coherent-pair approximation with `b` labels and error at most `δ`
on a specified partition when its normalized positive-part state has that approximation.
The pairs at each window are orthonormal, and the amplitudes have squared moduli summing to
one. This is the approximation defining the inhomogeneous short-range class of
arXiv:2307.01696, with the pair product replaced by the coherent sum of eq. (19). -/
def IsCoherentPairApproximable {d D N M : ℕ} (b : ℕ) (A : MPSChainTensor (Fin d) (Fin D) N)
    {ℓ : Fin M → ℕ} (hN : ∑ j, ℓ j = N) (δ : ℝ) : Prop :=
  chainState A ≠ 0 ∧ ∃ (ω : Fin b → Fin M → Fin D × Fin D → ℂ),
    (∀ k j j', ∑ p, star (ω j k p) * ω j' k p = if j = j' then 1 else 0) ∧
    ∃ α : Fin b → ℂ, (∑ j, star (α j) * α j = 1) ∧
      1 - ‖⟪∑ j, α j • pairFamilyVector (ω j),
        (‖chainPosState A hN‖ : ℂ)⁻¹ • chainPosState A hN⟫_ℂ‖ ≤ δ

/-- Local orthogonality bounds the label count by the dimension of one pair window.
The partition must be nonempty; no lower bound on individual amplitudes is needed. -/
theorem IsCoherentPairApproximable.label_le {d D N M b : ℕ} [NeZero M]
    {A : MPSChainTensor (Fin d) (Fin D) N} {ℓ : Fin M → ℕ} {hN : ∑ j, ℓ j = N} {δ : ℝ}
    (h : IsCoherentPairApproximable b A hN δ) : b ≤ D * D := by
  classical
  obtain ⟨_, ω, hω, _⟩ := h
  let X : Matrix (Fin D × Fin D) (Fin b) ℂ := fun p j => ω j 0 p
  have hX : X.IsIsometry := by
    change Xᴴ * X = 1
    ext i j
    change (∑ p, star (ω i 0 p) * ω j 0 p) = if i = j then 1 else 0
    exact hω 0 i j
  simpa only [Fintype.card_prod, Fintype.card_fin] using Matrix.IsIsometry.card_le X hX

/-- The explicit coherent-pair approximation condition transfers to a unit physical output,
with the same error, in one-round measurement depth linear in the largest block length. -/
theorem exists_isOneRoundConversion_of_isCoherentPairApproximable
    (d D b : ℕ) (hd : 2 ≤ d) (hD : 0 < D) :
    ∃ C : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (L : ℕ) (δ : ℝ),
      (∀ k, 2 * Nat.clog d D ≤ ℓ k) → (∀ k, ℓ k ≤ L) → IsCoherentPairApproximable b A hN δ →
      ∃ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ‖ ≤ δ := by
  obtain ⟨C, hC⟩ :=
    exists_isOneRoundConversion_inhomogeneousLongRange d D b hd hD
  refine ⟨C, fun {M} _ ℓ N _ hN A L δ hℓ hL ⟨_, ω, hω, α, hα, herr⟩ => ?_⟩
  obtain ⟨X, _, _, hX⟩ := hC ℓ hN A L hℓ hL
  obtain ⟨hprep, hunit, hinner⟩ := hX ω hω α hα
  exact ⟨_, hunit, hprep, by rwa [hinner]⟩

/-- Preparation constants can be chosen independently of the coherent label count.
Local orthogonality supplies the finite bound on that count. -/
theorem exists_coherentPairPreparation_uniform_labels
    (d D : ℕ) (hd : 2 ≤ d) (hD : 0 < D) :
    ∃ C : ℕ, ∀ (b : ℕ) {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (L : ℕ) (δ : ℝ),
      (∀ k, 2 * Nat.clog d D ≤ ℓ k) → (∀ k, ℓ k ≤ L) → IsCoherentPairApproximable b A hN δ →
      ∃ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun t => ψ t)) ∧
        1 - ‖⟪ψ, (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ‖ ≤ δ := by
  classical
  have hex (i : Fin (D * D + 1)) :=
    exists_isOneRoundConversion_of_isCoherentPairApproximable d D i hd hD
  choose C hC using hex
  refine ⟨∑ i, C i, ?_⟩
  intro b M _ ℓ N _ hN A L δ hℓ hL happ
  let i : Fin (D * D + 1) := ⟨b, Nat.lt_succ_iff.mpr happ.label_le⟩
  have hCi : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (C j)) (Finset.mem_univ i)
  obtain ⟨ψ, hψ, ⟨T₁, T₂, hT, v, hconv⟩, herr⟩ :=
    hC i ℓ hN A L δ hℓ hL happ
  exact ⟨ψ, hψ, ⟨T₁, T₂, hT.trans (Nat.mul_le_mul_right L hCi), v, hconv⟩, herr⟩

/-- **Qualitative approximation suffices for logarithmic depth.** Let a sequence of chains
on `n + 1` sites, of bond dimension `D`, be cut into blocks of lengths at most
`L n = O(log n)`, and let its positive-part states be approximated by coherent sums of
orthonormal pair products with errors `δ n → 0`. If the blocks eventually have at least
`2 ⌈log_d D⌉` sites, then every chain has a unit state prepared by one measurement round in total
depth `T n = O(log n)`, with error at most `δ n`.

This transfers to the coherent sums of arXiv:2307.01696, eq. (19), the definition by which the
paragraph "Inhomogeneous short-range correlated MPS" specifies its class: blocks of length
`q = O(log N)` and error tending to zero. No rate of convergence, no injectivity and no bound
on the number of labels is assumed. The lower bound on the lengths lets a block hold its two bond
registers, as in the source's circuit. The rings with shorter blocks are finitely many and are
prepared exactly. -/
theorem exists_isOneRoundConversion_inhomogeneousLongRange_sequence (d D : ℕ)
    (M L b : ℕ → ℕ) [∀ n, NeZero (M n)] (ℓ : ∀ n, Fin (M n) → ℕ)
    (hN : ∀ n, ∑ k, ℓ n k = n + 1)
    (A : ∀ n, MPSChainTensor (Fin d) (Fin D) (n + 1)) (δ : ℕ → ℝ)
    (hlower : ∀ᶠ n in Filter.atTop, ∀ k, 2 * Nat.clog d D ≤ ℓ n k)
    (hupper : ∀ n k, ℓ n k ≤ L n)
    (happrox : ∀ n, IsCoherentPairApproximable (b n) (A n) (hN n) (δ n))
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hL : Asymptotics.IsBigO Filter.atTop (fun n => (L n : ℝ))
      (fun n => Real.log (n + 1 : ℕ))) :
    ∃ (ψ : ∀ n, MPVSpace (Fin d) (n + 1)) (T : ℕ → ℕ),
      (∀ n, ‖ψ n‖ = 1 ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T n ∧ ∃ v : Fin (n + 1) → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring (n + 1)) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ψ n s)) ∧
        1 - ‖⟪ψ n, (‖chainState (A n)‖ : ℂ)⁻¹ • chainState (A n)⟫_ℂ‖ ≤ δ n) ∧
      Filter.Tendsto
        (fun n => 1 - ‖⟪ψ n, (‖chainState (A n)‖ : ℂ)⁻¹ • chainState (A n)⟫_ℂ‖)
        Filter.atTop (nhds 0) ∧
      Asymptotics.IsBigO Filter.atTop (fun n => (T n : ℝ))
        (fun n => Real.log (n + 1 : ℕ)) := by
  classical
  -- A single ring: depth `C * L` when the blocks are long, exact preparation otherwise.
  have key : ∃ C : ℕ, ∀ (b : ℕ) {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (L : ℕ) (δ : ℝ),
      (∀ k, ℓ k ≤ L) → IsCoherentPairApproximable b A hN δ →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun t => ψ t)) ∧
        1 - ‖⟪ψ, (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ‖ ≤ δ ∧
        ((∀ k, 2 * Nat.clog d D ≤ ℓ k) → T ≤ C * L) := by
    -- Exact preparation of the normalized state of any approximable chain.
    have exact {b M N : ℕ} [NeZero M] [NeZero N] {ℓ : Fin M → ℕ} {hN : ∑ k, ℓ k = N}
        {A : MPSChainTensor (Fin d) (Fin D) N} {δ : ℝ}
        (hA : IsCoherentPairApproximable b A hN δ) {T : ℕ}
        (hprep : IsPreparedInDepth (Geometry.ring N) T
          (fun s => ((‖chainState A‖ : ℂ)⁻¹ • chainState A) s)) :
        ‖(‖chainState A‖ : ℂ)⁻¹ • chainState A‖ = 1 ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun t => ((‖chainState A‖ : ℂ)⁻¹ • chainState A) t)) ∧
        1 - ‖⟪(‖chainState A‖ : ℂ)⁻¹ • chainState A,
          (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ‖ ≤ δ := by
      obtain ⟨hne, ω, hω, α, hα, herr⟩ := hA
      have hu : ‖(‖chainState A‖ : ℂ)⁻¹ • chainState A‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
      have hpos : ‖(‖chainPosState A hN‖ : ℂ)⁻¹ • chainPosState A hN‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
          inv_mul_cancel₀]
        rw [← norm_chainState_eq A hN]
        exact norm_ne_zero_iff.mpr hne
      have hδ : 0 ≤ δ := by
        have h := norm_inner_le_norm (𝕜 := ℂ) (∑ j, α j • pairFamilyVector (ω j))
          ((‖chainPosState A hN‖ : ℂ)⁻¹ • chainPosState A hN)
        rw [norm_sum_pairFamilyVector ω hω α hα, hpos, mul_one] at h
        linarith
      refine ⟨hu, exists_isOneRoundConversion_of_isPreparedInDepth hprep fun hz => ?_, ?_⟩
      · have hz' : (‖chainState A‖ : ℂ)⁻¹ • chainState A = 0 := by
          ext s
          exact congrFun hz s
        simp [hz'] at hu
      · rw [inner_self_eq_norm_sq_to_K, hu]
        simpa using hδ
    rcases Nat.lt_or_ge d 2 with hd | hd
    · refine ⟨0, fun b M _ ℓ N _ hN A L δ _ hA => ?_⟩
      obtain ⟨h₁, h₂, h₃⟩ := exact hA (isPreparedInDepth_zero_of_le_one (by omega) _)
      exact ⟨_, 0, h₁, h₂, h₃, fun _ => Nat.zero_le _⟩
    · rcases Nat.eq_zero_or_pos D with rfl | hD
      · refine ⟨0, fun b M _ ℓ N _ hN A L δ _ hA => absurd ?_ hA.1⟩
        ext σ
        simp [chainState, MPSChainTensor.coeff, Matrix.trace]
      · obtain ⟨C, hC⟩ := exists_coherentPairPreparation_uniform_labels d D hd hD
        obtain ⟨Ce, hCe⟩ := exists_isPreparedInDepth_normalizedChainState d D (by omega)
        refine ⟨C, fun b M _ ℓ N _ hN A L δ hL hA => ?_⟩
        by_cases hℓ : ∀ k, 2 * Nat.clog d D ≤ ℓ k
        · obtain ⟨ψ, hψ, hprep, herr⟩ := hC b ℓ hN A L δ hℓ hL hA
          exact ⟨ψ, C * L, hψ, hprep, herr, fun _ => le_rfl⟩
        · obtain ⟨T, -, hprep⟩ := hCe N A hA.1
          obtain ⟨h₁, h₂, h₃⟩ := exact hA hprep
          exact ⟨_, T, h₁, h₂, h₃, fun h => absurd h hℓ⟩
  obtain ⟨C, hC⟩ := key
  choose ψ T hψ hprep herr hT using fun n =>
    hC (b n) (ℓ n) (hN n) (A n) (L n) (δ n) (hupper n) (happrox n)
  refine ⟨ψ, T, fun n => ⟨hψ n, hprep n, herr n⟩, ?_, ?_⟩
  · refine squeeze_zero (fun n => ?_) herr hδ
    have hu : ‖(‖chainState (A n)‖ : ℂ)⁻¹ • chainState (A n)‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (happrox n).1)]
    have h := norm_inner_le_norm (𝕜 := ℂ) (ψ n)
      ((‖chainState (A n)‖ : ℂ)⁻¹ • chainState (A n))
    rw [hψ n, hu, mul_one] at h
    exact sub_nonneg.mpr h
  · refine Asymptotics.IsBigO.trans (Asymptotics.IsBigO.of_bound C ?_) hL
    filter_upwards [hlower] with n hn
    simp only [Real.norm_natCast]
    exact_mod_cast hT n hn

/-- A uniform polynomial-exponential coherent-pair approximation rate gives one
accuracy-dependent logarithmic preparation bound for the whole inhomogeneous family.
The label count may vary with the length and partition. Local orthogonality bounds it by
`D²`, so all constants are independent of that choice.
The additive one also covers a one-site ring at accuracy one. All constants are independent
of the ring length and accuracy. Source: the conditional interpretation of arXiv:2307.01696,
eq. (19) and its concluding inhomogeneous remark. -/
theorem exists_inhomogeneousLongRange_depth_le_log_of_uniform_rate_varying_labels
    (d D : ℕ) (hd : 2 ≤ d) (hD : 0 < D) (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    (K r : ℝ) (k : ℕ) (hK : 0 < K) (hr : 0 < r)
    (hrate : ∀ (N : ℕ) [NeZero N] (q : ℕ), 0 < q → q ≤ N →
      ∃ (M : ℕ) (_ : 0 < M) (ℓ : Fin M → ℕ) (hN : ∑ j, ℓ j = N),
        (∀ j, q ≤ ℓ j) ∧ (∀ j, ℓ j ≤ 2 * q) ∧
        ∃ b : ℕ, IsCoherentPairApproximable b (A N) hN
          (K * ((N : ℝ) ^ k * Real.exp (-(r * q))))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ C * (1 + Real.log (N / ε)) ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState (A N)‖ : ℂ)⁻¹ •
          chainState (A N)⟫_ℂ‖ ≤ ε := by
  obtain ⟨Cb, hCb⟩ := exists_coherentPairPreparation_uniform_labels d D hd hD
  obtain ⟨Ce, hCe⟩ := exists_isPreparedInDepth_normalizedChainState d D (by omega)
  have hunit (N : ℕ) [NeZero N] : ‖(‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)‖ = 1 := by
    obtain ⟨M, _, ℓ, hsum, _, _, _, h⟩ := hrate N N (Nat.pos_of_ne_zero (NeZero.ne N)) le_rfl
    exact norm_smul_inv_norm h.1
  have hexact (N : ℕ) [NeZero N] {T : ℕ} (hT : IsPreparedInDepth (Geometry.ring N) T
      fun s => ((‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)) s) :=
    exists_isOneRoundConversion_of_isPreparedInDepth hT (coe_ne_zero_of_norm_eq_one (hunit N))
  have hwhole (N : ℕ) [NeZero N] {T' : ℕ} (hT' : Ce * N ≤ T') : IsPreparedInDepth
      (Geometry.ring N) T' fun s => ((‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)) s := by
    obtain ⟨M, _, ℓ, hsum, _, _, _, h⟩ := hrate N N (Nat.pos_of_ne_zero (NeZero.ne N)) le_rfl
    obtain ⟨T, hT, hprep⟩ := hCe N (A N) h.1
    exact hprep.mono (hT.trans hT')
  obtain ⟨C, hC0, hC⟩ := exists_preparation_of_block_error_every_length
    (H := fun N => MPVSpace (Fin d) N) (admissible := fun N => N ≠ 0)
    (Prep := fun N T ψ => ∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
      IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s)) (fun s => ψ s))
    (u := fun N => (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N))
    (fun N hN => by
      have : NeZero N := ⟨hN⟩
      exact hunit N) hK hr k (2 * Nat.clog d D)
    (max (2 * Cb) Ce * (2 * Nat.clog d D)) (fun q => max (2 * Cb) Ce * q) (fun x => x)
    (Real.log_pos one_lt_two) (monotone_id.monotoneOn _) (fun _ hx => hx)
    (exists_linear_cost_le _) (fun _ => hexact 1 (isPreparedInDepth_zero_one_site _))
    (fun N q hN2 hN hLq hq0 hqN => by
      have : NeZero N := ⟨hN⟩
      obtain ⟨M, hM, ℓ, hsum, hℓq, hℓ2q, b, happ⟩ := hrate N q hq0 hqN
      let : NeZero M := ⟨hM.ne'⟩
      obtain ⟨ψ, hψ, ⟨T₁, T₂, hT, hprep⟩, herr⟩ := hCb b ℓ hsum (A N) (2 * q) _
        (fun j => hLq.trans (hℓq j)) hℓ2q happ
      refine ⟨ψ, hψ, ⟨T₁, T₂, hT.trans ?_, hprep⟩, herr⟩
      rw [← mul_assoc, mul_comm Cb 2]
      exact Nat.mul_le_mul_right q (le_max_left _ _))
    (fun N hN2 hN _ => by
      have : NeZero N := ⟨hN⟩
      exact hexact N (hwhole N (Nat.mul_le_mul_right N (le_max_right _ _))))
    fun N hN2 hN hL => by
      have : NeZero N := ⟨hN⟩
      exact hexact N (hwhole N (Nat.mul_le_mul (le_max_right _ _) hL.le))
  refine ⟨C, hC0, fun N _ ε hε hε1 => ?_⟩
  obtain ⟨ψ, T, hψ, hT, h⟩ := hC ε hε hε1 N (Nat.pos_of_ne_zero (NeZero.ne N)) (NeZero.ne N)
  exact ⟨ψ, T, hψ, hT.trans (mul_le_mul_of_nonneg_left (by linarith only []) hC0), h⟩

end MPSPreparation
