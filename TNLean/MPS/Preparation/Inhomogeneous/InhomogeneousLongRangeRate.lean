/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.Real.PowerExponential
public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRange
public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousSequence
public import TNLean.MPS.Preparation.Circuit.ShortChainPreparation

/-!
# Preparation of inhomogeneous long-range correlated states

arXiv:2307.01696 defines the inhomogeneous short-range class by approximation: after blocking
`O(log N)` sites, the positive-part states are close to pair products, with error tending to
zero. Its closing remark on measurements extends the construction to long-range correlations,
where a pair product is replaced by a coherent sum of locally orthonormal ones (eq. (19)).

* `IsCoherentPairApproximable` is this approximation on one partition. Local orthonormality
  bounds the number of labels by `D²`, so constants are uniform in that number.
* `exists_isOneRoundConversion_inhomogeneousLongRange_sequence` is the statement of the remark:
  qualitative approximation on logarithmic blocks gives preparation in depth `O(log N)`, with
  the approximation error.
* For an accuracy `ε` prescribed independently of `N`, a rate is needed
  (`InhomogeneousRateObstruction`); a uniform rate `K N^k exp(-r q)` gives depth
  `O(1 + log(N/ε))`. `InhomogeneousLongRangeClass` and `InhomogeneousLongRangeWindow` derive
  such a rate from local conditions.

See `docs/paper-gaps/mswc24_inhomogeneous_long_range.tex`.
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
    ∃ C L₀ : ℕ, ∀ {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (L : ℕ) (δ : ℝ),
      (∀ k, L₀ ≤ ℓ k) → (∀ k, ℓ k ≤ L) → IsCoherentPairApproximable b A hN δ →
      ∃ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ‖ ≤ δ := by
  obtain ⟨C, L₀, hC⟩ :=
    exists_isOneRoundConversion_inhomogeneousLongRange d D b hd hD
  refine ⟨C, L₀, fun {M} _ ℓ N _ hN A L δ hℓ hL ⟨_, ω, hω, α, hα, herr⟩ => ?_⟩
  obtain ⟨X, _, _, hX⟩ := hC ℓ hN A L hℓ hL
  obtain ⟨hprep, hunit, hinner⟩ := hX ω hω α hα
  exact ⟨_, hunit, hprep, by rwa [hinner]⟩

/-- Preparation constants can be chosen independently of the coherent label count.
Local orthogonality supplies the finite bound on that count. -/
theorem exists_coherentPairPreparation_uniform_labels
    (d D : ℕ) (hd : 2 ≤ d) (hD : 0 < D) :
    ∃ C L₀ : ℕ, ∀ (b : ℕ) {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (L : ℕ) (δ : ℝ),
      (∀ k, L₀ ≤ ℓ k) → (∀ k, ℓ k ≤ L) → IsCoherentPairApproximable b A hN δ →
      ∃ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ C * L ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun t => ψ t)) ∧
        1 - ‖⟪ψ, (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ‖ ≤ δ := by
  classical
  have hex (i : Fin (D * D + 1)) :=
    exists_isOneRoundConversion_of_isCoherentPairApproximable d D i hd hD
  choose C L₀ hC using hex
  refine ⟨∑ i, C i, ∑ i, L₀ i, ?_⟩
  intro b M _ ℓ N _ hN A L δ hℓ hL happ
  let i : Fin (D * D + 1) := ⟨b, Nat.lt_succ_iff.mpr happ.label_le⟩
  have hCi : C i ≤ ∑ j, C j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (C j)) (Finset.mem_univ i)
  have hLi : L₀ i ≤ ∑ j, L₀ j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (L₀ j)) (Finset.mem_univ i)
  obtain ⟨ψ, hψ, ⟨T₁, T₂, hT, v, hconv⟩, herr⟩ :=
    hC i ℓ hN A L δ (fun k => hLi.trans (hℓ k)) hL happ
  exact ⟨ψ, hψ, ⟨T₁, T₂, hT.trans (Nat.mul_le_mul_right L hCi), v, hconv⟩, herr⟩

/-- **Qualitative approximation suffices for logarithmic depth.** Let a sequence of chains
on `n + 1` sites, of bond dimension `D`, be cut into blocks of lengths at most
`L n = O(log n)`, and let its positive-part states be approximated by coherent sums of
orthonormal pair products with errors `δ n → 0`. If the blocks eventually have at least `L₀`
sites, where `L₀` depends only on `d` and `D`, then every chain has a unit state prepared by
one measurement round in total depth `T n = O(log n)`, with error at most `δ n`.

This transfers to the coherent sums of arXiv:2307.01696, eq. (19), the definition by which the
paragraph "Inhomogeneous short-range correlated MPS" specifies its class: blocks of length
`q = O(log N)` and error tending to zero. No rate of convergence, no injectivity and no bound
on the number of labels is assumed. The rings with shorter blocks are finitely many and are
prepared exactly. -/
theorem exists_isOneRoundConversion_inhomogeneousLongRange_sequence (d D : ℕ) :
    ∃ L₀ : ℕ, ∀ (M L b : ℕ → ℕ) [∀ n, NeZero (M n)] (ℓ : ∀ n, Fin (M n) → ℕ)
      (hN : ∀ n, ∑ k, ℓ n k = n + 1)
      (A : ∀ n, MPSChainTensor (Fin d) (Fin D) (n + 1)) (δ : ℕ → ℝ),
      (∀ᶠ n in Filter.atTop, ∀ k, L₀ ≤ ℓ n k) → (∀ n k, ℓ n k ≤ L n) →
      (∀ n, IsCoherentPairApproximable (b n) (A n) (hN n) (δ n)) →
      Filter.Tendsto δ Filter.atTop (nhds 0) →
      Asymptotics.IsBigO Filter.atTop (fun n => (L n : ℝ))
        (fun n => Real.log (n + 1 : ℕ)) →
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
  have key : ∃ C L₀ : ℕ, ∀ (b : ℕ) {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (L : ℕ) (δ : ℝ),
      (∀ k, ℓ k ≤ L) → IsCoherentPairApproximable b A hN δ →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun t => ψ t)) ∧
        1 - ‖⟪ψ, (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ‖ ≤ δ ∧
        ((∀ k, L₀ ≤ ℓ k) → T ≤ C * L) := by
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
    · refine ⟨0, 0, fun b M _ ℓ N _ hN A L δ _ hA => ?_⟩
      obtain ⟨h₁, h₂, h₃⟩ := exact hA (isPreparedInDepth_zero_of_le_one (by omega) _)
      exact ⟨_, 0, h₁, h₂, h₃, fun _ => Nat.zero_le _⟩
    · rcases Nat.eq_zero_or_pos D with rfl | hD
      · refine ⟨0, 0, fun b M _ ℓ N _ hN A L δ _ hA => absurd ?_ hA.1⟩
        ext σ
        simp [chainState, MPSChainTensor.coeff, Matrix.trace]
      · obtain ⟨C, L₀, hC⟩ := exists_coherentPairPreparation_uniform_labels d D hd hD
        obtain ⟨Ce, hCe⟩ := exists_isPreparedInDepth_normalizedChainState d D (by omega)
        refine ⟨C, L₀, fun b M _ ℓ N _ hN A L δ hL hA => ?_⟩
        by_cases hℓ : ∀ k, L₀ ≤ ℓ k
        · obtain ⟨ψ, hψ, hprep, herr⟩ := hC b ℓ hN A L δ hℓ hL hA
          exact ⟨ψ, C * L, hψ, hprep, herr, fun _ => le_rfl⟩
        · obtain ⟨T, -, hprep⟩ := hCe N A hA.1
          obtain ⟨h₁, h₂, h₃⟩ := exact hA hprep
          exact ⟨_, T, h₁, h₂, h₃, fun h => absurd h hℓ⟩
  obtain ⟨C, L₀, hC⟩ := key
  refine ⟨L₀, fun M L b _ ℓ hN A δ hlower hupper happrox hδ hL => ?_⟩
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
  classical
  obtain ⟨Cb, L₀, hCb⟩ :=
    exists_coherentPairPreparation_uniform_labels d D hd hD
  obtain ⟨Ce, hCe⟩ := exists_isPreparedInDepth_normalizedChainState d D (by omega)
  let a : ℝ := max (k : ℝ) 1 / r
  let B : ℝ := max (Real.log K) 0 / r + L₀ + 1
  let c : ℝ := a + B + 1
  have ha : 0 < a := by dsimp [a]; positivity
  have hB : 1 ≤ B := by
    have : 0 ≤ max (Real.log K) 0 / r + L₀ := by positivity
    dsimp [B]
    linarith only [this]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨(2 * Cb + Ce) * c, by positivity, fun N _ ε hε hε1 => ?_⟩
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlog : 0 ≤ Real.log ((N : ℝ) / ε) :=
    Real.log_nonneg ((one_le_div hε).2 (hε1.trans hN1))
  let Q := a * Real.log ((N : ℝ) / ε) + B
  let q := ⌈Q⌉₊
  have hQq : Q ≤ q := Nat.le_ceil Q
  have hqQ : (q : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by dsimp [Q]; positivity)
  have hq0 : 0 < q := by
    have : 1 ≤ Q := by dsimp [Q]; nlinarith only [ha, hB, hlog]
    exact_mod_cast (show (0 : ℝ) < q by linarith only [hQq, this])
  have hqc : (q : ℝ) ≤ c * (1 + Real.log ((N : ℝ) / ε)) := by
    have : Q + 1 ≤ c * (1 + Real.log ((N : ℝ) / ε)) := by
      have := mul_nonneg (show 0 ≤ B + 1 by linarith only [hB]) hlog
      dsimp [Q, c]
      linarith only [ha, this]
    exact hqQ.le.trans this
  have hA : chainState (A N) ≠ 0 := by
    obtain ⟨M, _, ℓ, hsum, _, _, _, h⟩ := hrate N N hN0 le_rfl
    exact h.1
  have hunit : ‖(‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N)‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA)]
  by_cases hqN : q ≤ N
  · obtain ⟨M, hM, ℓ, hsum, hℓq, hℓ2q, b, happ⟩ := hrate N q hq0 hqN
    let : NeZero M := ⟨hM.ne'⟩
    have hLq : L₀ ≤ q := by
      have hBL : (L₀ : ℝ) ≤ B := by
        have : 0 ≤ max (Real.log K) 0 / r := by positivity
        dsimp [B]
        linarith only [this]
      have : (L₀ : ℝ) ≤ q := by dsimp [Q] at hQq; nlinarith only [ha, hlog, hQq, hBL]
      exact_mod_cast this
    obtain ⟨ψ, hψ, hprep, herr⟩ := hCb b ℓ hsum (A N) (2 * q) _
      (fun j => hLq.trans (hℓq j)) hℓ2q happ
    refine ⟨ψ, Cb * (2 * q), hψ, ?_, hprep, herr.trans ?_⟩
    · push_cast
      have hCb0 : (0 : ℝ) ≤ Cb := Nat.cast_nonneg _
      calc (Cb : ℝ) * (2 * q) = (2 * Cb) * q := by ring
        _ ≤ (2 * Cb) * (c * (1 + Real.log ((N : ℝ) / ε))) :=
          mul_le_mul_of_nonneg_left hqc (by positivity)
        _ ≤ (2 * Cb + Ce) * c * (1 + Real.log ((N : ℝ) / ε)) := by
          have : 0 ≤ (Ce : ℝ) * c * (1 + Real.log ((N : ℝ) / ε)) := by positivity
          linarith only [this]
    · exact mul_pow_mul_exp_neg_le_of_le hK hr hN1 hε hε1
        (le_refl a) (by dsimp [B]; have := Nat.cast_nonneg (α := ℝ) L₀; linarith only []) hQq
  · obtain ⟨T, hT, hprep⟩ := hCe N (A N) hA
    refine ⟨_, T, hunit, ?_, ?_, ?_⟩
    · have hT' : (T : ℝ) ≤ Ce * N := by exact_mod_cast hT
      have hNq : (N : ℝ) < q := by exact_mod_cast (not_le.mp hqN)
      have hCe0 : (0 : ℝ) ≤ Ce := Nat.cast_nonneg _
      calc (T : ℝ) ≤ Ce * N := hT'
        _ ≤ Ce * q := mul_le_mul_of_nonneg_left hNq.le hCe0
        _ ≤ Ce * (c * (1 + Real.log ((N : ℝ) / ε))) :=
          mul_le_mul_of_nonneg_left hqc hCe0
        _ ≤ (2 * Cb + Ce) * c * (1 + Real.log ((N : ℝ) / ε)) := by
          have : 0 ≤ (2 * Cb : ℝ) * c * (1 + Real.log ((N : ℝ) / ε)) := by positivity
          linarith only [this]
    · exact exists_isOneRoundConversion_of_isPreparedInDepth hprep
        (by
          intro hz
          have hz' : (‖chainState (A N)‖ : ℂ)⁻¹ • chainState (A N) = 0 := by
            ext s
            exact congrFun hz s
          simp [hz'] at hunit)
    · rw [inner_self_eq_norm_sq_to_K, hunit]
      simpa using hε.le

/-- The fixed-label specialization of the uniform rate theorem. -/
theorem exists_inhomogeneousLongRange_depth_le_log_of_uniform_rate
    (d D b : ℕ) (hd : 2 ≤ d) (hD : 0 < D) (A : ∀ N, MPSChainTensor (Fin d) (Fin D) N)
    (K r : ℝ) (k : ℕ) (hK : 0 < K) (hr : 0 < r)
    (hrate : ∀ (N : ℕ) [NeZero N] (q : ℕ), 0 < q → q ≤ N →
      ∃ (M : ℕ) (_ : 0 < M) (ℓ : Fin M → ℕ) (hN : ∑ j, ℓ j = N),
        (∀ j, q ≤ ℓ j) ∧ (∀ j, ℓ j ≤ 2 * q) ∧
        IsCoherentPairApproximable b (A N) hN
          (K * ((N : ℝ) ^ k * Real.exp (-(r * q))))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (ε : ℝ), 0 < ε → ε ≤ 1 →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (T : ℝ) ≤ C * (1 + Real.log (N / ε)) ∧
        (∃ T₁ T₂, T₁ + T₂ ≤ T ∧ ∃ v : Fin N → Fin d → ℂ,
          IsOneRoundConversion (Geometry.ring N) T₁ T₂ (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ψ s)) ∧
        1 - ‖⟪ψ, (‖chainState (A N)‖ : ℂ)⁻¹ •
          chainState (A N)⟫_ℂ‖ ≤ ε := by
  apply exists_inhomogeneousLongRange_depth_le_log_of_uniform_rate_varying_labels
    d D hd hD A K r k hK hr
  intro N _ q hq hqN
  obtain ⟨M, hM, ℓ, hN, hlo, hhi, happ⟩ := hrate N q hq hqN
  exact ⟨M, hM, ℓ, hN, hlo, hhi, b, happ⟩

end MPSPreparation
