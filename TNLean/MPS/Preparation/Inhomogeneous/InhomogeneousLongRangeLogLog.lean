/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRangeTree
import TNLean.MPS.Preparation.Circuit.BlockStatePreparation
import TNLean.MPS.Preparation.Circuit.ShortChainPreparation
import TNLean.MPS.Preparation.Circuit.StateApproximationError
import TNLean.MPS.Preparation.Circuit.UnequalTreePreparation
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousLongRange
import TNLean.MPS.Preparation.Inhomogeneous.InhomogeneousSequence

/-!
# Double-logarithmic measurement depth for inhomogeneous long-range MPS, without a rate

arXiv:2307.01696, paragraph "Long-range MPS using measurements" (line 913), states that the
measurement-based tree construction of "Tree-RG circuit with measurements" (lines 893–899)
prepares the inhomogeneous long-range states in depth `O(log log N)`: after blocking
`q = O(log N)` sites, their positive-part states are approximated by coherent sums of
orthonormal pair products (eq. (19)) with an error `δ_N → 0`.

* `exists_isMeasurementConversion_tree_of_isCoherentPairApproximable`: one ring cut into
  blocks of lengths `q ≤ ℓ_k ≤ 2 q` with `q ≥ 4 s` is prepared in measurement depth
  `C (log₂ q + 1)`, with the approximation error.
* `exists_isMeasurementConversion_inhomogeneousLongRange_sequence_le_log_log`: the sequence
  version, with depth `O(log log N)` and error `δ_N`.

No uniform rate of convergence is assumed. A rate is needed only to reach an accuracy `ε`
prescribed independently of `N` (`InhomogeneousRateObstruction`); here the error of the
prepared state is the approximation error `δ_N` itself, as in the source.
-/

@[expose] public section

open Matrix MPSTensor QuantumCircuit
open scoped BigOperators InnerProductSpace

namespace MPSPreparation

/-- A tree height fitting blocks between `q ≥ 4 s` and `2 q` sites. -/
private lemma exists_tree_height_of_le {s q : ℕ} (hs : 0 < s) (hq : 4 * s ≤ q) :
    ∃ h, h ≤ Nat.log 2 q ∧ 2 ^ (h + 2) * s ≤ q ∧ 2 * q ≤ 2 ^ (h + 1) * (8 * s) := by
  obtain ⟨h, h1, h2⟩ := exists_two_pow_le hs hq
  refine ⟨h, Nat.le_log_of_pow_le one_lt_two ?_, h1, by linarith only [h2]⟩
  exact ((Nat.pow_le_pow_right two_pos (Nat.le_add_right h 2)).trans
    (Nat.le_mul_of_pos_right _ hs)).trans h1

/-- **Measurement tree preparation of one coherent-pair approximable ring.**
For `d ≥ 2` and `D ≥ 1` there are a register width `s` and a constant `C` such that every
site-dependent chain on a ring cut into blocks of lengths `q ≤ ℓ_k ≤ 2 q`, with `q ≥ 4 s`,
whose positive-part state has a coherent-pair approximation with error `δ`, has a unit state
prepared with measurements in depth at most `C (log₂ q + 1)` with error at most `δ`.

Source: arXiv:2307.01696, "Tree-RG circuit with measurements" (lines 893–899), applied to
the coherent sums of eq. (19) as in "Long-range MPS using measurements" (line 913). -/
theorem exists_isMeasurementConversion_tree_of_isCoherentPairApproximable
    (d D : ℕ) (hd : 2 ≤ d) (hD : 0 < D) :
    ∃ s C : ℕ, ∀ (b : ℕ) {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (q : ℕ) (δ : ℝ),
      4 * s ≤ q → (∀ k, q ≤ ℓ k) → (∀ k, ℓ k ≤ 2 * q) →
      IsCoherentPairApproximable b A hN δ →
      ∃ ψ : MPVSpace (Fin d) N, ‖ψ‖ = 1 ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) (C * (Nat.log 2 q + 1))
            (fun σ ↦ ∏ i, v i (σ i)) (fun t => ψ t)) ∧
        1 - ‖⟪ψ, (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ‖ ≤ δ := by
  classical
  have : NeZero d := ⟨by omega⟩
  obtain ⟨s, hs, hdim⟩ : ∃ s, 2 ≤ s ∧ D * D ≤ d ^ s := by
    refine ⟨D * D + 2, by omega, ?_⟩
    have hpow : D * D + 2 < d ^ (D * D + 2) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hd _)
    omega
  obtain ⟨C, hC⟩ := exists_isMeasurementConversion_inhomogeneousLongRange_tree d s (8 * s) hs
  refine ⟨s, C, fun b M _ ℓ N _ hN A q δ hq hℓq hℓ2q happ => ?_⟩
  have hb_le : b ≤ d ^ s := happ.label_le.trans hdim
  obtain ⟨h, hh, hh1, hh2⟩ := exists_tree_height_of_le (by omega) hq
  obtain ⟨_, ω, hω, α, hα, herr⟩ := happ
  obtain ⟨X, -, -, hX⟩ := hC hD hdim hb_le h ℓ hN
    (fun j => hh1.trans (hℓq j)) (fun j => (hℓ2q j).trans hh2) A
  obtain ⟨⟨v, hconv⟩, hnorm, hinner⟩ := hX ω hω α hα
  exact ⟨_, hnorm, ⟨v, hconv.mono (Nat.mul_le_mul_left C (Nat.succ_le_succ hh))⟩,
    by rw [hinner]; exact herr⟩

/-- **Double-logarithmic measurement depth for inhomogeneous long-range MPS.**
Let a sequence of chains on `n + 1` sites, of bond dimension `D`, be cut into blocks of
lengths `q n ≤ ℓ ≤ 2 q n` with `q n = O(log n)`, and let its positive-part states be
approximated by coherent sums of orthonormal pair products with errors `δ n → 0`. If the
blocks eventually have at least `2 ⌈log_d D⌉` sites, then every chain has a unit state
prepared with measurements in depth `T n = O(log log n)`, with error at most `δ n`.

The lower bound `2 ⌈log_d D⌉` on the block lengths is the hypothesis of the one-round
preparation (`exists_isOneRoundConversion_inhomogeneousLongRange_sequence`). It is not an
extra condition in the asymptotic regime: by `q n ≤ ℓ`, it holds eventually whenever
`q n → ∞`.

Source: arXiv:2307.01696, paragraph "Long-range MPS using measurements" (line 913), with the
tree circuit of "Tree-RG circuit with measurements" (lines 893–899). No uniform rate of
convergence is assumed: the error is the approximation error `δ n` rather than an accuracy
prescribed independently of `n`. Rings with short blocks are prepared by one measurement
round in constant depth, or exactly when they are finitely many. -/
theorem exists_isMeasurementConversion_inhomogeneousLongRange_sequence_le_log_log (d D : ℕ)
    (M q b : ℕ → ℕ) [∀ n, NeZero (M n)] (ℓ : ∀ n, Fin (M n) → ℕ)
    (hN : ∀ n, ∑ k, ℓ n k = n + 1)
    (A : ∀ n, MPSChainTensor (Fin d) (Fin D) (n + 1)) (δ : ℕ → ℝ)
    (hlower : ∀ᶠ n in Filter.atTop, ∀ k, 2 * Nat.clog d D ≤ ℓ n k)
    (hblock : ∀ n k, q n ≤ ℓ n k ∧ ℓ n k ≤ 2 * q n)
    (happrox : ∀ n, IsCoherentPairApproximable (b n) (A n) (hN n) (δ n))
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hq : Asymptotics.IsBigO Filter.atTop (fun n => (q n : ℝ))
      (fun n => Real.log (n + 1 : ℕ))) :
    ∃ (ψ : ∀ n, MPVSpace (Fin d) (n + 1)) (T : ℕ → ℕ),
      (∀ n, ‖ψ n‖ = 1 ∧
        (∃ v : Fin (n + 1) → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring (n + 1)) (T n) (fun σ ↦ ∏ s, v s (σ s))
            (fun s => ψ n s)) ∧
        1 - ‖⟪ψ n, (‖chainState (A n)‖ : ℂ)⁻¹ • chainState (A n)⟫_ℂ‖ ≤ δ n) ∧
      Filter.Tendsto
        (fun n => 1 - ‖⟪ψ n, (‖chainState (A n)‖ : ℂ)⁻¹ • chainState (A n)⟫_ℂ‖)
        Filter.atTop (nhds 0) ∧
      Asymptotics.IsBigO Filter.atTop (fun n => (T n : ℝ))
        (fun n => Real.log (Real.log (n + 1 : ℕ))) := by
  classical
  -- A single ring: depth `C (log₂ q + 1)` when the blocks are long, exact preparation
  -- otherwise.
  have key : ∃ C : ℕ, ∀ (b : ℕ) {M : ℕ} [NeZero M] (ℓ : Fin M → ℕ) {N : ℕ} [NeZero N]
      (hN : ∑ k, ℓ k = N) (A : MPSChainTensor (Fin d) (Fin D) N) (q : ℕ) (δ : ℝ),
      (∀ k, q ≤ ℓ k) → (∀ k, ℓ k ≤ 2 * q) → IsCoherentPairApproximable b A hN δ →
      ∃ (ψ : MPVSpace (Fin d) N) (T : ℕ), ‖ψ‖ = 1 ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ s, v s (σ s))
            (fun t => ψ t)) ∧
        1 - ‖⟪ψ, (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ‖ ≤ δ ∧
        ((∀ k, 2 * Nat.clog d D ≤ ℓ k) → T ≤ C * (Nat.log 2 q + 1)) := by
    -- Exact preparation of the normalized state of any approximable chain.
    have exact {b M N : ℕ} [NeZero M] [NeZero N] {ℓ : Fin M → ℕ} {hN : ∑ k, ℓ k = N}
        {A : MPSChainTensor (Fin d) (Fin D) N} {δ : ℝ}
        (hA : IsCoherentPairApproximable b A hN δ) {T : ℕ}
        (hprep : IsPreparedInDepth (Geometry.ring N) T
          (fun s => ((‖chainState A‖ : ℂ)⁻¹ • chainState A) s)) :
        ‖(‖chainState A‖ : ℂ)⁻¹ • chainState A‖ = 1 ∧
        (∃ v : Fin N → Fin d → ℂ,
          IsMeasurementConversion (Geometry.ring N) T (fun σ ↦ ∏ s, v s (σ s))
            (fun t => ((‖chainState A‖ : ℂ)⁻¹ • chainState A) t)) ∧
        1 - ‖⟪(‖chainState A‖ : ℂ)⁻¹ • chainState A,
          (‖chainState A‖ : ℂ)⁻¹ • chainState A⟫_ℂ‖ ≤ δ := by
      obtain ⟨hne, ω, hω, α, hα, herr⟩ := hA
      have hu : ‖(‖chainState A‖ : ℂ)⁻¹ • chainState A‖ = 1 := norm_smul_inv_norm hne
      have hpos : ‖(‖chainPosState A hN‖ : ℂ)⁻¹ • chainPosState A hN‖ = 1 :=
        norm_smul_inv_norm (norm_ne_zero_iff.mp ((norm_chainState_eq A hN) ▸
          norm_ne_zero_iff.mpr hne))
      have hδ : 0 ≤ δ := by
        have h := norm_inner_le_norm (𝕜 := ℂ) (∑ j, α j • pairFamilyVector (ω j))
          ((‖chainPosState A hN‖ : ℂ)⁻¹ • chainPosState A hN)
        rw [norm_sum_pairFamilyVector ω hω α hα, hpos, mul_one] at h
        linarith
      exact ⟨hu, hprep.exists_isMeasurementConversion (coe_ne_zero_of_norm_eq_one hu),
        one_sub_norm_inner_self_le hδ hu⟩
    rcases Nat.lt_or_ge d 2 with hd | hd
    · refine ⟨0, fun b M _ ℓ N _ hN A q δ _ _ hA => ?_⟩
      obtain ⟨h₁, h₂, h₃⟩ := exact hA (isPreparedInDepth_zero_of_le_one (by omega) _)
      exact ⟨_, 0, h₁, h₂, h₃, fun _ => Nat.zero_le _⟩
    · rcases Nat.eq_zero_or_pos D with rfl | hD
      · refine ⟨0, fun b M _ ℓ N _ hN A q δ _ _ hA => absurd ?_ hA.1⟩
        ext σ
        simp [chainState, MPSChainTensor.coeff, Matrix.trace]
      · obtain ⟨s, Ct, hCt⟩ :=
          exists_isMeasurementConversion_tree_of_isCoherentPairApproximable d D hd hD
        obtain ⟨C₁, hC₁⟩ := exists_coherentPairPreparation_uniform_labels d D hd hD
        obtain ⟨Ce, hCe⟩ := exists_isPreparedInDepth_normalizedChainState d D (by omega)
        refine ⟨Ct + C₁ * (8 * s), fun b M _ ℓ N _ hN A q δ hℓq hℓ2q hA => ?_⟩
        by_cases hqs : 4 * s ≤ q
        · obtain ⟨ψ, hψ, hprep, herr⟩ := hCt b ℓ hN A q δ hqs hℓq hℓ2q hA
          exact ⟨ψ, _, hψ, hprep, herr, fun _ =>
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)⟩
        by_cases hℓ : ∀ k, 2 * Nat.clog d D ≤ ℓ k
        · obtain ⟨ψ, hψ, ⟨T₁, T₂, hT, v, hconv⟩, herr⟩ :=
            hC₁ b ℓ hN A (2 * q) δ hℓ hℓ2q hA
          refine ⟨ψ, C₁ * (2 * q), hψ, ⟨v, hconv.isMeasurementConversion.mono hT⟩, herr,
            fun _ => ?_⟩
          calc C₁ * (2 * q) ≤ C₁ * (8 * s) := Nat.mul_le_mul_left _ (by omega)
            _ ≤ (Ct + C₁ * (8 * s)) * 1 := by omega
            _ ≤ (Ct + C₁ * (8 * s)) * (Nat.log 2 q + 1) := Nat.mul_le_mul_left _ (by omega)
        · obtain ⟨T, -, hprep⟩ := hCe N A hA.1
          obtain ⟨h₁, h₂, h₃⟩ := exact hA hprep
          exact ⟨_, T, h₁, h₂, h₃, fun h => absurd h hℓ⟩
  obtain ⟨C, hC⟩ := key
  choose ψ T hψ hprep herr hT using fun n =>
    hC (b n) (ℓ n) (hN n) (A n) (q n) (δ n) (fun k => (hblock n k).1)
      (fun k => (hblock n k).2) (happrox n)
  refine ⟨ψ, T, fun n => ⟨hψ n, hprep n, herr n⟩, ?_, ?_⟩
  · refine squeeze_zero (fun n => ?_) herr hδ
    have hu : ‖(‖chainState (A n)‖ : ℂ)⁻¹ • chainState (A n)‖ = 1 :=
      norm_smul_inv_norm (happrox n).1
    have h := norm_inner_le_norm (𝕜 := ℂ) (ψ n)
      ((‖chainState (A n)‖ : ℂ)⁻¹ • chainState (A n))
    rw [hψ n, hu, mul_one] at h
    exact sub_nonneg.mpr h
  · -- `log₂ q n + 1 = O(log log n)`, since `q n ≤ K log (n + 1)` eventually.
    obtain ⟨c, -, hcw⟩ := hq.exists_pos
    set K := max c 1
    have hK1 : 1 ≤ K := le_max_right _ _
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hll : Filter.Tendsto (fun n : ℕ => Real.log (Real.log ((n + 1 : ℕ) : ℝ)))
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
    refine Asymptotics.IsBigO.of_bound (C * ((Real.log K + 1) / Real.log 2 + 1)) ?_
    filter_upwards [hlower, hcw.bound, hll.eventually_ge_atTop 1] with n hn hqn hlln
    set L := Real.log ((n + 1 : ℕ) : ℝ) with hLdef
    have hL0 : 0 ≤ L := Real.log_natCast_nonneg _
    have hL1 : 1 ≤ L := by
      by_contra hlt
      have := Real.log_nonpos hL0 (le_of_lt (not_le.mp hlt))
      linarith
    have hqK : (q n : ℝ) ≤ K * L := by
      rw [Real.norm_natCast, Real.norm_of_nonneg hL0] at hqn
      exact hqn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0)
    have hlogq : Real.log (q n) ≤ Real.log K + Real.log L := by
      rcases Nat.eq_zero_or_pos (q n) with h0 | h0
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact add_nonneg hlogK (Real.log_nonneg hL1)
      · rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by exact_mod_cast h0) hqK
    have hnat : (Nat.log 2 (q n) : ℝ) ≤ Real.log (q n) / Real.log 2 := by
      have := Real.natLog_le_logb (q n) 2
      simpa only [Real.logb, Nat.cast_ofNat] using this
    have hTn : (T n : ℝ) ≤ C * ((Nat.log 2 (q n) : ℝ) + 1) := by exact_mod_cast hT n hn
    rw [Real.norm_natCast, Real.norm_of_nonneg (by linarith)]
    calc (T n : ℝ) ≤ C * ((Nat.log 2 (q n) : ℝ) + 1) := hTn
      _ ≤ C * ((Real.log K + Real.log L) / Real.log 2 + 1) := by
        gcongr
        exact hnat.trans (div_le_div_of_nonneg_right hlogq h2.le)
      _ ≤ C * ((Real.log K + 1) / Real.log 2 + 1) * Real.log L := by
        rw [mul_assoc]
        gcongr
        rw [add_mul, div_mul_eq_mul_div, add_mul, one_mul]
        gcongr
        exact le_mul_of_one_le_right hlogK hlln

end MPSPreparation
