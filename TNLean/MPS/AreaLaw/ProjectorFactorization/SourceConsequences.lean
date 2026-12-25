/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.RelativeEntropyGain
public import TNLean.MPS.Tensor.VaryingBond.SequentialTruncation
import TNLean.MPS.AreaLaw.ProjectorFactorization.PrintedAreaLawSource
import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.RenyiBootstrapLemma
import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.MPSGroundState
import QICLean.ManyBody.Entropy.RegionEntropyInequalities
import TNLean.MPS.AreaLaw.ProjectorFactorization.SchmidtTail.ChainBootstrap

/-!
# Consequences of Hastings' area law at a common source length

Put `s = max (80 * (chainLRVelocity R J - 1) / Δ) 80` and `ξ' = 6s`.
The physical Lieb–Robinson velocity is proportional to the interaction strength `J`,
and its decay length is numerical. Lemma 1, the bootstrap bounds, the entropy gain,
and the matrix product state approximation below all use this same pair.
In particular, the matrix product state threshold uses the printed entropy bound
`c₀ ξ' log ξ' log q 2^(ξ' log q)`.

Source: Hastings, arXiv:0705.2024v4, lines 96–144, 234–267, 280–410,
413–503 and 505–557.

**Local fix (Lieb–Robinson convention):** the time-cone bound is read as
`exp(-d/ξ_C)` for `|t| ≤ d/v`, as recorded in
`docs/paper-gaps/hastings07_lemma1_decay_length.tex`.

**Local fix (explicit constants):** the entropy gain uses `2 C₁` and
`relentConst`, and the squared matrix product state error has `exp(2/ξ')`.
See `docs/paper-gaps/hastings07_relent_constants.tex`,
`docs/paper-gaps/hastings07_mps_error_measure.tex`, and
<https://sirui-lu.com/QICLean/paper-gaps/hastings07_schmidt_tail_constant.pdf>.
-/

@[expose] public section

open ManyBody (interval ChainInteraction)
open ManyBody (cutMatrix)

namespace TNLean.MPS.AreaLaw

open Hastings Matrix Real

open ManyBody (IsGapped groundSpace)
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-- Lemma 2 at the length of the order-`J` source pair.
Hastings, arXiv:0705.2024v4, lines 280–311. -/
theorem exists_entropy_le_of_overlap_schmidtRank_mixture_source (R : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {J ΔE : ℝ}, 0 ≤ J → 0 < ΔE →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ ΔE →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ (j : ℕ) {k r : ℕ}, 1 ≤ k → ∀ (w : Fin r → ℝ)
        (ψ : Fin r → EuclideanSpace ℂ (Fin L → Fin q)), (∀ i, 0 ≤ w i) →
        (∀ i, (cutMatrix (interval L 0 j) (ψ i)).rank ≤ k) →
        ∑ i, w i * ‖ψ i‖ ^ 2 = 1 →
        ∀ {P : ℝ}, 0 < P → ∑ i, w i * ‖⟪ψ i, Ω⟫_ℂ‖ ^ 2 = P →
        ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j) ≤
          Real.log k + 6 * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) *
            Real.log
              (2 * (K * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) ^ 3) ^ 2 / P) *
              Real.log q +
            Entropy.tailEntropyRemainder
              (6 * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80)) q := by
  obtain ⟨K, -, hF⟩ := exists_projectorFactorization_source R
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  intro J ΔE hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan j k r hk w ψ hw hrank hnorm P hP hPdef
  have hs : 80 ≤ (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) := le_max_right _ _
  have hF' := hF hJ hΔ h hh hhJ hΩ hgap hspan j
  generalize max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80 = s at hs hF' ⊢
  have hs0 : 0 < s := by linarith only [hs]
  have hξ : 0 < 6 * s := by linarith only [hs0]
  have hC₁ : 1 ≤ max K 1 * s ^ 3 :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ (by linarith only [hs]))
  rcases lt_or_ge q 2 with hq | hq
  · -- For `q ≤ 1` the entropy vanishes and the right side is nonnegative.
    have hq1 : q = 1 := by have := NeZero.one_le (n := q); omega
    subst hq1
    refine (ManyBody.regionEntropy_le_card_mul_log hΩ _).trans ?_
    have hk0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    have hξ0 : 0 ≤ Real.log (6 * s / 2 + 1) := Real.log_nonneg (by linarith only [hs0])
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero, Entropy.tailEntropyRemainder,
      one_pow, sub_self, Real.log_zero, zero_add]
    linarith only [hk0, hξ0]
  · refine entropy_le_of_overlap_schmidtRank_mixture_of_isFactorizationAt hq hΩ j hξ hC₁
      (fun m _ ↦ ?_) hk w ψ hw hrank hnorm hP hPdef
    obtain ⟨OB, OL, OR, hFm⟩ := hF' m
    exact ⟨OB, OL, OR, hFm.mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hs0 3).le)
      (Real.exp_pos _).le)⟩

/-- The Rényi bootstrap bound for `0 < α < 1` at the same source pair.
Hastings, arXiv:0705.2024v4, lines 392–410. -/
theorem exists_renyiEntropy_le_of_overlap_schmidtRank_mixture_source (R : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {J ΔE : ℝ}, 0 ≤ J → 0 < ΔE →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ ΔE →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ {α : ℝ}, 0 < α → α < 1 →
      ((q : ℝ) ^ 2) ^ (1 - α) *
        Real.exp (-(2 * α / (6 * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80)))) < 1 →
      ∀ (j : ℕ) {k r : ℕ}, 1 ≤ k → ∀ (w : Fin r → ℝ)
        (ψ : Fin r → EuclideanSpace ℂ (Fin L → Fin q)), (∀ i, 0 ≤ w i) →
        (∀ i, (cutMatrix (interval L 0 j) (ψ i)).rank ≤ k) →
        ∑ i, w i * ‖ψ i‖ ^ 2 = 1 →
        ∀ {P : ℝ}, 0 < P → ∑ i, w i * ‖⟪ψ i, Ω⟫_ℂ‖ ^ 2 = P →
        renyiEntropy (cutMatrix (interval L 0 j) Ω * (cutMatrix (interval L 0 j) Ω)ᴴ)
            (posSemidef_self_mul_conjTranspose (cutMatrix (interval L 0 j) Ω)).isHermitian α ≤
          Real.log k + 6 * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) *
            Real.log
              (2 * (K * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) ^ 3) ^ 2 / P) *
              Real.log q +
            4 * Real.log q -
            Real.log (1 - ((q : ℝ) ^ 2) ^ (1 - α) *
              Real.exp
                (-(2 * α / (6 * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80))))) /
              (1 - α) := by
  obtain ⟨K, -, hF⟩ := exists_projectorFactorization_source R
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  intro J ΔE hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan α hα0 hα1 hconv j k r hk w ψ hw hrank
      hnorm P hP hPdef
  have hs : 80 ≤ (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) := le_max_right _ _
  have hF' := hF hJ hΔ h hh hhJ hΩ hgap hspan j
  generalize max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80 = s at hs hF' hconv ⊢
  have hs0 : 0 < s := by linarith only [hs]
  have hξ : 0 < 6 * s := by linarith only [hs0]
  have hC₁ : 1 ≤ max K 1 * s ^ 3 :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ (by linarith only [hs]))
  rcases lt_or_ge q 2 with hq | hq
  · -- For `q = 1` the Rényi entropy is at most zero and the right side is nonnegative.
    have hq1 : q = 1 := by have := NeZero.one_le (n := q); omega
    subst hq1
    refine (renyiEntropy_cutMatrix_nonpos_of_one hΩ j hα0 hα1).trans ?_
    have hk0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
    simp only [Nat.cast_one, one_pow, Real.one_rpow, one_mul, Real.log_one, mul_zero,
      add_zero] at hconv ⊢
    have hx0 := Real.exp_pos (-(2 * α / (6 * s)))
    have hlog : Real.log (1 - Real.exp (-(2 * α / (6 * s)))) ≤ 0 :=
      Real.log_nonpos (by linarith only [hconv]) (by linarith only [hx0])
    have h2 : Real.log (1 - Real.exp (-(2 * α / (6 * s)))) / (1 - α) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlog (by linarith only [hα1])
    linarith only [hk0, h2]
  · exact renyiEntropy_le_of_overlap_schmidtRank_mixture_of_isFactorizationAt hq hΩ j hξ hC₁
      hα0 hα1 hconv (fun m _ ↦ by
        obtain ⟨OB, OL, OR, hFm⟩ := hF' m
        exact ⟨OB, OL, OR, hFm.mono (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hs0 3).le)
          (Real.exp_pos _).le)⟩) hk w ψ hw hrank hnorm hP hPdef

/-- The Rényi bootstrap bound for `α > 1` at the same source pair.
Hastings, arXiv:0705.2024v4, lines 392–410. -/
theorem exists_renyiEntropy_le_of_overlap_schmidtRank_mixture_of_one_lt_source (R : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {J ΔE : ℝ}, 0 ≤ J → 0 < ΔE →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ ΔE →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ {α : ℝ}, 1 < α →
      ∀ (j : ℕ) {k r : ℕ}, 1 ≤ k → ∀ (w : Fin r → ℝ)
        (ψ : Fin r → EuclideanSpace ℂ (Fin L → Fin q)), (∀ i, 0 ≤ w i) →
        (∀ i, (cutMatrix (interval L 0 j) (ψ i)).rank ≤ k) →
        ∑ i, w i * ‖ψ i‖ ^ 2 = 1 →
        ∀ {P : ℝ}, 0 < P → ∑ i, w i * ‖⟪ψ i, Ω⟫_ℂ‖ ^ 2 = P →
        renyiEntropy (cutMatrix (interval L 0 j) Ω * (cutMatrix (interval L 0 j) Ω)ᴴ)
            (posSemidef_self_mul_conjTranspose (cutMatrix (interval L 0 j) Ω)).isHermitian α ≤
          Real.log k + 6 * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) *
            Real.log
              (2 * (K * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) ^ 3) ^ 2 / P) *
              Real.log q +
            Entropy.tailEntropyRemainder
              (6 * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80)) q := by
  obtain ⟨K, hK, hL2⟩ := exists_entropy_le_of_overlap_schmidtRank_mixture_source R
  refine ⟨K, hK, ?_⟩
  intro J ΔE hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan α hα j k r hk w ψ hw hrank hnorm P hP hPdef
  exact (renyiEntropy_cutMatrix_le_regionEntropy_of_one_lt hΩ j hα).trans
    (hL2 hJ hΔ h hh hhJ hΩ hgap hspan j hk w ψ hw hrank hnorm hP hPdef)

namespace Hastings

/-- The entropy gain at the same source pair, with the explicit constants of
`docs/paper-gaps/hastings07_relent_constants.tex`.
Hastings, arXiv:0705.2024v4, eq. `relent`, lines 234–242 and 413–503. -/
theorem exists_relent_of_isGapped_source (R : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {J ΔE : ℝ}, 0 ≤ J → 0 < ΔE →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ ΔE →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ c l : ℕ, c + l ≤ L →
      (l + 6 * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) *
          Real.log (K * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) ^ 3)) * Real.log q +
          Entropy.tailEntropyRemainder
            (6 * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80)) q ≤
        ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 c) →
      ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L (c - l) (c + l)) ≤
        ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L (c - l) c) +
          ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L c (c + l)) -
          (1 - 2 * ((2 * (K * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) ^ 3)) *
            Real.exp (-(l / (6 * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80)))))) *
            (l / (6 * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80))) +
          Real.log
            (2 * (K * (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) ^ 3)) +
            relentConst := by
  obtain ⟨K₀, hK₀, hF⟩ := exists_projectorFactorization_source R
  refine ⟨K₀ + 1, le_add_of_nonneg_left hK₀, ?_⟩
  intro J ΔE hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan c l hcl hS
  have hζ8 : 80 ≤ (max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80) := le_max_right _ _
  have hF' := hF hJ hΔ h hh hhJ hΩ hgap hspan c
  generalize max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80 = s at hζ8 hF' hS ⊢
  have hξ : 0 < 6 * s := by linarith only [hζ8]
  have hpow : 1 ≤ s ^ 3 := one_le_pow₀ (by linarith only [hζ8])
  have hC₁ : 1 ≤ (K₀ + 1) * s ^ 3 := by
    nlinarith only [hK₀, hpow]
  rcases lt_or_ge q 2 with hq | hq
  · -- For `q = 1` the window condition fails: the entropy vanishes and `F(ξ', 1) > 0`.
    have hq1 : q = 1 := by have := NeZero.one_le (n := q); omega
    subst hq1
    have hS0 := ManyBody.regionEntropy_le_card_mul_log hΩ (interval L 0 c)
    have hξ0 : 0 ≤ Real.log (6 * s / 2 + 1) := Real.log_nonneg (by linarith only [hζ8])
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Entropy.tailEntropyRemainder,
      one_pow, sub_self, Real.log_zero, add_zero] at hS hS0
    exfalso
    linarith only [hS, hS0, hξ0]
  refine relent_of_projectorFactorization_of_le_entropy hq hΩ hcl hξ hC₁ (fun m _ ↦ ?_) hS
  obtain ⟨OB, OL, OR, hFm⟩ := hF' m
  refine ⟨OB, OL, OR, hFm.mono (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)⟩
  linarith only [hC₁, hpow]


/-- Matrix product state approximation with the printed entropy threshold and the
same order-`J` Lieb–Robinson pair as Lemma 1. Hastings, arXiv:0705.2024v4,
lines 130–144 and 505–557. The squared error and the factor `exp(2/ξ')`
have the local corrections described in the module docstring. -/
theorem exists_isOpenMPS_norm_sub_sq_le_of_isGapped_source (R : ℕ) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 ≤ K ∧ ∀ {J ΔE : ℝ}, 0 ≤ J → 0 < ΔE →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ ΔE →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      let s := max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80
      let ξ' := 6 * s
      let C₁ := max (K * s ^ 3) 1
      let Smax := c₀ * ξ' * log ξ' * log q * (2 : ℝ) ^ (ξ' * log q)
      ∀ {k' : ℕ}, ⌈exp (2 * Smax) / 2⌉₊ ≤ k' →
        let k₀ := ⌈exp (2 * Smax) / 2⌉₊
        let P : ∀ k : ℕ, LeftBlockMatrix L q k := fun k ↦
          (ManyBody.regionState_isHermitian (X := fun _ ↦ Fin q) (interval L 0 k)
            Ω).leadingEigenprojection k'
        let Φ := sequentialTruncation P (L - 1) Ω
        IsOpenMPS L q k' (fun x ↦ Φ x) ∧
          ‖Φ - Ω‖ ^ 2 ≤ ((L - 1 : ℕ) : ℝ) *
            (4 * C₁ ^ 2 * exp (2 / ξ') *
              ((k' : ℝ) / k₀) ^ (-1 / (ξ' * log q))) := by
  obtain ⟨c₀, hc₀, hS⟩ := exists_regionEntropy_prefix_le_source R
  obtain ⟨K, hK, hF⟩ := exists_projectorFactorization_source R
  refine ⟨c₀, K, hc₀, hK, ?_⟩
  intro J ΔE hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan s ξ' C₁ Smax k' hk'
  have hs : 80 ≤ s := le_max_right _ _
  have hξ : 0 < ξ' := mul_pos (by norm_num) (by linarith only [hs])
  refine isOpenMPS_norm_sub_sq_le_of_isFactorizationAt_of_entropy hΩ hξ
    (fun j _ m _ ↦ ?_) (fun j _ ↦ ?_) hk'
  · obtain ⟨OB, OL, OR, hfac⟩ := hF hJ hΔ h hh hhJ hΩ hgap hspan j m
    exact ⟨OB, OL, OR, hfac.mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)⟩
  · have hj := hS hJ hΔ h hh hhJ hΩ hgap hspan j
    calc exp (2 * ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 j)) / 2
        ≤ exp (2 * Smax) / 2 :=
          div_le_div_of_nonneg_right
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj zero_le_two)) zero_le_two
      _ ≤ ⌈exp (2 * Smax) / 2⌉₊ := Nat.le_ceil _

end Hastings

end TNLean.MPS.AreaLaw
