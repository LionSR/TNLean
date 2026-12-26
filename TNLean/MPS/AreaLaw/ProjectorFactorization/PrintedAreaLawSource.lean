/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.LemmaOneConstant
public import QICLean.Analysis.Norm.MatrixL2Contraction
import TNLean.MPS.AreaLaw.ProjectorFactorization.LiebRobinson
import TNLean.MPS.AreaLaw.ProjectorFactorization.AreaLaw
import QICLean.Channel.Schmidt.Decomposition
import QICLean.Analysis.Norm.MatrixOperatorSpace
import QICLean.ManyBody.Entropy.RegionEntropyInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.Analysis.Norm.ApproximateProjector
import QICLean.Analysis.Norm.ContractionChain
import QICLean.Analysis.Norm.KroneckerOperatorNorm
import QICLean.Analysis.Norm.L2OpNormReindex
import QICLean.Analysis.Norm.RootChannel
import QICLean.ManyBody.Entropy.Filter.Stationarity

/-!
# Hastings' entropy bound with an interaction-proportional velocity

Choose the Lieb–Robinson pair `v = 40 c_R J`, `ξ_C = 80`, where
`c_R = 2(R+1)2^(2R+1)exp(2R)`. Its length `s = max(2v/Δ, ξ_C)` is at least twice
the factorization length. The corrected doubling argument therefore gives
the printed entropy bound at `ξ' = 6s`, with a constant depending only on the range.

**Local fix (length convention):** the pair uses decay `exp(-d/ξ_C)` and time bound
`|t| ≤ d/v`, as documented in `docs/paper-gaps/hastings07_lemma1_decay_length.tex`.
The correction to the fixed-length iteration remains recorded in
`docs/paper-gaps/hastings07_doubling_constants.tex`.

**Local fix (positivity at fixed length):** the appendix gives a contraction and
the note added gives a positive semidefinite contraction with a weaker decay
rate at the original length. At the enlarged source length the positive version
has the rate of Lemma 1. Mixing each factor with a small identity term gives
strict positivity. See `docs/paper-gaps/hastings07_lemma1_positivity_rate.tex`.

Source: Hastings, arXiv:0705.2024v4, eq. `lrb`, lines 96–112, and the main theorem,
eqs. `entbd` and `smd`, lines 124–144.

It also contains the following results.

* `TNLean.MPS.AreaLaw.Hastings.exists_regionEntropy_prefix_le_printed`: the entropy bound for an
  enlarged Lieb–Robinson length.
-/

@[expose] public section

section PrintedAreaLaw

/-!
## The entropy bound for an enlarged Lieb–Robinson length

The corrected doubling argument has exponential factor `2^(2ξ' log D)` at a fixed
factorization length `ξ'`. The source chooses a Lieb–Robinson velocity and length
existentially. Enlarging that length by a factor of two therefore recovers the
printed form `c₀ ξ' log ξ' log D 2^(ξ' log D)`.

The correction to the fixed-length iteration remains the one recorded in
`docs/paper-gaps/hastings07_doubling_constants.tex`.

Source: Hastings, arXiv:0705.2024v4, main theorem, eqs. `entbd` and `smd`,
lines 124–144, and the doubling iteration, lines 197–231.
-/

open scoped Matrix.Norms.L2Operator

open ManyBody (interval ChainInteraction)

namespace TNLean.MPS.AreaLaw.Hastings

open Real

open ManyBody (IsGapped groundSpace)

/-- The remainder in the bootstrap entropy estimate is bounded uniformly in the
local dimension. Hastings, arXiv:0705.2024v4, Lemma 2, lines 280–390. -/
private theorem bootstrapRemainder_le_log_product {ξ : ℝ} {q : ℕ}
    (hξ : 4 ≤ ξ) (hq : 2 ≤ q) :
    Entropy.tailEntropyRemainder ξ q ≤ 8 * ξ * log ξ * log q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogq : (1 / 2 : ℝ) ≤ log q :=
    (by linarith only [log_two_gt_d9] : (1 / 2 : ℝ) ≤ log 2).trans
      (log_le_log (by norm_num) hq')
  have hlogξ : 1 ≤ log ξ := by
    have h4 : log (4 : ℝ) = 2 * log 2 := by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, Nat.cast_ofNat] using log_pow (2 : ℝ) 2
    have := log_le_log (by norm_num : (0 : ℝ) < 4) hξ
    linarith only [this, h4, log_two_gt_d9]
  have hsq : log ((q : ℝ) ^ 2 - 1) ≤ 2 * log q :=
    (log_le_log (by nlinarith only [hq'] : (0 : ℝ) < (q : ℝ) ^ 2 - 1)
      (sub_le_self _ zero_le_one)).trans_eq
      (log_pow _ _)
  have hshort : log (ξ / 2 + 1) ≤ ξ :=
    (log_le_self (by linarith only [hξ])).trans (by linarith only [hξ])
  have hprod : ξ ≤ 2 * ξ * log q := by
    have := mul_le_mul_of_nonneg_left hlogq (by linarith only [hξ] : 0 ≤ ξ)
    linarith only [this]
  have hlogprod : ξ * log q ≤ ξ * log ξ * log q := by
    have := mul_le_mul_of_nonneg_right hlogξ
      (mul_nonneg (by linarith only [hξ] : 0 ≤ ξ) (by linarith only [hlogq] : 0 ≤ log q))
    linarith only [this]
  have h6 : 6 * log q ≤ 3 / 2 * ξ * log q := by
    have := mul_le_mul_of_nonneg_right hξ (by linarith only [hlogq] : 0 ≤ log q)
    linarith only [this]
  unfold Entropy.tailEntropyRemainder
  linarith only [hsq, hshort, hprod, hlogprod, h6, hξ]

/-- A polynomial factorization constant gives the printed entropy-bound shape
after doubling the length. Hastings, arXiv:0705.2024v4, eq. `smd`, lines 134–142. -/
private theorem areaLawBound_le_log_product {ξ C a : ℝ} {q : ℕ}
    (hξ : 4 ≤ ξ) (hC : 1 ≤ C) (ha : 0 ≤ a) (hlogC : log C ≤ a * log ξ)
    (hq : 2 ≤ q) :
    areaLawBound ξ C q ≤
      (6 * (2 * a + 5) * (2 : ℝ) ^ (9 / log 2 + 1) + 2 * a + 20) *
        ξ * log ξ * log q * (2 : ℝ) ^ (2 * (ξ * log q)) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogξ : 1 ≤ log ξ := by
    calc
      1 = log (exp 1) := (log_exp _).symm
      _ ≤ log ξ := log_le_log (exp_pos _) (by linarith only [hξ, exp_one_lt_d9])
  have hlog4C : log (4 * C) ≤ (a + 1) * log ξ := by
    rw [log_mul (by norm_num) (by linarith only [hC])]
    have := log_le_log (by norm_num : (0 : ℝ) < 4) hξ
    linarith only [this, hlogC]
  have hξlog : 1 ≤ ξ * log ξ := by
    have := mul_le_mul_of_nonneg_left hlogξ (by linarith only [hξ] : 0 ≤ ξ)
    linarith only [this, hξ]
  have hstart : doublingStartLength ξ (2 * C) + 1 ≤ (2 * a + 5) * ξ * log ξ := by
    unfold doublingStartLength
    rw [show 2 * (2 * C) = 4 * C by ring]
    have hm := mul_le_mul_of_nonneg_left hlog4C (by linarith only [hξ] : 0 ≤ 2 * ξ)
    linarith only [hm, hξlog]
  have hlogq : 0 ≤ log q := log_nonneg (by linarith only [hq'])
  have hmax := maxEntropyBound_le_of_one_le (C₁ := 2 * C) (C₂ := relentConst)
    (D := (q : ℝ)) (by linarith only [hξ]) (by linarith only [hC])
    (by linarith only [hq']) (by norm_num [relentConst])
  have hmax' : maxEntropyBound ξ (2 * C) relentConst q ≤
      (6 * (2 * a + 5) * (2 : ℝ) ^ (9 / log 2 + 1)) *
        ξ * log ξ * log q * (2 : ℝ) ^ (2 * (ξ * log q)) := by
    simp only [relentConst, show (2 : ℝ) + 7 = 9 by norm_num] at hmax
    rw [rpow_add (by norm_num : (0 : ℝ) < 2)] at hmax
    refine hmax.trans ?_
    calc
      _ ≤ 6 * log q * ((2 * a + 5) * ξ * log ξ) *
          ((2 : ℝ) ^ (2 * (ξ * log q)) * (2 : ℝ) ^ (9 / log 2 + 1)) := by
        gcongr
      _ = _ := by ring
  have hcore : ξ * log C * log q ≤ a * ξ * log ξ * log q := by
    calc
      _ ≤ ξ * (a * log ξ) * log q := by gcongr
      _ = _ := by ring
  have hsmall : 2 * (ξ * log C * log q + Entropy.tailEntropyRemainder ξ q) + 3 * log q ≤
      (2 * a + 20) * ξ * log ξ * log q := by
    have h3 := mul_le_mul_of_nonneg_right hξlog hlogq
    have hF := bootstrapRemainder_le_log_product hξ hq
    linarith only [hcore, h3, hF, hlogq]
  have hpow : 1 ≤ (2 : ℝ) ^ (2 * (ξ * log q)) :=
    one_le_rpow (by norm_num) (mul_nonneg (by norm_num)
      (mul_nonneg (by linarith only [hξ]) hlogq))
  have hsmall' : 2 * (ξ * log C * log q + Entropy.tailEntropyRemainder ξ q) + 3 * log q ≤
      (2 * a + 20) * ξ * log ξ * log q * (2 : ℝ) ^ (2 * (ξ * log q)) :=
    hsmall.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow
        (show 0 ≤ (2 * a + 20) * ξ * log ξ * log q by positivity))
  linarith only [areaLawBound_le (by linarith only [hξ]) hC hq, hmax', hsmall']

/-- The product bound with the exponent `2 x l` is increasing up to any `y ≥ 2 x`, where
the exponent is `y l`. -/
private theorem log_product_mul_rpow_le {c x y l : ℝ} (hc : 0 ≤ c) (hx : 1 ≤ x)
    (hxy : 2 * x ≤ y) (hl : 0 ≤ l) :
    c * x * log x * l * (2 : ℝ) ^ (2 * (x * l)) ≤ c * y * log y * l * (2 : ℝ) ^ (y * l) := by
  have hle : x ≤ y := by linarith only [hx, hxy]
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hy0 : 0 ≤ y := hx0.trans hle
  have hlogx : 0 ≤ log x := log_nonneg hx
  have hlogy : 0 ≤ log y := log_nonneg (hx.trans hle)
  have hexponent : 2 * (x * l) ≤ y * l := by
    linarith only [mul_le_mul_of_nonneg_right hxy hl]
  have hpow := rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexponent
  gcongr

/-- The logarithm of a cubic factorization constant grows at most logarithmically
in the decay length. Hastings, arXiv:0705.2024v4, Lemma 1, lines 258–262. -/
private theorem log_max_cubic_le {K ζ ξ : ℝ} (hK : 0 ≤ K) (hζ : 0 ≤ ζ)
    (hξ : 4 ≤ ξ) (hζξ : ζ ≤ ξ) :
    log (max (K * ζ ^ 3) 1) ≤ (log (K + 1) + 3) * log ξ := by
  have hξ3 : 1 ≤ ξ ^ 3 := one_le_pow₀ (by linarith only [hξ])
  have hC : max (K * ζ ^ 3) 1 ≤ (K + 1) * ξ ^ 3 := by
    refine max_le ?_ (one_le_mul_of_one_le_of_one_le (by linarith only [hK]) hξ3)
    calc
      K * ζ ^ 3 ≤ K * ξ ^ 3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hζ hζξ 3) hK
      _ ≤ (K + 1) * ξ ^ 3 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (zero_le_one.trans hξ3)
  have hlog := log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hC
  rw [log_mul (by linarith only [hK]) (ne_of_gt (lt_of_lt_of_le zero_lt_one hξ3)),
    log_pow] at hlog
  have hlogξ : 1 ≤ log ξ := by
    calc
      1 = log (exp 1) := (log_exp _).symm
      _ ≤ log ξ := log_le_log (exp_pos _) (by linarith only [hξ, exp_one_lt_d9])
  have hm := mul_le_mul_of_nonneg_left hlogξ
    (log_nonneg (by linarith only [hK] : 1 ≤ K + 1))
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [hlog, hm]

/-- **Hastings' entropy bound for an enlarged length.** There is a constant `c₀ > 0`,
depending only on the interaction range, such that the entropy of every initial segment
is at most `c₀ ξ' log ξ' log q 2^(ξ' log q)` whenever `ξ' = 6s` and
`s ≥ 2 lemmaOneEndpointLength R J Δ`. For nearest-neighbour interactions the constant
is numerical. Hastings, arXiv:0705.2024v4, main theorem, eqs. `entbd` and `smd`,
lines 124–144. The larger length absorbs the corrected fixed-length doubling exponent. -/
theorem exists_regionEntropy_prefix_le_printed (R : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {J Δ : ℝ}, 0 ≤ J → 0 < Δ →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ s : ℝ, 2 * lemmaOneEndpointLength R J Δ ≤ s → ∀ i : ℕ,
        ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 i) ≤
          c₀ * (6 * s) * log (6 * s) * log q * (2 : ℝ) ^ ((6 * s) * log q) := by
  obtain ⟨K, hK, hbound⟩ := exists_regionEntropy_prefix_le R
  let a := log (K + 1) + 3
  have ha : 0 ≤ a := by
    have := log_nonneg (by linarith only [hK] : 1 ≤ K + 1)
    dsimp only [a]
    linarith only [this]
  let c₀ := 6 * (2 * a + 5) * (2 : ℝ) ^ (9 / log 2 + 1) + 2 * a + 20
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  refine ⟨c₀, hc₀, ?_⟩
  intro J Δ hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan s hs i
  by_cases hq : 2 ≤ q
  · let ζ := lemmaOneEndpointLength R J Δ
    have hζ : 20 ≤ ζ := by
      dsimp only [ζ]
      rw [lemmaOneEndpointLength_eq]
      have h16 := (sixteen_le_lemmaOneLength_and_le R (div_nonneg hJ hΔ.le)).1
      linarith only [h16]
    have hξ : 4 ≤ 6 * ζ := by linarith only [hζ]
    have hscalar := areaLawBound_le_log_product hξ (le_max_right (K * ζ ^ 3) 1) ha
      (log_max_cubic_le hK (by linarith only [hζ]) hξ (by linarith only [hζ])) hq
    change 2 * ζ ≤ s at hs
    have hlogq : 0 ≤ log q := log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    refine (hbound hJ hΔ h hh hhJ hΩ hgap hspan i).trans (hscalar.trans ?_)
    change c₀ * (6 * ζ) * log (6 * ζ) * log q * (2 : ℝ) ^ (2 * (6 * ζ * log q)) ≤ _
    exact log_product_mul_rpow_le hc₀.le (by linarith only [hξ]) (by linarith only [hs]) hlogq
  · have hq1 : q = 1 := by have := NeZero.one_le (n := q); omega
    subst q
    simpa only [Nat.cast_one, log_one, mul_zero, zero_mul] using
      ManyBody.regionEntropy_le_card_mul_log hΩ (interval L 0 i)

end TNLean.MPS.AreaLaw.Hastings

end PrintedAreaLaw

section PrintedAreaLawSource

open ManyBody (interval ChainInteraction)

open scoped ComplexOrder Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace)

namespace TNLean.MPS.AreaLaw

/-- The source Lieb–Robinson pair has velocity `40c_RJ`, length `80`, and numerical
prefactor `4`. Both observable supports are arbitrary finite sets.
Hastings, arXiv:0705.2024v4, eq. `lrb`, lines 96–112. -/
theorem _root_.ManyBody.ChainInteraction.norm_heisenberg_commutator_le_hastings_source
    {L q R : ℕ} {J : ℝ} (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian)
        (hhJ : ∀ X, ‖h.term X‖ ≤ J) (hJ : 0 < J)
    (X Y : Finset (Fin L)) {A B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hA : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) A X)
    (hB : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) B Y)
    (d : ℕ) (hd : ∀ x ∈ X, ∀ y ∈ Y, d ≤ Nat.dist x.val y.val)
    (t : ℝ) (ht : |t| ≤ d / (40 * (chainLRVelocity R J - 1))) :
    ‖ManyBody.heisenbergEvolution h.hamiltonian t A * B -
        B * ManyBody.heisenbergEvolution h.hamiltonian t A‖ ≤
      4 * (X.card : ℝ) * ‖A‖ * ‖B‖ * Real.exp (-(d / 80)) := by
  have hw := chainLRVelocity_sub_one_pos R hJ
  exact h.norm_heisenberg_commutator_le_hastings hh hhJ
    (mul_pos (by norm_num) hw) (by linarith only [hw]) (by norm_num) X Y hA hB d hd t ht

/-- **The positive factorization at an admissible source length.** With velocity
`v = 40(chainLRVelocity R J - 1)` and `s = max(2v/Δ,80)`, the positive boundary factor
has error at most `K s³ exp(-l/(6s))`, with `K` depending only on the interaction range.
Hastings, arXiv:0705.2024v4, Lemma 1, lines 246–267, and the note added, lines 912–1003,
with the positivity correction of the module docstring. -/
theorem exists_projectorFactorization_posSemidef_source (R : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {J Δ : ℝ}, 0 ≤ J → 0 < Δ →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      let s := max (2 * (40 * (chainLRVelocity R J - 1)) / Δ) 80
      ∀ c l : ℕ, ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
        OB.PosSemidef ∧ Hastings.IsFactorizationAt Ω c l
          (K * s ^ 3 * Real.exp (-(l / (6 * s)))) OB OL OR := by
  obtain ⟨K, hK, hbound⟩ := exists_projectorFactorization_posSemidef_endpoint R
  refine ⟨K, hK, ?_⟩
  intro J Δ hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan s c l
  obtain ⟨OB, OL, OR, hOB, hfac⟩ := hbound hJ hΔ h hh hhJ hΩ hgap hspan c l
  refine ⟨OB, OL, OR, hOB, hfac.mono ?_⟩
  have hs : 2 * lemmaOneEndpointLength R J Δ ≤ s :=
    two_mul_lemmaOneEndpointLength_le_sourceLength R hJ hΔ
  have hζ : 0 < lemmaOneEndpointLength R J Δ := by
    rw [lemmaOneEndpointLength_eq_sourceLength R J hΔ]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_right _ _)
  have hpow := pow_le_pow_left₀ hζ.le
    (show lemmaOneEndpointLength R J Δ ≤ s by linarith only [hs, hζ]) 3
  have hdecay := Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_left (Nat.cast_nonneg l)
      (show 0 < 2 * (6 * lemmaOneEndpointLength R J Δ) by positivity)
      (show 2 * (6 * lemmaOneEndpointLength R J Δ) ≤ 6 * s by linarith only [hs])))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hK) hdecay (Real.exp_pos _).le
    (mul_nonneg hK (pow_nonneg (by linarith only [hs, hζ]) _))

section StrictPositiveFactorization

open Matrix
open scoped MatrixOrder

private theorem exists_posDef_supported_approximation {L q : ℕ}
    {X : Finset (Fin L)} {A : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ}
    (hA : A.PosSemidef) (hA1 : ‖A‖ ≤ 1) (hAX : ManyBody.IsSupportedOn A X)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ B : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      B.PosDef ∧ ‖B‖ ≤ 1 ∧ ManyBody.IsSupportedOn B X ∧ ‖B - A‖ ≤ 2 * t := by
  let I : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ := 1
  let B := (1 - t) • A + t • I
  have hI : I.PosDef := PosDef.one
  have hI1 : ‖I‖ ≤ 1 := (IsStarProjection.one _).norm_le
  have ht0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hB : B.PosDef := by
    dsimp only [B]
    rw [add_comm]
    exact (hI.smul ht).add_posSemidef (hA.smul ht0)
  refine ⟨B, hB, ?_, ?_, ?_⟩
  · calc
      ‖B‖ ≤ ‖(1 - t) • A‖ + ‖t • I‖ := norm_add_le _ _
      _ = (1 - t) * ‖A‖ + t * ‖I‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht.le]
      _ ≤ (1 - t) * 1 + t * 1 := by gcongr
      _ = 1 := by ring
  · change B ∈ ManyBody.supportedOperators (fun _ : Fin L ↦ Fin q) X
    dsimp only [B, I]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact add_mem (Subalgebra.smul_mem _ hAX _) (Subalgebra.smul_mem _ (one_mem _) _)
  · have hB : B - A = t • (I - A) := by
      dsimp only [B]
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [hB, norm_smul, Real.norm_of_nonneg ht.le, mul_comm 2 t]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith only [hI1, hA1])) ht.le

/-- **Hastings' Lemma 1 with strictly positive factors.** Take the admissible
Lieb–Robinson pair from `ManyBody.ChainInteraction.norm_heisenberg_commutator_le_hastings_source`.
The factors are strictly positive contractions with the prescribed supports
and with error at most `K s³ exp(-l/(6s))`, where `s = max(2v/Δ,80)` and
`K` depends only on the range.

Hastings, arXiv:0705.2024v4, Lemma 1, lines 246–267. The choice of an
enlarged Lieb–Robinson length and the strict positivity perturbation are
documented in `docs/paper-gaps/hastings07_lemma1_positivity_rate.tex`. -/
theorem exists_projectorFactorization_posDef_source (R : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {J Δ : ℝ}, 0 ≤ J → 0 < Δ →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      let s := max (2 * (40 * (chainLRVelocity R J - 1)) / Δ) 80
      ∀ c l : ℕ, ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
        OB.PosDef ∧ OL.PosDef ∧ OR.PosDef ∧ ‖OB‖ ≤ 1 ∧ ‖OL‖ ≤ 1 ∧ ‖OR‖ ≤ 1 ∧
        ManyBody.IsSupportedOn OB (interval L (c - l) (c + l)) ∧
        ManyBody.IsSupportedOn OL (interval L 0 c) ∧
        ManyBody.IsSupportedOn OR (interval L 0 c)ᶜ ∧
        ‖OB * OL * OR - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤
          K * s ^ 3 * Real.exp (-(l / (6 * s))) := by
  obtain ⟨K, hK, hfac⟩ := exists_projectorFactorization_posSemidef_source R
  refine ⟨K + 6, by positivity, ?_⟩
  intro J Δ hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan s c l
  obtain ⟨OB, OL, OR, hB, hL, hR, -, hB1, hBs, hLs, hRs, herr⟩ :=
    hfac hJ hΔ h hh hhJ hΩ hgap hspan c l
  let t := Real.exp (-((l : ℝ) / (6 * s)))
  have hs : (80 : ℝ) ≤ s := le_max_right _ _
  have hs0 : 0 < s := by linarith only [hs]
  have ht : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) (by positivity)))
  obtain ⟨B, hBpos, hBn, hBs', hBerr⟩ := exists_posDef_supported_approximation hB hB1 hBs ht ht1
  obtain ⟨A, hApos, hAn, hAs, hAerr⟩ :=
    exists_posDef_supported_approximation (nonneg_iff_posSemidef.mp hL.nonneg) hL.norm_le hLs ht ht1
  obtain ⟨D, hDpos, hDn, hDs, hDerr⟩ :=
    exists_posDef_supported_approximation (nonneg_iff_posSemidef.mp hR.nonneg) hR.norm_le hRs ht ht1
  refine ⟨B, A, D, hBpos, hApos, hDpos, hBn, hAn, hDn, hBs', hAs, hDs, ?_⟩
  have hBA := (norm_mul_sub_mul_le A OL B OB hBn hL.norm_le).trans (add_le_add hAerr hBerr)
  have hBAn : ‖B * A‖ ≤ 1 :=
    (Matrix.l2_opNorm_mul B A).trans
      ((mul_le_mul_of_nonneg_right hBn (norm_nonneg A)).trans (by simpa using hAn))
  have hBAD := (norm_mul_sub_mul_le D OR (B * A) (OB * OL) hBAn hR.norm_le).trans
    (add_le_add hDerr hBA)
  have hpow : 1 ≤ s ^ 3 := one_le_pow₀ (by linarith only [hs])
  calc
    _ ≤ ‖B * A * D - OB * OL * OR‖ +
        ‖OB * OL * OR - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * t + (2 * t + 2 * t) + K * s ^ 3 * t := add_le_add hBAD herr
    _ ≤ (K + 6) * s ^ 3 * t := by
      have h := mul_le_mul_of_nonneg_right hpow ht.le
      linarith only [h]

end StrictPositiveFactorization

/-- The contraction form of Lemma 1 at the same admissible source length and rate as
its positive form. Hastings, arXiv:0705.2024v4, Lemma 1, lines 246–267. -/
theorem exists_projectorFactorization_source (R : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {J Δ : ℝ}, 0 ≤ J → 0 < Δ →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      let s := max (2 * (40 * (chainLRVelocity R J - 1)) / Δ) 80
      ∀ c l : ℕ, ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
        Hastings.IsFactorizationAt Ω c l (K * s ^ 3 * Real.exp (-(l / (6 * s)))) OB OL OR := by
  obtain ⟨K, hK, hbound⟩ := exists_projectorFactorization_posSemidef_source R
  refine ⟨K, hK, ?_⟩
  intro J Δ hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan s c l
  obtain ⟨OB, OL, OR, -, hfac⟩ := hbound hJ hΔ h hh hhJ hΩ hgap hspan c l
  exact ⟨OB, OL, OR, hfac⟩

namespace Hastings

/-- **Hastings' area-law bound.** The velocity is proportional to `J` and the length
scale is numerical. With `v = 40(chainLRVelocity R J - 1)`, `ξ = max(2v/Δ,80)` and
`ξ' = 6ξ`, the entropy is at most `c₀ ξ' log ξ' log q 2^(ξ' log q)`. The constant
depends only on the interaction range and is numerical for nearest-neighbour terms.
Hastings, arXiv:0705.2024v4, main theorem, eqs. `entbd` and `smd`, lines 124–144. -/
theorem exists_regionEntropy_prefix_le_source (R : ℕ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {J Δ : ℝ}, 0 ≤ J → 0 < Δ →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      let ξ' := 6 * max (2 * (40 * (chainLRVelocity R J - 1)) / Δ) 80
      ∀ i : ℕ, ManyBody.regionEntropy (X := fun _ ↦ Fin q) Ω (interval L 0 i) ≤
        c₀ * ξ' * Real.log ξ' * Real.log q * (2 : ℝ) ^ (ξ' * Real.log q) := by
  obtain ⟨c₀, hc₀, hbound⟩ := exists_regionEntropy_prefix_le_printed R
  refine ⟨c₀, hc₀, ?_⟩
  intro J Δ hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan
  exact hbound hJ hΔ h hh hhJ hΩ hgap hspan _
      (two_mul_lemmaOneEndpointLength_le_sourceLength R hJ hΔ)

end Hastings

end TNLean.MPS.AreaLaw

end PrintedAreaLawSource

section SchmidtDiagonalChain

open ManyBody (interval)

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace TNLean.MPS.AreaLaw.Hastings

open TNLean.MPS.AreaLaw

variable {L q : ℕ}

local notation "T" => toEuclideanCLM (n := Fin L → Fin q) (𝕜 := ℂ)

/-- **Hastings' Lemma 3 on the chain, stage form** (arXiv:0705.2024v4, `law16.tex`
lines 627–692, eq. `fwdback`). Let `Ω` be a unit vector with Schmidt decomposition
`Ω = ∑ α, a α ψ_L(α) ⊗ ψ_R(α)` across the cut after `j` sites, with orthonormal families on
both sides, and let `B_L = ∑ α, O α |ψ_L(α)⟩⟨ψ_L(α)| ⊗ 1` with `|O α| ≤ 1`; the source assumes
`‖B_L‖ ≤ 1` and notes that this means `|O α| ≤ 1` (line 641). Let `A` be a
contraction supported on a region disjoint from the buffer `[j - l, j + l)`, which is
`X_{j-l+1, j+l}` in the source's one-based labels. Then
`|⟨Ω, A B_L Ω⟩ − ⟨Ω, A Ω⟩⟨Ω, B_L Ω⟩| ≤ 3 √(2ε) + ε`.

The hypothesis `hfact` is Lemma 1 (lines 246–267, eq. `prodapprox`) at the cut `j` and
buffer length `l`: positive semidefinite contractions `O_B`, `O_L`, `O_R` supported in the
buffer, on the first `j` sites and on the rest, whose product is `ε`-close to the projector
onto `Ω`. The source's Lemma 1 asserts positive definite `O_B` with `ε = ε(l) = C₁ e^{-l/ξ'}`;
by the note added (lines 912–943) its construction gives a positive `O_B` only after the
replacement `O_B ↦ O_Bᴴ O_B`, which keeps `O_L` and `O_R` and makes the error of order
`√ε(l)`, a rate `e^{-l/(2ξ')}`. Lemma 3 is applied here with that error. The commutations used
in the source's proof (lines 670–682) are derived from the supports, and `B_L Ω = B_R Ω`
(line 672) from the Schmidt decomposition.

The source states eq. `fwdback` as an upper bound on a complex number; its proof bounds the
absolute value, which is the form stated here. -/
theorem norm_inner_mul_sub_le_of_factorization {j l : ℕ}
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    {κ : Type*} [Fintype κ] (a : κ → ℂ)
    {ψL : κ → EuclideanSpace ℂ (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 j))}
    {ψR : κ → EuclideanSpace ℂ ((v : {v // v ∉ interval L 0 j}) → Fin q)}
    (hψL : Orthonormal ℂ ψL) (hψR : Orthonormal ℂ ψR)
    (hdec : WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q) (interval L 0 j) Ω) =
      fun p ↦ ∑ α, a α * (WithLp.ofLp (ψL α) p.1 * WithLp.ofLp (ψR α) p.2))
    {O : κ → ℂ} (hO : ∀ α, ‖O α‖ ≤ 1)
    {A : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} {SA : Finset (Fin L)}
    (hA : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) A SA)
    (hSA : Disjoint SA (interval L (j - l) (j + l))) (hA1 : ‖A‖ ≤ 1) {ε : ℝ}
    (hfact : ∃ (OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)
      (SB SL SR : Finset (Fin L)),
      OB.PosSemidef ∧ OL.PosSemidef ∧ OR.PosSemidef ∧ ‖OB‖ ≤ 1 ∧ ‖OL‖ ≤ 1 ∧ ‖OR‖ ≤ 1 ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OB SB ∧
      SB ⊆ interval L (j - l) (j + l) ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OL SL ∧ SL ⊆ interval L 0 j ∧
      ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) OR SR ∧ Disjoint SR (interval L 0 j) ∧
      ‖OB * OL * OR - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤ ε) :
    ‖⟪Ω, T (A * ManyBody.place (interval L 0 j) (schmidtDiagonal O ψL)) Ω⟫_ℂ -
        ⟪Ω, T A Ω⟫_ℂ *
          ⟪Ω, T (ManyBody.place (interval L 0 j) (schmidtDiagonal O ψL)) Ω⟫_ℂ‖ ≤
      3 * Real.sqrt (2 * ε) + ε := by
  obtain ⟨OB, OL, OR, SB, SL, SR, hOB, hOL, hOR, hOB1, hOL1, hOR1, hsB, hSB, hsL, hSL, hsR, hSR,
    hprod⟩ := hfact
  classical
  obtain ⟨σ₀, _⟩ := Function.ne_iff.mp
    ((WithLp.ofLp_eq_zero (x := Ω)).not.mpr (norm_ne_zero_iff.mp (by simp [hΩ])))
  have hBL1 : ‖ManyBody.place (X := fun _ ↦ Fin q) (interval L 0 j)
      (schmidtDiagonal O ψL)‖ ≤ 1 :=
    (l2_opNorm_reindex _ _ _).le.trans
      ((l2_opNorm_kronecker_one_le _).trans (l2_opNorm_schmidtDiagonal_le_one hO hψL))
  have hBR1 : ‖reindex (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 j)).symm
      (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 j)).symm
      ((1 : Matrix _ _ ℂ) ⊗ₖ schmidtDiagonal O ψR)‖ ≤ 1 :=
    (l2_opNorm_reindex _ _ _).le.trans
      ((l2_opNorm_one_kronecker_le _).trans (l2_opNorm_schmidtDiagonal_le_one hO hψR))
  have hBA : Commute OB A :=
    ManyBody.commute_of_mem_supportedOperators_of_disjoint hsB hA
        (Finset.disjoint_of_subset_right hSB hSA).symm
  have hRB : Commute OR (ManyBody.place (X := fun _ ↦ Fin q) (interval L 0 j)
      (schmidtDiagonal O ψL)) :=
    ManyBody.commute_of_mem_supportedOperators_of_disjoint hsR
        (ManyBody.place_mem_supportedOperators _) hSR
  have hBRL := (Entropy.commute_reindex_one_kronecker_of_isSupportedOn hsL hSL σ₀
    (schmidtDiagonal O ψR)).symm
  have hLR : Commute OL OR :=
    ManyBody.commute_of_mem_supportedOperators_of_disjoint hsL hsR
        (Finset.disjoint_of_subset_right hSL hSR).symm
  have hL : ∀ α β, star (WithLp.ofLp (ψL α)) ⬝ᵥ WithLp.ofLp (ψL β) =
      if α = β then 1 else 0 := fun α β ↦ by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp hψL α β
  have hR : ∀ α β, star (WithLp.ofLp (ψR α)) ⬝ᵥ WithLp.ofLp (ψR β) =
      if α = β then 1 else 0 := fun α β ↦ by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp hψR α β
  have hB : T (ManyBody.place (X := fun _ ↦ Fin q) (interval L 0 j)
      (schmidtDiagonal O ψL)) Ω = T (reindex (ManyBody.cutEquiv (fun _ ↦ Fin q)
        (interval L 0 j)).symm (ManyBody.cutEquiv (fun _ ↦ Fin q) (interval L 0 j)).symm
      ((1 : Matrix _ _ ℂ) ⊗ₖ schmidtDiagonal O ψR)) Ω := by
    rw [ManyBody.place, Entropy.toEuclideanCLM_reindex_cutEquiv_symm,
      Entropy.toEuclideanCLM_reindex_cutEquiv_symm, hdec]
    exact congrArg (fun f ↦ WithLp.toLp 2 (f ∘ ManyBody.cutEquiv _ _))
      (Matrix.kronecker_one_mulVec_schmidt_eq_one_kronecker_mulVec a O
        (fun α ↦ WithLp.ofLp (ψL α)) (fun α ↦ WithLp.ofLp (ψR α)) hL hR)
  exact Matrix.norm_inner_sub_le_of_projector_factorization hΩ hOB hOL hOR hOB1 hOL1 hOR1 hprod hA1
    hBL1 hBR1 hBA hRB hBRL hLR hB

end TNLean.MPS.AreaLaw.Hastings

end SchmidtDiagonalChain

section CorrelationLemma

open ManyBody (interval ChainInteraction)

open Matrix

open ManyBody (IsGapped groundSpace)
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace TNLean.MPS.AreaLaw

open Hastings

local notation "T" => toEuclideanCLM (𝕜 := ℂ)

/-- **Hastings' correlation lemma.** With
`s = max(2(40(chainLRVelocity R J - 1))/ΔE,80)` and `ξ' = 6s`, the correlation
of a contraction away from the cut and a Schmidt-diagonal contraction is at most
`3 √(2ε(l)) + ε(l)`, where `ε(l) = K s³ exp(-l/ξ')` and `K` depends only on `R`.
Hastings, arXiv:0705.2024v4, Lemma 3, eq. `fwdback`, lines 627–692, with the
positive-semidefinite and length conventions of the module docstring. -/
theorem exists_norm_inner_mul_sub_le (R : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {J ΔE : ℝ}, 0 ≤ J → 0 < ΔE →
      ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ ΔE →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      let s := max (2 * (40 * (chainLRVelocity R J - 1)) / ΔE) 80
      ∀ (j l : ℕ) {ι : Type*} [Fintype ι] (a : ι → ℂ)
        {ψL : ι → EuclideanSpace ℂ (ManyBody.RegionConfig (fun _ ↦ Fin q) (interval L 0 j))}
        {ψR : ι → EuclideanSpace ℂ ((v : {v // v ∉ interval L 0 j}) → Fin q)},
        Orthonormal ℂ ψL → Orthonormal ℂ ψR →
        WithLp.ofLp (ManyBody.cutVector (X := fun _ ↦ Fin q) (interval L 0 j) Ω) =
          (fun p ↦ ∑ α, a α * (WithLp.ofLp (ψL α) p.1 * WithLp.ofLp (ψR α) p.2)) →
        ∀ {O : ι → ℂ}, (∀ α, ‖O α‖ ≤ 1) →
        ∀ {A : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ} {SA : Finset (Fin L)},
        ManyBody.IsSupportedOn (X := fun _ ↦ Fin q) A SA →
        Disjoint SA (interval L (j - l) (j + l)) → ‖A‖ ≤ 1 →
        ‖⟪Ω, T (A * ManyBody.place (interval L 0 j) (schmidtDiagonal O ψL)) Ω⟫_ℂ -
            ⟪Ω, T A Ω⟫_ℂ *
              ⟪Ω, T (ManyBody.place (interval L 0 j) (schmidtDiagonal O ψL)) Ω⟫_ℂ‖ ≤
          3 * Real.sqrt (2 * (K * s ^ 3 *
              Real.exp (-(l / (6 * s))))) +
            K * s ^ 3 *
              Real.exp (-(l / (6 * s))) := by
  obtain ⟨K, hK, hF⟩ := exists_projectorFactorization_posSemidef_source R
  refine ⟨K, hK, ?_⟩
  intro J ΔE hJ hΔ L q _ h hh hhJ E₀ Ω hΩ hgap hspan s j l ι _ a ψL ψR hψL hψR hdec O hO
      A SA hA hSA hA1
  obtain ⟨OB, OL, OR, hOB, hOL, hOR, -, hOB1, hsB, hsL, hsR, herr⟩ := hF hJ hΔ h hh hhJ
      hΩ hgap hspan j l
  exact norm_inner_mul_sub_le_of_factorization hΩ a hψL hψR hdec hO hA hSA hA1
    ⟨OB, OL, OR, _, _, _, hOB, nonneg_iff_posSemidef.mp hOL.nonneg,
      nonneg_iff_posSemidef.mp hOR.nonneg, hOB1, hOL.norm_le, hOR.norm_le,
      hsB, subset_rfl, hsL, subset_rfl, hsR, disjoint_compl_left, herr⟩

end TNLean.MPS.AreaLaw

end CorrelationLemma
