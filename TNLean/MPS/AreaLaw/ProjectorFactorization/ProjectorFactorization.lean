/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.ChainLocalizedParts
public import TNLean.MPS.AreaLaw.ProjectorFactorization.FactorizationBudget
public import TNLean.MPS.AreaLaw.ProjectorFactorization.PositiveFactorization
import TNLean.MPS.AreaLaw.ProjectorFactorization.CutoffPair
import QICLean.Analysis.Projection.MatrixStarProjection
import QICLean.Analysis.Real.PowerExponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma 1 of Hastings' area law on the chain

We use the three-way decomposition and Gaussian filters of Hastings,
arXiv:0705.2024v4, appendix, lines 766–907. The quantitative constants are
project results. Normalize to gap one, bound the time rate below by two to
obtain `Q` and take `ξ = 4ρQ` for spatial scale `ρ`. The available distance
is `l` minus the cost of the three original range windows. Divide by `ξ` for
the common time cutoff `s`. The spectral threshold `W exp(-s/4)` gives error
`12 W exp(-s/6)`. For the range budget alone, `ρ = max(1,R)`, `s = l/ξ` and
`W = Q`. If the site propagation bound has smaller rate, the energy budget
can be retained in `W` alone. The factors are contractions and both lateral
factors are orthogonal projections.

**Scope restriction (contiguous chains):** sites form `Fin L`, as recorded
in `docs/paper-gaps/tnlean_one_dimensional_connected_domain_scope.tex`.
The numerical argument uses the corrected filtered-part and commutator
estimates in `CutoffPair`. See also `docs/paper-gaps/hastings07_lemma1_decay_length.tex`.
A separate adjoint estimate on the zero-energy line lets us square the
boundary contraction without losing decay rate, as explained in
`docs/paper-gaps/hastings07_lemma1_positivity_rate.tex`.
-/

@[expose] public section

section DecaySlack

/-!
## Absorbing a square-root prefactor into a slower exponential decay

The final estimate of the proof of Lemma 1 in Hastings' area law (arXiv:0705.2024v4,
`References/0705.2024/law16.tex`, lines 903–907) has the form `O(√(l/ξ) ξ² e^{-l/6ξ})`. The
prefactor `√l` cannot be absorbed into a constant at the rate `e^{-l/6ξ}`, but it can for every
slower rate `e^{-l/ξ'}` with `ξ' > 6ξ`: with `δ = 1/(6ξ) − 1/ξ' > 0`,
`sup_{l ≥ 0} √l e^{-δl} = (2eδ)^{-1/2}`, attained at `l = 1/(2δ)`. The scalar inequality is
`Real.add_mul_sqrt_mul_exp_le_of_lt` of QICLean; this module applies it to approximate
factorizations.

This conversion applies to estimates with a square-root prefactor,
for example the final expression at lines 903–907. The direct construction
below reaches the endpoint through a different choice of parameters.
See `docs/paper-gaps/hastings07_gaussian_average_exponent.tex` and
`docs/paper-gaps/hastings07_lemma1_decay_length.tex`.

### Main results

* `exists_isFactorizationAt_of_sqrt_decay`, `exists_posSemidef_isFactorizationAt_of_sqrt_decay`:
  stage results converting a factorization with error `(a + b√l) e^{-l/(6ξ)}` to one with
  error `C₁ e^{-l/ξ'}` for every `ξ' > 6ξ`, and to its positive form.
-/

open Real
open scoped ComplexOrder

namespace TNLean.MPS.AreaLaw.Hastings

variable {L q : ℕ}

/-- **From the square-root bound to a decay length `ξ' > 6ξ`.** If at a cut `c` and length `l`
there is an approximate factorization with error
`(a + b√l) e^{-l/(6ξ)}`, the form of the final bound of the proof of Lemma 1 (Hastings,
arXiv:0705.2024v4, lines 903–907), then for every `ξ' > 6ξ` there is one there with error
`C₁ e^{-l/ξ'}`, where `C₁ = a + b/√(2eδ)` and `δ = 1/(6ξ) − 1/ξ'`.

**Stage:** the factorizations with the square-root error are a hypothesis; this converts their
error to the form of the conclusion of Lemma 1 (lines 246–267), with the decay length `ξ' > 6ξ`
recorded in the module docstring's scope restriction. -/
theorem exists_isFactorizationAt_of_sqrt_decay {Ω : EuclideanSpace ℂ (Fin L → Fin q)}
    {ξ ξ' a b : ℝ} (hξ : 0 < ξ) (hξ' : 6 * ξ < ξ') (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c l : ℕ} (hfact : ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω c l ((a + b * √l) * exp (-(l / (6 * ξ)))) OB OL OR) :
    ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω c l
        ((a + b * (1 / √(2 * exp 1 * (1 / (6 * ξ) - 1 / ξ')))) * exp (-(l / ξ'))) OB OL OR := by
  obtain ⟨OB, OL, OR, hF⟩ := hfact
  exact ⟨OB, OL, OR, hF.mono (Real.add_mul_sqrt_mul_exp_le_of_lt hξ hξ' ha hb (Nat.cast_nonneg l))⟩

/-- **The positive form at a decay length `ξ' > 6ξ`.** Under the hypothesis of
`exists_isFactorizationAt_of_sqrt_decay`, for a unit vector `Ω`, there is at the same `(c, l)`
a factorization with `O_B` positive semidefinite and error `(√2 + 4) √C₁ e^{-l/(2ξ')}`, with
`C₁ = a + b/√(2eδ)`. The positive repair halves the rate; see
`docs/paper-gaps/hastings07_lemma1_positivity_rate.tex`. -/
theorem exists_posSemidef_isFactorizationAt_of_sqrt_decay
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    {ξ ξ' a b : ℝ} (hξ : 0 < ξ) (hξ' : 6 * ξ < ξ') (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c l : ℕ} (hfact : ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      IsFactorizationAt Ω c l ((a + b * √l) * exp (-(l / (6 * ξ)))) OB OL OR) :
    ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ, OB.PosSemidef ∧
      IsFactorizationAt Ω c l ((√2 + 4) *
        √(a + b * (1 / √(2 * exp 1 * (1 / (6 * ξ) - 1 / ξ')))) * exp (-(l / (2 * ξ'))))
        OB OL OR :=
  exists_posSemidef_factorization hΩ
    (exists_isFactorizationAt_of_sqrt_decay hξ hξ' ha hb hfact)

end TNLean.MPS.AreaLaw.Hastings

end DecaySlack

section ProjectorFactorization

section

open ManyBody (card_interval_le interval mem_interval ChainInteraction)

open GaussianFilter Matrix QuantumCircuit Real

open ManyBody (IsGapped groundSpace)
open scoped Matrix.Norms.L2Operator InnerProductSpace NNReal ComplexOrder
open ManyBody (rangeStep intervalCount)

namespace TNLean.MPS.AreaLaw

open Hastings

variable {L q R : ℕ} {J : ℝ}

/-- The trivial factorization `O_B = 0`, `O_L = O_R = 1` of the projector onto a unit vector,
with error `1`. -/
theorem isFactorizationAt_zero_one_one {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (c l : ℕ) : IsFactorizationAt Ω c l 1 0 1 1 := by
  have h1 : ManyBody.IsSupportedOn (X := fun _ ↦ Fin q)
      (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ) (interval L 0 c) :=
    one_mem (ManyBody.supportedOperators (fun _ : Fin L ↦ Fin q) _)
  refine ⟨IsStarProjection.one _, IsStarProjection.one _, Commute.one_left 1, by simp,
    zero_mem (ManyBody.supportedOperators (fun _ : Fin L ↦ Fin q) _), h1,
    one_mem (ManyBody.supportedOperators (fun _ : Fin L ↦ Fin q) _), ?_⟩
  simpa using (isStarProjection_vecMulVec_of_norm_eq_one hΩ).norm_le

private theorem forward_adjoint_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U X Y P : Matrix ι ι ℂ} {ε E : ℝ} (h₁ : ‖U * X * Y - P‖ ≤ ε)
    (h₂ : ‖Uᴴ * P - P‖ ≤ 2 * ε) (he : ε ≤ E) :
    ‖U * X * Y - P‖ ≤ E ∧ ‖Uᴴ * P - P‖ ≤ 2 * E :=
  ⟨h₁.trans he, h₂.trans (mul_le_mul_of_nonneg_left he zero_le_two)⟩

/-- **Lemma 1 at gap one.** The indicated three factors work at the endpoint,
uniformly in the chain length and interaction range. Project estimate for
Hastings, arXiv:0705.2024v4, Lemma 1, appendix, lines 766–907. -/
theorem exists_isFactorizationAt_unitGap {L q R : ℕ} [NeZero q] {J E₀ a v ρ : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : h.HasRangeBudget J)
    (ht : h.HasTimeCone a v ρ)
    {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ 1)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    (c l : ℕ) : ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      let ε := coneConst R J a v ρ * exp (-(l / (6 * coneLength ρ v)))
      let P := vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))
      IsFactorizationAt Ω c l ε OB OL OR ∧ ‖OBᴴ * P - P‖ ≤ 2 * ε := by
  simp only [coneConst_mul_exp]
  set W := coneAmplitude R J a v with hW
  set s : ℝ := ((l : ℝ) - coneOffset R ρ) / coneLength ρ v with hs
  have hw : 2 ≤ W := two_le_coneAmplitude R J a v
  have hq1 : 1 ≤ q := NeZero.one_le
  rcases le_or_gt 1 (12 * W * exp (-s / 6)) with he | he
  · refine ⟨0, 1, 1, (isFactorizationAt_zero_one_one hΩ c l).mono he, ?_⟩
    rw [conjTranspose_zero, zero_mul, zero_sub, norm_neg]
    exact (isStarProjection_vecMulVec_of_norm_eq_one hΩ).norm_le.trans (by linarith only [he])
  have hl : 18 ≤ s := le_of_not_ge fun h ↦ he.not_ge (one_le_error_of_le_eighteen hw h)
  have hlarge : 3 * R ≤ l := by
    have hd := (le_div_iff₀ (coneLength_pos ht.lower v)).mp hl
    have hr : (R : ℝ) ≤ rangeStep R := by exact_mod_cast ManyBody.le_rangeStep R
    unfold coneLength coneOffset at hd
    have hu := mul_le_mul_of_nonneg_left (le_max_left (2 : ℝ) v)
      (zero_le_one.trans ht.lower)
    exact_mod_cast (show 3 * (R : ℝ) ≤ l by linarith only [hr, hu, ht.lower, hd])
  set k := (l - 3 * R) / 3 with hk
  set m := R + k with hm
  set θ : ℝ := W * exp (-(s / 4)) with hθ
  have hs0 : 0 ≤ s := by linarith only [hl]
  have hθ0 : 0 < θ := mul_pos (zero_lt_two.trans_le hw) (exp_pos _)
  set ℓn := l - 3 * R - 2 * k with hℓn
  have hcut := cutoffPair_bounds h hh hhJ ht hΩ hgap hspan one_pos hs0
    (c := c) (m := m) (k := k) (by omega) hθ0 hs0
  extract_lets ML MR H₀ OL OR at hcut
  clear_value H₀ OL OR
  obtain ⟨hH₀, hOL, hOR, hcomm, hsL, hsR, hθ', hη, hZ, hν⟩ := hcut
  have hE : ((E₀ : ℂ) • (1 : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ)).IsHermitian := by
    simp [IsHermitian, conjTranspose_smul]
  have hH' : (h.hamiltonian - (E₀ : ℂ) • 1).IsHermitian :=
      (ManyBody.Interaction.isHermitian_hamiltonian hh).sub hE
  have hmoved := norm_gaussianTimeAverage_mul_mul_sub_groundProjector_le hH' hH'
    hΩ hgap.sub_smul_one_self ((ManyBody.groundSpace_sub_smul_one_self _ _).trans hspan) one_pos
      hOL hOR hcomm s (δ := 0) (by simp) hη
  obtain ⟨OB, hOBs, hOB1, hOB, hAdj⟩ :=
    TNLean.MPS.AreaLaw.exists_boundaryOperator_factorization hq1 h hh ht hH₀ E₀ _ hZ hOL hOR
      (s / (1 : ℝ) ^ 2).toNNReal (ℓ' := (ℓn : ℝ)) hs0 hθ' hmoved
  rw [Nat.floor_natCast] at hOBs
  have hstat : (h.hamiltonian - (E₀ : ℂ) • 1) *
      vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) = 0 := by
    rw [mul_vecMulVec, sub_mulVec, smul_mulVec, one_mulVec,
      ManyBody.mulVec_eq_of_groundSpace_eq_span hspan, sub_self]
    simp
  specialize hAdj (isStarProjection_vecMulVec_of_norm_eq_one hΩ) hcomm hstat
  refine ⟨OB, OL, OR, ?_⟩
  suffices herr : ‖OB * OL * OR - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤
      12 * W * exp (-s / 6) ∧
      ‖OBᴴ * vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω)) -
        vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))‖ ≤
          2 * (12 * W * exp (-s / 6)) by
    refine ⟨⟨hOL, hOR, hcomm, hOB1, ?_, hsL, hsR, herr.1⟩, herr.2⟩
    refine ManyBody.IsSupportedOn.mono hOBs
      ((graphNeighborhood_pathGraph_interval_subset _ _ ℓn).trans fun x hx ↦ ?_)
    simp only [mem_interval] at hx ⊢
    omega
  · have hbud := lemmaOne_errorBudget R (v := v) hhJ.nonneg ht.coeff ht.lower ht.upper
      l k m ℓn (by omega) (by omega) (by omega) he
    have hi : (intervalCount (interval L (c - m - 2 * R - k) (c + m + 2 * R + k)) : ℝ) ≤ 1 :=
      by exact_mod_cast ManyBody.intervalCount_interval_le _ _ _
    simp only [one_pow, div_one, Real.coe_toNNReal _ hs0] at hν
    refine forward_adjoint_mono hOB hAdj (le_trans ?_ hbud)
    unfold partLocalizationError
    simp only [one_pow, div_one, Real.coe_toNNReal _ hs0, inv_one, one_mul, mul_zero,
      add_zero]
    simp only [← hW, ← hs, ← hθ]
    have ha := ht.coeff
    have hi' := mul_le_of_le_one_right ha hi
    gcongr

/-- Uniform prefactor for Lemma 1. It depends only on the range and
the ratio of the range budget to the gap. -/
noncomputable def lemmaOneConst (R : ℕ) (J Δ : ℝ) : ℝ :=
  12 * chainScale R (J / Δ)

theorem lemmaOneConst_pos (R : ℕ) (J Δ : ℝ) : 0 < lemmaOneConst R J Δ :=
  mul_pos (by norm_num) (chainScale_pos _ _)

/-- The prefactor is linear in the length in range units. -/
theorem lemmaOneConst_mul_rangeStep (R : ℕ) (J Δ : ℝ) :
    lemmaOneConst R J Δ * rangeStep R = 3 * lemmaOneLength R J Δ := by
  unfold lemmaOneConst lemmaOneLength
  ring

/-- Factorization together with a bound on the adjoint boundary action
from an arbitrary localization estimate. Only the spatial scale and the
time rate enter the decay length. -/
theorem exists_isFactorizationAt_timeCone {L q R : ℕ} [NeZero q] {J E₀ Δ a v ρ : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : h.HasRangeBudget J)
    (ht : h.HasTimeCone a v ρ)
    (hΔ : 0 < Δ) {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (c l : ℕ) :
    ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      let ε := coneConst R (J / Δ) a (v / Δ) ρ * exp (-(l / (6 * coneLength ρ (v / Δ))))
      let P := vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))
      IsFactorizationAt Ω c l ε OB OL OR ∧ ‖OBᴴ * P - P‖ ≤ 2 * ε := by
  have hgap' := hgap.smul (inv_pos.mpr hΔ)
  have hspan' := (ManyBody.groundSpace_smul (inv_ne_zero hΔ.ne') h.hamiltonian E₀).trans hspan
  have hsmul : (Δ⁻¹ • h).hamiltonian = ((Δ⁻¹ : ℝ) : ℂ) • h.hamiltonian := by
    rw [ManyBody.LocalInteraction.hamiltonian_smul]
    exact (Complex.coe_smul _ _).symm
  rw [inv_mul_cancel₀ hΔ.ne', ← hsmul] at hgap'
  rw [← hsmul] at hspan'
  obtain ⟨OB, OL, OR, hf, hadj⟩ := exists_isFactorizationAt_unitGap (Δ⁻¹ • h)
    (fun X ↦ ManyBody.LocalInteraction.isHermitian_smul_term Δ⁻¹ (hh X)) (hhJ.div hΔ)
    (ht.div hΔ) hΩ hgap' hspan' c l
  exact ⟨OB, OL, OR, hf, hadj⟩

/-- Factorization together with a bound on the adjoint boundary action
after restoring physical energy units. -/
theorem exists_isFactorizationAt_adjoint {L q R : ℕ} [NeZero q] {J E₀ Δ : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : h.HasRangeBudget J)
    (hΔ : 0 < Δ) {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (c l : ℕ) :
    ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      let ε := lemmaOneConst R J Δ * exp (-(l / (6 * lemmaOneLength R J Δ)))
      let P := vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))
      IsFactorizationAt Ω c l ε OB OL OR ∧ ‖OBᴴ * P - P‖ ≤ 2 * ε := by
  have he : chainTimeRate R J / Δ = chainTimeRate R (J / Δ) := by
    unfold chainTimeRate
    rw [abs_div, abs_of_pos hΔ]
    ring
  simpa only [he, coneConst, coneOffset, sub_self, mul_zero, zero_div, exp_zero,
    mul_one, coneAmplitude_cut, lemmaOneConst, coneLength, lemmaOneLength, chainScale] using
    exists_isFactorizationAt_timeCone h hh hhJ
      (ManyBody.ChainInteraction.HasRangeBudget.timeCone hh hhJ) hΔ hΩ hgap hspan c l

/-- **Factorization with and without positivity at the same rate.**
For any range budget `J` the same three contractions give the basic estimate
and the positive one, via `OBᴴ OB`. This uses the adjoint estimate at the
stationary projection, beyond the general square-root conversion.
Project strengthening of Hastings, arXiv:0705.2024v4, Lemma 1,
lines 246–267, appendix and note added, lines 766–943. -/
theorem exists_isFactorizationAt_lemmaOneConst {L q R : ℕ} [NeZero q] {J E₀ Δ : ℝ}
    (h : ChainInteraction L q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : h.HasRangeBudget J)
    (hΔ : 0 < Δ) {Ω : EuclideanSpace ℂ (Fin L → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (c l : ℕ) :
    ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      let ε := lemmaOneConst R J Δ * exp (-(l / (6 * lemmaOneLength R J Δ)))
      IsFactorizationAt Ω c l ε OB OL OR ∧ (OBᴴ * OB).PosSemidef ∧
        IsFactorizationAt Ω c l (3 * ε) (OBᴴ * OB) OL OR := by
  obtain ⟨OB, OL, OR, hf, hadj⟩ := exists_isFactorizationAt_adjoint h hh hhJ hΔ hΩ hgap hspan c l
  obtain ⟨hpos, hsq⟩ := hf.positive_of_adjoint hadj
  refine ⟨OB, OL, OR, hf, hpos, hsq.mono ?_⟩
  unfold lemmaOneConst
  exact le_of_eq (by ring)

/-- Slower target decay preserves a bound with nonnegative prefactor. -/
theorem factorization_decay_mono {C ξ ξ' : ℝ} (hC : 0 ≤ C)
    (hξ : 0 < ξ) (hξ' : ξ ≤ ξ') (l : ℕ) :
    C * exp (-(l / ξ)) ≤ C * exp (-(l / ξ')) :=
  mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hξ hξ'))) hC

/-- **Hastings' Lemma 1 for a range budget.** Every target length at least
`6ξ` works. A termwise upper bound is sufficient by
`ManyBody.ChainInteraction.hasRangeBudget_of_norm_le`.
Hastings, arXiv:0705.2024v4, lines 246–267. -/
theorem exists_projectorFactorization (R : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    {ξ' : ℝ} (hξ' : 6 * lemmaOneLength R J Δ ≤ ξ') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R)
      (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ c l : ℕ, ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
        IsFactorizationAt Ω c l (C * exp (-(l / ξ'))) OB OL OR := by
  have hC := (lemmaOneConst_pos R J Δ).le
  refine ⟨_, hC, fun h hh hb _ _ hΩ hgap hspan c l ↦ ?_⟩
  obtain ⟨OB, OL, OR, hf, -⟩ := exists_isFactorizationAt_lemmaOneConst
    h hh (h.hasRangeBudget_of_norm_le hb hJ) hΔ hΩ hgap hspan c l
  exact ⟨OB, OL, OR, hf.mono (factorization_decay_mono hC
    (mul_pos (by norm_num) (lemmaOneLength_pos _ _ _)) hξ' l)⟩

/-- **Positive factors at the same decay length.** The only change needed
is a factor three in the prefactor. Hastings, arXiv:0705.2024v4,
Lemma 1, lines 246–267, and note added, lines 912–943. -/
theorem exists_projectorFactorization_posSemidef (R : ℕ) {J Δ : ℝ}
    (hJ : 0 ≤ J) (hΔ : 0 < Δ) {ξ' : ℝ} (hξ' : 6 * lemmaOneLength R J Δ ≤ ξ') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L q : ℕ} [NeZero q] (h : ChainInteraction L q R)
      (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ}
      {Ω : EuclideanSpace ℂ (Fin L → Fin q)}, ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ c l : ℕ, ∃ OB OL OR : Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
        OB.PosSemidef ∧ IsFactorizationAt Ω c l (C * exp (-(l / ξ'))) OB OL OR := by
  have hC := mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (lemmaOneConst_pos R J Δ).le
  refine ⟨_, hC, fun h hh hb _ _ hΩ hgap hspan c l ↦ ?_⟩
  obtain ⟨OB, OL, OR, -, hp, hf⟩ := exists_isFactorizationAt_lemmaOneConst
    h hh (h.hasRangeBudget_of_norm_le hb hJ) hΔ hΩ hgap hspan c l
  refine ⟨OBᴴ * OB, OL, OR, hp, hf.mono ?_⟩
  rw [← mul_assoc]
  exact factorization_decay_mono hC (mul_pos (by norm_num) (lemmaOneLength_pos _ _ _)) hξ' l

end TNLean.MPS.AreaLaw
end

end ProjectorFactorization
