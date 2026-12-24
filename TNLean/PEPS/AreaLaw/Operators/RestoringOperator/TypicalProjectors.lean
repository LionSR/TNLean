/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Real.ExplicitThresholds
public import TNLean.PEPS.AreaLaw.Polygons.SafeRectangles.TailParameter
public import QICLean.ManyBody.Entropy.PlaneBoundaryEntropy
public import QICLean.ManyBody.Sites.RegionState
public import QICLean.Entropy.Typical.Density
public import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Typical projectors of the amplification proposition

The proof of the amplification proposition begins with three spectral projections
`P_X, T_Y, Q_{S_0}`, one for each of the cuts `X, Y, S_0`. Each projects onto the
positive eigenvalues of the regional state of the original ground vector whose
surprisal lies within `w = n^(3/5)` of the regional entropy. This module constructs
them from Lemma 3.1 (`lem:tail`). A cut with at most `C₀ n` crossing edges has tail
parameter at most a constant times `n`, so the failure probability
`1 - tr(ρ P)` of its projection is at most `C exp(-c n^(1/10))`. For every fixed
integer `K`, this is at most `δ = n^(-2K)` beyond the explicit threshold
`typicalProjectionThreshold`.

The constants and the threshold depend only on the local dimension, the range, the
interaction bound, the gap, `C₀` and `K`. They are chosen before the domain, the
Hamiltonian, the ground vector and the cut. Selected eigenvalues are positive, so no
invertibility of a marginal is assumed.

## Main statements

* `typicalProjection`: the spectral projection of a regional state onto its typical
  positive spectrum.
* `typicalProjection_failure_le_surprisalTail`: the failure probability of a typical
  projection is at most the surprisal tail, together with its projection and
  eigenvalue-window properties.
* `typicalProjection_failure_le_stretchedExp`: failure probability at most
  `2 e^{e/2} exp(-c n^(1/10))` at width `n^(3/5)`, with `c = typicalFailureRate q R J Δ C₀`.
* `typicalProjection_failure_le_inv_pow_of_threshold_le`: failure probability at most
  `n^(-2K)`, `eq:amplification-typical-error`, from `typicalProjectionThreshold` on.
* `typicalProjectors_three_cuts_of_threshold_le`: the three projections of the proof,
  with their common error `δ = n^(-2K)`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24,
  2026, proof of Proposition 10.2 (`prop:amplification`), `09-amplification.tex`,
  lines 304–322, `eq:amplification-typical-error`; Lemma 3.1 (`lem:tail`),
  `02-initial.tex`, lines 34–69, and `eq:initial-local-tail-parameter`, lines 202–206.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Matrix Filter Topology

open ManyBody (IsGapped groundSpace AdmissibleSupport PlaneInteraction edgeBoundary
  planeDomainGraph)

namespace TNLean.PEPS.AreaLaw

variable {Λ : Finset (ℤ × ℤ)} {q R : ℕ} {J : ℝ}

/-- The spectral projection of the regional state of `Ω` on `Y` onto the positive
eigenvalues whose surprisal lies within `w` of the regional entropy, such as
`P_X, T_Y, Q_{S_0}` in the proof of the amplification proposition.
Source: `09-amplification.tex`, lines 304–313. -/
noncomputable def typicalProjection (Λ : Finset (ℤ × ℤ)) (q : ℕ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
    (Y : Finset ↥Λ) (w : ℝ) :
    Matrix ({x : ↥Λ // x ∈ Y} → Fin q) ({x : ↥Λ // x ∈ Y} → Fin q) ℂ :=
  (ManyBody.regionState_isHermitian Y Ω).spectralSelection
    (Entropy.typicalSet (ManyBody.regionState_isHermitian Y Ω).eigenvalues
      (ManyBody.regionEntropy Ω Y) w)

/-- The probability that a selected spectral projection succeeds is the mass of the
selected eigenvalues. -/
theorem trace_mul_spectralSelection {n : Type*} [Fintype n]
    [DecidableEq n] {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (E : Finset n) :
    (ρ * hρ.spectralSelection E).trace = (hρ.spectralRestrictionMass E : ℂ) := by
  conv_lhs => arg 1; arg 1; rw [hρ.spectral_theorem]
  rw [IsHermitian.spectralSelection, ← map_mul, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_mul_diagonal,
    trace_diagonal, IsHermitian.spectralRestrictionMass]
  push_cast
  simp only [Function.comp_apply, mul_ite, mul_one, mul_zero, RCLike.ofReal_eq_complex_ofReal]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Typical projection of one cut.** For a unit vector `Ω`, a region `Y` and a width
`w`, the typical projection is an orthogonal projection commuting with the regional
state. Its selected eigenvalues are positive and lie in `[e^{-S-w}, e^{-S+w}]`, and its
failure probability `1 - tr(ρ_Y P)` is at most the surprisal tail at `w`.
Source: `09-amplification.tex`, lines 304–313 and 319–321. -/
theorem typicalProjection_failure_le_surprisalTail (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
    (hΩ : ‖Ω‖ = 1)
    (Y : Finset ↥Λ) (w : ℝ) :
    IsStarProjection (typicalProjection Λ q Ω Y w) ∧
      Commute (typicalProjection Λ q Ω Y w) (ManyBody.regionState Ω Y) ∧
      (∀ i ∈ Entropy.typicalSet (ManyBody.regionState_isHermitian Y Ω).eigenvalues
          (ManyBody.regionEntropy Ω Y) w,
        0 < (ManyBody.regionState_isHermitian Y Ω).eigenvalues i ∧
          Real.exp (-ManyBody.regionEntropy Ω Y - w) ≤
            (ManyBody.regionState_isHermitian Y Ω).eigenvalues i ∧
          (ManyBody.regionState_isHermitian Y Ω).eigenvalues i ≤
            Real.exp (-ManyBody.regionEntropy Ω Y + w)) ∧
      1 - (ManyBody.regionState Ω Y * typicalProjection Λ q Ω Y w).trace.re ≤
        Entropy.surprisalTail (ManyBody.regionState_isHermitian Y Ω).eigenvalues
          (ManyBody.regionEntropy Ω Y) w := by
  have hρ := ManyBody.regionState_posSemidef Y Ω
  refine ⟨(ManyBody.regionState_isHermitian Y Ω).isStarProjection_spectralSelection _,
    (ManyBody.regionState_isHermitian Y Ω).commute_spectralSelection _,
    fun i hi ↦ ⟨(Entropy.mem_typicalSet.mp hi).1, Entropy.exp_le_of_mem_typicalSet hi⟩, ?_⟩
  have hm := Entropy.one_sub_surprisalTail_le_typicalMass hρ.eigenvalues_nonneg
    (posSemidef_trace_one_eigenvalues_sum_one hρ (ManyBody.trace_regionState_eq_one hΩ (D := Y)))
    (ManyBody.regionEntropy Ω Y) w
  rw [typicalProjection, trace_mul_spectralSelection, Complex.ofReal_re]
  change 1 - Entropy.typicalMass _ _ _ ≤ _
  linarith

/-- The constant `c = (32 √((1 + J/Δ) C (1 + C₀)))⁻¹` of the stretched-exponential
failure bound, with `C = tailParameterConstant q R`. Source: `09-amplification.tex`,
lines 304–317, and `eq:initial-local-tail-parameter`, `02-initial.tex`, lines 202–206. -/
noncomputable def typicalFailureRate (q R : ℕ) (J Δ C₀ : ℝ) : ℝ :=
  (32 * Real.sqrt ((1 + J / Δ) * (tailParameterConstant q R * (1 + C₀))))⁻¹

/-- The failure rate is positive. -/
theorem typicalFailureRate_pos (hq : 1 ≤ q) (R : ℕ) (hJ : 0 ≤ J) {Δ : ℝ} (hΔ : 0 < Δ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : 0 < typicalFailureRate q R J Δ C₀ := by
  have hT := one_le_tailParameterConstant hq R
  have hθ : 0 ≤ J / Δ := div_nonneg hJ hΔ.le
  unfold typicalFailureRate
  positivity

/-- **Failure probability of a typical projection.** For every scale `n ≥ 1`, every
gapped ground vector `Ω` of a finite-range Hamiltonian on a finite domain and every cut
`Y` with at most `C₀ n` crossing edges, the typical projection at width `n^(3/5)` fails
with probability at most `2 e^{e/2} exp(-c n^(1/10))`, with
`c = typicalFailureRate q R J Δ C₀`.
Source: `09-amplification.tex`, lines 304–317, from Lemma 3.1, `02-initial.tex`,
lines 64–69, and `eq:initial-local-tail-parameter`, lines 202–206. -/
theorem typicalProjection_failure_le_stretchedExp (hq : 1 ≤ q) (R : ℕ)
    (hJ : 0 ≤ J) {Δ : ℝ} (hΔ : 0 < Δ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R)
        (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
      (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
      groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
      ∀ Y : Finset ↥Λ, ((edgeBoundary (planeDomainGraph Λ) Y).card : ℝ) ≤ C₀ * n →
        1 - (ManyBody.regionState Ω Y *
            typicalProjection Λ q Ω Y ((n : ℝ) ^ ((3 : ℝ) / 5))).trace.re ≤
          2 * Real.exp (Real.exp 1 / 2) *
            Real.exp (-(typicalFailureRate q R J Δ C₀ * (n : ℝ) ^ ((1 : ℝ) / 10))) := by
  have hT := one_le_tailParameterConstant hq R
  have hθ : 0 ≤ J / Δ := div_nonneg hJ hΔ.le
  intro n hn Λ h hh hhJ E₀ Ω hΩ hgap hspan Y hY
  set w : ℝ := (n : ℝ) ^ ((3 : ℝ) / 5)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨-, -, -, hfail⟩ := typicalProjection_failure_le_surprisalTail Ω hΩ Y w
  have htail := (h.surprisalTail_regionState_le hh hhJ hJ hΔ hΩ hgap hspan Y w).trans
    (min_le_right _ _)
  refine hfail.trans (htail.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [Real.exp_le_exp, neg_le_neg_iff]
  -- the tail parameter is at most `C (1 + C₀) n`
  set B := ManyBody.cutLogBudget (fun X : AdmissibleSupport Λ R ↦ X.val) (fun _ ↦ q) Y
  have hB1 : 1 ≤ B := Entropy.one_le_cutLogBudget _ _
  have hBn : B ≤ tailParameterConstant q R * (1 + C₀) * n := by
    refine (cutLogBudget_le_edgeBoundary hq R Y).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    linarith
  set D := Real.sqrt ((1 + J / Δ) * (tailParameterConstant q R * (1 + C₀)))
  have hD : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : Real.sqrt ((1 + J / Δ) * B) ≤ D * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt
      ((mul_le_mul_of_nonneg_left hBn (by positivity)).trans_eq (by ring))
  have hpow : (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 2) = w := by
    rw [← Real.rpow_add hn0]; norm_num [w]
  have hpos : 0 < Real.sqrt ((1 + J / Δ) * B) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ (by positivity), typicalFailureRate, ← hpow]
  calc (32 * D)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 10) * (32 * Real.sqrt ((1 + J / Δ) * B))
      ≤ (32 * D)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 10) * (32 * (D * (n : ℝ) ^ ((1 : ℝ) / 2))) := by
        gcongr
    _ = (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
        field_simp

/-- **Failure probability of a typical projection.** There are constants `C, c > 0`,
depending only on `q, R, J, Δ` and `C₀`, such that for every scale `n ≥ 1`, every
gapped ground vector `Ω` of a finite-range Hamiltonian on a finite domain and every cut
`Y` with at most `C₀ n` crossing edges, the typical projection at width `n^(3/5)` fails
with probability at most `C exp(-c n^(1/10))`.
Source: `09-amplification.tex`, lines 304–317, from Lemma 3.1, `02-initial.tex`,
lines 64–69, and `eq:initial-local-tail-parameter`, lines 202–206. -/
theorem exists_typicalProjection_failure_le_stretchedExp (hq : 1 ≤ q) (R : ℕ)
    (hJ : 0 ≤ J) {Δ : ℝ} (hΔ : 0 < Δ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R)
          (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
        (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ Y : Finset ↥Λ, ((edgeBoundary (planeDomainGraph Λ) Y).card : ℝ) ≤ C₀ * n →
          1 - (ManyBody.regionState Ω Y *
              typicalProjection Λ q Ω Y ((n : ℝ) ^ ((3 : ℝ) / 5))).trace.re ≤
            C * Real.exp (-(c * (n : ℝ) ^ ((1 : ℝ) / 10))) :=
  ⟨_, _, by positivity, typicalFailureRate_pos hq R hJ hΔ hC₀,
    typicalProjection_failure_le_stretchedExp hq R hJ hΔ hC₀⟩

/-- The explicit threshold of `eq:amplification-typical-error`: from
`⌈stretchedExpThreshold (2 e^{e/2}) c (1/10) (2K)⌉₊` on, with
`c = typicalFailureRate q R J Δ C₀`, the stretched exponential `2 e^{e/2} e^{-c n^{1/10}}` is at
most `n^{-2K}`. Source: `09-amplification.tex`, lines 304–318. -/
noncomputable def typicalProjectionThreshold (q R : ℕ) (J Δ C₀ : ℝ) (K : ℕ) : ℕ :=
  ⌈Real.stretchedExpThreshold (2 * Real.exp (Real.exp 1 / 2)) (typicalFailureRate q R J Δ C₀)
    (1 / 10) (2 * K)⌉₊

/-- The typical-projection threshold is at least `1`. -/
theorem one_le_typicalProjectionThreshold (q R : ℕ) (J Δ C₀ : ℝ) (K : ℕ) :
    1 ≤ typicalProjectionThreshold q R J Δ C₀ K :=
  Nat.one_le_ceil_iff.mpr (one_pos.trans_le (Real.one_le_powerRatioThreshold _ _ _))

/-- **Typical error of one cut, with an explicit threshold.** From
`typicalProjectionThreshold q R J Δ C₀ K` on, the typical projection at width `n^(3/5)` of every
cut with at most `C₀ n` crossing edges fails with probability at most `δ = n^(-2K)`.
Source: `09-amplification.tex`, lines 304–318, `eq:amplification-typical-error`. -/
theorem typicalProjection_failure_le_inv_pow_of_threshold_le (hq : 1 ≤ q) (R : ℕ)
    (hJ : 0 ≤ J) {Δ : ℝ} (hΔ : 0 < Δ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {K n : ℕ}
    (hn : typicalProjectionThreshold q R J Δ C₀ K ≤ n) (Λ : Finset (ℤ × ℤ))
    (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
        (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
    (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) (Y : Finset ↥Λ)
    (hY : ((edgeBoundary (planeDomainGraph Λ) Y).card : ℝ) ≤ C₀ * n) :
    1 - (ManyBody.regionState Ω Y *
        typicalProjection Λ q Ω Y ((n : ℝ) ^ ((3 : ℝ) / 5))).trace.re ≤
      (n : ℝ) ^ (-(2 * K : ℝ)) :=
  (typicalProjection_failure_le_stretchedExp hq R hJ hΔ hC₀ n
    ((one_le_typicalProjectionThreshold q R J Δ C₀ K).trans hn) Λ h hh hhJ E₀ Ω hΩ hgap
        hspan Y hY).trans
    (Real.mul_exp_neg_le_rpow_neg_of_ceil_stretchedExpThreshold_le (by positivity)
      (typicalFailureRate_pos hq R hJ hΔ hC₀) (by norm_num) hn)

/-- **Typical error of one cut, `eq:amplification-typical-error`.** For every integer
`K`, there is a threshold, depending only on `q, R, J, Δ, C₀` and `K`, beyond which the
typical projection at width `n^(3/5)` of every cut with at most `C₀ n` crossing edges
fails with probability at most `δ = n^(-2K)`.
Source: `09-amplification.tex`, lines 304–318, `eq:amplification-typical-error`. -/
theorem exists_typicalProjection_failure_le_inv_pow (hq : 1 ≤ q) (R : ℕ)
    (hJ : 0 ≤ J) {Δ : ℝ} (hΔ : 0 < Δ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (K : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ (n : ℕ), N ≤ n → ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R)
          (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
        (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ Y : Finset ↥Λ, ((edgeBoundary (planeDomainGraph Λ) Y).card : ℝ) ≤ C₀ * n →
          1 - (ManyBody.regionState Ω Y *
              typicalProjection Λ q Ω Y ((n : ℝ) ^ ((3 : ℝ) / 5))).trace.re ≤
            (n : ℝ) ^ (-(2 * K : ℝ)) :=
  ⟨_, one_le_typicalProjectionThreshold q R J Δ C₀ K,
    fun _ hn => typicalProjection_failure_le_inv_pow_of_threshold_le hq R hJ hΔ hC₀ hn⟩

/-- **The three typical projectors, with an explicit threshold.** From
`typicalProjectionThreshold q R J Δ C₀ K` on, for every gapped ground vector `Ω` of a
finite-range Hamiltonian on a finite domain and every three cuts `X, Y, S₀` with at most
`C₀ n` crossing edges each, the typical projections `P_X, T_Y, Q_{S₀}` at width `w = n^(3/5)`
are orthogonal projections commuting with their regional states, their selected eigenvalues
are positive and lie within `e^{±w}` of `e^{-S}`, and each fails with probability at most
`δ = n^(-2K)`.
Source: `09-amplification.tex`, lines 304–322, `eq:amplification-typical-error`. -/
theorem typicalProjectors_three_cuts_of_threshold_le (hq : 1 ≤ q) (R : ℕ)
    (hJ : 0 ≤ J) {Δ : ℝ} (hΔ : 0 < Δ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (K : ℕ) :
    ∀ (n : ℕ), typicalProjectionThreshold q R J Δ C₀ K ≤ n →
      ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J)
        (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ X Y S₀ : Finset ↥Λ,
          ((edgeBoundary (planeDomainGraph Λ) X).card : ℝ) ≤ C₀ * n →
          ((edgeBoundary (planeDomainGraph Λ) Y).card : ℝ) ≤ C₀ * n →
          ((edgeBoundary (planeDomainGraph Λ) S₀).card : ℝ) ≤ C₀ * n →
          ∀ Z ∈ ({X, Y, S₀} : Finset (Finset ↥Λ)),
            let w := (n : ℝ) ^ ((3 : ℝ) / 5)
            let p := (ManyBody.regionState_isHermitian Z Ω).eigenvalues
            let S := ManyBody.regionEntropy Ω Z
            IsStarProjection (typicalProjection Λ q Ω Z w) ∧
              Commute (typicalProjection Λ q Ω Z w) (ManyBody.regionState Ω Z) ∧
              (∀ i ∈ Entropy.typicalSet p S w,
                0 < p i ∧ Real.exp (-S - w) ≤ p i ∧ p i ≤ Real.exp (-S + w)) ∧
              1 - (ManyBody.regionState Ω Z * typicalProjection Λ q Ω Z w).trace.re ≤
                (n : ℝ) ^ (-(2 * K : ℝ)) := by
  classical
  intro n hn Λ h hh hhJ E₀ Ω hΩ hgap hspan X Y S₀ hX hY hS Z hZ
  have hZb : ((edgeBoundary (planeDomainGraph Λ) Z).card : ℝ) ≤ C₀ * n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl <;> assumption
  obtain ⟨hproj, hcomm, hwin, -⟩ :=
    typicalProjection_failure_le_surprisalTail Ω hΩ Z ((n : ℝ) ^ ((3 : ℝ) / 5))
  exact ⟨hproj, hcomm, hwin,
    typicalProjection_failure_le_inv_pow_of_threshold_le hq R hJ hΔ hC₀ hn Λ h hh hhJ E₀
        Ω hΩ hgap hspan
      Z hZb⟩

/-- **The three typical projectors of the amplification proposition.** For every
integer `K`, beyond a threshold depending only on `q, R, J, Δ, C₀` and `K`, the
following holds for every gapped ground vector `Ω` of a finite-range Hamiltonian on a
finite domain and every three cuts `X, Y, S₀` with at most `C₀ n` crossing edges each.
The typical projections `P_X, T_Y, Q_{S₀}` at width `w = n^(3/5)` are orthogonal
projections commuting with their regional states, their selected eigenvalues are
positive and lie within `e^{±w}` of `e^{-S}`, and each fails with probability at most
`δ = n^(-2K)`.
Source: `09-amplification.tex`, lines 304–322, `eq:amplification-typical-error`. -/
theorem exists_typicalProjectors_three_cuts (hq : 1 ≤ q) (R : ℕ)
    (hJ : 0 ≤ J) {Δ : ℝ} (hΔ : 0 < Δ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (K : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ (n : ℕ), N ≤ n → ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R)
          (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
        (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        ∀ X Y S₀ : Finset ↥Λ,
          ((edgeBoundary (planeDomainGraph Λ) X).card : ℝ) ≤ C₀ * n →
          ((edgeBoundary (planeDomainGraph Λ) Y).card : ℝ) ≤ C₀ * n →
          ((edgeBoundary (planeDomainGraph Λ) S₀).card : ℝ) ≤ C₀ * n →
          ∀ Z ∈ ({X, Y, S₀} : Finset (Finset ↥Λ)),
            let w := (n : ℝ) ^ ((3 : ℝ) / 5)
            let p := (ManyBody.regionState_isHermitian Z Ω).eigenvalues
            let S := ManyBody.regionEntropy Ω Z
            IsStarProjection (typicalProjection Λ q Ω Z w) ∧
              Commute (typicalProjection Λ q Ω Z w) (ManyBody.regionState Ω Z) ∧
              (∀ i ∈ Entropy.typicalSet p S w,
                0 < p i ∧ Real.exp (-S - w) ≤ p i ∧ p i ≤ Real.exp (-S + w)) ∧
              1 - (ManyBody.regionState Ω Z * typicalProjection Λ q Ω Z w).trace.re ≤
                (n : ℝ) ^ (-(2 * K : ℝ)) :=
  ⟨_, one_le_typicalProjectionThreshold q R J Δ C₀ K,
    typicalProjectors_three_cuts_of_threshold_le hq R hJ hΔ hC₀ K⟩

end TNLean.PEPS.AreaLaw
