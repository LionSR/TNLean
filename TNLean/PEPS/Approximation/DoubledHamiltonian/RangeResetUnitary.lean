/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.DoubledHamiltonian.SwappedPlaneInteraction
public import TNLean.PEPS.Approximation.DoubledHamiltonian.SupportedPhysicalBufferGaussian
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.ManyBody.Sites.SupportedUnitary

/-!
# The supported unitary of the information reset at interaction range `R`

Let `Ω` be a gapped ground state of a Hamiltonian of interaction range `R` and term bound `J` on
a finite domain `Λ` with at most `L²` sites, and let `A, C` be disjoint sets of sites with
`I_Ω(A : C) ≤ b`. On two replicas put `Ψ = Ω ⊗ Ω` and `Φ = F_A Ψ`, where `F_A` exchanges the
replicas on `A`. With `B = 1 + b + log L`, this module constructs a unitary `U` on the doubled
system acting on the graph neighbourhood of radius `⌈K B⌉` of the buffer `(A ∪ C)ᶜ` and of the
sites of the supports crossing `A`, with `‖U Ψ - Φ‖ ≤ C L^(-r)`.

The constants are named and depend only on `R, J, Δ, r`:

* `rangeResetRadius R J Δ r = (v T₀ + 15 + r) / (1/2)`, with the graph-ball velocity
  `v = v(R, 2J)` of the doubled Hamiltonian and the cutoff `T₀ = resetCutoff Δ r`;
* `rangeResetFilterPrefactor R J Δ r = 2 C₀(R) (1 + 4 μ_R J) (1 + T₀) + 3`;
* `rangeResetUnitaryPrefactor R J Δ r = 2 rangeResetFilterPrefactor R J Δ r`.

The polynomial-PEPS manuscript treats only site and nearest-neighbour terms on the open square,
which is range one; the statements here extend its reset to range `R`. The range-one
statements on the open square, `ManyBody.SquareInteraction.reset_localized_filter` and
`ManyBody.SquareInteraction.reset_unitary` with `resetRadius` and `resetUnitaryPrefactor`, are
unchanged.

## Main statements

* `ManyBody.PlaneInteraction.reset_localized_filter`: the localized two-sided filter of
  `eq:info-local-two-sided` at range `R`.
* `ManyBody.PlaneInteraction.reset_unitary`: the unitary of `eq:info-reset-unitary` at
  range `R`.

## References

* OpenAI, *Polynomial PEPS approximation of gapped square-grid ground states*,
  September 24, 2026, proof of Lemma 3.3 (`lem:reset`), `02-information.tex`,
  lines 355–599, equations `eq:info-local-two-sided`, `eq:info-reset-polar-errors` and
  `eq:info-reset-unitary`, with `K_loc` at lines 551–554.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

open Matrix QuantumCircuit

open ManyBody (IsGapped groundSpace PlaneInteraction)
open scoped Matrix.Norms.L2Operator

open GaussianFilter (resetCutoff resetCutoff_pos)

noncomputable section

namespace TNLean.PEPS.Approximation

/-! ### The constants of the information reset at range `R` -/

/-- The localization radius coefficient `K = (v T₀ + 15 + r) / μ` of the information reset at
range `R`, with the graph-ball velocity `v = v(R, 2J)` of the doubled Hamiltonian, the decay
rate `μ = 1/2` and the cutoff `T₀ = resetCutoff Δ r`. The range-one coefficient on the open
square is `resetRadius J Δ r`.
Source: `K_loc` of `02-information.tex`, lines 551–554, at range `R`. -/
def rangeResetRadius (R : ℕ) (J Δ r : ℝ) : ℝ :=
  (ManyBody.graphBallLocalizationVelocity R (2 * J) * resetCutoff Δ r + 15 + r) / (1 / 2)

/-- The prefactor `2 C₀(R) (1 + 4 μ_R J) (1 + T₀) + 3` of the two residuals of the localized
filter of the information reset at range `R`. The summand `3` bounds the Gaussian and
truncation errors, the rest the localization error.
Source: `02-information.tex`, lines 551–562, equation `eq:info-local-two-sided`, at range `R`. -/
def rangeResetFilterPrefactor (R : ℕ) (J Δ r : ℝ) : ℝ :=
  2 * ManyBody.graphBallLocalizationPrefactor R * (1 + swapBoundaryCoefficient R * J) *
    (1 + resetCutoff Δ r) + 3

/-- The prefactor `2 C` of the error `‖U Ψ - Φ‖ ≤ 2 C L^(-r)` of the unitary of the information
reset at range `R`, with `C = rangeResetFilterPrefactor R J Δ r`.
Source: `02-information.tex`, lines 563–599, at range `R`. -/
def rangeResetUnitaryPrefactor (R : ℕ) (J Δ r : ℝ) : ℝ := 2 * rangeResetFilterPrefactor R J Δ r

theorem rangeResetRadius_pos (R : ℕ) {J Δ r : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hr : 0 ≤ r) :
    0 < rangeResetRadius R J Δ r := by
  have := ManyBody.graphBallLocalizationVelocity_nonneg R (by linarith : (0 : ℝ) ≤ 2 * J)
  have := resetCutoff_pos hΔ hr
  unfold rangeResetRadius; positivity

theorem rangeResetFilterPrefactor_pos (R : ℕ) {J Δ r : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hr : 0 ≤ r) : 0 < rangeResetFilterPrefactor R J Δ r := by
  have := ManyBody.graphBallLocalizationPrefactor_pos R
  have := resetCutoff_pos hΔ hr
  have := swapBoundaryCoefficient_nonneg R
  unfold rangeResetFilterPrefactor; positivity

theorem rangeResetUnitaryPrefactor_pos (R : ℕ) {J Δ r : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hr : 0 ≤ r) : 0 < rangeResetUnitaryPrefactor R J Δ r :=
  mul_pos two_pos (rangeResetFilterPrefactor_pos R hJ hΔ hr)

end TNLean.PEPS.Approximation

namespace ManyBody.PlaneInteraction

open TNLean.PEPS.Approximation

variable {Λ : Finset (ℤ × ℤ)} {q R : ℕ} {J : ℝ}

/-- **The localized two-sided filter of the information reset at range `R`, with explicit
constants.** Let `Ω` be a gapped ground state of a Hamiltonian `h` of range `R` and term bound
`J ≥ 0` on a finite domain with at most `L²` sites, and let `A, C` be disjoint with
`I_Ω(A : C) ≤ b`. With `B = 1 + b + log L`, put `Ψ = Ω ⊗ Ω` and `Φ = F_A Ψ` on paired sites.
Then there are a real `z ≥ exp (-2 b)` and a contraction `M` acting on the graph neighbourhood
of radius `⌈K B⌉` of the buffer `(A ∪ C)ᶜ` and of the sites of the supports crossing `A`, with
`‖M Ψ - z Φ‖` and `‖Mᴴ Φ - z Ψ‖` at most `C exp (-10 b) L^(-r)`, for
`K = rangeResetRadius R J Δ r` and `C = rangeResetFilterPrefactor R J Δ r`.

The manuscript treats range one only; this extends its estimate to range `R`.
Source: `02-information.tex`, lines 355–562, with `K_loc` at lines 551–554. -/
theorem reset_localized_filter (hq : 1 ≤ q) (hJ : 0 ≤ J) {Δ r : ℝ} (hΔ : 0 < Δ)
    (hr : 0 ≤ r) {L : ℕ} (hL : 1 ≤ L) (hΛ : Λ.card ≤ L ^ 2) (h : PlaneInteraction Λ q R)
        (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
    (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    (A C : Finset ↥Λ) (hAC : Disjoint A C) (b : ℝ) (hb : 0 ≤ b)
    (hI : ManyBody.regionMutualInformation Ω A C ≤ b) :
    let pr := Equiv.arrowProdEquivProdArrow ↥Λ (fun _ ↦ Fin q) fun _ ↦ Fin q
    let p := pr.symm.trans (Equiv.arrowCongr (Equiv.refl ↥Λ) finProdFinEquiv)
    let F := reindex p p (reindex pr pr (ManyBody.pairSwapOp A))
    let ψ : (↥Λ → Fin (q * q)) → ℂ := fun c ↦ Ω (p.symm c).1 * Ω (p.symm c).2
    let B := ManyBody.graphNeighborhood (ManyBody.planeDomainGraph Λ)
      ((A ∪ C)ᶜ ∪ crossingSites Λ R A) ⌈rangeResetRadius R J Δ r * (1 + b + Real.log L)⌉₊
    ‖WithLp.toLp 2 ψ‖ = 1 ∧ ‖WithLp.toLp 2 (F *ᵥ ψ)‖ = 1 ∧
    ∃ (z : ℝ) (M : Matrix (↥Λ → Fin (q * q)) (↥Λ → Fin (q * q)) ℂ),
      Real.exp (-2 * b) ≤ z ∧
      M ∈ ManyBody.supportedOperators (fun _ ↦ Fin (q * q)) B ∧ ‖M‖ ≤ 1 ∧
      ‖WithLp.toLp 2 (M *ᵥ ψ) - (z : ℂ) • WithLp.toLp 2 (F *ᵥ ψ)‖ ≤
        rangeResetFilterPrefactor R J Δ r * Real.exp (-10 * b) * (L : ℝ) ^ (-r) ∧
      ‖WithLp.toLp 2 (Mᴴ *ᵥ (F *ᵥ ψ)) - (z : ℂ) • WithLp.toLp 2 ψ‖ ≤
        rangeResetFilterPrefactor R J Δ r * Real.exp (-10 * b) * (L : ℝ) ^ (-r) := by
  intro pr p F ψ B
  refine reset_localized_filter_of_supported_gaussian.{0, 0}
    (v := ManyBody.graphBallLocalizationVelocity R (2 * J)) (K := rangeResetRadius R J Δ r)
    hΔ hr (mul_pos two_pos (ManyBody.graphBallLocalizationPrefactor_pos R)).le
    (mul_nonneg (swapBoundaryCoefficient_nonneg R) hJ) (Nat.cast_nonneg _)
    (by exact_mod_cast hΛ) hL (by rw [rangeResetRadius]; apply le_of_eq; ring)
    A C hAC p h.hamiltonian E₀ Ω (ManyBody.Interaction.isHermitian_hamiltonian hh)
    hΩ hgap hspan b hb hI (· ∈ ManyBody.supportedOperators (fun _ ↦ Fin (q * q)) B)
    fun W hT ↦ ?_
  obtain ⟨_, -, -, -, -, hM⟩ := h.supported_buffer_gaussian_integral hq hJ hh hhJ A C hAC W
    ⌈rangeResetRadius R J Δ r * (1 + b + Real.log L)⌉₊
  exact ⟨_, hM _ _ hT⟩

/-- **The unitary of the information reset at range `R`, with explicit constants.** In the
setting of `reset_localized_filter`, there is a unitary `U` acting on the graph neighbourhood
of radius `⌈K B⌉` of the buffer `(A ∪ C)ᶜ` and of the sites of the supports crossing `A`, with
`‖U Ψ - Φ‖ ≤ C L^(-r)` for `K = rangeResetRadius R J Δ r` and
`C = rangeResetUnitaryPrefactor R J Δ r`. It is the polar factor of `M / z` on the same support.

The manuscript treats range one only; this extends its reset to range `R`.
Source: `02-information.tex`, lines 563–599, equations `eq:info-reset-polar-errors` and
`eq:info-reset-unitary`. -/
theorem reset_unitary (hq : 1 ≤ q) (hJ : 0 ≤ J) {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) (hΛ : Λ.card ≤ L ^ 2) (h : PlaneInteraction Λ q R)
        (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
    (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    (A C : Finset ↥Λ) (hAC : Disjoint A C) (b : ℝ) (hb : 0 ≤ b)
    (hI : ManyBody.regionMutualInformation Ω A C ≤ b) :
    let pr := Equiv.arrowProdEquivProdArrow ↥Λ (fun _ ↦ Fin q) fun _ ↦ Fin q
    let p := pr.symm.trans (Equiv.arrowCongr (Equiv.refl ↥Λ) finProdFinEquiv)
    let F := reindex p p (reindex pr pr (ManyBody.pairSwapOp A))
    let ψ : (↥Λ → Fin (q * q)) → ℂ := fun c ↦ Ω (p.symm c).1 * Ω (p.symm c).2
    let B := ManyBody.graphNeighborhood (ManyBody.planeDomainGraph Λ)
      ((A ∪ C)ᶜ ∪ crossingSites Λ R A) ⌈rangeResetRadius R J Δ r * (1 + b + Real.log L)⌉₊
    ‖WithLp.toLp 2 ψ‖ = 1 ∧ ‖WithLp.toLp 2 (F *ᵥ ψ)‖ = 1 ∧
    ∃ U : Matrix (↥Λ → Fin (q * q)) (↥Λ → Fin (q * q)) ℂ,
      U ∈ unitaryGroup (↥Λ → Fin (q * q)) ℂ ∧
      U ∈ ManyBody.supportedOperators (fun _ ↦ Fin (q * q)) B ∧
      ‖WithLp.toLp 2 (U *ᵥ ψ) - WithLp.toLp 2 (F *ᵥ ψ)‖ ≤
        rangeResetUnitaryPrefactor R J Δ r * (L : ℝ) ^ (-r) := by
  intro pr p F ψ B
  obtain ⟨hψn, hφn, z, M, hz, hMsupp, -, hfwd, hrev⟩ :=
    h.reset_localized_filter hq hJ hΔ hr hL hΛ hh hhJ E₀ Ω hΩ hgap hspan A C hAC b hb hI
  obtain ⟨U, hU, hUsupp, hUerr⟩ :=
    ManyBody.exists_supported_unitary_of_two_sided (ψ := WithLp.toLp 2 ψ)
      (φ := WithLp.toLp 2 (F *ᵥ ψ)) hMsupp hb hz hfwd hrev
  exact ⟨hψn, hφn, U, hU, hUsupp, hUerr.trans_eq (by rw [rangeResetUnitaryPrefactor])⟩

end ManyBody.PlaneInteraction
