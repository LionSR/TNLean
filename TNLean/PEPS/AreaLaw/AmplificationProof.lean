/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.PoissonWord.LocalConstraintProducts
public import TNLean.PEPS.AreaLaw.Operators.RestoringOperator.RadiusBound
public import QICLean.Probability.PoissonWord.PoissonContractionDecay
public import TNLean.PEPS.AreaLaw.BoundaryTheorem
public import TNLean.PEPS.AreaLaw.Operators.RestoringOperator.TypicalProjectors
public import QICLean.ManyBody.PoissonWord.LatticeOmission
import TNLean.PEPS.AreaLaw.AmplificationCutClearance
import TNLean.PEPS.AreaLaw.AmplificationFromLocalApproximation
import TNLean.PEPS.AreaLaw.Operators.RestoringOperator.GoodRealizationUnitary
import QICLean.Analysis.Norm.MatrixKroneckerContraction
import QICLean.Channel.Dilation.RestoringNorm
import QICLean.ManyBody.Sites.Lattice.IntegerRectangle
import QICLean.Probability.PoissonWord.ContractionWord

/-!
# Proposition 10.2: amplification

This module proves Proposition 10.2 of the two-dimensional area-law manuscript
(`prop:amplification`) for every gapped finite-domain Hamiltonian: under the collar
hypotheses, at every large scale there is a radius `r ≤ C_M n^((1-ε)/α)` such that every
part of the target `X = A ∩ T` has mutual information at most `C_M n^(-M)` with every
physical set avoiding the graph neighborhood `N_{2r}(S₀)`, and the neighborhood lies in the
cut when the target is far from the cut endpoints.

The proof follows the source. `amplifiedEstimate_of_approximate_groundProjection` reduces the
statement to one step: for a column operator `B` acting on `S₀`, with
`‖B‖ ≤ M₀ = e^{(𝓘+3w)/2}`, and `ζ = B (Ω ⊗ ξ)`, find an operator on `N_{2r}(S₀)` which takes `ζ`
close to its ground component and whose adjoint nearly fixes `Ω`. The clocks run for
the time `t_*` and the radius `r` of `eq:amplification-time-choice`. On one clock
realization, the excited-state decay bounds the excited component of `ζ`, the omission
estimate of the local-products lemma bounds the omitted events, and the truncation estimate
bounds the radius truncation. Markov's inequality and a union bound select a realization on
which all three are at most `n^{-K}`, `K = 4(M + 2)`. Its truncated product is the operator
sought.

## Main statements

* `TNLean.PEPS.AreaLaw.amplificationBound`: Proposition 10.2.
* `TNLean.PEPS.AreaLaw.amplificationBoundAt_explicit`: Proposition 10.2 with the constant
  `amplificationConstant` and the threshold `amplificationThreshold`, explicit functions of
  `q, R, J, Δ, C₀, M`.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026,
  Proposition 10.2 (`prop:amplification`), `09-amplification.tex`, lines 261–296 (statement)
  and 298–576 (proof); Lemma 10.1 (`lem:amplification-local-products`), lines 42–72, and
  `eq:amplification-excited-decay`, lines 237–253.
  Source revision: `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Independently formalized from the manuscript; no upstream Lean proof text is reused.
-/

@[expose] public section

section LatticeExcitedDecay

/-!
## Excited-state decay for the exact lattice constraints

The fresh exact positive constraints of a finite induced-domain Hamiltonian
annihilate its original ground vector. Their sum has gap `Δ / c_*`, with
`c_*` the normalization of the positive replacement. Chronological products of their
complementary square roots therefore suppress the component orthogonal to
that ground vector in squared-norm expectation, with any finite spectator.
The expectation uses the concrete fixed-time Poisson-word probability law.

### References

* OpenAI, *A two-dimensional area law from a global spectral gap*,
  September 24, 2026, `09-amplification.tex`, lines 237–253,
  `eq:amplification-excited-decay`, at revision
  `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
  The exact positive replacement is `03-quasilocal.tex`, lines 220–246,
  Proposition 4.3. Independently formalized from the manuscript;
  no upstream Lean text is reused.
-/

noncomputable section

open Matrix MeasureTheory SpectralFilter
open scoped Kronecker NNReal MatrixOrder ComplexOrder Matrix.Norms.L2Operator

open ManyBody (IsGapped groundSpace AdmissibleSupport PlaneInteraction)

namespace TNLean.PEPS.AreaLaw

/-- The literal exact lattice constraint product has an integrable squared
excited-component norm and the original full-gap exponential decay rate,
including arbitrary entangled finite spectators.
Source: area law, `09-amplification.tex`, lines 237–253,
`eq:amplification-excited-decay`. -/
theorem latticeConstraintWord_excitedProjection_decay
    {p : ℕ} (hp : 1 ≤ p) (R : ℕ) {J Δ : ℝ} (hΔ : 0 < Δ)
    {q : ℕ} [NeZero q] (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R)
        (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
    (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1) (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω})
    {Aux : Type*} [Fintype Aux] [DecidableEq Aux]
    (ζ : EuclideanSpace ℂ ((↥Λ → Fin q) × Aux)) (t : ℝ≥0) :
    let cs := positiveNormalization p (Δ / 2) J
    let k := h.positiveTerm p J Δ Ω
    let ξ := toEuclideanLin
      ((1 - vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ⊗ₖ
        (1 : Matrix Aux Aux ℂ)) ζ
    Integrable (poissonContractionWordEnergy k ξ)
        (PoissonWord.measure (AdmissibleSupport Λ R) t) ∧
      (∫ w, poissonContractionWordEnergy k ξ w
        ∂PoissonWord.measure (AdmissibleSupport Λ R) t) ≤
        Real.exp (-(Δ / cs) * (t : ℝ)) * ‖ξ‖ ^ 2 := by
  have hHΩ := ManyBody.mulVec_eq_of_groundSpace_eq_span hspan
  have hgap := hgap.posSemidef_sub_smul_one
      (ManyBody.Interaction.isHermitian_hamiltonian hh) hΩ hspan
  exact Matrix.poissonContractionWord_excitedProjection_decay _
    (ManyBody.Interaction.positiveTerm_le_one hp hh hhJ hΔ hΩ) hΩ
    (fun i => WithLp.ofLp_injective 2
      (ManyBody.Interaction.positiveTerm_mulVec_eq_zero hp hh hΔ hΩ hHΩ hgap i))
    (ManyBody.Interaction.smul_one_sub_vecMulVec_le_sum_positiveTerm hp hh hhJ hΔ hΩ hHΩ hgap) ζ t

end TNLean.PEPS.AreaLaw

end

end LatticeExcitedDecay

open Matrix MeasureTheory SpectralFilter QuantumCircuit
open scoped Kronecker NNReal ComplexOrder MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

open ManyBody

namespace TNLean.PEPS.AreaLaw

/-- The spectral gap `g_a = Δ / c_*` of the positive-constraint Hamiltonian `∑ᵢ kᵢ` at the
power `p = 10⁶`, with `c_* = positiveNormalization p (Δ / 2) J = max 1 (J (‖f_{p,Δ/2}‖₁ + 1))`.
It is linear in `Δ` through the numerator and decays like `1 / J` once `J (‖f‖₁ + 1) ≥ 1`; the
filter norm `‖f_{p,Δ/2}‖₁` carries the remaining `Δ` dependence. Source:
`eq:amplification-excited-decay`, `09-amplification.tex`, lines 237–253. -/
noncomputable def amplificationGap (J Δ : ℝ) : ℝ :=
  Δ / positiveNormalization Exponents.amplificationPower (Δ / 2) J

/-- The prefactor `C₃` of the tail of the positive constraints at the power `p = 10⁶`
(Proposition 4.3, `03-quasilocal.tex`, lines 220–334). -/
noncomputable def amplificationTailConst (R : ℕ) (J Δ : ℝ) : ℝ :=
  latticePositiveConstraintConst R J Δ Exponents.amplificationPower

/-- The rate `c₃` of the tail of the positive constraints at the power `p = 10⁶`
(Proposition 4.3, `03-quasilocal.tex`, lines 220–334). -/
noncomputable def amplificationTailRate (R : ℕ) (J Δ : ℝ) : ℝ :=
  latticePositiveConstraintRate R J Δ Exponents.amplificationPower

/-- The common decay rate `c = min(c_t, γ)` of the truncation and omission estimates, with
`c_t = c₃ / 2` and `γ = channelOmissionExponent c₃ α` at `α = p / (p + 1)`, `p = 10⁶`, where `c₃`
is the rate of the tail of the positive constraints. Source: `09-amplification.tex`, lines 42–72
and 466–476. -/
noncomputable def amplificationDecayRate (R : ℕ) (J Δ : ℝ) : ℝ :=
  min (amplificationTailRate R J Δ / 2) (channelOmissionExponent (amplificationTailRate R J Δ)
    (kernelExponent Exponents.amplificationPower))

/-- The time rate `v_o = channelOmissionRate C₃ 2 μ_R c₃ α` of the omission estimate, with
`μ_R = 2^{2R(R+1)}` and `α = p / (p + 1)`, `p = 10⁶`. Source: `09-amplification.tex`,
lines 42–72 and 139–215. -/
noncomputable def amplificationTimeRate (R : ℕ) (J Δ : ℝ) : ℝ :=
  channelOmissionRate (amplificationTailConst R J Δ) 2
    ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) (amplificationTailRate R J Δ)
    (kernelExponent Exponents.amplificationPower)

/-- The common prefactor `C_g = C_t + A_o` of the truncation and omission estimates, with
`C_t = constraintWordTruncationPrefactor μ_R C₃ = 2 μ_R √C₃`, `μ_R = 2^{2R(R+1)}`, and
`A_o = channelOmissionPrefactor C₃ 2 μ_R c₃ α` at `α = p / (p + 1)`, `p = 10⁶`. Source:
`09-amplification.tex`, lines 42–72 and 466–476. -/
noncomputable def amplificationPrefactor (R : ℕ) (J Δ : ℝ) : ℝ :=
  constraintWordTruncationPrefactor ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ)
      (amplificationTailConst R J Δ) +
    channelOmissionPrefactor (amplificationTailConst R J Δ) 2
      ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) (amplificationTailRate R J Δ)
      (kernelExponent Exponents.amplificationPower)

private theorem one_le_amplificationPower : 1 ≤ Exponents.amplificationPower := by
  norm_num [Exponents.amplificationPower]

/-- The gap of the positive-constraint Hamiltonian is positive. -/
theorem amplificationGap_pos (J : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) : 0 < amplificationGap J Δ :=
  div_pos hΔ (positiveNormalization_pos _ _ J)

/-- The rate of the tail of the positive constraints is positive. -/
theorem amplificationTailRate_pos (R : ℕ) (J : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < amplificationTailRate R J Δ :=
  latticePositiveConstraintRate_pos one_le_amplificationPower R J hΔ

/-- The common decay rate is positive. -/
theorem amplificationDecayRate_pos (R : ℕ) (J : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < amplificationDecayRate R J Δ :=
  lt_min (half_pos (amplificationTailRate_pos R J hΔ))
    (channelOmissionExponent_pos (amplificationTailRate_pos R J hΔ) _)

/-- The time rate of the omission estimate is positive. -/
theorem amplificationTimeRate_pos (R : ℕ) (J Δ : ℝ) : 0 < amplificationTimeRate R J Δ :=
  channelOmissionRate_pos (Nat.cast_nonneg _) _ _ _ _

/-- The constant `C₂` of Proposition 10.2 at the integer `M`:
`C₂ = max(C_rad, 8 √9 (1 + C₀ log q))`, where `K = 4 (M + 2)`, `α = p / (p + 1)` with
`p = 10⁶`, `ε = 10⁻⁵`, `g_a = amplificationGap J Δ`, `c = amplificationDecayRate R J Δ`,
`v_o = amplificationTimeRate R J Δ`, `C' = amplificationRadiusConstant g_a v_o c
= (g_a / 2 + 2 v_o + 12) / c` and `C_rad = amplificationRadiusCoefficient g_a C' C₀ α ε K`.
The first term bounds the radius (`eq:amplification-radius`); through the factor `6 / g_a` of
the clock time it behaves like `g_a^{-1/α}` as `g_a → 0`, so it carries the `J / Δ` dependence
of the gap, together with that of `v_o` and `c`. The second term bounds the output information
(`eq:amplification-output`) and is independent of `J` and `Δ`. Source: `09-amplification.tex`,
lines 453–499 and 541–569. -/
noncomputable def amplificationConstant (q R : ℕ) (J Δ C₀ : ℝ) (M : ℕ) : ℝ :=
  max (amplificationRadiusCoefficient (amplificationGap J Δ)
      (amplificationRadiusConstant (amplificationGap J Δ) (amplificationTimeRate R J Δ)
        (amplificationDecayRate R J Δ))
      C₀ (kernelExponent Exponents.amplificationPower) (Exponents.amplificationEpsilon : ℝ)
      (4 * (M + 2)))
    (8 * √9 * (1 + C₀ * Real.log q))

/-- The threshold `N₂ = max(N_g, N_t)` of the radius and output bounds of Proposition 10.2 at
the integer `M`: `N_g = goodRealizationThreshold C_g C₀ c α` selects a good clock realization,
with `C_g = amplificationPrefactor R J Δ` and `c = amplificationDecayRate R J Δ`, and
`N_t = typicalProjectionThreshold q R J Δ C₀ K`, `K = 4 (M + 2)`, makes the three typical
projections fail with probability at most `n^{-2K}`. The threshold `N_t` depends on `J / Δ`
through the rate `typicalFailureRate`, which carries the factor `(1 + J / Δ)^{-1/2}`. The cut
clearance of Proposition 10.2 needs in addition `n ≥ Exponents.collarRadiusThreshold C₂ 1`.
Source: `09-amplification.tex`, lines 304–322 and 453–499. -/
noncomputable def amplificationThreshold (q R : ℕ) (J Δ C₀ : ℝ) (M : ℕ) : ℕ :=
  max (goodRealizationThreshold (amplificationPrefactor R J Δ) C₀ (amplificationDecayRate R J Δ)
      (kernelExponent Exponents.amplificationPower))
    (typicalProjectionThreshold q R J Δ C₀ (4 * (M + 2)))

/-- The constant of Proposition 10.2 is nonnegative. -/
theorem amplificationConstant_nonneg (q R : ℕ) (J Δ : ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (M : ℕ) :
    0 ≤ amplificationConstant q R J Δ C₀ M :=
  le_max_of_le_right (by have := Real.log_natCast_nonneg q; positivity)

/-- With no local states, or with a negative interaction bound, a gapped ground state exists
only on the empty domain. Source: `09-amplification.tex`, lines 261–296. -/
private theorem isEmpty_of_amplification_degenerate {q R : ℕ} {J : ℝ} {Λ : Finset (ℤ × ℤ)}
    {h : PlaneInteraction Λ q R} (hhJ : ∀ X, ‖h.term X‖ ≤ J)
    {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1) (hdeg : q = 0 ∨ J < 0) :
    IsEmpty ↥Λ := by
  by_contra hne
  rw [not_isEmpty_iff] at hne
  obtain ⟨v⟩ := hne
  rcases hdeg with hq0 | hJneg
  · subst hq0
    have : IsEmpty (↥Λ → Fin 0) := ⟨fun c => (c v).elim0⟩
    have hz : Ω = 0 := by
      ext c
      exact (IsEmpty.false c).elim
    rw [hz, norm_zero] at hΩ
    exact zero_ne_one hΩ
  · have hadm : IsAdmissibleSupport Λ R {v} := ⟨Finset.singleton_nonempty v,
      fun x hx y hy => by
        rw [Finset.mem_singleton] at hx hy
        subst hx hy
        exact ⟨SimpleGraph.Walk.nil, Nat.zero_le _⟩⟩
    linarith [hhJ ⟨{v}, hadm⟩, norm_nonneg (h.term ⟨{v}, hadm⟩)]

/-- **A local approximation of the ground projection from the clocks.** Let `B` be a column
operator whose blocks act on `S₀`, with `‖B‖ ≤ M₀`, let `ξ` be a unit vector and
`ζ = B (Ω ⊗ ξ)`. On the clocks of time `t_*`, the excited-state decay, the omission estimate of
the local-products lemma and the truncation estimate, with Markov's inequality and a union bound,
give one realization on which the excited component, the omitted events and the radius truncation
are all at most `n^{-K}`. Its truncated product `L'` acts on `N_{2r}(S₀)`, takes `ζ` to within
`3 n^{-K}` of its ground component, and its adjoint moves `Ω` by at most `n^{-K}`. Source:
`09-amplification.tex`, lines 42–72, 237–253 and 453–519. -/
private theorem exists_approximate_groundProjection {q R : ℕ} [NeZero q]
    {J Δ C₀ : ℝ} (hΔ : 0 < Δ) (hC₀ : 0 < C₀) {M n : ℕ}
    (hnN : amplificationThreshold q R J Δ C₀ M ≤ n) {Λ : Finset (ℤ × ℤ)}
    {h : PlaneInteraction Λ q R} (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X, ‖h.term X‖ ≤ J) {E₀ : ℝ} {Ω : EuclideanSpace ℂ (↥Λ → Fin q)} (hΩ : ‖Ω‖ = 1)
    (hgap : IsGapped h.hamiltonian E₀ Δ)
    (hspan : groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω}) {S₀ : Finset ↥Λ}
    (hcard : (S₀.card : ℝ) ≤ C₀ * (n : ℝ) ^ 2) {I w : ℝ} (hI0 : 0 ≤ I) (hw0 : 0 ≤ w)
    {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    {Bp : Matrix ((↥Λ → Fin q) × Anc) ((↥Λ → Fin q) × Anc) ℂ}
    (hBblocks : ∀ x y : Anc,
      (Matrix.of fun σ τ => Bp (σ, x) (τ, y)) ∈ ManyBody.supportedOperators (fun _ ↦ Fin q) S₀)
    {ξb : Anc → ℂ} (hBn : ‖Bp‖ ≤ Real.exp ((I + 3 * w) / 2)) (hξb : ‖WithLp.toLp 2 ξb‖ = 1) :
    let pw := Exponents.amplificationPower
    let K := 4 * (M + 2)
    let g := amplificationGap J Δ
    let c := amplificationDecayRate R J Δ
    let t := amplificationTime g I w K n
    let r := amplificationRadius (amplificationRadiusConstant g (amplificationTimeRate R J Δ) c)
      (kernelExponent pw) t K n
    let ε : ℝ := ((n : ℝ) ^ K)⁻¹
    let I₂ := (1 : Matrix Anc Anc ℂ)
    let Pg := vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))
    let ζ := Bp *ᵥ fun x => WithLp.ofLp Ω x.1 * ξb x.2
    ‖WithLp.toLp 2 ζ‖ ≤ Real.exp ((I + 3 * w) / 2) →
    ∃ L ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
        (graphNeighborhood (planeDomainGraph Λ) S₀ (2 * r)),
      ‖WithLp.toLp 2 ((L ⊗ₖ I₂) *ᵥ ζ - (Pg ⊗ₖ I₂) *ᵥ ζ)‖ ≤ 3 * ε ∧
        ‖WithLp.toLp 2 (Lᴴ *ᵥ WithLp.ofLp Ω) - Ω‖ ≤ ε := by
  intro pw K g c t r ε I₂ Pg ζ hζn
  set M₀ := Real.exp ((I + 3 * w) / 2)
  let a : AdmissibleSupport Λ R → ↥Λ := fun Z => Z.property.1.choose
  let k := h.positiveTerm pw J Δ Ω
  let Pr := fun i : AdmissibleSupport Λ R => a i ∈ graphNeighborhood (planeDomainGraph Λ) S₀ r
  let Dl := fun l : List (AdmissibleSupport Λ R) =>
    ((l.reverse.map fun i => CFC.sqrt (1 - k i)).prod ⊗ₖ I₂) *ᵥ ζ
  let Dret := fun u : PoissonWord.Word (AdmissibleSupport Λ R) =>
    contractionWord (fun i : {i // Pr i} => k i) (PoissonWord.partitionWords Pr u).1.1
      (PoissonWord.partitionWords Pr u).1.2
  let Lt := fun u : PoissonWord.Word (AdmissibleSupport Λ R) =>
    contractionWord (fun i : {i // Pr i} =>
        ManyBody.regionExpectation (graphBall (planeDomainGraph Λ) (a i) r) (k i))
      (PoissonWord.partitionWords Pr u).1.1 (PoissonWord.partitionWords Pr u).1.2
  have hpw : 1 ≤ pw := one_le_amplificationPower
  set α := kernelExponent pw with hαdef
  have hα : 0 < α := kernelExponent_pos hpw
  have hK1 : 1 ≤ K := by omega
  have hμ : (0 : ℝ) ≤ ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hC₃ : 0 ≤ amplificationTailConst R J Δ := latticePositiveConstraintConst_nonneg R J Δ pw
  have hc₃ : 0 < amplificationTailRate R J Δ := amplificationTailRate_pos R J hΔ
  set ct := amplificationTailRate R J Δ / 2 with hctdef
  set γ := channelOmissionExponent (amplificationTailRate R J Δ) α with hγdef
  have hcdef : c = min ct γ := rfl
  have hc : 0 < c := amplificationDecayRate_pos R J hΔ
  set Ct := constraintWordTruncationPrefactor ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ)
    (amplificationTailConst R J Δ) with hCtdef
  have hCt : 0 ≤ Ct := constraintWordTruncationPrefactor_nonneg hμ _
  set Ao := channelOmissionPrefactor (amplificationTailConst R J Δ) 2
    ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) (amplificationTailRate R J Δ) α with hAodef
  have hAo : 0 ≤ Ao := channelOmissionPrefactor_nonneg hμ _ 2 _ _
  set vo := amplificationTimeRate R J Δ with hvodef
  have hvo : 0 < vo := amplificationTimeRate_pos R J Δ
  have hg : 0 < g := amplificationGap_pos J hΔ
  set Cg := Ct + Ao with hCgdef
  have hCg : 0 ≤ Cg := add_nonneg hCt hAo
  have hNg : goodRealizationThreshold Cg C₀ c α ≤ n := (le_max_left _ _).trans hnN
  have hKlog : 0 ≤ (K : ℝ) * Real.log n :=
    mul_nonneg (Nat.cast_nonneg K) (Real.log_natCast_nonneg n)
  have ht0 : 0 ≤ t :=
    mul_nonneg (div_nonneg (by norm_num) hg.le) (add_nonneg (add_nonneg hI0 hw0) hKlog)
  have ha : ∀ Z, a Z ∈ Z.val := fun Z => Z.property.1.choose_spec
  obtain ⟨hk, -, -, htail, -⟩ := latticePositiveConstraints hΔ hh hhJ ha hΩ hgap hspan hpw
  have hfiber (x : ↥Λ) : ((Finset.univ.filter fun i => a i = x).card : ℝ) ≤
      ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) := by
    exact_mod_cast card_anchor_fiber_le a ha x
  let tt : ℝ≥0 := ⟨t, ht0⟩
  let μ := PoissonWord.measure (AdmissibleSupport Λ R) tt
  let ξe := toEuclideanLin ((1 - Pg) ⊗ₖ I₂) (WithLp.toLp 2 ζ)
  have hPg : IsStarProjection Pg :=
    Entropy.blankOuterProduct_isStarProjection _ (by simpa using hΩ)
  have hξen : ‖ξe‖ ≤ M₀ := by
    have h := ((1 - Pg) ⊗ₖ I₂).l2_opNorm_mulVec (WithLp.toLp 2 ζ)
    have h1 : ‖(1 - Pg) ⊗ₖ I₂‖ ≤ 1 :=
      (l2_opNorm_kronecker_one_le _).trans hPg.one_sub.norm_le
    calc ‖ξe‖ ≤ _ := h
      _ ≤ 1 * M₀ := mul_le_mul h1 hζn (norm_nonneg _) zero_le_one
      _ = M₀ := one_mul _
  -- The three random variables on one clock realization.
  let Xrv : PoissonWord.Word (AdmissibleSupport Λ R) → ℝ := fun u =>
    ‖toEuclideanLin (contractionWord k u.1 u.2 ⊗ₖ I₂) ξe‖
  let Yrv : PoissonWord.Word (AdmissibleSupport Λ R) → ℝ := fun u =>
    ‖WithLp.toLp 2 (Dl (List.ofFn u.2) - Dl ((List.ofFn u.2).filter fun i => decide (Pr i)))‖
  let Zrv : PoissonWord.Word (AdmissibleSupport Λ R) → ℝ := fun u => M₀ * ‖Dret u - Lt u‖
  obtain ⟨hXint, hXle⟩ := latticeConstraintWord_excitedProjection_decay hpw R hΔ Λ h hh hhJ E₀ Ω
    hΩ hgap hspan (WithLp.toLp 2 ζ) tt
  have hXint : Integrable (fun u => Xrv u ^ 2) μ := hXint
  have hXle : (∫ u, Xrv u ^ 2 ∂μ) ≤ Real.exp (-g * t) * ‖ξe‖ ^ 2 := hXle
  obtain ⟨hYint, hYle⟩ := domainConstraintWord_omission hC₃ hμ hc₃ hα (kernelExponent_le_one pw)
    (fun i => (hk i).1) (fun i => (hk i).2.1) hfiber (fun i l => (htail i l).2.2) hΩ
    (fun i => (hk i).2.2) hBblocks hξb r tt
  have hYint : Integrable Yrv μ := hYint
  have hYle : (∫ u, Yrv u ∂μ) ≤ Ao * t * S₀.card * ‖Bp‖ *
      Real.exp (vo * t - γ * (r : ℝ) ^ α) := hYle
  obtain ⟨hZint, hZle, hLt⟩ := domainConstraintWord_truncation hC₃ hμ (fun i => (hk i).1)
    (fun i => (hk i).2.1) hfiber (fun i l => (htail i l).2.2) S₀ r tt
  have hZint : Integrable (fun u => ‖Dret u - Lt u‖) μ := hZint
  have hZle : (∫ u, ‖Dret u - Lt u‖ ∂μ) ≤ Ct * t * S₀.card * (1 + (r : ℝ)) ^ 2 *
      Real.exp (-(ct * (r : ℝ) ^ α)) := hZle
  have hLt : ∀ u, ‖Lt u‖ ≤ 1 ∧ Lt u ∈ ManyBody.supportedOperators (fun _ ↦ Fin q)
      (graphNeighborhood (planeDomainGraph Λ) S₀ (2 * r) : Finset ↥Λ) := hLt
  -- Markov's inequality and a union bound: a good realization.
  have hrα : 0 ≤ (r : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg r) α
  have hS0 : (0 : ℝ) ≤ S₀.card := Nat.cast_nonneg _
  have hM₀0 : 0 ≤ M₀ := (Real.exp_pos _).le
  obtain ⟨u0, hXu, hYu, hZu⟩ := good_realization_of_threshold_le hg hvo.le hc hCg hC₀.le hα hK1
    n hNg I w hI0 hw0 S₀.card hcard μ Xrv Yrv Zrv hXint
    (Filter.Eventually.of_forall fun u => norm_nonneg _) hYint
    (Filter.Eventually.of_forall fun u => mul_nonneg hM₀0 (norm_nonneg _))
    (hZint.const_mul M₀)
    (by
      have h1 : Real.exp (-g * t) * ‖ξe‖ ^ 2 ≤ Real.exp (-(g * t)) * M₀ ^ 2 := by
        rw [neg_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξen 2)
          (Real.exp_pos _).le
      exact (hXle.trans h1).trans_eq (mul_comm _ _))
    (by
      have hCgt : 0 ≤ Cg * t * S₀.card := mul_nonneg (mul_nonneg hCg ht0) hS0
      have e1 : Real.exp (vo * t - γ * (r : ℝ) ^ α) ≤ Real.exp (vo * t - c * (r : ℝ) ^ α) :=
        Real.exp_le_exp.mpr
          (sub_le_sub_left (mul_le_mul_of_nonneg_right (min_le_right ct γ) hrα) _)
      have e2 : Ao * t * S₀.card * ‖Bp‖ ≤ Cg * t * S₀.card * M₀ :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left hCt) ht0)
          hS0) hBn (norm_nonneg _) hCgt
      exact hYle.trans (mul_le_mul e2 e1 (Real.exp_pos _).le (mul_nonneg hCgt hM₀0)))
    (by
      rw [integral_const_mul]
      have hr2 : (0 : ℝ) ≤ (1 + (r : ℝ)) ^ 2 := sq_nonneg _
      have hCgt : 0 ≤ Cg * t * S₀.card * (1 + (r : ℝ)) ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg hCg ht0) hS0) hr2
      have e1 : Real.exp (-(ct * (r : ℝ) ^ α)) ≤ Real.exp (-(c * (r : ℝ) ^ α)) :=
        Real.exp_le_exp.mpr
          (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ct γ) hrα))
      have e2 : Ct * t * S₀.card * (1 + (r : ℝ)) ^ 2 ≤ Cg * t * S₀.card * (1 + (r : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hAo) ht0) hS0) hr2
      have e3 := mul_le_mul_of_nonneg_left (hZle.trans (mul_le_mul e2 e1 (Real.exp_pos _).le
        hCgt)) hM₀0
      exact e3.trans_eq (by ring))
  -- The truncated product of the good realization.
  have hkle := fun i ↦ (hk i).2.1
  have hkΩ := fun i ↦ (hk i).2.2
  refine ⟨Lt u0, (hLt u0).2, ?_, ?_⟩
  · refine norm_truncated_restoring_sub_le (D := contractionWord k u0.1 u0.2 ⊗ₖ I₂)
      (Dret := Dret u0 ⊗ₖ I₂) (M₀ := M₀) ?_ ?_ ?_ ?_ hζn
    · rw [mulVec_mulVec, ← mul_kronecker_mul, Matrix.one_mul,
        contractionWord_mul_vecMulVec_self k hkle hkΩ]
    · rw [show ζ - (Pg ⊗ₖ I₂) *ᵥ ζ = ((1 - Pg) ⊗ₖ I₂) *ᵥ ζ by
        rw [sub_kronecker, sub_mulVec, one_kronecker_one, one_mulVec]]
      exact hXu
    · rw [sub_mulVec,
        show contractionWord k u0.1 u0.2 = _ from contractionWord_eq_prod_reverse k _ _,
        show Dret u0 = _ from contractionWord_partitionWords_fst Pr k u0]
      exact hYu
    · rw [← sub_kronecker]
      exact (mul_le_mul_of_nonneg_left (l2_opNorm_kronecker_one_le _) hM₀0).trans hZu
  · refine norm_truncated_adjoint_sub_le (Dret := Dret u0) (w := Ω) ?_ hΩ.le
      (Real.one_le_exp (by positivity)) hZu
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanCLM]
    exact conjTranspose_contractionWord_mulVec_self (fun i : {i // Pr i} => k i)
      (fun i => hkle i) (fun i => hkΩ i) _ _

/-- **Proposition 10.2 with explicit constants** (`prop:amplification`, `09-amplification.tex`
lines 261–296, proof at lines 298–576), for the Hamiltonian parameters `q, R, J`, a gap
`Δ > 0`, `C₀ > 0` and an integer `M`. The amplification bound holds with the constant
`C₂ = amplificationConstant q R J Δ C₀ M` and the threshold
`max N₂ (Exponents.collarRadiusThreshold C₂ 1)`, `N₂ = amplificationThreshold q R J Δ C₀ M`.
No sign condition on `J` is needed. -/
theorem amplificationBoundAt_explicit (q R : ℕ) {J Δ C₀ : ℝ} (hΔ : 0 < Δ) (hC₀ : 0 < C₀)
    (M : ℕ) :
    AmplificationBoundAt q R J Δ C₀ M (amplificationConstant q R J Δ C₀ M)
      (max (amplificationThreshold q R J Δ C₀ M)
        (Exponents.collarRadiusThreshold (amplificationConstant q R J Δ C₀ M) 1)) := by
  intro n hn2 hnN Λ Ω ⟨h, hh, hhJ, E₀, hΩ, hgap, hspan⟩ A T hcollar
  have hC₂0 := amplificationConstant_nonneg q R J Δ hC₀.le M
  have hcol := fun r hr ↦ graphNeighborhood_collar_subset_of_threshold_le _
    ((le_max_right _ _).trans hnN) r hr Λ A T
  have hnC := (le_max_right _ _).trans hnN
  replace hnN : amplificationThreshold q R J Δ C₀ M ≤ n := (le_max_left _ _).trans hnN
  by_cases hdeg : q = 0 ∨ J < 0
  · -- With no local states, or with a negative interaction bound, a gapped ground state
    -- exists only on the empty domain, where the target is empty.
    have h0 : ((0 : ℕ) : ℝ) ≤ amplificationConstant q R J Δ C₀ M *
        (n : ℝ) ^ (Exponents.radiusExponent : ℝ) := by
      rw [Nat.cast_zero]
      exact mul_nonneg hC₂0 (by positivity)
    refine ⟨0, h0, ?_, hcol 0 h0⟩
    intro X' _ Jset _
    have hempty := isEmpty_of_amplification_degenerate hhJ hΩ hdeg
    rw [Finset.eq_empty_of_isEmpty X', Finset.eq_empty_of_isEmpty Jset]
    calc _ = (0 : ℝ) := by
          simp [ManyBody.regionMutualInformation, ManyBody.regionEntropy_empty _ Ω hΩ]
      _ ≤ _ := mul_nonneg hC₂0 (by positivity)
  push Not at hdeg
  obtain ⟨hq0, hJ⟩ := hdeg
  have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
  have : NeZero q := ⟨hq0⟩
  have hq : 1 ≤ q := hqpos
  -- The fixed exponent `α = p / (p + 1)` and the integer `K = 4 (M + 2)`.
  set pw := Exponents.amplificationPower with hpwdef
  set α := kernelExponent pw with hαdef
  have hα : 0 < α := kernelExponent_pos one_le_amplificationPower
  set K := 4 * (M + 2) with hKdef
  -- Constants of the local-products lemma, the gap and the radius.
  set vo := amplificationTimeRate R J Δ
  have hvo : 0 < vo := amplificationTimeRate_pos R J Δ
  set g := amplificationGap J Δ
  have hg : 0 < g := amplificationGap_pos J hΔ
  set c := amplificationDecayRate R J Δ
  have hc : 0 < c := amplificationDecayRate_pos R J hΔ
  set C' := amplificationRadiusConstant g vo c with hC'def
  have hC' : 0 ≤ C' := by rw [hC'def, amplificationRadiusConstant]; positivity
  set C₂ := C₀ * Real.log q with hC₂def
  have hC₂eq : amplificationConstant q R J Δ C₀ M =
      max (amplificationRadiusCoefficient g C' C₀ α (Exponents.amplificationEpsilon : ℝ) K)
        (8 * √9 * (1 + C₂)) := rfl
  rw [hC₂eq]
  have hn1 : 1 ≤ n := by omega
  -- The scales `𝓘`, `w = n^{3/5}`, `t_*` and `r`.
  set I := ManyBody.regionMutualInformation Ω (A.filter fun x ↦ x.val ∈ T) (collarPart A T n)ᶜ
  have hI0 : 0 ≤ I := ManyBody.regionMutualInformation_nonneg _ Ω hΩ _ _
    (disjoint_compl_right.mono_left (filter_mem_subset_collarPart A T n))
  set t : ℝ := amplificationTime g I ((n : ℝ) ^ ((3 : ℝ) / 5)) K n with htdef
  set r := amplificationRadius C' α t K n with hrdef
  have hr : (r : ℝ) ≤ max (amplificationRadiusCoefficient g C' C₀ α
      (Exponents.amplificationEpsilon : ℝ) K) (8 * √9 * (1 + C₂)) *
        (n : ℝ) ^ (Exponents.radiusExponent : ℝ) := by
    have hr := amplificationRadius_le_coefficient_mul_rpow hg hC' hC₀.le hα
      (by norm_num [Exponents.amplificationEpsilon]) (by norm_num [Exponents.amplificationEpsilon])
      K n hn1 I hI0 hcollar.information
    have hexp : ((Exponents.radiusExponent : ℚ) : ℝ) =
        (1 - (Exponents.amplificationEpsilon : ℝ)) / α := by
      simp only [Exponents.radiusExponent, Exponents.alpha, hαdef, kernelExponent, hpwdef]
      push_cast
      ring
    rw [hexp]
    exact hr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact amplifiedEstimate_of_approximate_groundProjection hq hJ hΔ hC₀.le hn1
    ((le_max_right _ _).trans hnN) hnC (le_max_right _ _) hh hhJ hΩ hgap hspan hcollar hr
    fun _ _ _ _ _ hB hBn hξ hζ ↦ exists_approximate_groundProjection hΔ hC₀ hnN hh hhJ hΩ hgap
      hspan hcollar.card_collar hI0 (by positivity) hB hBn hξ hζ

/-- **Proposition 10.2** (`prop:amplification`, `09-amplification.tex` lines 261–296, proof at
lines 298–576), for the Hamiltonian parameters `q, R, J` and every gap `Δ > 0`. The constant
and the threshold are those of `amplificationBoundAt_explicit`. -/
theorem amplificationBound {q R : ℕ} {J Δ : ℝ} (hΔ : 0 < Δ) : AmplificationBound q R J Δ :=
  fun _ hC₀ M _ ↦ ⟨_, _, amplificationBoundAt_explicit q R hΔ hC₀ M⟩

end TNLean.PEPS.AreaLaw
