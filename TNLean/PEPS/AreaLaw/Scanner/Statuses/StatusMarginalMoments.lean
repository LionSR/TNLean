/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusMarginalBudget
public import TNLean.PEPS.AreaLaw.Scanner.Statuses.ActualMarginalTails
public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import TNLean.PEPS.AreaLaw.Collar.Scales.StatusScaleSeparation
public import QICLean.ManyBody.Sites.Lattice.SupDistance
public import TNLean.PEPS.AreaLaw.Collar.PhysicalPartition
public import TNLean.PEPS.AreaLaw.Scanner.Histories.BadHistoryAsymptotics

/-!
# Common marginal moment input at every physical status

The same truncated ground vector has the five comparator moment bounds on
one real interval, with a common budget of order nD(log n)^12. The geometric
coefficient is selected before every scanner, and the truncation radius
coefficient is selected before the local dimension. The energy, phase and
trace-distance conclusions are retained for that very same vector.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 32–58 and 400–414; `07-comparators.tex`, lines 70–85,
at `openai/math@adc7f124`.

## Physical status moments at the literal source scales

The actual target-size and ambient-layer bounds give the quadratic volume
needed by truncation. The rounded source powers supply every scale inequality
used by the five physical cuts, including a positive integer band count.
The threshold depends on the fixed exponents and truncation coefficient, and
is chosen before the local dimension and every physical scanner.

The resulting ground vector is the same vector in the spectral, energy,
phase, trace-distance and all completed/pre-charge marginal moment estimates.
No compact-volume bound, status boundary bound or moment bound is assumed.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 21–58 and 400–414; `07-comparators.tex`, lines 70–85,
at `openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

## Common status moments for a supplied truncated ground vector

The geometric coefficient is chosen before the physical system. The moment
estimates then apply to any supplied ground vector of the same truncated
Hamiltonian, at every completed and pre-charge status. Thus the vector chosen
by physical charge selection need not be chosen again.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, Proposition 9.2, lines 386–391 and 400–414, and
`07-comparators.tex`, lines 70–85, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

open ManyBody (designatedSupport)

section

open Matrix

open ManyBody (IsGapped groundSpace PlaneInteraction ambientDepth supDist)
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

open ManyBody (AdmissibleSupport ambientDilation planeDomainGraph)

namespace TNLean.PEPS.AreaLaw.Scan

/-- Increasing a positive budget only shortens the allowed real moment interval. -/
theorem tailRadius_antitone_budget {ϑ B B' : ℝ} (hϑ : 0 ≤ ϑ)
    (hB : 0 < B) (hBB' : B ≤ B') :
    Entropy.tailRadius ϑ B' ≤ Entropy.tailRadius ϑ B := by
  unfold Entropy.tailRadius
  apply one_div_le_one_div_of_le
  · positivity
  · gcongr

/-- The moment radius has the comparator's separated constant and budget form. -/
theorem tailRadius_eq_div_sqrt {ϑ B : ℝ} (hϑ : 0 ≤ ϑ) :
    Entropy.tailRadius ϑ B = (1 / (32 * Real.sqrt (1 + ϑ))) / Real.sqrt B := by
  simp only [Entropy.tailRadius, Real.sqrt_mul (by linarith : 0 ≤ 1 + ϑ),
    div_div, mul_assoc]

namespace CollarScan

open SpectralFilter

variable {Λ : Finset (ℤ × ℤ)} {q R : ℕ} {J Δ : ℝ} [NeZero q]
    (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
    (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
        (Ω : EuclideanSpace ℂ (↥Λ → Fin q))

include hh hhJ in
/-- A common upper bound for the geometric budget gives the comparator's exact
real-u interval, without changing the truncated physical ground vector. -/
theorem log_surprisalMoment_truncated_regionState_le_common
    (hgraph : S.graph = planeDomainGraph Λ) (hanchor : ∀ i, S.anchor i ∈ i.val)
    (hΔ : 0 < Δ) (hΩ : ‖Ω‖ = 1) (L : ℕ) {e B : ℝ} {Ωt : EuclideanSpace ℂ (↥Λ → Fin q)}
    (hΩt : ‖Ωt‖ = 1)
    (hgapt : IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e
      ((Δ / positiveNormalization 1 (Δ / 2) J) / 2))
    (hspant : groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt})
    (Q : Finset ↥Λ)
    (hB : ManyBody.cutLogBudget
      (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)) (fun _ ↦ q) Q ≤ B)
    {u : ℝ}
    (hu : |u| ≤ (1 / (32 * Real.sqrt
      (1 + 2 / (Δ / positiveNormalization 1 (Δ / 2) J)))) / Real.sqrt B) :
    Real.log (Entropy.surprisalMoment (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
      u * ManyBody.regionEntropy Ωt Q +
        512 * Real.exp 1 * (2 / (Δ / positiveNormalization 1 (Δ / 2) J)) * B * u ^ 2 := by
  have hg : 0 < Δ / positiveNormalization 1 (Δ / 2) J :=
    div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  have hϑ : 0 ≤ 2 / (Δ / positiveNormalization 1 (Δ / 2) J) := by positivity
  have hr := tailRadius_antitone_budget hϑ
    (lt_of_lt_of_le zero_lt_one (Entropy.one_le_cutLogBudget _ _)) hB
  have hu' : |u| ≤ Entropy.tailRadius
      (2 / (Δ / positiveNormalization 1 (Δ / 2) J)) B := by
    rw [tailRadius_eq_div_sqrt hϑ]
    exact hu
  refine (S.log_surprisalMoment_truncated_regionState_le h hh hhJ Ω hgraph hanchor hΔ hΩ L
    hΩt hgapt hspant Q (hu'.trans hr)).trans ?_
  gcongr

end CollarScan
end TNLean.PEPS.AreaLaw.Scan
end

end

section

noncomputable section

open Matrix Filter

open ManyBody (IsGapped groundSpace PlaneInteraction ambientDepth supDist)
open scoped BigOperators Matrix.Norms.L2Operator

open ManyBody (AdmissibleSupport ambientDilation planeDomainGraph)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open SpectralFilter

/-- The actual geometric budgets give all sharp marginal moment estimates
for the supplied truncated ground vector. The geometric scale conditions
are explicit here and follow from the rounded scales in the scanner theorem.
Source: Proposition 9.2, `08-scanner.tex`, lines 386–391 and 400–414. -/
theorem exists_suppliedTarget_statusMarginal_moment_bounds
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ) {Cr : ℝ} (hCr : 0 ≤ Cr) :
    ∃ CB : ℝ, 0 < CB ∧
      ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
        (hT : T.Nonempty) (S : CollarScan ↥Λ (AdmissibleSupport Λ R)),
        S.graph = planeDomainGraph Λ →
        S.depth = (fun x ↦ ambientDepth T hT x.val) →
        (∀ i, S.anchor i ∈ i.val) →
        ∀ L : ℕ, 2 ≤ S.n →
        S.r₀ = ⌈Cr * Real.log (S.n : ℝ) ^ 2⌉₊ →
        S.r₀ ≤ S.D → 1 ≤ S.D → 4 * S.D ≤ S.m → 8 * S.K * S.m ≤ L →
        (∀ d : ℕ, 1 ≤ d → d ≤ L →
          (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
        (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
          ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
        let B := CB * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)
        1 ≤ B ∧
          ∀ {J Δ : ℝ} (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
              (_ : ∀ X, ‖h.term X‖ ≤ J) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
            0 < Δ → ‖Ω‖ = 1 →
            ∀ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
              ‖Ωt‖ = 1 →
              IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e
                ((Δ / positiveNormalization 1 (Δ / 2) J) / 2) →
              groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt} →
              let g := Δ / positiveNormalization 1 (Δ / 2) J
              let C₀ := 512 * Real.exp 1 * (2 / g)
              let c₀ := 1 / (32 * Real.sqrt (1 + 2 / g))
              0 < C₀ ∧ 0 < c₀ ∧
                ∀ (s : ℕ) (hist : History S.K S.m S.M s) (band : Fin S.K),
                  (s ≤ S.n * S.m →
                    ∀ Q ∈ statusMarginalRegions S.depth (S.state hist band),
                      ∀ u : ℝ, |u| ≤ c₀ / Real.sqrt B →
                        Real.log (Entropy.surprisalMoment
                          (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
                          u * ManyBody.regionEntropy Ωt Q + (C₀ * B) * u ^ 2) ∧
                  (s + 1 ≤ S.n * S.m →
                    ∀ Q ∈ statusMarginalRegions S.depth (S.oldChargeState hist band),
                      ∀ u : ℝ, |u| ≤ c₀ / Real.sqrt B →
                        Real.log (Entropy.surprisalMoment
                          (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
                          u * ManyBody.regionEntropy Ωt Q + (C₀ * B) * u ^ 2) := by
  obtain ⟨CB, hCB, hbudget⟩ := exists_statusMarginal_cutLogBudget_le_log hq R hCr
  refine ⟨CB, hCB, ?_⟩
  intro Λ T _ hT S hgraph hdepth hanchor L hn hradius hr hDpos hD hL hrows hclear
  obtain ⟨hB, hcut⟩ := hbudget Λ T hT S hgraph hdepth hanchor L hn hradius
    hr hDpos hD hL hrows hclear
  refine ⟨hB, ?_⟩
  intro J Δ h hh hhJ Ω hΔ hΩ e Ωt hΩt hgapt hspant
  have hg : 0 < Δ / positiveNormalization 1 (Δ / 2) J :=
    div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  refine ⟨by positivity, by positivity, ?_⟩
  intro s hist band
  exact ⟨fun hs Q hQ u hu ↦
    S.log_surprisalMoment_truncated_regionState_le_common h hh hhJ Ω hgraph hanchor hΔ hΩ
      L hΩt hgapt hspant Q ((hcut s hist band).1 hs Q hQ) hu,
    fun hs Q hQ u hu ↦
      S.log_surprisalMoment_truncated_regionState_le_common h hh hhJ Ω hgraph hanchor hΔ hΩ
        L hΩt hgapt hspant Q ((hcut s hist band).2 hs Q hQ) hu⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan
end

end
