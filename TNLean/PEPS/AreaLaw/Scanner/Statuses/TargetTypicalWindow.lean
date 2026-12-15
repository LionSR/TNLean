/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Analysis.Real.ExplicitThresholds
import TNLean.PEPS.AreaLaw.Scanner.Statuses.ActualMarginalTails
import QICLean.ManyBody.Entropy.PlaneBoundaryEntropy
import QICLean.ManyBody.Sites.RegionState
import QICLean.Analysis.Real.TypicalTailScales
import QICLean.Entropy.Typical.PureState
import QICLean.ManyBody.Hamiltonian.GroundSpace
import TNLean.PEPS.AreaLaw.Scanner.Histories.BadHistoryAsymptotics
import QICLean.ManyBody.Sites.Lattice.SupDistance
import TNLean.PEPS.AreaLaw.Collar.Defs
import TNLean.PEPS.AreaLaw.Scanner.Histories.DesignatedSampling
import TNLean.PEPS.AreaLaw.Collar.Scales.Budgets
import TNLean.PEPS.AreaLaw.Scanner.Statuses.PrefixBoundary
import TNLean.PEPS.AreaLaw.Scanner.Statuses.PrefixComparison

/-!
# The target typical window of the actual truncated ground vector

The interaction range, interaction bound, spectral gap and target-size coefficient
determine the truncation constant before the local dimension is chosen. For each
local dimension, the target-budget constant and threshold are then fixed before
the scale, domain, Hamiltonian, cut or scanner is chosen. Source ambient rows and clearance give
the compact volume bound and the target's `4n` boundary. The labelled lattice
budget is then at most `C_B * n * (log n)^12`.

One actual truncated physical ground vector retains its quantitative energy,
phase distance, trace distance and every-cut marginal bounds. Its target marginal
has failure mass at most `n^(-100)` at width `n^(3/5)`, hence positive canonical
typical mass and the source exponential eigenvalue window. Original `Ω` centers
the Hamiltonian terms; the entropy of `Ωt` centers this spectral window.
No auxiliary ground-state assertion or comparator construction is made.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 400–414, and `07-comparators.tex`, lines 37–53, at
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Scan.ScannerExponents.one_le_L_le`,
  `TNLean.PEPS.AreaLaw.Scan.CollarScan.source_target_geometry`: source geometry for the target
  marginal.
-/

open ManyBody (designatedSupport latticeCutBudgetConstant latticeCutBudget_le_log
  latticeTruncationRadiusConstant latticeTruncationRadiusConstant_pos)

section TargetGeometry

/-!
## Source geometry for the target marginal

At the source floor scale `L = ⌊n^(1-ell)⌋`, the actual compact truncation
set has at most `(C_T + 1) * n^2` sites. The chosen-color part of the
ambient target lies in that set and has at most `4 * n` physical boundary
edges. Only ambient row counts, the target-size bound, and clearance from
the actual cut endpoints are assumed. Holes and disconnected physical
components are allowed.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 21–48, 243–257 and 400–414, at
`openai/math@adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

open ManyBody (ambientDilation ambientDilation_zero edgeBoundary planeDomainGraph ambientDepth
  ambientDepth_le_iff_mem_ambientDilation card_filter_ambientDepth_le supDist)

namespace TNLean.PEPS.AreaLaw.Scan

/-- Both length bounds follow from the floor scale and the source exponent range. -/
theorem ScannerExponents.one_le_L_le (E : ScannerExponents) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ E.L n ∧ E.L n ≤ n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, (CollarScan.source_lengths_le (mu := E.mu) hn E.ell_pos.le
    (by linarith [E.mu_lt_one_sub_ell, E.ell_pos])).1⟩
  unfold ScannerExponents.L
  apply (Nat.one_le_floor_iff _).mpr
  exact Real.one_le_rpow hnR (by linarith [E.ell_lt_one])

namespace CollarScan

variable {Λ : Finset (ℤ × ℤ)} {I : Type*} (S : CollarScan ↥Λ I)

/-- The source target supplies the volume, containment and boundary inputs for
truncation and the target cut budget. Neither conclusion is a premise.
Source: `08-scanner.tex`, lines 21–48 and 243–257. -/
theorem source_target_geometry (E : ScannerExponents) (T : Finset (ℤ × ℤ))
    (hT : T.Nonempty) {C_T : ℝ} (hn : 1 ≤ S.n)
    (hsize : (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2)
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hrows : ∀ d : ℕ, 1 ≤ d → d ≤ E.L S.n →
      (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n)
    (hclear : ∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
      ((2 * E.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) :
    ((S.truncationSet (E.L S.n)).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧
      (S.A.filter fun x ↦ x.val ∈ T) ⊆ S.truncationSet (E.L S.n) ∧
      (edgeBoundary (planeDomainGraph Λ) (S.A.filter fun x ↦ x.val ∈ T)).card ≤ 4 * S.n := by
  classical
  obtain ⟨hLpos, hLn⟩ := E.one_le_L_le hn
  have hcard : (S.truncationSet (E.L S.n)).card ≤ T.card + S.n * E.L S.n := by
    simpa only [truncationSet, hdepth] using
      card_filter_ambientDepth_le hT S.A S.n (E.L S.n) hrows
  have hprefix : depthPrefix S.A (fun x ↦ ambientDepth T hT x.val) 0 =
      S.A.filter fun x ↦ x.val ∈ T := by
    ext x
    simp only [depthPrefix, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    change ambientDepth T hT x.val ≤ ((0 : ℕ) : ℤ) ↔ x.val ∈ T
    rw [ambientDepth_le_iff_mem_ambientDilation, ambientDilation_zero]
  refine ⟨?_, ?_, ?_⟩
  · have hcardR : ((S.truncationSet (E.L S.n)).card : ℝ) ≤
        (T.card : ℝ) + (S.n : ℝ) * E.L S.n := by exact_mod_cast hcard
    have hLnR : (E.L S.n : ℝ) ≤ S.n := by exact_mod_cast hLn
    calc
      _ ≤ (T.card : ℝ) + (S.n : ℝ) * E.L S.n := hcardR
      _ ≤ C_T * (S.n : ℝ) ^ 2 + (S.n : ℝ) * S.n :=
        add_le_add hsize (mul_le_mul_of_nonneg_left hLnR (Nat.cast_nonneg _))
      _ = _ := by ring
  · rw [← hprefix]
    intro x hx
    obtain ⟨hxA, hxdepth⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr
    refine ⟨hxA, ?_⟩
    rw [hdepth]
    exact hxdepth.trans (Int.natCast_nonneg _)
  · rw [← hprefix]
    exact card_edgeBoundary_depthPrefix_le Λ T hT S.A hLpos hrows hclear
      (j := 0) (Int.natCast_nonneg _)

end CollarScan

end TNLean.PEPS.AreaLaw.Scan

end TargetGeometry

section TargetTypicalWindow

open Matrix

open ManyBody (IsGapped groundSpace PlaneInteraction ambientDepth supDist)
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

open ManyBody (AdmissibleSupport ambientDilation edgeBoundary planeDomainGraph)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open SpectralFilter

/-- A regional tail gives a nonempty positive-eigenvalue typical set with
positive mass and the exponential window, including singular marginals.
Source: `07-comparators.tex`, lines 37–53. -/
theorem target_typicalSet_bounds {Λ : Finset (ℤ × ℤ)} {q : ℕ}
    (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩt : ‖Ωt‖ = 1) (X : Finset ↥Λ) {w δ : ℝ}
    (htail : Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
      (ManyBody.regionEntropy Ωt X) w ≤ δ) (hδ : δ < 1) :
    let p := (ManyBody.regionState_isHermitian X Ωt).eigenvalues
    let E := Entropy.typicalSet p (ManyBody.regionEntropy Ωt X) w
    let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
    0 < 1 - δ ∧ 1 - δ ≤ z ∧ 0 < z ∧ z ≤ 1 ∧ E.Nonempty ∧
      ∀ i ∈ E, 0 < p i ∧
        Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤ p i ∧
        p i ≤ Real.exp (-ManyBody.regionEntropy Ωt X + w) := by
  classical
  obtain ⟨hzδ, hz, hz1, _⟩ :=
    (ManyBody.regionState_posSemidef X Ωt).typicalSet_normalizedSpectralRestriction_bounds
      w δ (ManyBody.trace_regionState_eq_one hΩt (D := X)) htail hδ
  refine ⟨sub_pos.mpr hδ, hzδ, hz, hz1, ?_, ?_⟩
  · apply Finset.ne_empty_iff_nonempty.mp
    intro hE
    change 0 < (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass
      (Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
        (ManyBody.regionEntropy Ωt X) w) at hz
    rw [hE] at hz
    simp only [Matrix.IsHermitian.spectralRestrictionMass, Finset.sum_empty,
      lt_self_iff_false] at hz
  · intro i hi
    exact ⟨(Entropy.mem_typicalSet.mp hi).1, Entropy.exp_le_of_mem_typicalSet hi⟩

/-- The explicit threshold of the typical-tail bound at width `n^(3/5)`: with
`c = (32 √((1 + θ) C))⁻¹`, the thresholds for `2 e^(e/2) exp (-c n^(1/20)) ≤ n^(-100)` and
`(log n)^6 ≤ n^(1/20)`, and `2` (`08-scanner.tex`, lines 405–414). -/
noncomputable def typicalTailThreshold (θ C : ℝ) : ℕ :=
  max 2 (max ⌈Real.stretchedExpThreshold (2 * Real.exp (Real.exp 1 / 2))
    (32 * Real.sqrt ((1 + θ) * C))⁻¹ (1 / 20) 100⌉₊ ⌈Real.logPowThreshold 1 1 (1 / 20) 6⌉₊)

/-- At width `n^(3/5)`, the marginal-tail expression is at most `n^(-100)` at every `n` from
the explicit threshold `typicalTailThreshold θ C` on, uniformly over
`0 < B ≤ C n (log n)^12`. Source: `08-scanner.tex`, lines 405–414. -/
theorem typical_tail_bound_of_typicalTailThreshold_le {θ C : ℝ} (hθ : 0 ≤ θ) (hC : 0 < C)
    {n : ℕ} (hn : typicalTailThreshold θ C ≤ n) (B : ℝ) (hB : 0 < B)
    (hBn : B ≤ C * (n : ℝ) * (Real.log (n : ℝ)) ^ 12) :
    2 * Real.exp (Real.exp 1 / 2) *
        Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 5) / (32 * Real.sqrt ((1 + θ) * B)))) ≤
      (n : ℝ) ^ (-100 : ℝ) := by
  set c := (32 * Real.sqrt ((1 + θ) * C))⁻¹
  have hnr : 1 < (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
  have hn0 : 0 < (n : ℝ) := one_pos.trans hnr
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hnr
  have htail := Real.mul_exp_neg_le_rpow_neg_of_ceil_stretchedExpThreshold_le
    (by positivity) (by positivity : 0 < c) (by norm_num : (0 : ℝ) < 1 / 20)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hlogpow : Real.log (n : ℝ) ^ 6 ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
    simpa only [one_mul] using Real.mul_log_pow_le_mul_rpow_of_ceil_logPowThreshold_le
      zero_le_one one_pos (by norm_num) ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hpoly : c * (n : ℝ) ^ ((1 : ℝ) / 20) ≤
      c * (n : ℝ) ^ ((1 : ℝ) / 10) / (Real.log (n : ℝ)) ^ 6 := by
    rw [le_div_iff₀ (pow_pos hlog 6), mul_assoc, show (n : ℝ) ^ ((1 : ℝ) / 10) =
      (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20) by
        rw [← Real.rpow_add hn0]; norm_num]
    gcongr
  have hcoef := hpoly.trans
    (Entropy.typicalWidth_div_sqrt_log_pow_twelve_budget_ge hθ hC hB hnr hBn)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hcoef))
    (by positivity)).trans htail

/-- The explicit target-budget coefficient `max 1 (latticeCutBudgetConstant q R Ctr 4)`
(`08-scanner.tex`, lines 400–414, and `03-quasilocal.tex`, lines 452–455). -/
noncomputable def targetBudgetConstant (q R : ℕ) (Ctr : ℝ) : ℝ :=
  max 1 (latticeCutBudgetConstant q R Ctr 4)

/-- The explicit threshold of the target typical window: the typical-tail threshold at
`θ = 2 / g` and the target-budget coefficient (`08-scanner.tex`, lines 400–414). -/
noncomputable def targetTypicalWindowThreshold (q R : ℕ) (Ctr g : ℝ) : ℕ :=
  typicalTailThreshold (2 / g) (targetBudgetConstant q R Ctr)

/-- The source target window at every `S.n` from the explicit threshold
`targetTypicalWindowThreshold q R Ctr g` on, with the target-budget coefficient
`targetBudgetConstant q R Ctr`, at the named truncation constant
`Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)`, which depends only on `R, J, Δ, C_T`.
Source: `08-scanner.tex`, lines 400–414, and `07-comparators.tex`, lines 37–53. -/
theorem truncated_target_typical_window_explicit (R : ℕ)
    {J Δ C_T : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hC_T : 0 ≤ C_T)
    {Ctr : ℝ} (hCtrEq : Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)) :
    ∀ (q : ℕ) [NeZero q], 1 ≤ q →
      ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J)
        (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
        (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (F : ScannerExponents)
        (T : Finset (ℤ × ℤ)) (hT : T.Nonempty),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) →
        targetTypicalWindowThreshold q R Ctr (Δ / positiveNormalization 1 (Δ / 2) J) ≤ S.n →
        S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
        (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
        S.depth = (fun x ↦ ambientDepth T hT x.val) →
        (∀ d : ℕ, 1 ≤ d → d ≤ F.L S.n →
          (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
        (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
          ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
        let L := F.L S.n
        let X := S.A.filter fun x ↦ x.val ∈ T
        let g := Δ / positiveNormalization 1 (Δ / 2) J
        let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
        let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
        let δ := (S.n : ℝ) ^ (-100 : ℝ)
        let B : Finset ↥Λ → ℝ :=
          fun Y => ManyBody.cutLogBudget
            (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)) (fun _ ↦ q) Y
        ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧
        X ⊆ S.truncationSet L ∧ (edgeBoundary (planeDomainGraph Λ) X).card ≤ 4 * S.n ∧
        ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
          (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
            groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
          0 ≤ e ∧ e ≤ ε ∧
          (∃ θ : ℝ, ‖Ωt - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
          Matrix.traceDistance (Matrix.vecMulVec (WithLp.ofLp Ωt) (star (WithLp.ofLp Ωt)))
              (Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤
            Real.sqrt (2 * ε / g) ∧
          (∀ (Y : Finset ↥Λ) (u : ℝ),
            |u| ≤ Entropy.tailRadius (2 / g) (B Y) →
            Real.log (Entropy.surprisalMoment
              (ManyBody.regionState_isHermitian Y Ωt).eigenvalues u) ≤
              u * ManyBody.regionEntropy Ωt Y +
                512 * Real.exp 1 * (2 / g) * B Y * u ^ 2) ∧
          (∀ (Y : Finset ↥Λ) (v : ℝ),
            Entropy.surprisalTail (ManyBody.regionState_isHermitian Y Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt Y) v ≤
              min 1 (2 * Real.exp (Real.exp 1 / 2) *
                Real.exp (-(v / (32 * Real.sqrt ((1 + 2 / g) * B Y)))))) ∧
          B X ≤ targetBudgetConstant q R Ctr * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
          Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
            (ManyBody.regionEntropy Ωt X) w ≤ δ ∧
          let p := (ManyBody.regionState_isHermitian X Ωt).eigenvalues
          let E := Entropy.typicalSet p (ManyBody.regionEntropy Ωt X) w
          let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
          0 < 1 - δ ∧ 1 - δ ≤ z ∧ 0 < z ∧ z ≤ 1 ∧ E.Nonempty ∧
            ∀ i ∈ E, 0 < p i ∧
              Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤ p i ∧
              p i ≤ Real.exp (-ManyBody.regionEntropy Ωt X + w) := by
  classical
  have hC : (0 : ℝ) ≤ C_T + 1 := by positivity
  have htr := @truncated_regionState_moment_tail_bounds_explicit R J Δ (C_T + 1) hJ hΔ hC
  rw [← hCtrEq] at htr
  have hCtr : 0 < Ctr := by rw [hCtrEq]; exact latticeTruncationRadiusConstant_pos R hΔ hC
  intro q _ hq
  have hbudget := latticeCutBudget_le_log hq R hCtr.le (show (0 : ℝ) ≤ 4 by norm_num)
  set C := latticeCutBudgetConstant q R Ctr 4
  have hCB : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg : 0 < Δ / positiveNormalization 1 (Δ / 2) J :=
    div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  have hscalar := fun n (hn : typicalTailThreshold (2 / (Δ / positiveNormalization 1 (Δ / 2) J))
    (max 1 C) ≤ n) => typical_tail_bound_of_typicalTailThreshold_le
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hg.le) hCB hn
  intro Λ h hh hhJ S E₀ Ω F T hT hΩ hgap hspan hgraph hanchor hn hr hsize hdepth hrows hclear
  have hn2 : 2 ≤ S.n := (le_max_left _ _).trans hn
  obtain ⟨hcard, hX, hboundary⟩ := S.source_target_geometry F T hT
    (by omega) hsize hdepth hrows hclear
  refine ⟨hcard, hX, hboundary, ?_⟩
  obtain ⟨e, Ωt, htrgs, he0, he, hphase, htrace, hmoment, htail⟩ :=
    htr Λ h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor (F.L S.n) hn2 hr hcard
  let X := S.A.filter fun x ↦ x.val ∈ T
  let B := ManyBody.cutLogBudget
    (fun i ↦ designatedSupport S.graph (S.truncationSet (F.L S.n)) S.r₀ (S.anchor i)) (fun _ ↦ q) X
  have hboundaryR : ((edgeBoundary (planeDomainGraph Λ) X).card : ℝ) ≤ 4 * (S.n : ℝ) := by
    exact_mod_cast hboundary
  have hB : B ≤ max 1 C * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 := by
    have hb := hbudget Λ S.anchor hanchor (S.truncationSet (F.L S.n)) X hX
      (n := (S.n : ℝ)) (D := 1) (by exact_mod_cast hn2) le_rfl
      (by simpa only [mul_one] using hboundaryR)
    dsimp [B]
    rw [hgraph, hr]
    calc
      _ ≤ C * ((S.n : ℝ) * Real.log (S.n : ℝ) ^ 12) := by
        simpa only [mul_one] using hb
      _ ≤ max 1 C * ((S.n : ℝ) * Real.log (S.n : ℝ) ^ 12) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (Entropy.one_le_cutLogBudget _ _)
  have htypical : Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
      (ManyBody.regionEntropy Ωt X) ((S.n : ℝ) ^ ((3 : ℝ) / 5)) ≤
        (S.n : ℝ) ^ (-100 : ℝ) :=
    (htail X _).trans ((min_le_right _ _).trans (hscalar S.n hn B hBpos hB))
  have hδ : (S.n : ℝ) ^ (-100 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < S.n by omega))
      (by norm_num)
  exact ⟨e, Ωt, htrgs, he0, he, hphase, htrace, hmoment, htail, hB, htypical,
    target_typicalSet_bounds Ωt htrgs.1 X htypical hδ⟩

/-- The source target window holds at every `S.n` from the explicit threshold
`targetTypicalWindowThreshold q R Ctr g` on, with the explicit target-budget coefficient
`targetBudgetConstant q R Ctr`. Only the truncation constant `Ctr` is chosen, before the local
dimension. Source: `08-scanner.tex`, lines 400–414, and `07-comparators.tex`, lines 37–53. -/
theorem exists_truncated_target_typical_window_of_targetTypicalWindowThreshold_le (R : ℕ)
    {J Δ C_T : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hC_T : 0 ≤ C_T) :
    ∃ Ctr : ℝ, 0 < Ctr ∧ ∀ (q : ℕ) [NeZero q], 1 ≤ q →
      ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J)
        (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
        (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (F : ScannerExponents)
        (T : Finset (ℤ × ℤ)) (hT : T.Nonempty),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) →
        targetTypicalWindowThreshold q R Ctr (Δ / positiveNormalization 1 (Δ / 2) J) ≤ S.n →
        S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
        (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
        S.depth = (fun x ↦ ambientDepth T hT x.val) →
        (∀ d : ℕ, 1 ≤ d → d ≤ F.L S.n →
          (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
        (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
          ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
        let L := F.L S.n
        let X := S.A.filter fun x ↦ x.val ∈ T
        let g := Δ / positiveNormalization 1 (Δ / 2) J
        let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
        let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
        let δ := (S.n : ℝ) ^ (-100 : ℝ)
        let B : Finset ↥Λ → ℝ :=
          fun Y => ManyBody.cutLogBudget
            (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)) (fun _ ↦ q) Y
        ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧
        X ⊆ S.truncationSet L ∧ (edgeBoundary (planeDomainGraph Λ) X).card ≤ 4 * S.n ∧
        ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
          (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
            groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
          0 ≤ e ∧ e ≤ ε ∧
          (∃ θ : ℝ, ‖Ωt - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
          Matrix.traceDistance (Matrix.vecMulVec (WithLp.ofLp Ωt) (star (WithLp.ofLp Ωt)))
              (Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤
            Real.sqrt (2 * ε / g) ∧
          (∀ (Y : Finset ↥Λ) (u : ℝ),
            |u| ≤ Entropy.tailRadius (2 / g) (B Y) →
            Real.log (Entropy.surprisalMoment
              (ManyBody.regionState_isHermitian Y Ωt).eigenvalues u) ≤
              u * ManyBody.regionEntropy Ωt Y +
                512 * Real.exp 1 * (2 / g) * B Y * u ^ 2) ∧
          (∀ (Y : Finset ↥Λ) (v : ℝ),
            Entropy.surprisalTail (ManyBody.regionState_isHermitian Y Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt Y) v ≤
              min 1 (2 * Real.exp (Real.exp 1 / 2) *
                Real.exp (-(v / (32 * Real.sqrt ((1 + 2 / g) * B Y)))))) ∧
          B X ≤ targetBudgetConstant q R Ctr * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
          Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
            (ManyBody.regionEntropy Ωt X) w ≤ δ ∧
          let p := (ManyBody.regionState_isHermitian X Ωt).eigenvalues
          let E := Entropy.typicalSet p (ManyBody.regionEntropy Ωt X) w
          let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
          0 < 1 - δ ∧ 1 - δ ≤ z ∧ 0 < z ∧ z ≤ 1 ∧ E.Nonempty ∧
            ∀ i ∈ E, 0 < p i ∧
              Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤ p i ∧
              p i ≤ Real.exp (-ManyBody.regionEntropy Ωt X + w) := by
  exact ⟨_, latticeTruncationRadiusConstant_pos R hΔ (by positivity : (0 : ℝ) ≤ C_T + 1),
    truncated_target_typical_window_explicit R hJ hΔ hC_T rfl⟩

/-- The source target window belongs to the same quantitative actual truncated
ground vector as every-cut moment and tail estimates. The constants and threshold
are independent of all physical and scanner data quantified afterward. The budget
uses the original admissible labels, even for repeated anchors and zero terms.
Only the target's `4n` boundary permits setting the lattice-budget factor to one;
no growing scanner parameter is absorbed into a constant.

The truncation coefficient is uniform in the local dimension; the target-budget
coefficient and threshold may depend on it. This is a proved strengthening of the
printed truncation proposition: `03-quasilocal.tex`, lines 406–410, permits its
coefficient to depend on `q`. The scanner uses that radius in `08-scanner.tex`,
lines 49–59, without asserting uniformity in `q`. Here
`exists_truncated_regionState_moment_tail_bounds` supplies `Ctr` before `q`.
For the target window, see `08-scanner.tex`, lines 400–414, and
`07-comparators.tex`, lines 37–53, at the revision pinned above. The floor scale
is used literally; neither collar volume, target boundary, cut budget nor target
tail is assumed. -/
theorem exists_truncated_target_typical_window_uniform_in_q (R : ℕ)
    {J Δ C_T : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hC_T : 0 ≤ C_T) :
    ∃ Ctr : ℝ, 0 < Ctr ∧ ∀ (q : ℕ) [NeZero q], 1 ≤ q →
      ∃ C_B : ℝ, 0 < C_B ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J)
        (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
        (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (F : ScannerExponents)
        (T : Finset (ℤ × ℤ)) (hT : T.Nonempty),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) → N ≤ S.n →
        S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
        (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
        S.depth = (fun x ↦ ambientDepth T hT x.val) →
        (∀ d : ℕ, 1 ≤ d → d ≤ F.L S.n →
          (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
        (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
          ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
        let L := F.L S.n
        let X := S.A.filter fun x ↦ x.val ∈ T
        let g := Δ / positiveNormalization 1 (Δ / 2) J
        let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
        let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
        let δ := (S.n : ℝ) ^ (-100 : ℝ)
        let B : Finset ↥Λ → ℝ :=
          fun Y => ManyBody.cutLogBudget
            (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)) (fun _ ↦ q) Y
        ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧
        X ⊆ S.truncationSet L ∧ (edgeBoundary (planeDomainGraph Λ) X).card ≤ 4 * S.n ∧
        ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
          (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
            groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
          0 ≤ e ∧ e ≤ ε ∧
          (∃ θ : ℝ, ‖Ωt - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
          Matrix.traceDistance (Matrix.vecMulVec (WithLp.ofLp Ωt) (star (WithLp.ofLp Ωt)))
              (Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤
            Real.sqrt (2 * ε / g) ∧
          (∀ (Y : Finset ↥Λ) (u : ℝ),
            |u| ≤ Entropy.tailRadius (2 / g) (B Y) →
            Real.log (Entropy.surprisalMoment
              (ManyBody.regionState_isHermitian Y Ωt).eigenvalues u) ≤
              u * ManyBody.regionEntropy Ωt Y +
                512 * Real.exp 1 * (2 / g) * B Y * u ^ 2) ∧
          (∀ (Y : Finset ↥Λ) (v : ℝ),
            Entropy.surprisalTail (ManyBody.regionState_isHermitian Y Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt Y) v ≤
              min 1 (2 * Real.exp (Real.exp 1 / 2) *
                Real.exp (-(v / (32 * Real.sqrt ((1 + 2 / g) * B Y)))))) ∧
          B X ≤ C_B * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
          Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
            (ManyBody.regionEntropy Ωt X) w ≤ δ ∧
          let p := (ManyBody.regionState_isHermitian X Ωt).eigenvalues
          let E := Entropy.typicalSet p (ManyBody.regionEntropy Ωt X) w
          let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
          0 < 1 - δ ∧ 1 - δ ≤ z ∧ 0 < z ∧ z ≤ 1 ∧ E.Nonempty ∧
            ∀ i ∈ E, 0 < p i ∧
              Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤ p i ∧
              p i ≤ Real.exp (-ManyBody.regionEntropy Ωt X + w) := by
  obtain ⟨Ctr, hCtr, hall⟩ :=
    exists_truncated_target_typical_window_of_targetTypicalWindowThreshold_le R hJ hΔ hC_T
  exact ⟨Ctr, hCtr, fun q _ hq => ⟨_, one_pos.trans_le (le_max_left _ _), _, le_max_left _ _,
    hall q hq⟩⟩

/-- The target typical window at a fixed local dimension. This specialization is used
by the rough and sharp selection estimates. Source: `08-scanner.tex`, lines 400–414,
and `07-comparators.tex`, lines 37–53. -/
theorem exists_truncated_target_typical_window {q : ℕ} [NeZero q]
    (hq : 1 ≤ q) (R : ℕ) {J Δ C_T : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) :
    ∃ Ctr C_B : ℝ, 0 < Ctr ∧ 0 < C_B ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ (Λ : Finset (ℤ × ℤ)) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J)
        (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
        (E₀ : ℝ) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (F : ScannerExponents)
        (T : Finset (ℤ × ℤ)) (hT : T.Nonempty),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) → N ≤ S.n →
        S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
        (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
        S.depth = (fun x ↦ ambientDepth T hT x.val) →
        (∀ d : ℕ, 1 ≤ d → d ≤ F.L S.n →
          (ambientDilation T d \ ambientDilation T (d - 1)).card ≤ S.n) →
        (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
          ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
        let L := F.L S.n
        let X := S.A.filter fun x ↦ x.val ∈ T
        let g := Δ / positiveNormalization 1 (Δ / 2) J
        let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
        let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
        let δ := (S.n : ℝ) ^ (-100 : ℝ)
        let B : Finset ↥Λ → ℝ :=
          fun Y => ManyBody.cutLogBudget
            (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i)) (fun _ ↦ q) Y
        ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧
        X ⊆ S.truncationSet L ∧ (edgeBoundary (planeDomainGraph Λ) X).card ≤ 4 * S.n ∧
        ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
          (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
            groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
          0 ≤ e ∧ e ≤ ε ∧
          (∃ θ : ℝ, ‖Ωt - Complex.exp (θ * Complex.I) • Ω‖ ≤ 2 * Real.sqrt (ε / g)) ∧
          Matrix.traceDistance (Matrix.vecMulVec (WithLp.ofLp Ωt) (star (WithLp.ofLp Ωt)))
              (Matrix.vecMulVec (WithLp.ofLp Ω) (star (WithLp.ofLp Ω))) ≤
            Real.sqrt (2 * ε / g) ∧
          (∀ (Y : Finset ↥Λ) (u : ℝ),
            |u| ≤ Entropy.tailRadius (2 / g) (B Y) →
            Real.log (Entropy.surprisalMoment
              (ManyBody.regionState_isHermitian Y Ωt).eigenvalues u) ≤
              u * ManyBody.regionEntropy Ωt Y +
                512 * Real.exp 1 * (2 / g) * B Y * u ^ 2) ∧
          (∀ (Y : Finset ↥Λ) (v : ℝ),
            Entropy.surprisalTail (ManyBody.regionState_isHermitian Y Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt Y) v ≤
              min 1 (2 * Real.exp (Real.exp 1 / 2) *
                Real.exp (-(v / (32 * Real.sqrt ((1 + 2 / g) * B Y)))))) ∧
          B X ≤ C_B * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
          Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
            (ManyBody.regionEntropy Ωt X) w ≤ δ ∧
          let p := (ManyBody.regionState_isHermitian X Ωt).eigenvalues
          let E := Entropy.typicalSet p (ManyBody.regionEntropy Ωt X) w
          let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
          0 < 1 - δ ∧ 1 - δ ≤ z ∧ 0 < z ∧ z ≤ 1 ∧ E.Nonempty ∧
            ∀ i ∈ E, 0 < p i ∧
              Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤ p i ∧
              p i ≤ Real.exp (-ManyBody.regionEntropy Ωt X + w) := by
  obtain ⟨Ctr, hCtr, hall⟩ :=
    exists_truncated_target_typical_window_uniform_in_q R hJ hΔ hC_T
  obtain ⟨C_B, hC_B, N, hN, hwindow⟩ := hall q hq
  exact ⟨Ctr, C_B, hCtr, hC_B, N, hN, hwindow⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end

end TargetTypicalWindow

section PositivePrefixEntropyTransfer

open Filter

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan

/-- The explicit threshold `truncationEntropyThreshold q g Cvol` transfers the original
entropy bound to every positive-depth prefix in the same truncated vector. The actual global
trace distance retains the normalized gap coefficient, and the dimension bound concerns only the
compact region. Source: `08-scanner.tex`, lines 353--357 and 399--404. -/
theorem regionEntropy_positiveDepthPrefix_le_of_truncationEntropyThreshold_le
    (q : ℕ) (hq : 1 ≤ q) (g Cvol : ℝ) (hg : 0 < g) {n : ℕ}
    (hthr : truncationEntropyThreshold q g Cvol ≤ n) :
    ∀ (Λ : Finset (ℤ × ℤ)) (Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
    ‖Ω‖ = 1 → ‖Ωt‖ = 1 →
    ∀ (A : Finset ↥Λ) (depth : ↥Λ → ℤ) (L : ℕ),
    ((depthPrefix A depth (L : ℤ)).card : ℝ) ≤ Cvol * (n : ℝ) ^ 2 →
    Matrix.traceDistance (Matrix.vecMulVec Ωt (star Ωt))
        (Matrix.vecMulVec Ω (star Ω)) ≤
      Real.sqrt (2 * min ((n : ℝ) ^ (-1000 : ℝ)) (g / 4) / g) →
    ∀ Ce e : ℝ,
    (∀ j : ℕ, j ≤ L →
      ManyBody.regionEntropy Ω (positiveDepthPrefix A depth (j : ℤ)) ≤
        Ce * ((n : ℝ) * (L : ℝ) ^ e + n)) →
    ∀ j : ℕ, j ≤ L →
      ManyBody.regionEntropy Ωt (positiveDepthPrefix A depth (j : ℤ)) ≤
        Ce * ((n : ℝ) * (L : ℝ) ^ e + n) + (n : ℝ) ^ (-247 : ℝ) := by
  classical
  have hcont := abs_regionEntropy_sub_le_of_truncationEntropyThreshold_le q hq g Cvol hg hthr
  intro Λ Ω Ωt hΩ hΩt A depth L hcard hdist Ce e hentropy j hj
  let R := positiveDepthPrefix A depth (j : ℤ)
  have hsub : R ⊆ depthPrefix A depth (L : ℤ) := by
    intro x hx
    simp only [R, positiveDepthPrefix, Finset.mem_filter] at hx
    simp only [depthPrefix, Finset.mem_filter]
    exact ⟨hx.1, hx.2.2.trans (by exact_mod_cast hj)⟩
  have hcardR : (R.card : ℝ) ≤ Cvol * (n : ℝ) ^ 2 :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hcard
  have hdiff := hcont Λ Ω Ωt hΩ hΩt R hcardR hdist
  have habs := le_abs_self (ManyBody.regionEntropy Ωt R - ManyBody.regionEntropy Ω R)
  linarith [hentropy j hj, hdiff, habs]

/-- A single large-scale threshold transfers the original entropy bound to every positive-depth
prefix in the same truncated vector. Source: `08-scanner.tex`, lines 353--357 and 399--404. -/
theorem eventually_regionEntropy_positiveDepthPrefix_le
    (q : ℕ) (hq : 1 ≤ q) (g Cvol : ℝ) (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (Λ : Finset (ℤ × ℤ)) (Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
      ‖Ω‖ = 1 → ‖Ωt‖ = 1 →
      ∀ (A : Finset ↥Λ) (depth : ↥Λ → ℤ) (L : ℕ),
      ((depthPrefix A depth (L : ℤ)).card : ℝ) ≤ Cvol * (n : ℝ) ^ 2 →
      Matrix.traceDistance (Matrix.vecMulVec Ωt (star Ωt))
          (Matrix.vecMulVec Ω (star Ω)) ≤
        Real.sqrt (2 * min ((n : ℝ) ^ (-1000 : ℝ)) (g / 4) / g) →
      ∀ Ce e : ℝ,
      (∀ j : ℕ, j ≤ L →
        ManyBody.regionEntropy Ω (positiveDepthPrefix A depth (j : ℤ)) ≤
          Ce * ((n : ℝ) * (L : ℝ) ^ e + n)) →
      ∀ j : ℕ, j ≤ L →
        ManyBody.regionEntropy Ωt (positiveDepthPrefix A depth (j : ℤ)) ≤
          Ce * ((n : ℝ) * (L : ℝ) ^ e + n) + (n : ℝ) ^ (-247 : ℝ) :=
  eventually_atTop.2 ⟨_, fun _ =>
    regionEntropy_positiveDepthPrefix_le_of_truncationEntropyThreshold_le q hq g Cvol hg⟩

end TNLean.PEPS.AreaLaw.Scan

end

end PositivePrefixEntropyTransfer
