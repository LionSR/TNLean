/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Scanner.Statuses.TargetTypicalWindow
public import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.GenericChargeEnergy
public import QICLean.Representation.Bell.LabelDimensionRemainder
public import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualEndpointRoughBudget
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualRoundTransport
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualRoughLowerPrevector
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.RoughSelectionBudget
import QICLean.ManyBody.Replica.LowDefect.GlobalSchmidtBell
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.ActualSelectedChargeEnergy
import TNLean.PEPS.AreaLaw.Scanner.Rounds.AugmentedReplicaPrevectorProperties

/-!
# A rough-only physical source selection at arbitrary scanner exponents

The target-window theorem is invoked once at arbitrary fixed source scanner
exponents. Its original-state prefix input transfers to that same truncated
vector. One physical Schmidt--Bell label sequence then supplies both the
actual endpoint budget and a rough norm upper bound at every selected point.
The literal selector and generic actual energy coefficients give the density
and normalized-energy estimates with their fixed-instance replica remainders.

There is no sharp moment interval, growing-weight upper bound, or supplied
low-energy conclusion. The total metric weight is four. This supplies the
physical source of the rough bootstrap, not its entropy absorption or the
one-step safe-box conclusion.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`07-comparators.tex`, lines 130--166, 240--281 and 332--381;
`08-scanner.tex`, lines 399--533 and 693--769, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
Original formalization from the manuscript; no upstream Lean proof text reused.

Validation and inherited-dependency scope:
`docs/paper-gaps/arealaw2d_safe_box_collar_scope.tex`.
-/

@[expose] public section

open ManyBody (designatedSupport exists_global_schmidtBellPrevector
  latticeTruncationRadiusConstant latticeTruncationRadiusConstant_pos)

open scoped Matrix.Norms.L2Operator

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter

open ManyBody (IsGapped groundSpace PlaneInteraction ambientDepth supDist)
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

open ManyBody (AdmissibleSupport ambientDilation planeDomainGraph)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open SpectralFilter

/-- The explicit threshold of the rough-only physical source selection at scanner exponents
`F`: the target-window threshold, the actual charge-energy threshold, and
the prefix-entropy continuity threshold `truncationEntropyThreshold q g (C_T + 1)`
(`08-scanner.tex`, lines 399--533 and 693--769). -/
noncomputable def _root_.TNLean.PEPS.AreaLaw.Scan.ScannerExponents.sourceRoughSelectionThreshold
    (F : ScannerExponents) (q R : ℕ) (Ctr g C₁ C_T : ℝ) (multiplicity : ℕ) (P : ℝ) : ℕ :=
  max (targetTypicalWindowThreshold q R Ctr g)
    (max (F.actualChargeEnergyThreshold Ctr C₁ C_T multiplicity P)
      (truncationEntropyThreshold q g (C_T + 1)))

open Classical in
/-- Existence of one truncated ground vector `(e, Ωt)` at collar depth `L` with target cut-budget
constant `Ctarget` and target typical window of width `n^(3/5)` and failure threshold `n^(-100)`,
of its nonempty typical set `E`, and of a global Schmidt--Bell label sequence `ell` with nonzero
unit-bounded prevectors for all `k > 0`, the projected-mass lower bound and the asymptotic
label-dimension rate, extended by `P hm hM e Ωt E z hd ell`.
Source: `08-scanner.tex`, lines 399--533, and `07-comparators.tex`, lines 37--53 and 130--166. -/
abbrev HasSourceReplicaWitness {Λ T : Finset (ℤ × ℤ)} {q R : ℕ} [NeZero q]
    (h : PlaneInteraction Λ q R) (J Δ C_T Ctarget : ℝ)
    (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
    (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (L : ℕ)
    (P : 0 < S.m → 0 < S.M → ℝ → EuclideanSpace ℂ (↥Λ → Fin q) →
      ∀ (E : Finset (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q) (S.A.filter fun x ↦ x.val ∈ T))),
      ℝ → 0 < E.card → ((k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) → Prop) : Prop :=
  ∃ (hm : 0 < S.m) (hM : 0 < S.M),
    let β := fun _ : ↥Λ ↦ Fin q
    let X := S.A.filter fun x ↦ x.val ∈ T
    let g := Δ / positiveNormalization 1 (Δ / 2) J
    let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
    let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
    let δtail := (S.n : ℝ) ^ (-100 : ℝ)
    8 * S.K * S.m ≤ L ∧ ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧
    X ⊆ S.truncationSet L ∧
    ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
      (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
        groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
      0 ≤ e ∧ e ≤ ε ∧
      Matrix.traceDistance (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
        (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ≤ Real.sqrt (2 * ε / g) ∧
      ManyBody.cutLogBudget
        (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i))
        (fun _ ↦ q) X ≤ Ctarget * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
      Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
        (ManyBody.regionEntropy Ωt X) w ≤ δtail ∧
      let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
        (ManyBody.regionEntropy Ωt X) w
      let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
      TargetTypicalWindowBounds Ωt X w δtail ∧
      ∃ hd : 0 < E.card, letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
      let d := E.card
      ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
        (∀ k : ℕ, 0 < k →
          let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
            globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
          ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) ∧
        HasTypicalLabelMass Ωt X E ell ∧
        Asymptotics.IsLittleO atTop
          (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * typicalCutEntropy Ωt X E)
          (fun k : ℕ ↦ (k : ℝ)) ∧
        P hm hM e Ωt E z hd ell

open Classical in
/-- Selected-point rough density, energy-cap, and norm-comparison clause over every interval
`[p₀, p₁] ⊂ (0, 1)`, parameterized by `Post k defect normSq hdef hnorm hupper`.
Source: `08-scanner.tex`, lines 399--533 and 693--769. -/
abbrev SourceRoughIntervalPoints {Λ T : Finset (ℤ × ℤ)} {q R : ℕ} [NeZero q]
    [LinearOrder (AdmissibleSupport Λ R)] (h : PlaneInteraction Λ q R)
    (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
    (F : ScannerExponents) (J Δ P C Cl Bsh W a : ℝ)
    (hm : 0 < S.m) (hM : 0 < S.M) (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q))
    (E : Finset (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q) (S.A.filter fun x ↦ x.val ∈ T)))
    (z : ℝ) (hd : 0 < E.card) (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)))
    (rem : ℕ → ℝ) (Cb cU cR Ci : ℝ)
    (Post : ℕ → ℝ → ℝ → Prop → Prop → Prop → Prop) : Prop :=
  letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
  let L := F.L S.n; let d := E.card
  let g := Δ / positiveNormalization 1 (Δ / 2) J
  let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
  let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
  let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
    replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
  let ℓ := transportLogDimBound q S.r₀
  let Brough := 2 * Real.log (d : ℝ) - Real.log z + W *
    (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log q))
  let rate := transportEntropyConst * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ transportEntropyExponent
  ∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 → ∀ᶠ k : ℕ in atTop,
    ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc p₀ p₁,
      let Q := S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p
      let defect :=
        ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy k p - e) / (g / 2)
      let cap := C * W ^ 2 * (S.n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 * (Real.log S.n) ^ Cl *
        ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) + (1 - p) * (S.n : ℝ) ^ (-P) + p)
      let normSq := Transport.filteredNormSq
        ((S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p) (pre k)
      Q / (S.K * S.n * S.D : ℝ) ≤
        (2 * (S.C₁ + 1) / (W * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀))) *
          (Brough + (2 * S.n * S.m : ℕ) * rate +
            roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb) k) ∧
      Post k defect normSq (defect ≤ (e + cap + rem k) / (g / 2)) (0 < normSq)
        (-Real.log normSq / (k : ℝ) ≤ Brough + Real.bellOverlapRemainder d cU S.K k)

open Classical in
/-- General-weight physical charge selection at scanner exponents `F`, size threshold `N`,
target-budget constant `Ctarget`, and energy-cap
constants `C, Cl`. Source: `08-scanner.tex`, Proposition 9.2, lines 349--397 and 399--533. -/
abbrev SourceRoughDensityEnergyAt (q R : ℕ) [NeZero q]
    (J Δ C_T C₁ P Ctr Ctarget C Cl : ℝ)
    (multiplicity N : ℕ) (F : ScannerExponents) : Prop :=
  ForallSourceChargeScan q R J Δ C_T C₁ Ctr multiplicity N F
    fun _ T _ h S Ω ↦
      ∀ Ce η : ℝ, (∀ j : ℕ, j ≤ F.L S.n →
        ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
          Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ η + S.n)) →
      2 * S.r₀ ≤ S.D → 1 ≤ S.D → 4 * S.D ≤ S.m → 1 ≤ S.K →
      let L := F.L S.n
      let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ η + S.n) + (S.n : ℝ) ^ (-247 : ℝ)
      HasSourceReplicaWitness (T := T) h J Δ C_T Ctarget S Ω L fun hm hM e Ωt E z hd ell ↦
          ∀ W : ℝ, 0 < W →
            let a := W / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀
            a * ℓ ≤ transportThreshold →
            ∃ (b rem : ℕ → ℝ) (Cb cU cR Ci : ℝ),
              0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧
              (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
              (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
              Tendsto (Real.bellOverlapRemainder E.card cU S.K) atTop (𝓝 0) ∧
              Tendsto (roughEndpointRemainder E.card cR S.K
                (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
              SourceRoughIntervalPoints h S Ω F J Δ P C Cl Bsh W a hm hM e Ωt E z hd
                ell rem Cb cU cR Ci fun _ _ _ hdef hnorm hupper ↦ hdef ∧ hnorm ∧ hupper

open Classical in
/-- Weight-four rough physical charge selection and two-sided rough norm comparisons at scanner
exponents `F`, size threshold `N`, target-budget constant `Ctarget`, transport constants
and energy-cap constants `C, Cl`.
Source: `08-scanner.tex`, lines 399--533 and 693--769. -/
abbrev SourceRoughComparisonAt (q R : ℕ) [NeZero q]
    (J Δ C_T C₁ P Ctr Ctarget C Cl : ℝ)
    (multiplicity N : ℕ) (F : ScannerExponents) : Prop :=
  ForallSourceChargeScan q R J Δ C_T C₁ Ctr multiplicity N F
    fun _ T _ h S Ω ↦
      ∀ Ce η : ℝ, (∀ j : ℕ, j ≤ F.L S.n →
        ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
          Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ η + S.n)) →
      2 * S.r₀ ≤ S.D → 1 ≤ S.D → 4 * S.D ≤ S.m → 8 ≤ S.K →
      let L := F.L S.n; let X := S.A.filter fun x ↦ x.val ∈ T
      let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ η + S.n) + (S.n : ℝ) ^ (-247 : ℝ)
      HasSourceReplicaWitness (T := T) h J Δ C_T Ctarget S Ω L fun hm hM e Ωt E z hd ell ↦
        let d := E.card
        let Sent := typicalCutEntropy Ωt X E
        let a := 4 / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀
        a * ℓ ≤ transportThreshold →
        ∃ (b rem : ℕ → ℝ) (Cb cU cR Ci cL Cf : ℝ),
          0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧ 0 ≤ cL ∧ 0 ≤ Cf ∧
          (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
          (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
          Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
          Tendsto (roughEndpointRemainder d cR S.K
            (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
          Tendsto (roughLowerRemainder S.K cL Cf ell Sent) atTop (𝓝 0) ∧
          SourceRoughIntervalPoints h S Ω F J Δ P C Cl Bsh 4 a hm hM e Ωt E z hd
            ell rem Cb cU cR Ci fun k defect normSq hdef hnorm hupper ↦
              0 ≤ defect ∧ hdef ∧ hnorm ∧ hupper ∧
              ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                  3 * (defect / τ) * max 0 (2 * Sent) -
                    roughLowerRemainder S.K cL Cf ell Sent k ≤ -Real.log normSq / (k : ℝ)

open Classical in
/-- General-weight physical charge selection at arbitrary scanner exponents and the explicit
truncation constant. One truncated ground vector and one Schmidt--Bell label sequence supply
the selected density, actual energy cap, and rough upper norm comparison for every `W > 0` with
`W / K * ℓ ≤ transportThreshold`. Source: `08-scanner.tex`, Proposition 9.2, lines 349--397 and
399--533. -/
theorem sourceTarget_selected_actualCharge_density_energy_explicit
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ) {J Δ C_T C₁ : ℝ} (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ)
    {Ctr : ℝ} (hCtrEq : Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)) :
    ∀ F : ScannerExponents,
      SourceRoughDensityEnergyAt q R J Δ C_T C₁ P Ctr (targetBudgetConstant q R Ctr)
        (actualChargeEnergyCoefficient q Ctr multiplicity) actualChargeEnergyExponent multiplicity
        (F.sourceRoughSelectionThreshold q R Ctr (Δ / positiveNormalization 1 (Δ / 2) J) C₁ C_T
          multiplicity P) F := by
  classical
  have hCtr : 0 < Ctr := hCtrEq ▸ latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  have htarget := truncated_target_typical_window_explicit R hΔ hC_T hCtrEq q hq
  have hg : 0 < Δ / positiveNormalization 1 (Δ / 2) J :=
    div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  intro F Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale hKScale
    hCeq hsize hdepth hrows hmult hclear Ce η hsource hrD hDpos hDm hK
  simp only [ScannerExponents.sourceRoughSelectionThreshold, max_le_iff] at hn
  obtain ⟨hnT, hnC, hnE⟩ := hn
  have hn2 : 2 ≤ S.n := (le_max_left _ _).trans hnT
  have hCp : 0 < S.C₁ := hCeq.symm ▸ hC₁
  have hCm : 3 * (multiplicity : ℝ) ≤ S.C₁ := hCeq.symm ▸ hmultiplicity
  let hm : 0 < S.m := by omega
  let hM : 0 < S.M := chargeSlotCount_pos hCp (by omega) hDpos
  let L := F.L S.n; let X := S.A.filter fun x ↦ x.val ∈ T
  let β := fun _ : ↥Λ ↦ Fin q; let g := Δ / positiveNormalization 1 (Δ / 2) J
  let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
  let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ η + S.n) + (S.n : ℝ) ^ (-247 : ℝ)
  have hKL : 8 * S.K * S.m ≤ L := by
    rw [hKScale, hmScale]
    simpa only [ScannerExponents.K, mul_comm, mul_left_comm, _root_.mul_assoc] using
      Nat.div_mul_le_self (F.L S.n) (8 * F.m S.n)
  obtain ⟨hcard, hX, _, e, Ωt, htrgs, he0, he, _, htrace, _, _, hBX, htail, hwindow⟩ :=
    htarget Λ h hh hhJ S E₀ Ω F T hT hΩ hgap hspan hgraph hanchor hnT hr hsize hdepth hrows hclear
  obtain ⟨_, _, hcoefficient⟩ := F.actualCharge_energy_coefficients_of_threshold_le q hCtr hC₁
    hC_T multiplicity P hnC Λ T hT R S
    ⟨rfl, hmScale, by simpa only [ScannerExponents.K, ScannerExponents.L, ← hmScale] using hKScale,
      hDScale, hr, hCeq, hsize, hgraph, hdepth, hclear, hrows, hmult⟩
  refine ⟨hm, hM, hKL, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail, ?_⟩
  let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
    (ManyBody.regionEntropy Ωt X) w
  let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
  have hd : 0 < E.card := Finset.card_pos.mpr hwindow.2.2.2.2.1; refine ⟨hwindow, hd, ?_⟩
  have : NeZero E.card := NeZero.of_pos hd
  let d := E.card
  let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
  let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
  have hz := hwindow.2.2.1
  obtain ⟨ell, hphysical, hmass, hdim⟩ := exists_global_schmidtBellPrevector
    (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) Ωt e htrgs.1
    (ManyBody.mulVec_eq_of_groundSpace_eq_span htrgs.2.2) X E hz
  let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
    replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
  have hpre : ∀ k : ℕ, 0 < k → let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
      globalReplicaCopiesEquiv β (Fin d) (Fin d) k); ξ ≠ 0 ∧ ‖ξ‖ ≤ 1 :=
    fun k hk ↦ ⟨(hphysical k hk).1, (hphysical k hk).2.1⟩
  refine ⟨ell, hpre, hmass, hdim, ?_⟩; intro W hW a ℓ hasmall
  let rate := transportEntropyConst * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ transportEntropyExponent
  have ha : 0 < a := div_pos hW (Nat.cast_pos.mpr (by omega))
  have hWa : a * (S.K : ℝ) = W := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have hsh : ∀ j : Fin (L + 1),
      ManyBody.regionEntropy Ωt (positiveDepthPrefix S.A S.depth (j.val : ℤ)) ≤ Bsh := fun j ↦ by
    simpa only using regionEntropy_positiveDepthPrefix_le_of_truncationEntropyThreshold_le q hq g
      (C_T + 1) hg hnE Λ Ω Ωt hΩ htrgs.1 S.A S.depth L hcard htrace Ce η hsource j.val
      (Nat.le_of_lt_succ j.isLt)
  have hgeom : S.PrefixGeometry hT L :=
    ⟨hgraph, hdepth, by omega, by omega, hDpos, hDm, hKL, hrows⟩
  obtain ⟨cU, hcU, hlimU, hupper⟩ := eventually_actualScan_suppliedPrevector_rough_upper hT S hm hM
      a
    ha L hgeom Ωt htrgs.1 E ell Bsh hsh hz hmass
  obtain ⟨cR, Ci, hcR, hCi, _, hend⟩ := eventually_actualScan_suppliedPrevector_endpoint_budget
    hT S hm hM a ha L hgeom Ωt htrgs.1 E ell Bsh hsh hz (fun k hk ↦ (hpre k hk).2) hmass
  simp only [hWa] at hupper hend
  obtain ⟨b, rem, Cb, hCb, hb0, hb, hrem0, hrem, hselect⟩ :=
    actualCharges_selection_energy_planeDomainGraph
      (d := d) h hh hhJ Ω S hT hgraph hdepth hanchor hΔ hΩ hn2 hrD hDpos hDm
      hKL hCp hCm hrows hmult hclear ha hasmall
  refine ⟨b, rem, Cb, cU, cR, Ci, hCb, hcU, hcR, hCi, hb0, hb, hrem0, hrem, hlimU,
    tendsto_roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb),
    fun p₀ p₁ hp₀ hp₀₁ hp₁ ↦ ?_⟩
  filter_upwards [hupper, hend, eventually_gt_atTop 0] with k hupperK hendK hk
  obtain ⟨hnonzero, hsym, heigen⟩ := augmented_prevector_properties_of_global q d k Ωt (ell k)
    (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (hphysical k hk).1 (hphysical k hk).2.2.1
  obtain ⟨s, p, hp, hQ, henergy⟩ := hselect pre k hk hsym hnonzero e heigen p₀ p₁ hp₀ hp₀₁ hp₁
  have hrate : transportEntropyConst * (k : ℝ) * a * S.K * a ^ (1 / 4 : ℝ) *
      ℓ ^ transportEntropyExponent = (k : ℝ) * rate := by
    dsimp only [rate]; ring
  exact ⟨s, p, hp,
    selected_density_of_rough_endpoint (rate := rate) hk (show 0 < S.n by omega) hm
      (show 0 < S.D by omega) (show 0 < S.K by omega) ha hCp (sub_pos.mpr hp₀₁) hWa cR Ci Cb
      hendK.2 (hb k) (by simp only [ℓ] at hrate; simpa only [hrate] using hQ),
    S.actualCharge_defect_le_of_density_energy_bound_at_exponent hm hM s.val h Ω L hΔ F.ell W
      transportEnergyConst transportEnergyExponent _ _ P (rem k) e hW.le pre k p henergy
          (hcoefficient (fun _ ↦ d) J h hh hhJ Ω Δ
        s.val (Nat.succ_le_of_lt s.isLt) W hW.le k pre hsym hnonzero p
        ⟨hp₀.trans_le hp.1, hp.2.trans_lt hp₁⟩),
    (hupperK s.val (Nat.succ_le_of_lt s.isLt) p).2⟩

open Classical in
/-- **Rough selection.** At arbitrary fixed scanner exponents and total weight four, one actual
target-window vector and one physical label sequence give a selected charge with the rough norm
comparison, at the named truncation constant `Ctr = latticeTruncationRadiusConstant R J Δ (C_T +
1)`, which depends only on `R, J, Δ, C_T`. Source: `08-scanner.tex`, lines 399--533 and 693--769. -/
theorem sourceTarget_selected_actualCharge_rough_comparison_explicit
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ)
    {Ctr : ℝ} (hCtrEq : Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)) :
    ∀ F : ScannerExponents,
      SourceRoughComparisonAt q R J Δ C_T C₁ P Ctr (targetBudgetConstant q R Ctr)
        (actualChargeEnergyCoefficient q Ctr multiplicity) actualChargeEnergyExponent multiplicity
        (F.sourceRoughSelectionThreshold q R Ctr (Δ / positiveNormalization 1 (Δ / 2) J) C₁ C_T
          multiplicity P) F := by
  classical
  have hcore := sourceTarget_selected_actualCharge_density_energy_explicit hq R hΔ hC_T hC₁
    multiplicity hmultiplicity P hCtrEq
  have hg : 0 < Δ / positiveNormalization 1 (Δ / 2) J :=
    div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  intro F Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale hKScale
    hCeq hsize hdepth hrows hmult hclear Ce η hsource hrD hDpos hDm hK8
  obtain ⟨hm, hM, hKL, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail,
      hwindow, hd, ell, hpre, hmass, hdim, hweights⟩ :=
    hcore F Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr
      hmScale hDScale hKScale hCeq hsize hdepth hrows hmult hclear Ce η hsource hrD hDpos hDm
        (by omega)
  refine ⟨hm, hM, hKL, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail,
    hwindow, hd, ell, hpre, hmass, hdim, ?_⟩
  let X := S.A.filter fun x ↦ x.val ∈ T
  let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
    (ManyBody.regionEntropy Ωt X) ((S.n : ℝ) ^ ((3 : ℝ) / 5))
  let d := E.card
  have : NeZero d := NeZero.of_pos hd
  intro hasmall
  obtain ⟨b, rem, Cb, cU, cR, Ci, hCb, hcU, hcR, hCi, hb0, hb, hrem0, hrem, hlimU, hlimR,
      hpoints⟩ := hweights 4 (by norm_num) hasmall
  have htrP := htrgs.2.1.posSemidef_sub_smul_one
    (S.isHermitian_sum_truncatedEnergyTerm h hh hhJ Ω hΔ hΩ (F.L S.n)) htrgs.1 htrgs.2.2
  have hKpos : (0 : ℝ) < S.K := by exact_mod_cast (show 0 < S.K by omega)
  obtain ⟨cL, Cf, hcL, hCf, hlower⟩ :=
    exists_actualScan_suppliedPrevector_rough_lower_of_weight (Λ := Λ) (q := q) (d := d) (R := R)
      (J := J) S.K (4 / (S.K : ℝ)) (div_pos (by norm_num) hKpos)
      ((div_le_iff₀ hKpos).mpr (by linarith only [show (8 : ℝ) ≤ S.K from mod_cast hK8]))
  obtain ⟨hlimL, hlower⟩ := hlower S rfl hm hM h hh hhJ Ω Δ (F.L S.n) Ωt e
    (Δ / positiveNormalization 1 (Δ / 2) J / 2) htrgs.1 htrP
    (half_pos hg) ell _ hpre hdim
  simp only [div_mul_cancel₀ (4 : ℝ) hKpos.ne', div_self (four_ne_zero (α := ℝ)),
    _root_.one_mul] at hlower
  refine ⟨b, rem, Cb, cU, cR, Ci, cL, Cf, hCb, hcU, hcR, hCi, hcL, hCf,
    hb0, hb, hrem0, hrem, hlimU, hlimR, hlimL, ?_⟩
  intro p₀ p₁ hp₀ hp₀₁ hp₁
  filter_upwards [hpoints p₀ p₁ hp₀ hp₀₁ hp₁, eventually_gt_atTop 0] with k hkpoints hk
  obtain ⟨s, p, hp, hdensity, hcap, hnorm, hupper⟩ := hkpoints
  have hlowerCharge := (hlower k hk s p).2.2
  exact ⟨s, p, hp, hdensity, hlowerCharge.2.1, hcap, hnorm, hupper, hlowerCharge.2.2⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan
