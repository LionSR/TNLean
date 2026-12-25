/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.SourceRoughSelection
public import TNLean.PEPS.AreaLaw.Collar.Scales.SharpMomentScale
public import TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusMarginalBudget
public import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.StrongSelectedDensityPower
public import TNLean.PEPS.AreaLaw.Collar.Scales.SourceSelectedEnergyPower
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualSharpComparison
import TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusMarginalMoments
import QICLean.ManyBody.Entropy.Typical.CompressedTypicalSiteCoordinates

/-!
# Paper-rate energy at the same source-selected charge point

The rough physical selection is invoked once, at the final scanner exponents.
Its truncated ground vector has all the marginal moments of the sharp
comparison, whose terminal-entropy inequality therefore holds at every charge
point, in particular at the selected one. The selected-density budget is
closed at the rate `n^(-8*nu)`, keeping the original interval
`[n^(-nu), 2*n^(-nu)]`. The eighth root in the explicit energy cap then has
rate `n^(-nu)`. Literal rounded scales and the exact final margins absorb
fixed coefficients and logarithms, giving the paper rate `n^(-1/2000)`.

The actual defect retains the same physical ground energy and gap. Its
replica remainder is still explicit and vanishes only at fixed physical data
and weight. The entropy telescope and final area law remain separate.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 457–533 and 839–911, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

open ManyBody (abs_log_card_and_selectedSchmidtEntropy_sub_le designatedSupport
  latticeTruncationRadiusConstant latticeTruncationRadiusConstant_pos)

open scoped Matrix.Norms.L2Operator

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter

open ManyBody (IsGapped groundSpace PlaneInteraction ambientDepth supDist)
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

open ManyBody (AdmissibleSupport ambientDilation planeDomainGraph)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open SpectralFilter ActualTerminals

/-- The explicit threshold of the paper-rate selected energy: the rough source-selection
threshold at the final exponents and tail power `1`, the moment-radius threshold at
`ω = 1/20000`, multiple `10` and radius `min c₀ 1` with
`c₀ = 1 / (32 √(1 + 2 / g))`, the `n^(-8ν)` selected-density threshold with
the transport coefficient `transportCapCoefficient q Ctr` and exponent `transportCapExponent`,
the selected-energy threshold with the actual charge-energy coefficient, the threshold for
`4 ≤ n^ν`, and `n ≥ 3` (`08-scanner.tex`, lines 400–533 and 839–911). -/
noncomputable def sourceSelectedSharpEnergyThreshold (q R : ℕ) (g C_T C₁ : ℝ)
    (multiplicity : ℕ) (Ce Ctr : ℝ) : ℕ :=
  max (finalSharpScannerExponents.sourceRoughSelectionThreshold q R Ctr g C₁ C_T multiplicity 1)
    (max (finalSharpScannerExponents.momentRadiusThreshold (Exponents.scannerOmega : ℝ)
        (statusMarginalBudgetConstant q R Ctr) 10 (min (1 / (32 * Real.sqrt (1 + 2 / g))) 1))
      (max (finalSelectedDensityThreshold q Ce C₁ (transportCapCoefficient q Ctr)
          transportCapExponent)
        (max (finalSelectedEnergyThreshold (actualChargeEnergyCoefficient q Ctr multiplicity)
            actualChargeEnergyExponent g)
          (max (Real.natRpowThreshold (Exponents.scannerNu : ℝ) 4) 3))))

/-- The paper-rate selected energy threshold is at least two. -/
theorem two_le_sourceSelectedSharpEnergyThreshold (q R : ℕ) (g C_T C₁ : ℝ)
    (multiplicity : ℕ) (Ce Ctr : ℝ) :
    2 ≤ sourceSelectedSharpEnergyThreshold q R g C_T C₁ multiplicity Ce Ctr :=
  (by norm_num : 2 ≤ 3).trans <| (le_max_right _ _).trans <| (le_max_right _ _).trans <|
    (le_max_right _ _).trans <| (le_max_right _ _).trans (le_max_right _ _)

open Classical in
/-- Final-scale physical collar scan quantification with target and positive-depth prefix entropy
inputs at coefficient `Ce` and explicit radius-separation premises `2 * S.r₀ ≤ S.D`, `1 ≤ S.D`,
and `4 * S.D ≤ S.m`. Source: `08-scanner.tex`, lines 353–357, 399–533 and 839–941. -/
abbrev ForallFinalSharpEntropyScan (q R : ℕ) (J Δ C_T C₁ Ctr Ce : ℝ) (multiplicity N : ℕ)
    (P : ∀ (Λ : Finset (ℤ × ℤ)) (_ : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)],
      PlaneInteraction Λ q R →
      CollarScan ↥Λ (AdmissibleSupport Λ R) →
      EuclideanSpace ℂ (↥Λ → Fin q) → Prop) : Prop :=
  let F := finalSharpScannerExponents
  ForallSourceChargeScan q R J Δ C_T C₁ Ctr multiplicity N F
    fun Λ T _ h S Ω ↦
      ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤
        Ce * (S.n : ℝ) ^ (1 + (Exponents.boxError : ℝ)) →
      (∀ j : ℕ, j ≤ F.L S.n →
        ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
          Ce * ((S.n : ℝ) * ((F.L S.n : ℕ) : ℝ) ^ (Exponents.boxError : ℝ) + S.n)) →
      2 * S.r₀ ≤ S.D → 1 ≤ S.D → 4 * S.D ≤ S.m →
      P Λ T h S Ω

open Classical in
/-- The sharp terminal-entropy comparison inequality at stage `s`, parameter `p`, smoothing
parameter `τ`, and normalized energy-defect bound `u`, for the actual terminal partition of `S`
and truncated state `Ωt` with typical set `E` and label sequence `ell`.
Source: `08-scanner.tex`, lines 839--911. -/
abbrev SharpTerminalComparisonBound {Λ T : Finset (ℤ × ℤ)} {q R : ℕ}
    [LinearOrder (AdmissibleSupport Λ R)]
    (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (hm : 0 < S.m) (hM : 0 < S.M)
    (Ωt : EuclideanSpace ℂ (↥Λ → Fin q))
    (E : Finset (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q) (S.A.filter fun x ↦ x.val ∈ T)))
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)))
    (C₀ B W cU cL Cf : ℝ) (k : ℕ) (s : Fin (S.n * S.m)) (p u τ : ℝ) : Prop :=
  let X := S.A.filter fun x ↦ x.val ∈ T
  let d := E.card
  let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
  let Sent := typicalCutEntropy Ωt X E
  let σ := terminalPartition S (S.n * S.m)
  let near := fun j band ↦ receiving (σ j band) false
  let middleRegion := fun j band ↦ middle (σ j band)
  let gpre := fun j band ↦ ManyBody.regionEntropy Ωt (near j band) +
    ManyBody.regionEntropy Ωt (near j band ∪ middleRegion j band)ᶜ -
    ManyBody.regionEntropy Ωt (middleRegion j band)
  let gpost := fun j band ↦ ManyBody.regionEntropy Ωt (positiveNear S.depth (σ j band)) +
    ManyBody.regionEntropy Ωt (positiveNearMiddle S.depth (σ j band)) -
    ManyBody.regionEntropy Ωt (middle (σ j band))
  let gaps := (Finset.univ : Finset (terminalFamily S.K S.m S.M (S.n * S.m) ×
    Fin S.K)).image (fun j ↦ gpre j.1 j.2)
  let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
  let tree := ((S.actualChargeData hm hM s.val).tree
    (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
    (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
  let Gpre := (∑ band, ∑ j, tree.weight j * gpre j band) / (S.K : ℝ)
  let Gpost := (∑ band, ∑ j, tree.weight j * gpost j band) / (S.K : ℝ)
  let a := W / (S.K : ℝ)
  2 * Sent + Gpre - Gpost ≤
    2 * (2 * Real.log (d : ℝ) - Real.log z) / W + τ * Gpre +
      2 * τ * Real.log (d : ℝ) + (3 + 1 / a) * Real.binEntropy τ +
      37 * (C₀ * B) * a - Real.log z / a + u / τ *
      max 0 (2 * Sent + gmax) + 2 * Real.bellOverlapRemainder d cU S.K k / W +
      sharpLowerRemainder a cL Cf ell Sent k

open Classical in
/-- Paper-rate selected density (`n^(-8*nu)`), normalized energy defect (`n^(-1/2000)` plus
replica remainder), and sharp comparison at the literal final scales, size
threshold `N`, budget constants `Ctarget, CB`, and source entropy coefficient `Ce`.
Source: `08-scanner.tex`, lines 353–357, 399–533 and 839–911. -/
abbrev SourceSelectedSharpEnergyAt (q R : ℕ) [NeZero q]
    (J Δ C_T C₁ Ctr Ctarget CB Ce : ℝ) (multiplicity N : ℕ) : Prop :=
  ForallFinalSharpEntropyScan q R J Δ C_T C₁ Ctr Ce multiplicity N fun Λ T _ h S Ω ↦
    let L := finalSharpScannerExponents.L S.n
    let X := S.A.filter fun x ↦ x.val ∈ T
    let g := Δ / positiveNormalization 1 (Δ / 2) J
    let B := CB * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)
    let C₀ := 512 * Real.exp 1 * (2 / g)
    1 ≤ S.K ∧ HasSourceReplicaWitness (T := T) h J Δ C_T Ctarget S Ω L fun hm hM e Ωt E _ hd ell ↦
      letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
      let d := E.card
      let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
      let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
      let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
        replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
      ∀ W : ℝ, 1 ≤ W → W ≤ (S.n : ℝ) ^ (Exponents.scannerOmega : ℝ) →
        let a := W / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀; a * ℓ ≤ transportThreshold →
        ∃ (rem : ℕ → ℝ) (cU cL Cf : ℝ), (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
          Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
          Tendsto (sharpLowerRemainder a cL Cf ell (typicalCutEntropy Ωt X E)) atTop (𝓝 0) ∧
          let εp := (S.n : ℝ) ^ (-(Exponents.scannerNu : ℝ))
          ∀ᶠ k : ℕ in atTop,
            ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc εp (2 * εp),
              let Q := S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p
              let defect := ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy
                k p - e) / (g / 2)
              0 ≤ Q / (S.K * S.n * S.D : ℝ) ∧
              Q / (S.K * S.n * S.D : ℝ) ≤ (S.n : ℝ) ^ (-(8 * (Exponents.scannerNu : ℝ))) ∧
              0 ≤ defect ∧ defect ≤ (S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2) ∧
              ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                SharpTerminalComparisonBound (T := T) S hm hM Ωt E ell C₀ B W cU cL Cf k s p
                  ((S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2)) τ

private lemma sharp_comparison_massLoss_step {a b c d x y τ m : ℝ} (hτ : 0 < τ) (hm : 0 ≤ m)
    (hx : x ≤ y) (h : a ≤ b + x / τ * m + c + d) : a ≤ b + y / τ * m + c + d :=
  h.trans (_root_.add_le_add (_root_.add_le_add (_root_.add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx hτ.le) hm)) le_rfl) le_rfl)

private lemma finalSharpScannerExponents_margin :
    (Exponents.scannerOmega : ℝ) + (1 + finalSharpScannerExponents.kappa) / 2 <
      1 - finalSharpScannerExponents.ell - finalSharpScannerExponents.mu := by
  norm_num [finalSharpScannerExponents, Exponents.scannerOmega, Exponents.scannerKappa,
    Exponents.scannerEll, Exponents.scannerMu]

open Classical in
/-- **Sharp selection at the final scales.** The selected charge has density at most `n^(-8 ν)`
and normalized energy defect at most `n^(-1/2000)` plus its fixed-instance remainder, at the named
truncation constant `Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)`, which depends only on
`R, J, Δ, C_T`.
Source: `08-scanner.tex`, lines 353–357, 399–533 and 839–911. -/
theorem sourceTarget_selected_actualCharge_sharp_energy_explicit
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁)
    {Ctr : ℝ} (hCtrEq : Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)) :
    ∀ Ce : ℝ, 0 ≤ Ce →
      SourceSelectedSharpEnergyAt q R J Δ C_T C₁ Ctr (targetBudgetConstant q R Ctr)
        (statusMarginalBudgetConstant q R Ctr) Ce multiplicity
        (sourceSelectedSharpEnergyThreshold q R (Δ / positiveNormalization 1 (Δ / 2) J) C_T C₁
          multiplicity Ce Ctr) := by
  classical
  have hCtr : 0 < Ctr := hCtrEq ▸ latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  let Ct := transportCapCoefficient q Ctr
  let Clt := transportCapExponent
  obtain ⟨hCt, _, hcap⟩ := transport_coefficients_log_bound hq hCtr.le
    transportEntropyConst transportEntropyExponent transportEnergyConst transportEnergyExponent
  let C := actualChargeEnergyCoefficient q Ctr multiplicity
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num)
    (transport_coefficients_log_bound hq hCtr.le
      (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |transportEnergyConst|)
      transportEnergyExponent
      (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |transportEnergyConst|)
      (transportEnergyExponent + 1 / 8)).1
  have hg : 0 < Δ / positiveNormalization 1 (Δ / 2) J :=
    div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  intro Ce hCe Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale
    hKScale hCeq hsize hdepth hrows hmult hclear htargetEntropy hprefix hrD hDpos hDm
  simp only [sourceSelectedSharpEnergyThreshold, max_le_iff] at hn
  obtain ⟨hnB, hnA, hnD, hnE, hnI, hnLog⟩ := hn
  have hCB := statusMarginalBudgetConstant_pos q R hCtr.le
  obtain ⟨_, hK, hsmall⟩ :=
    finalSharpScannerExponents.mul_a_sqrt_budget_le_of_momentRadiusThreshold_le (A := 10)
      (by norm_num [finalSharpScannerExponents, Exponents.scannerOmega, Exponents.scannerKappa,
        Exponents.scannerEll, Exponents.scannerMu]) hCB.le (by norm_num)
      (lt_min (by positivity) zero_lt_one) hnA
  rw [← hKScale] at hK
  refine ⟨hK, ?_⟩
  obtain ⟨hm, hM, hKL, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail,
      hwindow, hd, ell, hpre, hmass, hdim, hweights⟩ :=
    sourceTarget_selected_actualCharge_density_energy_explicit hq R hΔ hC_T hC₁
      multiplicity hmultiplicity 1 hCtrEq finalSharpScannerExponents Λ T hT h hh hhJ S E₀ Ω hΩ
      hgap hspan hgraph hanchor hnB hr hmScale hDScale hKScale hCeq hsize hdepth hrows hmult
      hclear Ce (Exponents.boxError : ℝ) hprefix hrD hDpos hDm hK
  obtain ⟨hB, hmoment⟩ := suppliedTarget_statusMarginal_moment_bounds hq R hCtr.le Λ T hT S
    hgraph hdepth hanchor (finalSharpScannerExponents.L S.n) (by omega) hr (by omega) hDpos hDm
    hKL hrows hclear
  obtain ⟨hC₀, _, hmom⟩ := hmoment h hh hhJ Ω hΔ hΩ e Ωt htrgs.1 htrgs.2.1 htrgs.2.2
  refine ⟨hm, hM, hKL, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail,
    hwindow, hd, ell, hpre, hmass, hdim, fun W hW hWupper hasmall ↦ ?_⟩
  have hW0 : 0 < W := zero_lt_one.trans_le hW
  have : NeZero (Entropy.typicalSet _ _ _).card := NeZero.of_pos hd
  obtain ⟨_, rem, Cb, _, cR, Ci, _, _, _, _, _, _, hrem0, hrem, _, hlimR, hpoints⟩ :=
    hweights W hW0 hasmall
  obtain ⟨har, haone⟩ := sharpSmallness_le_moment_radius (a := W / (S.K : ℝ))
      (c₀ := 1 / (32 * Real.sqrt (1 + 2 / (Δ / positiveNormalization 1 (Δ / 2) J)))) hB <| by
    have := hsmall W (statusMarginalBudgetConstant q R Ctr *
      ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)) hW0.le hWupper
      (le_of_eq (by rw [← hDScale]; ring))
    rw [ScannerExponents.a, ← hKScale] at this
    linarith only [this]
  obtain ⟨cU, cL, Cf, _, _, _, hlimU, hlimL, hsharp⟩ :=
    eventually_actualCharge_suppliedPrevector_sharp_comparison hT S hdepth hm hM hK h hh
      hhJ Ω Δ _ hKL Ωt e _ htrgs.1 (htrgs.2.1.posSemidef_sub_smul_one
        (S.isHermitian_sum_truncatedEnergyTerm h hh hhJ Ω hΔ hΩ _) htrgs.1 htrgs.2.2)
      (half_pos hg) (W / (S.K : ℝ)) _ _ (div_pos hW0 (Nat.cast_pos.mpr hK)) har haone
      (mul_nonneg hC₀.le (zero_le_one.trans hB)) _ ell hmom hwindow.2.2.1 hpre hmass hdim
  rw [div_mul_cancel₀ W (Nat.cast_ne_zero.mpr (by omega))] at hsharp
  refine ⟨rem, cU, cL, Cf, hrem0, hrem, hlimU, hlimL, ?_⟩
  let L := finalSharpScannerExponents.L S.n
  let X := S.A.filter fun x ↦ x.val ∈ T
  let g := Δ / positiveNormalization 1 (Δ / 2) J
  let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
  let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ (Exponents.boxError : ℝ) + S.n) + (S.n : ℝ) ^ (-247 : ℝ)
  let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
    (ManyBody.regionEntropy Ωt X) w
  let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
  let d := E.card
  let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
  let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
  let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
    replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
  let a := W / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀
  let εp := (S.n : ℝ) ^ (-(Exponents.scannerNu : ℝ))
  have hnT := (le_max_right _ _).trans ((le_max_right _ _).trans hnB)
  have hcont := abs_regionEntropy_sub_le_of_truncationEntropyThreshold_le q hq g (C_T + 1) hg
    hnT Λ Ω Ωt hΩ htrgs.1 X ((Nat.cast_le.mpr (Finset.card_le_card hX)).trans hcard) htrace
  have hSt : ManyBody.regionEntropy Ωt X ≤
      Ce * (S.n : ℝ) ^ (1 + (Exponents.boxError : ℝ)) + (S.n : ℝ) ^ (-247 : ℝ) := by
    have hsub := le_abs_self (ManyBody.regionEntropy Ωt X - ManyBody.regionEntropy Ω X)
    linarith only [htargetEntropy, hcont, hsub]
  have hlogd : |Real.log (d : ℝ) - ManyBody.regionEntropy Ωt X| ≤ w - Real.log z :=
    (abs_log_card_and_selectedSchmidtEntropy_sub_le Ωt htrgs.1 X E w hwindow.2.2.1
      (fun i hi ↦ (hwindow.2.2.2.2.2 i hi).2)).1
  have hnpos : (0 : ℝ) < S.n := by exact_mod_cast (show 0 < S.n by omega)
  have hεp : 0 < εp := Real.rpow_pos_of_pos hnpos _
  have hεp2 : 2 * εp < 1 := by
    have hpow := Real.le_natCast_rpow_of_natRpowThreshold_le
      (by norm_num [Exponents.scannerNu] : 0 < (Exponents.scannerNu : ℝ)) hnI
    have hid : εp * (S.n : ℝ) ^ (Exponents.scannerNu : ℝ) = 1 := by
      dsimp only [εp]; rw [← Real.rpow_add hnpos, neg_add_cancel, Real.rpow_zero]
    linarith only [hid, mul_le_mul_of_nonneg_left hpow hεp.le]
  have hℓ1 : 1 ≤ ℓ := by
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    dsimp only [ℓ, transportLogDimBound]; exact le_add_of_nonneg_right (by positivity)
  have hG : transportEntropyConst * ℓ ^ transportEntropyExponent ≤ Ct * Real.log (S.n : ℝ) ^ Clt :=
    (hcap S.n (Real.one_le_log_natCast_of_three_le hnLog) ℓ hℓ1
      (by dsimp only [ℓ, roundedLogRadius]; rw [hr])).1
  have hKlit : S.K = ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ / (8 * S.m) := by
    rw [hmScale]; exact hKScale
  dsimp only [finalSharpScannerExponents, ScannerExponents.m, ScannerExponents.D] at hmScale hDScale
  have hclosure := final_selectedDensity_le_eightNu_of_finalSelectedDensityThreshold_le
    hq Ce C₁ Ct Clt hCe hC₁ (zero_le_one.trans hCt) hnD
  simp only [← hmScale, ← hDScale, ← hKlit] at hclosure
  have hstrong := hclosure W hW hWupper (ManyBody.regionEntropy Ωt X) (Real.log (d : ℝ)) z Bsh
    (transportEntropyConst * ℓ ^ transportEntropyExponent) hwindow.2.2.1 hwindow.2.1 hSt hlogd
    le_rfl hG (roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb)) hlimR
    (fun k (s : Fin (S.n * S.m)) p ↦
      S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p /
        (S.K * S.n * S.D : ℝ))
    (fun k s p ↦ ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy k p - e) /
      (g / 2) ≤ (e + C * W ^ 2 * (S.n : ℝ) ^ (Exponents.scannerEll : ℝ) * (S.D : ℝ) ^ 2 *
        (Real.log S.n) ^ actualChargeEnergyExponent *
          ((1 - p) * (S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p /
            (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) + (1 - p) * (S.n : ℝ) ^ (-1 : ℝ) + p) + rem k) /
        (g / 2))
    εp (2 * εp) <| by
    filter_upwards [hpoints εp (2 * εp) hεp (by linarith only [hεp]) hεp2] with k hk
    obtain ⟨s, p, hp, hQ, hcap, _⟩ := hk
    refine ⟨s, p, hp, ?_, hcap⟩
    have hKr : (0 : ℝ) < S.K := by exact_mod_cast hK
    have hrate : transportEntropyConst * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ transportEntropyExponent =
        (transportEntropyConst * ℓ ^ transportEntropyExponent) * W * a ^ (1 / 4 : ℝ) := by
      calc _ = (transportEntropyConst * ℓ ^ transportEntropyExponent) * (a * S.K) * a ^ (1 / 4 : ℝ)
          := by ring
        _ = _ := by rw [div_mul_cancel₀ W hKr.ne']
    rw [hrate] at hQ
    simpa only [hCeq, εp, a, show 2 * εp - εp = εp by ring, _root_.mul_assoc] using hQ
  filter_upwards [hstrong, hsharp] with k hk hsharpK
  obtain ⟨s, p, hp, hQ, hδcap⟩ := hk
  have hQ0 : 0 ≤ S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p /
      (S.K * S.n * S.D : ℝ) :=
    div_nonneg (S.actualChargeEntropyDefect_nonneg hm hM s.val dims energy
      (by dsimp only [a]; positivity) k pre p) (by positivity)
  have henergyN := (final_selectedEnergy_le_rpow_of_finalSelectedEnergyThreshold_le (P := 1)
    (zero_le_one.trans hC) hg (by norm_num [Exponents.scannerNu]) hnE).2 W _ p e hW
      hWupper hQ0 hQ hp (he.trans (min_le_left _ _))
  simp only [finalSelectedEnergyCap, ← hDScale] at henergyN
  have hcaprem : (e + C * W ^ 2 * (S.n : ℝ) ^ (Exponents.scannerEll : ℝ) * (S.D : ℝ) ^ 2 *
      (Real.log S.n) ^ actualChargeEnergyExponent *
        ((1 - p) * (S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p /
          (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) + (1 - p) * (S.n : ℝ) ^ (-1 : ℝ) + p) + rem k) /
      (g / 2) ≤ (S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2) := by
    rw [add_div]; exact _root_.add_le_add henergyN le_rfl
  have hδ := hδcap.trans hcaprem
  exact ⟨s, p, hp, hQ0, hQ, (hsharpK s p).2.1, hδ, fun τ hτ hτhalf ↦
    sharp_comparison_massLoss_step hτ (le_max_left _ _) hδ ((hsharpK s p).2.2 τ hτ hτhalf)⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan
