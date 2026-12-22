/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.SourceRoughSelection
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.RoughSelectedDensity
import TNLean.PEPS.AreaLaw.CollarEntropy.BoxExponent.BootstrapPrincipalEnergyBounds
import TNLean.PEPS.AreaLaw.CollarEntropy.BoxExponent.BootstrapTypicalBudget
import TNLean.PEPS.AreaLaw.CollarEntropy.BoxExponent.BootstrapParameters
import TNLean.PEPS.AreaLaw.Scanner.Rounds.FixedWeightTransportSmallness
import TNLean.PEPS.AreaLaw.Collar.Scales.ScannerRoundedAdmissibility
import TNLean.PEPS.AreaLaw.CollarEntropy.BoxExponent.BootstrapReplicaAbsorption
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Original-state entropy improvement from the actual rough scanner

The physical source produces one truncated state, one typical spectral set and
one Schmidt--Bell label sequence. Actual selection, energy, and both rough
comparisons refer to the same charge point. The replica limit is taken at each
fixed physical instance, then the typical entropy is substituted and continuity
restores the original state and target. All constants and size thresholds are
chosen before the current exponent and every finite instance.

The hypotheses are the actual scanner geometry and current-exponent entropy
bounds on the original target and positive-depth prefixes. The conclusion has
the strictly improved exponent. No sharp moment premise, supplied low-energy
point, or improved-entropy premise occurs. Applying this to every weakly safe
rectangle and taking the uniform box supremum remains a separate bridge.

Source: OpenAI area-law manuscript, `08-scanner.tex`, lines 693--792,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

Validation and inherited-dependency scope:
`docs/paper-gaps/arealaw2d_safe_box_collar_scope.tex`.
-/

open ManyBody (abs_log_card_and_selectedSchmidtEntropy_sub_le latticeTruncationRadiusConstant
  latticeTruncationRadiusConstant_pos)

open scoped Matrix.Norms.L2Operator

noncomputable section
open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter

open ManyBody (IsGapped groundSpace PlaneInteraction ambientDepth supDist)
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

open ManyBody (AdmissibleSupport ambientDilation planeDomainGraph)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open SpectralFilter

private theorem restored_entropy_le_of_selected_rough_comparisons
    {Λ : Finset (ℤ × ℤ)} {q : ℕ} (Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩt : ‖Ωt‖ = 1)
    (X : Finset ↥Λ)
    (E : Finset (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q) X))
    (w τ a Edef Bsh Bexc cont : ℝ)
    (hz : 0 < (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E)
    (hE : ∀ i ∈ E,
      Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤
        (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
      (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ≤
        Real.exp (-ManyBody.regionEntropy Ωt X + w))
    (hτ : 0 < τ) (hτhalf : τ < 1 / 2) (ha : 0 < a) (hEdef : 0 ≤ Edef)
    (hsmall : 6 * (τ + Edef / τ) ≤ 1)
    (rU rL rE : ℕ → ℝ)
    (hrU : Tendsto rU atTop (𝓝 0)) (hrL : Tendsto rL atTop (𝓝 0))
    (hrE : Tendsto rE atTop (𝓝 0))
    (hcont : |ManyBody.regionEntropy Ωt X - ManyBody.regionEntropy Ω X| ≤ cont) :
    let β := fun _ : ↥Λ ↦ Fin q
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ωt
    let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x ↦
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
      (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
    let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
    (∀ᶠ k : ℕ in atTop, ∃ v δ : ℝ,
      δ ≤ Edef + rE k ∧
      v ≤ 2 * Real.log (E.card : ℝ) - Real.log z + 4 * Bsh / z + 4 * Bexc + rU k ∧
      4 * Sent - 6 * (τ * Real.log (E.card : ℝ) + Real.binEntropy τ / a) -
        3 * (δ / τ) * max 0 (2 * Sent) - rL k ≤ v) →
    ManyBody.regionEntropy Ω X ≤
      7 * (w - Real.log z) - Real.log z + 4 * Bsh / z + 4 * Bexc +
        6 * Real.binEntropy τ / a + cont := by
  classical
  intro β ΩX ψ Sent z hselected
  let P := fun (k : ℕ) (v δ : ℝ) ↦
    δ ≤ Edef + rE k ∧
    v ≤ 2 * Real.log (E.card : ℝ) - Real.log z + 4 * Bsh / z + 4 * Bexc + rU k ∧
    4 * Sent - 6 * (τ * Real.log (E.card : ℝ) + Real.binEntropy τ / a) -
      3 * (δ / τ) * max 0 (2 * Sent) - rL k ≤ v
  have hchoice : ∀ k : ℕ, ∃ v δ : ℝ, (∃ v δ : ℝ, P k v δ) → P k v δ := by
    intro k
    by_cases hk : ∃ v δ : ℝ, P k v δ
    · obtain ⟨v, δ, hv⟩ := hk
      exact ⟨v, δ, fun _ ↦ hv⟩
    · exact ⟨0, 0, fun h ↦ False.elim (hk h)⟩
  choose values defects hchoice using hchoice
  have hpicked : ∀ᶠ k : ℕ in atTop, P k (values k) (defects k) :=
    hselected.mono fun k hk ↦ hchoice k hk
  have htyp := regionEntropy_le_of_rough_typical_comparisons
    Ωt hΩt X E w hz hE (C := 3) (τ := τ) (a := a) (Edef := Edef)
    (Bsh := Bsh) (Bexc := Bexc) (F := values) (d := defects)
    (by norm_num) hτ hτhalf ha hEdef
    (by simpa only [show 2 * (3 : ℝ) = 6 by norm_num] using hsmall)
    hrU hrL hrE (hpicked.mono fun _ hk ↦ hk.1)
    (hpicked.mono fun _ hk ↦ hk.2.1)
    (hpicked.mono fun _ hk ↦ by
      simpa only [show 2 * (3 : ℝ) = 6 by norm_num] using hk.2.2)
  have ht := (abs_le.mp hcont).1
  norm_num only [show 2 * (3 : ℝ) = 6 by norm_num] at htyp
  linarith only [htyp, ht]

private theorem sourceBootstrap_entropy_le_of_rough_points
    {Λ : Finset (ℤ × ℤ)} {q : ℕ} (hq : 1 ≤ q)
    {e₀ Ce η C₁ g C Cl Ct Clt : ℝ}
    (he₀ : (Exponents.boxError : ℝ) < e₀) (he₀₁ : e₀ < 1)
    (hCe : 0 ≤ Ce) (hη : (Exponents.boxError : ℝ) < η) (hηe₀ : η ≤ e₀)
    (hC₁ : 0 < C₁) (hg : 0 < g) (hC : 0 ≤ C) (hCt : 0 ≤ Ct)
    {n m D K : ℕ} (hK : 0 < K) (hnpos : (0 : ℝ) < n)
    (Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩt : ‖Ωt‖ = 1) (X : Finset ↥Λ)
    (eigen G : ℝ) (he : eigen ≤ (n : ℝ) ^ (-1000 : ℝ)) (hG : G ≤ Ct * Real.log (n : ℝ) ^ Clt)
    (htargetEntropy : ManyBody.regionEntropy Ω X ≤ Ce * (n : ℝ) ^ (1 + η))
    (hcont : |ManyBody.regionEntropy Ωt X - ManyBody.regionEntropy Ω X| ≤ (n : ℝ) ^ (-247 : ℝ))
    (rU rL rR rem : ℕ → ℝ)
    (hrU : Tendsto rU atTop (𝓝 0)) (hrL : Tendsto rL atTop (𝓝 0))
    (hrR : Tendsto rR atTop (𝓝 0)) (hrem : Tendsto rem atTop (𝓝 0))
    (density defect value : ℕ → Fin (n * m) → ℝ → ℝ)
    (hQ0 : ∀ k s p, 0 ≤ density k s p) :
    let he₀pos : 0 < e₀ := lt_trans (by norm_num [Exponents.boxError]) he₀
    let F := BootstrapParameters.scannerExponents e₀ he₀pos he₀₁
    let L := F.L n
    let w := (n : ℝ) ^ (3 / 5 : ℝ)
    let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
      (ManyBody.regionEntropy Ωt X) w
    let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
    let β := fun _ : ↥Λ ↦ Fin q
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ωt
    let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x ↦
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
      (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
    let a := 4 / (K : ℝ)
    let Bsh := Ce * ((n : ℝ) * (L : ℝ) ^ η + n) + (n : ℝ) ^ (-247 : ℝ)
    let Brough := 2 * Real.log (E.card : ℝ) - Real.log z +
      4 * (Bsh / z + (1 + 3 * (n : ℝ) * D * Real.log q))
    m = F.m n → D = F.D n → K = F.K n →
    F.scaleFactsThreshold ≤ n →
    bootstrapPrincipalEnergyThreshold he₀pos he₀₁ (2 * C / (g / 2))
      (roughSelectedDensityCoefficient q Ce C₁ Ct) Cl Clt ≤ n →
    bootstrapComparisonLossThreshold 6 (1 + (g / 2)⁻¹) e₀ ≤ n →
    bootstrapComparisonBudgetThreshold e₀ ≤ n →
    Real.natRpowThreshold F.nu 4 ≤ n →
    1 - (n : ℝ) ^ (-100 : ℝ) ≤ z → 0 < z →
    (∀ i ∈ E,
      Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤
        (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
      (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ≤
        Real.exp (-ManyBody.regionEntropy Ωt X + w)) →
    (∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 → ∀ᶠ k : ℕ in atTop,
      ∃ s : Fin (n * m), ∃ p ∈ Set.Icc p₀ p₁,
        density k s p ≤
          (2 * (C₁ + 1) / (4 * ((n * m : ℕ) : ℝ) * (p₁ - p₀))) *
            (Brough + (2 * n * m : ℕ) * (G * 4 * a ^ (1 / 4 : ℝ)) + rR k) ∧
        defect k s p ≤ (eigen + C * (4 : ℝ) ^ 2 * (n : ℝ) ^ F.ell * (D : ℝ) ^ 2 *
          Real.log (n : ℝ) ^ Cl *
          ((1 - p) * (density k s p) ^ (1 / 8 : ℝ) +
            (1 - p) * (n : ℝ) ^ (-100 : ℝ) + p) + rem k) / (g / 2) ∧
        value k s p ≤ Brough + rU k ∧
        ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
          4 * Sent - 6 * (τ * Real.log (E.card : ℝ) + Real.binEntropy τ / a) -
            3 * (defect k s p / τ) * max 0 (2 * Sent) - rL k ≤ value k s p) →
    ManyBody.regionEntropy Ω X ≤
      bootstrapRestoredBudgetCoefficient q Ce *
        (n : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * η) := by
  classical
  intro he₀pos F L w E z β ΩX ψ Sent a Bsh Brough hmScale hDScale hKScale
    hnD hnE hnLoss hnB hnI hzLower hzPos hEeigs hpoints
  let Cδ := roughSelectedDensityCoefficient q Ce C₁ Ct
  have hCδ : 0 ≤ Cδ := by
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    dsimp only [Cδ]; unfold roughSelectedDensityCoefficient; positivity
  have hSt : ManyBody.regionEntropy Ωt X ≤ Ce * (n : ℝ) ^ (1 + η) + (n : ℝ) ^ (-247 : ℝ) := by
    linarith only [(abs_le.mp hcont).2, htargetEntropy, hcont]
  have hlogd : |Real.log (E.card : ℝ) - ManyBody.regionEntropy Ωt X| ≤ w - Real.log z :=
    (abs_log_card_and_selectedSchmidtEntropy_sub_le Ωt hΩt X E w hzPos hEeigs).1
  let epsilon := (n : ℝ) ^ (-F.nu)
  have hε : 0 < epsilon := Real.rpow_pos_of_pos hnpos _
  have hε2 : 2 * epsilon < 1 := by
    have hpow := Real.le_natCast_rpow_of_natRpowThreshold_le F.nu_pos hnI
    have hid : epsilon * (n : ℝ) ^ F.nu = 1 := by
      dsimp only [epsilon]
      rw [← Real.rpow_add hnpos, neg_add_cancel, Real.rpow_zero]
    linarith only [hid, mul_le_mul_of_nonneg_left hpow hε.le]
  have hκη : F.kappa ≤ η :=
    (show BootstrapParameters.kappa e₀ ≤ (Exponents.boxError : ℝ) / 4 from min_le_right _ _).trans
      ((show (Exponents.boxError : ℝ) / 4 ≤ (Exponents.boxError : ℝ) by
        norm_num [Exponents.boxError]).trans hη.le)
  let delta := Cδ * epsilon⁻¹ *
    ((n : ℝ) ^ (η - F.mu) + a ^ (1 / 4 : ℝ) * Real.log (n : ℝ) ^ Clt)
  let cap := fun (k : ℕ) (s : Fin (n * m)) (p : ℝ) ↦
    C * (4 : ℝ) ^ 2 * (n : ℝ) ^ F.ell * (D : ℝ) ^ 2 * Real.log (n : ℝ) ^ Cl *
      ((1 - p) * (density k s p) ^ (1 / 8 : ℝ) + (1 - p) * (n : ℝ) ^ (-100 : ℝ) + p)
  let keep := fun (k : ℕ) (s : Fin (n * m)) (p : ℝ) ↦
    defect k s p ≤ (eigen + cap k s p + rem k) / (g / 2) ∧
      value k s p ≤ Brough + rU k ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
        4 * Sent - 6 * (τ * Real.log (E.card : ℝ) + Real.binEntropy τ / a) -
          3 * (defect k s p / τ) * max 0 (2 * Sent) - rL k ≤ value k s p
  have hstrong : ∀ᶠ k : ℕ in atTop,
      ∃ s : Fin (n * m), ∃ p ∈ Set.Icc epsilon (2 * epsilon),
        density k s p ≤ delta ∧ keep k s p := by
    have hclosure := F.rough_selectedDensity_principal_of_threshold_le hq Ce C₁ Ct Clt hCe hC₁
      hCt hnD
    simp only [← hmScale, ← hDScale, ← hKScale] at hclosure
    apply hclosure η hκη (ManyBody.regionEntropy Ωt X) (Real.log (E.card : ℝ)) z Bsh G
      hzPos hzLower hSt hlogd le_rfl hG rR hrR
    filter_upwards [hpoints epsilon (2 * epsilon) hε (by linarith only [hε]) hε2] with k hk
    obtain ⟨s, p, hp, hQ, hkeep⟩ := hk
    refine ⟨s, p, hp, ?_, hkeep⟩
    simpa only [epsilon, Brough, a, show 2 * epsilon - epsilon = epsilon by ring,
      _root_.mul_assoc] using hQ
  have hDExplicit : D = Nat.ceil ((n : ℝ) ^ BootstrapParameters.kappa e₀) := hDScale
  have hKExplicit : K =
      Nat.floor ((n : ℝ) ^ (1 - BootstrapParameters.ell e₀)) /
        (8 * Nat.floor ((n : ℝ) ^ BootstrapParameters.mu e₀)) := hKScale
  have hLExplicit : L = Nat.floor ((n : ℝ) ^ (1 - BootstrapParameters.ell e₀)) := rfl
  let τ := (n : ℝ) ^ (-F.nu / 4)
  let Edef := (1 + (g / 2)⁻¹) * (n : ℝ) ^ (-F.nu / 2)
  obtain ⟨hτ, hτhalf, hsmallLoss⟩ :=
    bootstrap_comparison_loss_of_threshold_le 6 (1 + (g / 2)⁻¹) he₀pos he₀₁ hnLoss
  have hrE : Tendsto (fun k ↦ rem k / (g / 2)) atTop (𝓝 0) := by
    simpa only [zero_div] using hrem.div_const (g / 2)
  have hselectedP : ∀ᶠ k : ℕ in atTop, ∃ v δ : ℝ,
      δ ≤ Edef + rem k / (g / 2) ∧
      v ≤ 2 * Real.log (E.card : ℝ) - Real.log z + 4 * Bsh / z +
        4 * (1 + 3 * (n : ℝ) * D * Real.log q) + rU k ∧
      4 * Sent - 6 * (τ * Real.log (E.card : ℝ) + Real.binEntropy τ / a) -
        3 * (δ / τ) * max 0 (2 * Sent) - rL k ≤ v := by
    filter_upwards [hstrong] with k hk
    obtain ⟨s, p, hp, hQ, hδcap, hu, hl⟩ := hk
    have henergyN := bootstrap_selected_energy_bound_of_threshold_le he₀pos he₀₁ C Cδ Cl Clt
      (g / 2) hC hCδ (half_pos hg) hnE η hηe₀
    dsimp only at henergyN
    rw [← hDExplicit, ← hKExplicit] at henergyN
    have hcapBound : (eigen + cap k s p) / (g / 2) ≤ Edef :=
      henergyN (density k s p) p eigen (hQ0 k s p) hQ hp (hp.2.trans hε2.le) he
    refine ⟨value k s p, defect k s p, ?_, ?_, hl τ hτ hτhalf.le⟩
    · have hb : (eigen + cap k s p + rem k) / (g / 2) ≤ Edef + rem k / (g / 2) := by
        rw [add_div]; exact _root_.add_le_add hcapBound le_rfl
      exact hδcap.trans hb
    · dsimp only [Brough] at hu
      simpa only [mul_add, mul_div_assoc, add_assoc] using hu
  have ha : 0 < a := div_pos (by norm_num) (Nat.cast_pos.mpr hK)
  have hrestored := restored_entropy_le_of_selected_rough_comparisons Ω Ωt hΩt X E w τ a Edef Bsh
    (1 + 3 * (n : ℝ) * D * Real.log q) ((n : ℝ) ^ (-247 : ℝ)) hzPos hEeigs hτ hτhalf ha
    (by positivity) hsmallLoss rU rL (fun k ↦ rem k / (g / 2)) hrU hrL hrE hcont hselectedP
  change ManyBody.regionEntropy Ω X ≤
    7 * (w - Real.log z) - Real.log z + 4 * Bsh / z +
      4 * (1 + 3 * (n : ℝ) * D * Real.log q) +
        6 * Real.binEntropy τ / a + (n : ℝ) ^ (-247 : ℝ) at hrestored
  have hbudgetN := bootstrap_restored_entropy_budget_of_threshold_le he₀ he₀₁ hq Ce hCe hnB
  dsimp only at hbudgetN
  rw [← hKExplicit, ← hDExplicit, ← hLExplicit] at hbudgetN
  exact hbudgetN η hη hηe₀ (ManyBody.regionEntropy Ω X) z τ hzPos hzLower
    hτ.le (hτhalf.le.trans (by norm_num)) hrestored

/-- The explicit threshold of the rough bootstrap entropy improvement at the bootstrap scanner
exponents `F` of `e₀`: the rough source-selection threshold, the scale-facts threshold of the
selected density, the principal energy threshold with coefficients
`actualChargeEnergyCoefficient`, `roughSelectedDensityCoefficient` and the transport logarithmic
coefficients, the target continuity threshold, the rounded admissibility and fixed-weight
transport thresholds, the comparison-loss and restored-budget thresholds, `n^ν ≥ 4`, and
`n ≥ 3` (`08-scanner.tex`, lines 693--792). -/
noncomputable def sourceBootstrapEntropyThreshold (q R : ℕ) {e₀ : ℝ} (he₀ : 0 < e₀)
    (he₀₁ : e₀ < 1) (Ctr ct Cent eent Cen een g C₁ C_T Ce : ℝ) (multiplicity : ℕ) : ℕ :=
  let F := BootstrapParameters.scannerExponents e₀ he₀ he₀₁
  max (F.sourceRoughSelectionThreshold q R Ctr g C₁ C_T multiplicity 100)
    (max F.scaleFactsThreshold
      (max (bootstrapPrincipalEnergyThreshold he₀ he₀₁
          (2 * actualChargeEnergyCoefficient q Ctr multiplicity Cen een / (g / 2))
          (roughSelectedDensityCoefficient q Ce C₁
            (transportLogCoefficient q Ctr Cent eent Cen een))
          (transportLogExponent een (een + 1 / 8)) (transportLogExponent eent een))
        (max (truncationEntropyThreshold q g (C_T + 1))
          (max (F.roundedAdmissibilityThreshold Ctr)
            (max (F.fixedWeightTransportThreshold q Ctr ct)
              (max (bootstrapComparisonLossThreshold 6 (1 + (g / 2)⁻¹) e₀)
                (max (bootstrapComparisonBudgetThreshold e₀)
                  (max (Real.natRpowThreshold F.nu 4) 3))))))))

open Classical in
/-- The actual rough-only bootstrap improvement of
`exists_sourceBootstrap_entropy_improvement_of_finiteFamilyTransportBound` at the named
truncation constant `Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)`, which depends only
on `R, J, Δ, C_T`. Source: `08-scanner.tex`, lines 693--792. -/
theorem sourceBootstrap_entropy_improvement_explicit
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ e₀ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁)
    (he₀ : (Exponents.boxError : ℝ) < e₀) (he₀₁ : e₀ < 1)
    {ct Cent eent Cen een : ℝ} (hct : 0 < ct)
    (htransport : FiniteFamilyTransportBound ct Cent eent Cen een)
    {Ctr : ℝ} (hCtrEq : Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)) :
    let he₀pos : 0 < e₀ := lt_trans (by norm_num [Exponents.boxError]) he₀
    let F := BootstrapParameters.scannerExponents e₀ he₀pos he₀₁
    ∀ Ce : ℝ, 0 ≤ Ce →
      ∀ η : ℝ, (Exponents.boxError : ℝ) < η → η ≤ e₀ →
      ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
        (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
            (_ : ∀ X, ‖h.term X‖ ≤ J)
        (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
        (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) →
        sourceBootstrapEntropyThreshold q R he₀pos he₀₁ Ctr ct Cent eent Cen een
          (Δ / positiveNormalization 1 (Δ / 2) J) C₁ C_T Ce multiplicity ≤ S.n →
        S.r₀ = roundedLogRadius Ctr S.n →
        S.m = F.m S.n → S.D = F.D S.n → S.K = F.K S.n →
        S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
        S.depth = (fun x ↦ ambientDepth T hT x.val) →
        (∀ r : ℕ, 1 ≤ r → r ≤ F.L S.n →
          (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
        (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
        (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
          ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
        ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤
          Ce * (S.n : ℝ) ^ (1 + η) →
        (∀ j : ℕ, j ≤ F.L S.n →
          ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
            Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ η + S.n)) →
        ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤
          bootstrapRestoredBudgetCoefficient q Ce *
            (S.n : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * η) := by
  intro he₀pos F
  have hsource := sourceTarget_selected_actualCharge_rough_comparison_explicit
    hq R hJ hΔ hC_T hC₁ multiplicity hmultiplicity 100 htransport hCtrEq F
  have hCtr : 0 < Ctr := hCtrEq ▸ latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  let C := actualChargeEnergyCoefficient q Ctr multiplicity Cen een
  let Cl := transportLogExponent een (een + 1 / 8)
  let Ct := transportLogCoefficient q Ctr Cent eent Cen een
  let Clt := transportLogExponent eent een
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num)
    (transport_coefficients_log_bound hq hCtr.le
      (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen|) een
      (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen|) (een + 1 / 8)).1
  obtain ⟨hCt, _, hcap⟩ := transport_coefficients_log_bound hq hCtr.le Cent eent Cen een
  let g := Δ / positiveNormalization 1 (Δ / 2) J
  have hg : 0 < g := div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  intro Ce hCe η hη hηe₀ Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale
    hDScale hKScale hCeq hsize hdepth hrows hmult hclear htargetEntropy hprefix
  simp only [sourceBootstrapEntropyThreshold, max_le_iff] at hn
  obtain ⟨hnS, hnD, hnE, hnT, hnA, hnSmall, hnLoss, hnB, hnI, hnLog⟩ := hn
  have hn2 : 2 ≤ S.n := (le_max_left _ _).trans ((le_max_left _ _).trans hnS)
  have hnpos : (0 : ℝ) < S.n := by exact_mod_cast (show 0 < S.n by omega)
  have hadm := F.rounded_admissibility_of_threshold_le hCtr.le hnA
  simp only [← hmScale, ← hDScale, ← hKScale, ← hr] at hadm
  obtain ⟨hrD, hDpos, hDm, _, _⟩ := hadm
  obtain ⟨hm, hM, hK, _, hcard, hX, eigen, Ωt, htrgs, _, he, htrace, _, _,
    hwindow, hd, ell, _, _, hweights⟩ :=
    hsource Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hnS
      hr hmScale hDScale hKScale hCeq hsize hdepth hrows hmult hclear
      Ce η hprefix hrD hDpos hDm
  let L := F.L S.n
  let X := S.A.filter fun x ↦ x.val ∈ T
  let w := (S.n : ℝ) ^ (3 / 5 : ℝ)
  let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
    (ManyBody.regionEntropy Ωt X) w
  let : NeZero E.card := NeZero.of_pos hd
  let d := E.card
  let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
  let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
  let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
    replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
  let a := 4 / (S.K : ℝ)
  let logdim := transportLogDimBound q S.r₀
  have hsmallN := F.fixedWeightFour_transport_smallness_of_threshold_le hq hCtr.le hct hnSmall
  simp only [ScannerExponents.a, ← hKScale, ← hr] at hsmallN
  obtain ⟨b, rem, Cb, cU, cR, Ci, cL, Cf,
      _, _, _, _, _, _, _, _, _, hrem, hlimU, hlimR, hlimL, hpoints⟩ :=
    hweights hsmallN.2.2
  have hXcard : (X.card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 :=
    (Nat.cast_le.mpr (Finset.card_le_card hX)).trans hcard
  have hcont := abs_regionEntropy_sub_le_of_truncationEntropyThreshold_le q hq g (C_T + 1) hg hnT
    Λ Ω Ωt hΩ htrgs.1 X hXcard htrace
  have hℓ1 : 1 ≤ logdim := by
    have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    dsimp only [logdim, transportLogDimBound]
    exact le_add_of_nonneg_right (by positivity)
  have hG : Cent * logdim ^ eent ≤ Ct * Real.log (S.n : ℝ) ^ Clt :=
    (hcap S.n (Real.one_le_log_natCast_of_three_le hnLog) logdim hℓ1
      (by dsimp only [logdim]; rw [hr])).1
  let density := fun (k : ℕ) (s : Fin (S.n * S.m)) (p : ℝ) ↦
    S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p /
      (S.K * S.n * S.D : ℝ)
  let defect := fun (k : ℕ) (s : Fin (S.n * S.m)) (p : ℝ) ↦
    ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy k p - eigen) / (g / 2)
  let value := fun (k : ℕ) (s : Fin (S.n * S.m)) (p : ℝ) ↦
    -Real.log (Transport.filteredNormSq
      ((S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p) (pre k)) / (k : ℝ)
  refine sourceBootstrap_entropy_le_of_rough_points hq he₀ he₀₁ hCe hη hηe₀ hC₁ hg
    (zero_le_one.trans hC) (zero_le_one.trans hCt) (by omega) hnpos Ω Ωt htrgs.1 X eigen
    (Cent * logdim ^ eent) (he.trans (min_le_left _ _)) hG htargetEntropy hcont
    (Real.bellOverlapRemainder d cU S.K)
    (roughLowerRemainder S.K cL Cf ell _)
    (roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb)) rem
    hlimU hlimL hlimR hrem density defect value
    (fun k s p ↦ div_nonneg
      (S.actualChargeEntropyDefect_nonneg hm hM s.val dims energy hsmallN.2.1.le k pre p)
      (by positivity))
    hmScale hDScale hKScale hnD hnE hnLoss hnB hnI hwindow.2.1 hwindow.2.2.1
    (fun i hi ↦ (hwindow.2.2.2.2.2 i hi).2) ?_
  intro p₀ p₁ hp₀ hp₀₁ hp₁
  filter_upwards [hpoints p₀ p₁ hp₀ hp₀₁ hp₁] with k hk
  obtain ⟨s, p, hp, hQ, _, hδcap, _, hu, hl⟩ := hk
  have hKr : (0 : ℝ) < S.K := by exact_mod_cast (show 0 < S.K by omega)
  have hrate : Cent * a * S.K * a ^ (1 / 4 : ℝ) * logdim ^ eent =
      Cent * logdim ^ eent * 4 * a ^ (1 / 4 : ℝ) := by
    calc _ = (Cent * logdim ^ eent) * (a * S.K) * a ^ (1 / 4 : ℝ) := by ring
      _ = _ := by rw [div_mul_cancel₀ 4 hKr.ne']
  simp only [a, logdim] at hrate
  rw [hrate, hCeq] at hQ
  exact ⟨s, p, hp, hQ, hδcap, hu, hl⟩


open Classical in
/-- The actual rough-only bootstrap improves the entropy exponent on the
original target. The source entropy premises retain the current exponent;
the output exponent is multiplied by `1 - ell e₀`. Source:
`08-scanner.tex`, lines 693--792. -/
theorem exists_sourceBootstrap_entropy_improvement
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ e₀ Ce : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁)
    (he₀ : (Exponents.boxError : ℝ) < e₀) (he₀₁ : e₀ < 1) (hCe : 0 ≤ Ce) :
    let he₀pos : 0 < e₀ := lt_trans (by norm_num [Exponents.boxError]) he₀
    let F := BootstrapParameters.scannerExponents e₀ he₀pos he₀₁
    ∃ Ctr Cout : ℝ, 0 < Ctr ∧ 0 < Cout ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ η : ℝ, (Exponents.boxError : ℝ) < η → η ≤ e₀ →
      ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
        (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
            (_ : ∀ X, ‖h.term X‖ ≤ J)
        (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
        (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
        ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
        groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
        S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) → N ≤ S.n →
        S.r₀ = roundedLogRadius Ctr S.n →
        S.m = F.m S.n → S.D = F.D S.n → S.K = F.K S.n →
        S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
        S.depth = (fun x ↦ ambientDepth T hT x.val) →
        (∀ r : ℕ, 1 ≤ r → r ≤ F.L S.n →
          (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
        (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
        (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
          ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
        ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤
          Ce * (S.n : ℝ) ^ (1 + η) →
        (∀ j : ℕ, j ≤ F.L S.n →
          ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
            Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ η + S.n)) →
        ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤
          Cout * (S.n : ℝ) ^ (1 + (1 - BootstrapParameters.ell e₀) * η) := by
  intro he₀pos F
  obtain ⟨ct, Cent, eent, Cen, een, hct, htransport⟩ := exists_finiteFamilyTransportBound
  let Ctr := latticeTruncationRadiusConstant R J Δ (C_T + 1)
  have hCtr : 0 < Ctr := latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  have hall := sourceBootstrap_entropy_improvement_explicit hq R hJ hΔ hC_T hC₁ multiplicity
    hmultiplicity he₀ he₀₁ hct htransport (Ctr := Ctr) rfl
  exact ⟨Ctr, _, hCtr, mul_pos (show (0 : ℝ) < 8 * Ce + 12 * Real.log q + 30 by
      linarith only [Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq), hq, he₀₁, hCe,
        he₀pos]) (by positivity), _,
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)), hall Ce hCe⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan
