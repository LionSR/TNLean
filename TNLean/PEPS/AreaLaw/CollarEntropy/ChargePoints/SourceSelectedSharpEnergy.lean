/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.SourceSelectedSharpComparison
public import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.StrongSelectedDensityPower
public import TNLean.PEPS.AreaLaw.Collar.Scales.SourceSelectedEnergyPower
public import TNLean.PEPS.AreaLaw.Scanner.Statuses.SubsystemDimensionScale
public import QICLean.ManyBody.Entropy.Typical.CompressedTypicalSiteCoordinates
public import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# Paper-rate energy at the same source-selected charge point

The raw source comparison is invoked once. Its selected-density budget is
closed at the stronger rate `n^(-8*nu)`, keeping the original interval
`[n^(-nu), 2*n^(-nu)]`. The eighth root in the explicit energy cap then has
rate `n^(-nu)`. Literal rounded scales and the exact final margins absorb
fixed coefficients and logarithms, giving the paper rate `n^(-1/2000)`.

The actual defect retains the same physical ground energy and gap. Its
replica remainder is still explicit and vanishes only at fixed physical data
and weight. The sharp comparison is strengthened using that derived bound
at the unchanged selected point and prevector. The entropy telescope and
final area law remain separate.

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

/-- The explicit threshold of the paper-rate selected energy: the selected sharp-comparison
threshold, the `n^(-8ν)` selected-density threshold with the transport coefficient
`transportLogCoefficient q Ctr Cent eent Cen een` and exponent `transportLogExponent eent een`,
the selected-energy threshold with the actual charge-energy coefficient, the target-entropy
continuity threshold, the threshold for `4 ≤ n^ν`, and `n ≥ 3` (`08-scanner.tex`,
lines 457–533 and 839–911). -/
noncomputable def sourceSelectedSharpEnergyThreshold (q R : ℕ) (g C_T C₁ : ℝ)
    (multiplicity : ℕ) (P Ce Ctr Cent eent Cen een : ℝ) : ℕ :=
  max (sourceSelectedSharpThreshold q R Ctr g C₁ C_T multiplicity P)
    (max (finalSelectedDensityThreshold q Ce C₁ (transportLogCoefficient q Ctr Cent eent Cen een)
        (transportLogExponent eent een))
      (max (finalSelectedEnergyThreshold (actualChargeEnergyCoefficient q Ctr multiplicity Cen een)
          (transportLogExponent een (een + 1 / 8)) g)
        (max (truncationEntropyThreshold q g (C_T + 1))
          (max (Real.natRpowThreshold (Exponents.scannerNu : ℝ) 4) 3))))

/-- The paper-rate selected energy threshold is at least two. -/
theorem two_le_sourceSelectedSharpEnergyThreshold (q R : ℕ) (g C_T C₁ : ℝ)
    (multiplicity : ℕ) (P Ce Ctr Cent eent Cen een : ℝ) :
    2 ≤ sourceSelectedSharpEnergyThreshold q R g C_T C₁ multiplicity P Ce Ctr Cent eent Cen
      een :=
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
  ForallSourceChargeScan q R J Δ C_T C₁ Ctr multiplicity N F (fun n m ↦ F.L n / (8 * m))
    fun Λ T _ h S Ω ↦
      ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤
        Ce * (S.n : ℝ) ^ (1 + (Exponents.boxError : ℝ)) →
      (∀ j : ℕ, j ≤ F.L S.n →
        ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
          Ce * ((S.n : ℝ) * ((F.L S.n : ℕ) : ℝ) ^ (Exponents.boxError : ℝ) + S.n)) →
      2 * S.r₀ ≤ S.D → ∀ (_hDpos : 1 ≤ S.D) (_hDm : 4 * S.D ≤ S.m),
      P Λ T h S Ω

open Classical in
/-- Paper-rate selected density (`n^(-8*nu)`), normalized energy defect (`n^(-1/2000)` plus
replica remainder), and strengthened sharp comparison at the literal final scales, size
threshold `N`, budget constants `Ctarget, CB`, transport threshold `ct`, cap constants `C, Cl`,
and source entropy coefficient `Ce`.
Source: `08-scanner.tex`, lines 353–357, 399–533 and 839–911. -/
abbrev SourceSelectedSharpEnergyAt (q R : ℕ) [NeZero q]
    (J Δ C_T C₁ P Ctr Ctarget CB ct C Cl Ce : ℝ) (multiplicity N : ℕ) : Prop :=
  ForallFinalSharpEntropyScan q R J Δ C_T C₁ Ctr Ce multiplicity N fun Λ T _ h S Ω ↦
    let L := finalSharpScannerExponents.L S.n
    let g := Δ / positiveNormalization 1 (Δ / 2) J
    let B := CB * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)
    let C₀ := 512 * Real.exp 1 * (2 / g)
    HasSharpSourceWitness h J Δ C_T Ctarget CB S Ω fun hm hM e Ωt E _ hd Sent ell ↦
      letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
      let d := E.card
      let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
      let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
      let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
        replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
      ∀ W : ℝ, 1 ≤ W → W ≤ (S.n : ℝ) ^ (Exponents.scannerOmega : ℝ) →
        let a := W / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀; a * ℓ ≤ ct →
        HasSharpReplicaRemainders S.n S.m S.K d a Sent ell fun _ rem _ cU cL Cf _ _ ↦
          let εp := (S.n : ℝ) ^ (-(Exponents.scannerNu : ℝ))
          ∀ᶠ k : ℕ in atTop,
            ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc εp (2 * εp),
              let Q := S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p
              let defect := ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy
                k p - e) / (g / 2)
              let cap := C * W ^ 2 * (S.n : ℝ) ^ (Exponents.scannerEll : ℝ) * (S.D : ℝ) ^ 2 *
                (Real.log S.n) ^ Cl *
                  ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                    (1 - p) * (S.n : ℝ) ^ (-P) + p)
              0 ≤ Q / (S.K * S.n * S.D : ℝ) ∧
              Q / (S.K * S.n * S.D : ℝ) ≤ (S.n : ℝ) ^ (-(8 * (Exponents.scannerNu : ℝ))) ∧
              0 ≤ defect ∧ defect ≤ (e + cap + rem k) / (g / 2) ∧
              defect ≤ (S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2) ∧
              ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                SharpTerminalComparisonBound (T := T) S hm hM Ωt E ell C₀ B W cU cL Cf k s p
                  ((S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2)) τ

open Classical in
/-- The selected sharp density and energy bounds of
`exists_sourceTarget_selected_actualCharge_sharp_energy` at the named truncation
constant `Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)`, which depends only on
`R, J, Δ, C_T`, and at any transport constants satisfying the finite-family transport bound.
Source: `08-scanner.tex`, lines 353–357, 399–533 and 839–911. -/
theorem sourceTarget_selected_actualCharge_sharp_energy_explicit
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ)
    (hP : (Exponents.scannerNu : ℝ) ≤ P)
    {ct Cent eent Cen een : ℝ} (htransport : FiniteFamilyTransportBound ct Cent eent Cen een)
    {Ctr : ℝ} (hCtrEq : Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)) :
    ∀ Ce : ℝ, 0 ≤ Ce →
      SourceSelectedSharpEnergyAt q R J Δ C_T C₁ P Ctr (targetBudgetConstant q R Ctr)
        (statusMarginalBudgetConstant q R Ctr) ct
        (actualChargeEnergyCoefficient q Ctr multiplicity Cen een)
        (transportLogExponent een (een + 1 / 8)) Ce multiplicity
        (sourceSelectedSharpEnergyThreshold q R (Δ / positiveNormalization 1 (Δ / 2) J) C_T C₁
          multiplicity P Ce Ctr Cent eent Cen een) := by
  classical
  have hCtr : 0 < Ctr := hCtrEq ▸ latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  let Ct := transportLogCoefficient q Ctr Cent eent Cen een
  let Clt := transportLogExponent eent een
  obtain ⟨hCt, _, hcap⟩ := transport_coefficients_log_bound hq hCtr.le Cent eent Cen een
  let C := actualChargeEnergyCoefficient q Ctr multiplicity Cen een
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num)
    (transport_coefficients_log_bound hq hCtr.le
      (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen|) een
      (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen|) (een + 1 / 8)).1
  have hg : 0 < Δ / positiveNormalization 1 (Δ / 2) J :=
    div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  intro Ce hCe Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale
    hKScale hCeq hsize hdepth hrows hmult hclear htargetEntropy hprefix hrD hDpos hDm
  simp only [sourceSelectedSharpEnergyThreshold, max_le_iff] at hn
  obtain ⟨hnB, hnD, hnE, hnT, hnI, hnLog⟩ := hn
  with_reducible_and_instances
    obtain ⟨hm, hM, hK, hKL, hB, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail,
      hwindow, hd, ell, hpre, hdim, hweights⟩ :=
      sourceTarget_selected_actualCharge_sharp_comparison_explicit hq R hJ hΔ hC_T hC₁
        multiplicity hmultiplicity P htransport hCtrEq Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan
        hgraph hanchor hnB hr hmScale hDScale hKScale hCeq hsize hdepth hrows hmult hclear
        Ce (Exponents.boxError : ℝ) hprefix hrD hDpos hDm
  refine ⟨hm, hM, hK, hKL, hB, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail,
    hwindow, hd, ell, hpre, hdim, fun W hW hWupper hasmall ↦ ?_⟩
  with_reducible_and_instances
    obtain ⟨b, rem, Cb, cU, cL, Cf, cR, Ci, hCb, hcU, hcL, hCf, hcR, hCi, hb0, hb, hrem0, hrem,
      hlimU, hlimL, hlimR, hpoints⟩ := hweights W (zero_lt_one.trans_le hW) hWupper hasmall
  refine ⟨b, rem, Cb, cU, cL, Cf, cR, Ci, hCb, hcU, hcL, hCf, hcR, hCi, hb0, hb, hrem0, hrem,
    hlimU, hlimL, hlimR, ?_⟩
  let L := finalSharpScannerExponents.L S.n
  let X := S.A.filter fun x ↦ x.val ∈ T
  let g := Δ / positiveNormalization 1 (Δ / 2) J
  let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
  let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ (Exponents.boxError : ℝ) + S.n) + (S.n : ℝ) ^ (-247 : ℝ)
  let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
    (ManyBody.regionEntropy Ωt X) w
  let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
  have : NeZero E.card := NeZero.of_pos hd
  let d := E.card
  let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
  let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
  let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
    replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
  let a := W / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀
  let εp := (S.n : ℝ) ^ (-(Exponents.scannerNu : ℝ))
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
  have hG : Cent * ℓ ^ eent ≤ Ct * Real.log (S.n : ℝ) ^ Clt :=
    (hcap S.n (Real.one_le_log_natCast_of_three_le hnLog) ℓ hℓ1
      (by dsimp only [ℓ, roundedLogRadius]; rw [hr])).1
  have hstrong : ∀ᶠ k : ℕ in atTop,
      ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc εp (2 * εp),
        let Q := S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p
        let defect := ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy
          k p - e) / (g / 2)
        let cap := C * W ^ 2 * (S.n : ℝ) ^ (Exponents.scannerEll : ℝ) * (S.D : ℝ) ^ 2 *
          (Real.log S.n) ^ transportLogExponent een (een + 1 / 8) *
            ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
              (1 - p) * (S.n : ℝ) ^ (-P) + p)
        Q / (S.K * S.n * S.D : ℝ) ≤ (S.n : ℝ) ^ (-(8 * (Exponents.scannerNu : ℝ))) ∧
        0 ≤ defect ∧ defect ≤ (e + cap + rem k) / (g / 2) ∧
        ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
          SharpTerminalComparisonBound (T := T) S hm hM Ωt E ell (512 * Real.exp 1 * (2 / g))
            (statusMarginalBudgetConstant q R Ctr * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12))
            W cU cL Cf k s p ((e + cap + rem k) / (g / 2)) τ := by
    dsimp only [finalSharpScannerExponents, ScannerExponents.m, ScannerExponents.D,
      ScannerExponents.L] at hmScale hDScale hKScale L
    have hclosure := final_selectedDensity_le_eightNu_of_finalSelectedDensityThreshold_le
      hq Ce C₁ Ct Clt hCe hC₁ (zero_le_one.trans hCt) hnD
    simp only [← hmScale, ← hDScale, ← hKScale] at hclosure
    apply hclosure W hW hWupper (ManyBody.regionEntropy Ωt X) (Real.log (d : ℝ)) z Bsh
      (Cent * ℓ ^ eent) hwindow.2.2.1 hwindow.2.1 hSt hlogd le_rfl hG
      (roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb)) hlimR
    filter_upwards [hpoints εp (2 * εp) hεp (by linarith only [hεp]) hεp2] with k hk
    obtain ⟨s, p, hp, hQ, hkeep⟩ := hk
    refine ⟨s, p, hp, ?_, hkeep⟩
    have hKr : (0 : ℝ) < S.K := by exact_mod_cast (show 0 < S.K by omega)
    have hrate : Cent * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent =
        (Cent * ℓ ^ eent) * W * a ^ (1 / 4 : ℝ) := by
      calc _ = (Cent * ℓ ^ eent) * (a * S.K) * a ^ (1 / 4 : ℝ) := by ring
        _ = _ := by rw [div_mul_cancel₀ W hKr.ne']
    rw [hrate] at hQ
    simpa only [hCeq, εp, a, show 2 * εp - εp = εp by ring, _root_.mul_assoc] using hQ
  filter_upwards [hstrong] with k hk
  obtain ⟨s, p, hp, hQ, hδ0, hδcap, hsharp⟩ := hk
  have hQ0 : 0 ≤ S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p /
      (S.K * S.n * S.D : ℝ) :=
    div_nonneg (S.actualChargeEntropyDefect_nonneg hm hM s.val dims energy
      (by dsimp only [a]; positivity) k pre p) (by positivity)
  have henergyN := (final_selectedEnergy_le_rpow_of_finalSelectedEnergyThreshold_le (P := P)
    (zero_le_one.trans hC) hg hP hnE).2 W _ p e hW hWupper hQ0 hQ hp (he.trans (min_le_left _ _))
  dsimp only [finalSharpScannerExponents, ScannerExponents.D] at hDScale
  simp only [finalSelectedEnergyCap, ← hDScale] at henergyN
  have hcaprem : (e + C * W ^ 2 * (S.n : ℝ) ^ (Exponents.scannerEll : ℝ) * (S.D : ℝ) ^ 2 *
      (Real.log S.n) ^ transportLogExponent een (een + 1 / 8) *
        ((1 - p) * (S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p /
          (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) + (1 - p) * (S.n : ℝ) ^ (-P) + p) + rem k) /
      (g / 2) ≤ (S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2) := by
    rw [add_div]; exact _root_.add_le_add henergyN le_rfl
  with_reducible_and_instances
    exact ⟨s, p, hp, hQ0, hQ, hδ0, hδcap, hδcap.trans hcaprem,
      fun τ hτ hτhalf ↦ (hsharp τ hτ hτhalf).trans (by gcongr)⟩


open Classical in
/-- The concrete source scanner has density at most `n^(-8*nu)` and
normalized energy defect at most `n^(-1/2000)` plus its fixed-instance
replica remainder, at its unchanged selected charge point. Fixed physical and
transport constants precede
the entropy coefficient; that coefficient precedes the size threshold.
The label sequence precedes every admissible weight `1 ≤ W ≤ n^omega`.
Replica thresholds may depend on the fixed physical instance and weight.
Source: `08-scanner.tex`, lines 353–357, 399–533 and 839–911. -/
theorem exists_sourceTarget_selected_actualCharge_sharp_energy
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ)
    (hP : (Exponents.scannerNu : ℝ) ≤ P) :
    ∃ Ctr Ctarget CB ct _Cent _eent _Cen _een C Cl : ℝ,
      0 < Ctr ∧ 0 < Ctarget ∧ 0 < CB ∧ 0 < ct ∧ 1 ≤ C ∧ 0 ≤ Cl ∧
      ∀ Ce : ℝ, 0 ≤ Ce → ∃ N : ℕ, 2 ≤ N ∧
        SourceSelectedSharpEnergyAt q R J Δ C_T C₁ P Ctr Ctarget CB ct C Cl Ce multiplicity N := by
  obtain ⟨ct, Cent, eent, Cen, een, hct, htransport⟩ := exists_finiteFamilyTransportBound
  let Ctr := latticeTruncationRadiusConstant R J Δ (C_T + 1)
  have hCtr : 0 < Ctr := latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  have hall := sourceTarget_selected_actualCharge_sharp_energy_explicit hq R hJ hΔ hC_T hC₁
    multiplicity hmultiplicity P hP htransport (Ctr := Ctr) rfl
  have hcoeff := transport_coefficients_log_bound (NeZero.pos q) hCtr.le
    (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen|) een
    (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen|) (een + 1 / 8)
  exact ⟨Ctr, _, _, ct, Cent, eent, Cen, een, _, _, hCtr, one_pos.trans_le (le_max_left _ _),
    statusMarginalBudgetConstant_pos q R hCtr.le, hct,
    one_le_mul_of_one_le_of_one_le (by norm_num) hcoeff.1, hcoeff.2.1,
    fun Ce hCe => ⟨_, two_le_sourceSelectedSharpEnergyThreshold _ _ _ _ _ _ _ _ _ _ _ _ _,
      hall Ce hCe⟩⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan
