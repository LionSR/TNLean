/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.SourceSelectedSharpComparison
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.StrongSelectedDensityPower
import TNLean.PEPS.AreaLaw.Collar.Scales.SourceSelectedEnergyPower
import TNLean.PEPS.AreaLaw.Scanner.Statuses.SubsystemDimensionScale
import QICLean.ManyBody.Entropy.Typical.CompressedTypicalSiteCoordinates
import QICLean.ManyBody.Hamiltonian.GroundSpace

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
private theorem selected_sharp_energy_of_points
    {Λ T : Finset (ℤ × ℤ)} {q R : ℕ} [NeZero q] (hq : 1 ≤ q)
    [LinearOrder (AdmissibleSupport Λ R)]
    {J Δ C_T C₁ P Ce Ctr Cent eent Cen een W e C₀ B : ℝ}
    (hΔ : 0 < Δ) (hC₁ : 0 < C₁) (hP : (Exponents.scannerNu : ℝ) ≤ P)
    (hCtr : 0 < Ctr) (hCe : 0 ≤ Ce) (hW : 1 ≤ W)
    (multiplicity : ℕ) (h : PlaneInteraction Λ q R)
    (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
    (hWupper : W ≤ (S.n : ℝ) ^ (Exponents.scannerOmega : ℝ))
    (hm : 0 < S.m) (hM : 0 < S.M) (hK : 1 ≤ S.K)
    (hr : S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊)
    (hmScale : S.m = ⌊(S.n : ℝ) ^ (Exponents.scannerMu : ℝ)⌋₊)
    (hDScale : S.D = ⌈(S.n : ℝ) ^ (Exponents.scannerKappa : ℝ)⌉₊)
    (hKScale : S.K = ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ / (8 * S.m))
    (hCeq : S.C₁ = C₁)
    (hnD : finalSelectedDensityThreshold q Ce C₁
      (transportLogCoefficient q Ctr Cent eent Cen een) (transportLogExponent eent een) ≤ S.n)
    (hnE : finalSelectedEnergyThreshold (actualChargeEnergyCoefficient q Ctr multiplicity Cen een)
      (transportLogExponent een (een + 1 / 8)) (Δ / positiveNormalization 1 (Δ / 2) J) ≤ S.n)
    (hnT : truncationEntropyThreshold q (Δ / positiveNormalization 1 (Δ / 2) J) (C_T + 1) ≤ S.n)
    (hnI : Real.natRpowThreshold (Exponents.scannerNu : ℝ) 4 ≤ S.n) (hnLog : 3 ≤ S.n)
    (Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1) (hΩt : ‖Ωt‖ = 1)
    (hXcard : ((S.A.filter fun x ↦ x.val ∈ T).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2)
    (htargetEntropy : ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤
      Ce * (S.n : ℝ) ^ (1 + (Exponents.boxError : ℝ)))
    (he : e ≤ (S.n : ℝ) ^ (-1000 : ℝ))
    (htrace : Matrix.traceDistance (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
      (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ≤
        Real.sqrt (2 * min ((S.n : ℝ) ^ (-1000 : ℝ))
          (Δ / positiveNormalization 1 (Δ / 2) J / 4) /
            (Δ / positiveNormalization 1 (Δ / 2) J)))
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)))
    (rem : ℕ → ℝ) (Cb cU cL Cf cR Ci : ℝ) :
    let L := ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
    let X := S.A.filter fun x ↦ x.val ∈ T; let β := fun _ : ↥Λ ↦ Fin q
    let g := Δ / positiveNormalization 1 (Δ / 2) J; let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
    let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ (Exponents.boxError : ℝ) + S.n) +
      (S.n : ℝ) ^ (-247 : ℝ)
    let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
      (ManyBody.regionEntropy Ωt X) w
    let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
    ∀ hd : 0 < E.card, letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩; let d := E.card
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ωt
    let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
      (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
    let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
    let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
    let σ := terminalPartition S (S.n * S.m)
    let near := fun j band ↦ receiving (σ j band) false
    let middleRegion := fun j band ↦ middle (σ j band)
    let gpre := fun j band ↦ ManyBody.regionEntropy Ωt (near j band) +
      ManyBody.regionEntropy Ωt (near j band ∪ middleRegion j band)ᶜ -
      ManyBody.regionEntropy Ωt (middleRegion j band)
    let gpost := fun j band ↦ ManyBody.regionEntropy Ωt (positiveNear S.depth (σ j band)) +
      ManyBody.regionEntropy Ωt (positiveNearMiddle S.depth (σ j band)) -
      ManyBody.regionEntropy Ωt (middle (σ j band))
    let gaps := (Finset.univ :
      Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image (fun j ↦ gpre j.1 j.2)
    let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
    let tree := fun (s : Fin (S.n * S.m)) (p : ℝ) ↦
      ((S.actualChargeData hm hM s.val).tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
        (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
    let Gpre := fun s p ↦ (∑ band, ∑ j, (tree s p).weight j * gpre j band) / (S.K : ℝ)
    let Gpost := fun s p ↦ (∑ band, ∑ j, (tree s p).weight j * gpost j band) / (S.K : ℝ)
    let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
      replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
    let a := W / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀
    let Brough := 2 * Real.log (d : ℝ) - Real.log z +
      W * (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q : ℝ)))
    let rate := Cent * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent
    let density := fun (k : ℕ) (s : Fin (S.n * S.m)) (p : ℝ) ↦
      S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p /
        (S.K * S.n * S.D : ℝ)
    let defect := fun (k : ℕ) (s : Fin (S.n * S.m)) (p : ℝ) ↦
      ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy k p - e) / (g / 2)
    let cap := fun (k : ℕ) (s : Fin (S.n * S.m)) (p : ℝ) ↦
      actualChargeEnergyCoefficient q Ctr multiplicity Cen een * W ^ 2 *
        (S.n : ℝ) ^ (Exponents.scannerEll : ℝ) * (S.D : ℝ) ^ 2 *
        (Real.log S.n) ^ transportLogExponent een (een + 1 / 8) *
          ((1 - p) * (density k s p) ^ (1 / 8 : ℝ) + (1 - p) * (S.n : ℝ) ^ (-P) + p)
    let sharpBound := fun (k : ℕ) (s : Fin (S.n * S.m)) (p u : ℝ) ↦
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 → 2 * Sent + Gpre s p - Gpost s p ≤
        2 * (2 * Real.log (d : ℝ) - Real.log z) / W + τ * Gpre s p + 2 * τ * Real.log (d : ℝ) +
          (3 + 1 / a) * Real.binEntropy τ + 37 * (C₀ * B) * a - Real.log z / a +
          u / τ * max 0 (2 * Sent + gmax) +
          2 * Real.bellOverlapRemainder d cU S.K k / W +
          sharpLowerRemainder a cL Cf ell Sent k
    1 - (S.n : ℝ) ^ (-100 : ℝ) ≤ z → 0 < z →
    (∀ i ∈ E, Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤
        (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
      (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ≤
        Real.exp (-ManyBody.regionEntropy Ωt X + w)) →
    Tendsto (roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) →
    (∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 → ∀ᶠ k : ℕ in atTop,
      ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc p₀ p₁,
        density k s p ≤
          (2 * (S.C₁ + 1) / (W * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀))) *
            (Brough + (2 * S.n * S.m : ℕ) * rate +
              roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb) k) ∧
        0 ≤ defect k s p ∧ defect k s p ≤ (e + cap k s p + rem k) / (g / 2) ∧
        sharpBound k s p ((e + cap k s p + rem k) / (g / 2))) →
    let εp := (S.n : ℝ) ^ (-(Exponents.scannerNu : ℝ))
    ∀ᶠ k : ℕ in atTop,
      ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc εp (2 * εp),
        0 ≤ density k s p ∧
        density k s p ≤ (S.n : ℝ) ^ (-(8 * (Exponents.scannerNu : ℝ))) ∧
        0 ≤ defect k s p ∧ defect k s p ≤ (e + cap k s p + rem k) / (g / 2) ∧
        defect k s p ≤ (S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2) ∧
        sharpBound k s p ((S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2)) := by
  classical
  intro L X β g w Bsh E z hd
  have : NeZero E.card := NeZero.of_pos hd
  intro d ΩX ψ Sent dims energy σ near middleRegion gpre gpost gaps gmax
    tree Gpre Gpost pre a ℓ Brough rate density defect cap sharpBound
    hzLower hzPos hEeigs hlimR hpoints εp
  let Ct := transportLogCoefficient q Ctr Cent eent Cen een
  let Clt := transportLogExponent eent een
  obtain ⟨hCt, _, hcap⟩ := transport_coefficients_log_bound hq hCtr.le Cent eent Cen een
  let C := actualChargeEnergyCoefficient q Ctr multiplicity Cen een
  let Cl := transportLogExponent een (een + 1 / 8)
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by norm_num)
    (transport_coefficients_log_bound hq hCtr.le
      (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen|) een
      (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen|) (een + 1 / 8)).1
  have hg : 0 < g := div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  have hcont := abs_regionEntropy_sub_le_of_truncationEntropyThreshold_le q hq g (C_T + 1) hg
    hnT Λ Ω Ωt hΩ hΩt X hXcard htrace
  have hSt : ManyBody.regionEntropy Ωt X ≤
      Ce * (S.n : ℝ) ^ (1 + (Exponents.boxError : ℝ)) + (S.n : ℝ) ^ (-247 : ℝ) := by
    have h := le_abs_self (ManyBody.regionEntropy Ωt X - ManyBody.regionEntropy Ω X)
    linarith
  have hlogd : |Real.log (d : ℝ) - ManyBody.regionEntropy Ωt X| ≤ w - Real.log z :=
    (abs_log_card_and_selectedSchmidtEntropy_sub_le Ωt hΩt X E w hzPos hEeigs).1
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
        density k s p ≤ (S.n : ℝ) ^ (-(8 * (Exponents.scannerNu : ℝ))) ∧
        0 ≤ defect k s p ∧ defect k s p ≤ (e + cap k s p + rem k) / (g / 2) ∧
        sharpBound k s p ((e + cap k s p + rem k) / (g / 2)) := by
    have hclosure := final_selectedDensity_le_eightNu_of_finalSelectedDensityThreshold_le
      hq Ce C₁ Ct Clt hCe hC₁ (zero_le_one.trans hCt) hnD
    simp only [← hmScale, ← hDScale, ← hKScale] at hclosure
    apply hclosure W hW hWupper (ManyBody.regionEntropy Ωt X) (Real.log (d : ℝ)) z Bsh
      (Cent * ℓ ^ eent) hzPos hzLower hSt hlogd le_rfl hG
      (roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb)) hlimR
    filter_upwards [hpoints εp (2 * εp) hεp (by linarith) hεp2] with k hk
    obtain ⟨s, p, hp, hQ, hkeep⟩ := hk
    refine ⟨s, p, hp, ?_, hkeep⟩
    have hKr : (0 : ℝ) < S.K := by exact_mod_cast (show 0 < S.K by omega)
    have hrate : rate = (Cent * ℓ ^ eent) * W * a ^ (1 / 4 : ℝ) := by
      calc rate = (Cent * ℓ ^ eent) * (a * S.K) * a ^ (1 / 4 : ℝ) := by dsimp only [rate]; ring
        _ = _ := by rw [div_mul_cancel₀ W hKr.ne']
    rw [hrate] at hQ
    simpa only [density, hCeq, εp, Brough, a, show 2 * εp - εp = εp by ring,
      _root_.mul_assoc] using hQ
  filter_upwards [hstrong] with k hk
  obtain ⟨s, p, hp, hQ, hδ0, hδcap, hsharp⟩ := hk
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hQ0 : 0 ≤ density k s p := div_nonneg
    (S.actualChargeEntropyDefect_nonneg hm hM s.val dims energy ha k pre p) (by positivity)
  have henergyN := (final_selectedEnergy_le_rpow_of_finalSelectedEnergyThreshold_le (P := P)
    (zero_le_one.trans hC) hg hP hnE).2 W (density k s p) p e hW hWupper hQ0 hQ hp he
  simp only [finalSelectedEnergyCap, ← hDScale] at henergyN
  have hcaprem : (e + cap k s p + rem k) / (g / 2) ≤
      (S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2) := by
    rw [add_div]; exact _root_.add_le_add henergyN le_rfl
  refine ⟨s, p, hp, hQ0, hQ, hδ0, hδcap, hδcap.trans hcaprem, fun τ hτ hτhalf ↦ ?_⟩
  have hterm := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hcaprem hτ.le) (le_max_left 0 (2 * Sent + gmax))
  linarith [hsharp τ hτ hτhalf]

open Classical in
/-- The selected sharp density and energy bounds of
`exists_sourceTarget_selected_actualCharge_sharp_energy_of_threshold_le` at the named truncation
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
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
              (_ : ∀ X, ‖h.term X‖ ≤ J)
          (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) →
          sourceSelectedSharpEnergyThreshold q R (Δ / positiveNormalization 1 (Δ / 2) J) C_T C₁
            multiplicity P Ce Ctr Cent eent Cen een ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
          S.m = ⌊(S.n : ℝ) ^ (Exponents.scannerMu : ℝ)⌋₊ →
          S.D = ⌈(S.n : ℝ) ^ (Exponents.scannerKappa : ℝ)⌉₊ →
          S.K = ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ / (8 * S.m) →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r →
            r ≤ ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ +
              10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤
            Ce * (S.n : ℝ) ^ (1 + (Exponents.boxError : ℝ)) →
          (∀ j : ℕ, j ≤ ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) *
                ((⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ : ℕ) : ℝ) ^
                  (Exponents.boxError : ℝ) + S.n)) →
          2 * S.r₀ ≤ S.D → ∀ (_hDpos : 1 ≤ S.D) (_hDm : 4 * S.D ≤ S.m),
          ∃ (hm : 0 < S.m) (hM : 0 < S.M),
          let L := ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
          let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q
          let g := Δ / positiveNormalization 1 (Δ / 2) J
          let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
          let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
          let δtail := (S.n : ℝ) ^ (-100 : ℝ)
          let B := statusMarginalBudgetConstant q R Ctr *
            ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)
          let C₀ := 512 * Real.exp 1 * (2 / g)
          let _Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ (Exponents.boxError : ℝ) + S.n) +
            (S.n : ℝ) ^ (-247 : ℝ)
          1 ≤ S.K ∧ 8 * S.K * S.m ≤ L ∧ 1 ≤ B ∧
          ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧
          X ⊆ S.truncationSet L ∧
          ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
            (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
              groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
            0 ≤ e ∧ e ≤ ε ∧
            Matrix.traceDistance
                (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
                (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ≤ Real.sqrt (2 * ε / g) ∧
            ManyBody.cutLogBudget
                (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i))
                (fun _ ↦ q) X ≤
              targetBudgetConstant q R Ctr * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
            Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt X) w ≤ δtail ∧
            let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt X) w
            let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
            (0 < 1 - δtail ∧ 1 - δtail ≤ z ∧ 0 < z ∧ z ≤ 1 ∧ E.Nonempty ∧
              ∀ i ∈ E, 0 < (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
                Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤
                  (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
                (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ≤
                  Real.exp (-ManyBody.regionEntropy Ωt X + w)) ∧
            ∃ hd : 0 < E.card,
            letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
            let d := E.card
            let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
              (ManyBody.cutEquiv β X) Ωt
            let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
              compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
            let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
              (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
            let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
            let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
            let σ := terminalPartition S (S.n * S.m)
            let near := fun j band ↦ receiving (σ j band) false
            let middleRegion := fun j band ↦ middle (σ j band)
            let gpre := fun j band ↦ ManyBody.regionEntropy Ωt (near j band) +
              ManyBody.regionEntropy Ωt (near j band ∪ middleRegion j band)ᶜ -
              ManyBody.regionEntropy Ωt (middleRegion j band)
            let gpost := fun j band ↦
              ManyBody.regionEntropy Ωt (positiveNear S.depth (σ j band)) +
                ManyBody.regionEntropy Ωt (positiveNearMiddle S.depth (σ j band)) -
                ManyBody.regionEntropy Ωt (middle (σ j band))
            let gaps := (Finset.univ :
              Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image
                (fun j ↦ gpre j.1 j.2)
            let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
            let tree := fun (s : Fin (S.n * S.m)) (p : ℝ) ↦
              ((S.actualChargeData hm hM s.val).tree
                (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
                (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
            let Gpre := fun s p ↦
              (∑ band, ∑ j, (tree s p).weight j * gpre j band) / (S.K : ℝ)
            let Gpost := fun s p ↦
              (∑ band, ∑ j, (tree s p).weight j * gpost j band) / (S.K : ℝ)
            ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
              let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
                replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
              (∀ k : ℕ, 0 < k →
                let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
                  globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
                ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) ∧
              Asymptotics.IsLittleO atTop
                (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent)
                (fun k : ℕ ↦ (k : ℝ)) ∧
              ∀ W : ℝ, 1 ≤ W → W ≤ (S.n : ℝ) ^ (Exponents.scannerOmega : ℝ) →
                let a := W / (S.K : ℝ)
                let ℓ := transportLogDimBound q S.r₀
                a * ℓ ≤ ct →
                ∃ (b rem : ℕ → ℝ) (Cb cU cL Cf cR Ci : ℝ),
                  0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cL ∧ 0 ≤ Cf ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧
                  (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
                  (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
                  Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
                  Tendsto (sharpLowerRemainder a cL Cf ell Sent) atTop (𝓝 0) ∧
                  Tendsto (roughEndpointRemainder d cR S.K
                    (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
                  let εp := (S.n : ℝ) ^ (-(Exponents.scannerNu : ℝ))
                    ∀ᶠ k : ℕ in atTop,
                      ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc εp (2 * εp),
                        let Q := S.actualChargeEntropyDefect hm hM s.val dims energy
                          (a / 2) k (pre k) p
                        let defect :=
                          ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy k p -
                            e) /
                            (g / 2)
                        let cap := actualChargeEnergyCoefficient q Ctr multiplicity Cen een *
                          W ^ 2 * (S.n : ℝ) ^ (Exponents.scannerEll : ℝ) * (S.D : ℝ) ^ 2 *
                          (Real.log S.n) ^ transportLogExponent een (een + 1 / 8) *
                            ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                              (1 - p) * (S.n : ℝ) ^ (-P) + p)
                        0 ≤ Q / (S.K * S.n * S.D : ℝ) ∧
                        Q / (S.K * S.n * S.D : ℝ) ≤
                          (S.n : ℝ) ^ (-(8 * (Exponents.scannerNu : ℝ))) ∧
                        0 ≤ defect ∧ defect ≤ (e + cap + rem k) / (g / 2) ∧
                        defect ≤ (S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2) ∧
                        ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                          2 * Sent + Gpre s p - Gpost s p ≤
                            2 * (2 * Real.log (d : ℝ) - Real.log z) / W +
                              τ * Gpre s p + 2 * τ * Real.log (d : ℝ) +
                              (3 + 1 / a) * Real.binEntropy τ + 37 * (C₀ * B) * a -
                              Real.log z / a +
                                ((S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2)) / τ *
                                max 0 (2 * Sent + gmax) +
                              2 * Real.bellOverlapRemainder d cU S.K k / W +
                                sharpLowerRemainder a cL Cf ell Sent k := by
  classical
  intro Ce hCe Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale
    hKScale hCeq hsize hdepth hrows hmult hclear htargetEntropy hprefix hrD hDpos hDm
  simp only [sourceSelectedSharpEnergyThreshold, max_le_iff] at hn
  obtain ⟨hnB, hnD, hnE, hnT, hnI, hnLog⟩ := hn
  obtain ⟨hm, hM, hK, hKL, hB, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail,
    hwindow, hd, ell, hpre, hdim, hweights⟩ :=
    sourceTarget_selected_actualCharge_sharp_comparison_explicit hq R hJ hΔ hC_T hC₁
      multiplicity hmultiplicity P htransport hCtrEq Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan
      hgraph hanchor hnB hr hmScale hDScale hKScale hCeq hsize hdepth hrows hmult hclear
      Ce (Exponents.boxError : ℝ) hprefix hrD hDpos hDm
  refine ⟨hm, hM, hK, hKL, hB, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail,
    hwindow, hd, ell, hpre, hdim, fun W hW hWupper hasmall ↦ ?_⟩
  obtain ⟨b, rem, Cb, cU, cL, Cf, cR, Ci, hCb, hcU, hcL, hCf, hcR, hCi, hb0, hb, hrem0, hrem,
    hlimU, hlimL, hlimR, hpoints⟩ := hweights W (zero_lt_one.trans_le hW) hWupper hasmall
  refine ⟨b, rem, Cb, cU, cL, Cf, cR, Ci, hCb, hcU, hcL, hCf, hcR, hCi, hb0, hb, hrem0, hrem,
    hlimU, hlimL, hlimR, ?_⟩
  exact selected_sharp_energy_of_points hq hΔ hC₁ hP
    (hCtrEq ▸ latticeTruncationRadiusConstant_pos R hΔ (by positivity)) hCe hW multiplicity h S
    hWupper hm hM hK hr hmScale hDScale hKScale hCeq hnD hnE hnT hnI hnLog Ω Ωt hΩ htrgs.1
    ((Nat.cast_le.mpr (Finset.card_le_card hX)).trans hcard) htargetEntropy
    (he.trans (min_le_left _ _)) htrace ell rem Cb cU cL Cf cR Ci hd hwindow.2.1 hwindow.2.2.1
    (fun i hi ↦ (hwindow.2.2.2.2.2 i hi).2) hlimR hpoints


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
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
              (_ : ∀ X, ‖h.term X‖ ≤ J)
          (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) → N ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
          S.m = ⌊(S.n : ℝ) ^ (Exponents.scannerMu : ℝ)⌋₊ →
          S.D = ⌈(S.n : ℝ) ^ (Exponents.scannerKappa : ℝ)⌉₊ →
          S.K = ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ / (8 * S.m) →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r →
            r ≤ ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ +
              10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ManyBody.regionEntropy Ω (S.A.filter fun x ↦ x.val ∈ T) ≤
            Ce * (S.n : ℝ) ^ (1 + (Exponents.boxError : ℝ)) →
          (∀ j : ℕ, j ≤ ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) *
                ((⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ : ℕ) : ℝ) ^
                  (Exponents.boxError : ℝ) + S.n)) →
          2 * S.r₀ ≤ S.D → ∀ (_hDpos : 1 ≤ S.D) (_hDm : 4 * S.D ≤ S.m),
          ∃ (hm : 0 < S.m) (hM : 0 < S.M),
          let L := ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
          let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q
          let g := Δ / positiveNormalization 1 (Δ / 2) J
          let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
          let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
          let δtail := (S.n : ℝ) ^ (-100 : ℝ)
          let B := CB * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)
          let C₀ := 512 * Real.exp 1 * (2 / g)
          let _Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ (Exponents.boxError : ℝ) + S.n) +
            (S.n : ℝ) ^ (-247 : ℝ)
          1 ≤ S.K ∧ 8 * S.K * S.m ≤ L ∧ 1 ≤ B ∧
          ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧
          X ⊆ S.truncationSet L ∧
          ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
            (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
              groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
            0 ≤ e ∧ e ≤ ε ∧
            Matrix.traceDistance
                (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
                (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ≤ Real.sqrt (2 * ε / g) ∧
            ManyBody.cutLogBudget
                (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i))
                (fun _ ↦ q) X ≤
              Ctarget * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
            Entropy.surprisalTail (ManyBody.regionState_isHermitian X Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt X) w ≤ δtail ∧
            let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
              (ManyBody.regionEntropy Ωt X) w
            let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
            (0 < 1 - δtail ∧ 1 - δtail ≤ z ∧ 0 < z ∧ z ≤ 1 ∧ E.Nonempty ∧
              ∀ i ∈ E, 0 < (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
                Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤
                  (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
                (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ≤
                  Real.exp (-ManyBody.regionEntropy Ωt X + w)) ∧
            ∃ hd : 0 < E.card,
            letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
            let d := E.card
            let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
              (ManyBody.cutEquiv β X) Ωt
            let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
              compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
            let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
              (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
            let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
            let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
            let σ := terminalPartition S (S.n * S.m)
            let near := fun j band ↦ receiving (σ j band) false
            let middleRegion := fun j band ↦ middle (σ j band)
            let gpre := fun j band ↦ ManyBody.regionEntropy Ωt (near j band) +
              ManyBody.regionEntropy Ωt (near j band ∪ middleRegion j band)ᶜ -
              ManyBody.regionEntropy Ωt (middleRegion j band)
            let gpost := fun j band ↦
              ManyBody.regionEntropy Ωt (positiveNear S.depth (σ j band)) +
                ManyBody.regionEntropy Ωt (positiveNearMiddle S.depth (σ j band)) -
                ManyBody.regionEntropy Ωt (middle (σ j band))
            let gaps := (Finset.univ :
              Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image
                (fun j ↦ gpre j.1 j.2)
            let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
            let tree := fun (s : Fin (S.n * S.m)) (p : ℝ) ↦
              ((S.actualChargeData hm hM s.val).tree
                (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
                (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
            let Gpre := fun s p ↦
              (∑ band, ∑ j, (tree s p).weight j * gpre j band) / (S.K : ℝ)
            let Gpost := fun s p ↦
              (∑ band, ∑ j, (tree s p).weight j * gpost j band) / (S.K : ℝ)
            ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
              let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
                replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
              (∀ k : ℕ, 0 < k →
                let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
                  globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
                ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) ∧
              Asymptotics.IsLittleO atTop
                (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent)
                (fun k : ℕ ↦ (k : ℝ)) ∧
              ∀ W : ℝ, 1 ≤ W → W ≤ (S.n : ℝ) ^ (Exponents.scannerOmega : ℝ) →
                let a := W / (S.K : ℝ)
                let ℓ := transportLogDimBound q S.r₀
                a * ℓ ≤ ct →
                ∃ (b rem : ℕ → ℝ) (Cb cU cL Cf cR Ci : ℝ),
                  0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cL ∧ 0 ≤ Cf ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧
                  (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
                  (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
                  Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
                  Tendsto (sharpLowerRemainder a cL Cf ell Sent) atTop (𝓝 0) ∧
                  Tendsto (roughEndpointRemainder d cR S.K
                    (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
                  let εp := (S.n : ℝ) ^ (-(Exponents.scannerNu : ℝ))
                    ∀ᶠ k : ℕ in atTop,
                      ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc εp (2 * εp),
                        let Q := S.actualChargeEntropyDefect hm hM s.val dims energy
                          (a / 2) k (pre k) p
                        let defect :=
                          ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy k p -
                            e) /
                            (g / 2)
                        let cap := C * W ^ 2 * (S.n : ℝ) ^ (Exponents.scannerEll : ℝ) *
                          (S.D : ℝ) ^ 2 * (Real.log S.n) ^ Cl *
                            ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                              (1 - p) * (S.n : ℝ) ^ (-P) + p)
                        0 ≤ Q / (S.K * S.n * S.D : ℝ) ∧
                        Q / (S.K * S.n * S.D : ℝ) ≤
                          (S.n : ℝ) ^ (-(8 * (Exponents.scannerNu : ℝ))) ∧
                        0 ≤ defect ∧ defect ≤ (e + cap + rem k) / (g / 2) ∧
                        defect ≤ (S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2) ∧
                        ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                          2 * Sent + Gpre s p - Gpost s p ≤
                            2 * (2 * Real.log (d : ℝ) - Real.log z) / W +
                              τ * Gpre s p + 2 * τ * Real.log (d : ℝ) +
                              (3 + 1 / a) * Real.binEntropy τ + 37 * (C₀ * B) * a -
                              Real.log z / a +
                                ((S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2)) / τ *
                                max 0 (2 * Sent + gmax) +
                              2 * Real.bellOverlapRemainder d cU S.K k / W +
                                sharpLowerRemainder a cL Cf ell Sent k := by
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
