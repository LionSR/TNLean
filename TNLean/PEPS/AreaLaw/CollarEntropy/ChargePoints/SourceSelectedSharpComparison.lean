/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.SourceTargetSharpMoments
public import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.GenericChargeEnergy
public import QICLean.Representation.Bell.LabelDimensionRemainder
public import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualEndpointRoughBudget
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualRoundTransport
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualSharpComparison
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.RoughSelectionBudget
import QICLean.ManyBody.Replica.LowDefect.GlobalSchmidtBell
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.ActualSelectedChargeEnergy
import TNLean.PEPS.AreaLaw.Scanner.Rounds.AugmentedReplicaPrevectorProperties

/-!
# One physical target witness and its selected actual sharp comparison

The target-window theorem is invoked once. Its same truncated ground vector
supplies the sharp moments and chooses one physical Schmidt--Bell sequence
before the total weight. The actual selector, uniform transport energy,
fixed-scale coefficient theorem and both sharp rates are then instantiated.
No selected-point, coefficient-cap or norm-comparison conclusion is a premise.

The original-state prefix entropy input supplies the actual rough endpoint
budget and an explicit selected-density bound. Transport smallness and geometric
separation remain explicit. This does not prove the final density power, safe-box entropy
bounds or Proposition 9.6.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`07-comparators.tex`, lines 130--153, 240--281 and 383--418;
`08-scanner.tex`, lines 400--533 and 839--911, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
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

open SpectralFilter ActualTerminals

/-- The explicit threshold of the selected actual sharp comparison: the sharp marginal-moment
threshold at the final exponents and `ω = 1/20000`, the final actual charge-energy threshold, and
the endpoint-budget threshold `max (truncationEntropyThreshold q g (C_T + 1)) 2`
(`08-scanner.tex`, lines 400--533 and 839--911). -/
noncomputable def sourceSelectedSharpThreshold (q R : ℕ) (Ctr g C₁ C_T : ℝ) (multiplicity : ℕ)
    (P : ℝ) : ℕ :=
  max (targetSharpMomentThreshold q R Ctr g finalSharpScannerExponents
      (Exponents.scannerOmega : ℝ))
    (max (finalSharpScannerExponents.actualChargeEnergyThreshold Ctr C₁ C_T multiplicity P)
      (max (truncationEntropyThreshold q g (C_T + 1)) 2))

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
/-- Existence of one truncated target ground state, nonempty typical set `E`, and global
Schmidt--Bell label sequence `ell` with unit-bounded prevectors and asymptotic label-dimension
rate at the final rounded collar scales, extended by `P hm hM e Ωt E z hd Sent ell`.
Source: `08-scanner.tex`, lines 400--533 and 839--911. -/
abbrev HasSharpSourceWitness {Λ T : Finset (ℤ × ℤ)} {q R : ℕ} [NeZero q]
    (h : PlaneInteraction Λ q R) (J Δ C_T Ctarget CB : ℝ)
    (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
    (Ω : EuclideanSpace ℂ (↥Λ → Fin q))
    (P : 0 < S.m → 0 < S.M → ℝ → EuclideanSpace ℂ (↥Λ → Fin q) →
      ∀ (E : Finset (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q) (S.A.filter fun x ↦ x.val ∈ T))),
      ℝ → 0 < E.card → ℝ → ((k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) → Prop) : Prop :=
  ∃ (hm : 0 < S.m) (hM : 0 < S.M),
    let L := finalSharpScannerExponents.L S.n
    let X := S.A.filter fun x ↦ x.val ∈ T
    let β := fun _ : ↥Λ ↦ Fin q
    let B := CB * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)
    1 ≤ S.K ∧ 8 * S.K * S.m ≤ L ∧ 1 ≤ B ∧
    ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧ X ⊆ S.truncationSet L ∧
    HasTruncatedTargetWitness h J Δ Ctarget S Ω T L fun e Ωt E z ↦
      ∃ hd : 0 < E.card, letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
      let d := E.card
      let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ωt
      let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
        compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
      let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
        (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
      ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
        (∀ k : ℕ, 0 < k → let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
          globalReplicaCopiesEquiv β (Fin d) (Fin d) k); ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) ∧
        Asymptotics.IsLittleO atTop (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent)
          (fun k : ℕ ↦ (k : ℝ)) ∧
        P hm hM e Ωt E z hd Sent ell

open Classical in
/-- Existence of nonnegative logarithmic transport error `b`, vanishing energy remainder `rem`,
and Bell-overlap, sharp-lower, and rough-endpoint remainder constants, extended by `P`.
Source: `08-scanner.tex`, lines 400--533 and 839--911. -/
abbrev HasSharpReplicaRemainders (n m K d : ℕ) (a Sent : ℝ)
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)))
    (P : (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∃ (b rem : ℕ → ℝ) (Cb cU cL Cf cR Ci : ℝ),
    0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cL ∧ 0 ≤ Cf ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧
    (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧ (∀ k, 0 ≤ rem k) ∧
    Tendsto rem atTop (𝓝 0) ∧ Tendsto (Real.bellOverlapRemainder d cU K) atTop (𝓝 0) ∧
    Tendsto (sharpLowerRemainder a cL Cf ell Sent) atTop (𝓝 0) ∧
    Tendsto (roughEndpointRemainder d cR K (Ci + (2 * n * m : ℕ) * Cb)) atTop (𝓝 0) ∧
    P b rem Cb cU cL Cf cR Ci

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
  let β := fun _ : ↥Λ ↦ Fin q
  let d := E.card
  let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
  let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ωt
  let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
    compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
  let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
    (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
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
/-- Selected actual sharp comparison conclusion at the literal final scales, size threshold `N`,
target and status budget constants `Ctarget, CB`, transport constants `ct, Cent, eent`, and
energy-cap constants `C, Cl`. Source: `08-scanner.tex`, lines 400--533 and 839--911. -/
abbrev SourceSelectedSharpComparisonAt (q R : ℕ) [NeZero q]
    (J Δ C_T C₁ P Ctr Ctarget CB ct Cent eent C Cl : ℝ) (multiplicity N : ℕ) : Prop :=
  let F := finalSharpScannerExponents
  ForallSourceChargeScan q R J Δ C_T C₁ Ctr multiplicity N F (fun n m ↦ F.L n / (8 * m))
    fun Λ T _ h S Ω ↦
      ∀ Ce η : ℝ, (∀ j : ℕ, j ≤ F.L S.n →
        ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
          Ce * ((S.n : ℝ) * ((F.L S.n : ℕ) : ℝ) ^ η + S.n)) →
      2 * S.r₀ ≤ S.D → ∀ (_hDpos : 1 ≤ S.D) (_hDm : 4 * S.D ≤ S.m),
      let L := F.L S.n; let g := Δ / positiveNormalization 1 (Δ / 2) J
      let C₀ := 512 * Real.exp 1 * (2 / g)
      let B := CB * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)
      let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ η + S.n) + (S.n : ℝ) ^ (-247 : ℝ)
      HasSharpSourceWitness h J Δ C_T Ctarget CB S Ω fun hm hM e Ωt E z hd Sent ell ↦
        letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
        let d := E.card
        let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
        let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
        let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
          replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
        ∀ W : ℝ, 0 < W → W ≤ (S.n : ℝ) ^ (Exponents.scannerOmega : ℝ) →
          let a := W / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀; a * ℓ ≤ ct →
          let Brough := 2 * Real.log (d : ℝ) - Real.log z + W *
            (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q : ℝ)))
          let rate := Cent * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent
          HasSharpReplicaRemainders S.n S.m S.K d a Sent ell fun _ rem Cb cU cL Cf cR Ci ↦
            ∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 → ∀ᶠ k : ℕ in atTop,
              ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc p₀ p₁,
                let Q := S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p
                let defect := ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy
                  k p - e) / (g / 2)
                let cap := C * W ^ 2 * (S.n : ℝ) ^ (Exponents.scannerEll : ℝ) * (S.D : ℝ) ^ 2 *
                  (Real.log S.n) ^ Cl *
                    ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                      (1 - p) * (S.n : ℝ) ^ (-P) + p)
                Q / (S.K * S.n * S.D : ℝ) ≤
                  (2 * (S.C₁ + 1) / (W * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀))) *
                    (Brough + (2 * S.n * S.m : ℕ) * rate +
                      roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb) k) ∧
                0 ≤ defect ∧ defect ≤ (e + cap + rem k) / (g / 2) ∧
                ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                  SharpTerminalComparisonBound (T := T) S hm hM Ωt E ell C₀ B W cU cL Cf k s p
                    ((e + cap + rem k) / (g / 2)) τ

open Classical in
/-- The selected actual sharp comparison of
`exists_sourceTarget_selected_actualCharge_sharp_comparison` at
the named truncation constant `Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)`, which
depends only on `R, J, Δ, C_T`, and at any transport constants satisfying the finite-family
transport bound. Source: `08-scanner.tex`, lines 400--533 and 839--911. -/
theorem sourceTarget_selected_actualCharge_sharp_comparison_explicit
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ) {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ)
    {ct Cent eent Cen een : ℝ} (htransport : FiniteFamilyTransportBound ct Cent eent Cen een)
    {Ctr : ℝ} (hCtrEq : Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)) :
    SourceSelectedSharpComparisonAt q R J Δ C_T C₁ P Ctr (targetBudgetConstant q R Ctr)
      (statusMarginalBudgetConstant q R Ctr) ct Cent eent
      (actualChargeEnergyCoefficient q Ctr multiplicity Cen een)
      (transportLogExponent een (een + 1 / 8)) multiplicity
      (sourceSelectedSharpThreshold q R Ctr (Δ / positiveNormalization 1 (Δ / 2) J) C₁ C_T
        multiplicity P) := by
  classical
  have ht := truncated_target_sharp_moments_explicit hq R hJ hΔ hC_T hCtrEq
    finalSharpScannerExponents (Exponents.scannerOmega : ℝ) finalSharpScannerExponents_margin
  intro Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale hKScale
    hCeq hsize hdepth hrows hmult hclear Ce η hsource hrD hDpos hDm
  simp only [sourceSelectedSharpThreshold, max_le_iff] at hn; obtain ⟨hnT, hnC, hnE, hn2⟩ := hn
  have hCp : 0 < S.C₁ := hCeq.symm ▸ hC₁
  have hCm : 3 * (multiplicity : ℝ) ≤ S.C₁ := hCeq.symm ▸ hmultiplicity
  let hm : 0 < S.m := by omega
  let hM : 0 < S.M := chargeSlotCount_pos hCp (by omega) hDpos
  let L := ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
  let X := S.A.filter fun x ↦ x.val ∈ T; let β := fun _ : ↥Λ ↦ Fin q
  let g := Δ / positiveNormalization 1 (Δ / 2) J
  let w := (S.n : ℝ) ^ ((3 : ℝ) / 5); let C₀ := 512 * Real.exp 1 * (2 / g)
  let B := statusMarginalBudgetConstant q R Ctr * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)
  obtain ⟨hK, _, hKL, hB, hC₀, _, hcard, hX, _, e, Ωt, htrgs, he0, he, _, htrace, _, _, hBX,
      htail, hwindow, hmom, hsmall⟩ := ht Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor
    hnT hr hmScale hDScale hKScale hsize hdepth hrows hclear
  obtain ⟨_, _, hcoefficient⟩ :=
    finalSharpScannerExponents.actualCharge_energy_coefficients_of_threshold_le q
      (hCtrEq ▸ latticeTruncationRadiusConstant_pos R hΔ (by positivity)) hC₁ hC_T multiplicity P
      Cen een hnC Λ T hT R S rfl hmScale hKScale hDScale hr hCeq hsize hgraph hdepth hclear hrows
      hmult
  refine ⟨hm, hM, hK, hKL, hB, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail, ?_⟩
  let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
    (ManyBody.regionEntropy Ωt X) w
  let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
  have hd : 0 < E.card := Finset.card_pos.mpr hwindow.2.2.2.2.1; refine ⟨hwindow, hd, ?_⟩
  have : NeZero E.card := NeZero.of_pos hd
  let d := E.card
  let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ωt
  let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
    compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
  let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
    (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
  let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
  let σ := terminalPartition S (S.n * S.m)
  let near := fun j band ↦ receiving (σ j band) false
  let middleRegion := fun j band ↦ middle (σ j band)
  let gpre := fun j band ↦ ManyBody.regionEntropy Ωt (near j band) +
    ManyBody.regionEntropy Ωt (near j band ∪ middleRegion j band)ᶜ -
    ManyBody.regionEntropy Ωt (middleRegion j band)
  let gaps := (Finset.univ : Finset (terminalFamily S.K S.m S.M (S.n * S.m) ×
    Fin S.K)).image (fun j ↦ gpre j.1 j.2)
  let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
  have hρ : ManyBody.regionState Ωt X = Matrix.partialTraceRight (Matrix.vecMulVec ΩX (star ΩX)) :=
    ManyBody.regionState_eq_partialTraceRight_cutVector X Ωt
  have hzEq : Matrix.IsHermitian.spectralRestrictionMass
      (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E = z := by
    simp only [← hρ, z]
  obtain ⟨ell, hphysical, hmass, hdim⟩ := exists_global_schmidtBellPrevector
    (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) Ωt e htrgs.1
    (ManyBody.mulVec_eq_of_groundSpace_eq_span htrgs.2.2) X E (hzEq.symm ▸ hwindow.2.2.1)
  let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
    replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
  have hpre : ∀ k : ℕ, 0 < k → let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
      globalReplicaCopiesEquiv β (Fin d) (Fin d) k); ξ ≠ 0 ∧ ‖ξ‖ ≤ 1 :=
    fun k hk ↦ ⟨(hphysical k hk).1, (hphysical k hk).2.1⟩
  refine ⟨ell, hpre, hdim, ?_⟩; intro W hW hWle a ℓ hasmall Brough rate
  obtain ⟨ha, har, haone, _, _⟩ := hsmall W hW hWle
  have hWa : a * (S.K : ℝ) = W := div_mul_cancel₀ W (Nat.cast_ne_zero.mpr (by omega))
  obtain ⟨b, rem, Cb, hCb, hb0, hb, hrem0, hrem, hselect⟩ :=
    actualCharges_selection_energy_planeDomainGraph_of_finiteFamilyTransportBound htransport
      (d := d) h hh hhJ Ω S hT hgraph hdepth hanchor hΔ hΩ hn2 hrD hDpos hDm
      hKL hCp hCm hrows hmult hclear ha hasmall
  obtain ⟨cU, cL, Cf, hcU, hcL, hCf, hlimU, hlimL, hsharp⟩ :=
    eventually_actualCharge_suppliedPrevector_sharp_comparison hT S hdepth hm hM (by omega) h hh
      hhJ Ω Δ L hKL Ωt e (g / 2) htrgs.1 (htrgs.2.1.posSemidef_sub_smul_one
        (S.isHermitian_sum_truncatedEnergyTerm h hh hhJ Ω hΔ hΩ L) htrgs.1 htrgs.2.2)
      (half_pos (div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J))) a (C₀ * B) _ ha har haone
      (mul_nonneg hC₀.le (zero_le_one.trans hB)) E ell hmom (hzEq.symm ▸ hwindow.2.2.1) hpre
      hmass hdim
  obtain ⟨cR, Ci, hcR, hCi, _, hend⟩ :=
    source_actualScan_suppliedPrevector_endpoint_budget_of_threshold_le hq g (C_T + 1)
      (div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)) hT S (max_le hnE hn2) hgraph hdepth hm
      hM a ha (by omega) hDpos hDm L hKL hrows Ω Ωt hΩ htrgs.1 hcard htrace Ce η hsource E ell
      (hzEq.symm ▸ hwindow.2.2.1) (fun k hk ↦ (hpre k hk).2) hmass
  simp only [hzEq, hWa] at hsharp hend
  refine ⟨b, rem, Cb, cU, cL, Cf, cR, Ci, hCb, hcU, hcL, hCf, hcR, hCi, hb0, hb, hrem0, hrem,
    hlimU, hlimL, tendsto_roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb),
    fun p₀ p₁ hp₀ hp₀₁ hp₁ ↦ ?_⟩
  filter_upwards [hsharp, hend, eventually_gt_atTop 0] with k hsharpK hendK hk
  obtain ⟨hnonzero, hsym, heigen⟩ := augmented_prevector_properties_of_global q d k Ωt (ell k)
    (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (hphysical k hk).1 (hphysical k hk).2.2.1
  obtain ⟨s, p, hp, hQ, henergy⟩ := hselect pre k hk hsym hnonzero e heigen p₀ p₁ hp₀ hp₀₁ hp₁
  have hcap := S.actualCharge_defect_le_of_density_energy_bound_at_exponent (J := J) hm hM s.val
    h Ω L hΔ (Exponents.scannerEll : ℝ) W Cen een _ _ P (rem k) e hW.le pre k p henergy
    (hcoefficient (fun _ ↦ d) J h hh hhJ Ω Δ s.val (Nat.succ_le_of_lt s.isLt) W hW.le k pre
      hsym hnonzero p ⟨hp₀.trans_le hp.1, hp.2.trans_lt hp₁⟩)
  have hr : Cent * (k : ℝ) * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent = (k : ℝ) * rate := by
    dsimp only [rate]; ring
  simp only [a, ℓ] at hr
  have hdensity := selected_density_of_rough_endpoint (rate := rate) hk (show 0 < S.n by omega) hm
    (show 0 < S.D by omega) (show 0 < S.K by omega) ha hCp (sub_pos.mpr hp₀₁) hWa cR Ci Cb
    hendK.2 (hb k) (by simpa only [hr] using hQ)
  exact ⟨s, p, hp, hdensity, (hsharpK s p).2.1, hcap, fun τ hτ hτhalf ↦
    sharp_comparison_massLoss_step hτ (le_max_left (0 : ℝ) (2 * Sent + gmax)) hcap
      ((hsharpK s p).2.2 τ hτ hτhalf)⟩


open Classical in
/-- A single truncated target window and a single physical label sequence
produce an actual selected charge comparison at the literal final scales.
The source, transport and coefficient constants and the size threshold
precede the physical system; the state, spectral set and labels precede the
total weight. Replica-remainder constants are chosen after the fixed physical
data and weight, before the interval, replica count and selected point.
Both sharp remainders are uniform in that selected point.

The original-state prefix entropy input is transferred to this same state
and bounds the actual endpoint logarithms. The selector's density bound
retains its vanishing remainder. Transport smallness and geometric inequalities
remain explicit. Source: `08-scanner.tex`, lines 400--533 and 839--911. -/
theorem exists_sourceTarget_selected_actualCharge_sharp_comparison
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ) :
    ∃ Ctr Ctarget CB ct Cent eent _Cen _een C Cl : ℝ,
      0 < Ctr ∧ 0 < Ctarget ∧ 0 < CB ∧ 0 < ct ∧ 1 ≤ C ∧ 0 ≤ Cl ∧
      ∃ N : ℕ, 2 ≤ N ∧
        SourceSelectedSharpComparisonAt q R J Δ C_T C₁ P Ctr Ctarget CB ct Cent eent C Cl
          multiplicity N := by
  obtain ⟨ct, Cent, eent, Cen, een, hct, htransport⟩ := exists_finiteFamilyTransportBound
  let Ctr := latticeTruncationRadiusConstant R J Δ (C_T + 1)
  have hCtr : 0 < Ctr := latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  have hall := sourceTarget_selected_actualCharge_sharp_comparison_explicit hq R hJ hΔ hC_T
    hC₁ multiplicity hmultiplicity P htransport (Ctr := Ctr) rfl
  have hcoeff := transport_coefficients_log_bound (NeZero.pos q) hCtr.le
    (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen|) een
    (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen|) (een + 1 / 8)
  exact ⟨Ctr, _, _, ct, Cent, eent, Cen, een, _, _, hCtr, one_pos.trans_le (le_max_left _ _),
    statusMarginalBudgetConstant_pos q R hCtr.le, hct,
    one_le_mul_of_one_le_of_one_le (by norm_num) hcoeff.1, hcoeff.2.1, _,
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)), hall⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan
