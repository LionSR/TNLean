/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.SourceSelectedSharpEnergy
import TNLean.PEPS.AreaLaw.CollarEntropy.CollarInformation.ActualCollarInformation
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.SourceActualTerminalEntropy
import TNLean.PEPS.AreaLaw.Collar.Scales.SharpInformationScalar
import TNLean.PEPS.AreaLaw.Collar.Scales.FinalSharpErrorPower
import TNLean.PEPS.AreaLaw.Scanner.Rounds.FinalSharpTransportSmallness
import QICLean.ManyBody.Hamiltonian.GroundSpace
import TNLean.PEPS.AreaLaw.CollarEntropy.CollarInformation.CollarInformation
import TNLean.PEPS.AreaLaw.Collar.Scales.Exponents
import QICLean.ManyBody.Entropy.Template.TwoFamilies

/-!
# Conditional final-scale information for the concrete physical source

The same-source information theorem is composed with the uniform numerical
error absorption. The target dimension and truncated target entropy are
derived from the actual compact-volume and trace bounds. Literal rounded
scales put the final weight in the transport interval automatically.

The target and positive-prefix source entropy bounds, scanner construction,
layer bounds, scale separation, anchor multiplicity and geometric clearance
remain explicit antecedents. This theorem does not construct a scanner or
safe-box entropy input and does not claim Proposition 9.6 or the full area law.
See `docs/paper-gaps/arealaw2d_safe_box_collar_scope.tex`.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 353--357, 399--533 and 839--941, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Scan.log_exp_configuration_card_le_of_card`: the physical dimension in the
  collar information continuity cost.
-/

open ManyBody (abs_log_card_and_selectedSchmidtEntropy_sub_le designatedSupport
  latticeTruncationRadiusConstant latticeTruncationRadiusConstant_pos regionEntropy_nonneg)

section PhysicalInformationDimension

/-!
## The physical dimension in the collar information continuity cost

Only the target region contributes to the logarithmic dimension. Its actual
site cardinality controls that dimension with the fixed local factor log q.
No far-region cardinality or independent dimension certificate is used.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 936--941, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan

open Classical in
/-- The actual target cardinality supplies the logarithmic dimension needed
by the original-state continuity term. The finite local dimension is fixed
before the system size and region. -/
theorem log_exp_configuration_card_le_of_card
    {Λ : Finset (ℤ × ℤ)} {q n : ℕ} (hq : 1 ≤ q)
    (X : Finset ↥Λ) {Cvol : ℝ}
    (hcard : (X.card : ℝ) ≤ Cvol * (n : ℝ) ^ 2) :
    Real.log (Real.exp 1 *
      Fintype.card (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q) X)) ≤
        1 + (Cvol * Real.log q) * (n : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hdimpos : (0 : ℝ) <
      Fintype.card (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q) X) := by
    simp only [ManyBody.RegionConfig, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Nat.cast_pow]
    positivity
  rw [Real.log_mul (Real.exp_pos 1).ne' hdimpos.ne', Real.log_exp]
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hbound := _root_.add_le_add (le_refl (1 : ℝ))
    (mul_le_mul_of_nonneg_right hcard hlogq)
  simpa only [ManyBody.RegionConfig, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Nat.cast_pow, Real.log_pow, mul_right_comm] using hbound

end TNLean.PEPS.AreaLaw.Scan

end

end PhysicalInformationDimension

section SourceFinalInformation

open scoped Matrix.Norms.L2Operator

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter

open ManyBody (IsGapped groundSpace PlaneInteraction ambientDepth supDist)
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

open ManyBody (AdmissibleSupport ambientDilation planeDomainGraph)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open SpectralFilter ActualTerminals

open Classical in
private theorem actual_mutualInformation_le_of_selected_sharp_points
    {Λ T : Finset (ℤ × ℤ)} {q R : ℕ} [NeZero q] (hq : 1 ≤ q)
    [LinearOrder (AdmissibleSupport Λ R)] (hT : T.Nonempty)
    {C_T Ce g W τ C₀ B : ℝ} (hg : 0 < g) (hCe : 0 ≤ Ce) (hW : 1 ≤ W) (hτ : 0 < τ)
    (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
    (hgraph : S.graph = planeDomainGraph Λ)
    (hdepth : S.depth = (fun x ↦ ambientDepth T hT x.val))
    (hnpos : 0 < S.n) (hm : 0 < S.m) (hM : 0 < S.M) (hK : 1 ≤ S.K)
    (hrD : S.r₀ ≤ S.D) (hDpos : 1 ≤ S.D) (hDm : 4 * S.D ≤ S.m)
    (hKL : 8 * S.K * S.m ≤ ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊)
    (hrows : ∀ r : ℕ, 1 ≤ r →
      r ≤ ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ →
      (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n)
    (hnT : truncationEntropyThreshold q g (C_T + 1) ≤ S.n)
    (Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (hΩ : ‖Ω‖ = 1) (hΩt : ‖Ωt‖ = 1)
    (hcard : ((S.truncationSet ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊).card : ℝ) ≤
      (C_T + 1) * (S.n : ℝ) ^ 2)
    (htrace : Matrix.traceDistance
      (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
      (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ≤
        Real.sqrt (2 * min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4) / g))
    (hprefix : ∀ j : ℕ, j ≤ ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ →
      ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
        Ce * ((S.n : ℝ) *
          ((⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊ : ℕ) : ℝ) ^
            (Exponents.boxError : ℝ) + S.n))
    (rem : ℕ → ℝ) (cU cL Cf : ℝ)
    (hrem0 : ∀ k, 0 ≤ rem k) (hrem : Tendsto rem atTop (𝓝 0))
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) :
    let L := ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
    let X := S.A.filter fun x ↦ x.val ∈ T
    let β := fun _ : ↥Λ ↦ Fin q
    let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
    let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ (Exponents.boxError : ℝ) + S.n) +
      (S.n : ℝ) ^ (-247 : ℝ)
    let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
      (ManyBody.regionEntropy Ωt X) w
    let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
    ∀ hd : 0 < E.card,
    letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
    let d := E.card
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
    let Gpre := fun s p ↦ (∑ band, ∑ j, (tree s p).weight j * gpre j band) / (S.K : ℝ)
    let Gpost := fun s p ↦ (∑ band, ∑ j, (tree s p).weight j * gpost j band) / (S.K : ℝ)
    let a := W / (S.K : ℝ)
    let St := ManyBody.regionEntropy Ωt X
    let c := w - Real.log z
    let Bpre := 2 * St + 2 * Bsh + 6 * (S.n : ℝ) * (S.D : ℝ) * Real.log q
    let continuity := 16 * Real.sqrt (Matrix.traceDistance
      (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
      (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp))) *
        Real.log (Real.exp 1 * Fintype.card (ManyBody.RegionConfig β X))
    0 < z →
    (∀ i ∈ E,
      Real.exp (-ManyBody.regionEntropy Ωt X - w) ≤
        (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ∧
      (ManyBody.regionState_isHermitian X Ωt).eigenvalues i ≤
        Real.exp (-ManyBody.regionEntropy Ωt X + w)) →
    Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) →
    Tendsto (sharpLowerRemainder a cL Cf ell Sent) atTop (𝓝 0) →
    (∀ᶠ k : ℕ in atTop,
      ∃ s : Fin (S.n * S.m), ∃ p : ℝ,
        2 * Sent + Gpre s p - Gpost s p ≤
          2 * (2 * Real.log (d : ℝ) - Real.log z) / W +
            τ * Gpre s p + 2 * τ * Real.log (d : ℝ) +
            (3 + 1 / a) * Real.binEntropy τ + 37 * (C₀ * B) * a -
            Real.log z / a +
              ((S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2)) / τ *
              max 0 (2 * Sent + gmax) +
            2 * Real.bellOverlapRemainder d cU S.K k / W +
              sharpLowerRemainder a cL Cf ell Sent k) →
    2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
      sharpInformationBound St c Bpre (Real.log z) W τ
        ((S.n : ℝ) ^ (-(1 / 2000 : ℝ)))
        ((3 + 1 / a) * Real.binEntropy τ + 37 * (C₀ * B) * a - Real.log z / a)
        continuity := by
  classical
  intro L X β w Bsh E z hd d ΩX ψ Sent σ near middleRegion gpre gpost gaps gmax tree Gpre Gpost
    a St c Bpre continuity hzPos hEeigs hlimU hlimL hpoints
  have hKpos : 0 < S.K := by omega
  have hSt : 0 ≤ St := regionEntropy_nonneg hΩt X
  have hselected := abs_log_card_and_selectedSchmidtEntropy_sub_le Ωt hΩt X E w hzPos hEeigs
  change |Real.log (d : ℝ) - St| ≤ c ∧ |Sent - St| ≤ c at hselected
  have hc : 0 ≤ c := (abs_nonneg _).trans hselected.1
  have hlogd : Real.log (d : ℝ) ≤ St + c := by linarith only [(abs_le.mp hselected.1).2]
  have hSent : Sent ≤ St + c := by linarith only [(abs_le.mp hselected.2).2]
  have hpreBounds := source_actualTerminal_preEntropy_bounds_of_truncationEntropyThreshold_le q hq g
    (C_T + 1) hg hnT (AdmissibleSupport Λ R) Λ T hT S rfl hgraph hdepth hnpos hKpos hrD
    hDpos hDm L hKL hrows Ω Ωt hΩ hΩt hcard htrace Ce (Exponents.boxError : ℝ) hprefix
  change 0 ≤ gmax ∧ gmax ≤ max 0 Bpre ∧
    ∀ tree : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m)),
      0 ≤ (∑ band, ∑ j, tree.weight j * gpre j band) / (S.K : ℝ) ∧
        (∑ band, ∑ j, tree.weight j * gpre j band) / (S.K : ℝ) ≤ Bpre at hpreBounds
  have hBsh : 0 ≤ Bsh := by dsimp only [Bsh]; positivity
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hBpre : 0 ≤ Bpre := by dsimp only [Bpre]; positivity
  have hgmax : gmax ≤ Bpre := by simpa only [max_eq_right hBpre] using hpreBounds.2.1
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  apply information_le_of_eventually_sharpInformationBound (g := g) hrem hlimU hlimL
  filter_upwards [hpoints] with k hk
  obtain ⟨s, p, hsharpτ⟩ := hk
  have hMI := (actualCharge_two_mutualInformation_le_selectedSharpExpression hT S hdepth
    hm hM hKpos L hKL Ωt hΩt E w hzPos hEeigs s p).2 Ω hΩ
  have hGpre : Gpre s p ≤ Bpre := (hpreBounds.2.2 (tree s p)).2
  have hδ : 0 ≤ (S.n : ℝ) ^ (-(1 / 2000 : ℝ)) + rem k / (g / 2) :=
    add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg S.n) _)
      (div_nonneg (hrem0 k) (le_of_lt (div_pos hg (by norm_num))))
  apply two_information_le_sharpInformationBound
    hWpos hτ hδ hSt hc hBpre hlogd hSent hGpre hgmax
  · simpa only [add_assoc, sub_eq_add_neg] using hsharpτ
  · exact hMI

open Classical in
/-- The actual physical collar information bound of
`exists_sourceTarget_actual_mutualInformation_bound` at the named truncation
constant `Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)`, which depends only on
`R, J, Δ, C_T`, and at any transport constants satisfying the finite-family transport bound.
Source: `08-scanner.tex`, lines 868--911 and 936--941. -/
theorem sourceTarget_actual_mutualInformation_bound_explicit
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
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ (Exponents.boxError : ℝ) + S.n) +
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
            let _dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
            let _energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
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
            let _gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
            let tree := fun (s : Fin (S.n * S.m)) (p : ℝ) ↦
              ((S.actualChargeData hm hM s.val).tree
                (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
                (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
            let _Gpre := fun s p ↦
              (∑ band, ∑ j, (tree s p).weight j * gpre j band) / (S.K : ℝ)
            let _Gpost := fun s p ↦
              (∑ band, ∑ j, (tree s p).weight j * gpost j band) / (S.K : ℝ)
            let St := ManyBody.regionEntropy Ωt X
            let c := w - Real.log z
            let Bpre := 2 * St + 2 * Bsh +
              6 * (S.n : ℝ) * (S.D : ℝ) * Real.log q
            let continuity := 16 * Real.sqrt (Matrix.traceDistance
              (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
              (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp))) *
                Real.log (Real.exp 1 * Fintype.card (ManyBody.RegionConfig β X))
            ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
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
                ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                  2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
                    sharpInformationBound St c Bpre (Real.log z) W τ
                      ((S.n : ℝ) ^ (-(1 / 2000 : ℝ)))
                      ((3 + 1 / a) * Real.binEntropy τ + 37 * (C₀ * B) * a -
                        Real.log z / a) continuity := by
  classical
  intro Ce hCe Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale
    hKScale hCeq hsize hdepth hrows hmult hclear htargetEntropy hprefix hrD hDpos hDm
  have hnT := hn
  simp only [sourceSelectedSharpEnergyThreshold, max_le_iff] at hnT
  have hnpos : 0 < S.n := lt_of_lt_of_le two_pos
    ((two_le_sourceSelectedSharpEnergyThreshold _ _ _ _ _ _ _ _ _ _ _ _ _).trans hn)
  obtain ⟨hm, hM, hK, hKL, hB, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail,
    hwindow, hd, ell, hpre, hdim, hweights⟩ :=
    sourceTarget_selected_actualCharge_sharp_energy_explicit hq R hJ hΔ hC_T hC₁ multiplicity
      hmultiplicity P hP htransport hCtrEq Ce hCe Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph
      hanchor hn hr hmScale hDScale hKScale hCeq hsize hdepth hrows hmult hclear htargetEntropy
      hprefix hrD hDpos hDm
  refine ⟨hm, hM, hK, hKL, hB, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail,
    hwindow, hd, ell, hpre, hdim, fun W hW hWupper hasmall τ hτ hτhalf ↦ ?_⟩
  obtain ⟨b, rem, Cb, cU, cL, Cf, cR, Ci, _, _, _, _, _, _, _, _, hrem0, hrem, hlimU, hlimL,
    _, hpoints⟩ := hweights W hW hWupper hasmall
  refine actual_mutualInformation_le_of_selected_sharp_points hq hT
    (div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)) hCe hW hτ S hgraph hdepth hnpos
    hm hM hK (by omega) hDpos hDm hKL hrows hnT.2.2.2.1 Ω Ωt hΩ htrgs.1 hcard htrace hprefix rem
    cU cL Cf hrem0 hrem ell hd hwindow.2.2.1 (fun i hi ↦ (hwindow.2.2.2.2.2 i hi).2) hlimU hlimL ?_
  filter_upwards [hpoints] with k hk
  obtain ⟨s, p, _, _, _, _, _, _, hsharp⟩ := hk
  exact ⟨s, p, hsharp τ hτ hτhalf⟩


open Classical in
/-- The actual physical collar information obeys the scalar sharp bound
using one source witness and label sequence. Fixed physical constants
precede the source entropy coefficient, which precedes the size threshold.
The label sequence precedes the weight; the replica limit is taken only
after fixing that weight and the positive smoothing parameter. The original
source geometry and entropy inputs remain explicit.
Source: `08-scanner.tex`, lines 868--911 and 936--941. -/
theorem exists_sourceTarget_actual_mutualInformation_bound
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
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ (Exponents.boxError : ℝ) + S.n) +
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
            let _dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
            let _energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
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
            let _gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
            let tree := fun (s : Fin (S.n * S.m)) (p : ℝ) ↦
              ((S.actualChargeData hm hM s.val).tree
                (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
                (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
            let _Gpre := fun s p ↦
              (∑ band, ∑ j, (tree s p).weight j * gpre j band) / (S.K : ℝ)
            let _Gpost := fun s p ↦
              (∑ band, ∑ j, (tree s p).weight j * gpost j band) / (S.K : ℝ)
            let St := ManyBody.regionEntropy Ωt X
            let c := w - Real.log z
            let Bpre := 2 * St + 2 * Bsh +
              6 * (S.n : ℝ) * (S.D : ℝ) * Real.log q
            let continuity := 16 * Real.sqrt (Matrix.traceDistance
              (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
              (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp))) *
                Real.log (Real.exp 1 * Fintype.card (ManyBody.RegionConfig β X))
            ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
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
                ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                  2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
                    sharpInformationBound St c Bpre (Real.log z) W τ
                      ((S.n : ℝ) ^ (-(1 / 2000 : ℝ)))
                      ((3 + 1 / a) * Real.binEntropy τ + 37 * (C₀ * B) * a -
                        Real.log z / a) continuity := by
  obtain ⟨ct, Cent, eent, Cen, een, hct, htransport⟩ := exists_finiteFamilyTransportBound
  let Ctr := latticeTruncationRadiusConstant R J Δ (C_T + 1)
  have hCtr : 0 < Ctr := latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  have hall := sourceTarget_actual_mutualInformation_bound_explicit hq R hJ hΔ hC_T hC₁
    multiplicity hmultiplicity P hP htransport (Ctr := Ctr) rfl
  have hcoeff := transport_coefficients_log_bound (NeZero.pos q) hCtr.le
    (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen|) een
    (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen|) (een + 1 / 8)
  exact ⟨Ctr, _, _, ct, Cent, eent, Cen, een,
    actualChargeEnergyCoefficient q Ctr multiplicity Cen een, _, hCtr,
    one_pos.trans_le (le_max_left _ _), statusMarginalBudgetConstant_pos q R hCtr.le, hct,
    one_le_mul_of_one_le_of_one_le (by norm_num) hcoeff.1, hcoeff.2.1,
    fun Ce hCe => ⟨_, two_le_sourceSelectedSharpEnergyThreshold _ _ _ _ _ _ _ _ _ _ _ _ _,
      hall Ce hCe⟩⟩


/-- The explicit threshold of the final-scale source information: the paper-rate selected
energy threshold, the final source-error threshold at `C₀ = 512 e (2 / g)` and the status
budget coefficient, and the final transport-smallness threshold (`08-scanner.tex`,
lines 868--941). -/
noncomputable def sourceFinalInformationThreshold (q R : ℕ) (g C_T C₁ : ℝ) (multiplicity : ℕ)
    (P Ce Ctr ct Cent eent Cen een : ℝ) : ℕ :=
  max (sourceSelectedSharpEnergyThreshold q R g C_T C₁ multiplicity P Ce Ctr Cent eent Cen een)
    (max (finalSharpErrorThreshold (512 * Real.exp 1 * (2 / g))
        (statusMarginalBudgetConstant q R Ctr))
      (finalSharpTransportThreshold q Ctr ct))

/-- The final-scale source information threshold is at least two. -/
theorem two_le_sourceFinalInformationThreshold (q R : ℕ) (g C_T C₁ : ℝ) (multiplicity : ℕ)
    (P Ce Ctr ct Cent eent Cen een : ℝ) :
    2 ≤ sourceFinalInformationThreshold q R g C_T C₁ multiplicity P Ce Ctr ct Cent eent Cen een :=
  (two_le_sourceSelectedSharpEnergyThreshold _ _ _ _ _ _ _ _ _ _ _ _ _).trans (le_max_left _ _)

/-- The explicit coefficient of the final-scale source information: the final source-error
coefficient `finalSharpErrorConstant Ce √(2 / g) ((C_T + 1) log q) (log q)`
(`08-scanner.tex`, lines 839--941). -/
noncomputable def sourceFinalInformationConstant (q : ℕ) (g C_T Ce : ℝ) : ℝ :=
  finalSharpErrorConstant Ce (Real.sqrt (2 / g)) ((C_T + 1) * Real.log q) (Real.log q)

/-- The final-scale source information coefficient is positive. -/
theorem sourceFinalInformationConstant_pos {q : ℕ} (hq : 1 ≤ q) (g : ℝ) {C_T Ce : ℝ}
    (hC_T : 0 ≤ C_T) (hCe : 0 ≤ Ce) : 0 < sourceFinalInformationConstant q g C_T Ce := by
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  exact finalSharpErrorConstant_pos hCe (mul_nonneg (by linarith) hlq) hlq

open Classical in
/-- The final-scale collar information bound of
`exists_sourceTarget_finalScale_mutualInformation` at the named truncation
constant `Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)`, which depends only on
`R, J, Δ, C_T`, and at any transport constants with `0 < ct` satisfying the finite-family
transport bound. Source: `08-scanner.tex`, lines 868--941. -/
theorem sourceTarget_finalScale_mutualInformation_explicit
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ)
    (hP : (Exponents.scannerNu : ℝ) ≤ P)
    {ct Cent eent Cen een : ℝ} (hct : 0 < ct)
    (htransport : FiniteFamilyTransportBound ct Cent eent Cen een)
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
          sourceFinalInformationThreshold q R (Δ / positiveNormalization 1 (Δ / 2) J) C_T C₁
            multiplicity P Ce Ctr ct Cent eent Cen een ≤ S.n →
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
          let L := ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
          let X := S.A.filter fun x ↦ x.val ∈ T
          2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
              sourceFinalInformationConstant q (Δ / positiveNormalization 1 (Δ / 2) J) C_T Ce *
                (S.n : ℝ) ^ (62497 / 62500 : ℝ) ∧
            2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
              sourceFinalInformationConstant q (Δ / positiveNormalization 1 (Δ / 2) J) C_T Ce *
                (S.n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by
  classical
  have hsource := sourceTarget_actual_mutualInformation_bound_explicit hq R hJ hΔ hC_T
    hC₁ multiplicity hmultiplicity P hP htransport hCtrEq
  have hCtr : 0 < Ctr := by
    rw [hCtrEq]; exact latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  let CB := statusMarginalBudgetConstant q R Ctr
  have hCB : 0 < CB := statusMarginalBudgetConstant_pos q R hCtr.le
  let g := Δ / positiveNormalization 1 (Δ / 2) J
  let C₀ := 512 * Real.exp 1 * (2 / g)
  have hg : 0 < g := div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hCvol : 0 ≤ C_T + 1 := by linarith
  have htarget := fun n (hn : truncationEntropyThreshold q g (C_T + 1) ≤ n) =>
    abs_regionEntropy_sub_le_of_truncationEntropyThreshold_le q hq g (C_T + 1) hg hn
  have hsmall := fun n (hn : finalSharpTransportThreshold q Ctr ct ≤ n) =>
    finalSharp_transport_smallness_of_threshold_le hq hCtr.le hct hn
  intro Ce hCe
  have herror := fun n (hn : finalSharpErrorThreshold C₀ CB ≤ n) =>
    finalSharp_source_error_le_of_finalSharpErrorThreshold_le q hq Ce C₀ CB g (C_T + 1) hCe hC₀
      hCB.le hg hCvol hn
  intro Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale hKScale
    hCeq hsize hdepth hrows hmult hclear htargetEntropy hprefix hrD hDpos hDm L X
  let β := fun _ : ↥Λ ↦ Fin q
  simp only [sourceFinalInformationThreshold, max_le_iff] at hn
  obtain ⟨hnS, hnE, hnSmall⟩ := hn
  have hnT := hnS
  simp only [sourceSelectedSharpEnergyThreshold, max_le_iff] at hnT
  replace hnT := hnT.2.2.2.1
  have hn2 : 2 ≤ S.n :=
    (two_le_sourceSelectedSharpEnergyThreshold _ _ _ _ _ _ _ _ _ _ _ _ _).trans hnS
  have hn1 : (1 : ℝ) ≤ S.n := by exact_mod_cast (show 1 ≤ S.n by omega)
  let W := (S.n : ℝ) ^ (Exponents.scannerOmega : ℝ)
  let a := W / (S.K : ℝ)
  let τ := (S.n : ℝ) ^ (-(1 / 4000 : ℝ))
  let B := CB * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)
  let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ (Exponents.boxError : ℝ) + S.n) +
    (S.n : ℝ) ^ (-247 : ℝ)
  obtain ⟨hm, hM, hdata⟩ := hsource Ce hCe Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hnS
    hr hmScale hDScale hKScale hCeq hsize hdepth hrows hmult hclear
    htargetEntropy hprefix hrD hDpos hDm
  obtain ⟨hK, hKL, hB, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail, hwdata⟩ :=
    hdata
  let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
  let E := Entropy.typicalSet (ManyBody.regionState_isHermitian X Ωt).eigenvalues
    (ManyBody.regionEntropy Ωt X) w
  let z := (ManyBody.regionState_isHermitian X Ωt).spectralRestrictionMass E
  obtain ⟨hwindow, hd, hpdata⟩ := hwdata
  let : NeZero E.card := NeZero.of_pos hd
  let St := ManyBody.regionEntropy Ωt X
  let c := w - Real.log z
  let Bpre := 2 * St + 2 * Bsh + 6 * (S.n : ℝ) * (S.D : ℝ) * Real.log q
  let t := Matrix.traceDistance (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
    (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp))
  let dlog := Real.log (Real.exp 1 * Fintype.card (ManyBody.RegionConfig β X))
  let continuity := 16 * Real.sqrt t * dlog
  obtain ⟨ell, hpre, hdim, hinfo⟩ := hpdata
  have hΩt : ‖Ωt‖ = 1 := htrgs.1
  have hXcard : (X.card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 :=
    (Nat.cast_le.mpr (Finset.card_le_card hX)).trans hcard
  have htargetCont := htarget S.n hnT Λ Ω Ωt hΩ hΩt X hXcard htrace
  have hSt : St ≤ Ce * (S.n : ℝ) ^ (1 + (Exponents.boxError : ℝ)) +
      (S.n : ℝ) ^ (-247 : ℝ) := by
    have h := le_abs_self (ManyBody.regionEntropy Ωt X - ManyBody.regionEntropy Ω X)
    dsimp only [St]
    linarith
  have hdlog : dlog ≤ 1 + ((C_T + 1) * Real.log q) * (S.n : ℝ) ^ 2 :=
    log_exp_configuration_card_le_of_card hq X hXcard
  have herrorN := herror S.n hnE
  simp only [← hmScale, ← hKScale] at herrorN
  obtain ⟨_, ha, hτ, hτhalf, hbound⟩ := herrorN
  have hsmallN := (hsmall S.n hnSmall).2.2
  simp only [← hmScale, ← hKScale, roundedLogRadius, ← hr] at hsmallN
  have hW : 1 ≤ W := Real.one_le_rpow hn1 (by norm_num [Exponents.scannerOmega])
  have hMI := hinfo W hW le_rfl hsmallN τ hτ hτhalf
  change 2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
    sharpInformationBound St c Bpre (Real.log z) W τ
      ((S.n : ℝ) ^ (-(1 / 2000 : ℝ)))
      ((3 + 1 / a) * Real.binEntropy τ + 37 * (C₀ * B) * a - Real.log z / a)
      continuity at hMI
  have herrorEq : finalSharpError S.n a C₀ B St Bsh z (Real.log q) t dlog =
      sharpInformationBound St c Bpre (Real.log z) W τ
        ((S.n : ℝ) ^ (-(1 / 2000 : ℝ)))
        ((3 + 1 / a) * Real.binEntropy τ + 37 * (C₀ * B) * a - Real.log z / a)
        continuity := by
    dsimp only [finalSharpError, sharpInformationBound, W, τ, c, Bpre, continuity, w]
    rw [hDScale]
    ring
  rw [← herrorEq] at hMI
  have hbudget : B ≤ CB * ((S.n : ℝ) *
      (Nat.ceil ((S.n : ℝ) ^ (Exponents.scannerKappa : ℝ)) : ℝ) *
        Real.log (S.n : ℝ) ^ 12) := by simp only [B, hDScale, le_refl]
  have hscalar := hbound B St Bsh z t dlog hwindow.2.2.1 hwindow.2.2.2.1
    hwindow.2.1 hSt le_rfl hbudget htrace hdlog
  exact ⟨hMI.trans hscalar.1, hMI.trans hscalar.2⟩


open Classical in
/-- At the literal final scales, the same physical source has conditional
original-state collar information bounded by the exact maximal error power
and the paper's weaker sublinear power. The radius constant precedes the
source entropy coefficient; the information coefficient and size threshold
precede every physical instance. All original source geometry and entropy
hypotheses remain explicit. The fixed-instance replica limit is already
proved by the same-source information theorem and is not interchanged with
the size estimate. Source: `08-scanner.tex`, lines 868--941. -/
theorem exists_sourceTarget_finalScale_mutualInformation
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ)
    (hP : (Exponents.scannerNu : ℝ) ≤ P) :
    ∃ Ctr : ℝ, 0 < Ctr ∧
      ∀ Ce : ℝ, 0 ≤ Ce → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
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
          let L := ⌊(S.n : ℝ) ^ (1 - (Exponents.scannerEll : ℝ))⌋₊
          let X := S.A.filter fun x ↦ x.val ∈ T
          2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
              C * (S.n : ℝ) ^ (62497 / 62500 : ℝ) ∧
            2 * ManyBody.regionMutualInformation Ω X (S.truncationSet L)ᶜ ≤
              C * (S.n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by
  obtain ⟨ct, Cent, eent, Cen, een, hct, htransport⟩ := exists_finiteFamilyTransportBound
  let Ctr := latticeTruncationRadiusConstant R J Δ (C_T + 1)
  have hCtr : 0 < Ctr := latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  have hall := sourceTarget_finalScale_mutualInformation_explicit hq R hJ hΔ hC_T hC₁
    multiplicity hmultiplicity P hP hct htransport (Ctr := Ctr) rfl
  exact ⟨Ctr, hCtr, fun Ce hCe => ⟨_, sourceFinalInformationConstant_pos hq _ hC_T hCe, _,
    two_le_sourceFinalInformationThreshold _ _ _ _ _ _ _ _ _ _ _ _ _ _, hall Ce hCe⟩⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end

end SourceFinalInformation
