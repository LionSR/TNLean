/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualEndpointRoughBudget
public import TNLean.PEPS.AreaLaw.Collar.Scales.Budgets
public import QICLean.Analysis.TraceNorm.TraceDistance
import TNLean.PEPS.AreaLaw.Scanner.Statuses.TargetTypicalWindow

/-!
# The selected density from the actual endpoint budget

The actual endpoint estimate and the accepted logarithmic transport error
give the full normalized numerator of charge selection. The normalization
then cancels the original replica count and physical density factors exactly.
These scalar consequences preserve the selected point and do not replace an
endpoint estimate by a new physical assumption.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`08-scanner.tex`, lines 457–490, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

section SourceEndpointRoughBudget

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

open ManyBody (ambientDilation planeDomainGraph ambientDepth)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open Classical in
/-- The original-state entropy hypothesis and the same quantitative target truncation supply
the endpoint budget at every `S.n` from the explicit threshold
`max (truncationEntropyThreshold q g Cvol) 2` on. The prefix bound on the truncated state is
derived, not assumed. All replica remainders and the `n^(-247)` continuity cost remain
explicit. Source: `08-scanner.tex`, lines 353–357, 399–404 and 457–490. -/
theorem source_actualScan_suppliedPrevector_endpoint_budget_of_threshold_le
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (g Cvol : ℝ) (hg : 0 < g) :
    ∀ {I : Type} [Fintype I] [LinearOrder I]
        {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
        (S : CollarScan ↥Λ I), max (truncationEntropyThreshold q g Cvol) 2 ≤ S.n →
        ∀ (_hgraph : S.graph = planeDomainGraph Λ)
          (_hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
          (hm : 0 < S.m) (hM : 0 < S.M)
          (a : ℝ) (_ha : 0 < a) (_hr : S.r₀ ≤ S.D)
          (_hDpos : 1 ≤ S.D) (_hD : 4 * S.D ≤ S.m)
          (L : ℕ) (_hL : 8 * S.K * S.m ≤ L)
          (_hrows : ∀ j : ℕ, 1 ≤ j → j ≤ L →
            (ambientDilation T j \ ambientDilation T (j - 1)).card ≤ S.n)
          (Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → ‖Ωt‖ = 1 →
          ((S.truncationSet L).card : ℝ) ≤ Cvol * (S.n : ℝ) ^ 2 →
          Matrix.traceDistance (Matrix.vecMulVec Ωt (star Ωt))
              (Matrix.vecMulVec Ω (star Ω)) ≤
            Real.sqrt (2 * min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4) / g) →
          ∀ Ce e : ℝ,
            (∀ j : ℕ, j ≤ L →
              ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
                Ce * ((S.n : ℝ) * (L : ℝ) ^ e + S.n)) →
          ∀ (E : Finset (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q)
            (S.A.filter fun x ↦ x.val ∈ T)))
            (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))),
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ e + S.n) +
            (S.n : ℝ) ^ (-247 : ℝ)
          let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q
          let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            (ManyBody.cutEquiv β X) Ωt
          let z := Matrix.IsHermitian.spectralRestrictionMass
            (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E
          0 < z →
          let d := E.card
          let n := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
          let pre : (k : ℕ) → Config k (fun v ↦ Fin (n v)) → ℂ := fun k ↦
            replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
          let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x ↦
            compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
          (∀ k : ℕ, 0 < k →
            ‖WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
              globalReplicaCopiesEquiv β (Fin d) (Fin d) k)‖ ≤ 1) →
          (∀ᶠ k : ℕ in atTop,
            (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
              ‖WithLp.toLp 2
                (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
                  (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
                  labelProj (copyPerm (Fin E.card) k) (ell k)) *ᵥ
                  (fun x : (Fin k → ManyBody.ComplConfig β X) ×
                    (Fin k → Fin E.card) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) →
          ∃ c Ci : ℝ, 0 ≤ c ∧ 0 ≤ Ci ∧
            Tendsto (roughEndpointRemainder d c S.K Ci) atTop (𝓝 0) ∧
            ∀ᶠ k : ℕ in atTop,
              let Ninitial := Transport.filteredNormSq
                ((S.actualFillData hm hM 0).rootPath n (a / 2) k 0) (pre k)
              let Nfinal := Transport.filteredNormSq
                ((S.actualFillData hm hM (S.n * S.m)).rootPath n (a / 2) k 0) (pre k)
              0 < Nfinal ∧ (Real.log Ninitial - Real.log Nfinal) / (k : ℝ) ≤
                2 * Real.log (d : ℝ) - Real.log z + a * (S.K : ℝ) *
                  (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q : ℝ))) +
                    roughEndpointRemainder d c S.K Ci k := by
  classical
  let N := truncationEntropyThreshold q g Cvol
  intro I _ _ Λ T hT S hn hgraph hdepth hm hM a ha hr hDpos hD L hL hrows
    Ω Ωt hΩ hΩt hcard hdist Ce e hsource E ell Bsh X β ΩX z hz d n pre ψ hpre hmass
  have hnpos : 0 < S.n := by have := (le_max_right N 2).trans hn; omega
  have htransfer := regionEntropy_positiveDepthPrefix_le_of_truncationEntropyThreshold_le
    q hq g Cvol hg ((le_max_left N 2).trans hn)
  have hcard' : ((depthPrefix S.A S.depth (L : ℤ)).card : ℝ) ≤
      Cvol * (S.n : ℝ) ^ 2 := hcard
  have hsh : ∀ j : Fin (L + 1),
      ManyBody.regionEntropy Ωt
        (positiveDepthPrefix S.A S.depth (j.val : ℤ)) ≤ Bsh := by
    intro j
    simpa only using
      htransfer Λ Ω Ωt hΩ hΩt S.A S.depth L hcard' hdist Ce e hsource
        j.val (Nat.le_of_lt_succ j.isLt)
  exact eventually_actualScan_suppliedPrevector_endpoint_budget hT S hgraph hdepth
    hm hM a ha hnpos hr hDpos hD L hL hrows Ωt hΩt E ell Bsh hsh hz hpre hmass

open Classical in
/-- The original-state entropy hypothesis and the same quantitative target
truncation supply the endpoint budget. The prefix bound on the truncated state
is derived, not assumed. All replica remainders and the `n^(-247)` continuity
cost remain explicit. Source: `08-scanner.tex`, lines 353–357, 399–404 and 457–490. -/
theorem exists_source_actualScan_suppliedPrevector_endpoint_budget
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (g Cvol : ℝ) (hg : 0 < g) :
    ∃ N : ℕ, 2 ≤ N ∧
      ∀ {I : Type} [Fintype I] [LinearOrder I]
        {Λ T : Finset (ℤ × ℤ)} (hT : T.Nonempty)
        (S : CollarScan ↥Λ I), N ≤ S.n →
        ∀ (_hgraph : S.graph = planeDomainGraph Λ)
          (_hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
          (hm : 0 < S.m) (hM : 0 < S.M)
          (a : ℝ) (_ha : 0 < a) (_hr : S.r₀ ≤ S.D)
          (_hDpos : 1 ≤ S.D) (_hD : 4 * S.D ≤ S.m)
          (L : ℕ) (_hL : 8 * S.K * S.m ≤ L)
          (_hrows : ∀ j : ℕ, 1 ≤ j → j ≤ L →
            (ambientDilation T j \ ambientDilation T (j - 1)).card ≤ S.n)
          (Ω Ωt : EuclideanSpace ℂ (↥Λ → Fin q)), ‖Ω‖ = 1 → ‖Ωt‖ = 1 →
          ((S.truncationSet L).card : ℝ) ≤ Cvol * (S.n : ℝ) ^ 2 →
          Matrix.traceDistance (Matrix.vecMulVec Ωt (star Ωt))
              (Matrix.vecMulVec Ω (star Ω)) ≤
            Real.sqrt (2 * min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4) / g) →
          ∀ Ce e : ℝ,
            (∀ j : ℕ, j ≤ L →
              ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
                Ce * ((S.n : ℝ) * (L : ℝ) ^ e + S.n)) →
          ∀ (E : Finset (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q)
            (S.A.filter fun x ↦ x.val ∈ T)))
            (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))),
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ e + S.n) +
            (S.n : ℝ) ^ (-247 : ℝ)
          let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q
          let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
            (ManyBody.cutEquiv β X) Ωt
          let z := Matrix.IsHermitian.spectralRestrictionMass
            (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E
          0 < z →
          let d := E.card
          let n := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
          let pre : (k : ℕ) → Config k (fun v ↦ Fin (n v)) → ℂ := fun k ↦
            replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
          let ψ : ManyBody.ComplConfig β X × Fin E.card → ℂ := fun x ↦
            compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
          (∀ k : ℕ, 0 < k →
            ‖WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
              globalReplicaCopiesEquiv β (Fin d) (Fin d) k)‖ ≤ 1) →
          (∀ᶠ k : ℕ in atTop,
            (2 * (((k + 1) ^ (E.card ^ 2) : ℕ) : ℝ))⁻¹ ≤
              ‖WithLp.toLp 2
                (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
                  (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
                  labelProj (copyPerm (Fin E.card) k) (ell k)) *ᵥ
                  (fun x : (Fin k → ManyBody.ComplConfig β X) ×
                    (Fin k → Fin E.card) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) →
          ∃ c Ci : ℝ, 0 ≤ c ∧ 0 ≤ Ci ∧
            Tendsto (roughEndpointRemainder d c S.K Ci) atTop (𝓝 0) ∧
            ∀ᶠ k : ℕ in atTop,
              let Ninitial := Transport.filteredNormSq
                ((S.actualFillData hm hM 0).rootPath n (a / 2) k 0) (pre k)
              let Nfinal := Transport.filteredNormSq
                ((S.actualFillData hm hM (S.n * S.m)).rootPath n (a / 2) k 0) (pre k)
              0 < Nfinal ∧ (Real.log Ninitial - Real.log Nfinal) / (k : ℝ) ≤
                2 * Real.log (d : ℝ) - Real.log z + a * (S.K : ℝ) *
                  (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log (q : ℝ))) +
                    roughEndpointRemainder d c S.K Ci k :=
  ⟨_, le_max_right _ _,
    source_actualScan_suppliedPrevector_endpoint_budget_of_threshold_le hq g Cvol hg⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end

end SourceEndpointRoughBudget

noncomputable section

namespace TNLean.PEPS.AreaLaw.Scan

/-- Accumulate the exact `2H` transport errors in the same explicit vanishing
remainder. The endpoint premise is supplied by the actual rough endpoint
theorem, and the logarithmic premise by actual charge selection.
Source: `08-scanner.tex`, lines 457–490. -/
theorem roughSelectionBudget_le_of_endpoint_budget
    {k d K H : ℕ} (hk : 0 < k) (c Ci Cβ endpoint Brough rate β : ℝ)
    (hendpoint : endpoint / (k : ℝ) ≤ Brough + roughEndpointRemainder d c K Ci k)
    (hβ : β ≤ Cβ * Real.log ((k : ℝ) + 2)) :
    (endpoint + (2 * H : ℕ) * ((k : ℝ) * rate + β)) / (k : ℝ) ≤
      Brough + (2 * H : ℕ) * rate +
        roughEndpointRemainder d c K (Ci + (2 * H : ℕ) * Cβ) k := by
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hβ' : ((2 * H : ℕ) : ℝ) * β / (k : ℝ) ≤
      ((2 * H : ℕ) : ℝ) * (Cβ * Real.log ((k : ℝ) + 2)) / (k : ℝ) :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg _)) hkr.le
  calc
    (endpoint + (2 * H : ℕ) * ((k : ℝ) * rate + β)) / (k : ℝ) =
        (endpoint / (k : ℝ) + (2 * H : ℕ) * rate) +
          ((2 * H : ℕ) : ℝ) * β / (k : ℝ) := by
      field_simp [hkr.ne']
      ring
    _ ≤ (Brough + roughEndpointRemainder d c K Ci k + (2 * H : ℕ) * rate) +
        ((2 * H : ℕ) : ℝ) * (Cβ * Real.log ((k : ℝ) + 2)) / (k : ℝ) :=
      _root_.add_le_add (_root_.add_le_add hendpoint le_rfl) hβ'
    _ = _ := by simp only [roughEndpointRemainder]; ring

/-- Normalize the selector's literal endpoint numerator to the entropy-defect
density. No sign restriction is imposed on that numerator. This implication
preserves the already selected point; it performs no second averaging.
Source: `08-scanner.tex`, lines 480–490. -/
theorem selected_density_le_of_normalized_budget
    {k n m D K : ℕ} {a C₁ width Q B Rbudget : ℝ}
    (hk : 0 < k) (hn : 0 < n) (hm : 0 < m) (hD : 0 < D) (hK : 0 < K)
    (ha : 0 < a) (hC : 0 < C₁) (hwidth : 0 < width)
    (hbudget : B / (k : ℝ) ≤ Rbudget)
    (hselection : Q ≤ B /
      (((k : ℝ) * a * ((1 / (2 * (C₁ + 1))) / ((n : ℝ) * D))) *
        ((n * m : ℕ) : ℝ) * width)) :
    Q / (K * n * D : ℝ) ≤
      (2 * (C₁ + 1) / (a * K * ((n * m : ℕ) : ℝ) * width)) * Rbudget := by
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmr : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hC1 : 0 < C₁ + 1 := by positivity
  have hcoeff : 0 ≤ 2 * (C₁ + 1) / (a * K * ((n * m : ℕ) : ℝ) * width) :=
    by positivity
  calc
    Q / (K * n * D : ℝ) ≤
        (B / (((k : ℝ) * a * ((1 / (2 * (C₁ + 1))) / ((n : ℝ) * D))) *
          ((n * m : ℕ) : ℝ) * width)) / (K * n * D : ℝ) :=
      div_le_div_of_nonneg_right hselection (by positivity)
    _ = (2 * (C₁ + 1) / (a * K * ((n * m : ℕ) : ℝ) * width)) *
        (B / (k : ℝ)) := by
      push_cast
      field_simp [hkr.ne', hnr.ne', hmr.ne', hDr.ne', hKr.ne',
        ha.ne', hC1.ne', hwidth.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hcoeff

/-- The rough endpoint bound gives the density bound at the same selected
charge point, with total weight equal to the per-band weight times the band count.
Source: OpenAI area-law manuscript, `08-scanner.tex`, lines 457–490,
revision adc7f124. -/
theorem selected_density_of_rough_endpoint
    {k n m D K d : ℕ} {a W C₁ width Q endpoint Brough rate b : ℝ}
    (hk : 0 < k) (hn : 0 < n) (hm : 0 < m) (hD : 0 < D) (hK : 0 < K)
    (ha : 0 < a) (hC : 0 < C₁) (hwidth : 0 < width) (hW : a * (K : ℝ) = W)
    (c Ci Cb : ℝ)
    (hendpoint : endpoint / (k : ℝ) ≤ Brough + roughEndpointRemainder d c K Ci k)
    (hb : b ≤ Cb * Real.log ((k : ℝ) + 2))
    (hselection : Q ≤ (endpoint + (2 * n * m : ℕ) * ((k : ℝ) * rate + b)) /
      (((k : ℝ) * a * ((1 / (2 * (C₁ + 1))) / ((n : ℝ) * D))) *
        ((n * m : ℕ) : ℝ) * width)) :
    Q / (K * n * D : ℝ) ≤ (2 * (C₁ + 1) / (W * ((n * m : ℕ) : ℝ) * width)) *
      (Brough + (2 * n * m : ℕ) * rate +
        roughEndpointRemainder d c K (Ci + (2 * n * m : ℕ) * Cb) k) := by
  have hbudget := roughSelectionBudget_le_of_endpoint_budget (H := n * m)
    hk c Ci Cb endpoint Brough rate b hendpoint hb
  have hdensity := selected_density_le_of_normalized_budget hk hn hm hD hK ha hC hwidth
    hbudget (by simpa only [Nat.mul_assoc] using hselection)
  simpa only [hW, Nat.mul_assoc] using hdensity

end TNLean.PEPS.AreaLaw.Scan
