/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Representation.Bell.LabelDimensionRemainder
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualTerminalPartitions
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualScanMeasures
public import QICLean.ManyBody.Replica.Configuration.RegionalPhysicalMarginals
public import QICLean.Representation.Bell.ReplicaPrevector
public import TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusMarginalBudget
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualRoughLowerPrevector
import QICLean.ManyBody.Replica.LowDefect.RegionalSharpLowerNorm

/-!
# The same supplied physical sequence in the sharp lower estimate

The nonzero, norm and label-dimension conclusions of the physical prevector
construction are consumed for the supplied sequence. Its symmetry and both
original auxiliary labels are derived for the literal augmented prevector.
The actual fill and charge lower rates retain their actual energy defects;
the polynomial and label remainder vanishes for this same sequence.
There is no new label choice and no small-energy assumption.

Source: OpenAI area-law manuscript, `07-comparators.tex`, lines 130--153,
255--281 and 550--651; `08-scanner.tex`, lines 400--474, adc7f124.

It also contains the following results.

* `TNLean.PEPS.AreaLaw.Scan.CollarScan.terminalPartition_statusMarginalMoments`: shared
  completed and pre-charge status marginal moment transfer across the terminal family.
* `TNLean.PEPS.AreaLaw.Scan.CollarScan.exists_actualScan_sharp_lower_norm`: sharp lower bounds for
  the actual fill and charge roots.
-/

@[expose] public section

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

open ManyBody (AdmissibleSupport PlaneInteraction)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open ActualTerminals

open Classical in
/-- Completed and pre-charge status marginal moment inputs supply the same
finite-product moment inequality on every region of `statusMarginalRegions`
across the terminal family.
Source: OpenAI area-law manuscript, `07-comparators.tex`, lines 70--85;
`08-scanner.tex`, lines 400--414, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem terminalPartition_statusMarginalMoments
    {Λ : Finset (ℤ × ℤ)} {q : ℕ} {I : Type} [Fintype I] [LinearOrder I]
    (S : CollarScan ↥Λ I) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (Kmom rMom : ℝ)
    (hmom : ∀ (s : ℕ) (hist : History S.K S.m S.M s) (g : Fin S.K),
      (s ≤ S.n * S.m → ∀ Q ∈ statusMarginalRegions S.depth (S.state hist g),
        ∀ u : ℝ, |u| ≤ rMom →
          Real.log (Entropy.surprisalMoment
            (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
            u * ManyBody.regionEntropy Ωt Q + Kmom * u ^ 2) ∧
      (s + 1 ≤ S.n * S.m →
        ∀ Q ∈ statusMarginalRegions S.depth (S.oldChargeState hist g),
          ∀ u : ℝ, |u| ≤ rMom →
            Real.log (Entropy.surprisalMoment
              (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
              u * ManyBody.regionEntropy Ωt Q + Kmom * u ^ 2)) :
    let σ := terminalPartition S (S.n * S.m)
    ∀ j g (U : Finset ↥Λ),
      U ∈ statusMarginalRegions S.depth (σ j g) →
      ∀ u : ℝ, |u| ≤ rMom →
        Real.log (Entropy.surprisalMoment
          (ManyBody.regionState_posSemidef U Ωt).isHermitian.eigenvalues u) ≤
          u * ManyBody.regionEntropy Ωt U + Kmom * u ^ 2 := by
  classical
  intro σ j g U hU u hu
  cases j with
  | inl s => exact (hmom s.fst.val s.snd g).left (Nat.le_of_lt_succ s.fst.isLt) U hU u hu
  | inr s => exact (hmom s.fst.val s.snd g).right (Nat.succ_le_of_lt s.fst.isLt) U hU u hu

open Classical in
/-- The sharp finite-copy lower estimate for the actual fill and charge
interpolations. The physical gap and both label equations concern the same
supplied state and prevector. The defect is computed from the literal actual
mean energy, and normalization is proved for that same filtered vector.
The finite maximum includes zero, so no positive band-count premise is needed.
Source: `07-comparators.tex`, lines 550--651; `08-scanner.tex`, lines
371--384, 416--451 and 755--769, revision adc7f124. -/
theorem exists_actualScan_sharp_lower_norm
    {Λ : Finset (ℤ × ℤ)} {q d R : ℕ} {J : ℝ} [NeZero q] [NeZero d]
    [LinearOrder (AdmissibleSupport Λ R)] (a : ℝ) (ha : 0 < a) :
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      ∀ (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
        (hm : 0 < S.m) (hM : 0 < S.M) (Horizon : ℕ)
        (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian) (_ : ∀ X, ‖h.term X‖ ≤ J)
            (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (Δ : ℝ) (L : ℕ)
        (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (e₀ gap : ℝ),
      ‖Ωt‖ = 1 →
      ((∑ i, S.truncatedEnergyTerm h Ω J Δ L i) - (e₀ : ℂ) • 1 -
        (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef →
      0 < gap →
      let β := fun _ : ↥Λ => Fin q
      let ι₀ := addedSiteSpace (addedSiteSpace β (Fin d)) (Fin d)
      let n := augmentedDimensions (V := ↥Λ) q (fun _ => d)
      let σ := terminalPartition S Horizon
      let Q := fun j g => receiving (σ j g) false
      let Y := fun j g => middle (σ j g)
      ∀ K rMom : ℝ,
      (∀ (j : terminalFamily S.K S.m S.M Horizon) (g : Fin S.K)
          (b : Fin 3) (v : ℝ), |v| ≤ rMom →
        let U := ManyBody.regionalPhysicalRegion (Q j g) (Y j g) b
        Real.log (Entropy.surprisalMoment
          (ManyBody.regionState_posSemidef U Ωt).isHermitian.eigenvalues v) ≤
            v * ManyBody.regionEntropy Ωt U + K * v ^ 2) →
      10 * a ≤ rMom → 10 * a ≤ 1 → 0 ≤ K →
      ∀ (pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ)
        (k : ℕ), 0 < k → pre k ≠ 0 → ‖WithLp.toLp 2 (pre k)‖ ≤ 1 →
      symProj (copyPerm ((v : ↥Λ ⊕ Bool) → Fin (n v)) k) *ᵥ pre k = pre k →
      ∀ (ellC ellR : IrrepLabel (Equiv.Perm (Fin k))) (Sent ε : ℝ),
      let e := augmentedReplicaConfigurationEquiv (V := ↥Λ) q d k
      labelProj (subsystemPerm k ι₀ {some none}) ellC *ᵥ (pre k ∘ e) = pre k ∘ e →
      labelProj (subsystemPerm k ι₀ {none}) ellR *ᵥ (pre k ∘ e) = pre k ∘ e →
      2 * (k : ℝ) * Sent - ε ≤ Real.log ellC.dim + Real.log ellR.dim →
      let entropyGap := fun j g =>
        ManyBody.regionEntropy Ωt (Q j g) +
          ManyBody.regionEntropy Ωt (Q j g ∪ Y j g)ᶜ -
          ManyBody.regionEntropy Ωt (Y j g)
      let gaps := (Finset.univ :
        Finset (terminalFamily S.K S.m S.M Horizon × Fin S.K)).image
          (fun j => entropyGap j.fst j.snd)
      let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
      let r := Real.log ((k : ℝ) + 1) + c * Real.log ((k : ℝ) + 2) + a * ε
      let b := ((k : ℝ) + 2) ^ (-Cf) / 2
      let lower := fun (Nsq μ : ℝ)
          (T : MeanTree (terminalFamily S.K S.m S.M Horizon)) =>
        0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
          ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
            let rate := fun g => 2 * Sent +
              (1 - τ) * (∑ j, T.weight j * entropyGap j g) -
                τ * (2 * Real.log (d : ℝ)) -
                (3 + 1 / a) * Real.binEntropy τ - 25 * K * a
            (1 / 2) * (∑ g,
              (a * (k : ℝ) * (rate g - (μ - e₀) / gap / τ *
                max 0 (2 * Sent + gmax)) -
                (2 * |r| + |Real.log b| + Real.log 2 + Real.log (3 / 2)))) ≤
              -Real.log Nsq
      ∀ (s : Fin Horizon) (p : ℝ),
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        let Tfill := (Dfill.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
          (fillTerminalIndex S.K S.m S.M Horizon s)
        let Tcharge := (Dcharge.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
          (chargeTerminalIndex S.K S.m S.M Horizon s)
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.actualFillScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p) Tfill) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.actualChargeScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p) Tcharge) := by
  classical
  obtain ⟨c, Cf, hc, hCf, hlower⟩ :=
    exists_replicaMetric_symProj_bandProduct_sharp_lower_norm
      (fun _ : ↥Λ => Fin q) (Fin d) (Fin d) (div_pos ha zero_lt_two)
  refine ⟨c, Cf, hc, hCf, ?_⟩
  intro S hm hM Horizon h hh hhJ Ω Δ L Ωt e₀ gap hΩt hgap hgap_pos β ι₀ n σ Q Y
    K rMom hmoment har haone hK pre k hk hpre hprenorm hsym ellC ellR Sent ε e
    hC hR hlabel entropyGap gaps gmax r b lower s p Dfill Dcharge Tfill Tcharge
  let : DecidableEq (Config k ι₀) := Fintype.decidablePiFintype
  obtain ⟨hdisj, hnest, hfar⟩ := terminalPartition_geometry S Horizon
  obtain ⟨N, ZO, hZO, hSymm, hZOZO, ⟨hfNorm, hfVec, hfVNorm⟩, ⟨hcNorm, hcVec, hcVNorm⟩⟩ :=
    actualScan_root_compressed_bandProduct S hm hM Horizon a ha k (pre k) hsym
      Q (fun j g => (Q j g ∪ Y j g)ᶜ) Y (fun _ _ => rfl) hfar (fun _ _ => rfl) s p
  obtain ⟨hξ, hξnorm, hsymO⟩ :=
    augmented_prevector_pullback q d k (pre k) hpre hprenorm hsym hSymm
  have hsmall : 20 * (a / 2) = 10 * a := by ring
  have htwo : 2 * (a / 2) = a := by ring
  have hvariance : 50 * K * (a / 2) = 25 * K * a := by ring
  have hhalf : 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
  have hest (T : MeanTree (terminalFamily S.K S.m S.M Horizon)) :=
    hlower k N hk (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) Ωt.ofLp e₀ gap
      hgap hΩt hgap_pos ZO hZO hZOZO (terminalFamily S.K S.m S.M Horizon) S.K Q Y hdisj hnest
      K rMom hmoment (hsmall.symm ▸ har) (hsmall.symm ▸ haone) hK T ellC ellR Sent ε (1 / 4)
      hlabel (by norm_num) (WithLp.toLp 2 (pre k ∘ e)) hξ hξnorm hsymO hC hR
  obtain ⟨hfwne, hfvnorm, hfδ, hfrate⟩ := hest Tfill
  obtain ⟨hcwne, hcvnorm, hcδ, hcrate⟩ := hest Tcharge
  refine ⟨⟨hfVNorm.trans hfvnorm, ?_⟩, ⟨hcVNorm.trans hcvnorm, ?_⟩⟩
  · rw [hfNorm, S.actualFillScanRound_meanEnergy_eq_globalReplicaMeanHamiltonian
      hm hM s.val h Ω Δ L a pre k p]
    dsimp only [lower]
    rw [hfVec]
    refine ⟨sq_pos_of_pos (norm_pos_iff.mpr hfwne), hfδ, fun τ hτ hτhalf => ?_⟩
    simpa only [htwo, hvariance, hhalf, Fintype.card_fin, ← two_mul,
      r, b, entropyGap, gaps, gmax] using! hfrate τ hτ hτhalf
  · rw [hcNorm, S.actualChargeScanRound_meanEnergy_eq_globalReplicaMeanHamiltonian
      hm hM s.val h Ω Δ L a pre k p]
    dsimp only [lower]
    rw [hcVec]
    refine ⟨sq_pos_of_pos (norm_pos_iff.mpr hcwne), hcδ, fun τ hτ hτhalf => ?_⟩
    simpa only [htwo, hvariance, hhalf, Fintype.card_fin, ← two_mul,
      r, b, entropyGap, gaps, gmax] using! hcrate τ hτ hτhalf

private theorem sharp_lower_rate_of_finite_copy {G k : ℕ}
    {a err Nsq : ℝ} (ha : 0 < a) (hk : 0 < k) (rate : Fin G → ℝ)
    (h : (1 / 2) * (∑ g, (a * (k : ℝ) * rate g - err)) ≤ -Real.log Nsq) :
    (a / 2) * (∑ g, (rate g - err / (a * (k : ℝ)))) ≤
      -Real.log Nsq / (k : ℝ) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  apply (le_div_iff₀ hkpos).mpr
  calc
    ((a / 2) * (∑ g, (rate g - err / (a * (k : ℝ))))) * (k : ℝ) =
        (1 / 2) * (∑ g, (a * (k : ℝ) * rate g - err)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      field_simp [ha.ne', hkpos.ne']
    _ ≤ -Real.log Nsq := h

open Classical in
/-- The original supplied Schmidt--Bell label sequence satisfies the actual
sharp lower rate with a vanishing replica remainder. The two sequence premises
are precisely the nonzero/norm and little-o conclusions of the accepted physical
prevector theorem; the auxiliary and symmetry equations are derived here.
All physical marginal moments concern the same unit state used in the gap.
The actual energy defect remains explicit at every interpolation.
Source: `07-comparators.tex`, lines 130--153, 255--281 and 550--651;
`08-scanner.tex`, lines 400--474, adc7f124. -/
theorem exists_actualScan_suppliedPrevector_sharp_lower
    {Λ : Finset (ℤ × ℤ)} {q d R : ℕ} {J : ℝ} [NeZero q] [NeZero d]
    [LinearOrder (AdmissibleSupport Λ R)]
    (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
    (hm : 0 < S.m) (hM : 0 < S.M)
    (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
        (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (Δ : ℝ) (L : ℕ)
    (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (e₀ gap : ℝ) (hΩt : ‖Ωt‖ = 1)
    (hgap : ((∑ i, S.truncatedEnergyTerm h Ω J Δ L i) - (e₀ : ℂ) • 1 -
      (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef)
    (hgap_pos : 0 < gap)
    (a Kmom rMom : ℝ) (ha : 0 < a) (har : 10 * a ≤ rMom)
    (haone : 10 * a ≤ 1) (hK : 0 ≤ Kmom)
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k))) (Sent : ℝ)
    (hpre : ∀ k : ℕ, 0 < k →
      let β := fun _ : ↥Λ => Fin q
      let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
        globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
      ξ ≠ 0 ∧ ‖ξ‖ ≤ 1)
    (hdim : Asymptotics.IsLittleO atTop
      (fun k : ℕ => Real.log (ell k).dim - (k : ℝ) * Sent)
      (fun k : ℕ => (k : ℝ)))
    (hmom : ∀ (s : ℕ) (hist : History S.K S.m S.M s) (g : Fin S.K),
      (s ≤ S.n * S.m → ∀ Q ∈ statusMarginalRegions S.depth (S.state hist g),
        ∀ u : ℝ, |u| ≤ rMom →
          Real.log (Entropy.surprisalMoment
            (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
            u * ManyBody.regionEntropy Ωt Q + Kmom * u ^ 2) ∧
      (s + 1 ≤ S.n * S.m →
        ∀ Q ∈ statusMarginalRegions S.depth (S.oldChargeState hist g),
          ∀ u : ℝ, |u| ≤ rMom →
            Real.log (Entropy.surprisalMoment
              (ManyBody.regionState_isHermitian Q Ωt).eigenvalues u) ≤
              u * ManyBody.regionEntropy Ωt Q + Kmom * u ^ 2)) :
    let n := augmentedDimensions (V := ↥Λ) q (fun _ => d)
    let pre : (k : ℕ) → Config k (fun v => Fin (n v)) → ℂ := fun k =>
      replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
    let σ := terminalPartition S (S.n * S.m)
    let Q := fun j g => receiving (σ j g) false
    let Y := fun j g => middle (σ j g)
    let entropyGap := fun j g =>
      ManyBody.regionEntropy Ωt (Q j g) +
        ManyBody.regionEntropy Ωt (Q j g ∪ Y j g)ᶜ -
        ManyBody.regionEntropy Ωt (Y j g)
    let gaps := (Finset.univ :
      Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image
        (fun j => entropyGap j.fst j.snd)
    let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
    ∃ c Cf : ℝ, 0 ≤ c ∧ 0 ≤ Cf ∧
      Tendsto (sharpLowerRemainder a c Cf ell Sent) atTop (𝓝 0) ∧
      ∀ k : ℕ, 0 < k → ∀ (s : Fin (S.n * S.m)) (p : ℝ),
        let lower := fun (Nsq μ : ℝ)
            (T : MeanTree (terminalFamily S.K S.m S.M (S.n * S.m))) =>
          0 < Nsq ∧ 0 ≤ (μ - e₀) / gap ∧
            ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
              let rate := fun g => 2 * Sent +
                (1 - τ) * (∑ j, T.weight j * entropyGap j g) -
                  τ * (2 * Real.log (d : ℝ)) -
                  (3 + 1 / a) * Real.binEntropy τ - 25 * Kmom * a
              (a / 2) * (∑ g,
                (rate g - (μ - e₀) / gap / τ * max 0 (2 * Sent + gmax) -
                  sharpLowerRemainder a c Cf ell Sent k)) ≤
                -Real.log Nsq / (k : ℝ)
        let Dfill := S.actualFillData hm hM s.val
        let Dcharge := S.actualChargeData hm hM s.val
        let Tfill := (Dfill.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
          (fillTerminalIndex S.K S.m S.M (S.n * S.m) s)
        let Tcharge := (Dcharge.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
          (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dfill.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dfill.rootPath n (a / 2) k p) (pre k))
            ((S.actualFillScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p) Tfill) ∧
        (‖WithLp.toLp 2
            (Transport.filteredVector (Dcharge.rootPath n (a / 2) k p) (pre k))‖ = 1 ∧
          lower (Transport.filteredNormSq (Dcharge.rootPath n (a / 2) k p) (pre k))
            ((S.actualChargeScanRound hm hM s.val n
              (S.actualEnergyTerms h Ω J Δ L (fun _ => d)) a pre).meanEnergy k p) Tcharge) := by
  classical
  intro n pre σ Q Y entropyGap gaps gmax
  obtain ⟨c, Cf, hc, hCf, hlower⟩ :=
    exists_actualScan_sharp_lower_norm (Λ := Λ) (q := q) (d := d) (R := R) (J := J) a ha
  refine ⟨c, Cf, hc, hCf,
    tendsto_sharpLowerRemainder_of_label_dimension ell Sent hdim a c Cf, ?_⟩
  obtain ⟨_, _, hfar⟩ := terminalPartition_geometry S (S.n * S.m)
  have hmomStatus := terminalPartition_statusMarginalMoments S Ωt Kmom rMom hmom
  have hmomQ : ∀ j g (b : Fin 3) (u : ℝ), |u| ≤ rMom →
      let U := ManyBody.regionalPhysicalRegion (Q j g) (Y j g) b
      Real.log (Entropy.surprisalMoment
        (ManyBody.regionState_posSemidef U Ωt).isHermitian.eigenvalues u) ≤
          u * ManyBody.regionEntropy Ωt U + Kmom * u ^ 2 := by
    intro j g b u hu U
    have hmem : U ∈ statusMarginalRegions S.depth (σ j g) := by
      fin_cases b
      · simp [U, ManyBody.regionalPhysicalRegion, statusMarginalRegions, Q]
      · simp [U, ManyBody.regionalPhysicalRegion, statusMarginalRegions, Y]
      · change (Q j g ∪ Y j g)ᶜ ∈ statusMarginalRegions S.depth (σ j g)
        rw [← hfar]
        simp [statusMarginalRegions, σ]
    exact hmomStatus j g U hmem u hu
  intro k hk s p lower Dfill Dcharge Tfill Tcharge
  obtain ⟨hprenonzero, hprenorm, hsym, hC, hR⟩ :=
    suppliedPrevector_augmented_properties q d k Ωt (ell k) (hpre k hk)
  obtain ⟨⟨hfnorm, hfpos, hfδ, hf⟩, ⟨hcnorm, hcpos, hcδ, hcharge⟩⟩ :=
    hlower S hm hM (S.n * S.m) h hh hhJ Ω Δ L Ωt e₀ gap hΩt hgap hgap_pos
      Kmom rMom hmomQ har haone hK pre k hk hprenonzero hprenorm hsym
      (ell k) (ell k) Sent (labelDimensionDefect ell Sent k) hC hR
      (labelDimensionDefect_label_bound ell Sent k).right s p
  refine ⟨⟨hfnorm, hfpos, hfδ, ?_⟩, ⟨hcnorm, hcpos, hcδ, ?_⟩⟩
  · intro τ hτ hτhalf
    simpa only [sharpLowerRemainder] using
      sharp_lower_rate_of_finite_copy ha hk _ (hf τ hτ hτhalf)
  · intro τ hτ hτhalf
    simpa only [sharpLowerRemainder] using
      sharp_lower_rate_of_finite_copy ha hk _ (hcharge τ hτ hτhalf)

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end
