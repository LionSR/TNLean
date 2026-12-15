/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.AreaLaw.Scanner.Statuses.TargetTypicalWindow
import TNLean.PEPS.AreaLaw.Collar.Scales.BandCountGrowth
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualRoughLowerPrevector
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.GenericChargeEnergy
import TNLean.PEPS.AreaLaw.CollarEntropy.ChargePoints.RoughSelectionBudget
import QICLean.ManyBody.Replica.LowDefect.GlobalSchmidtBell
import QICLean.ManyBody.Hamiltonian.GroundSpace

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
`F`: the target-window threshold, the actual charge-energy threshold, the prefix-entropy
continuity threshold `truncationEntropyThreshold q g (C_T + 1)`, and the threshold for at least
eight bands (`08-scanner.tex`, lines 399--533 and 693--769). -/
noncomputable def _root_.TNLean.PEPS.AreaLaw.Scan.ScannerExponents.sourceRoughSelectionThreshold
    (F : ScannerExponents) (q R : ℕ) (Ctr g C₁ C_T : ℝ) (multiplicity : ℕ) (P : ℝ) : ℕ :=
  max (targetTypicalWindowThreshold q R Ctr g)
    (max (F.actualChargeEnergyThreshold Ctr C₁ C_T multiplicity P)
      (max (truncationEntropyThreshold q g (C_T + 1)) (F.bandCountThreshold 8)))

open Classical in
/-- General-weight physical charge selection at arbitrary scanner exponents and explicit transport
and truncation constants. One truncated ground vector and one Schmidt--Bell label sequence supply
the selected density, actual energy cap, and rough upper norm comparison for every `W > 0` with
`W / K * ℓ ≤ ct`. Source: `08-scanner.tex`, Proposition 9.2, lines 349--397 and 399--533. -/
theorem sourceTarget_selected_actualCharge_density_energy_explicit
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ) {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ) {ct Cent eent Cen een : ℝ}
    (htransport : FiniteFamilyTransportBound ct Cent eent Cen een)
    {Ctr : ℝ} (hCtrEq : Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)) :
      ∀ F : ScannerExponents,
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
          (_ : ∀ X, ‖h.term X‖ ≤ J) (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) →
          F.sourceRoughSelectionThreshold q R Ctr (Δ / positiveNormalization 1 (Δ / 2) J) C₁ C_T
            multiplicity P ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ → S.m = F.m S.n → S.D = F.D S.n → S.K = F.K S.n →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r → r ≤ F.L S.n →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ∀ Ce η : ℝ, (∀ j : ℕ, j ≤ F.L S.n →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ η + S.n)) →
          2 * S.r₀ ≤ S.D → ∀ (_hDpos : 1 ≤ S.D) (_hDm : 4 * S.D ≤ S.m),
          ∃ (hm : 0 < S.m) (hM : 0 < S.M),
          let L := F.L S.n; let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q; let g := Δ / positiveNormalization 1 (Δ / 2) J
          let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4); let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
          let δtail := (S.n : ℝ) ^ (-100 : ℝ)
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ η + S.n) + (S.n : ℝ) ^ (-247 : ℝ)
          8 ≤ S.K ∧ 8 * S.K * S.m ≤ L ∧
          ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧ X ⊆ S.truncationSet L ∧
          ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
            (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
              groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
            0 ≤ e ∧ e ≤ ε ∧
            Matrix.traceDistance (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
              (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ≤ Real.sqrt (2 * ε / g) ∧
            ManyBody.cutLogBudget
              (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i))
              (fun _ ↦ q) X ≤ targetBudgetConstant q R Ctr * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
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
            ∃ hd : 0 < E.card, letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
            let d := E.card
            let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ωt
            let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
              compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
            let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
              (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
            let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
            let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
            ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
              let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
                replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
              (∀ k : ℕ, 0 < k →
                let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
                  globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
                ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) ∧
              (∀ᶠ k : ℕ in atTop,
                (2 * (((k + 1) ^ (d ^ 2) : ℕ) : ℝ))⁻¹ ≤
                  ‖WithLp.toLp 2
                    (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
                      (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
                      labelProj (copyPerm (Fin d) k) (ell k)) *ᵥ
                      (fun x : (Fin k → ManyBody.ComplConfig β X) ×
                        (Fin k → Fin d) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) ∧
              Asymptotics.IsLittleO atTop
                (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent) (fun k : ℕ ↦ (k : ℝ)) ∧
              ∀ W : ℝ, 0 < W →
              let a := W / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀
              a * ℓ ≤ ct →
              let Brough := 2 * Real.log (d : ℝ) - Real.log z + W *
                (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log q))
              let rate := Cent * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent
              ∃ (b rem : ℕ → ℝ) (Cb cU cR Ci : ℝ),
                0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧
                (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
                (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
                Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
                Tendsto (roughEndpointRemainder d cR S.K
                  (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
                ∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 → ∀ᶠ k : ℕ in atTop,
                  ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc p₀ p₁,
                    let Q := S.actualChargeEntropyDefect hm hM s.val dims energy (a / 2) k (pre k) p
                    let defect :=
                      ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy k p - e) /
                        (g / 2)
                    let cap := actualChargeEnergyCoefficient q Ctr multiplicity Cen een *
                      W ^ 2 * (S.n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 *
                      (Real.log S.n) ^ transportLogExponent een (een + 1 / 8) *
                        ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                          (1 - p) * (S.n : ℝ) ^ (-P) + p)
                    let normSq := Transport.filteredNormSq
                      ((S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p) (pre k)
                    Q / (S.K * S.n * S.D : ℝ) ≤
                      (2 * (S.C₁ + 1) / (W * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀))) *
                        (Brough + (2 * S.n * S.m : ℕ) * rate +
                          roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb) k) ∧
                    defect ≤ (e + cap + rem k) / (g / 2) ∧ 0 < normSq ∧
                    -Real.log normSq / (k : ℝ) ≤ Brough + Real.bellOverlapRemainder d cU S.K k := by
  classical
  have hCtr : 0 < Ctr := hCtrEq ▸ latticeTruncationRadiusConstant_pos R hΔ (by positivity)
  have htarget := truncated_target_typical_window_explicit R hJ hΔ hC_T hCtrEq q hq
  have hg : 0 < Δ / positiveNormalization 1 (Δ / 2) J :=
    div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  intro F Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale hKScale
    hCeq hsize hdepth hrows hmult hclear Ce η hsource hrD hDpos hDm
  simp only [ScannerExponents.sourceRoughSelectionThreshold, max_le_iff] at hn
  obtain ⟨hnT, hnC, hnE, hnS⟩ := hn
  have hn2 : 2 ≤ S.n := (le_max_left _ _).trans hnT
  have hCp : 0 < S.C₁ := hCeq.symm ▸ hC₁
  have hCm : 3 * (multiplicity : ℝ) ≤ S.C₁ := hCeq.symm ▸ hmultiplicity
  let hm : 0 < S.m := by omega
  let hM : 0 < S.M := chargeSlotCount_pos hCp (by omega) hDpos
  refine ⟨hm, hM, ?_⟩; intro L X β g ε w δtail Bsh
  have hK8 : 8 ≤ S.K := hKScale.symm ▸ F.le_K_of_bandCountThreshold_le 8 hnS
  have hKL : 8 * S.K * S.m ≤ L := by
    rw [hKScale, hmScale]
    simpa only [ScannerExponents.K, mul_comm, mul_left_comm, _root_.mul_assoc] using
      Nat.div_mul_le_self (F.L S.n) (8 * F.m S.n)
  obtain ⟨hcard, hX, _, e, Ωt, htrgs, he0, he, _, htrace, _, _, hBX, htail, hwindow⟩ :=
    htarget Λ h hh hhJ S E₀ Ω F T hT hΩ hgap hspan hgraph hanchor hnT hr hsize hdepth hrows hclear
  obtain ⟨_, _, hcoefficient⟩ := F.actualCharge_energy_coefficients_of_threshold_le q hCtr hC₁
    hC_T multiplicity P Cen een hnC Λ T hT R S rfl hmScale
    (by simpa only [ScannerExponents.K, ScannerExponents.L, ← hmScale] using hKScale) hDScale hr
    hCeq hsize hgraph hdepth hclear hrows hmult
  refine ⟨hK8, hKL, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail, ?_⟩; intro E z
  have hd : 0 < E.card := Finset.card_pos.mpr hwindow.2.2.2.2.1; refine ⟨hwindow, hd, ?_⟩
  have : NeZero E.card := NeZero.of_pos hd
  intro d ΩX ψ Sent dims energy
  have hρ : ManyBody.regionState Ωt X = Matrix.partialTraceRight (Matrix.vecMulVec ΩX (star ΩX)) :=
    ManyBody.regionState_eq_partialTraceRight_cutVector X Ωt
  have hzEq : Matrix.IsHermitian.spectralRestrictionMass
      (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E = z := by
    simp only [← hρ, z]
  have hz := hzEq.symm ▸ hwindow.2.2.1
  obtain ⟨ell, hphysical, hmass, hdim⟩ := exists_global_schmidtBellPrevector
    (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) Ωt e htrgs.1
    (ManyBody.mulVec_eq_of_groundSpace_eq_span htrgs.2.2) X E hz
  refine ⟨ell, ?_⟩; intro pre
  have hpre : ∀ k : ℕ, 0 < k → let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
      globalReplicaCopiesEquiv β (Fin d) (Fin d) k); ξ ≠ 0 ∧ ‖ξ‖ ≤ 1 :=
    fun k hk ↦ ⟨(hphysical k hk).1, (hphysical k hk).2.1⟩
  refine ⟨hpre, hmass, hdim, ?_⟩; intro W hW a ℓ hasmall Brough rate
  have ha : 0 < a := div_pos hW (Nat.cast_pos.mpr (by omega))
  have hWa : a * (S.K : ℝ) = W := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))
  have hsh : ∀ j : Fin (L + 1),
      ManyBody.regionEntropy Ωt (positiveDepthPrefix S.A S.depth (j.val : ℤ)) ≤ Bsh := fun j ↦ by
    simpa only using regionEntropy_positiveDepthPrefix_le_of_truncationEntropyThreshold_le q hq g
      (C_T + 1) hg hnE Λ Ω Ωt hΩ htrgs.1 S.A S.depth L hcard htrace Ce η hsource j.val
      (Nat.le_of_lt_succ j.isLt)
  obtain ⟨cU, hcU, hlimU, hupper⟩ := eventually_actualScan_suppliedPrevector_rough_upper hT S hgraph
    hdepth hm hM a ha (show 0 < S.n by omega) (show S.r₀ ≤ S.D by omega) hDpos hDm L hKL hrows
    Ωt htrgs.1 E ell Bsh hsh hz hmass
  obtain ⟨cR, Ci, hcR, hCi, _, hend⟩ := eventually_actualScan_suppliedPrevector_endpoint_budget
    hT S hgraph hdepth hm hM a ha (show 0 < S.n by omega) (show S.r₀ ≤ S.D by omega) hDpos hDm
    L hKL hrows Ωt htrgs.1 E ell Bsh hsh hz (fun k hk ↦ (hpre k hk).2) hmass
  simp only [hzEq, hWa] at hupper hend
  obtain ⟨b, rem, Cb, hCb, hb0, hb, hrem0, hrem, hselect⟩ :=
    actualCharges_selection_energy_planeDomainGraph_of_finiteFamilyTransportBound htransport
      (d := d) h hh hhJ Ω S hT hgraph hdepth hanchor hΔ hΩ hn2 hrD hDpos hDm
      hKL hCp hCm hrows hmult hclear ha hasmall
  refine ⟨b, rem, Cb, cU, cR, Ci, hCb, hcU, hcR, hCi, hb0, hb, hrem0, hrem, hlimU,
    tendsto_roughEndpointRemainder d cR S.K (Ci + (2 * S.n * S.m : ℕ) * Cb),
    fun p₀ p₁ hp₀ hp₀₁ hp₁ ↦ ?_⟩
  filter_upwards [hupper, hend, eventually_gt_atTop 0] with k hupperK hendK hk
  obtain ⟨hnonzero, hsym, heigen⟩ := augmented_prevector_properties_of_global q d k Ωt (ell k)
    (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (hphysical k hk).1 (hphysical k hk).2.2.1
  obtain ⟨s, p, hp, hQ, henergy⟩ := hselect pre k hk hsym hnonzero e heigen p₀ p₁ hp₀ hp₀₁ hp₁
  have hrate : Cent * (k : ℝ) * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent = (k : ℝ) * rate := by
    dsimp only [rate]; ring
  exact ⟨s, p, hp,
    selected_density_of_rough_endpoint (rate := rate) hk (show 0 < S.n by omega) hm
      (show 0 < S.D by omega) (show 0 < S.K by omega) ha hCp (sub_pos.mpr hp₀₁) hWa cR Ci Cb
      hendK.2 (hb k) (by simp only [ℓ] at hrate; simpa only [hrate] using hQ),
    S.actualCharge_defect_le_of_density_energy_bound_at_exponent hm hM s.val h Ω L hΔ F.ell W
      Cen een _ _ P (rem k) e hW.le pre k p henergy (hcoefficient (fun _ ↦ d) J h hh hhJ Ω Δ
        s.val (Nat.succ_le_of_lt s.isLt) W hW.le k pre hsym hnonzero p
        ⟨hp₀.trans_le hp.1, hp.2.trans_lt hp₁⟩),
    (hupperK s.val (Nat.succ_le_of_lt s.isLt) p).2⟩

open Classical in
/-- The rough-only physical source selection of
`exists_sourceTarget_selected_actualCharge_rough_comparison_of_finiteFamilyTransportBound` at the
named truncation constant `Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)`, which depends
only on `R, J, Δ, C_T`. Source: `08-scanner.tex`, lines 399--533 and 693--769. -/
theorem sourceTarget_selected_actualCharge_rough_comparison_explicit
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ)
    {ct Cent eent Cen een : ℝ} (htransport : FiniteFamilyTransportBound ct Cent eent Cen een)
    {Ctr : ℝ} (hCtrEq : Ctr = latticeTruncationRadiusConstant R J Δ (C_T + 1)) :
      ∀ F : ScannerExponents,
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
              (_ : ∀ X, ‖h.term X‖ ≤ J)
          (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) →
          F.sourceRoughSelectionThreshold q R Ctr (Δ / positiveNormalization 1 (Δ / 2) J) C₁ C_T
            multiplicity P ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
          S.m = F.m S.n → S.D = F.D S.n → S.K = F.K S.n →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r → r ≤ F.L S.n →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ∀ Ce η : ℝ,
          (∀ j : ℕ, j ≤ F.L S.n →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ η + S.n)) →
          2 * S.r₀ ≤ S.D → ∀ (_hDpos : 1 ≤ S.D) (_hDm : 4 * S.D ≤ S.m),
          ∃ (hm : 0 < S.m) (hM : 0 < S.M),
          let L := F.L S.n; let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q; let g := Δ / positiveNormalization 1 (Δ / 2) J
          let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4); let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
          let δtail := (S.n : ℝ) ^ (-100 : ℝ)
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ η + S.n) + (S.n : ℝ) ^ (-247 : ℝ)
          8 ≤ S.K ∧ 8 * S.K * S.m ≤ L ∧
          ((S.truncationSet L).card : ℝ) ≤ (C_T + 1) * (S.n : ℝ) ^ 2 ∧
          X ⊆ S.truncationSet L ∧
          ∃ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
            (‖Ωt‖ = 1 ∧ IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) ∧
              groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt}) ∧
            0 ≤ e ∧ e ≤ ε ∧
            Matrix.traceDistance (Matrix.vecMulVec Ωt.ofLp (star Ωt.ofLp))
              (Matrix.vecMulVec Ω.ofLp (star Ω.ofLp)) ≤ Real.sqrt (2 * ε / g) ∧
            ManyBody.cutLogBudget
              (fun i ↦ designatedSupport S.graph (S.truncationSet L) S.r₀ (S.anchor i))
              (fun _ ↦ q) X ≤ targetBudgetConstant q R Ctr * (S.n : ℝ) * Real.log (S.n : ℝ) ^ 12 ∧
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
            ∃ hd : 0 < E.card, letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
            let d := E.card
            let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (ManyBody.cutEquiv β X) Ωt
            let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
              compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
            let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
              (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
            let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
            let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
            ∃ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
              let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
                replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
              (∀ k : ℕ, 0 < k →
                let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
                  globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
                ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) ∧
              Asymptotics.IsLittleO atTop
                (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent) (fun k : ℕ ↦ (k : ℝ)) ∧
              let a := 4 / (S.K : ℝ); let ℓ := transportLogDimBound q S.r₀
              a * ℓ ≤ ct →
              let Brough := 2 * Real.log (d : ℝ) - Real.log z + 4 *
                (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log q))
              let rate := Cent * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent
              ∃ (b rem : ℕ → ℝ) (Cb cU cR Ci cL Cf : ℝ),
                0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧ 0 ≤ cL ∧ 0 ≤ Cf ∧
                (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
                (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
                Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
                Tendsto (roughEndpointRemainder d cR S.K
                  (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
                Tendsto (roughLowerRemainder S.K cL Cf ell Sent) atTop (𝓝 0) ∧
                ∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 →
                  ∀ᶠ k : ℕ in atTop,
                    ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc p₀ p₁,
                      let Q := S.actualChargeEntropyDefect hm hM s.val dims energy
                        (a / 2) k (pre k) p
                      let defect :=
                        ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy
                          k p - e) / (g / 2)
                      let cap := actualChargeEnergyCoefficient q Ctr multiplicity Cen een *
                        (4 : ℝ) ^ 2 * (S.n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 *
                        (Real.log S.n) ^ transportLogExponent een (een + 1 / 8) *
                          ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                            (1 - p) * (S.n : ℝ) ^ (-P) + p)
                      let normSq := Transport.filteredNormSq
                        ((S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p) (pre k)
                      Q / (S.K * S.n * S.D : ℝ) ≤
                        (2 * (S.C₁ + 1) / (4 * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀))) *
                          (Brough + (2 * S.n * S.m : ℕ) * rate +
                            roughEndpointRemainder d cR S.K
                              (Ci + (2 * S.n * S.m : ℕ) * Cb) k) ∧
                      0 ≤ defect ∧ defect ≤ (e + cap + rem k) / (g / 2) ∧
                      0 < normSq ∧
                      -Real.log normSq / (k : ℝ) ≤
                        Brough + Real.bellOverlapRemainder d cU S.K k ∧
                      ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                        4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                          3 * (defect / τ) * max 0 (2 * Sent) -
                            roughLowerRemainder S.K cL Cf ell Sent k ≤
                              -Real.log normSq / (k : ℝ) := by
  classical
  have hcore := sourceTarget_selected_actualCharge_density_energy_explicit hq R hJ hΔ hC_T hC₁
    multiplicity hmultiplicity P htransport hCtrEq
  have hg : 0 < Δ / positiveNormalization 1 (Δ / 2) J :=
    div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J)
  intro F Λ T _ hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr hmScale hDScale hKScale
    hCeq hsize hdepth hrows hmult hclear Ce η hsource hrD hDpos hDm
  obtain ⟨hm, hM, hdata⟩ := hcore F Λ T hT h hh hhJ S E₀ Ω hΩ hgap hspan hgraph hanchor hn hr
    hmScale hDScale hKScale hCeq hsize hdepth hrows hmult hclear Ce η hsource hrD hDpos hDm
  refine ⟨hm, hM, ?_⟩
  intro L X β g ε w δtail Bsh
  obtain ⟨hK8, hKL, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail, hwdata⟩ := hdata
  refine ⟨hK8, hKL, hcard, hX, e, Ωt, htrgs, he0, he, htrace, hBX, htail, ?_⟩
  intro E z
  obtain ⟨hwindow, hd, hpdata⟩ := hwdata
  refine ⟨hwindow, hd, ?_⟩
  have : NeZero E.card := NeZero.of_pos hd
  intro d ΩX ψ Sent dims energy
  obtain ⟨ell, hpre, _, hdim, hweights⟩ := hpdata
  refine ⟨ell, hpre, hdim, ?_⟩
  intro a ℓ hasmall Brough rate
  obtain ⟨b, rem, Cb, cU, cR, Ci, hCb, hcU, hcR, hCi, hb0, hb, hrem0, hrem, hlimU, hlimR,
      hpoints⟩ := hweights 4 (by norm_num) hasmall
  have htrP := htrgs.2.1.posSemidef_sub_smul_one
    (S.isHermitian_sum_truncatedEnergyTerm h hh hhJ Ω hΔ hΩ L) htrgs.1 htrgs.2.2
  obtain ⟨cL, Cf, hcL, hCf, hlower⟩ :=
    exists_actualScan_suppliedPrevector_rough_lower (Λ := Λ) (q := q) (d := d) (R := R) (J := J)
      S.K hK8
  obtain ⟨hlimL, hlower⟩ := hlower S rfl hm hM h hh hhJ Ω Δ L Ωt e (g / 2) htrgs.1 htrP
    (half_pos hg) ell Sent hpre hdim
  refine ⟨b, rem, Cb, cU, cR, Ci, cL, Cf, hCb, hcU, hcR, hCi, hcL, hCf,
    hb0, hb, hrem0, hrem, hlimU, hlimR, hlimL, ?_⟩
  intro p₀ p₁ hp₀ hp₀₁ hp₁
  filter_upwards [hpoints p₀ p₁ hp₀ hp₀₁ hp₁, eventually_gt_atTop 0] with k hkpoints hk
  obtain ⟨s, p, hp, hdensity, hcap, hnorm, hupper⟩ := hkpoints
  have hlowerCharge := (hlower k hk s p).2.2
  exact ⟨s, p, hp, hdensity, hlowerCharge.2.1, hcap, hnorm, hupper, hlowerCharge.2.2⟩

open Classical in
/-- The rough-only physical source selection of
`exists_sourceTarget_selected_actualCharge_rough_comparison_of_threshold_le` at any transport
constants `ct, C_ent, e_ent, C_en, e_en` satisfying the finite-family transport bound, such as
QICLean's universal transport constants, which depend on none of `q, R, J, Δ`. The transport
smallness threshold is `ct`; only the truncation constant `Ctr` remains existential.
Source: `08-scanner.tex`, lines 399--533 and 693--769. -/
theorem exists_sourceTarget_selected_actualCharge_rough_comparison_of_finiteFamilyTransportBound
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ)
    {ct Cent eent Cen een : ℝ} (htransport : FiniteFamilyTransportBound ct Cent eent Cen een) :
    ∃ Ctr : ℝ, 0 < Ctr ∧
      ∀ F : ScannerExponents,
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
              (_ : ∀ X, ‖h.term X‖ ≤ J)
          (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) →
          F.sourceRoughSelectionThreshold q R Ctr (Δ / positiveNormalization 1 (Δ / 2) J) C₁ C_T
            multiplicity P ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
          S.m = F.m S.n → S.D = F.D S.n → S.K = F.K S.n →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r → r ≤ F.L S.n →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ∀ Ce η : ℝ,
          (∀ j : ℕ, j ≤ F.L S.n →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ η + S.n)) →
          2 * S.r₀ ≤ S.D → ∀ (_hDpos : 1 ≤ S.D) (_hDm : 4 * S.D ≤ S.m),
          ∃ (hm : 0 < S.m) (hM : 0 < S.M),
          let L := F.L S.n
          let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q
          let g := Δ / positiveNormalization 1 (Δ / 2) J
          let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
          let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
          let δtail := (S.n : ℝ) ^ (-100 : ℝ)
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ η + S.n) +
            (S.n : ℝ) ^ (-247 : ℝ)
          8 ≤ S.K ∧ 8 * S.K * S.m ≤ L ∧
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
              let a := 4 / (S.K : ℝ)
              let ℓ := transportLogDimBound q S.r₀
              a * ℓ ≤ ct →
              let Brough := 2 * Real.log (d : ℝ) - Real.log z + 4 *
                (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log q))
              let rate := Cent * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent
              ∃ (b rem : ℕ → ℝ) (Cb cU cR Ci cL Cf : ℝ),
                0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧ 0 ≤ cL ∧ 0 ≤ Cf ∧
                (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
                (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
                Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
                Tendsto (roughEndpointRemainder d cR S.K
                  (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
                Tendsto (roughLowerRemainder S.K cL Cf ell Sent) atTop (𝓝 0) ∧
                ∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 →
                  ∀ᶠ k : ℕ in atTop,
                    ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc p₀ p₁,
                      let Q := S.actualChargeEntropyDefect hm hM s.val dims energy
                        (a / 2) k (pre k) p
                      let defect :=
                        ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy
                          k p - e) /
                          (g / 2)
                      let cap := actualChargeEnergyCoefficient q Ctr multiplicity Cen een *
                        (4 : ℝ) ^ 2 * (S.n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 *
                        (Real.log S.n) ^ transportLogExponent een (een + 1 / 8) *
                          ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                            (1 - p) * (S.n : ℝ) ^ (-P) + p)
                      let normSq := Transport.filteredNormSq
                        ((S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p) (pre k)
                      Q / (S.K * S.n * S.D : ℝ) ≤
                        (2 * (S.C₁ + 1) / (4 * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀))) *
                          (Brough + (2 * S.n * S.m : ℕ) * rate +
                            roughEndpointRemainder d cR S.K
                              (Ci + (2 * S.n * S.m : ℕ) * Cb) k) ∧
                      0 ≤ defect ∧ defect ≤ (e + cap + rem k) / (g / 2) ∧
                      0 < normSq ∧
                      -Real.log normSq / (k : ℝ) ≤
                        Brough + Real.bellOverlapRemainder d cU S.K k ∧
                      ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                        4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                          3 * (defect / τ) * max 0 (2 * Sent) -
                            roughLowerRemainder S.K cL Cf ell Sent k ≤
                              -Real.log normSq / (k : ℝ) := by
  exact ⟨_, latticeTruncationRadiusConstant_pos R hΔ (by positivity : (0 : ℝ) ≤ C_T + 1),
    sourceTarget_selected_actualCharge_rough_comparison_explicit hq R hJ hΔ hC_T hC₁ multiplicity
      hmultiplicity P htransport rfl⟩

open Classical in
/-- At arbitrary fixed scanner exponents and total weight four, one actual target-window vector
and one physical label sequence give a selected density, its actual energy cap, and both rough
comparisons at the same selected point, at every `S.n` from the explicit threshold
`F.sourceRoughSelectionThreshold` on. The target-budget coefficient is
`targetBudgetConstant q R Ctr`, and the energy cap has coefficient
`actualChargeEnergyCoefficient q Ctr multiplicity Cen een` and logarithmic exponent
`transportLogExponent een (een + 1 / 8)`. The truncation constant `Ctr` and the transport
constants `ct, Cent, eent, Cen, een` remain existential. Source: `08-scanner.tex`,
lines 399--533 and 693--769. -/
theorem exists_sourceTarget_selected_actualCharge_rough_comparison_of_threshold_le
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ) :
    ∃ Ctr ct Cent eent Cen een : ℝ, 0 < Ctr ∧ 0 < ct ∧
      ∀ F : ScannerExponents,
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
              (_ : ∀ X, ‖h.term X‖ ≤ J)
          (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) →
          F.sourceRoughSelectionThreshold q R Ctr (Δ / positiveNormalization 1 (Δ / 2) J) C₁ C_T
            multiplicity P ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
          S.m = F.m S.n → S.D = F.D S.n → S.K = F.K S.n →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r → r ≤ F.L S.n →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ∀ Ce η : ℝ,
          (∀ j : ℕ, j ≤ F.L S.n →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ η + S.n)) →
          2 * S.r₀ ≤ S.D → ∀ (_hDpos : 1 ≤ S.D) (_hDm : 4 * S.D ≤ S.m),
          ∃ (hm : 0 < S.m) (hM : 0 < S.M),
          let L := F.L S.n
          let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q
          let g := Δ / positiveNormalization 1 (Δ / 2) J
          let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
          let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
          let δtail := (S.n : ℝ) ^ (-100 : ℝ)
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ η + S.n) +
            (S.n : ℝ) ^ (-247 : ℝ)
          8 ≤ S.K ∧ 8 * S.K * S.m ≤ L ∧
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
              let a := 4 / (S.K : ℝ)
              let ℓ := transportLogDimBound q S.r₀
              a * ℓ ≤ ct →
              let Brough := 2 * Real.log (d : ℝ) - Real.log z + 4 *
                (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log q))
              let rate := Cent * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent
              ∃ (b rem : ℕ → ℝ) (Cb cU cR Ci cL Cf : ℝ),
                0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧ 0 ≤ cL ∧ 0 ≤ Cf ∧
                (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
                (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
                Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
                Tendsto (roughEndpointRemainder d cR S.K
                  (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
                Tendsto (roughLowerRemainder S.K cL Cf ell Sent) atTop (𝓝 0) ∧
                ∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 →
                  ∀ᶠ k : ℕ in atTop,
                    ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc p₀ p₁,
                      let Q := S.actualChargeEntropyDefect hm hM s.val dims energy
                        (a / 2) k (pre k) p
                      let defect :=
                        ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy
                          k p - e) /
                          (g / 2)
                      let cap := actualChargeEnergyCoefficient q Ctr multiplicity Cen een *
                        (4 : ℝ) ^ 2 * (S.n : ℝ) ^ F.ell * (S.D : ℝ) ^ 2 *
                        (Real.log S.n) ^ transportLogExponent een (een + 1 / 8) *
                          ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                            (1 - p) * (S.n : ℝ) ^ (-P) + p)
                      let normSq := Transport.filteredNormSq
                        ((S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p) (pre k)
                      Q / (S.K * S.n * S.D : ℝ) ≤
                        (2 * (S.C₁ + 1) / (4 * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀))) *
                          (Brough + (2 * S.n * S.m : ℕ) * rate +
                            roughEndpointRemainder d cR S.K
                              (Ci + (2 * S.n * S.m : ℕ) * Cb) k) ∧
                      0 ≤ defect ∧ defect ≤ (e + cap + rem k) / (g / 2) ∧
                      0 < normSq ∧
                      -Real.log normSq / (k : ℝ) ≤
                        Brough + Real.bellOverlapRemainder d cU S.K k ∧
                      ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                        4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                          3 * (defect / τ) * max 0 (2 * Sent) -
                            roughLowerRemainder S.K cL Cf ell Sent k ≤
                              -Real.log normSq / (k : ℝ) := by
  exact exists_of_finiteFamilyTransportBound fun _ _ _ _ _ _ htransport ↦
    exists_sourceTarget_selected_actualCharge_rough_comparison_of_finiteFamilyTransportBound
      hq R hJ hΔ hC_T hC₁ multiplicity hmultiplicity P htransport

open Classical in
/-- At arbitrary fixed scanner exponents and total weight four, one actual
target-window vector and one physical label sequence give a selected density,
its actual energy cap, and both rough comparisons at the same selected point.
All outer constants and thresholds precede the physical instance. Source:
`08-scanner.tex`, lines 399--533 and 693--769. -/
theorem exists_sourceTarget_selected_actualCharge_rough_comparison
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ)
    {J Δ C_T C₁ : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ)
    (hC_T : 0 ≤ C_T) (hC₁ : 0 < C₁) (multiplicity : ℕ)
    (hmultiplicity : 3 * (multiplicity : ℝ) ≤ C₁) (P : ℝ) :
    ∃ Ctr Ctarget ct Cent eent _Cen _een : ℝ,
      0 < Ctr ∧ 0 < Ctarget ∧ 0 < ct ∧
      ∀ F : ScannerExponents, ∃ C Cl : ℝ, 1 ≤ C ∧ 0 ≤ Cl ∧
        ∃ N : ℕ, 2 ≤ N ∧
        ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
          (hT : T.Nonempty) (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
              (_ : ∀ X, ‖h.term X‖ ≤ J)
          (S : CollarScan ↥Λ (AdmissibleSupport Λ R)) (E₀ : ℝ)
          (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
          ‖Ω‖ = 1 → IsGapped h.hamiltonian E₀ Δ →
          groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} →
          S.graph = planeDomainGraph Λ → (∀ i, S.anchor i ∈ i.val) → N ≤ S.n →
          S.r₀ = ⌈Ctr * Real.log (S.n : ℝ) ^ 2⌉₊ →
          S.m = F.m S.n → S.D = F.D S.n → S.K = F.K S.n →
          S.C₁ = C₁ → (T.card : ℝ) ≤ C_T * (S.n : ℝ) ^ 2 →
          S.depth = (fun x ↦ ambientDepth T hT x.val) →
          (∀ r : ℕ, 1 ≤ r → r ≤ F.L S.n →
            (ambientDilation T r \ ambientDilation T (r - 1)).card ≤ S.n) →
          (∀ x, (Finset.univ.filter fun i ↦ S.anchor i = x).card ≤ multiplicity) →
          (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
            ((2 * F.L S.n + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
          ∀ Ce η : ℝ,
          (∀ j : ℕ, j ≤ F.L S.n →
            ManyBody.regionEntropy Ω (positiveDepthPrefix S.A S.depth (j : ℤ)) ≤
              Ce * ((S.n : ℝ) * (F.L S.n : ℝ) ^ η + S.n)) →
          2 * S.r₀ ≤ S.D → ∀ (_hDpos : 1 ≤ S.D) (_hDm : 4 * S.D ≤ S.m),
          ∃ (hm : 0 < S.m) (hM : 0 < S.M),
          let L := F.L S.n
          let X := S.A.filter fun x ↦ x.val ∈ T
          let β := fun _ : ↥Λ ↦ Fin q
          let g := Δ / positiveNormalization 1 (Δ / 2) J
          let ε := min ((S.n : ℝ) ^ (-1000 : ℝ)) (g / 4)
          let w := (S.n : ℝ) ^ ((3 : ℝ) / 5)
          let δtail := (S.n : ℝ) ^ (-100 : ℝ)
          let Bsh := Ce * ((S.n : ℝ) * (L : ℝ) ^ η + S.n) +
            (S.n : ℝ) ^ (-247 : ℝ)
          8 ≤ S.K ∧ 8 * S.K * S.m ≤ L ∧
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
              let a := 4 / (S.K : ℝ)
              let ℓ := transportLogDimBound q S.r₀
              a * ℓ ≤ ct →
              let Brough := 2 * Real.log (d : ℝ) - Real.log z + 4 *
                (Bsh / z + (1 + 3 * (S.n : ℝ) * (S.D : ℝ) * Real.log q))
              let rate := Cent * a * S.K * a ^ (1 / 4 : ℝ) * ℓ ^ eent
              ∃ (b rem : ℕ → ℝ) (Cb cU cR Ci cL Cf : ℝ),
                0 ≤ Cb ∧ 0 ≤ cU ∧ 0 ≤ cR ∧ 0 ≤ Ci ∧ 0 ≤ cL ∧ 0 ≤ Cf ∧
                (∀ k, 0 ≤ b k) ∧ (∀ k, b k ≤ Cb * Real.log (k + 2)) ∧
                (∀ k, 0 ≤ rem k) ∧ Tendsto rem atTop (𝓝 0) ∧
                Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
                Tendsto (roughEndpointRemainder d cR S.K
                  (Ci + (2 * S.n * S.m : ℕ) * Cb)) atTop (𝓝 0) ∧
                Tendsto (roughLowerRemainder S.K cL Cf ell Sent) atTop (𝓝 0) ∧
                ∀ p₀ p₁ : ℝ, 0 < p₀ → p₀ < p₁ → p₁ < 1 →
                  ∀ᶠ k : ℕ in atTop,
                    ∃ s : Fin (S.n * S.m), ∃ p ∈ Set.Icc p₀ p₁,
                      let Q := S.actualChargeEntropyDefect hm hM s.val dims energy
                        (a / 2) k (pre k) p
                      let defect :=
                        ((S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy
                          k p - e) /
                          (g / 2)
                      let cap := C * (4 : ℝ) ^ 2 * (S.n : ℝ) ^ F.ell *
                        (S.D : ℝ) ^ 2 * (Real.log S.n) ^ Cl *
                          ((1 - p) * (Q / (S.K * S.n * S.D : ℝ)) ^ (1 / 8 : ℝ) +
                            (1 - p) * (S.n : ℝ) ^ (-P) + p)
                      let normSq := Transport.filteredNormSq
                        ((S.actualChargeData hm hM s.val).rootPath dims (a / 2) k p) (pre k)
                      Q / (S.K * S.n * S.D : ℝ) ≤
                        (2 * (S.C₁ + 1) / (4 * ((S.n * S.m : ℕ) : ℝ) * (p₁ - p₀))) *
                          (Brough + (2 * S.n * S.m : ℕ) * rate +
                            roughEndpointRemainder d cR S.K
                              (Ci + (2 * S.n * S.m : ℕ) * Cb) k) ∧
                      0 ≤ defect ∧ defect ≤ (e + cap + rem k) / (g / 2) ∧
                      0 < normSq ∧
                      -Real.log normSq / (k : ℝ) ≤
                        Brough + Real.bellOverlapRemainder d cU S.K k ∧
                      ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                        4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                          3 * (defect / τ) * max 0 (2 * Sent) -
                            roughLowerRemainder S.K cL Cf ell Sent k ≤
                              -Real.log normSq / (k : ℝ) := by
  obtain ⟨Ctr, ct, Cent, eent, Cen, een, hCtr, hct, hall⟩ :=
    exists_sourceTarget_selected_actualCharge_rough_comparison_of_threshold_le hq R hJ hΔ hC_T
      hC₁ multiplicity hmultiplicity P
  have hcoeff := transport_coefficients_log_bound (NeZero.pos q) hCtr.le
    (10 * (10 * (multiplicity : ℝ)) ^ (7 / 8 : ℝ) * |Cen|) een
    (50 * (multiplicity : ℝ) * (2 : ℝ) ^ (1 / 8 : ℝ) * |Cen|) (een + 1 / 8)
  exact ⟨Ctr, _, ct, Cent, eent, Cen, een, hCtr, one_pos.trans_le (le_max_left _ _), hct,
    fun F => ⟨_, _, one_le_mul_of_one_le_of_one_le (by norm_num) hcoeff.1, hcoeff.2.1, _,
      (le_max_left _ _).trans (le_max_left _ _), hall F⟩⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan

