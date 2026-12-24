/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Real.LogRankRounding
public import QICLean.Representation.Bell.LabelDimensionRemainder
public import QICLean.Representation.Bell.ReplicaPrevector
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualScanMeasures
public import TNLean.PEPS.AreaLaw.Scanner.Rounds.ActualTerminalPartitions
public import TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusMarginalBudget
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualSharpUpper
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualSharpLowerPrevector
import TNLean.PEPS.AreaLaw.Scanner.Statuses.StatusMarginalMoments
import TNLean.PEPS.AreaLaw.CollarEntropy.NormComparisons.ActualRoughLowerPrevector

/-!
# The sharp comparison at every actual charge point

The actual sharp upper and lower rates use the same physical state, spectral
set, supplied label sequence, augmented prevector and charge root. Their
terminal trees and weights are identical. Subtraction preserves the selected
entropy, actual energy defect and every finite-replica error explicitly.

The common replica threshold precedes the charge stage and parameter. The
result therefore applies to stages and parameters selected separately at
each replica count without taking a limit of those choices.

Source: OpenAI, *A two-dimensional area law from a global spectral gap*,
`07-comparators.tex`, lines 171--202; `08-scanner.tex`, lines 881--911,
revision `adc7f1241b42e322a6451854ab7e4b4c146bf78a`.
-/

@[expose] public section

section SharpComparisonSubtraction

namespace TNLean.PEPS.AreaLaw.Scan

/-- Scalar subtraction of the two rates for the same filtered norm.
Here `W = a * K`, `Gpre` and `Gpost` are the actual terminal-tree and uniform
band averages, `D = log d`, `Z = log z`, `Sent` is the selected auxiliary
entropy, and `δ` is the actual normalized excess mean energy. The physical
lower application uses `M = max 0 (2 * Sent + gmax)`.
The lower remainder is already divided by the replica count.
Source: `08-scanner.tex`, lines 881--902. -/
theorem sharp_comparison_subtraction
    {a W τ : ℝ} (ha : 0 < a) (hW : 0 < W) (hτ : 0 < τ)
    (Sent Gpre Gpost D Z Kmom δ M rate remUpper remLower : ℝ)
    (hlower : W / 2 *
        (2 * Sent + (1 - τ) * Gpre - 2 * τ * D -
          (3 + 1 / a) * Real.binEntropy τ - 25 * Kmom * a - δ / τ * M) -
        remLower ≤ rate)
    (hupper : rate ≤ 2 * D - Z + W / 2 * Gpost +
        6 * W * Kmom * a - W / (2 * a) * Z + remUpper) :
    2 * Sent + Gpre - Gpost ≤
      2 * (2 * D - Z) / W + τ * Gpre + 2 * τ * D +
        (3 + 1 / a) * Real.binEntropy τ + 37 * Kmom * a - Z / a +
          δ / τ * M + 2 * (remUpper + remLower) / W := by
  let loss := 2 * (2 * D - Z) / W + τ * Gpre + 2 * τ * D +
    (3 + 1 / a) * Real.binEntropy τ + 37 * Kmom * a - Z / a +
      δ / τ * M + 2 * (remUpper + remLower) / W
  change 2 * Sent + Gpre - Gpost ≤ loss
  apply (mul_le_mul_iff_left₀ (div_pos hW zero_lt_two)).mp
  apply sub_nonpos.mp
  calc
    (2 * Sent + Gpre - Gpost) * (W / 2) - loss * (W / 2) =
        (W / 2 *
          (2 * Sent + (1 - τ) * Gpre - 2 * τ * D -
            (3 + 1 / a) * Real.binEntropy τ - 25 * Kmom * a - δ / τ * M) -
          remLower) -
        (2 * D - Z + W / 2 * Gpost + 6 * W * Kmom * a -
          W / (2 * a) * Z + remUpper) := by
      dsimp only [loss]
      field_simp [ha.ne', hW.ne', hτ.ne']
      ring
    _ ≤ 0 := sub_nonpos.mpr (hlower.trans hupper)

end TNLean.PEPS.AreaLaw.Scan

end SharpComparisonSubtraction

section SharpSmallness

namespace TNLean.PEPS.AreaLaw.Scan

/-- The sharp-comparison smallness assumption gives both required moment
radius bounds. Source: OpenAI, *A two-dimensional area law from a global
spectral gap*, Proposition 9.2, `08-scanner.tex`, lines 386–390, and
Proposition 8.1, `07-comparators.tex`, sharp-comparison clause, revision
`adc7f1241b42e322a6451854ab7e4b4c146bf78a`. -/
theorem sharpSmallness_le_moment_radius {B a c₀ : ℝ}
    (hB : 1 ≤ B) (hsmall : a * Real.sqrt B ≤ min c₀ 1 / 10) :
    10 * a ≤ c₀ / Real.sqrt B ∧ 10 * a ≤ 1 := by
  have hsqrt : 0 < Real.sqrt B := Real.sqrt_pos.mpr (zero_lt_one.trans_le hB)
  have hprod : 10 * a * Real.sqrt B ≤ min c₀ 1 := by linarith only [hsmall]
  exact ⟨(le_div_iff₀ hsqrt).mpr (hprod.trans (min_le_left _ _)),
    ((le_div_iff₀ hsqrt).mpr (hprod.trans (min_le_right _ _))).trans
      ((div_le_one hsqrt).mpr (Real.one_le_sqrt.mpr hB))⟩

end TNLean.PEPS.AreaLaw.Scan

end SharpSmallness

section SuppliedTargetNormAttachment

open scoped Matrix.Norms.L2Operator

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter

open ManyBody (IsGapped groundSpace PlaneInteraction ambientDepth supDist)
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

open ManyBody (AdmissibleSupport ambientDilation planeDomainGraph)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open ActualTerminals SpectralFilter

open Classical in
/-- Three uniform norm estimates attach to the same supplied physical data.
The source radius smallness gives the rough estimate; the two sharp estimates
add precisely the source marginal smallness condition. The selected rough upper
estimate is retained separately when this theorem is applied at the selected point.
Source: Proposition 9.2, `08-scanner.tex`, lines 349–397. -/
theorem exists_suppliedTarget_actualCharge_norm_bounds
    {q : ℕ} [NeZero q] (hq : 1 ≤ q) (R : ℕ) {Cr : ℝ} (hCr : 0 < Cr) :
    ∃ CB : ℝ, 0 < CB ∧
      ∀ (Λ T : Finset (ℤ × ℤ)) [LinearOrder (AdmissibleSupport Λ R)]
        (hT : T.Nonempty) (S : CollarScan ↥Λ (AdmissibleSupport Λ R)),
        S.graph = planeDomainGraph Λ →
        S.depth = (fun x ↦ ambientDepth T hT x.val) →
        (∀ i, S.anchor i ∈ i.val) →
        ∀ (hm : 0 < S.m) (hM : 0 < S.M), 0 < S.K →
        ∀ L : ℕ, 2 ≤ S.n →
        S.r₀ = ⌈Cr * Real.log (S.n : ℝ) ^ 2⌉₊ →
        S.r₀ ≤ S.D → 1 ≤ S.D → 4 * S.D ≤ S.m → 8 * S.K * S.m ≤ L →
        (∀ j : ℕ, 1 ≤ j → j ≤ L →
          (ambientDilation T j \ ambientDilation T (j - 1)).card ≤ S.n) →
        (∀ t ∈ T, ∀ z ∈ ManyBody.boundaryEndpoints Λ S.A,
          ((2 * L + 10 * S.r₀ : ℕ) : ℤ) < (supDist t z : ℤ)) →
        let B := CB * ((S.n : ℝ) * S.D * Real.log (S.n : ℝ) ^ 12)
        1 ≤ B ∧
          ∀ {J Δ : ℝ} (h : PlaneInteraction Λ q R) (_ : ∀ X, (h.term X).IsHermitian)
              (_ : ∀ X, ‖h.term X‖ ≤ J) (Ω : EuclideanSpace ℂ (↥Λ → Fin q)),
            0 < Δ → ‖Ω‖ = 1 →
            let g := Δ / positiveNormalization 1 (Δ / 2) J
            let C₀ := 512 * Real.exp 1 * (2 / g)
            let c₀ := 1 / (32 * Real.sqrt (1 + 2 / g))
            ∀ (e : ℝ) (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)),
              ‖Ωt‖ = 1 → IsGapped (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e (g / 2) →
              groundSpace (∑ i, S.truncatedEnergyTerm h Ω J Δ L i) e = Submodule.span ℂ {Ωt} →
              let X := S.A.filter fun x ↦ x.val ∈ T
              let β := fun _ : ↥Λ ↦ Fin q
              ∀ (E : Finset (ManyBody.RegionConfig β X)) (hd : 0 < E.card),
              letI : NeZero E.card := ⟨Nat.ne_of_gt hd⟩
              let d := E.card
              let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
                (ManyBody.cutEquiv β X) Ωt
              let z := Matrix.IsHermitian.spectralRestrictionMass
                (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E
              0 < z →
              let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
                compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
              let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ
                (star ψ))) (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
              ∀ ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)),
              (∀ k : ℕ, 0 < k →
                let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
                  globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
                ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) →
              (∀ᶠ k : ℕ in atTop,
                (2 * (((k + 1) ^ (d ^ 2) : ℕ) : ℝ))⁻¹ ≤
                  ‖WithLp.toLp 2
                    (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
                      (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
                      labelProj (copyPerm (Fin d) k) (ell k)) *ᵥ
                      (fun x : (Fin k → ManyBody.ComplConfig β X) ×
                        (Fin k → Fin d) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) →
              Asymptotics.IsLittleO atTop
                (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent)
                (fun k : ℕ ↦ (k : ℝ)) →
              let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
              let energy := S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)
              let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
                replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
              let σ := terminalPartition S (S.n * S.m)
              let Q := fun j band ↦ receiving (σ j band) false
              let Y := fun j band ↦ middle (σ j band)
              let gpre := fun j band ↦ ManyBody.regionEntropy Ωt (Q j band) +
                ManyBody.regionEntropy Ωt (Q j band ∪ Y j band)ᶜ -
                  ManyBody.regionEntropy Ωt (Y j band)
              let gpost := fun j band ↦
                ManyBody.regionEntropy Ωt (positiveNear S.depth (σ j band)) +
                  ManyBody.regionEntropy Ωt (positiveNearMiddle S.depth (σ j band)) -
                    ManyBody.regionEntropy Ωt (middle (σ j band))
              let gaps := (Finset.univ :
                Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image
                  (fun j ↦ gpre j.1 j.2)
              let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
              ∀ W : ℝ, 1 ≤ W →
              let a := W / (S.K : ℝ)
              a * (S.r₀ : ℝ) ^ 2 ≤ 1 / 2 →
              (∃ cR CfR : ℝ, 0 ≤ cR ∧ 0 ≤ CfR ∧
                Tendsto (roughLowerRemainderAtWeight S.K a cR CfR ell Sent)
                  atTop (𝓝 0) ∧
                ∀ k : ℕ, 0 < k → ∀ (s : Fin (S.n * S.m)) (p : ℝ),
                  let D := S.actualChargeData hm hM s.val
                  let Nsq := Transport.filteredNormSq (D.rootPath dims (a / 2) k p) (pre k)
                  let μ := (S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy k p
                  let defect := (μ - e) / (g / 2)
                  ‖WithLp.toLp 2
                    (Transport.filteredVector (D.rootPath dims (a / 2) k p) (pre k))‖ = 1 ∧
                  0 < Nsq ∧ 0 ≤ defect ∧
                  ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                    (W / 4) *
                        (4 * Sent - 6 * (τ * Real.log (d : ℝ) + Real.binEntropy τ / a) -
                          3 * (defect / τ) * max 0 (2 * Sent)) -
                        roughLowerRemainderAtWeight S.K a cR CfR ell Sent k ≤
                          -Real.log Nsq / (k : ℝ)) ∧
              (a * Real.sqrt B ≤ min c₀ 1 / 10 →
                ∃ cU cL CfL : ℝ, 0 ≤ cU ∧ 0 ≤ cL ∧ 0 ≤ CfL ∧
                  Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
                  Tendsto (sharpLowerRemainder a cL CfL ell Sent) atTop (𝓝 0) ∧
                  ∀ᶠ k : ℕ in atTop, ∀ (s : Fin (S.n * S.m)) (p : ℝ),
                    let D := S.actualChargeData hm hM s.val
                    let tree := (D.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
                      (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
                    let Nsq := Transport.filteredNormSq (D.rootPath dims (a / 2) k p) (pre k)
                    let μ :=
                      (S.actualChargeScanRound hm hM s.val dims energy a pre).meanEnergy k p
                    let defect := (μ - e) / (g / 2)
                    0 < Nsq ∧
                    -Real.log Nsq / (k : ℝ) ≤
                      2 * Real.log (d : ℝ) - Real.log z +
                        (a / 2) * (∑ band, ∑ j, tree.weight j * gpost j band) +
                          6 * (S.K : ℝ) * (C₀ * B) * a ^ 2 -
                            (S.K : ℝ) / 2 * Real.log z +
                              Real.bellOverlapRemainder d cU S.K k ∧
                    ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
                      let rate := fun band ↦ 2 * Sent +
                        (1 - τ) * (∑ j, tree.weight j * gpre j band) -
                          τ * (2 * Real.log (d : ℝ)) -
                          (3 + 1 / a) * Real.binEntropy τ - 25 * (C₀ * B) * a
                      (a / 2) * (∑ band,
                        (rate band - defect / τ * max 0 (2 * Sent + gmax) -
                          sharpLowerRemainder a cL CfL ell Sent k)) ≤
                            -Real.log Nsq / (k : ℝ)) := by
  obtain ⟨CB, hCB, hmoments⟩ := exists_suppliedTarget_statusMarginal_moment_bounds hq R hCr.le
  refine ⟨CB, hCB, ?_⟩
  intro Λ T _ hT S hgraph hdepth hanchor hm hM hK L hn hradius hr hDpos hD hL hrows hclear B
  obtain ⟨hB, hmom⟩ := hmoments Λ T hT S hgraph hdepth hanchor L hn hradius
    hr hDpos hD hL hrows hclear
  refine ⟨hB, ?_⟩
  intro J Δ h hh hhJ Ω hΔ hΩ g C₀ c₀ e Ωt hΩt hgapt hspant X β E hd d ΩX z hz ψ Sent ell
    hpre hmass hdim dims energy pre σ Q Y gpre gpost gaps gmax W hW a haradius
  obtain ⟨hC₀, hc₀, hmomBound⟩ := hmom h hh hhJ Ω hΔ hΩ e Ωt hΩt hgapt hspant
  have hPt := hgapt.posSemidef_sub_smul_one
      (S.isHermitian_sum_truncatedEnergyTerm h hh hhJ Ω hΔ hΩ L)
    hΩt hspant
  have hgap : 0 < g / 2 := half_pos (div_pos hΔ (positiveNormalization_pos 1 (Δ / 2) J))
  have ha : 0 < a := div_pos (lt_of_lt_of_le zero_lt_one hW) (Nat.cast_pos.mpr hK)
  have hr₀ : 1 ≤ S.r₀ := hradius.symm ▸ Nat.one_le_ceil_iff.mpr
    (mul_pos hCr (sq_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1 < S.n from hn)))))
  have haHalf : a ≤ 1 / 2 :=
    (le_mul_of_one_le_right ha.le (one_le_pow₀ (by exact_mod_cast hr₀))).trans haradius
  let : NeZero d := NeZero.of_pos hd
  obtain ⟨cR, CfR, hcR, hCfR, hrough⟩ :=
    exists_actualScan_suppliedPrevector_rough_lower_of_weight
      (Λ := Λ) (q := q) (d := d) (R := R) (J := J) S.K a ha haHalf
  obtain ⟨hlimR, hlowerR⟩ := hrough S rfl hm hM h hh hhJ Ω Δ L Ωt e (g / 2)
    hΩt hPt hgap ell Sent hpre hdim
  refine ⟨⟨cR, CfR, hcR, hCfR, hlimR, fun k hk s p ↦ ?_⟩, ?_⟩
  · simpa only [show a * (S.K : ℝ) = W from
      div_mul_cancel₀ W (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK))] using (hlowerR k hk s p).2
  · intro hsharp
    obtain ⟨har10, haone10⟩ := sharpSmallness_le_moment_radius hB hsharp
    obtain ⟨cU, hcU, hlimU, hupper⟩ :=
      eventually_actualScan_suppliedPrevector_sharp_upper hT S hdepth hm hM
        a (C₀ * B) (c₀ / Real.sqrt B) ha
        (by linarith only [har10, ha]) (by linarith only [haone10, ha])
        L hL Ωt hΩt E ell hmomBound hz hmass
    obtain ⟨cL, CfL, hcL, hCfL, hlimL, hlowerL⟩ :=
      exists_actualScan_suppliedPrevector_sharp_lower S hm hM h hh hhJ Ω Δ L Ωt e (g / 2)
        hΩt hPt hgap a (C₀ * B) (c₀ / Real.sqrt B) ha har10 haone10
        (mul_nonneg hC₀.le (zero_le_one.trans hB)) ell Sent hpre hdim hmomBound
    refine ⟨cU, cL, CfL, hcU, hcL, hCfL, hlimU, hlimL, ?_⟩
    filter_upwards [hupper, eventually_gt_atTop (0 : ℕ)] with k hu hk
    intro s p
    exact ⟨(hu s.val (Nat.succ_le_of_lt s.isLt) p).2.1,
      (hu s.val (Nat.succ_le_of_lt s.isLt) p).2.2, (hlowerL k hk s p).2.2.2.2⟩

end TNLean.PEPS.AreaLaw.Scan.CollarScan

end

end SuppliedTargetNormAttachment

open scoped Matrix.Norms.L2Operator

noncomputable section

open Matrix TensorPower TensorPower.ReplicaTransport PermutationRepresentation Filter
open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
  Matrix.Norms.L2Operator Topology

open ManyBody (AdmissibleSupport PlaneInteraction ambientDepth)

namespace TNLean.PEPS.AreaLaw.Scan.CollarScan

open ActualTerminals

open Classical in
/-- Subtract the two actual rates at the same charge point, retaining the
literal terminal-tree weights. The selected auxiliary entropy is that of the
same compressed typical state used by the mass and label-dimension premises.
Only the physical gap, moments and existing prevector conclusions are supplied;
no norm comparison or bound on the actual defect is assumed.
The auxiliary nonzero-dimension instance follows from the positive spectral
mass and is supplied explicitly to type the actual sphere-valued scan rounds.
Source: `08-scanner.tex`, lines 881--911. -/
theorem eventually_actualCharge_suppliedPrevector_sharp_comparison
    {Λ T : Finset (ℤ × ℤ)} {q R : ℕ} {J : ℝ} [NeZero q]
    [LinearOrder (AdmissibleSupport Λ R)] (hT : T.Nonempty)
    (S : CollarScan ↥Λ (AdmissibleSupport Λ R))
    (hdepth : S.depth = fun x ↦ ambientDepth T hT x.val)
    (hm : 0 < S.m) (hM : 0 < S.M) (hKpos : 0 < S.K)
    (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian) (hhJ : ∀ X, ‖h.term X‖ ≤ J)
        (Ω : EuclideanSpace ℂ (↥Λ → Fin q)) (Δ : ℝ)
    (L : ℕ) (hL : 8 * S.K * S.m ≤ L)
    (Ωt : EuclideanSpace ℂ (↥Λ → Fin q)) (e₀ gap : ℝ) (hΩt : ‖Ωt‖ = 1)
    (hgap : ((∑ i, S.truncatedEnergyTerm h Ω J Δ L i) - (e₀ : ℂ) • 1 -
      (gap : ℂ) • (1 - vecMulVec Ωt.ofLp (star Ωt.ofLp))).PosSemidef)
    (hgap_pos : 0 < gap)
    (a Kmom rMom : ℝ) (ha : 0 < a) (har : 10 * a ≤ rMom)
    (haone : 10 * a ≤ 1) (hKmom : 0 ≤ Kmom)
    (E : Finset (ManyBody.RegionConfig (fun _ : ↥Λ ↦ Fin q)
      (S.A.filter fun x ↦ x.val ∈ T)))
    [NeZero E.card]
    (ell : (k : ℕ) → IrrepLabel (Equiv.Perm (Fin k)))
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
    let X := S.A.filter fun x ↦ x.val ∈ T
    let β := fun _ : ↥Λ ↦ Fin q
    let ΩX := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      (ManyBody.cutEquiv β X) Ωt
    let z := Matrix.IsHermitian.spectralRestrictionMass
      (posSemidef_vecMulVec_self_star ΩX).partialTraceRight.isHermitian E
    0 < z →
    let d := E.card
    let ψ : ManyBody.ComplConfig β X × Fin d → ℂ := fun x ↦
      compressedTypicalPureState ΩX E ((Finset.equivFin E).symm x.2, x.1)
    let Sent := vonNeumannEntropy (Matrix.partialTraceLeft (Matrix.vecMulVec ψ (star ψ)))
      (Matrix.posSemidef_vecMulVec_self_star ψ).partialTraceLeft.isHermitian
    (∀ k : ℕ, 0 < k →
      let ξ := WithLp.toLp 2 (replicaPrevector Ωt d k (ell k) ∘
        globalReplicaCopiesEquiv β (Fin d) (Fin d) k)
      ξ ≠ 0 ∧ ‖ξ‖ ≤ 1) →
    (∀ᶠ k : ℕ in atTop,
      (2 * (((k + 1) ^ (d ^ 2) : ℕ) : ℝ))⁻¹ ≤
        ‖WithLp.toLp 2
          (((1 : Matrix (Fin k → ManyBody.ComplConfig β X)
            (Fin k → ManyBody.ComplConfig β X) ℂ) ⊗ₖ
            labelProj (copyPerm (Fin d) k) (ell k)) *ᵥ
            (fun x : (Fin k → ManyBody.ComplConfig β X) ×
              (Fin k → Fin d) ↦ ∏ i, ψ (x.1 i, x.2 i)))‖ ^ 2) →
    Asymptotics.IsLittleO atTop
      (fun k : ℕ ↦ Real.log (ell k).dim - (k : ℝ) * Sent)
      (fun k : ℕ ↦ (k : ℝ)) →
    let dims := augmentedDimensions (V := ↥Λ) q (fun _ ↦ d)
    let pre : (k : ℕ) → Config k (fun v ↦ Fin (dims v)) → ℂ := fun k ↦
      replicaPrevector Ωt d k (ell k) ∘ augmentedSumReplicaCopiesEquiv q d k
    let σ := terminalPartition S (S.n * S.m)
    let Q := fun j g ↦ receiving (σ j g) false
    let Y := fun j g ↦ middle (σ j g)
    let gpre := fun j g ↦
      ManyBody.regionEntropy Ωt (Q j g) +
        ManyBody.regionEntropy Ωt (Q j g ∪ Y j g)ᶜ -
        ManyBody.regionEntropy Ωt (Y j g)
    let gpost := fun j g ↦
      ManyBody.regionEntropy Ωt (positiveNear S.depth (σ j g)) +
        ManyBody.regionEntropy Ωt (positiveNearMiddle S.depth (σ j g)) -
        ManyBody.regionEntropy Ωt (middle (σ j g))
    let gaps := (Finset.univ :
      Finset (terminalFamily S.K S.m S.M (S.n * S.m) × Fin S.K)).image
        (fun j ↦ gpre j.1 j.2)
    let gmax := (insert (0 : ℝ) gaps).max' (Finset.insert_nonempty _ _)
    let W := a * (S.K : ℝ)
    ∃ cU cL Cf : ℝ, 0 ≤ cU ∧ 0 ≤ cL ∧ 0 ≤ Cf ∧
      Tendsto (Real.bellOverlapRemainder d cU S.K) atTop (𝓝 0) ∧
      Tendsto (sharpLowerRemainder a cL Cf ell Sent) atTop (𝓝 0) ∧
      ∀ᶠ k : ℕ in atTop, ∀ (s : Fin (S.n * S.m)) (p : ℝ),
        let D := S.actualChargeData hm hM s.val
        let tree := (D.tree (Set.projIcc (0 : ℝ) 1 zero_le_one p)).map
          (chargeTerminalIndex S.K S.m S.M (S.n * S.m) s)
        let Gpre := (∑ g, ∑ j, tree.weight j * gpre j g) / (S.K : ℝ)
        let Gpost := (∑ g, ∑ j, tree.weight j * gpost j g) / (S.K : ℝ)
        let μ := (S.actualChargeScanRound hm hM s.val dims
          (S.actualEnergyTerms h Ω J Δ L (fun _ ↦ d)) a pre).meanEnergy k p
        let δ := (μ - e₀) / gap
        0 < Transport.filteredNormSq (D.rootPath dims (a / 2) k p) (pre k) ∧
          0 ≤ δ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 →
            2 * Sent + Gpre - Gpost ≤
              2 * (2 * Real.log (d : ℝ) - Real.log z) / W +
                τ * Gpre + 2 * τ * Real.log (d : ℝ) +
                (3 + 1 / a) * Real.binEntropy τ + 37 * Kmom * a - Real.log z / a +
                δ / τ * max 0 (2 * Sent + gmax) +
                2 * Real.bellOverlapRemainder d cU S.K k / W +
                  sharpLowerRemainder a cL Cf ell Sent k := by
  classical
  intro X β ΩX z hz d ψ Sent hpre hmass hdim dims pre σ Q Y gpre gpost gaps gmax W
  have har6 : 6 * a ≤ rMom := (show 6 * a ≤ 10 * a by linarith).trans har
  have haone6 : 6 * a ≤ 1 := (show 6 * a ≤ 10 * a by linarith).trans haone
  obtain ⟨cU, hcU, hlimU, hupper⟩ :=
    eventually_actualScan_suppliedPrevector_sharp_upper hT S hdepth hm hM
      a Kmom rMom ha har6 haone6 L hL Ωt hΩt E ell hmom hz hmass
  obtain ⟨cL, Cf, hcL, hCf, hlimL, hlower⟩ :=
    exists_actualScan_suppliedPrevector_sharp_lower S hm hM h hh hhJ Ω Δ L Ωt e₀ gap
      hΩt hgap hgap_pos a Kmom rMom ha har haone hKmom ell Sent hpre hdim hmom
  have hKr : (0 : ℝ) < S.K := Nat.cast_pos.mpr hKpos
  have hW : 0 < W := mul_pos ha hKr
  refine ⟨cU, cL, Cf, hcU, hcL, hCf, hlimU, hlimL, ?_⟩
  filter_upwards [hupper, eventually_gt_atTop 0] with k hupperK hk
  intro s p D tree Gpre Gpost μ δ
  have hs : s.val + 1 ≤ S.n * S.m := Nat.succ_le_of_lt s.isLt
  obtain ⟨hN, hU⟩ := (hupperK s.val hs p).2
  obtain ⟨_, _, hδ, hLower⟩ := (hlower k hk s p).2
  refine ⟨hN, hδ, ?_⟩
  intro τ hτ hτhalf
  have hpreSum : (∑ g, ∑ j, tree.weight j * gpre j g) = (S.K : ℝ) * Gpre :=
    (mul_div_cancel₀ _ hKr.ne').symm
  have hpostSum : (∑ g, ∑ j, tree.weight j * gpost j g) = (S.K : ℝ) * Gpost :=
    (mul_div_cancel₀ _ hKr.ne').symm
  let rate := -Real.log (Transport.filteredNormSq (D.rootPath dims (a / 2) k p) (pre k)) /
    (k : ℝ)
  let rU := Real.bellOverlapRemainder d cU S.K k
  let rL := sharpLowerRemainder a cL Cf ell Sent k
  have hupperRate : rate ≤ 2 * Real.log (d : ℝ) - Real.log z + W / 2 * Gpost +
      6 * W * Kmom * a - W / (2 * a) * Real.log z + rU := by
    have hcoeff : W / (2 * a) = (S.K : ℝ) / 2 := by
      dsimp only [W]
      field_simp [ha.ne']
    change rate ≤ 2 * Real.log (d : ℝ) - Real.log z +
      (a / 2) * (∑ g, ∑ j, tree.weight j * gpost j g) +
        6 * (S.K : ℝ) * Kmom * a ^ 2 - (S.K : ℝ) / 2 * Real.log z + rU at hU
    rw [hpostSum] at hU
    rw [hcoeff]
    convert hU using 1
    dsimp only [W]
    ring
  have hlowerRate : W / 2 *
      (2 * Sent + (1 - τ) * Gpre - 2 * τ * Real.log (d : ℝ) -
        (3 + 1 / a) * Real.binEntropy τ - 25 * Kmom * a -
          δ / τ * max 0 (2 * Sent + gmax)) - W / 2 * rL ≤ rate := by
    have hLowerτ := hLower τ hτ hτhalf
    change (a / 2) * (∑ g,
      (2 * Sent + (1 - τ) * (∑ j, tree.weight j * gpre j g) -
        τ * (2 * Real.log (d : ℝ)) - (3 + 1 / a) * Real.binEntropy τ -
          25 * Kmom * a - δ / τ * max 0 (2 * Sent + gmax) - rL)) ≤ rate at hLowerτ
    convert hLowerτ using 1
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hpreSum]
    dsimp only [W]
    ring
  have hcompare := sharp_comparison_subtraction ha hW hτ Sent Gpre Gpost
    (Real.log (d : ℝ)) (Real.log z) Kmom δ (max 0 (2 * Sent + gmax))
    rate rU (W / 2 * rL) hlowerRate hupperRate
  have hremainders : 2 * (rU + W / 2 * rL) / W = 2 * rU / W + rL := by
    field_simp [hW.ne']
  simpa only [hremainders, rU, rL, add_assoc] using hcompare

end TNLean.PEPS.AreaLaw.Scan.CollarScan
