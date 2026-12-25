/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.QueryProgram.EnergyTreeProgram
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.IntervalTrimming.AdjacentIntervalMerge
import QICLean.Probability.Measurable.FiniteFamilyImageProjection
import QICLean.Probability.Measurable.ViableSubspaceTensorProjectionMeasurable
import QICLean.Probability.Sampling.ViableSubspaceMinimum
import QICLean.Probability.Sampling.ViableSubspaceBootstrap
import QICLean.Spectral.LowEnergy.Coordinates
import Mathlib.MeasureTheory.Function.Floor
import TNLean.MPS.AreaLaw.LowEnergyAlgorithm.ImprovingFamily.SoftLDTreeAsymptotics

/-!
# The energy estimates along the merge tree are correct with high probability

For the merge tree of `EnergyTreeProgram`, the event that every space of the tree contains the
target states of its interval up to `3 / 200`, and that every integer estimate is within `5` of the
least energy of its interval, fails with probability at most `(L - 1) β` as soon as one step fails
with probability at most `β` on correct inputs. The two properties support each other: correct
estimates make `Generate` return operators that improve viability, and viable spaces make the next
estimate correct. This is the induction in the proofs of ALVV, arXiv:1602.08828v2, Theorems
`t:alg1` and `t:alg2`, lines 1777–1878.

## Main results

* `TNLean.MPS.AreaLaw.ALVV.IsSoftLDIntervalWordFamily.isViable_ground_image`
* `TNLean.MPS.AreaLaw.ALVV.isIntegerEnergyEstimate_oracleTreeEnergy`
* `TNLean.MPS.AreaLaw.ALVV.energyTree_joint_failure_le`
-/

public section

open ManyBody (interval)
open MeasureTheory
open scoped ENNReal MatrixOrder ComplexOrder

namespace TNLean.MPS.AreaLaw.ALVV

open TNLean.MPS.AreaLaw

variable {L q : ℕ} {Φ : ManyBody.BondInteraction L q} {h0 : ∀ i, 0 ≤ Φ.term i} {w etaLD : ℝ}

/-- One application of a family returned by `Generate` turns a space that is viable up to `3 / 100`
for the states of energy at most `η` above the least one into a space that is viable up to
`1 / 1000` for the ground space. Supporting ALVV, arXiv:1602.08828v2, Theorem
`t:aisgaplessefficient`, lines 1424–1437. -/
theorem IsSoftLDIntervalWordFamily.isViable_ground_image {hq : 2 ≤ q} {p r n : ℕ}
    {F : Fin n → Matrix (interval L p r → Fin q) (interval L p r → Fin q) ℂ}
    (hF : IsSoftLDIntervalWordFamily hq w etaLD p r Φ h0 F) (hw : 0 < w) {eta : ℝ}
    (heta : 3 * w ≤ eta) (hetaLD : eta ≤ etaLD)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)))
    (hW : let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hH : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ interval L p r} → Fin q)) (3 / 100) W
        ((Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues
          (minEigenvalue hH + eta)).map
            (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap)) :
    let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    let hH : Φ.hamiltonian.IsHermitian :=
      (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
    Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ interval L p r} → Fin q)) (1 / 1000)
      (⨆ i, W.map (wordFamily (fun j ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (F j)) 1 i).toLinearMap)
      ((Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH)).map
        (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap) := by
  intro config hH
  let G := fun x : ℝ ↦ Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues
    (minEigenvalue hH + x)
  let Tm := Entropy.regionTensorCoordinates q (interval L p r)
  obtain ⟨Thi, Tlo, Delta, hDelta, -, hupper, hlower, htrade, himprove⟩ :=
    hF eta (by linarith only [heta, hw]) hetaLD
  have hWThi : Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ interval L p r} → Fin q))
      (1 / 10) W (Thi.map Tm.toLinearEquiv.toLinearMap) :=
    (Submodule.IsCloseTo.trans hW ((Submodule.isCloseTo_map_iff Tm).mpr hupper)
      (by norm_num)).of_le (by norm_num)
  have hone := himprove 1 W (1 / 10) hWThi (by norm_num)
  have hD : Delta ≤ 1 / 100000 := by
    refine le_trans ?_ htrade.le
    refine le_mul_of_one_le_left hDelta (one_le_pow₀ ?_)
    exact_mod_cast (by decide : 1 ≤ 2).trans (softLDTree_parameter_summary (L := L) hq hw
      (by linarith only [hw, heta, hetaLD])).2.2.1
  rw [iSup_map_wordFamily]
  refine Submodule.IsViable.of_target_le ?_
    (Submodule.map_mono (Submodule.spectralSpanLE_mono_cutoff _ _
      (show minEigenvalue hH ≤ minEigenvalue hH + (eta - 3 * w) by linarith only [heta])))
  refine (Submodule.IsCloseTo.trans hone ((Submodule.isCloseTo_map_iff Tm).mpr hlower)
    (by positivity)).of_le ?_
  rw [show Delta ^ 1 / (1 - 1 / 10 : ℝ) ^ 2 = 100 / 81 * Delta by ring]
  linarith only [hD]

variable {o : {ι : Type} → ALVVQuery L q ι → ι} {D Bop d b : ℕ}

/-- **One step of the energy estimate.** If the sum `e` of the estimates of the two halves is within
`10` of the least energy of the interval, and the tensor product `W` of their spaces is viable up
to `3 / 100` for the states of energy at most `η` above the least one, then the new estimate is
correct. ALVV, arXiv:1602.08828v2, Figure `fig:algo1`, lines 1628–1632. -/
theorem isIntegerEnergyEstimate_oracleTreeEnergy [NeZero q] (ho : ALVVQuery.IsValidOracle o)
    (hq : 2 ≤ q) (h1 : ∀ i, Φ.term i ≤ 1) (hw : 0 < w)
    (hD : softLDGenerateCount q w etaLD ≤ D) (hB : softLDGenerateMPOBond L q w etaLD ≤ Bop)
    (J : LongIntervalIndex L 1) {e : ℤ}
    (he : |regionalEnergy J.property.1 J.property.2.1 h0 - (e : ℝ)| ≤ 10) {eta : ℝ}
    (heta : 3 * w ≤ eta) (hetaLD : eta ≤ etaLD)
    (W : Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
    (hW : let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hH : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      Submodule.IsViable (F := EuclideanSpace ℂ ({v // v ∉ interval L J.val.1 J.val.2} → Fin q))
        (3 / 100) W ((Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues
          (minEigenvalue hH + eta)).map (Entropy.regionTensorCoordinates q
            (interval L J.val.1 J.val.2)).toLinearEquiv.toLinearMap)) :
    IsIntegerEnergyEstimate J.property.1 J.property.2.1 h0
      (oracleTreeEnergy o hq Φ h0 w etaLD D Bop d b J e W) := by
  obtain ⟨-, -, -, hgen⟩ := ho.generateMPOFamily J.val.1 J.val.2 (by have := J.property; omega)
    J.property.2.1 hq Φ h0 w etaLD e D Bop (regionalEnergyMPOBond L q) hw
    (by linarith only [hw, heta, hetaLD]) h1 hD hB le_rfl
  obtain ⟨hF, hZ⟩ := hgen he
  exact IsRegionalEnergyOperator.isIntegerEnergyEstimate_floor h0 h1 hZ he _
    (hF.isViable_ground_image hw heta hetaLD W hW)
    fun hV ↦ ho.compressedEnergy _ _ _ _ _ _ _ _ _ hZ.isHermitian hV

/-- The new estimate is a Borel function of the tensor product of the two spaces. -/
theorem measurable_oracleTreeEnergy (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    {X : Type*} [MeasurableSpace X] (J : LongIntervalIndex L 1) (e : ℤ)
    (W : X → Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
    (hW : Measurable (fun x ↦ (Matrix.toEuclideanCLM
      (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm (W x).starProjection)) :
    Measurable (fun x ↦ oracleTreeEnergy o hq Φ h0 w etaLD D Bop d b J e (W x)) := by
  obtain ⟨f, hf, h⟩ := ho.measurable_compressedEnergy J.val.1 J.val.2 J.property.1 J.property.2.1
    (D * (d * d)) (energyEstimateBond D Bop d b) (regionalEnergyMPOBond L q)
    (oracleGenerate o hq Φ h0 w etaLD D Bop J e).2
  simp only [oracleTreeEnergy, h]
  exact Int.measurable_floor.comp (measurable_const.add
    (hf.comp (Matrix.measurable_projectionMatrix_iSup_map _ W hW)))

/-- **Failure probability of the merge tree with energy estimates.** Suppose that the spaces of the
tree have dimension at most `d`, and that on every interval of two or more sites the new space
fails to be viable up to `3 / 200` for its target with probability at most `β`, whenever the two
spaces it comes from are viable for theirs and the family used improves viability. Then all spaces
are viable for their targets and all energy estimates are correct, except with probability
`(L - 1) β`.
ALVV, arXiv:1602.08828v2, Theorems `t:alg1` and `t:alg2`, lines 1777–1878. -/
theorem energyTree_joint_failure_le [NeZero q] (ho : ALVVQuery.IsValidOracle o) (hq : 2 ≤ q)
    (h1 : ∀ i, Φ.term i ≤ 1) (hw : 0 < w)
    (hD : softLDGenerateCount q w etaLD ≤ D) (hB : softLDGenerateMPOBond L q w etaLD ≤ Bop)
    {Ω : Fin (L + 1) × Fin (L + 1) → Type*} [∀ I, MeasurableSpace (Ω I)]
    (μ : ∀ I, Measure (Ω I)) [∀ I, IsProbabilityMeasure (μ I)]
    (space : ∀ J : LongIntervalIndex L 1, ℤ →
      Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)) → Ω J.coordinate →
      Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q)))
    (hspace : ∀ (J : LongIntervalIndex L 1) (e : ℤ)
      (W : (∀ I, Ω I) → Submodule ℂ (EuclideanSpace ℂ (interval L J.val.1 J.val.2 → Fin q))),
      Measurable (fun U ↦ (Matrix.toEuclideanCLM
        (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm (W U).starProjection) →
      Measurable (fun x : (∀ I, Ω I) × Ω J.coordinate ↦
        (Matrix.toEuclideanCLM (n := interval L J.val.1 J.val.2 → Fin q) (𝕜 := ℂ)).symm
          (space J e (W x.1) x.2).starProjection))
    (target : ℕ → ℕ → Submodule ℂ (EuclideanSpace ℂ (Fin L → Fin q)))
    (htarget : let _ : Nonempty (Fin L → Fin q) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
      let hH : Φ.hamiltonian.IsHermitian :=
        (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
      ∀ J : LongIntervalIndex L 1, ∃ eta : ℝ, 3 * w ≤ eta ∧ eta ≤ etaLD ∧
        ∀ x y : ℕ, (x, y) = (J.val.1, J.val.1 + (J.val.2 - J.val.1) / 2) ∨
          (x, y) = (J.val.1 + (J.val.2 - J.val.1) / 2, J.val.2) →
          Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues (minEigenvalue hH + eta) ≤
            target x y)
    (hdim : ∀ (U : ∀ I, Ω I) (p r : ℕ), p ≤ r → r ≤ L → Module.finrank ℂ
      (energyIntervalTree le_rfl space (oracleTreeEnergy o hq Φ h0 w etaLD D Bop d b) U p r).1 ≤ d)
    (beta : ℝ≥0∞)
    (hnode : ∀ (J : LongIntervalIndex L 1) (e : ℤ),
      IsSoftLDIntervalWordFamily hq w etaLD J.val.1 J.val.2 Φ h0
        (oracleGenerate o hq Φ h0 w etaLD D Bop J e).1.2 →
      ∀ (S₁ : Submodule ℂ (EuclideanSpace ℂ
          (interval L J.val.1 (J.val.1 + (J.val.2 - J.val.1) / 2) → Fin q)))
        (S₂ : Submodule ℂ (EuclideanSpace ℂ
          (interval L (J.val.1 + (J.val.2 - J.val.1) / 2) J.val.2 → Fin q))),
        Submodule.IsViable (3 / 200 : ℝ) S₁ ((target J.val.1
          (J.val.1 + (J.val.2 - J.val.1) / 2)).map (Entropy.regionTensorCoordinates q
            (interval L _ _)).toLinearEquiv.toLinearMap) →
        Submodule.IsViable (3 / 200 : ℝ) S₂ ((target
          (J.val.1 + (J.val.2 - J.val.1) / 2) J.val.2).map (Entropy.regionTensorCoordinates q
            (interval L _ _)).toLinearEquiv.toLinearMap) →
        Module.finrank ℂ S₁ ≤ d → Module.finrank ℂ S₂ ≤ d →
        μ J.coordinate {v | ¬Submodule.IsViable (3 / 200 : ℝ)
          (space J e (adjacentIntervalMerge L q J.val.1 (J.val.1 + (J.val.2 - J.val.1) / 2)
            J.val.2 (by omega) (by have := J.property; omega) S₁ S₂) v)
          ((target J.val.1 J.val.2).map (Entropy.regionTensorCoordinates q
            (interval L _ _)).toLinearEquiv.toLinearMap)} ≤ beta) :
    ∃ Good : Set (∀ I, Ω I), MeasurableSet Good ∧
      Measure.pi μ Goodᶜ ≤ ((L - 1 : ℕ) : ℝ≥0∞) * beta ∧
      ∀ U ∈ Good, Submodule.IsViable (3 / 200 : ℝ)
        (energyIntervalTree le_rfl space (oracleTreeEnergy o hq Φ h0 w etaLD D Bop d b) U 0 L).1
        ((target 0 L).map
          (Entropy.regionTensorCoordinates q (interval L 0 L)).toLinearEquiv.toLinearMap) := by
  let P : ∀ p r : ℕ, Submodule ℂ (EuclideanSpace ℂ (interval L p r → Fin q)) → ℤ → Prop :=
    fun p r S e ↦ Submodule.IsViable (3 / 200 : ℝ) S ((target p r).map
      (Entropy.regionTensorCoordinates q (interval L p r)).toLinearEquiv.toLinearMap) ∧
      ∀ (hpr : p ≤ r) (hrL : r ≤ L), IsIntegerEnergyEstimate hpr hrL h0 e
  have h := pi_energyIntervalTree_joint_failure_le le_rfl space
    (oracleTreeEnergy o hq Φ h0 w etaLD D Bop d b) hspace
    (fun J e W hW ↦ measurable_oracleTreeEnergy ho hq J e W hW) μ P
    (fun p r e S hS ↦ (Submodule.measurableSet_isViable_of_measurable_projectionMatrix S hS
      (3 / 200) _).inter (.const _))
    (fun p r hpr hrL hshort ↦ ⟨Submodule.isViable_top _ (by norm_num) _,
      fun hpr hrL ↦ isIntegerEnergyEstimate_zero hpr hrL (by omega) h0⟩) beta
    (fun J U ↦ ?_) 0 L (Nat.zero_le L) le_rfl
  · exact ⟨_, h.1, h.2, fun U hU ↦ hU.1.1⟩
  · intro k left right W hleft hright
    have hpk : J.val.1 ≤ k := by dsimp only [k]; omega
    have hkr : k ≤ J.val.2 := by have := J.property; dsimp only [k]; omega
    have hrL := J.property.2.1
    have he : |regionalEnergy J.property.1 J.property.2.1 h0 - ((left.2 + right.2 : ℤ) : ℝ)| ≤ 10 :=
      IsIntegerEnergyEstimate.abs_regionalEnergy_sub_add_le hpk hkr hrL h1
        (hleft.2 hpk (hkr.trans hrL)) (hright.2 hkr hrL)
    obtain ⟨eta, heta, hetaLD, hle⟩ := htarget J
    have hW : Submodule.IsViable
        (F := EuclideanSpace ℂ ({v // v ∉ interval L J.val.1 J.val.2} → Fin q)) (3 / 100) W _ :=
      (isViable_adjacentIntervalMerge hpk hkr _ left.1 right.1
        (hleft.1.of_target_le (Submodule.map_mono (hle _ _ (.inl rfl))))
        (hright.1.of_target_le (Submodule.map_mono (hle _ _ (.inr rfl))))).of_le (by norm_num)
    have hnew := isIntegerEnergyEstimate_oracleTreeEnergy (d := d) (b := b) ho hq h1 hw hD hB J he
      heta hetaLD W hW
    obtain ⟨-, -, -, hgen⟩ := ho.generateMPOFamily J.val.1 J.val.2
      (by have := J.property; omega) hrL hq Φ h0 w etaLD (left.2 + right.2) D Bop
      (regionalEnergyMPOBond L q) hw (by linarith only [hw, heta, hetaLD]) h1 hD hB le_rfl
    refine le_trans (measure_mono ?_) (hnode J (left.2 + right.2) (hgen he).1 left.1 right.1
      hleft.1 hright.1 (hdim U _ _ hpk (hkr.trans hrL)) (hdim U _ _ hkr hrL))
    exact fun v hv hviab ↦ hv ⟨hviab, fun _ _ ↦ hnew⟩

end TNLean.MPS.AreaLaw.ALVV
