/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Symmetry.GappedPath.PolarDeformation
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Ring.Units
public import QICLean.Channel.FixedPoint.Stationary.StationaryStates
public import QICLean.Channel.KrausMap.KrausMap
public import TNLean.MPS.Tensor.Defs
public import QICLean.Analysis.Isometry.SupportedIsometricCompression
public import QICLean.Analysis.Projection.PosSemidefSupport
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import QICLean.Analysis.FunctionalCalculus.ContinuousProjectionFrames
public import QICLean.Entropy.StrongSubadditivity.TripartiteDecorrelation
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import QICLean.Algebra.Unitary.MatrixUnitaryBetween
public import QICLean.Analysis.FunctionalCalculus.MatrixPolar
public import QICLean.Analysis.FunctionalCalculus.MatrixPolarUniqueness
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Tactic.Linarith
public import QICLean.Algebra.Matrix.MatrixAux
public import TNLean.MPS.Symmetry.OnSite.CompactSupportVirtualTransport
public import TNLean.MPS.Symmetry.ContinuousFamily.NearbyInjectiveAdjointActions
public import TNLean.MPS.Symmetry.Projective.ProjectiveRephasing
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import QICLean.Analysis.Cohomology.ProjectiveUnitary
public import Mathlib.Algebra.Star.Module
public import Mathlib.LinearAlgebra.Matrix.Vec
public import QICLean.Analysis.Cohomology.ProjectiveRigidity
public import QICLean.Algebra.Unitary.IsometricFrameEmbedding
public import TNLean.MPS.Symmetry.ContinuousFamily.GlobalVirtualGauge
public import QICLean.Algebra.Cohomology.ProjectiveRepresentation
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Local constancy of the virtual class and continuous stationary densities

* `MPSTensor.eventually_cohomologousTo_of_continuousAt_exact_unitary_covariance`: near an injective
  tensor of a continuous family with a fixed on-site symmetry, the virtual cohomology class is
  locally constant, without continuity of the virtual actions.
* `MPSTensor.exists_local_continuous_adjointStationaryDensity_of_unital`,
  `MPSTensor.exists_open_continuousOn_stationaryDensity_of_unital`: local continuous stationary
  densities of unital MPS tensors.

These are auxiliary results in the context of arXiv:1010.3732, Appendix C, lines 2653–2717; the
continuous tensor family is supplied. See
`docs/paper-gaps/spc11_spt_interpolation_upper_range.tex`.
-/

@[expose] public section

open MPTensor

section LocalProjectiveClassStability

/-!
## Local constancy of the virtual class near an injective tensor

Continuity of the tensor and injectivity at one parameter make the virtual
adjoint actions uniformly close under a fixed physical symmetry. Uniform
projective rigidity then makes the cohomology class locally constant. The
parameter space is arbitrary, so this result also applies to convergent
sequences; no interpolation of the virtual representatives is required.

Source context: arXiv:1010.3732, Appendix C, lines 2653–2717. The tensor family
and its exact covariance are supplied. Their derivation from a physical gap
is not asserted here.
-/

open scoped ScalarCohomology
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace MPSTensor

/-- For a continuous tensor family injective at the base point, exact covariance
under a fixed unitary physical action makes the virtual projective class locally
constant. Virtual representatives may be chosen independently at each parameter.
This is an auxiliary finite-dimensional rigidity result for arXiv:1010.3732,
Appendix C, lines 2653–2717, and does not construct tensors or virtual actions
from a gapped Hamiltonian path. -/
theorem eventually_cohomologousTo_of_continuousAt_exact_unitary_covariance
    {T : Type*} [TopologicalSpace T] {G : Type} [Group G]
    {d D : ℕ} [NeZero D] (C : T → MPSTensor d D) (t₀ : T)
    (hC : ContinuousAt C t₀) (hInject : Kraus.IsInjective (C t₀))
    (U : G → Matrix.unitaryGroup (Fin d) ℂ)
    (ω : T → ScalarCocycle G)
    (ρ : ∀ t, ProjectiveRepresentation (D := D) (ω t))
    (hUnitary : ∀ t g, ((ρ t).X g : Matrix (Fin D) (Fin D) ℂ) ∈
      Matrix.unitaryGroup _ ℂ)
    (hCov : ∀ t g i, ∑ j, (U g : Matrix (Fin d) (Fin d) ℂ) i j • C t j =
      ((ρ t).X g⁻¹ : Matrix (Fin D) (Fin D) ℂ) * C t i *
        ((ρ t).X g⁻¹ : Matrix (Fin D) (Fin D) ℂ)ᴴ) :
    ∀ᶠ t in 𝓝 t₀,
      groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
        (ScalarCocycle.isMulCocycle₂_of_projRep (ρ t) (NeZero.pos D))) =
        groupCohomology.H2π _ (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep (ρ t₀) (NeZero.pos D))) := by
  obtain ⟨δ, hδ, hRigidity⟩ :=
    ProjectiveRepresentation.exists_uniform_adjoint_rigidity_radius (D := D)
  have hEstimate := eventually_uniform_conjugationEuclideanCLM_of_covariance
    (C t₀) hInject U (fun g => ((ρ t₀).X g⁻¹ : Matrix (Fin D) (Fin D) ℂ)) (hCov t₀) δ hδ
  filter_upwards [hC.eventually hEstimate] with t ht
  apply hRigidity G (ω t₀) (ω t) (ρ t₀) (ρ t) (hUnitary t₀) (hUnitary t)
  intro g
  simpa only [inv_inv] using ht g⁻¹ ((ρ t).X g) (by simpa only [inv_inv] using hCov t g⁻¹)

end MPSTensor

end LocalProjectiveClassStability

section ContinuousStationaryDensity

/-!
## Local continuous stationary densities of unital MPS tensors

For a continuous family of unital tensors, a one-dimensional adjoint fixed space
at one parameter value gives a local continuous choice of positive semidefinite,
trace-one adjoint fixed matrices. Their ranks may vary.

The proof augments the stationary equation by the trace normalization, making
it invertible near the initial parameter. Positivity follows from uniqueness
and the existence of a stationary state for a positive trace-preserving map
(Wolf, Theorem 6.11). The fixed-space hypothesis is an explicit finite-dimensional
assumption; no implication from a physical Hamiltonian gap is asserted here.
-/

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder Topology

namespace Matrix

private abbrev StationaryMat (D : ℕ) := Matrix (Fin D) (Fin D) ℂ

private noncomputable def stationaryNormalizationOperator {D : ℕ}
    (τ : StationaryMat D) (E : StationaryMat D →L[ℂ] StationaryMat D) :
    StationaryMat D →L[ℂ] StationaryMat D :=
  ContinuousLinearMap.id ℂ _ - E +
    ((traceLinearMap (Fin D) ℂ ℂ).toContinuousLinearMap).smulRight τ

private theorem stationaryNormalizationOperator_apply {D : ℕ}
    (τ : StationaryMat D) (E : StationaryMat D →L[ℂ] StationaryMat D) (X : StationaryMat D) :
    stationaryNormalizationOperator τ E X = X - E X + trace X • τ := by
  rfl

private theorem stationaryNormalizationOperator_isUnit {D : ℕ}
    (τ ρ : StationaryMat D) (E : StationaryMat D →L[ℂ] StationaryMat D)
    (hτ : trace τ = 1) (hρ : trace ρ = 1) (hfix : E ρ = ρ)
    (hTP : ∀ X, trace (E X) = trace X)
    (hdim : Module.finrank ℂ
      (LinearMap.ker (ContinuousLinearMap.id ℂ (StationaryMat D) - E).toLinearMap) = 1) :
    IsUnit (stationaryNormalizationOperator τ E) := by
  apply (ContinuousLinearMap.isUnit_iff_bijective (𝕜 := ℂ) (E := StationaryMat D)
    (f := stationaryNormalizationOperator τ E)).mpr
  suffices hInject : Function.Injective (stationaryNormalizationOperator τ E) from
    ⟨hInject, (LinearMap.injective_iff_surjective
      (f := (stationaryNormalizationOperator τ E).toLinearMap)).mp hInject⟩
  apply LinearMap.ker_eq_bot.mp
  refine le_antisymm (fun X hX ↦ ?_) bot_le
  have hzero : X - E X + trace X • τ = 0 := hX
  have htr : trace X = 0 := by
    simpa [trace_add, trace_sub, trace_smul, hTP, hτ] using congrArg trace hzero
  have hXfix : X ∈ (ContinuousLinearMap.id ℂ (StationaryMat D) - E).toLinearMap.ker := by
    simpa [htr] using hzero
  have hρfix : ρ ∈ (ContinuousLinearMap.id ℂ (StationaryMat D) - E).toLinearMap.ker := by
    simp [hfix]
  have hρne : ρ ≠ 0 := fun h ↦ by simp [h] at hρ
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hdim hρfix hρne
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ hXfix)
  have hc0 : c = 0 := by simpa [← hc, trace_smul, hρ] using htr
  simp [← hc, hc0]

private theorem trace_stationaryNormalizationOperator {D : ℕ}
    (τ : StationaryMat D) (E : StationaryMat D →L[ℂ] StationaryMat D)
    (hτ : trace τ = 1) (hTP : ∀ X, trace (E X) = trace X) (X : StationaryMat D) :
    trace (stationaryNormalizationOperator τ E X) = trace X := by
  simp [stationaryNormalizationOperator_apply, trace_add, trace_sub, trace_smul, hTP, hτ]

private theorem stationaryNormalizationOperator_inverse_apply {D : ℕ}
    (τ : StationaryMat D) (E : StationaryMat D →L[ℂ] StationaryMat D)
    (hunit : IsUnit (stationaryNormalizationOperator τ E)) :
    stationaryNormalizationOperator τ E
      (Ring.inverse (stationaryNormalizationOperator τ E) τ) = τ := by
  simpa only [mul_apply_eq_comp, one_apply_eq_self] using
    congrArg (fun F : StationaryMat D →L[ℂ] StationaryMat D ↦ F τ)
      (Ring.mul_inverse_cancel (stationaryNormalizationOperator τ E) hunit)

private theorem stationaryNormalizationOperator_inverse_isFixed {D : ℕ}
    (τ : StationaryMat D) (E : StationaryMat D →L[ℂ] StationaryMat D)
    (hτ : trace τ = 1) (hTP : ∀ X, trace (E X) = trace X)
    (hunit : IsUnit (stationaryNormalizationOperator τ E)) :
    trace (Ring.inverse (stationaryNormalizationOperator τ E) τ) = 1 ∧
      E (Ring.inverse (stationaryNormalizationOperator τ E) τ) =
        Ring.inverse (stationaryNormalizationOperator τ E) τ := by
  have hF := stationaryNormalizationOperator_inverse_apply τ E hunit
  have htr : trace (Ring.inverse (stationaryNormalizationOperator τ E) τ) = 1 := by
    simpa only [trace_stationaryNormalizationOperator τ E hτ hTP, hτ] using congrArg trace hF
  refine ⟨htr, (sub_eq_zero.mp ?_).symm⟩
  exact add_right_cancel (show _ + τ = 0 + τ from by
    simpa only [stationaryNormalizationOperator_apply, htr, one_smul, zero_add] using hF)

private theorem stationaryNormalizationOperator_inverse_unique {D : ℕ}
    (τ : StationaryMat D) (E : StationaryMat D →L[ℂ] StationaryMat D)
    (hunit : IsUnit (stationaryNormalizationOperator τ E))
    (X : StationaryMat D) (hfix : E X = X) (htr : trace X = 1) :
    X = Ring.inverse (stationaryNormalizationOperator τ E) τ := by
  apply ((ContinuousLinearMap.isUnit_iff_bijective (𝕜 := ℂ) (E := StationaryMat D)
    (f := stationaryNormalizationOperator τ E)).mp hunit).injective
  change stationaryNormalizationOperator τ E X =
    stationaryNormalizationOperator τ E (Ring.inverse (stationaryNormalizationOperator τ E) τ)
  simp only [stationaryNormalizationOperator_inverse_apply τ E hunit,
    stationaryNormalizationOperator_apply, hfix, sub_self, htr, one_smul, zero_add]

private theorem exists_local_continuous_stationaryDensity {T : Type*} [TopologicalSpace T]
    {D : ℕ} [NeZero D] (E : T → StationaryMat D →L[ℂ] StationaryMat D)
    (hE : Continuous E) (hPos : ∀ t, IsPositiveMap (E t).toLinearMap)
    (hTP : ∀ t, IsTracePreservingMap (E t).toLinearMap) (t₀ : T)
    (hdim : Module.finrank ℂ
      (LinearMap.ker (ContinuousLinearMap.id ℂ (StationaryMat D) - E t₀).toLinearMap) = 1) :
    ∃ S : Set T, IsOpen S ∧ t₀ ∈ S ∧
      ∃ σ : S → StationaryMat D, Continuous σ ∧ ∀ t : S,
        (σ t).PosSemidef ∧ trace (σ t) = 1 ∧ E t (σ t) = σ t ∧
          ∀ X : StationaryMat D, E t X = X → trace X = 1 → X = σ t := by
  obtain ⟨ρ, ⟨_, hρTr⟩, hfix⟩ :=
    IsStationaryMap.exists_stationaryState_of_linear (E t₀).toLinearMap (hPos t₀) (hTP t₀)
  let : NormedRing (StationaryMat D →L[ℂ] StationaryMat D) :=
    ContinuousLinearMap.toNormedRing (𝕜 := ℂ) (E := StationaryMat D)
  let : SequentialSpace (StationaryMat D) :=
    inferInstanceAs (SequentialSpace (Fin D → Fin D → ℂ))
  let hComplete : CompleteSpace (StationaryMat D →L[ℂ] StationaryMat D) :=
    ContinuousLinearMap.instCompleteSpace (𝕜₁ := ℂ) (𝕜₂ := ℂ)
      (σ := RingHom.id ℂ) (E := StationaryMat D) (F := StationaryMat D)
  let : HasSummableGeomSeries (StationaryMat D →L[ℂ] StationaryMat D) :=
    @instHasSummableGeomSeriesOfCompleteSpace
      (StationaryMat D →L[ℂ] StationaryMat D) _ hComplete
  have hF : Continuous (fun t ↦ stationaryNormalizationOperator ρ (E t)) :=
    (continuous_const.sub hE).add continuous_const
  refine ⟨{t | IsUnit (stationaryNormalizationOperator ρ (E t))},
    (show IsOpen {F : StationaryMat D →L[ℂ] StationaryMat D | IsUnit F} from
      Units.isOpen (R := StationaryMat D →L[ℂ] StationaryMat D)).preimage hF,
    stationaryNormalizationOperator_isUnit ρ ρ (E t₀) hρTr hρTr hfix (hTP t₀) hdim,
    (fun t ↦ Ring.inverse (stationaryNormalizationOperator ρ (E t)) ρ), ?_, ?_⟩
  · apply Continuous.clm_apply ?_ continuous_const
    refine continuous_iff_continuousAt.mpr (fun t ↦ ?_)
    obtain ⟨u, hu⟩ := t.property
    exact (NormedRing.inverse_continuousAt u).comp_of_eq
      (hF.comp continuous_subtypeVal).continuousAt hu.symm
  · intro t
    obtain ⟨η, ⟨hηPos, hηTr⟩, hηfix⟩ :=
      IsStationaryMap.exists_stationaryState_of_linear (E t).toLinearMap (hPos t) (hTP t)
    obtain ⟨hFixTr, hFixEq⟩ :=
      stationaryNormalizationOperator_inverse_isFixed ρ (E t) hρTr (hTP t) t.property
    refine ⟨?_, hFixTr, hFixEq, stationaryNormalizationOperator_inverse_unique ρ (E t) t.property⟩
    simpa only [← stationaryNormalizationOperator_inverse_unique
      ρ (E t) t.property η hηfix hηTr]
      using hηPos

end Matrix

namespace MPSTensor

/-- A continuous unital tensor family has a unique, locally continuous normalized
adjoint stationary density near a point with one-dimensional adjoint fixed space.

Positivity is obtained from Wolf, Theorem 6.11, using uniqueness of the normalized
fixed matrix. The resulting density is permitted to change rank. -/
theorem exists_local_continuous_adjointStationaryDensity_of_unital
    {T : Type*} [TopologicalSpace T] {d D : ℕ} [NeZero D]
    (B : T → MPSTensor d D) (hB : Continuous B)
    (hUnital : ∀ t, Kraus.IsUnital (B t)) (t₀ : T)
    (hdim : Module.finrank ℂ
      (LinearMap.ker (LinearMap.id - Kraus.adjointMapLM (B t₀))) = 1) :
    ∃ S : Set T, IsOpen S ∧ t₀ ∈ S ∧
      ∃ σ : S → Matrix (Fin D) (Fin D) ℂ, Continuous σ ∧ ∀ t : S,
        (σ t).PosSemidef ∧ Matrix.trace (σ t) = 1 ∧
          Kraus.adjointMap (B t) (σ t) = σ t ∧
            ∀ X : Matrix (Fin D) (Fin D) ℂ,
              Kraus.adjointMap (B t) X = X → Matrix.trace X = 1 → X = σ t := by
  let E : T → Matrix.StationaryMat D →L[ℂ] Matrix.StationaryMat D :=
    fun t ↦ (Kraus.adjointMapLM (B t)).toContinuousLinearMap
  have hE : Continuous E := by
    refine continuous_clm_apply.mpr (fun X ↦ ?_)
    change Continuous (fun t ↦ ∑ i : Fin d, (B t i)ᴴ * X * B t i)
    exact continuous_finsetSum _ (fun i _ ↦
      ((((continuous_apply i).comp hB).matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
        ((continuous_apply i).comp hB))
  have hPos : ∀ t, IsPositiveMap (E t).toLinearMap := fun t X hX ↦ by
    simpa [E, Kraus.adjointMapLM_apply, Kraus.adjointMap, Kraus.mapLM_apply, Kraus.map]
      using Kraus.isPositiveMap_mapLM (fun i ↦ (B t i)ᴴ) X hX
  have hTPK : ∀ t, Kraus.IsTP (fun i ↦ (B t i)ᴴ) := fun t ↦ by
    simpa [Kraus.IsTP, Kraus.IsUnital] using hUnital t
  have hTP : ∀ t, IsTracePreservingMap (E t).toLinearMap := fun t X ↦ by
    simpa [E, Kraus.adjointMapLM_apply, Kraus.adjointMap, Kraus.mapLM_apply, Kraus.map]
      using Kraus.isTracePreservingMap_mapLM_of_isTP (fun i ↦ (B t i)ᴴ) (hTPK t) X
  exact Matrix.exists_local_continuous_stationaryDensity E hE hPos hTP t₀ hdim

/-- A pointwise normalized adjoint stationary family is continuous near a parameter
where the adjoint fixed space has dimension one. Local positivity and uniqueness
follow from the normalized stationary branch constructed above (Wolf, Theorem 6.11).
This supplies the local density-continuity step discussed in SPC11, Appendix C,
under the explicit one-dimensional adjoint fixed-space hypothesis. -/
theorem exists_open_continuousOn_stationaryDensity_of_unital
    {T : Type*} [TopologicalSpace T] {d D : ℕ} [NeZero D]
    (B : T → MPSTensor d D) (hB : Continuous B)
    (hUnital : ∀ t, Kraus.IsUnital (B t))
    (σ : T → Matrix (Fin D) (Fin D) ℂ)
    (hTrace : ∀ t, Matrix.trace (σ t) = 1)
    (hFix : ∀ t, Kraus.adjointMap (B t) (σ t) = σ t) (t₀ : T)
    (hdim : Module.finrank ℂ
      (LinearMap.ker (LinearMap.id - Kraus.adjointMapLM (B t₀))) = 1) :
    ∃ S : Set T, IsOpen S ∧ t₀ ∈ S ∧ ContinuousOn σ S ∧
      ∀ t ∈ S, (σ t).PosSemidef ∧
        ∀ X : Matrix (Fin D) (Fin D) ℂ,
          Kraus.adjointMap (B t) X = X → Matrix.trace X = 1 → X = σ t := by
  obtain ⟨S, hS, ht₀, τ, hτcont, hτ⟩ :=
    exists_local_continuous_adjointStationaryDensity_of_unital B hB hUnital t₀ hdim
  have heq : ∀ t : S, σ t = τ t := fun t ↦ by
    obtain ⟨_, _, _, hτUniq⟩ := hτ t
    exact hτUniq (σ t) (hFix t) (hTrace t)
  refine ⟨S, hS, ht₀, continuousOn_iff_continuous_domRestrict.mpr
    (hτcont.congr (fun t ↦ (heq t).symm)), ?_⟩
  intro t ht
  obtain ⟨hτPos, _, _, hτUniq⟩ := hτ ⟨t, ht⟩
  exact ⟨Eq.mp (congrArg Matrix.PosSemidef (heq ⟨t, ht⟩).symm) hτPos,
    fun X hX htr ↦ (hτUniq X hX htr).trans (heq ⟨t, ht⟩).symm⟩

end MPSTensor

end ContinuousStationaryDensity
