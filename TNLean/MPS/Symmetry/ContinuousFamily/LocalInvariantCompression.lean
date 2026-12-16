/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Symmetry.GappedPath.PolarDeformation
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import QICLean.Channel.FixedPoint.Stationary.StationaryStates
import QICLean.Channel.KrausMap.KrausMap
import TNLean.MPS.Tensor.Defs
import QICLean.Analysis.Isometry.SupportedIsometricCompression
import QICLean.Analysis.Projection.PosSemidefSupport
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import QICLean.Analysis.FunctionalCalculus.ContinuousProjectionFrames
import QICLean.Entropy.StrongSubadditivity.TripartiteDecorrelation
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QICLean.Algebra.Unitary.MatrixUnitaryBetween
import QICLean.Analysis.FunctionalCalculus.MatrixPolar
import QICLean.Analysis.FunctionalCalculus.MatrixPolarUniqueness
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import QICLean.Algebra.Matrix.MatrixAux
import TNLean.MPS.Symmetry.OnSite.CompactSupportVirtualTransport
import TNLean.MPS.Symmetry.ContinuousFamily.NearbyInjectiveAdjointActions
import TNLean.MPS.Symmetry.Projective.ProjectiveRephasing
import Mathlib.LinearAlgebra.Matrix.Kronecker
import QICLean.Analysis.Cohomology.ProjectiveUnitary
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.Matrix.Vec
import QICLean.Analysis.Cohomology.ProjectiveRigidity
import QICLean.Algebra.Unitary.IsometricFrameEmbedding
import TNLean.MPS.Symmetry.ContinuousFamily.GlobalVirtualGauge
import QICLean.Algebra.Cohomology.ProjectiveRepresentation
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Local constancy under invariant bond compression

Injectivity is open in a continuous tensor family. Consequently, a compressed
tensor that is injective at one parameter remains injective along sufficiently
short subintervals. Restriction of the actual pointwise virtual actions then
shows that their factor systems have the same cohomology class near that
parameter, without continuity of those actions or of their ambient dimensions.

The statements are auxiliary restriction results in the context of
arXiv:1010.3732, Appendix C, lines 2712–2717. A continuous compressed tensor
family is supplied explicitly; it is not inferred from a physical gap.
See `docs/paper-gaps/spc11_spt_interpolation_upper_range.tex`.

## Local cohomology for continuous supported bond data

A continuous tensor family and a continuous positive trace-one bond density
have a locally constant virtual cohomology class on their injective minimal
supports, provided the actual unitary virtual actions commute with the
compressed densities. The minimal dimensions and chosen support frames may
vary without being continuous. No projective action on a complementary bond
space is assumed.

This is an auxiliary form of the restriction in arXiv:1010.3732, Appendix C,
lines 2653–2717. Continuity of the ambient tensor and density is supplied here.
Their construction from a physical gap remains open, as recorded in
`docs/paper-gaps/spc11_spt_interpolation_upper_range.tex`.

It also contains the following results.

* `MPSTensor.eventually_cohomologousTo_of_continuousAt_exact_unitary_covariance`: local constancy of
  the virtual class near an injective tensor.
* `Matrix.isometry_compression_conj_of_commute`,
  `MPSTensor.cohomologousTo_of_continuous_injective_pointwise_compression`: pointwise invariant bond
  compression.
* `MPSTensor.exists_local_continuous_adjointStationaryDensity_of_unital`,
  `MPSTensor.exists_open_continuousOn_stationaryDensity_of_unital`: local continuous stationary
  densities of unital MPS tensors.
-/

open MPTensor

section PointwiseInvariantCompression

/-!
## Pointwise invariant bond compression

A continuous one-site injective tensor family on a fixed positive bond space
has constant virtual cohomology class. This module applies that result to
pointwise invariant compressions of tensors whose ambient bond dimensions
may vary. The ambient tensors, isometric frames, virtual matrices and factor
systems need no continuity. Only the compressed tensor family is continuous.

These are auxiliary results for Schuch–Pérez-García–Cirac,
arXiv:1010.3732, Appendix C, lines 2712–2717. They do not construct the
continuous compressed family from a gapped physical ground-state path.
That remaining question is recorded in
`docs/paper-gaps/spc11_spt_interpolation_upper_range.tex`.
-/

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

open scoped Matrix

open scoped ScalarCohomology

namespace MPSTensor

/-- A continuous injective tensor family obtained by pointwise invariant
single-bond compression has constant virtual class. Neither the original
bond dimensions nor their tensors, frames, projective matrices, or factor
systems are assumed continuous. This is an auxiliary restriction theorem
in the context of arXiv:1010.3732, Appendix C, lines 2712–2717; it does not
derive the required compressed family from a physical gap. -/
theorem cohomologousTo_of_continuous_injective_pointwise_compression
    {G : Type} [Group G] {d r : ℕ} (hr : 0 < r)
    (D : unitInterval → ℕ) (ω : unitInterval → ScalarCocycle G)
    (ρ : ∀ t, ProjectiveRepresentation (D := D t) (ω t))
    (A : ∀ t, MPSTensor d (D t))
    (J : ∀ t, Matrix (Fin (D t)) (Fin r) ℂ)
    (hJ : ∀ t, (J t).IsIsometry)
    (hUnitary : ∀ t g, ((ρ t).X g : Matrix (Fin (D t)) (Fin (D t)) ℂ) ∈
      Matrix.unitaryGroup _ ℂ)
    (hComm : ∀ t g, Commute ((ρ t).X g : Matrix (Fin (D t)) (Fin (D t)) ℂ)
      (J t * (J t)ᴴ))
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hCov : ∀ t g i, twistedTensor (A t) U g i =
      ((ρ t).X (g⁻¹) : Matrix (Fin (D t)) (Fin (D t)) ℂ) * A t i *
        ((ρ t).X (g⁻¹) : Matrix (Fin (D t)) (Fin (D t)) ℂ)ᴴ)
    (C : unitInterval → MPSTensor d r) (hC : Continuous C)
    (hInj : ∀ t, Kraus.IsInjective (C t))
    (hCompress : ∀ t i, C t i = (J t)ᴴ * A t i * J t) :
    groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep (ρ 1)
            (hr.trans_le (by
              simpa only [Fintype.card_fin] using Matrix.IsIsometry.card_le (J 1) (hJ 1))))) =
      groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep (ρ 0)
            (hr.trans_le (by
              simpa only [Fintype.card_fin] using Matrix.IsIsometry.card_le (J 0) (hJ 0))))) := by
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  choose σ hσ hσUnitary using fun t =>
    (ρ t).exists_unitary_compression (J t) (hJ t) (hUnitary t) (hComm t)
  have hCovC : ∀ t g i, twistedTensor (C t) U g i =
      ((σ t).X (g⁻¹) : Matrix (Fin r) (Fin r) ℂ) * C t i *
        ((((σ t).X (g⁻¹))⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
    intro t g i
    have hrot : twistedTensor (C t) U g i =
        (J t)ᴴ * twistedTensor (A t) U g i * J t := by
      simp only [twistedTensor, hCompress, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hrot, hCov,
      Matrix.coe_gl_inv_eq_conjTranspose_of_mem_unitaryGroup _ (hσUnitary t g⁻¹),
      hσ, hCompress]
    exact Matrix.isometry_compression_conj_of_commute
      (J t) (hJ t) ((ρ t).X g⁻¹) (A t i) (hComm t g⁻¹)
  have hSym : ∀ t, IsOnSiteSymmetric (C t) U := fun t g =>
    GaugeEquiv.sameMPV ⟨(σ t).X g⁻¹, hCovC t g⟩
  exact cohomologousTo_of_continuous_isOnSiteSymmetric_tensorPath
    hr C hC hInj U hSym (σ 0) (σ 1) (hCovC 0) (hCovC 1)

end MPSTensor

end PointwiseInvariantCompression

section LocalInvariantCompression

section

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open Filter Topology

open scoped ScalarCohomology

namespace MPSTensor

/-- Injectivity persists near a parameter at which a one-site tensor
family is continuous and injective.
Source context: arXiv:1010.3732, Appendix C, lines 2653–2717. -/
theorem eventually_isInjective_of_continuousAt
    {T : Type*} [TopologicalSpace T] {d r : ℕ}
    (C : T → MPSTensor d r) (t₀ : T) (hC : ContinuousAt C t₀)
    (hInj : Kraus.IsInjective (C t₀)) :
    ∀ᶠ t in 𝓝 t₀, Kraus.IsInjective (C t) := by
  let M := fun t => physicalMatrix (C t)
  have hM : ContinuousAt M t₀ := by
    exact continuousAt_pi.2 fun i => continuousAt_pi.2 fun p =>
      (continuous_apply p.2).continuousAt.comp ((continuous_apply p.1).continuousAt.comp
        ((continuous_apply i).continuousAt.comp hC))
  have hGram : ContinuousAt (fun t => (M t)ᴴ * M t) t₀ :=
    ((continuous_id : Continuous fun X : Matrix (Fin d) (Fin r × Fin r) ℂ => X).matrix_conjTranspose
      |>.matrix_mul continuous_id).continuousAt.comp hM
  have hunit : IsUnit ((M t₀)ᴴ * M t₀) :=
    (Matrix.PosDef.conjTranspose_mul_self (M t₀)
      (injective_physicalMatrix_mulVec_of_isInjective hInj)).isUnit
  have hunitEvent : ∀ᶠ X in 𝓝 ((M t₀)ᴴ * M t₀), IsUnit X :=
    (Units.isOpen : IsOpen {X : Matrix (Fin r × Fin r) (Fin r × Fin r) ℂ |
      IsUnit X}).mem_nhds hunit
  have hevent := hGram.eventually hunitEvent
  filter_upwards [hevent] with t ht
  apply isInjective_of_leftInverse_physicalMatrix (C t)
    (((M t)ᴴ * M t)⁻¹ * (M t)ᴴ)
  simpa only [Matrix.mul_assoc] using
    Matrix.nonsing_inv_mul ((M t)ᴴ * M t) ((Matrix.isUnit_iff_isUnit_det _).mp ht)

end MPSTensor

namespace MPSTensor

open ScalarCohomology

/-- Pointwise invariant single-bond compressions have locally constant
factor-system classes when the compressed tensors are continuous and
injective at the base parameter. The original dimensions, frames and
virtual actions need not be continuous. Auxiliary context:
arXiv:1010.3732, Appendix C, lines 2712–2717. -/
theorem eventually_cohomologousTo_of_continuousOn_pointwise_compression
    {G : Type} [Group G] {d r : ℕ} (hr : 0 < r)
    (D : unitInterval → ℕ) (ω : unitInterval → ScalarCocycle G)
    (ρ : ∀ t, ProjectiveRepresentation (D := D t) (ω t))
    (A : ∀ t, MPSTensor d (D t))
    (J : ∀ t, Matrix (Fin (D t)) (Fin r) ℂ)
    (S : Set unitInterval)
    (hJ : ∀ t ∈ S, (J t).IsIsometry)
    (hUnitary : ∀ t ∈ S, ∀ g, ((ρ t).X g : Matrix (Fin (D t)) (Fin (D t)) ℂ) ∈
      Matrix.unitaryGroup _ ℂ)
    (hComm : ∀ t ∈ S, ∀ g, Commute ((ρ t).X g : Matrix (Fin (D t)) (Fin (D t)) ℂ)
      (J t * (J t)ᴴ))
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hCov : ∀ t ∈ S, ∀ g i, twistedTensor (A t) U g i =
      ((ρ t).X (g⁻¹) : Matrix (Fin (D t)) (Fin (D t)) ℂ) * A t i *
        ((ρ t).X (g⁻¹) : Matrix (Fin (D t)) (Fin (D t)) ℂ)ᴴ)
    (C : unitInterval → MPSTensor d r) (hC : ContinuousOn C S)
    (t₀ : unitInterval) (hS : S ∈ 𝓝 t₀)
    (hInj : Kraus.IsInjective (C t₀))
    (hCompress : ∀ t ∈ S, ∀ i, C t i = (J t)ᴴ * A t i * J t) :
    ∀ᶠ t in 𝓝 t₀, groupCohomology.IsMulCoboundary₂ (ω t / ω t₀) := by
  have hlocal := Set.Icc.eventually_forall_convexComb t₀
    (eventually_isInjective_of_continuousAt C t₀ (hC.continuousAt hS) hInj)
  have hlocalS := Set.Icc.eventually_forall_convexComb t₀ hS
  filter_upwards [hlocal, hlocalS] with t ht hts
  apply (H2π_eq_iff_isMulCoboundary₂_div _ _).mp
  simpa only [Set.Icc.convexComb_zero, Set.Icc.convexComb_one] using
    cohomologousTo_of_continuous_injective_pointwise_compression hr
      (fun s => D (Set.Icc.convexComb t₀ t s))
      (fun s => ω (Set.Icc.convexComb t₀ t s))
      (fun s => ρ (Set.Icc.convexComb t₀ t s))
      (fun s => A (Set.Icc.convexComb t₀ t s))
      (fun s => J (Set.Icc.convexComb t₀ t s))
      (fun s => hJ (Set.Icc.convexComb t₀ t s) (hts s))
      (fun s => hUnitary (Set.Icc.convexComb t₀ t s) (hts s))
      (fun s => hComm (Set.Icc.convexComb t₀ t s) (hts s)) U
      (fun s => hCov (Set.Icc.convexComb t₀ t s) (hts s))
      (fun s => C (Set.Icc.convexComb t₀ t s))
      (hC.comp_continuous (Set.Icc.continuous_convexComb t₀ t) hts) ht
      (fun s => hCompress (Set.Icc.convexComb t₀ t s) (hts s))

/-- Pointwise invariant single-bond compressions have locally constant
factor-system classes when the compressed tensors are continuous and
injective at the base parameter. The original dimensions, frames and
virtual actions need not be continuous. Auxiliary context:
arXiv:1010.3732, Appendix C, lines 2712–2717. -/
theorem eventually_cohomologousTo_of_continuous_pointwise_compression
    {G : Type} [Group G] {d r : ℕ} (hr : 0 < r)
    (D : unitInterval → ℕ) (ω : unitInterval → ScalarCocycle G)
    (ρ : ∀ t, ProjectiveRepresentation (D := D t) (ω t))
    (A : ∀ t, MPSTensor d (D t))
    (J : ∀ t, Matrix (Fin (D t)) (Fin r) ℂ)
    (hJ : ∀ t, (J t).IsIsometry)
    (hUnitary : ∀ t g, ((ρ t).X g : Matrix (Fin (D t)) (Fin (D t)) ℂ) ∈
      Matrix.unitaryGroup _ ℂ)
    (hComm : ∀ t g, Commute ((ρ t).X g : Matrix (Fin (D t)) (Fin (D t)) ℂ)
      (J t * (J t)ᴴ))
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hCov : ∀ t g i, twistedTensor (A t) U g i =
      ((ρ t).X (g⁻¹) : Matrix (Fin (D t)) (Fin (D t)) ℂ) * A t i *
        ((ρ t).X (g⁻¹) : Matrix (Fin (D t)) (Fin (D t)) ℂ)ᴴ)
    (C : unitInterval → MPSTensor d r) (hC : Continuous C)
    (t₀ : unitInterval) (hInj : Kraus.IsInjective (C t₀))
    (hCompress : ∀ t i, C t i = (J t)ᴴ * A t i * J t) :
    ∀ᶠ t in 𝓝 t₀, groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep (ρ t)
            (hr.trans_le (by
              simpa only [Fintype.card_fin] using Matrix.IsIsometry.card_le (J t) (hJ t))))) =
      groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep (ρ t₀)
            (hr.trans_le (by
              simpa only [Fintype.card_fin] using Matrix.IsIsometry.card_le (J t₀) (hJ t₀))))) := by
  apply (eventually_H2π_eq_iff_isMulCoboundary₂_div _ _).mpr
  exact eventually_cohomologousTo_of_continuousOn_pointwise_compression
    hr D ω ρ A J Set.univ (fun t _ => hJ t) (fun t _ => hUnitary t)
    (fun t _ => hComm t) U (fun t _ => hCov t) C hC.continuousOn t₀
    Filter.univ_mem hInj (fun t _ => hCompress t)

/-- Continuous ambient tensors and continuous invariant isometric frames
give locally constant factor-system classes if their single-bond
compression is injective at the base parameter. The pointwise virtual
actions and their factor systems need not be continuous. Auxiliary context:
arXiv:1010.3732, Appendix C, lines 2712–2717. -/
theorem eventually_cohomologousTo_of_continuousOn_invariant_compression
    {G : Type} [Group G] {d D r : ℕ} (hr : 0 < r)
    (ω : unitInterval → ScalarCocycle G)
    (ρ : ∀ t, ProjectiveRepresentation (D := D) (ω t))
    (A : unitInterval → MPSTensor d D)
    (J : unitInterval → Matrix (Fin D) (Fin r) ℂ)
    (S : Set unitInterval) (hA : ContinuousOn A S) (hJcont : ContinuousOn J S)
    (hJ : ∀ t ∈ S, (J t).IsIsometry)
    (hUnitary : ∀ t ∈ S, ∀ g, ((ρ t).X g : Matrix (Fin D) (Fin D) ℂ) ∈
      Matrix.unitaryGroup _ ℂ)
    (hComm : ∀ t ∈ S, ∀ g, Commute ((ρ t).X g : Matrix (Fin D) (Fin D) ℂ)
      (J t * (J t)ᴴ))
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hCov : ∀ t ∈ S, ∀ g i, twistedTensor (A t) U g i =
      ((ρ t).X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ) * A t i *
        ((ρ t).X (g⁻¹) : Matrix (Fin D) (Fin D) ℂ)ᴴ)
    (t₀ : unitInterval) (hS : S ∈ 𝓝 t₀)
    (hInj : Kraus.IsInjective (fun i => (J t₀)ᴴ * A t₀ i * J t₀)) :
    ∀ᶠ t in 𝓝 t₀, groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep (ρ t)
            (hr.trans_le (by
              simpa only [Fintype.card_fin] using
                Matrix.IsIsometry.card_le (J t₀) (hJ t₀ (mem_of_mem_nhds hS)))))) =
      groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep (ρ t₀)
            (hr.trans_le (by
              simpa only [Fintype.card_fin] using
                Matrix.IsIsometry.card_le (J t₀) (hJ t₀ (mem_of_mem_nhds hS)))))) := by
  apply (eventually_H2π_eq_iff_isMulCoboundary₂_div _ _).mpr
  let C : unitInterval → MPSTensor d r := fun t i => (J t)ᴴ * A t i * J t
  have hC : ContinuousOn C S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_pi fun i =>
      hJcont.domRestrict.matrix_conjTranspose.matrix_mul
        ((continuous_apply i).comp hA.domRestrict) |>.matrix_mul
          hJcont.domRestrict
  exact eventually_cohomologousTo_of_continuousOn_pointwise_compression
    hr (fun _ => D) ω ρ A J S hJ hUnitary hComm U hCov C hC t₀ hS hInj
    (fun _ _ _ => rfl)

end MPSTensor

end

section

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true

open scoped Matrix ComplexOrder Topology
open Filter ScalarCohomology

open scoped ScalarCohomology

namespace MPSTensor

/-- Continuous ambient tensors and positive bond densities determine a
locally constant virtual class when their pointwise minimal support
compression is injective at the base parameter and the unitary virtual
actions commute with the compressed densities. No continuity of the minimal frames or virtual
actions is assumed, and no projective action on an augmented complement
is required. This is conditional on the supplied continuous bond data;
it does not derive those data from a physical gap. Auxiliary context:
arXiv:1010.3732, Appendix C, lines 2653–2717. -/
theorem eventually_cohomologousTo_of_continuous_supported_density
    {G : Type} [Group G] {d k : ℕ}
    (D : unitInterval → ℕ) (ω : unitInterval → ScalarCocycle G)
    (ρ : ∀ t, ProjectiveRepresentation (D := D t) (ω t))
    (B : unitInterval → MPSTensor d k) (hB : Continuous B)
    (σ : unitInterval → Matrix (Fin k) (Fin k) ℂ) (hσcont : Continuous σ)
    (hσ : ∀ t, (σ t).PosSemidef) (htrace : ∀ t, (σ t).trace = 1)
    (K : ∀ t, Matrix (Fin k) (Fin (D t)) ℂ)
    (hK : ∀ t, (K t).IsIsometry)
    (hsupport : ∀ t, K t * (K t)ᴴ = (hσ t).supportProj)
    (A : ∀ t, MPSTensor d (D t))
    (hA : ∀ t i, A t i = (K t)ᴴ * B t i * K t)
    (hUnitary : ∀ t g, ((ρ t).X g : Matrix (Fin (D t)) (Fin (D t)) ℂ) ∈
      Matrix.unitaryGroup _ ℂ)
    (hComm : ∀ t g, Commute ((ρ t).X g : Matrix (Fin (D t)) (Fin (D t)) ℂ)
      ((K t)ᴴ * σ t * K t))
    (U : G →* Matrix (Fin d) (Fin d) ℂ)
    (hCov : ∀ t g i, twistedTensor (A t) U g i =
      ((ρ t).X (g⁻¹) : Matrix (Fin (D t)) (Fin (D t)) ℂ) * A t i *
        ((ρ t).X (g⁻¹) : Matrix (Fin (D t)) (Fin (D t)) ℂ)ᴴ)
    (t₀ : unitInterval) (hInj : Kraus.IsInjective (A t₀)) :
    ∀ᶠ t in 𝓝 t₀, groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep (ρ t)
            (Matrix.supportFrame_dimension_pos_of_trace_one
              (K t) (σ t) (hσ t) (hsupport t) (htrace t)))) =
      groupCohomology.H2π (Rep.ofMulDistribMulAction G ℂˣ)
        (groupCohomology.cocyclesOfIsMulCocycle₂
          (ScalarCocycle.isMulCocycle₂_of_projRep (ρ t₀)
            (Matrix.supportFrame_dimension_pos_of_trace_one
              (K t₀) (σ t₀) (hσ t₀) (hsupport t₀) (htrace t₀)))) := by
  apply (eventually_H2π_eq_iff_isMulCoboundary₂_div _ _).mpr
  have hD : 0 < D t₀ := Matrix.supportFrame_dimension_pos_of_trace_one
    (K t₀) (σ t₀) (hσ t₀) (hsupport t₀) (htrace t₀)
  obtain ⟨a, b, S, ha, hab, hSopen, ht₀, hJcont, hJ₀, hJ⟩ :=
    Matrix.exists_local_continuous_spectral_frame σ hσcont (fun t => (hσ t).isHermitian)
      t₀ (hσ t₀) (K t₀) (hK t₀) (hsupport t₀).symm
  let J := fun t => Matrix.polarIso (Matrix.spectralCorner a b (σ t) * K t₀)
  have hsub : ∀ t ∈ S, (K t * (K t)ᴴ) * J t = J t := by
    intro t ht
    apply Matrix.isometry_absorption_of_projector_absorption (J t) (hJ t ht).1
    rw [hsupport t, (hJ t ht).2]
    exact Matrix.supportProj_mul_spectralCorner (hσ t) ha hab
  let C : unitInterval → MPSTensor d (D t₀) := fun t i => (J t)ᴴ * B t i * J t
  have hCcont : ContinuousOn C S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_pi fun i =>
      hJcont.domRestrict.matrix_conjTranspose.matrix_mul
        ((continuous_apply i).comp (hB.comp continuous_subtypeVal)) |>.matrix_mul
          hJcont.domRestrict
  have hC₀ : C t₀ = A t₀ := by
    funext i
    simpa only [C, J, hJ₀] using (hA t₀ i).symm
  let J' := fun t => (K t)ᴴ * J t
  have hJ' : ∀ t ∈ S, (J' t).IsIsometry := fun t ht =>
    Matrix.isIsometry_conjTranspose_mul_of_absorption (K t) (J t) (hJ t ht).1 (hsub t ht)
  have hComm' : ∀ t ∈ S, ∀ g,
      Commute ((ρ t).X g : Matrix (Fin (D t)) (Fin (D t)) ℂ)
        (J' t * (J' t)ᴴ) := by
    intro t ht g
    have hL := Matrix.commute_isometryExtendByIdentity_of_commute_compression
      (K t) (hK t) (σ t) (hσ t) (hsupport t) ((ρ t).X g) (hComm t g)
    have hP := Matrix.commute_spectralCorner_of_commute a b _ (σ t) hL
    have hQ := Matrix.commute_compression_of_commute_isometryExtendByIdentity
      (K t) (hK t) ((ρ t).X g) _ hP
    rw [← (hJ t ht).2] at hQ
    simpa only [J', J, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using hQ
  have hCompress : ∀ t ∈ S, ∀ i, C t i = (J' t)ᴴ * A t i * J' t := by
    intro t ht i
    simpa only [C, J', hA t i] using
      (Matrix.isometry_double_compression_eq_of_absorption
        (K t) (J t) (B t i) (hsub t ht)).symm
  exact eventually_cohomologousTo_of_continuousOn_pointwise_compression
    hD D ω ρ A J' S hJ' (fun t _ => hUnitary t) hComm' U
    (fun t _ => hCov t) C hCcont t₀ (hSopen.mem_nhds ht₀)
    (by simpa only [hC₀] using hInj) hCompress

end MPSTensor

end

end LocalInvariantCompression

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

set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.mathlibStandardSet true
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
