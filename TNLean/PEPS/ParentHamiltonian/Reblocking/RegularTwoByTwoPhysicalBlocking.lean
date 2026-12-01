/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.ParentHamiltonian.Reblocking.RegularTwoByTwoGraphCoordinates
import TNLean.PEPS.Injectivity.Regular.TwoByTwoTensorIsometry
import TNLean.PEPS.Tensor.GraphState.GraphPhysicalMap

/-!
# Physical two-by-two regular PEPS reblocking on the actual torus

Fine-site G-isometry implies G-isometry of the literal four-site contraction.
The actual fine bond sum becomes the paired coarse graph contraction by the
proved geometric bijections. Its physical support isometry — obtained directly
from the directed-multigraph disentangler `RegularMultigraphPhysicalBlocking` —
then separates the single-regular-bond coarse PEPS and one normalized Bell pair
per coarse edge. The original four physical registers are retained throughout,
and physical support membership is derived from the actual contraction.

Source: SCP10, arXiv:1001.3807, Observations 6.5–6.6, lines 1818–1915.
The simple-graph presentation here assumes both coarse periods are at least
three; the all-positive-period (`width, height ≥ 1`) labelled-multigraph
extension lives in `RegularTwoByTwoMultigraphFixedPoint.lean`.
-/

open ManyBody (Edge)
open TNLean.Network.DependentBondNetwork

noncomputable section
open scoped BigOperators Matrix
namespace TNLean.PEPS

section AllPeriods

variable {width height : ℕ} [NeZero width] [NeZero height]
local notation "TV" => TorusVertex width height
local notation "FV" => TorusVertex (width * 2) (height * 2)
variable {G P : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype P]

/-- The physical regrouping as a full Hilbert-space unitary.
Source: SCP10, two-by-two physical grouping in lines 1888–1906. -/
def twoByTwoPhysicalRegroupingIsometry :
    EuclideanSpace ℂ (FV → P) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (TV → Fin 4 → P) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ twoByTwoPhysicalEquiv

/-- The physical regrouping merely reads the original coefficient under the
inverse physical label bijection. Source: SCP10, lines 1888–1906. -/
theorem twoByTwoPhysicalRegroupingIsometry_apply
    (ψ : EuclideanSpace ℂ (FV → P)) (τ : TV → Fin 4 → P) :
    twoByTwoPhysicalRegroupingIsometry ψ τ = ψ (twoByTwoPhysicalEquiv.symm τ) := rfl

/-- The original fine PEPS, defined by its full native torus contraction.
Source: SCP10, the original state in Observation 6.6, lines 1888–1906. -/
def twoByTwoFineState (a : FV → (Fin 4 → G) → P → ℂ) : (FV → P) → ℂ :=
  fun σ => torusBondNetwork (fun v c => a v ![c.1, c.2.1, c.2.2.1, c.2.2.2] (σ v)) 1 1

end AllPeriods

section SimpleGraphTorus

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local instance : Fact (1 < width) := ⟨by have := Fact.out (p := 2 < width); omega⟩
local instance : Fact (1 < height) := ⟨by have := Fact.out (p := 2 < height); omega⟩
local notation "TV" => TorusVertex width height
local notation "FV" => TorusVertex (width * 2) (height * 2)
local notation "TG" => torusGraph width height
variable {G P : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
/-- G-isometry of the actual bundled coarse graph tensor follows only from
fine-site G-isometry. Source: SCP10, Observations 6.5–6.6, lines 1875–1906. -/
theorem isGIsometric_twoByTwoBundledGraphSite
    (a : FV → (Fin 4 → G) → P → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap (a v)))
    (v : TV) :
    IsGIsometric (graphIncidentRepresentation (regularBundleMatrix Unit) v)
      (regularSiteMap (twoByTwoBundledGraphSite a v)) := by
  have h := isGIsometric_twoByTwoSeparatedTensor
    (fun i => a (kitaevPeriodicTilingEquiv (v, i)))
    (fun i => ha (kitaevPeriodicTilingEquiv (v, i)))
  refine h.of_coordinateEquiv (twoByTwoIncidentBoundaryEquiv v)
    (Equiv.refl (Fin 4 → P)) (twoByTwoIncidentBoundaryEquiv_rep v) ?_
  intro x
  exact regularSiteMap_twoByTwoBundledGraphSite a v x

omit [Group G] [DecidableEq P] in
/-- The full physical unitary gives exactly the actual bundled coarse state.
Source: SCP10, geometric step of Observation 6.6. -/
theorem twoByTwoPhysicalRegroupingIsometry_fineState
    (a : FV → (Fin 4 → G) → P → ℂ) :
    twoByTwoPhysicalRegroupingIsometry (WithLp.toLp 2 (twoByTwoFineState a)) =
      WithLp.toLp 2 (graphBondNetwork (twoByTwoBundledGraphSite a)) := by
  apply WithLp.ofLp_injective 2
  funext τ
  change twoByTwoFineState a (twoByTwoPhysicalEquiv.symm τ) = _
  rw [twoByTwoFineState, torusBondNetwork_eq_twoByTwoBundledGraphSite,
    Equiv.apply_symm_apply]

/-- The product of actual four-site physical ranges, expressed back on the
fine Hilbert space by the inverse physical grouping. It retains all support
directions and makes no assertion about unused ambient directions.
Source: SCP10, physical support restriction in Observations 6.4–6.6. -/
def twoByTwoFinePhysicalSupport (a : FV → (Fin 4 → G) → P → ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (FV → P)) :=
  (Matrix.toEuclideanLin (LinearMap.toMatrix' (graphPhysicalProductMap
    (fun v s η => twoByTwoBundledGraphSite a v η s)))).range.comap
      twoByTwoPhysicalRegroupingIsometry.toLinearEquiv.toLinearMap

omit [Group G] [DecidableEq P] in
/-- The actual fine state belongs to the derived physical support.
Source: SCP10, Observations 6.4–6.6. -/
theorem twoByTwoFineState_mem_physicalSupport (a : FV → (Fin 4 → G) → P → ℂ) :
    WithLp.toLp 2 (twoByTwoFineState a) ∈ twoByTwoFinePhysicalSupport a := by
  change twoByTwoPhysicalRegroupingIsometry (WithLp.toLp 2 (twoByTwoFineState a)) ∈
    (Matrix.toEuclideanLin (LinearMap.toMatrix' (graphPhysicalProductMap
      (fun v s η => twoByTwoBundledGraphSite a v η s)))).range
  rw [twoByTwoPhysicalRegroupingIsometry_fineState]
  exact graphBondNetwork_mem_euclideanRange_productSiteMap _

/-- Grouping the physical registers restricts to an isometric equivalence of
the fine support and the actual product block support. -/
def twoByTwoPhysicalSupportRegrouping (a : FV → (Fin 4 → G) → P → ℂ) :
    twoByTwoFinePhysicalSupport a ≃ₗᵢ[ℂ]
      (Matrix.toEuclideanLin (LinearMap.toMatrix' (graphPhysicalProductMap
        (fun v s η => twoByTwoBundledGraphSite a v η s)))).range :=
  { twoByTwoPhysicalRegroupingIsometry.toLinearEquiv.ofSubmodule' _ with
    norm_map' x := twoByTwoPhysicalRegroupingIsometry.norm_map x.val }

private def tgEndpointEquiv (v : TV) :
    IncidentEdge TG v ≃
      IncidentEndpoint (graphEdgeTail (Γ := TG)) graphEdgeHead v where
  toFun := graphIncidentEndpoint v
  invFun := graphEndpointIncident v
  left_inv _ := Subtype.ext rfl
  right_inv := graphIncidentEndpoint_endpointIncident v

omit [DecidableEq P] in
/-- The actual fine PEPS is mapped, by a derived Hilbert-space isometry on
its physical support, to the canonical coarse regular PEPS times one normalized
Bell pair per coarse edge. The isometry is obtained directly from the
directed-multigraph disentangler `exists_regularMultigraphPhysicalSupportIsometry`
on `(graphEdgeTail, graphEdgeHead)`, acting by physical grouping followed by
local normalized block adjoints and local relative-coordinate permutations.
Every positive block factor and Bell normalization is explicit. No global
factorization, block Gram identity, or state-support premise is supplied.
Source: SCP10, Observations 6.5–6.6, lines 1875–1909.

The coarse canonical site is support-isometrically equivalent to any original
four-leg regular G-isometric site by `IsGIsometric.exists_torusCanonicalSupportEquiv`.
Both coarse periods are at least three here; see
`exists_regularTwoByTwoMultigraphPhysicalSupportIsometry` for all `w, h ≥ 1`. -/
theorem exists_regularTwoByTwoPhysicalSupportIsometry
    (a : FV → (Fin 4 → G) → P → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (Fin 4)) (regularSiteMap (a v))) :
    ∃ c : TV → ℝ, (∀ v, 0 < c v) ∧
      ∃ I : twoByTwoFinePhysicalSupport a →ₗᵢ[ℂ]
        EuclideanSpace ℂ (((v : TV) → IncidentEdge TG v → G) ×
          ((v : TV) → IncidentEdge TG v → (Unit → G))),
        (∀ x σ, (I x).ofLp σ =
          regularMultigraphPhysicalDisentangler
            (graphEdgeTail (Γ := TG)) graphEdgeHead (fun _ => Unit)
            (fun v η s => twoByTwoBundledGraphSite a v
              (fun f => η (graphIncidentEndpoint v f)) s) c
            (fun τ => x.val (twoByTwoPhysicalEquiv.symm τ))
            (fun v p => σ.1 v (graphEndpointIncident v p),
             fun v p => σ.2 v (graphEndpointIncident v p))) ∧
        I ⟨WithLp.toLp 2 (twoByTwoFineState a), twoByTwoFineState_mem_physicalSupport a⟩ =
          WithLp.toLp 2 (fun σ => (∏ v, (Real.sqrt (c v) : ℂ)) *
            (Real.sqrt (Fintype.card (Unit → G) : ℝ) : ℂ) ^ Fintype.card (Edge TG) *
              graphBondNetwork (graphAveragingSite (leftRegularMatrix G)) σ.1 *
                regularGraphNormalizedBell Unit σ.2) := by
  classical
  let tail := graphEdgeTail (Γ := TG)
  let head := graphEdgeHead (Γ := TG)
  let A : (v : TV) → LocalConfig tail head (fun _ => G × (Unit → G)) v → (Fin 4 → P) → ℂ :=
    fun v η s => twoByTwoBundledGraphSite a v (fun f => η (graphIncidentEndpoint v f)) s
  have hA (v : TV) :
      IsGIsometric
        (DependentBondNetwork.incidentRepresentation tail head
          (fun _ => G × (Unit → G)) (fun _ => regularBundleMatrix Unit) v)
        (DependentBondNetwork.localSiteMap tail head (fun _ => G × (Unit → G)) A v) := by
    let Ev : LocalConfig tail head (fun _ => G × (Unit → G)) v ≃
        (IncidentEdge TG v → G × (Unit → G)) :=
      (tgEndpointEquiv v).symm.arrowCongr (Equiv.refl _)
    refine (isGIsometric_twoByTwoBundledGraphSite a ha v).of_coordinateEquiv
      Ev (Equiv.refl (Fin 4 → P)) ?_ ?_
    · intro g x; funext θ
      rw [Function.comp_apply, incidentRepresentation_regularBundle_apply,
        graphIncidentRepresentation_regularBundle_apply]; rfl
    · intro x; funext s
      change (∑ η, A v η s * x η) = ∑ θ, twoByTwoBundledGraphSite a v θ s * x (Ev.symm θ)
      rw [← Ev.sum_comp]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [Equiv.symm_apply_apply]; rfl
  obtain ⟨c, hc, Im, hIm, hstate⟩ :=
    exists_regularMultigraphPhysicalSupportIsometry tail head (fun _ => Unit) A hA
  let Eall : ((v : TV) → LocalConfig tail head (fun _ => G × (Unit → G)) v) ≃
      ((v : TV) → IncidentEdge TG v → G × (Unit → G)) :=
    Equiv.piCongrRight fun v => (tgEndpointEquiv v).symm.arrowCongr (Equiv.refl _)
  have hRange :
      (Matrix.toEuclideanLin (LinearMap.toMatrix' (graphPhysicalProductMap
        (fun v s η => twoByTwoBundledGraphSite a v η s)))).range =
      (Matrix.toEuclideanLin (Matrix.piKronecker (fun v s η => A v η s))).range := by
    ext y
    simp only [LinearMap.mem_range, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨WithLp.toLp 2 (fun η => x.ofLp (Eall η)), ?_⟩
      apply WithLp.ofLp_injective 2; funext τ
      change (Matrix.piKronecker (fun v s η => A v η s) *ᵥ (fun η => x.ofLp (Eall η))) τ =
        (LinearMap.toMatrix' (graphPhysicalProductMap
          (fun v s η => twoByTwoBundledGraphSite a v η s)) *ᵥ x.ofLp) τ
      rw [LinearMap.toMatrix'_mulVec]
      simp only [graphPhysicalProductMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        graphPhysicalProductMatrix]
      rw [← Eall.sum_comp]
      rfl
    · rintro ⟨x, rfl⟩
      refine ⟨WithLp.toLp 2 (fun θ => x.ofLp (Eall.symm θ)), ?_⟩
      apply WithLp.ofLp_injective 2; funext τ
      change (LinearMap.toMatrix' (graphPhysicalProductMap
          (fun v s η => twoByTwoBundledGraphSite a v η s)) *ᵥ (fun θ => x.ofLp (Eall.symm θ))) τ =
        (Matrix.piKronecker (fun v s η => A v η s) *ᵥ x.ofLp) τ
      rw [LinearMap.toMatrix'_mulVec]
      simp only [graphPhysicalProductMap, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        graphPhysicalProductMatrix]
      rw [← Eall.sum_comp]
      refine Finset.sum_congr rfl fun η _ => ?_
      simp only [Equiv.symm_apply_apply]; rfl
  let R : EuclideanSpace ℂ
        (((v : TV) → LocalConfig tail head (fun _ => G) v) ×
          ((v : TV) → LocalConfig tail head (fun _ => Unit → G) v)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ
        (((v : TV) → IncidentEdge TG v → G) ×
          ((v : TV) → IncidentEdge TG v → (Unit → G))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      ((Equiv.piCongrRight fun v => (tgEndpointEquiv v).symm.arrowCongr (Equiv.refl G)).prodCongr
        (Equiv.piCongrRight fun v =>
          (tgEndpointEquiv v).symm.arrowCongr (Equiv.refl (Unit → G))))
  let I : twoByTwoFinePhysicalSupport a →ₗᵢ[ℂ]
      EuclideanSpace ℂ (((v : TV) → IncidentEdge TG v → G) ×
        ((v : TV) → IncidentEdge TG v → (Unit → G))) :=
    R.toLinearIsometry.comp (Im.comp
      ((LinearIsometryEquiv.ofEq _ _ hRange).toLinearIsometry.comp
        (twoByTwoPhysicalSupportRegrouping a).toLinearIsometry))
  refine ⟨c, hc, I, fun x σ => ?_, ?_⟩
  · exact congrFun (hIm _) (fun v p => σ.1 v (graphEndpointIncident v p),
      fun v p => σ.2 v (graphEndpointIncident v p))
  · have hnetA : network tail head (fun _ => G × (Unit → G)) A
        (fun _ => regularBundleMatrix Unit 1) = graphBondNetwork (twoByTwoBundledGraphSite a) := by
      funext τ
      simp only [map_one]
      exact sum_identityWeight_mul (fun _ => G × (Unit → G))
        (fun β => ∏ v, A v (endpointSiteEquiv tail head _ β v) (τ v))
    have harg : (LinearIsometryEquiv.ofEq _ _ hRange)
          (twoByTwoPhysicalSupportRegrouping a
            ⟨WithLp.toLp 2 (twoByTwoFineState a), twoByTwoFineState_mem_physicalSupport a⟩) =
        ⟨WithLp.toLp 2 (network tail head (fun _ => G × (Unit → G)) A
            (fun _ => regularBundleMatrix Unit 1)),
          network_mem_euclideanRange_piKronecker_siteMap tail head A _⟩ := by
      apply Subtype.ext
      change twoByTwoPhysicalRegroupingIsometry (WithLp.toLp 2 (twoByTwoFineState a)) =
        WithLp.toLp 2 (network tail head (fun _ => G × (Unit → G)) A
          (fun _ => regularBundleMatrix Unit 1))
      rw [twoByTwoPhysicalRegroupingIsometry_fineState]
      exact congrArg (WithLp.toLp 2) hnetA.symm
    change R (Im ((LinearIsometryEquiv.ofEq _ _ hRange)
      (twoByTwoPhysicalSupportRegrouping a
        ⟨WithLp.toLp 2 (twoByTwoFineState a), twoByTwoFineState_mem_physicalSupport a⟩))) = _
    rw [harg, hstate (fun _ => (1 : G))]
    apply WithLp.ofLp_injective 2; funext σ
    have havg :
        network tail head (fun _ => G)
          (DependentBondNetwork.averagingSite tail head (fun _ => G)
            (fun _ => leftRegularMatrix G))
          (fun _ => leftRegularMatrix G 1)
          (fun v p => σ.1 v (graphEndpointIncident v p)) =
        graphBondNetwork (graphAveragingSite (leftRegularMatrix G)) σ.1 := by
      simp only [map_one]
      refine (sum_identityWeight_mul (fun _ => G)
        (fun β => ∏ v, DependentBondNetwork.averagingSite tail head (fun _ => G)
          (fun _ => leftRegularMatrix G) v (endpointSiteEquiv tail head _ β v)
          (fun p => σ.1 v (graphEndpointIncident v p)))).trans ?_
      refine Finset.sum_congr rfl fun (η : Edge TG → G) _ =>
        Finset.prod_congr rfl fun v _ => ?_
      rw [DependentBondNetwork.averagingSite_apply]
      unfold graphAveragingSite
      congr 1; refine Finset.sum_congr rfl fun g _ => ?_
      unfold DependentBondNetwork.incidentMatrix
      rw [← (tgEndpointEquiv v).prod_comp]
      refine Finset.prod_congr rfl fun f _ => ?_
      change (if (if f.1.1.1 = v then false else true) then
          leftRegularMatrix G g (σ.1 v f) (η f.1)
        else leftRegularMatrix G g⁻¹ (η f.1) (σ.1 v f)) = _
      by_cases hf : f.1.1.1 = v <;> simp [hf]
    have hbell :
        regularMultigraphNormalizedBell tail head (fun _ => Unit)
          (fun v p => σ.2 v (graphEndpointIncident v p)) =
        regularGraphNormalizedBell Unit σ.2 := by
      simp only [regularMultigraphNormalizedBell, regularGraphNormalizedBell,
        regularMultigraphResidualBell, regularGraphResidualBell,
        Fintype.card_fun, Fintype.card_unit, pow_one, Finset.prod_const, Finset.card_univ]
      congr 1
    have hscale :
        (∏ _e : Edge TG, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card Unit) : ℂ)) =
          (Real.sqrt (Fintype.card (Unit → G) : ℝ) : ℂ) ^ Fintype.card (Edge TG) := by
      simp
    change (((∏ v, (Real.sqrt (c v) : ℂ)) *
        (∏ _e : Edge TG, (Real.sqrt ((Fintype.card G : ℝ) ^ Fintype.card Unit) : ℂ))) *
      (network tail head (fun _ => G)
          (DependentBondNetwork.averagingSite tail head (fun _ => G)
            (fun _ => leftRegularMatrix G))
          (fun _ => leftRegularMatrix G 1)
          (fun v p => σ.1 v (graphEndpointIncident v p)) *
        regularMultigraphNormalizedBell tail head (fun _ => Unit)
          (fun v p => σ.2 v (graphEndpointIncident v p)))) = _
    rw [havg, hbell, hscale]
    ring

end SimpleGraphTorus

end TNLean.PEPS
