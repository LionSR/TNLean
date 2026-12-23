/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.ParentHamiltonian.Torus.TorusNativeFluxHolonomy
import TNLean.PEPS.Injectivity.Flux.RegularCycleFluxMeasurement
import TNLean.PEPS.Tensor.GraphState.RegularOpenRegion
import TNLean.PEPS.Injectivity.Charge.RegularTwistedStateNonzero
import TNLean.PEPS.Injectivity.TorusSector.TorusDualFluxString
import TNLean.PEPS.FundamentalTheorem.Normal.RegionInsertion.AbsorbedEquality

/-!
# Closed-walk holonomy and annular obstructions to vacuum reduced density

On any connected physical observation region, the complete closed-walk
measurement distinguishes actual regular bond insertions with different
holonomy conjugacy classes. Its action on every open boundary column passes to
the actual closed coefficient cut, forcing unequal trace-normalized row Gram
matrices while deriving both cuts nonzero.

Specialized to the seven-by-seven native torus, observing the twelve physical
sites on the perimeter of the square `[0, 3] × [0, 3]` excludes every physical
corner of both endpoint plaquettes of a four-step eastward native dual string
from `(1, 1)` to `(5, 1)`. Yet the perimeter holonomy equals `g⁻¹`, so the
normalized observed density differs from vacuum for every nonidentity element
of any finite group and every native regular `G`-isometric tensor.

Source: physical Wilson-loop obstruction to endpoint-only vacuum-density
wording in SCP10, arXiv:1001.3807v3, Lemma 6.14 and Theorem 6.15, local source
lines 2199–2267.

**Scope restriction (periods at least three for native torus obstructions):**
The general graph holonomy separation
`regularPhysicalCutMatrix_normalized_reduced_ne_of_closedWalk_holonomy` holds on
any finite simple graph; the native torus specialization
`IsGIsometric.torusBond_normalized_density_ne_of_closedWalk_holonomy` requires
`3 ≤ width` and `3 ≤ height` (via the simple-graph contraction identification),
and `IsGIsometric.torusAnnularFlux_normalized_density_ne_vacuum` is an explicit
`7 × 7` counterexample. See
`docs/paper-gaps/scp10_dual_flux_string_deformation.tex`.
-/

noncomputable section
open scoped Matrix ComplexOrder
open ManyBody (Edge)
namespace TNLean.PEPS

section WilsonDensityObstruction

private theorem normalized_gram_ne_of_left_action
    {P Q : Type*} [Fintype P] [Fintype Q]
    (M N : Matrix P Q ℂ) (L : Matrix P P ℂ)
    (hM : M ≠ 0) (hLM : L * M = M) (hLN : L * N = 0) :
    (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) ≠
      (N * N.conjTranspose).trace⁻¹ • (N * N.conjTranspose) := by
  have ht : (M * M.conjTranspose).trace ≠ 0 :=
    mt Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hM
  intro he
  have h := congrArg (fun K => L * K) he
  rw [Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hLM, hLN, Matrix.zero_mul, smul_zero] at h
  have hz := (smul_eq_zero.mp h).resolve_left (inv_ne_zero ht)
  exact hM (Matrix.self_mul_conjTranspose_eq_zero.mp hz)

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}

omit [DecidableEq G] in
private theorem cut_ne_zero
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (R : Finset V) (u : Edge Γ → G) :
    regularPhysicalCutMatrix (regularTwistedSite a u) R ≠ 0 := by
  intro hz
  apply stateCoeff_regularTwistedSite_ne_zero_of_isGInjective a
    (fun v => (ha v).toIsGInjective) u
  funext σ
  have h := congrFun (congrFun hz (fun v => σ v.val)) (fun v => σ v.val)
  simpa only [regularPhysicalCutMatrix, assembleRegionσ_restrict,
    Matrix.zero_apply, Pi.zero_apply] using h

omit [DecidableEq G] in
/-- Different conjugacy classes of holonomy on an actual observed closed
walk force different normalized observed densities of the actual regular
PEPS cuts. Both cuts are derived nonzero. The region need only be connected;
neither its complement nor its closed-cell realization is restricted.
Source: SCP10, physical flux detection in Theorem 6.15. -/
theorem regularPhysicalCutMatrix_normalized_reduced_ne_of_closedWalk_holonomy
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v)))
    (R : Finset V) (hR : (Γ.induce (R : Set V)).Connected)
    (o : {v : V // v ∈ R}) (p : (Γ.induce (R : Set V)).Walk o o)
    (u v : Edge Γ → G)
    (hc : ConjClasses.mk (regularWalkHolonomy (regularRegionInternalOperators R u) p) ≠
      ConjClasses.mk (regularWalkHolonomy (regularRegionInternalOperators R v) p)) :
    let M := regularPhysicalCutMatrix (regularTwistedSite a u) R
    let N := regularPhysicalCutMatrix (regularTwistedSite a v) R
    M ≠ 0 ∧ N ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) ≠
        (N * N.conjTranspose).trace⁻¹ • (N * N.conjTranspose) := by
  classical
  obtain ⟨Q, _, _, _, hQ⟩ := exists_regularClosedWalkClass_physicalMeasurement a ha R hR o p
  let C := some (ConjClasses.mk (regularWalkHolonomy (regularRegionInternalOperators R u) p))
  have hu : Q C * regularPhysicalCutMatrix (regularTwistedSite a u) R =
      regularPhysicalCutMatrix (regularTwistedSite a u) R := by
    have h := mul_regularPhysicalCutMatrix_eq_ite_of_openRegion_eigen
      (regularTwistedSite a u) R (Q C) _ (fun θ => hQ u θ C)
    simpa only [C, ite_true] using h
  have hv : Q C * regularPhysicalCutMatrix (regularTwistedSite a v) R = 0 := by
    have h := mul_regularPhysicalCutMatrix_eq_ite_of_openRegion_eigen
      (regularTwistedSite a v) R (Q C) _ (fun θ => hQ v θ C)
    simpa only [C, Option.some.injEq, ite_eq_right hc] using h
  exact ⟨cut_ne_zero a ha R u, cut_ne_zero a ha R v,
    normalized_gram_ne_of_left_action _ _ (Q C) (cut_ne_zero a ha R u) hu hv⟩

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local instance wilsonWidthOne : Fact (1 < width) :=
  ⟨by have := Fact.out (p := 2 < width); omega⟩
local instance wilsonHeightOne : Fact (1 < height) :=
  ⟨by have := Fact.out (p := 2 < height); omega⟩
local notation "X" => TorusVertex width height
local notation "Γₜ" => torusGraph width height

/-- The closed-walk obstruction acts on the actual native inserted-matrix
cuts. Different computed holonomy classes on an observed closed walk imply
different normalized native densities, even for observations with holes.
Source: SCP10, Theorem 6.15; no density inequality is supplied as a premise. -/
theorem IsGIsometric.torusBond_normalized_density_ne_of_closedWalk_holonomy
    {A : G → G → G → G → Fin d → ℂ}
    (hA : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap A))
    (R : Finset X) (hR : ((Γₜ).induce (R : Set X)).Connected)
    (o : {v : X // v ∈ R}) (w : ((Γₜ).induce (R : Set X)).Walk o o)
    (p q : TorusBondLabels width height G)
    (hc : ConjClasses.mk (regularWalkHolonomy
        (regularRegionInternalOperators R (torusGraphRegularLabels p.1 p.2)) w) ≠
      ConjClasses.mk (regularWalkHolonomy
        (regularRegionInternalOperators R (torusGraphRegularLabels q.1 q.2)) w)) :
    let M := torusBondRegularPhysicalCutMatrix A p R
    let N := torusBondRegularPhysicalCutMatrix A q R
    M ≠ 0 ∧ N ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) ≠
        (N * N.conjTranspose).trace⁻¹ • (N * N.conjTranspose) := by
  simpa only [torusBondRegularPhysicalCutMatrix_eq_regularPhysicalCutMatrix] using
    regularPhysicalCutMatrix_normalized_reduced_ne_of_closedWalk_holonomy
      (torusIncidentSite A) (fun v => hA.isGIsometric_torusIncidentSite v)
      R hR o w (torusGraphRegularLabels p.1 p.2) (torusGraphRegularLabels q.1 q.2) hc

end WilsonDensityObstruction

section AnnularFluxObstruction

local instance annularPeriodThree : Fact (2 < 7) := ⟨by decide⟩
local instance annularPeriodOne : Fact (1 < 7) := ⟨by decide⟩
local notation "X" => TorusVertex 7 7
local notation "Γ₇" => torusGraph 7 7
local instance annularFluxQuiver : Quiver X := torusDualQuiver 7 7

/-- The counterclockwise twelve-edge physical perimeter of a four-by-four
square in the seven-by-seven torus. Its two-by-two interior is unobserved. -/
def torusAnnularObservationWalk : (Γ₇).Walk (0, 0) (0, 0) :=
  .cons (torusGraph_adj_right 0 0)
    (.cons (torusGraph_adj_right 1 0)
      (.cons (torusGraph_adj_right 2 0)
        (.cons (torusGraph_adj_up 3 0)
          (.cons (torusGraph_adj_up 3 1)
            (.cons (torusGraph_adj_up 3 2)
              (.cons (torusGraph_adj_right 2 3).symm
                (.cons (torusGraph_adj_right 1 3).symm
                  (.cons (torusGraph_adj_right 0 3).symm
                    (.cons (torusGraph_adj_up 0 2).symm
                      (.cons (torusGraph_adj_up 0 1).symm
                        (.cons (torusGraph_adj_up 0 0).symm .nil)))))))))))

/-- The twelve observed perimeter sites; the four interior physical sites
and the sites beyond the square are excluded. -/
def torusAnnularObservationRegion : Finset X := torusAnnularObservationWalk.support.toFinset

/-- An actual native open dual string from inside the observed ring to the
exterior: four labelled east steps from `(1, 1)` to `(5, 1)`. -/
def torusAnnularFluxPath : TorusDualPath ((1, 1) : X) (5, 1) := by
  have h5 : (1 : ZMod 7) + 1 + 1 + 1 + 1 = 5 := by norm_num
  simpa only [h5] using
    (((Quiver.Path.nil.cons (TorusDualStep.east (1 : ZMod 7) (1 : ZMod 7))).cons
      (TorusDualStep.east (1 + 1) 1)).cons
        (TorusDualStep.east (1 + 1 + 1) 1)).cons (TorusDualStep.east (1 + 1 + 1 + 1) 1)

/-- All four physical corners of each endpoint plaquette of the explicit
annular string lie outside the observed ring. -/
theorem torusAnnularFluxPath_endpoint_corners_outside :
    ∀ a ∈ ({(1, 1), (5, 1)} : Finset X),
      a ∉ torusAnnularObservationRegion ∧
      (a.1 + 1, a.2) ∉ torusAnnularObservationRegion ∧
      (a.1, a.2 + 1) ∉ torusAnnularObservationRegion ∧
      (a.1 + 1, a.2 + 1) ∉ torusAnnularObservationRegion := by
  decide

private theorem annular_connected :
    ((Γ₇).induce (torusAnnularObservationRegion : Set X)).Connected := by
  have hR : (torusAnnularObservationRegion : Set X) =
      {v | v ∈ torusAnnularObservationWalk.support} := by
    ext v
    simp [torusAnnularObservationRegion]
  rw [hR]
  exact torusAnnularObservationWalk.connected_induce_support

private def annularRoot : {v : X // v ∈ torusAnnularObservationRegion} :=
  ⟨(0, 0), List.mem_toFinset.mpr torusAnnularObservationWalk.start_mem_support⟩

private theorem annular_support : ∀ x ∈ torusAnnularObservationWalk.support,
    x ∈ (torusAnnularObservationRegion : Set X) :=
  fun _ h => List.mem_toFinset.mpr h

private def annularInducedWalk :
    ((Γ₇).induce (torusAnnularObservationRegion : Set X)).Walk annularRoot annularRoot :=
  torusAnnularObservationWalk.induce (torusAnnularObservationRegion : Set X) annular_support

variable {G : Type*} [Group G]

private theorem directed_right (u v : X → G) (x y : ZMod 7)
    (h : (Γ₇).Adj (x, y) (x + 1, y)) :
    regularDirectedTransport (v := (x, y)) (w := (x + 1, y))
      (torusGraphRegularLabels u v) h = u (x, y) :=
  torusNativeRightTransport_torusGraphRegularLabels u v (x, y)

private theorem directed_up (u v : X → G) (x y : ZMod 7)
    (h : (Γ₇).Adj (x, y) (x, y + 1)) :
    regularDirectedTransport (v := (x, y)) (w := (x, y + 1))
      (torusGraphRegularLabels u v) h = (v (x, y))⁻¹ :=
  torusNativeUpTransport_torusGraphRegularLabels u v (x, y)

private theorem directed_left (u v : X → G) (x y : ZMod 7)
    (h : (Γ₇).Adj (x + 1, y) (x, y)) :
    regularDirectedTransport (v := (x + 1, y)) (w := (x, y))
      (torusGraphRegularLabels u v) h = (u (x, y))⁻¹ := by
  simpa only [directed_right] using
    regularDirectedTransport_symm (v := (x, y)) (w := (x + 1, y))
      (torusGraphRegularLabels u v) h.symm

private theorem directed_down (u v : X → G) (x y : ZMod 7)
    (h : (Γ₇).Adj (x, y + 1) (x, y)) :
    regularDirectedTransport (v := (x, y + 1)) (w := (x, y))
      (torusGraphRegularLabels u v) h = v (x, y) := by
  simpa only [directed_up, inv_inv] using
    regularDirectedTransport_symm (v := (x, y)) (w := (x, y + 1))
      (torusGraphRegularLabels u v) h.symm

private theorem annular_holonomy (g : G) :
    regularWalkHolonomy
      (torusGraphRegularLabels (torusDualFluxLabels g torusAnnularFluxPath).1
        (torusDualFluxLabels g torusAnnularFluxPath).2) torusAnnularObservationWalk = g⁻¹ := by
  simp only [torusAnnularObservationWalk, regularWalkHolonomy_cons,
    regularWalkHolonomy_nil, directed_right, directed_up, directed_left, directed_down]
  have h02 : (0 : ZMod 7) ≠ 2 := by decide
  have h03 : (0 : ZMod 7) ≠ 3 := by decide
  have h04 : (0 : ZMod 7) ≠ 4 := by decide
  have h05 : (0 : ZMod 7) ≠ 5 := by decide
  have h21 : (2 : ZMod 7) ≠ 1 := by decide
  have h32 : (3 : ZMod 7) ≠ 2 := by decide
  have h34 : (3 : ZMod 7) ≠ 4 := by decide
  have h35 : (3 : ZMod 7) ≠ 5 := by decide
  norm_num [torusDualFluxLabels, torusFluxPowerLabels, torusAnnularFluxPath,
    torusDualPathCrossings, TorusDualStep.crossings, torusPointMass,
    h02, h03, h04, h05, h21, h32, h34, h35]

private theorem annular_vacuum_holonomy :
    regularWalkHolonomy (torusGraphRegularLabels (1 : X → G) 1)
      torusAnnularObservationWalk = 1 := by
  simp only [torusAnnularObservationWalk, regularWalkHolonomy_cons,
    regularWalkHolonomy_nil, directed_right, directed_up, directed_left, directed_down,
    Pi.one_apply, inv_one, one_mul]

private theorem induced_holonomy (u : Edge (Γ₇) → G) :
    regularWalkHolonomy (regularRegionInternalOperators torusAnnularObservationRegion u)
      annularInducedWalk = regularWalkHolonomy u torusAnnularObservationWalk := by
  unfold annularInducedWalk annularRoot
  rw [regularWalkHolonomy_inducedWalk, SimpleGraph.Walk.map_induce]
  rfl

variable [Fintype G] [DecidableEq G]

/-- An explicit endpoint-free observed ring distinguishes the normalized
density of an actual native open flux string from vacuum. Both cuts are
derived nonzero. Every physical corner of both endpoint plaquettes is
unobserved, as proved above. This gives a rigorous annular limitation of
endpoint-only wording in SCP10, Lemma 6.14, for any nonidentity finite-group
flux and any native regular `G`-isometric tensor. -/
theorem IsGIsometric.torusAnnularFlux_normalized_density_ne_vacuum {d : ℕ}
    {A : G → G → G → G → Fin d → ℂ}
    (hA : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap A))
    (g : G) (hg : g ≠ 1) :
    let M := torusBondRegularPhysicalCutMatrix A (torusDualFluxLabels g torusAnnularFluxPath)
      torusAnnularObservationRegion
    let M₀ := torusBondRegularPhysicalCutMatrix A 1 torusAnnularObservationRegion
    M ≠ 0 ∧ M₀ ≠ 0 ∧
      (M * M.conjTranspose).trace⁻¹ • (M * M.conjTranspose) ≠
        (M₀ * M₀.conjTranspose).trace⁻¹ • (M₀ * M₀.conjTranspose) := by
  apply hA.torusBond_normalized_density_ne_of_closedWalk_holonomy
    torusAnnularObservationRegion annular_connected annularRoot annularInducedWalk
    (torusDualFluxLabels g torusAnnularFluxPath) 1
  rw [induced_holonomy, induced_holonomy, annular_holonomy]
  change ConjClasses.mk g⁻¹ ≠ ConjClasses.mk
    (regularWalkHolonomy (torusGraphRegularLabels (1 : X → G) 1) torusAnnularObservationWalk)
  rw [annular_vacuum_holonomy]
  intro hc
  have hi : g⁻¹ = 1 := by
    simpa only [ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left] using hc
  exact hg (inv_eq_one.mp hi)

end AnnularFluxObstruction

end TNLean.PEPS
