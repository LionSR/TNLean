/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.TorusSector.TorusDualOpenDeformation
public import TNLean.PEPS.ParentHamiltonian.Torus.TorusNativeFluxHolonomy
public import TNLean.PEPS.Graph.DualHomotopy.TorusDualWinding
import TNLean.PEPS.Graph.DualHomotopy.TorusDualHomotopyAvoidance
import TNLean.PEPS.Injectivity.Flux.TorusPlaquetteFluxMeasurement
import TNLean.PEPS.Injectivity.TorusSector.TorusGroupGaugeContraction

/-!
# Labelled-bond torus plaquette parent interactions for all periods at least two

On `TorusLabelledBond width height` (`width, height ≥ 2`, including parallel-bond tori `width = 2`
or `height = 2`), every plaquette `q = (x, y)` has four distinct corners and four distinct internal
labelled bonds `torusLabelledPlaquetteBonds q`, defining `torusLabelledPlaquetteGroundSpace`,
`IsTorusLabelledPlaquetteParent`, and `torusLabelledPlaquetteProjector` (which agree with the
simple-graph plaquette parent for `width, height ≥ 3`). Across all `width, height ≥ 2`, gauge
invariance yields fixed-endpoint dual deformation invariance and local plaquette parent annihilation
away from flux endpoints, on all closed dual loops, and on all commuting torus closures `(g, h)`.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807, Definition 5.6, Theorem 5.5,
Definition 6.13, and Lemma 6.14, local source lines 1440–1525 and 2174–2214.
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open TNLean.Network.DependentBondNetwork

namespace TNLean.PEPS

private theorem congr_site4 {V Phys : Type*} (a : V → V → V → V → Phys → ℂ)
    {t₁ t₂ r₁ r₂ b₁ b₂ l₁ l₂ : V} {s : Phys}
    (ht : t₁ = t₂) (hr : r₁ = r₂) (hb : b₁ = b₂) (hl : l₁ = l₂) :
    a t₁ r₁ b₁ l₁ s = a t₂ r₂ b₂ l₂ s := by subst ht hr hb hl; rfl

/-! ### Labelled-bond torus contractions and dual-path deformation -/

section LabelledContraction

variable {width height : ℕ} [NeZero width] [NeZero height]
variable {G V : Type*} [Group G] [Fintype V]
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height

open Classical in
/-- Place a four-leg site tensor `a` (top, right, down, left) at every site of
`TorusLabelledBond width height` for all positive `width, height`. Source: SCP10, Def. 5.1. -/
def torusLabelledSiteTensor {Phys : Type*} (a : V → V → V → V → Phys → ℂ) (v : TV)
    (η : LocalConfig torusLabelledBondTail torusLabelledBondHead (fun _ ↦ V) v)
    (s : Phys) : ℂ :=
  let c := torusLocalTupleEquiv v η; a c.1 c.2.1 c.2.2.1 c.2.2.2 s

omit [NeZero width] [NeZero height] [Fintype V] in
/-- Evaluating `torusLabelledSiteTensor` on `endpointSiteEquiv` reads the four incident legs. -/
theorem torusLabelledSiteTensor_endpointSiteEquiv {Phys : Type*}
    (a : V → V → V → V → Phys → ℂ) (β : EndpointConfig (fun _ : TB ↦ V)) (v : TV)
    (s : Phys) :
    torusLabelledSiteTensor a v
        (endpointSiteEquiv torusLabelledBondTail torusLabelledBondHead (fun _ ↦ V) β v) s =
      a (β ((v, true), true)) (β ((v, false), false))
        (β (((v.1, v.2 - 1), true), false)) (β (((v.1 - 1, v.2), false), true)) s := rfl

/-- Assign `U (p.1 v)` on horizontal bonds and `U (p.2 v)` on vertical bonds. SCP10, Def. 6.13. -/
def torusLabelledBondMatrix [DecidableEq V] (U : G →* Matrix V V ℂ)
    (p : TorusBondLabels width height G) (e : TB) : Matrix V V ℂ :=
  if e.2 then U (p.2 e.1) else U (p.1 e.1)

/-- Closed labelled-bond multigraph PEPS contraction on `TorusLabelledBond width height` with
arbitrary bond matrices `O`, for all positive `width, height`. Source: SCP10, Def. 6.13. -/
def torusLabelledNetworkState {Phys : Type*} (a : V → V → V → V → Phys → ℂ)
    (O : TB → Matrix V V ℂ) (σ : TV → Phys) : ℂ :=
  network torusLabelledBondTail torusLabelledBondHead (fun _ ↦ V) (torusLabelledSiteTensor a) O σ

/-- The labelled-bond contraction equals `torusBondNetwork` for all positive `width, height`. -/
theorem torusLabelledNetworkState_eq_torusBondNetwork {Phys : Type*}
    (a : V → V → V → V → Phys → ℂ) (O : TB → Matrix V V ℂ) (σ : TV → Phys) :
    torusLabelledNetworkState a O σ =
      torusBondNetwork (fun v c ↦ a c.1 c.2.1 c.2.2.1 c.2.2.2 (σ v))
        (fun v ↦ O (v, false)) (fun v ↦ O (v, true)) := by
  classical
  exact labelledNetwork_eq_torusBondNetwork (fun v c ↦ a c.1 c.2.1 c.2.2.1 c.2.2.2 (σ v)) O

/-- Inserting dual flux matrices on `TorusLabelledBond width height` yields `torusDualFluxState`. -/
theorem torusLabelledNetworkState_dualFlux_eq_torusDualFluxState [DecidableEq V] {Phys : Type*}
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Phys → ℂ) (g : G)
    {a₀ b₀ : TV} (p : TorusDualPath a₀ b₀) :
    torusLabelledNetworkState a (torusDualFluxBondMatrices U g p) =
      torusDualFluxState U (fun _ ↦ a) g p := by
  funext σ; rw [torusLabelledNetworkState_eq_torusBondNetwork]; rfl

/-- `torusGClosure` equals the labelled-bond contraction with `torusBondClosureLabels g h`. -/
theorem torusGClosure_eq_torusLabelledNetworkState [DecidableEq V] {Phys : Type*}
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Phys → ℂ) (g h : G) :
    torusGClosure (width := width) (height := height) U a g h =
      torusLabelledNetworkState a (torusLabelledBondMatrix U (torusBondClosureLabels g h)) := by
  funext σ; rw [torusLabelledNetworkState_eq_torusBondNetwork]; unfold torusGClosure; congr 1
  · funext v; by_cases hv : v.1 + 1 = 0 <;>
      simp [torusLabelledBondMatrix, torusHorizontalClosure, torusBondClosureLabels, hv]
  · funext v; by_cases hv : v.2 + 1 = 0 <;>
      simp [torusLabelledBondMatrix, torusVerticalClosure, torusBondClosureLabels, hv]

/-- Fixed-endpoint generated dual homotopies preserve the labelled-bond torus PEPS state for all
positive `width, height`. Source: SCP10, Lemma 6.14, lines 2199–2214. -/
theorem torusLabelledNetworkState_dualFlux_eq_of_homotopy [DecidableEq V] {Phys : Type*}
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Phys → ℂ)
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep U g = siteMap a)
    {R : Set TV} {a₀ b₀ : TV} {p q : TorusDualPath a₀ b₀}
    (h : TorusDualHomotopy R p q) (g : G) :
    torusLabelledNetworkState a (torusDualFluxBondMatrices U g q) =
      torusLabelledNetworkState a (torusDualFluxBondMatrices U g p) := by
  rw [torusLabelledNetworkState_dualFlux_eq_torusDualFluxState,
    torusLabelledNetworkState_dualFlux_eq_torusDualFluxState]
  exact h.torusDualFluxState_eq U (fun _ ↦ a) (fun _ _ ↦ ha) g

/-- Any two same-endpoint dual paths with equal lifted integer displacement produce the same
labelled-bond torus PEPS state for all positive `width, height`. Source: SCP10, Lemma 6.14. -/
theorem torusLabelledNetworkState_dualFlux_eq_of_displacement_eq [DecidableEq V] {Phys : Type*}
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Phys → ℂ)
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep U g = siteMap a)
    {a₀ b₀ : TV} {p q : TorusDualPath a₀ b₀}
    (hd : torusDualPathDisplacement p = torusDualPathDisplacement q) (g : G) :
    torusLabelledNetworkState a (torusDualFluxBondMatrices U g q) =
      torusLabelledNetworkState a (torusDualFluxBondMatrices U g p) :=
  torusLabelledNetworkState_dualFlux_eq_of_homotopy U a ha
    ((torusDualHomotopy_univ_iff_displacement_eq p q).mpr hd) g

/-- Every closed contractible dual loop acts trivially on the labelled-bond torus PEPS state for
all positive `width, height`. Source: SCP10, Lemma 6.14. -/
theorem torusLabelledNetworkState_contractible_loop_eq_vacuum [DecidableEq V] {Phys : Type*}
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Phys → ℂ)
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep U g = siteMap a)
    {a₀ : TV} (p : TorusDualPath a₀ a₀) (hp : torusDualPathDisplacement p = (0, 0)) (g : G) :
    torusLabelledNetworkState a (torusDualFluxBondMatrices U g p) =
      torusLabelledNetworkState a (fun _ ↦ 1) := by
  let nilPath : TorusDualPath a₀ a₀ := @Quiver.Path.nil TV (torusDualQuiver width height) a₀
  have hnil : torusDualFluxBondMatrices (width := width) (height := height) U g nilPath =
      fun _ ↦ 1 := by
    funext ⟨v, b⟩; cases b <;> simp [nilPath, torusDualFluxBondMatrices, torusDualFluxLabels,
      torusFluxPowerLabels, TorusDualPath.crossings_nil]
  rw [← hnil]
  exact torusLabelledNetworkState_dualFlux_eq_of_displacement_eq U a ha
    (by rw [torusDualPathDisplacement_nil, hp]; rfl) g

end LabelledContraction

/-! ### Labelled `2 × 2` plaquette geometry, ground space, and parent projector -/

section PlaquetteGeometry

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
/-- The four physical corner sites of plaquette `q = (x, y)`. Source: SCP10, Thm. 6.15. -/
def torusLabelledPlaquetteRegion (q : TV) : Finset TV :=
  {(q.1, q.2), (q.1 + 1, q.2), (q.1 + 1, q.2 + 1), (q.1, q.2 + 1)}

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
theorem mem_torusLabelledPlaquetteRegion_iff (q v : TV) :
    v ∈ torusLabelledPlaquetteRegion q ↔
      (v.1 = q.1 ∨ v.1 = q.1 + 1) ∧ (v.2 = q.2 ∨ v.2 = q.2 + 1) := by
  simp only [torusLabelledPlaquetteRegion, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  tauto

/-- Counterclockwise enumeration of the four distinct corner sites of plaquette `q`. -/
def torusLabelledPlaquetteCorner (q : TV) :
    Fin 4 ≃ {v : TV // v ∈ torusLabelledPlaquetteRegion q} where
  toFun | 0 => ⟨(q.1, q.2), by simp [torusLabelledPlaquetteRegion]⟩
        | 1 => ⟨(q.1 + 1, q.2), by simp [torusLabelledPlaquetteRegion]⟩
        | 2 => ⟨(q.1 + 1, q.2 + 1), by simp [torusLabelledPlaquetteRegion]⟩
        | 3 => ⟨(q.1, q.2 + 1), by simp [torusLabelledPlaquetteRegion]⟩
  invFun v := if v.val.1 = q.1 then (if v.val.2 = q.2 then 0 else 3)
    else (if v.val.2 = q.2 then 1 else 2)
  left_inv i := by fin_cases i <;> simp
  right_inv v := by
    obtain ⟨⟨vx, vy⟩, hv⟩ := v
    obtain ⟨rfl | rfl, rfl | rfl⟩ := (mem_torusLabelledPlaquetteRegion_iff q (vx, vy)).mp hv <;>
      simp

omit [NeZero width] [NeZero height] in
/-- For all `width, height ≥ 2`, every plaquette has four distinct corner sites. -/
theorem torusLabelledPlaquetteRegion_card (q : TV) : (torusLabelledPlaquetteRegion q).card = 4 :=
  by simpa only [Fintype.card_coe,
    Fintype.card_fin] using (Fintype.card_congr (torusLabelledPlaquetteCorner q)).symm

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
/-- The four internal labelled bonds of plaquette `q = (x, y)` (excluding wraparound bonds at
`width = 2` or `height = 2`). Source: SCP10, Definition 6.13 and Theorem 6.15. -/
def torusLabelledPlaquetteBonds (q : TV) : Finset TB :=
  {((q.1, q.2), false), ((q.1 + 1, q.2), true), ((q.1, q.2 + 1), false), ((q.1, q.2), true)}

/-- Enumeration of the four internal labelled bonds of `q`: bottom, right, top, left. -/
def torusLabelledPlaquetteBondEquiv (q : TV) :
    Fin 4 ≃ {e : TB // e ∈ torusLabelledPlaquetteBonds q} where
  toFun | 0 => ⟨((q.1, q.2), false), by simp [torusLabelledPlaquetteBonds]⟩
        | 1 => ⟨((q.1 + 1, q.2), true), by simp [torusLabelledPlaquetteBonds]⟩
        | 2 => ⟨((q.1, q.2 + 1), false), by simp [torusLabelledPlaquetteBonds]⟩
        | 3 => ⟨((q.1, q.2), true), by simp [torusLabelledPlaquetteBonds]⟩
  invFun e := if e.val.2 then (if e.val.1.1 = q.1 then 3 else 1)
    else (if e.val.1.2 = q.2 then 0 else 2)
  left_inv i := by fin_cases i <;> simp
  right_inv e := by
    obtain ⟨e, he⟩ := e
    simp only [torusLabelledPlaquetteBonds, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp

omit [NeZero width] [NeZero height] in
/-- For all `width, height ≥ 2`, every plaquette has four distinct internal labelled bonds. -/
theorem torusLabelledPlaquetteBonds_card (q : TV) : (torusLabelledPlaquetteBonds q).card = 4 :=
  by simpa using (Fintype.card_congr (torusLabelledPlaquetteBondEquiv q)).symm

private def labelledOuterBondVal (q : TV) : Fin 4 × Fin 2 → TB
  | (0, 0) => ((q.1, q.2 - 1), true)     | (0, 1) => ((q.1 - 1, q.2), false)
  | (1, 0) => ((q.1 + 1, q.2), false)    | (1, 1) => ((q.1 + 1, q.2 - 1), true)
  | (2, 0) => ((q.1 + 1, q.2 + 1), true) | (2, 1) => ((q.1 + 1, q.2 + 1), false)
  | (3, 0) => ((q.1, q.2 + 1), true)     | (3, 1) => ((q.1 - 1, q.2 + 1), false)

omit [NeZero width] [NeZero height] in
private def labelledOuterBond (q : TV) (p : Fin 4 × Fin 2) :
    {e : TB // e ∉ torusLabelledPlaquetteBonds q} :=
  ⟨labelledOuterBondVal q p, by
    rcases q with ⟨x, y⟩; rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [labelledOuterBondVal, torusLabelledPlaquetteBonds, sub_eq_add_neg]⟩

/-- The four `(top, right, down, left)` virtual tuples at the corners of a `2 × 2` plaquette for
outer boundary labels `θ : Fin 4 × Fin 2 → V` and internal bond labels `x : Fin 4 → V`. -/
def plaquetteCornerTuple {V : Type*} (θ : Fin 4 × Fin 2 → V) (x : Fin 4 → V) :
    Fin 4 → V × V × V × V
  | 0 => (x 3, x 0, θ (0, 0), θ (0, 1)) | 1 => (x 1, θ (1, 0), θ (1, 1), x 0)
  | 2 => (θ (2, 0), θ (2, 1), x 1, x 2) | 3 => (θ (3, 0), x 2, x 3, θ (3, 1))

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Open four-site plaquette contraction summing `torusLabelledPlaquetteBonds q` with identity
operators while keeping all eight outer legs open (`width, height ≥ 2`). SCP10, Thm. 6.15. -/
def torusLabelledPlaquetteOpenWeight (a : V → V → V → V → Fin d → ℂ) (q : TV)
    (θ : Fin 4 × Fin 2 → V)
    (σ : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) : ℂ :=
  ∑ x : Fin 4 → V, ∏ i : Fin 4,
    let c := plaquetteCornerTuple θ x i
    a c.1 c.2.1 c.2.2.1 c.2.2.2 (σ (torusLabelledPlaquetteCorner q i))

/-- Local `2 × 2` plaquette ground space on `TorusLabelledBond` (`width, height ≥ 2`). -/
def torusLabelledPlaquetteGroundSpace (a : V → V → V → V → Fin d → ℂ) (q : TV) :
    Submodule ℂ (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q) → ℂ) :=
  Submodule.span ℂ (Set.range (torusLabelledPlaquetteOpenWeight a q))

/-- Positive local four-spin parent interaction on `q` with kernel
`torusLabelledPlaquetteGroundSpace a q`. Source: SCP10, Section 5 and Lemma 6.14. -/
def IsTorusLabelledPlaquetteParent (a : V → V → V → V → Fin d → ℂ) (q : TV)
    (P : Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ) : Prop :=
  P.PosSemidef ∧ (Matrix.mulVecLin P).ker = torusLabelledPlaquetteGroundSpace a q

/-- The ground space of a plaquette in the Euclidean space of configurations. -/
def plaquetteGroundSpaceES (a : V → V → V → V → Fin d → ℂ) (q : TV) :
    Submodule ℂ (EuclideanSpace ℂ
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))) :=
  (torusLabelledPlaquetteGroundSpace a q).map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap

/-- Canonical orthogonal projector onto `(torusLabelledPlaquetteGroundSpace a q)ᗮ` for all
`width, height ≥ 2`. Source: SCP10, Section 5 and Lemma 6.14. -/
def torusLabelledPlaquetteProjector (a : V → V → V → V → Fin d → ℂ) (q : TV) :
    Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ :=
  (plaquetteGroundSpaceES a q)ᗮ.starProjectionMatrix

private theorem toLp_plaquetteProjector_mulVec (a : V → V → V → V → Fin d → ℂ) (q : TV)
    (ψ : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q) → ℂ) :
    WithLp.toLp 2 (torusLabelledPlaquetteProjector a q *ᵥ ψ) =
      (plaquetteGroundSpaceES a q)ᗮ.starProjection (WithLp.toLp 2 ψ) := by
  classical
  change Matrix.toEuclideanLin (torusLabelledPlaquetteProjector a q) (WithLp.toLp 2 ψ) = _
  rw [torusLabelledPlaquetteProjector, Submodule.toEuclideanLin_starProjectionMatrix]; rfl

/-- The canonical labelled plaquette projector is positive semidefinite. -/
theorem torusLabelledPlaquetteProjector_posSemidef
    (a : V → V → V → V → Fin d → ℂ) (q : TV) :
    (torusLabelledPlaquetteProjector a q).PosSemidef := by
  classical
  exact Matrix.nonneg_iff_posSemidef.mp
    ((plaquetteGroundSpaceES a q)ᗮ.isStarProjection_starProjectionMatrix).nonneg

/-- The kernel of `torusLabelledPlaquetteProjector a q` is `torusLabelledPlaquetteGroundSpace`. -/
theorem ker_torusLabelledPlaquetteProjector (a : V → V → V → V → Fin d → ℂ) (q : TV) :
    (Matrix.mulVecLin (torusLabelledPlaquetteProjector a q)).ker =
      torusLabelledPlaquetteGroundSpace a q := by
  classical
  ext ψ; change torusLabelledPlaquetteProjector a q *ᵥ ψ = 0 ↔ _
  rw [← WithLp.toLp_eq_zero (p := 2), toLp_plaquetteProjector_mulVec,
    Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  simp [plaquetteGroundSpaceES]

/-- Any vector orthogonal to `torusLabelledPlaquetteGroundSpace a q` has eigenvalue `1`. -/
theorem torusLabelledPlaquetteProjector_mulVec_eq_self_of_orthogonal
    (a : V → V → V → V → Fin d → ℂ) (q : TV)
    {w : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q) → ℂ}
    (hw : ∀ v ∈ torusLabelledPlaquetteGroundSpace a q, star v ⬝ᵥ w = 0) :
    torusLabelledPlaquetteProjector a q *ᵥ w = w := by
  classical
  have hmem : WithLp.toLp 2 w ∈ (plaquetteGroundSpaceES a q)ᗮ := by
    rw [Submodule.mem_orthogonal]; rintro u ⟨v, hv, rfl⟩
    simpa only [LinearEquiv.coe_toLinearMap, WithLp.linearEquiv_symm_apply, AddEquiv.toEquiv_eq_coe,
      Equiv.invFun_as_coe, AddEquiv.coe_toEquiv_symm, WithLp.addEquiv_symm_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hw v hv
  exact congrArg WithLp.ofLp ((toLp_plaquetteProjector_mulVec a q w).trans
    (Submodule.starProjection_eq_self_iff.mpr hmem))

/-- The canonical labelled plaquette projector is a valid plaquette parent interaction. -/
theorem isTorusLabelledPlaquetteParent_projector
    (a : V → V → V → V → Fin d → ℂ) (q : TV) :
    IsTorusLabelledPlaquetteParent a q (torusLabelledPlaquetteProjector a q) :=
  ⟨torusLabelledPlaquetteProjector_posSemidef a q, ker_torusLabelledPlaquetteProjector a q⟩

/-- A placed labelled plaquette parent annihilates `ψ` iff every complementary slice lies in
`torusLabelledPlaquetteGroundSpace a q`. -/
theorem place_torusLabelledPlaquetteParent_mulVec_eq_zero_iff
    (a : V → V → V → V → Fin d → ℂ) (q : TV)
    {P : Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ}
    (hP : IsTorusLabelledPlaquetteParent a q P) (ψ : (TV → Fin d) → ℂ) :
    ManyBody.place (X := fun _ ↦ Fin _) (torusLabelledPlaquetteRegion q) P *ᵥ ψ = 0 ↔
      ∀ τ : RegionPhysicalConfig (d := d) (Finset.univ \ torusLabelledPlaquetteRegion q),
        (fun σ ↦ ψ (assembleRegionσ (torusLabelledPlaquetteRegion q) σ τ)) ∈
          torusLabelledPlaquetteGroundSpace a q := by
  constructor
  · intro hzero τ; rw [← hP.2]
    exact LinearMap.mem_ker.mpr <| funext fun σ ↦
      (place_mulVec_assemble (torusLabelledPlaquetteRegion q) P ψ σ τ).symm.trans
        (congrFun hzero _)
  · intro hslice; funext η
    obtain ⟨⟨σ, τ⟩, rfl⟩ :=
      (regionConfigEquiv (d := d) (torusLabelledPlaquetteRegion q)).symm.surjective η
    change (ManyBody.place (X := fun _ ↦ Fin _) (torusLabelledPlaquetteRegion q) P *ᵥ ψ)
      (assembleRegionσ (torusLabelledPlaquetteRegion q) σ τ) = 0
    rw [place_mulVec_assemble]; exact congrFun (LinearMap.mem_ker.mp (hP.2.symm ▸ hslice τ)) σ

end PlaquetteGeometry

/-! ### Agreement with the simple-graph plaquette parent for `width, height ≥ 3` -/

section SimpleGraphAgreement

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height
local notation "Γₜ" => torusGraph width height

/-- For `width, height ≥ 3`, `torusLabelledPlaquetteRegion q` equals `torusPlaquetteRegion q`. -/
theorem torusLabelledPlaquetteRegion_eq_torusPlaquetteRegion (q : TV) :
    torusLabelledPlaquetteRegion q = torusPlaquetteRegion q := by
  ext v; simp only [torusLabelledPlaquetteRegion, torusPlaquetteRegion, torusPlaquetteWalk,
    SimpleGraph.Walk.support, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty, or_false]; tauto

private def bondToSimpleEdge : TB ≃ ManyBody.Edge Γₜ :=
  ({ toFun := fun ⟨v, b⟩ ↦ if b then .inr v else .inl v
     invFun := fun | .inl v => (v, false) | .inr v => (v, true)
     left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
     right_inv := fun s ↦ by cases s <;> rfl } : TB ≃ TV ⊕ TV).trans torusEdgeEquiv

private theorem zmod_sub_one_ne_add_one {n : ℕ} [NeZero n] [Fact (2 < n)] (a : ZMod n) :
    a - 1 ≠ a + 1 := fun h ↦ by
  have h2 : (2 : ZMod n) = 0 := by linear_combination -h
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 n).mp h2)
  have := Fact.out (p := 2 < n); omega

private theorem zmod_add_two_ne {n : ℕ} [NeZero n] [Fact (2 < n)] (a : ZMod n) :
    a + 1 + 1 ≠ a :=
  fun h ↦ zmod_sub_one_ne_add_one (a + 1) (by rw [add_sub_cancel_right]; exact h.symm)

private theorem bondToSimpleEdge_endpoints (e : TB) :
    ((bondToSimpleEdge e).val.1 = torusLabelledBondTail e ∧
      (bondToSimpleEdge e).val.2 = torusLabelledBondHead e) ∨
    ((bondToSimpleEdge e).val.1 = torusLabelledBondHead e ∧
      (bondToSimpleEdge e).val.2 = torusLabelledBondTail e) := by
  rcases e with ⟨⟨x, y⟩, b⟩; cases b
  · exact ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_right x y)
  · exact (ManyBody.Edge.ofAdj_endpoints (torusGraph_adj_up x y)).symm

private theorem mem_plaq_iff (qx : ZMod width) (qy : ZMod height) (u : ZMod width)
    (v : ZMod height) :
    (u, v) ∈ torusPlaquetteRegion (qx, qy) ↔
      (u = qx ∨ u = qx + 1) ∧ (v = qy ∨ v = qy + 1) := by
  rw [← torusLabelledPlaquetteRegion_eq_torusPlaquetteRegion,
    mem_torusLabelledPlaquetteRegion_iff]

private theorem bondToSimpleEdge_internal_iff (q : TV) (e : TB) :
    ((bondToSimpleEdge e).val.1 ∈ torusPlaquetteRegion q ∧
        (bondToSimpleEdge e).val.2 ∈ torusPlaquetteRegion q) ↔
      e ∈ torusLabelledPlaquetteBonds q := by
  rw [show ((bondToSimpleEdge e).val.1 ∈ torusPlaquetteRegion q ∧
      (bondToSimpleEdge e).val.2 ∈ torusPlaquetteRegion q) ↔
      (torusLabelledBondTail e ∈ torusPlaquetteRegion q ∧
      torusLabelledBondHead e ∈ torusPlaquetteRegion q) by
    rcases bondToSimpleEdge_endpoints e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [h1, h2, and_comm]]
  rcases q with ⟨qx, qy⟩; constructor
  · rcases e with ⟨⟨wx, wy⟩, b⟩; rintro ⟨ht, hh⟩; cases b
    · simp only [torusLabelledBondTail, torusLabelledBondHead, Bool.false_eq_true, ↓reduceIte]
        at ht hh
      have : wx = qx := ((mem_plaq_iff qx qy _ _).mp ht).1.resolve_right fun h ↦
        (torusPlaquetteRegion_ne_add_two hh).1 (by dsimp; rw [h]; ring)
      subst wx; rcases ((mem_plaq_iff _ _ _ _).mp ht).2 with rfl | rfl <;>
        simp only [torusLabelledPlaquetteBonds, Finset.mem_insert, true_or, or_true]
    · simp only [torusLabelledBondTail, torusLabelledBondHead, ↓reduceIte] at ht hh
      have : wy = qy := ((mem_plaq_iff qx qy _ _).mp hh).2.resolve_right fun h ↦
        (torusPlaquetteRegion_ne_add_two ht).2 (by dsimp; rw [h]; ring)
      subst wy; rcases ((mem_plaq_iff _ _ _ _).mp hh).1 with rfl | rfl <;>
        simp only [torusLabelledPlaquetteBonds, Finset.mem_insert, Finset.mem_singleton,
          true_or, or_true]
  · intro he
    simp only [torusLabelledPlaquetteBonds, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      simp only [torusLabelledBondTail, torusLabelledBondHead, mem_plaq_iff, true_or, or_true,
        and_self, Bool.false_eq_true, ↓reduceIte]

private theorem bondToSimpleEdge_boundary_iff (q : TV) (e : TB) :
    ManyBody.IsRegionBoundaryEdge (torusPlaquetteRegion q) (bondToSimpleEdge e) ↔
      ∃ p : Fin 4 × Fin 2, (labelledOuterBond q p).val = e := by
  rw [show ManyBody.IsRegionBoundaryEdge (torusPlaquetteRegion q) (bondToSimpleEdge e) ↔
      (torusLabelledBondTail e ∈ torusPlaquetteRegion q ∧
        torusLabelledBondHead e ∉ torusPlaquetteRegion q) ∨
      (torusLabelledBondTail e ∉ torusPlaquetteRegion q ∧
        torusLabelledBondHead e ∈ torusPlaquetteRegion q) by
    unfold ManyBody.IsRegionBoundaryEdge
    rcases bondToSimpleEdge_endpoints e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2]
    · simp only [h1, h2, and_comm, or_comm]]
  rcases q with ⟨qx, qy⟩; rcases e with ⟨⟨wx, wy⟩, b⟩; constructor
  · intro h; cases b
    · simp only [torusLabelledBondTail, torusLabelledBondHead, Bool.false_eq_true, ↓reduceIte,
        mem_plaq_iff] at h
      rcases h with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have : wx = qx + 1 := ht.1.resolve_left fun h1 ↦ hh ⟨.inr (by rw [h1]), ht.2⟩
        subst wx; rcases ht.2 with rfl | rfl; exacts [⟨(1, 0), rfl⟩, ⟨(2, 1), rfl⟩]
      · have : wx = qx - 1 := eq_sub_of_add_eq
          (hh.1.resolve_right fun h1 ↦ ht ⟨.inl (add_right_cancel h1), hh.2⟩)
        subst wx; rcases hh.2 with rfl | rfl; exacts [⟨(0, 1), rfl⟩, ⟨(3, 1), rfl⟩]
    · simp only [torusLabelledBondTail, torusLabelledBondHead, ↓reduceIte, mem_plaq_iff] at h
      rcases h with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · have : wy = qy - 1 := eq_sub_of_add_eq
          (ht.2.resolve_right fun h1 ↦ hh ⟨ht.1, .inl (add_right_cancel h1)⟩)
        subst wy; rcases ht.1 with rfl | rfl; exacts [⟨(0, 0), rfl⟩, ⟨(1, 1), rfl⟩]
      · have : wy = qy + 1 := hh.2.resolve_left fun h1 ↦ ht ⟨hh.1, .inr (by rw [h1])⟩
        subst wy; rcases hh.1 with rfl | rfl; exacts [⟨(3, 0), rfl⟩, ⟨(2, 0), rfl⟩]
  · rintro ⟨⟨i, j⟩, heq⟩
    have hx0 : qx - 1 ≠ qx := fun h ↦ by simp [sub_eq_add_neg] at h
    have hy0 : qy - 1 ≠ qy := fun h ↦ by simp [sub_eq_add_neg] at h
    fin_cases i <;> fin_cases j <;>
      · simp only [labelledOuterBond, labelledOuterBondVal] at heq; cases heq
        simp [torusLabelledBondTail, torusLabelledBondHead, mem_plaq_iff, sub_add_cancel,
          hx0, hy0, zmod_sub_one_ne_add_one, zmod_add_two_ne]

private def simplePlaquetteInternalEquiv (q : TV) :
    Fin 4 ≃ {e : ManyBody.Edge Γₜ // e.val.1 ∈ torusPlaquetteRegion q ∧
      e.val.2 ∈ torusPlaquetteRegion q} :=
  (torusLabelledPlaquetteBondEquiv q).trans
    (Equiv.subtypeEquiv bondToSimpleEdge fun e ↦ (bondToSimpleEdge_internal_iff q e).symm)

omit [NeZero width] [NeZero height] in
/-- The bond `labelledOuterBondVal q p` determines the leg `p`. -/
private theorem labelledOuterBondVal_injective (q : TV) :
    Function.Injective (labelledOuterBondVal q) := by
  have hx := zmod_sub_one_ne_add_one q.1
  have hy := zmod_sub_one_ne_add_one q.2
  refine Function.LeftInverse.injective (g := fun e : TB ↦
    if e.2 then if e.1.2 = q.2 - 1 then if e.1.1 = q.1 then (0, 0) else (1, 1)
      else if e.1.1 = q.1 then (3, 0) else (2, 0)
    else if e.1.1 = q.1 - 1 then if e.1.2 = q.2 then (0, 1) else (3, 1)
      else if e.1.2 = q.2 then (1, 0) else (2, 1)) fun ⟨i, j⟩ ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [labelledOuterBondVal, hx.symm, hy.symm]

private def simplePlaquetteBoundaryEquiv (q : TV) :
    Fin 4 × Fin 2 ≃ {e : ManyBody.Edge Γₜ //
      ManyBody.IsRegionBoundaryEdge (torusPlaquetteRegion q) e} := by
  refine Equiv.ofBijective (fun p ↦ ⟨bondToSimpleEdge (labelledOuterBond q p).val,
    (bondToSimpleEdge_boundary_iff q _).mpr ⟨p, rfl⟩⟩) ⟨?_, fun ⟨e, he⟩ ↦ ?_⟩
  · exact fun p₁ p₂ h ↦ labelledOuterBondVal_injective q
      (bondToSimpleEdge.injective (Subtype.ext_iff.mp h))
  · obtain ⟨p, hp⟩ := (bondToSimpleEdge_boundary_iff q (bondToSimpleEdge.symm e)).mp
      (by simpa using he)
    exact ⟨p, Subtype.ext (by dsimp only; rw [hp, bondToSimpleEdge.apply_symm_apply])⟩

/-- For `width, height ≥ 3`, membership in `torusLabelledPlaquetteGroundSpace` is identical to
membership in the simple-graph `regionGroundSpace`. Source: SCP10, Theorem 6.15. -/
theorem mem_torusLabelledPlaquetteGroundSpace_iff_mem_regionGroundSpace
    {V : Type*} [Fintype V] {d : ℕ}
    (a : V → V → V → V → Fin d → ℂ) (q : TV)
    (ψ : RegionPhysicalConfig (d := d) (torusPlaquetteRegion q) → ℂ) :
    (fun σ ↦ ψ (fun v ↦ σ ⟨v.val,
        (torusLabelledPlaquetteRegion_eq_torusPlaquetteRegion q).symm ▸ v.property⟩)) ∈
        torusLabelledPlaquetteGroundSpace a q ↔
      ψ ∈ regionGroundSpace (groupBondTensor (torusNativeIncidentSite a))
        (torusPlaquetteRegion q) := by
  classical
  let eInt := simplePlaquetteInternalEquiv q; let eBdy := simplePlaquetteBoundaryEquiv q
  let eSub : {v : TV // v ∈ torusPlaquetteRegion q} ≃
      {v : TV // v ∈ torusLabelledPlaquetteRegion q} :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [torusLabelledPlaquetteRegion_eq_torusPlaquetteRegion]
  let eReg : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q) ≃
      RegionPhysicalConfig (d := d) (torusPlaquetteRegion q) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin d) eSub.symm
  let L := LinearEquiv.funCongrLeft ℂ ℂ eReg
  have hL (f : RegionPhysicalConfig (d := d) (torusPlaquetteRegion q) → ℂ)
      (σ : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) :
      L.toLinearMap f σ = f (eReg σ) := rfl
  have hwt (θ : {e : ManyBody.Edge Γₜ //
        ManyBody.IsRegionBoundaryEdge (torusPlaquetteRegion q) e} → V)
      (σ : RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) :
      torusLabelledPlaquetteOpenWeight a q (fun p ↦ θ (eBdy p)) σ =
        graphOpenRegionNetwork (torusNativeIncidentSite a)
          (torusPlaquetteRegion q) θ (eReg σ) := by
    rw [graphOpenRegionNetwork_eq_sum_internal]; unfold torusLabelledPlaquetteOpenWeight
    refine Fintype.sum_equiv (eInt.arrowCongr (Equiv.refl V)) _ _ fun x ↦
      Fintype.prod_equiv ((torusLabelledPlaquetteCorner q).trans eSub.symm) _ _ fun i ↦ ?_
    have hI {j : Fin 4} {e : ManyBody.Edge Γₜ} (he : (eInt j).val = e)
        (h : ManyBody.IsRegionIncidentEdge (torusPlaquetteRegion q) e) :
        (graphRegionIncidentConfigEquiv (torusPlaquetteRegion q)).symm
            ((eInt.arrowCongr (Equiv.refl V)) x, θ) ⟨e, h⟩ = x j := by
      subst he; simpa [eInt] using (graphRegionIncidentConfigEquiv_apply_internal _
        ((graphRegionIncidentConfigEquiv _).symm ((eInt.arrowCongr (Equiv.refl V)) x, θ))
        (eInt j)).symm
    have hB {p : Fin 4 × Fin 2} {e : ManyBody.Edge Γₜ} (he : (eBdy p).val = e)
        (h : ManyBody.IsRegionIncidentEdge (torusPlaquetteRegion q) e) :
        (graphRegionIncidentConfigEquiv (torusPlaquetteRegion q)).symm
            ((eInt.arrowCongr (Equiv.refl V)) x, θ) ⟨e, h⟩ = θ (eBdy p) := by
      subst he; simpa using (graphRegionIncidentConfigEquiv_apply_boundary _
        ((graphRegionIncidentConfigEquiv _).symm ((eInt.arrowCongr (Equiv.refl V)) x, θ))
        (eBdy p)).symm
    have hL0 : (eInt 0).val = torusLeftEdge (q.1 + 1, q.2) := by
      change torusRightEdge (q.1, q.2) = torusRightEdge (q.1 + 1 - 1, q.2)
      rw [add_sub_cancel_right]
    have hD1 : (eInt 1).val = torusDownEdge (q.1 + 1, q.2 + 1) := by
      change torusUpEdge (q.1 + 1, q.2) = torusUpEdge (q.1 + 1, q.2 + 1 - 1)
      rw [add_sub_cancel_right]
    have hL2 : (eInt 2).val = torusLeftEdge (q.1 + 1, q.2 + 1) := by
      change torusRightEdge (q.1, q.2 + 1) = torusRightEdge (q.1 + 1 - 1, q.2 + 1)
      rw [add_sub_cancel_right]
    have hD3 : (eInt 3).val = torusDownEdge (q.1, q.2 + 1) := by
      change torusUpEdge (q.1, q.2) = torusUpEdge (q.1, q.2 + 1 - 1); rw [add_sub_cancel_right]
    rw [show eReg σ (((torusLabelledPlaquetteCorner q).trans eSub.symm) i) =
      σ (torusLabelledPlaquetteCorner q i) by simp [eReg, Equiv.piCongrLeft']]
    fin_cases i <;> dsimp only [torusNativeIncidentSite, torusLabelledPlaquetteCorner, eSub,
      Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.subtypeEquivRight, plaquetteCornerTuple]
    · exact congr_site4 a (hI (j := 3) rfl _).symm (hI (j := 0) rfl _).symm
        (hB (p := (0, 0)) rfl _).symm (hB (p := (0, 1)) rfl _).symm
    · exact congr_site4 a (hI (j := 1) rfl _).symm (hB (p := (1, 0)) rfl _).symm
        (hB (p := (1, 1)) rfl _).symm (hI hL0 _).symm
    · exact congr_site4 a (hB (p := (2, 0)) rfl _).symm (hB (p := (2, 1)) rfl _).symm
        (hI hD1 _).symm (hI hL2 _).symm
    · exact congr_site4 a (hB (p := (3, 0)) rfl _).symm (hI (j := 2) rfl _).symm
        (hI hD3 _).symm (hB (p := (3, 1)) rfl _).symm
  have hrange : Set.range (torusLabelledPlaquetteOpenWeight a q) =
      L.toLinearMap '' Set.range (openRegionWeight (groupBondTensor (torusNativeIncidentSite a))
        (torusPlaquetteRegion q)) := by
    ext f; constructor
    · rintro ⟨θ, rfl⟩
      refine ⟨openRegionWeight _ _ (fun e ↦ Fintype.equivFin V (θ (eBdy.symm e))),
        ⟨_, rfl⟩, funext fun σ ↦ ?_⟩
      rw [hL, openRegionWeight_groupBondTensor_eq_graphOpenRegionNetwork, ← hwt]
      simp [eBdy.symm_apply_apply]
    · rintro ⟨_, ⟨μ, rfl⟩, rfl⟩
      refine ⟨fun p ↦ (Fintype.equivFin V).symm (μ (eBdy p)), funext fun σ ↦ ?_⟩
      conv_rhs => rw [hL, show μ = fun e ↦ Fintype.equivFin V ((Fintype.equivFin V).symm (μ e)) from
        funext fun e ↦ ((Fintype.equivFin V).apply_symm_apply (μ e)).symm]
      rw [openRegionWeight_groupBondTensor_eq_graphOpenRegionNetwork, ← hwt]
  change L ψ ∈ torusLabelledPlaquetteGroundSpace a q ↔ _
  rw [torusLabelledPlaquetteGroundSpace, regionGroundSpace_eq_span, hrange, ← Submodule.map_span]
  exact ⟨fun ⟨φ, hφ, heq⟩ ↦ L.injective heq ▸ hφ, fun h ↦ ⟨ψ, h, rfl⟩⟩

omit [Fact (2 < width)] [Fact (2 < height)] in
private theorem place_eq_of_region_eq {d : ℕ} {R₁ R₂ : Finset TV} (hR : R₁ = R₂)
    (S₁ : Submodule ℂ (RegionPhysicalConfig (d := d) R₁ → ℂ))
    (S₂ : Submodule ℂ (RegionPhysicalConfig (d := d) R₂ → ℂ))
    (hS : ∀ ψ : RegionPhysicalConfig (d := d) R₂ → ℂ,
      (fun σ ↦ ψ (fun v ↦ σ ⟨v.val, hR.symm ▸ v.property⟩)) ∈ S₁ ↔ ψ ∈ S₂) :
    ManyBody.place (X := fun _ ↦ Fin d) R₁
      ((S₁.map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)ᗮ.starProjectionMatrix) =
    ManyBody.place (X := fun _ ↦ Fin d) R₂
      ((S₂.map (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap)ᗮ.starProjectionMatrix) := by
  subst hR; have hEq : S₁ = S₂ := Submodule.ext hS; subst hEq; rfl

/-- For `width, height ≥ 3`, the placed canonical labelled plaquette projector equals the placed
simple-graph canonical plaquette parent interaction. Source: SCP10, Sec. 5 and Thm. 6.15. -/
theorem place_torusLabelledPlaquetteProjector_eq_canonicalRegionParent
    {V : Type*} [Fintype V] {d : ℕ}
    (a : V → V → V → V → Fin d → ℂ) (q : TV) :
    ManyBody.place (X := fun _ ↦ Fin _) (torusLabelledPlaquetteRegion q)
        (torusLabelledPlaquetteProjector a q) =
      ManyBody.place (X := fun _ ↦ Fin _) (torusPlaquetteRegion q)
        (canonicalRegionParentInteraction (groupBondTensor (torusNativeIncidentSite a))
          (torusPlaquetteRegion q)) :=
  place_eq_of_region_eq (torusLabelledPlaquetteRegion_eq_torusPlaquetteRegion q)
    (torusLabelledPlaquetteGroundSpace a q)
    (regionGroundSpace (groupBondTensor (torusNativeIncidentSite a)) (torusPlaquetteRegion q))
    (mem_torusLabelledPlaquetteGroundSpace_iff_mem_regionGroundSpace a q)

end SimpleGraphAgreement

/-! ### Local plaquette parent annihilation for all `width, height ≥ 2` -/

section LocalParentAnnihilation

variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (1 < width)] [Fact (1 < height)]
local notation "TV" => TorusVertex width height
local notation "TB" => TorusLabelledBond width height

private def labelledPlaquetteGauge {G : Type*} [Group G]
    (p : TorusBondLabels width height G) (q w : TV) : G :=
  if w = (q.1 + 1, q.2) then (p.1 q)⁻¹
  else if w = (q.1, q.2 + 1) then p.2 q
  else if w = (q.1 + 1, q.2 + 1) then p.2 q * (p.1 (q.1, q.2 + 1))⁻¹ else 1

omit [NeZero width] [NeZero height] in
/-- For all `width, height ≥ 2`, identity clockwise plaquette holonomy admits a four-vertex gauge
supported on `torusLabelledPlaquetteRegion q` trivializing all four bonds of
`torusLabelledPlaquetteBonds q`. Source: SCP10, Lemma 6.14, lines 2199–2214. -/
theorem exists_torusLabelledBondGauge_plaquette_eq_one {G : Type*} [Group G]
    (p : TorusBondLabels width height G) (q : TV) (hp : torusBondPlaquetteHolonomy p q = 1) :
    ∃ k : TV → G, (∀ w, w ∉ torusLabelledPlaquetteRegion q → k w = 1) ∧
      ∀ e ∈ torusLabelledPlaquetteBonds q,
        (if e.2 then (torusBondGauge k p).2 e.1 else (torusBondGauge k p).1 e.1) = 1 := by
  rcases q with ⟨x, y⟩; have hx : x + 1 ≠ x := by simp
  have hy : y + 1 ≠ y := by simp
  refine ⟨labelledPlaquetteGauge p (x, y), fun w hw ↦ ?_, fun e he ↦ ?_⟩
  · simp only [torusLabelledPlaquetteRegion, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hw
    simp only [labelledPlaquetteGauge, hw.2.1, hw.2.2.1, hw.2.2.2, ↓reduceIte]
  · simp only [torusLabelledPlaquetteBonds, Finset.mem_insert, Finset.mem_singleton] at he
    have k₀₀ : labelledPlaquetteGauge p (x, y) (x, y) = 1 := by
      simp only [labelledPlaquetteGauge, Prod.mk.injEq, hx.symm, hy.symm, false_and, and_false,
        ↓reduceIte]
    have k₁₀ : labelledPlaquetteGauge p (x, y) (x + 1, y) = (p.1 (x, y))⁻¹ := ite_eq_left rfl
    have k₀₁ : labelledPlaquetteGauge p (x, y) (x, y + 1) = p.2 (x, y) := by
      simp only [labelledPlaquetteGauge, Prod.mk.injEq, hx.symm, false_and, ↓reduceIte]
    have k₁₁ : labelledPlaquetteGauge p (x, y) (x + 1, y + 1) =
        p.2 (x, y) * (p.1 (x, y + 1))⁻¹ := by
      simp only [labelledPlaquetteGauge, Prod.mk.injEq, hx, hy, false_and, and_false, ↓reduceIte]
    rcases he with rfl | rfl | rfl | rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, torusBondGauge, k₀₀, k₁₀]; group
    · simp only [↓reduceIte, torusBondGauge, k₁₀, k₁₁]
      simpa [torusBondPlaquetteHolonomy, mul_assoc] using hp
    · simp only [Bool.false_eq_true, ↓reduceIte, torusBondGauge, k₀₁, k₁₁]; group
    · simp only [↓reduceIte, torusBondGauge, k₀₀, k₀₁]; group

private def labelledOuterBoundary {V : Type*} (q : TV)
    (ζ : {e : TB // e ∉ torusLabelledPlaquetteBonds q} → V × V) : Fin 4 × Fin 2 → V
  | (0, 0) => (ζ (labelledOuterBond q (0, 0))).2 | (0, 1) => (ζ (labelledOuterBond q (0, 1))).1
  | (1, 0) => (ζ (labelledOuterBond q (1, 0))).2 | (1, 1) => (ζ (labelledOuterBond q (1, 1))).2
  | (2, 0) => (ζ (labelledOuterBond q (2, 0))).1 | (2, 1) => (ζ (labelledOuterBond q (2, 1))).2
  | (3, 0) => (ζ (labelledOuterBond q (3, 0))).1 | (3, 1) => (ζ (labelledOuterBond q (3, 1))).1

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)] in
private theorem outside_bond_not_mem_plaquette (q v : TV)
    (hv : v ∉ torusLabelledPlaquetteRegion q)
    (p : IncidentEndpoint (torusLabelledBondTail (width := width) (height := height))
      torusLabelledBondHead v) : p.val.1 ∉ torusLabelledPlaquetteBonds q := by
  intro he; apply hv; rw [← p.property]; rcases p with ⟨⟨e, b⟩, _⟩
  simp only [torusLabelledPlaquetteBonds, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;> cases b <;>
    simp only [endpointVertex, torusLabelledBondHead, torusLabelledBondTail,
      mem_torusLabelledPlaquetteRegion_iff, Bool.false_eq_true, ↓reduceIte, true_or, or_true,
      and_self]

variable {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}

/-- When all four internal bonds of `torusLabelledPlaquetteBonds q` carry the identity matrix,
every complementary slice of `torusLabelledNetworkState` lies in
`torusLabelledPlaquetteGroundSpace a q`, for all `width, height ≥ 2`. Source: SCP10, Lem. 6.14. -/
theorem torusLabelledNetworkState_slice_mem_plaquetteGroundSpace_of_internal_eq_one
    (a : V → V → V → V → Fin d → ℂ) (O : TB → Matrix V V ℂ) (q : TV)
    (hO : ∀ e ∈ torusLabelledPlaquetteBonds q, O e = 1)
    (τ : RegionPhysicalConfig (d := d) (Finset.univ \ torusLabelledPlaquetteRegion q)) :
    (fun σ ↦ torusLabelledNetworkState a O
        (assembleRegionσ (torusLabelledPlaquetteRegion q) σ τ)) ∈
      torusLabelledPlaquetteGroundSpace a q := by
  classical
  let eInt := torusLabelledPlaquetteBondEquiv q
  let eSplit : EndpointConfig (fun _ : TB ↦ V) ≃
      (Fin 4 → V × V) × ({e : TB // e ∉ torusLabelledPlaquetteBonds q} → V × V) :=
    (endpointPairEquiv (fun _ : TB ↦ V)).trans
      ((Equiv.piEquivPiSubtypeProd (· ∈ torusLabelledPlaquetteBonds q) (fun _ ↦ V × V)).trans
        (Equiv.prodCongr (eInt.symm.arrowCongr (Equiv.refl (V × V))) (Equiv.refl _)))
  let extVal (ζ : {e : TB // e ∉ torusLabelledPlaquetteBonds q} → V × V)
      (v : {v : TV // v ∉ torusLabelledPlaquetteRegion q})
      (p : IncidentEndpoint (torusLabelledBondTail (width := width) (height := height))
        torusLabelledBondHead v.val) : V :=
    let pr := ζ ⟨p.val.1, outside_bond_not_mem_plaquette q v.val v.property p⟩
    if p.val.2 then pr.1 else pr.2
  let coeff (ζ : {e : TB // e ∉ torusLabelledPlaquetteBonds q} → V × V) : ℂ :=
    (∏ e : {e : TB // e ∉ torusLabelledPlaquetteBonds q}, O e.val (ζ e).1 (ζ e).2) *
      ∏ v : {v : TV // v ∉ torusLabelledPlaquetteRegion q},
        let c := torusLocalTupleEquiv v.val (extVal ζ v)
        a c.1 c.2.1 c.2.2.1 c.2.2.2 (τ ⟨v.val, by simp [v.property]⟩)
  suffices heq : (fun σ ↦ torusLabelledNetworkState a O
        (assembleRegionσ (torusLabelledPlaquetteRegion q) σ τ)) =
      ∑ ζ, coeff ζ • torusLabelledPlaquetteOpenWeight a q (labelledOuterBoundary q ζ) by
    rw [heq]; exact Submodule.sum_mem _ fun ζ _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨labelledOuterBoundary q ζ, rfl⟩)
  funext σ; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  unfold torusLabelledNetworkState network
  rw [← eSplit.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  have hbw (ξ : Fin 4 → V × V) : bondWeight (fun _ : TB ↦ V) O (eSplit.symm (ξ, ζ)) =
      (∏ i : Fin 4, (1 : Matrix V V ℂ) (ξ i).1 (ξ i).2) *
        ∏ e : {e : TB // e ∉ torusLabelledPlaquetteBonds q}, O e.val (ζ e).1 (ζ e).2 := by
    unfold bondWeight
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ torusLabelledPlaquetteBonds q)]; congr 1
    · rw [Subsingleton.elim (Subtype.fintype _) (Finset.Subtype.fintype _), ← eInt.prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hO (eInt i).val (eInt i).property,
        show eSplit.symm (ξ, ζ) ((eInt i).val, true) = (ξ i).1 by
          simp [eSplit, endpointPairEquiv, (eInt i).property],
        show eSplit.symm (ξ, ζ) ((eInt i).val, false) = (ξ i).2 by
          simp [eSplit, endpointPairEquiv, (eInt i).property]]
    · exact Finset.prod_congr rfl fun e _ ↦ by simp [eSplit, endpointPairEquiv, e.property]
  simp_rw [hbw]; let ePair := Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ ↦ V) (fun _ ↦ V)
  rw [← ePair.symm.sum_comp, Fintype.sum_prod_type]
  simp only [ePair, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, Matrix.one_apply,
    Fintype.prod_boole, ← funext_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  unfold torusLabelledPlaquetteOpenWeight; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  let βx := eSplit.symm (fun i ↦ (x i, x i), ζ)
  rw [show (∏ v : TV, torusLabelledSiteTensor a v
      (endpointSiteEquiv torusLabelledBondTail torusLabelledBondHead (fun _ ↦ V) βx v)
      (assembleRegionσ (torusLabelledPlaquetteRegion q) σ τ v)) =
    (∏ i : Fin 4, let c := plaquetteCornerTuple (labelledOuterBoundary q ζ) x i
      a c.1 c.2.1 c.2.2.1 c.2.2.2 (σ (torusLabelledPlaquetteCorner q i))) *
    ∏ v : {v : TV // v ∉ torusLabelledPlaquetteRegion q},
      let c := torusLocalTupleEquiv v.val (extVal ζ v)
      a c.1 c.2.1 c.2.2.1 c.2.2.2 (τ ⟨v.val, by simp [v.property]⟩) by
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ torusLabelledPlaquetteRegion q)]; congr 1
    · rw [Subsingleton.elim (Subtype.fintype _) (Finset.Subtype.fintype _),
        ← (torusLabelledPlaquetteCorner q).prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [assembleRegionσ_mem (torusLabelledPlaquetteRegion q) σ τ _,
        torusLabelledSiteTensor_endpointSiteEquiv]
      have hIn (j : Fin 4) (b : Bool) : βx ((eInt j).val, b) = x j := by
        cases b <;> simp [βx, eSplit, endpointPairEquiv, (eInt j).property]
      have hOut (p : Fin 4 × Fin 2) (b : Bool) : βx ((labelledOuterBond q p).val, b) =
          if b then (ζ (labelledOuterBond q p)).1 else (ζ (labelledOuterBond q p)).2 := by
        cases b <;> simp [βx, eSplit, endpointPairEquiv, (labelledOuterBond q p).property]
      have hsx : q.1 + 1 - 1 = q.1 := add_sub_cancel_right q.1 1
      have hsy : q.2 + 1 - 1 = q.2 := add_sub_cancel_right q.2 1
      fin_cases i <;> dsimp only [torusLabelledPlaquetteCorner, Equiv.coe_fn_mk,
        plaquetteCornerTuple, labelledOuterBoundary]
      · exact congr_site4 a (hIn 3 true) (hIn 0 false) (hOut (0, 0) false) (hOut (0, 1) true)
      · rw [hsx]
        exact congr_site4 a (hIn 1 true) (hOut (1, 0) false) (hOut (1, 1) false) (hIn 0 true)
      · rw [hsx, hsy]
        exact congr_site4 a (hOut (2, 0) true) (hOut (2, 1) false) (hIn 1 false) (hIn 2 true)
      · rw [hsy]
        exact congr_site4 a (hOut (3, 0) true) (hIn 2 false) (hIn 3 false) (hOut (3, 1) true)
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [assembleRegionσ_notMem (torusLabelledPlaquetteRegion q) σ τ ⟨v.val, by simp [v.property]⟩]
      have hcfg : endpointSiteEquiv torusLabelledBondTail torusLabelledBondHead (fun _ ↦ V)
          βx v.val = extVal ζ v := by
        funext ⟨⟨e, b⟩, he⟩
        have hp := outside_bond_not_mem_plaquette q v.val v.property ⟨(e, b), he⟩
        cases b <;> simp [endpointSiteEquiv, βx, eSplit, endpointPairEquiv, extVal, hp]
      simp only [torusLabelledSiteTensor, hcfg]]; dsimp only [coeff]; ring

variable {G : Type*} [Group G]

/-- For all `width, height ≥ 2`, identity clockwise holonomy at plaquette `q` places every
complementary slice in `torusLabelledPlaquetteGroundSpace a q`. Source: SCP10, Lemma 6.14. -/
theorem torusLabelledNetworkState_slice_mem_plaquetteGroundSpace_of_holonomy_eq_one
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Fin d → ℂ)
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep U g = siteMap a)
    (p : TorusBondLabels width height G) (q : TV) (hp : torusBondPlaquetteHolonomy p q = 1)
    (τ : RegionPhysicalConfig (d := d) (Finset.univ \ torusLabelledPlaquetteRegion q)) :
    (fun σ ↦ torusLabelledNetworkState a (torusLabelledBondMatrix U p)
        (assembleRegionσ (torusLabelledPlaquetteRegion q) σ τ)) ∈
      torusLabelledPlaquetteGroundSpace a q := by
  obtain ⟨k, _, hk⟩ := exists_torusLabelledBondGauge_plaquette_eq_one p q hp
  rw [show torusLabelledNetworkState a (torusLabelledBondMatrix U p) =
      torusLabelledNetworkState a (torusLabelledBondMatrix U (torusBondGauge k p)) from
    funext fun σ ↦ by
      rw [torusLabelledNetworkState_eq_torusBondNetwork,
        torusLabelledNetworkState_eq_torusBondNetwork]
      exact (torusBondNetwork_torusBondGauge U (fun _ ↦ a) (fun _ ↦ ha) σ k p).symm]
  apply torusLabelledNetworkState_slice_mem_plaquetteGroundSpace_of_internal_eq_one
  intro ⟨v, b⟩ he; have h1 := hk (v, b) he
  cases b <;> simp [torusLabelledBondMatrix] at h1 ⊢ <;> simp [h1]

/-- For all `width, height ≥ 2`, every positive labelled plaquette parent interaction annihilates
every labelled-bond state with trivial clockwise holonomy at `q`. Source: SCP10, Lemma 6.14. -/
theorem torusLabelledPlaquetteParent_annihilates_of_holonomy_eq_one
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Fin d → ℂ)
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep U g = siteMap a)
    (p : TorusBondLabels width height G) (q : TV) (hp : torusBondPlaquetteHolonomy p q = 1)
    (P : Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : IsTorusLabelledPlaquetteParent a q P) :
    ManyBody.place (X := fun _ ↦ Fin _) (torusLabelledPlaquetteRegion q) P *ᵥ
      torusLabelledNetworkState a (torusLabelledBondMatrix U p) = 0 :=
  (place_torusLabelledPlaquetteParent_mulVec_eq_zero_iff a q hP _).mpr
    (torusLabelledNetworkState_slice_mem_plaquetteGroundSpace_of_holonomy_eq_one U a ha p q hp)

/-- For all `width, height ≥ 2`, every positive labelled plaquette parent away from both
endpoints annihilates the dual flux-string state. Source: SCP10, Lemma 6.14. -/
theorem torusLabelledPlaquetteParent_annihilates_dualFlux_of_ne
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Fin d → ℂ)
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep U g = siteMap a) (g : G) {a₀ b₀ : TV}
    (p : TorusDualPath a₀ b₀) (q : TV) (hqa : q ≠ a₀) (hqb : q ≠ b₀)
    (P : Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : IsTorusLabelledPlaquetteParent a q P) :
    ManyBody.place (X := fun _ ↦ Fin _) (torusLabelledPlaquetteRegion q) P *ᵥ
      torusDualFluxState U (fun _ ↦ a) g p = 0 := by
  rw [← torusLabelledNetworkState_dualFlux_eq_torusDualFluxState]
  exact torusLabelledPlaquetteParent_annihilates_of_holonomy_eq_one U a ha _ q
    (torusBondPlaquetteHolonomy_torusDualFluxLabels_of_ne g p q hqa hqb) P hP

/-- For all `width, height ≥ 2`, every closed dual loop is annihilated by every local labelled
plaquette parent interaction at every plaquette `q`. Source: SCP10, Def. 5.6 and Lem. 6.14. -/
theorem torusLabelledPlaquetteParent_annihilates_dualFlux_loop
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Fin d → ℂ)
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep U g = siteMap a)
    (g : G) {a₀ : TV} (p : TorusDualPath a₀ a₀) (q : TV)
    (P : Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : IsTorusLabelledPlaquetteParent a q P) :
    ManyBody.place (X := fun _ ↦ Fin _) (torusLabelledPlaquetteRegion q) P *ᵥ
      torusDualFluxState U (fun _ ↦ a) g p = 0 := by
  rw [← torusLabelledNetworkState_dualFlux_eq_torusDualFluxState]
  exact torusLabelledPlaquetteParent_annihilates_of_holonomy_eq_one U a ha _ q
    (torusBondPlaquetteHolonomy_torusDualFluxLabels_loop g p q) P hP

omit [NeZero width] [NeZero height] [Fact (1 < width)] [Fact (1 < height)]
  [Fintype V] [DecidableEq V] in
/-- Clockwise plaquette holonomy of the native seam closure `(g, h)`: trivial everywhere except
possibly at `(-1, -1)`, where it equals `h⁻¹ * g * h * g⁻¹`. Source: SCP10, Theorem 5.5. -/
theorem torusBondPlaquetteHolonomy_closureLabels (g h : G) (q : TV) :
    torusBondPlaquetteHolonomy (torusBondClosureLabels (width := width) (height := height) g h) q =
      if q.1 + 1 = 0 ∧ q.2 + 1 = 0 then h⁻¹ * g * h * g⁻¹ else 1 := by
  unfold torusBondPlaquetteHolonomy torusBondClosureLabels
  by_cases hx : q.1 + 1 = 0 <;> by_cases hy : q.2 + 1 = 0 <;> simp [hx, hy]

/-- For all `width, height ≥ 2`, every commuting torus closure `(g, h)` is annihilated by every
positive labelled plaquette parent term at every plaquette `q`. Source: SCP10, Thm. 5.5. -/
theorem torusLabelledPlaquetteParent_annihilates_commutingClosure
    (U : G →* Matrix V V ℂ) (a : V → V → V → V → Fin d → ℂ)
    (ha : ∀ g, siteMap a ∘ₗ torusLegRep U g = siteMap a)
    {g h : G} (hgh : Commute g h) (q : TV)
    (P : Matrix (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q))
      (RegionPhysicalConfig (d := d) (torusLabelledPlaquetteRegion q)) ℂ)
    (hP : IsTorusLabelledPlaquetteParent a q P) :
    ManyBody.place (X := fun _ ↦ Fin _) (torusLabelledPlaquetteRegion q) P *ᵥ
      torusGClosure (width := width) (height := height) U a g h = 0 := by
  rw [torusGClosure_eq_torusLabelledNetworkState]
  refine torusLabelledPlaquetteParent_annihilates_of_holonomy_eq_one U a ha _ q ?_ P hP
  rw [torusBondPlaquetteHolonomy_closureLabels]; split_ifs
  · rw [mul_assoc h⁻¹ g h, hgh.eq, ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel]
  · rfl

end LocalParentAnnihilation

end TNLean.PEPS
