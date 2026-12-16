/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Injectivity.Regular.RegularBoundaryRegisterTransport
import TNLean.PEPS.Injectivity.Charge.RegularEdgeChargeContraction
import TNLean.PEPS.Injectivity.Flux.TorusPlaquetteFluxMeasurement
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Charge movement by the two original column operations

First, for any two disjoint connected parts of a finite simple graph, two
independent original-spin unitaries move a literal charge between joining
bonds, with common bonds and external boundary read from the actual graph
contraction and Gram forms derived separately from local G-isometry.

On the torus, the upper horizontal charge of an actual translated four-site
square moves to its lower bond by the product of independent two-spin
unitaries on its columns. The operations precede the character, internal
parameter and every external boundary configuration. Both local Gram forms and
the joining formula are derived from the original tensors, not supplied.

Source: SCP10, arXiv:1001.3807, `eq:anyons:chargeon-move-setting`, lines 2489–2507.
**Scope restriction (finite simple tori):** The torus two-column declarations
below assume both periods are at least three. The actual two-column
factorization includes either periodic seam; no claim about other lattice
geometries is made. See `docs/paper-gaps/rmp_peps_quantum_double_g_isometry.tex`.
-/

section

open ManyBody (Edge)
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace TNLean.PEPS
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {Γ : SimpleGraph V} [DecidableRel Γ.Adj]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
private abbrev RV (R : Finset V) := {v : V // v ∈ R}
private abbrev RB (R : Finset V) := {e : Edge Γ // ManyBody.IsRegionBoundaryEdge R e}

/-- A joining bond is an actual crossing bond of either disjoint part.
Source: SCP10, independent column contractions, lines 2489–2507. -/
def regionJoiningBoundaryEdge (L S R : Finset V) (hd : Disjoint L S)
    (hR : R = L ∨ R = S) (e : RegionJoiningEdge (Γ := Γ) L S) : RB (Γ := Γ) R :=
  by
    refine ⟨e.val, ?_⟩
    rcases hR with hR | hR
    · subst R
      exact (regionJoiningEdge_boundary L S hd e).1
    · subst R
      exact (regionJoiningEdge_boundary L S hd e).2

omit [Fintype V] [DecidableRel Γ.Adj] [Fintype G] [DecidableEq G] in
private theorem joiningBoundary_swap (L S R : Finset V) (hd : Disjoint L S)
    (hR : R = L ∨ R = S) (e f : RegionJoiningEdge (Γ := Γ) L S)
    (μ : RegionJoiningEdge (Γ := Γ) L S → G) (θ : RB (Γ := Γ) (L ∪ S) → G) :
    regionGluingBoundary L S R (fun b => μ (Equiv.swap e f b)) θ =
      fun b => regionGluingBoundary L S R μ θ
        (Equiv.swap (regionJoiningBoundaryEdge L S R hd hR e)
          (regionJoiningBoundaryEdge L S R hd hR f) b) := by
  funext b
  let eb := regionJoiningBoundaryEdge L S R hd hR e
  let fb := regionJoiningBoundaryEdge L S R hd hR f
  by_cases he : b.val = e.val
  · have hb : b = eb := Subtype.ext he
    subst b
    dsimp only [eb, fb]
    simp only [regionJoiningBoundaryEdge, regionGluingBoundary, regionGluingLabels,
      dite_eq_left e.property, dite_eq_left f.property, Equiv.swap_apply_left]
  · by_cases hf : b.val = f.val
    · have hb : b = fb := Subtype.ext hf
      subst b
      dsimp only [eb, fb]
      simp only [regionJoiningBoundaryEdge, regionGluingBoundary, regionGluingLabels,
        dite_eq_left e.property, dite_eq_left f.property, Equiv.swap_apply_right]
    · have hbe : b ≠ eb := fun h => he (congrArg Subtype.val h)
      have hbf : b ≠ fb := fun h => hf (congrArg Subtype.val h)
      rw [Equiv.swap_apply_of_ne_of_ne hbe hbf]
      unfold regionGluingBoundary regionGluingLabels
      split_ifs with hj
      · have hje : (⟨b.val, hj⟩ : RegionJoiningEdge (Γ := Γ) L S) ≠ e :=
          fun h => he (congrArg Subtype.val h)
        have hjf : (⟨b.val, hj⟩ : RegionJoiningEdge (Γ := Γ) L S) ≠ f :=
          fun h => hf (congrArg Subtype.val h)
        simp only [Equiv.swap_apply_of_ne_of_ne hje hjf]
      · rfl
      · rfl

private theorem kronecker_mulVec_product {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) (x : A → ℂ) (y : B → ℂ) :
    (M ⊗ₖ N) *ᵥ (fun s => x s.1 * y s.2) =
      fun s => (M *ᵥ x) s.1 * (N *ᵥ y) s.2 := by
  funext s
  change (∑ t : A × B, M s.1 t.1 * N s.2 t.2 * (x t.1 * y t.2)) =
    (∑ a : A, M s.1 a * x a) * (∑ b : B, N s.2 b * y b)
  simp only [Fintype.sum_prod_type]
  have hm (a : A) (b : B) :
      M s.1 a * N s.2 b * (x a * y b) = (M s.1 a * x a) * (N s.2 b * y b) := by ring
  simp_rw [hm]
  exact (Finset.sum_mul_sum Finset.univ Finset.univ
    (fun a => M s.1 a * x a) (fun b => N s.2 b * y b)).symm

omit [Group G] [DecidableEq G] in
private theorem transport_graphOpen {d : ℕ}
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ) (R : Finset V)
    (W : Matrix (RV R → Fin d) (RV R → Fin d) ℂ)
      (τ : Equiv.Perm (RB (Γ := Γ) R))
      (h : ∀ θ : RB (Γ := Γ) R → G,
        W *ᵥ openRegionWeight (groupBondTensor a) R
          (fun b => Fintype.equivFin G (θ b)) =
        openRegionWeight (groupBondTensor a) R
          (fun b => Fintype.equivFin G (θ (τ b)))) (θ : RB (Γ := Γ) R → G) :
      W *ᵥ graphOpenRegionNetwork a R θ =
        graphOpenRegionNetwork a R (fun b => θ (τ b)) := by
    have heq (η : RB (Γ := Γ) R → G) :
        openRegionWeight (groupBondTensor a) R
          (fun b => Fintype.equivFin G (η b)) = graphOpenRegionNetwork a R η := by
      funext σ
      exact openRegionWeight_groupBondTensor_eq_graphOpenRegionNetwork a R η σ
    rw [← heq θ, ← heq (fun b => θ (τ b))]
    exact h θ

omit [DecidableEq G] in
/-- Two independent original-spin unitaries move a literal charge between
joining bonds. They precede its character, parameter and all external labels.
No gluing, Gram or state-action identity is assumed.
Source: SCP10, the independent column swaps, lines 2489–2507. -/
theorem exists_unitary_regularTwoPartChargeMotion {d : ℕ}
    (a : (v : V) → (IncidentEdge Γ v → G) → Fin d → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEdge Γ v))
      (regularSiteMap (a v))) (L S : Finset V) (hd : Disjoint L S)
    (hL : (Γ.induce (L : Set V)).Connected) (hS : (Γ.induce (S : Set V)).Connected)
    (e f : RegionJoiningEdge (Γ := Γ) L S) :
    ∃ (Wₗ : Matrix (RV L → Fin d) (RV L → Fin d) ℂ)
      (Wᵣ : Matrix (RV S → Fin d) (RV S → Fin d) ℂ),
      Wₗ ∈ Matrix.unitaryGroup (RV L → Fin d) ℂ ∧
      Wᵣ ∈ Matrix.unitaryGroup (RV S → Fin d) ℂ ∧
      ∀ (χ : G → ℂ) (p : G) (θ : RB (Γ := Γ) (L ∪ S) → G),
        (Wₗ ⊗ₖ Wᵣ) *ᵥ (fun s => graphOpenRegionNetwork
          (regularEdgeCharacterSite a e.val χ p) (L ∪ S) θ
          (Equiv.piFinsetUnion (fun _ : V => Fin d) hd s)) =
        (fun s => graphOpenRegionNetwork (regularEdgeCharacterSite a f.val χ p)
          (L ∪ S) θ (Equiv.piFinsetUnion (fun _ : V => Fin d) hd s)) := by
  classical
  let τL := Equiv.swap (regionJoiningBoundaryEdge L S L hd (Or.inl rfl) e)
    (regionJoiningBoundaryEdge L S L hd (Or.inl rfl) f)
  let τS := Equiv.swap (regionJoiningBoundaryEdge L S S hd (Or.inr rfl) e)
    (regionJoiningBoundaryEdge L S S hd (Or.inr rfl) f)
  obtain ⟨Wₗ, hWₗ, hactL⟩ := exists_unitary_regularBoundaryRegisterTransport a ha L hL τL
  obtain ⟨Wᵣ, hWᵣ, hactS⟩ := exists_unitary_regularBoundaryRegisterTransport a ha S hS τS
  refine ⟨Wₗ, Wᵣ, hWₗ, hWᵣ, ?_⟩
  intro χ p θ
  have hglue (b : RegionJoiningEdge (Γ := Γ) L S) :
      (fun s => graphOpenRegionNetwork (regularEdgeCharacterSite a b.val χ p) (L ∪ S) θ
        (Equiv.piFinsetUnion (fun _ : V => Fin d) hd s)) =
      ∑ μ : RegionJoiningEdge (Γ := Γ) L S → G, χ (p * μ b) •
        (fun s => graphOpenRegionNetwork a L (regionGluingBoundary L S L μ θ) s.1 *
          graphOpenRegionNetwork a S (regionGluingBoundary L S S μ θ) s.2) := by
    funext s
    rw [graphOpenRegionNetwork_regularEdgeCharacterSite_union a L S hd b]
    have hl : (fun v : RV L => (Equiv.piFinsetUnion (fun _ : V => Fin d) hd s)
        ⟨v.val, Finset.mem_union_left _ v.property⟩) = s.1 := by
      funext v
      exact Equiv.piFinsetUnion_left (fun _ : V => Fin d) hd v.property _
    have hr : (fun v : RV S => (Equiv.piFinsetUnion (fun _ : V => Fin d) hd s)
        ⟨v.val, Finset.mem_union_right _ v.property⟩) = s.2 := by
      funext v
      exact Equiv.piFinsetUnion_right (fun _ : V => Fin d) hd v.property _
    rw [hl, hr]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hglue e, Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, kronecker_mulVec_product]
  simp_rw [transport_graphOpen a L Wₗ τL hactL, transport_graphOpen a S Wᵣ τS hactS]
  have hβL (μ : RegionJoiningEdge (Γ := Γ) L S → G) :
      (fun b => regionGluingBoundary L S L μ θ (τL b)) =
        regionGluingBoundary L S L (fun b => μ (Equiv.swap e f b)) θ :=
    (joiningBoundary_swap L S L hd (Or.inl rfl) e f μ θ).symm
  have hβS (μ : RegionJoiningEdge (Γ := Γ) L S → G) :
      (fun b => regionGluingBoundary L S S μ θ (τS b)) =
        regionGluingBoundary L S S (fun b => μ (Equiv.swap e f b)) θ :=
    (joiningBoundary_swap L S S hd (Or.inr rfl) e f μ θ).symm
  simp_rw [hβL, hβS]
  rw [hglue f]
  let ν := (Equiv.swap e f).arrowCongr (Equiv.refl G)
  rw [← ν.sum_comp]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [ν, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
    Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_self]
end TNLean.PEPS
end

end

section

open ManyBody (Edge)
noncomputable section
open scoped BigOperators Matrix Kronecker
namespace TNLean.PEPS
variable {width height : ℕ} [NeZero width] [NeZero height]
variable [Fact (2 < width)] [Fact (2 < height)]
local instance torusColumnChargeMotionWidthOne : Fact (1 < width) :=
  ⟨by have := Fact.out (p := 2 < width); omega⟩
local instance torusColumnChargeMotionHeightOne : Fact (1 < height) :=
  ⟨by have := Fact.out (p := 2 < height); omega⟩
local notation "X" => TorusVertex width height
local notation "Γₜ" => torusGraph width height

/-- The left or right column consists of its two actual torus sites.
Source: SCP10, `eq:anyons:chargeon-move-setting`, lines 2489–2507. -/
def torusChargeMotionColumn (v : X) (right : Bool) : Finset X :=
  let x := if right then v.1 + 1 else v.1
  {(x,v.2),(x,v.2 + 1)}

omit [NeZero width] [NeZero height] [Fact (2 < width)] in
/-- Each column is a genuine two-spin region, including at a seam.
Source: SCP10, independent column blocking, lines 2489–2507. -/
theorem torusChargeMotionColumn_card (v : X) (right : Bool) :
    (torusChargeMotionColumn v right).card = 2 := by
  have hy : v.2 + 1 ≠ v.2 := by simp
  simp [torusChargeMotionColumn, Prod.mk.injEq, Ne.symm hy]

omit [NeZero width] [NeZero height] [Fact (2 < height)] in
/-- The two column regions are disjoint.
Source: SCP10, independent column blocking, lines 2489–2507. -/
theorem torusChargeMotionColumn_disjoint (v : X) :
    Disjoint (torusChargeMotionColumn v false) (torusChargeMotionColumn v true) := by
  have hx : v.1 + 1 ≠ v.1 := by simp
  apply Finset.disjoint_left.mpr
  intro w hwL hwR
  simp only [torusChargeMotionColumn, ite_true,
    Finset.mem_insert, Finset.mem_singleton] at hwL hwR
  rcases hwL with rfl | rfl <;> rcases hwR with h | h <;>
    exact hx (congrArg Prod.fst h).symm

/-- The union of the two columns is the original plaquette region.
Source: SCP10, the charge-motion square, lines 2489–2507. -/
theorem torusChargeMotionColumn_union (v : X) :
    torusChargeMotionColumn v false ∪ torusChargeMotionColumn v true =
      torusPlaquetteRegion v := by
  ext w
  simp only [torusChargeMotionColumn, ite_true,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, torusPlaquetteRegion,
    List.mem_toFinset, torusPlaquetteWalk, SimpleGraph.Walk.support,
    List.mem_cons, List.not_mem_nil]
  tauto

/-- The actual induced graph on either column is connected.
Source: SCP10, independent column blocking, lines 2489–2507. -/
theorem torusChargeMotionColumn_connected (v : X) (right : Bool) :
    ((Γₜ).induce (torusChargeMotionColumn v right : Set X)).Connected := by
  let x := if right then v.1 + 1 else v.1
  let p : X := (x,v.2)
  let q : X := (x,v.2 + 1)
  let w : (Γₜ).Walk p q := .cons (torusGraph_adj_up x v.2) .nil
  have hs : (torusChargeMotionColumn v right : Set X) = {z | z ∈ w.support} := by
    ext z
    simp only [torusChargeMotionColumn, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton, Set.mem_ofPred_eq, w, SimpleGraph.Walk.support,
      List.mem_cons, List.not_mem_nil, or_false, x, p, q]
  rw [hs]
  exact w.connected_induce_support

/-- The upper or lower horizontal bond genuinely joins the two actual columns.
Source: SCP10, `eq:anyons:chargeon-move-setting`, lines 2489–2507. -/
def torusColumnChargeMotionBond (v : X) (upper : Bool) :
    RegionJoiningEdge (Γ := Γₜ) (torusChargeMotionColumn v false)
      (torusChargeMotionColumn v true) := by
  let y := if upper then v.2 + 1 else v.2
  have hL : (v.1,y) ∈ torusChargeMotionColumn v false := by
    cases upper <;> simp [torusChargeMotionColumn,y]
  have hR : (v.1 + 1,y) ∈ torusChargeMotionColumn v true := by
    cases upper <;> simp [torusChargeMotionColumn,y]
  exact regionJoiningEdge_ofAdj _ _ (torusChargeMotionColumn_disjoint v)
    (torusGraph_adj_right v.1 y) hL hR

/-- The actual joining bond is the native right edge in either ordering.
Source: SCP10, lines 2489–2507. -/
theorem torusColumnChargeMotionBond_val (v : X) (upper : Bool) :
    (torusColumnChargeMotionBond v upper).val =
      ManyBody.Edge.ofAdj (torusGraph_adj_right v.1 (if upper then v.2 + 1 else v.2)) := rfl

/-- Independent unitaries on the two original two-spin columns move the literal
charge insertion from the upper horizontal bond to the lower one, uniformly
before its character, parameter and every actual exterior boundary label.
Source: SCP10, `eq:anyons:chargeon-move-setting`, lines 2489–2507. -/
theorem IsGIsometric.exists_unitary_torusTwoColumnChargeMotion
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {d : ℕ}
    {a : G → G → G → G → Fin d → ℂ}
    (ha : IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap a)) (v : X) :
    let L := torusChargeMotionColumn v false
    let S := torusChargeMotionColumn v true
    ∃ (Wₗ : Matrix (RegionPhysicalConfig (d := d) L) (RegionPhysicalConfig (d := d) L) ℂ)
      (Wᵣ : Matrix (RegionPhysicalConfig (d := d) S) (RegionPhysicalConfig (d := d) S) ℂ),
      Wₗ ∈ Matrix.unitaryGroup (RegionPhysicalConfig (d := d) L) ℂ ∧
      Wᵣ ∈ Matrix.unitaryGroup (RegionPhysicalConfig (d := d) S) ℂ ∧
      ∀ (χ : G → ℂ) (p : G)
        (θ : {b : Edge Γₜ // ManyBody.IsRegionBoundaryEdge (L ∪ S) b} → G),
        (Wₗ ⊗ₖ Wᵣ) *ᵥ (fun s => openRegionWeight (groupBondTensor
          (regularEdgeCharacterSite (torusIncidentSite a)
            (torusColumnChargeMotionBond v true).val χ p)) (L ∪ S)
          (fun b => Fintype.equivFin G (θ b))
          (Equiv.piFinsetUnion (fun _ : X => Fin d) (torusChargeMotionColumn_disjoint v) s)) =
        (fun s => openRegionWeight (groupBondTensor
          (regularEdgeCharacterSite (torusIncidentSite a)
            (torusColumnChargeMotionBond v false).val χ p)) (L ∪ S)
          (fun b => Fintype.equivFin G (θ b))
          (Equiv.piFinsetUnion (fun _ : X => Fin d) (torusChargeMotionColumn_disjoint v) s)) := by
  classical
  dsimp only
  obtain ⟨Wₗ,Wᵣ,hWₗ,hWᵣ,hact⟩ := exists_unitary_regularTwoPartChargeMotion
    (torusIncidentSite a) (fun w => ha.isGIsometric_torusIncidentSite w)
    (torusChargeMotionColumn v false) (torusChargeMotionColumn v true)
    (torusChargeMotionColumn_disjoint v) (torusChargeMotionColumn_connected v false)
    (torusChargeMotionColumn_connected v true)
    (torusColumnChargeMotionBond v true) (torusColumnChargeMotionBond v false)
  refine ⟨Wₗ,Wᵣ,hWₗ,hWᵣ,?_⟩
  intro χ p θ
  have heq (b : RegionJoiningEdge (Γ := Γₜ) (torusChargeMotionColumn v false)
      (torusChargeMotionColumn v true)) :
      (fun s => openRegionWeight (groupBondTensor
        (regularEdgeCharacterSite (torusIncidentSite a) b.val χ p))
        (torusChargeMotionColumn v false ∪ torusChargeMotionColumn v true)
        (fun b => Fintype.equivFin G (θ b))
        (Equiv.piFinsetUnion (fun _ : X => Fin d) (torusChargeMotionColumn_disjoint v) s)) =
      (fun s => graphOpenRegionNetwork (regularEdgeCharacterSite (torusIncidentSite a) b.val χ p)
        (torusChargeMotionColumn v false ∪ torusChargeMotionColumn v true) θ
        (Equiv.piFinsetUnion (fun _ : X => Fin d) (torusChargeMotionColumn_disjoint v) s)) := by
    funext s
    exact openRegionWeight_groupBondTensor_eq_graphOpenRegionNetwork _ _ _ _
  rw [heq, heq]
  exact hact χ p θ
end TNLean.PEPS
end

end
