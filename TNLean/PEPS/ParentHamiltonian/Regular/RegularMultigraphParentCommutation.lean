/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Projection.CoordinateRangeProjector
public import TNLean.PEPS.Injectivity.Regular.RegularSiteGram
public import TNLean.PEPS.Tensor.Network.LabelledOpenCoefficient
public import TNLean.PEPS.Tensor.Region.RegionPhysicalMap
import TNLean.PEPS.ParentHamiltonian.Placement.ProductSiteProjectorCommutation
import TNLean.PEPS.Injectivity.Regular.RegularProjectorTwistedRegion
import QICLean.Representation.Twirl.FiniteGroupUnitaryAverage
import QICLean.Algebra.Matrix.MonomialMatrix
import QICLean.Algebra.MonoidAux
import QICLean.ManyBody.Sites.Placement.RegionPlacement
import QICLean.Analysis.Projection.IsometricProjectorTransport

/-!
# Commuting parent Hamiltonians of G-isometric PEPS on finite directed multigraphs

On any finite directed multigraph `(tail, head : E → V)` (parallel edges and self-loops included),
locally regular `G`-isometric PEPS have commuting regional range projectors and parent interactions
`h_R = 1 - P_R` on all `R, S : Finset V`. Square tori and rings are treated in
`TNLean.PEPS.ParentHamiltonian.Regular.RegularMultigraphParentApplications`.
Source: SCP10 (arXiv:1001.3807), §6.4, Lemma 6.11 & Thm 6.12.
**Local fix (complement):** The parent term is `1 - P_R`, whereas the source's diagram names `P_R`
as `h_i`; see `docs/paper-gaps/scp10_g_isometric_commuting_parent_hamiltonian.tex`.
-/

@[expose] public section

noncomputable section

open Matrix
open ManyBody (cutEquiv isStarProjection_place placeSlice place_mulVec_eq_self_iff)
open TNLean.Network.DependentBondNetwork TNLean.PEPS.DependentBondNetwork
open scoped BigOperators Matrix Kronecker

namespace TNLean.PEPS
attribute [local instance] Representation.invertibleFintypeCardComplex

/-! ### Global virtual constraints on multigraph half-edge configurations -/
section VirtualConstraints
variable {V E G : Type*} [Group G] (tail head : E → V)

/-- Left multiplication by `g` on all endpoints incident to vertex `v` (including self-loops). -/
def multigraphVertexLeftHom [DecidableEq V] (v : V) : G →* Equiv.Perm (Endpoint E → G) where
  toFun g := Equiv.piCongrRight fun p =>
    if endpointVertex tail head p = v then Equiv.mulLeft g else Equiv.refl G
  map_one' := by ext α p; by_cases hp : endpointVertex tail head p = v <;> simp [hp]
  map_mul' g h := by ext α p; by_cases hp : endpointVertex tail head p = v <;> simp [hp]

@[simp] theorem multigraphVertexLeftHom_apply [DecidableEq V] (v : V) (g : G)
    (α : Endpoint E → G) (p : Endpoint E) : multigraphVertexLeftHom tail head v g α p =
      if endpointVertex tail head p = v then g * α p else α p := by
  by_cases hp : endpointVertex tail head p = v <;> simp [multigraphVertexLeftHom, hp]

/-- Shared inverse-right multiplication by `g` on both endpoints of edge `e`. -/
def multigraphEdgeRightHom [DecidableEq E] (e : E) : G →* Equiv.Perm (Endpoint E → G) where
  toFun g := Equiv.piCongrRight fun p => if p.1 = e then Equiv.mulRight g⁻¹ else Equiv.refl G
  map_one' := by ext α p; by_cases hp : p.1 = e <;> simp [hp]
  map_mul' g h := by ext α p; by_cases hp : p.1 = e <;> simp [hp, mul_assoc]

@[simp] theorem multigraphEdgeRightHom_apply [DecidableEq E] (e : E) (g : G)
    (α : Endpoint E → G) (p : Endpoint E) : multigraphEdgeRightHom (E := E) (G := G) e g α p =
      if p.1 = e then α p * g⁻¹ else α p := by
  by_cases hp : p.1 = e <;> simp [multigraphEdgeRightHom, hp]

/-- Regional multigraph flatness: vertex gauges on `R` equalize internal-edge endpoints. -/
def IsMultigraphRegionFlat (R : Finset V)
    (α : ManyBody.RegionConfig (fun v => IncidentEndpoint tail head v → G) R) : Prop :=
  ∃ k : {v : V // v ∈ R} → G, ∀ e : E, ∀ (ht : tail e ∈ R) (hh : head e ∈ R),
    (k ⟨tail e, ht⟩)⁻¹ * α ⟨tail e, ht⟩ ⟨(e, false), rfl⟩ =
    (k ⟨head e, hh⟩)⁻¹ * α ⟨head e, hh⟩ ⟨(e, true), rfl⟩

/-- Global form of regional multigraph flatness on `Endpoint E → G`. -/
def IsMultigraphGlobalRegionFlat (R : Finset V) (α : Endpoint E → G) : Prop :=
  ∃ k : {v : V // v ∈ R} → G, ∀ e : E, ∀ (ht : tail e ∈ R) (hh : head e ∈ R),
    (k ⟨tail e, ht⟩)⁻¹ * α (e, false) = (k ⟨head e, hh⟩)⁻¹ * α (e, true)

/-- For a self-loop at `v ∈ R`, multigraph flatness forces both endpoint labels to coincide. -/
theorem IsMultigraphGlobalRegionFlat.selfLoop_eq {R : Finset V} {α : Endpoint E → G}
    (hflat : IsMultigraphGlobalRegionFlat tail head R α) {e : E}
    (hloop : tail e = head e) (hv : tail e ∈ R) : α (e, false) = α (e, true) :=
  let ⟨_, hk⟩ := hflat; mul_left_cancel (by
    have heq : (⟨tail e, hv⟩ : {v // v ∈ R}) = ⟨head e, hloop ▸ hv⟩ := Subtype.ext hloop
    simpa only [heq] using hk e hv (hloop ▸ hv))

section MatHelpers
variable {α β ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype G]

/-- The average of the permutation matrices of a group action. -/
def permAvg (φ : G →* Equiv.Perm ι) : Matrix ι ι ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, Matrix.permMatrixHom (R := ℂ) (φ g)

/-- The product of the matrices `f a` for `a` in a finite set, in the order of its list of elements.
-/
def finsetMatProd (s : Finset α) (f : α → Matrix ι ι ℂ) := (s.toList.map f).prod
private lemma isStarProj_permAvg (φ : G →* Equiv.Perm ι) : IsStarProjection (permAvg φ) :=
  Matrix.isStarProjection_inv_card_smul_sum
    { toFun := fun g => ⟨Matrix.permMatrixHom (R := ℂ) (φ g),
        Equiv.Perm.permMatrix_mem_unitaryGroup _⟩
      map_one' := Subtype.ext (by simp), map_mul' := fun _ _ => Subtype.ext (by simp) }
private lemma permAvg_fix (φ : G →* Equiv.Perm ι) (x : ι → ℂ) :
    permAvg φ *ᵥ x = x ↔ ∀ g : G, ∀ a : ι, x (φ g a) = x a := by
  have hval (a) :
      (permAvg φ *ᵥ x) a = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, x (φ g⁻¹ a) := by
    simp only [permAvg, Matrix.smul_mulVec, Matrix.sum_mulVec, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]; congr 1; refine Finset.sum_congr rfl fun g _ => ?_
    change (Equiv.Perm.permMatrix ℂ (φ g)⁻¹ *ᵥ x) a = _
    rw [Matrix.permMatrix_mulVec, map_inv]; rfl
  refine ⟨fun h g a => ?_, fun h => funext fun a => ?_⟩
  · rw [← congrFun h (φ g a), ← congrFun h a, hval, hval]; congr 1
    exact (Equiv.sum_comp (Equiv.mulLeft g) fun k => x (φ k⁻¹ (φ g a))).symm.trans
      (Finset.sum_congr rfl fun k _ => by simp [← Equiv.Perm.mul_apply, ← map_mul, mul_assoc])
  · rw [hval, Finset.sum_congr rfl fun g _ => h g⁻¹ a]
    simp [show (Fintype.card G : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
private lemma comm_permAvg {φ ψ : G →* Equiv.Perm ι} (h : ∀ g k, Commute (φ g) (ψ k)) :
    Commute (permAvg φ) (permAvg ψ) :=
  Commute.smul_left (Commute.smul_right (Commute.sum_left _ _ _ fun g _ =>
    Commute.sum_right _ _ _ fun k _ => (h g k).map (Matrix.permMatrixHom (R := ℂ))) _) _
private lemma finsetMatProd_proj_fix (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hp : ∀ a, IsStarProjection (f a)) (hc : ∀ a b, Commute (f a) (f b)) :
    IsStarProjection (finsetMatProd s f) ∧
      ∀ x, finsetMatProd s f *ᵥ x = x ↔ ∀ a ∈ s, f a *ᵥ x = x :=
  ⟨list_prod_isStarProjection_of_commute s.toList f hp hc,
    fun x => by simpa [finsetMatProd] using
      list_prod_mulVec_eq_self_iff_of_commute s.toList f hp hc x⟩
private lemma finsetMatProd_comm_r (M : Matrix ι ι ℂ) (s : Finset α)
    (f : α → Matrix ι ι ℂ) (h : ∀ a, Commute M (f a)) : Commute M (finsetMatProd s f) :=
  Commute.list_prod_right _ _ fun _ ha => let ⟨a, _, e⟩ := List.mem_map.mp ha; e ▸ h a
private lemma finsetMatProd_comm (s : Finset α) (f : α → Matrix ι ι ℂ) (t : Finset β)
    (g : β → Matrix ι ι ℂ) (h : ∀ a b, Commute (f a) (g b)) :
    Commute (finsetMatProd s f) (finsetMatProd t g) :=
  Commute.list_prod_left _ _ fun _ ha =>
    let ⟨a, _, e⟩ := List.mem_map.mp ha; e ▸ finsetMatProd_comm_r (f a) t g (h a)
end MatHelpers

variable [Fintype E] [DecidableEq E] [Fintype G]

/-- The bonds with both ends in the region `R`. -/
abbrev internalEdgeSet [DecidableEq V] (R : Finset V) : Finset E :=
  Finset.univ.filter fun e : E => tail e ∈ R ∧ head e ∈ R

/-- Left vertex averaging projector `A_v` on global multigraph half-edge configurations. -/
def multigraphVertexAverage [DecidableEq V] [DecidableEq G] (v : V) :
    Matrix (Endpoint E → G) (Endpoint E → G) ℂ :=
  permAvg (multigraphVertexLeftHom tail head v)

/-- Shared right edge averaging projector `B_e` on global multigraph half-edge configurations. -/
def multigraphEdgeAverage [DecidableEq G] (e : E) :
    Matrix (Endpoint E → G) (Endpoint E → G) ℂ :=
  permAvg (multigraphEdgeRightHom (E := E) (G := G) e)

/-- Diagonal indicator projector `D_R` onto flat configurations on region `R`. -/
def multigraphFlatProjector [DecidableEq G] (R : Finset V) :
    Matrix (Endpoint E → G) (Endpoint E → G) ℂ := open scoped Classical in
  Matrix.diagonal fun α => if IsMultigraphGlobalRegionFlat tail head R α then 1 else 0

/-- Combined regional virtual constraint `Q_R = (∏_{v ∈ R} A_v) (∏_{e ⊆ R} B_e) D_R`. -/
def multigraphRegionConstraint [DecidableEq V] [DecidableEq G] (R : Finset V) :
    Matrix (Endpoint E → G) (Endpoint E → G) ℂ :=
  finsetMatProd R (multigraphVertexAverage tail head (G := G)) *
    finsetMatProd (internalEdgeSet tail head R) (multigraphEdgeAverage (E := E) (G := G)) *
    multigraphFlatProjector tail head (G := G) R

local notation "vAvg" => multigraphVertexAverage tail head (G := G)
local notation "eAvg" => multigraphEdgeAverage (E := E) (G := G)
local notation "fProj" => multigraphFlatProjector tail head (G := G)
local notation "intSet" => internalEdgeSet tail head
variable [DecidableEq G]
private lemma flatProj_comm_permAvg (R : Finset V) {φ : G →* Equiv.Perm (Endpoint E → G)}
    (h : ∀ g α, IsMultigraphGlobalRegionFlat tail head R (φ g α) ↔
      IsMultigraphGlobalRegionFlat tail head R α) : Commute (fProj R) (permAvg φ) := by
  classical
  exact Commute.smul_right (Commute.sum_right _ _ _ fun g _ =>
    Matrix.commute_permMatrix_of_entry_invariant (A := fProj R) (τ := (φ g)⁻¹) fun _ _ => by
      simp only [multigraphFlatProjector, Matrix.diagonal_apply, ← map_inv,
        (φ g⁻¹).injective.eq_iff, h]) _
private lemma flatProj_comm_edgeAvg (R : Finset V) (e : E) : Commute (fProj R) (eAvg e) :=
  flatProj_comm_permAvg tail head R fun _ _ => exists_congr fun _ => forall_congr' fun f =>
    forall_congr' fun _ => forall_congr' fun _ => by
      by_cases hfe : f = e <;> simp [hfe, ← mul_assoc]
private lemma flatProj_isStarProj (R : Finset V) : IsStarProjection (fProj R) := by
  classical
  exact (isStarProjection_iff').mpr ⟨by
    simp only [multigraphFlatProjector, Matrix.diagonal_mul_diagonal]
    congr 1; funext _; split_ifs <;> simp, by
    change (fProj R)ᴴ = fProj R; ext _ _
    simp only [multigraphFlatProjector, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all⟩
variable [DecidableEq V]
private lemma vertexAvg_comm (v w : V) : Commute (vAvg v) (vAvg w) :=
  if hvw : v = w then hvw ▸ Commute.refl _ else comm_permAvg fun _ _ => by
    ext α p; by_cases hpv : endpointVertex tail head p = v <;>
      by_cases hpw : endpointVertex tail head p = w <;> simp_all
private lemma edgeAvg_comm (e f : E) : Commute (eAvg e) (eAvg f) :=
  if hef : e = f then hef ▸ Commute.refl _ else comm_permAvg fun _ _ => by
    ext α p; by_cases hpe : p.1 = e <;> by_cases hpf : p.1 = f <;> simp_all
private lemma vertexAvg_comm_edgeAvg (v : V) (e : E) : Commute (vAvg v) (eAvg e) :=
  comm_permAvg fun _ _ => by
    ext α p; by_cases hpv : endpointVertex tail head p = v <;>
      by_cases hpe : p.1 = e <;> simp [hpv, hpe, mul_assoc]
private lemma flatProj_comm_vertexAvg (R : Finset V) (v : V) : Commute (fProj R) (vAvg v) :=
  flatProj_comm_permAvg tail head R fun g α =>
    have hs (h : G) (β) : IsMultigraphGlobalRegionFlat tail head R β →
        IsMultigraphGlobalRegionFlat tail head R (multigraphVertexLeftHom tail head v h β) :=
      fun ⟨k, hk⟩ => ⟨fun w => (if w.val = v then h else 1) * k w, fun e ht hh => by
        simp only [multigraphVertexLeftHom_apply, endpointVertex, Bool.false_eq_true, ↓reduceIte,
          _root_.mul_inv_rev]; split_ifs <;> simp [hk e ht hh]⟩
    ⟨fun h => by simpa [← Equiv.Perm.mul_apply, ← map_mul] using hs g⁻¹ _ h, hs g α⟩
private lemma comm_flat (R : Finset V) :
    Commute (finsetMatProd R vAvg * finsetMatProd (intSet R) eAvg) (fProj R) :=
  (finsetMatProd_comm_r _ _ _ (flatProj_comm_vertexAvg tail head R)).symm.mul_left
    (finsetMatProd_comm_r _ _ _ (flatProj_comm_edgeAvg tail head R)).symm

/-- Source: SCP10, Theorem 6.12 (virtual multigraph commutation): `[Q_R, Q_S] = 0`. -/
theorem multigraphRegionConstraint_commute (R S : Finset V) :
    Commute (multigraphRegionConstraint tail head (G := G) R)
      (multigraphRegionConstraint tail head (G := G) S) := by
  classical
  have hVE (A B) := finsetMatProd_comm A vAvg (intSet B) eAvg (vertexAvg_comm_edgeAvg tail head)
  have hDV (A B) := finsetMatProd_comm_r (fProj A) B vAvg (flatProj_comm_vertexAvg tail head A)
  have hDE (A B) := finsetMatProd_comm_r (fProj A) (intSet B) eAvg (flatProj_comm_edgeAvg _ _ A)
  exact ((finsetMatProd_comm R vAvg S vAvg (vertexAvg_comm tail head) |>.mul_right (hVE R S)
    |>.mul_right (hDV S R).symm).mul_left (((hVE S R).symm.mul_right (finsetMatProd_comm
    (intSet R) eAvg (intSet S) eAvg (edgeAvg_comm (E := E) (G := G)))).mul_right
    (hDE S R).symm)).mul_left (((hDV R S).mul_right (hDE R S)).mul_right (by
      simp only [Commute, SemiconjBy, multigraphFlatProjector, Matrix.diagonal_mul_diagonal]
      congr 1; funext _; exact mul_comm _ _))

/-- Each regional virtual constraint `Q_R` is an orthogonal projector. -/
theorem multigraphRegionConstraint_isStarProjection (R : Finset V) :
    IsStarProjection (multigraphRegionConstraint tail head (G := G) R) :=
  ((finsetMatProd_proj_fix R vAvg (fun _ => isStarProj_permAvg _) (vertexAvg_comm tail head)).1.mul
    (finsetMatProd_proj_fix (intSet R) eAvg (fun _ => isStarProj_permAvg _)
      (edgeAvg_comm (E := E) (G := G))).1
    (finsetMatProd_comm _ _ _ _ (vertexAvg_comm_edgeAvg tail head))).mul
    (flatProj_isStarProj tail head R) (comm_flat tail head R)

/-- Fixed-space characterization of `Q_R`: left invariance, internal right invariance, flatness. -/
theorem multigraphRegionConstraint_mulVec_eq_self_iff (R : Finset V)
    (x : (Endpoint E → G) → ℂ) :
    multigraphRegionConstraint tail head (G := G) R *ᵥ x = x ↔
      (∀ v ∈ R, ∀ g : G, ∀ α, x (multigraphVertexLeftHom tail head v g α) = x α) ∧
      (∀ e : E, tail e ∈ R → head e ∈ R → ∀ g : G, ∀ α,
        x (multigraphEdgeRightHom (E := E) (G := G) e g α) = x α) ∧
      (∀ α, ¬ IsMultigraphGlobalRegionFlat tail head R α → x α = 0) := by
  classical
  obtain ⟨hV, hfixV⟩ := finsetMatProd_proj_fix R vAvg (fun _ => isStarProj_permAvg _)
    (vertexAvg_comm tail head)
  obtain ⟨hE, hfixE⟩ := finsetMatProd_proj_fix (intSet R) eAvg (fun _ => isStarProj_permAvg _)
    (edgeAvg_comm (E := E) (G := G))
  have hVE := finsetMatProd_comm R vAvg (intSet R) eAvg (vertexAvg_comm_edgeAvg tail head)
  rw [multigraphRegionConstraint,
    mulVec_mul_eq_self_iff_of_commute (hV.mul hE hVE).isIdempotentElem.eq
      (flatProj_isStarProj tail head R).isIdempotentElem.eq (comm_flat tail head R),
    mulVec_mul_eq_self_iff_of_commute hV.isIdempotentElem.eq hE.isIdempotentElem.eq hVE,
    and_assoc, hfixV x, hfixE x]
  simp only [internalEdgeSet, Finset.mem_filter, Finset.mem_univ, true_and, and_imp,
    multigraphVertexAverage, multigraphEdgeAverage, permAvg_fix]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  simp only [multigraphFlatProjector, Matrix.mulVec_diagonal, funext_iff]
  exact ⟨fun h α hα => by simpa [hα] using (h α).symm,
    fun h α => by split_ifs with hα <;> [exact one_mul _; simp [h α hα]]⟩
end VirtualConstraints

/-! ### Multigraph open-region contraction and canonical range characterization -/
section OpenRegionRange
variable {V E G : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
variable [Group G] [Fintype G] [DecidableEq G] (tail head : E → V)
local notation "Inc" => IncidentEndpoint tail head
local notation "RLP" => regularLegProjector (G := G)
private abbrev MReg (R : Finset V) := ManyBody.RegionConfig (fun v => Inc v → G) R
private abbrev MInt (R : Finset V) := {e : E // tail e ∈ R ∧ head e ∈ R}
private abbrev MBnd (R : Finset V) := RegionBoundaryEndpoint tail head (R : Set V) → G

/-- Open-region contraction matrix of multigraph site tensors `a` on region `R`. -/
def multigraphOpenRegionMatrix {Phys : V → Type*}
    (a : (v : V) → LocalConfig tail head (fun _ => G) v → Phys v → ℂ) (R : Finset V) :
    Matrix (ManyBody.RegionConfig Phys R)
      (RegionBoundaryEndpoint tail head (R : Set V) → G) ℂ :=
  fun σ θ => openCoefficient tail head (R : Set V) (fun v η => a v.val η (σ v)) (fun _ => 1) θ

/-- Regional ground space spanned by the open-region boundary states of `a` on `R`. -/
def multigraphRegionGroundSpace {Phys : V → Type*}
    (a : (v : V) → LocalConfig tail head (fun _ => G) v → Phys v → ℂ) (R : Finset V) :
    Submodule ℂ (ManyBody.RegionConfig Phys R → ℂ) :=
  (multigraphOpenRegionMatrix tail head a R).mulVecLin.range

/-- Canonical parent interaction `h_R = 1 - P_R` on region `R` (SCP10 Lemma 6.11, Thm 6.12). -/
def multigraphCanonicalParentInteraction {Phys : V → Type*}
    [∀ v, Fintype (Phys v)] [∀ v, DecidableEq (Phys v)]
    (a : (v : V) → LocalConfig tail head (fun _ => G) v → Phys v → ℂ) (R : Finset V) :
    Matrix (ManyBody.RegionConfig Phys R) (ManyBody.RegionConfig Phys R) ℂ :=
  1 - coordinateRangeProjector (multigraphRegionGroundSpace tail head a R)

/-- The canonical regular-projector open-region matrix on region `R` of a multigraph. -/
def multigraphCanonicalOpenRegionMatrix (R : Finset V) :
    Matrix (ManyBody.RegionConfig (fun v => IncidentEndpoint tail head v → G) R)
      (RegionBoundaryEndpoint tail head (R : Set V) → G) ℂ :=
  multigraphOpenRegionMatrix tail head (fun v η α => RLP (Inc v) α η) R

/-- Orthogonal projector onto the actual canonical regular open-region range on a multigraph. -/
def multigraphCanonicalRegionRangeProjector (R : Finset V) :
    Matrix (ManyBody.RegionConfig (fun v => IncidentEndpoint tail head v → G) R)
      (ManyBody.RegionConfig (fun v => IncidentEndpoint tail head v → G) R) ℂ :=
  coordinateRangeProjector
    (multigraphCanonicalOpenRegionMatrix tail head (G := G) R).mulVecLin.range
local notation "ΓM" => multigraphCanonicalOpenRegionMatrix tail head (G := G)

/-- Product-site factorization of the physical open-region matrix through the canonical one. -/
theorem regionPhysicalProductMatrix_mul_multigraphCanonicalOpenRegionMatrix
    {Phys : V → Type*} (a : (v : V) → LocalConfig tail head (fun _ => G) v → Phys v → ℂ)
    (ha : ∀ v, IsGInjective (regularLegRepresentation (IncidentEndpoint tail head v))
      (regularSiteMap (a v))) (R : Finset V) :
    regionPhysicalProductMatrix R (fun v => Matrix.of fun s α => a v α s) *
        multigraphCanonicalOpenRegionMatrix tail head (G := G) R =
      multigraphOpenRegionMatrix tail head a R := by
  classical
  ext σ θ; simp only [Matrix.mul_apply, regionPhysicalProductMatrix, Matrix.of_apply,
    multigraphCanonicalOpenRegionMatrix, multigraphOpenRegionMatrix, openCoefficient]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun η _ => ?_
  let b := ∏ e : E, openBondFactor tail head (R : Set V) (fun _ => 1) θ η e
  have h2 : ∑ α : MReg tail head (G := G) R, (∏ v : {v // v ∈ R}, a v.val (α v) (σ v)) *
      (b * ∏ v : {v // v ∈ R}, RLP (Inc v.val) (α v) (η v)) =
      b * ∏ v : {v // v ∈ R}, a v.val (η v) (σ v) := by
    rw [Finset.sum_congr rfl fun α _ => by rw [← mul_left_comm, ← Finset.prod_mul_distrib],
      ← Finset.mul_sum]; congr 1
    exact (Fintype.prod_sum fun (v : {v // v ∈ R}) x =>
      a v.val x (σ v) * RLP (Inc v.val) x (η v)).symm.trans (Finset.prod_congr rfl fun v _ =>
        (ha v.val).regularSiteMap_projector_coefficients (σ v) (η v))
  convert h2

private def etaOf (R : Finset V) (θ : MBnd tail head (G := G) R) (γ : MInt tail head R → G) :
    MReg tail head (G := G) R := fun v p =>
  if hi : tail p.val.1 ∈ R ∧ head p.val.1 ∈ R then γ ⟨p.val.1, hi⟩
  else θ ⟨p.val, by rw [p.property]; exact v.property, by
    rcases p with ⟨⟨e, b⟩, hp⟩; cases b
    · exact fun hh => hi ⟨by rw [show tail e = v.val from hp]; exact v.property, hh⟩
    · exact fun ht => hi ⟨ht, by rw [show head e = v.val from hp]; exact v.property⟩⟩
private lemma canonMat_eq_sum_int (R : Finset V) (α : MReg tail head (G := G) R)
    (θ : MBnd tail head (G := G) R) : ΓM R α θ = ∑ γ : MInt tail head R → G,
      ∏ v : {v // v ∈ R}, RLP (Inc v.val) (α v) (etaOf tail head R θ γ v) := by
  classical
  have hfac (η : MReg tail head (G := G) R) :
      (∏ e : E, openBondFactor tail head (R : Set V) (fun _ => 1) θ η e) =
        if ∃ γ : MInt tail head R → G, η = etaOf tail head R θ γ then 1 else 0 := by
    split_ifs with h
    · rcases h with ⟨γ, rfl⟩; exact Finset.prod_eq_one fun e _ => by
        by_cases ht : tail e ∈ R <;> by_cases hh : head e ∈ R <;>
          simp [openBondFactor, Matrix.one_apply, etaOf, ht, hh]
    · obtain ⟨⟨v, hv⟩, ⟨⟨e, b⟩, hp⟩, hdiff⟩ :
          ∃ v p, η v p ≠ etaOf tail head R θ
            (fun e => η ⟨tail e.val, e.property.1⟩ ⟨(e.val, false), rfl⟩) v p := by
        by_contra hall; push Not at hall; exact h ⟨_, funext fun v => funext fun p => hall v p⟩
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_; cases b
      · obtain rfl : tail e = v := hp
        by_cases hh : head e ∈ R <;> simp_all [openBondFactor, etaOf]
      · obtain rfl : head e = v := hp
        by_cases ht : tail e ∈ R <;> simp_all [openBondFactor, etaOf]
  have hunf : ΓM R α θ = ∑ η : MReg tail head (G := G) R,
      (∏ e : E, openBondFactor tail head (R : Set V) (fun _ => 1) θ η e) *
        ∏ v : {v // v ∈ R}, RLP (Inc v.val) (α v) (η v) := by
    simp only [multigraphCanonicalOpenRegionMatrix, multigraphOpenRegionMatrix, openCoefficient]
    convert rfl
  rw [hunf]; simp_rw [hfac, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact (Finset.sum_bij (fun γ _ => etaOf tail head R θ γ) (fun _ _ => by simp)
    (fun _ _ _ _ h => funext fun e => by
      simpa [etaOf, e.property.1, e.property.2] using
        congrFun (congrFun h ⟨tail e.val, e.property.1⟩) ⟨(e.val, false), rfl⟩)
    (fun _ hη =>
      let ⟨γ, h⟩ := (Finset.mem_filter.mp hη).2; ⟨γ, Finset.mem_univ _, h.symm⟩)
    (fun _ _ => rfl)).symm
private lemma regProj_left_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (g : G)
    (α β : ι → G) : RLP ι (fun p => g * α p) β = RLP ι α β := by
  simp only [regularLegProjector_apply]; congr 1
  exact (Equiv.sum_comp (Equiv.mulLeft g) _).symm.trans (Finset.sum_congr rfl fun h _ => by
    simp [show (fun p => g * α p) = (g * h) • β ↔ α = h • β by
      simp only [funext_iff, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_right_inj]])
private lemma regProj_right_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (g : G)
    (α β : ι → G) : RLP ι α (g • β) = RLP ι α β := by
  simp only [regularLegProjector_apply]; congr 1
  exact (Equiv.sum_comp (Equiv.mulRight g⁻¹) _).symm.trans
    (Finset.sum_congr rfl fun _ _ => by simp [smul_smul])
omit [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] in
private lemma forall_leftGauge [DecidableEq V] (R : Finset V)
    (f : MReg tail head (G := G) R → ℂ)
    (h1 : ∀ v : {v // v ∈ R}, ∀ g : G, ∀ α,
      f (fun w p => if w = v then g * α w p else α w p) = f α)
    (k : {v // v ∈ R} → G) : ∀ α, f (fun v p => (k v)⁻¹ * α v p) = f α :=
  Pi.mulSingle_induction_noncomm _ k (fun _ => by simp)
    (fun k₁ k₂ hk₁ hk₂ α => by
      have hc : (fun v p => ((k₁ * k₂) v)⁻¹ * α v p) =
          fun v p => (k₂ v)⁻¹ * ((k₁ v)⁻¹ * α v p) :=
        funext fun _ => funext fun _ => by simp [mul_assoc]
      rw [hc, hk₂, hk₁])
    (fun v g α => by convert h1 v g⁻¹ α using 2; funext w p; by_cases hw : w = v <;> simp [hw])
omit [Fintype V] in
private lemma regionLocalProj_fix (R : Finset V) (f : MReg tail head (G := G) R → ℂ)
    (hleft : ∀ (k : {v // v ∈ R} → G) α, f (fun v p => (k v)⁻¹ * α v p) = f α) :
    regionPhysicalProductMatrix R (fun v => RLP (Inc v)) *ᵥ f = f := by
  classical
  funext α; change (∑ β, (∏ v : {v // v ∈ R}, RLP (Inc v.val) (α v) (β v)) * f β) = f α
  simp_rw [regularLegProjector_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_coe, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  have hinner (k : {v // v ∈ R} → G) : (∑ β, (Fintype.card G : ℂ)⁻¹ ^ R.card *
        (∏ v : {v // v ∈ R}, if α v = k v • β v then (1 : ℂ) else 0) * f β) =
      (Fintype.card G : ℂ)⁻¹ ^ R.card * f α := by
    simp_rw [Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, forall_const,
      show ∀ β : MReg tail head (G := G) R, (∀ v, α v = k v • β v) ↔
          β = fun v p => (k v)⁻¹ * α v p from fun _ => by
        simp only [funext_iff, Pi.smul_apply, smul_eq_mul]
        exact forall₂_congr fun _ _ =>
          ⟨fun h => by rw [h, inv_mul_cancel_left], fun h => by rw [h, mul_inv_cancel_left]⟩,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq', hleft]
  simp_rw [hinner]; simp [Finset.sum_const, Fintype.card_pi, inv_pow,
    show (Fintype.card G : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

/-- Exact characterization of the canonical regular open-region range on a finite directed
multigraph: left invariance on `R`, shared internal-edge right invariance, and flatness. -/
theorem mem_multigraphCanonicalOpenRegionRange_iff (R : Finset V)
    (f : ManyBody.RegionConfig (fun v => IncidentEndpoint tail head v → G) R → ℂ) :
    f ∈ (multigraphCanonicalOpenRegionMatrix tail head (G := G) R).mulVecLin.range ↔
      (∀ v : {v : V // v ∈ R}, ∀ g : G, ∀ α,
        f (fun w p => if w = v then g * α w p else α w p) = f α) ∧
      (∀ e : E, tail e ∈ R → head e ∈ R → ∀ g : G, ∀ α,
        f (fun w p => if p.val.1 = e then α w p * g⁻¹ else α w p) = f α) ∧
      (∀ α, ¬ IsMultigraphRegionFlat tail head R α → f α = 0) := by
  classical
  let IE := MInt tail head R; constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun v₀ g α => Finset.sum_congr rfl fun θ _ => congrArg (· * x θ) (by
        simp_rw [canonMat_eq_sum_int]; exact Finset.sum_congr rfl fun γ _ =>
          Finset.prod_congr rfl fun v _ => by
            by_cases hv : v = v₀; · subst hv; simpa using regProj_left_inv g (α v) _
            · simp [hv]),
      fun e₀ ht₀ hh₀ g α => Finset.sum_congr rfl fun θ _ => congrArg (· * x θ) (by
        simp_rw [canonMat_eq_sum_int]
        let φ : (IE → G) ≃ (IE → G) := Equiv.piCongrRight fun e =>
          if e.val = e₀ then Equiv.mulRight g⁻¹ else Equiv.refl G
        exact (Equiv.sum_comp φ _).symm.trans (Finset.sum_congr rfl fun γ _ =>
          Finset.prod_congr rfl fun v _ => by
            simp only [regularLegProjector_apply]; congr 1
            refine Finset.sum_congr rfl fun h _ => if_congr ?_ rfl rfl
            simp only [funext_iff, Pi.smul_apply, smul_eq_mul, etaOf, φ]
            refine forall_congr' fun p => ?_
            by_cases hp : p.val.1 = e₀; · simp [hp, ht₀, hh₀, ← mul_assoc]
            · by_cases hi : tail p.val.1 ∈ R ∧ head p.val.1 ∈ R <;> simp [hp, hi])),
      fun α hα => Finset.sum_eq_zero fun θ _ => mul_eq_zero_of_left (by
        change ΓM R α θ = 0; rw [canonMat_eq_sum_int]; refine Finset.sum_eq_zero fun γ _ => ?_
        simp_rw [regularLegProjector_apply]; rw [Finset.prod_mul_distrib, Fintype.prod_sum]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => ?_); by_contra hne
        have hall (v) : α v = q v • etaOf tail head R θ γ v := by
          by_contra hv; exact hne (Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv))
        exact hα ⟨q, fun e ht hh => by simp [etaOf, ht, hh, congrFun (hall ⟨tail e, ht⟩)
          ⟨(e, false), rfl⟩, congrFun (hall ⟨head e, hh⟩) ⟨(e, true), rfl⟩]⟩) _⟩
  · rintro ⟨hleft1, hright1, hflat⟩
    let rAct (r : IE → G) : MReg tail head (G := G) R ≃ MReg tail head (G := G) R :=
      Equiv.piCongrRight fun _ => Equiv.piCongrRight fun p =>
        if hi : tail p.val.1 ∈ R ∧ head p.val.1 ∈ R then Equiv.mulRight (r ⟨p.val.1, hi⟩)
        else Equiv.refl G
    have hright (r : IE → G) : ∀ α, f (rAct r α) = f α := Pi.mulSingle_induction_noncomm _ r
      (fun α => congrArg f (funext fun _ => funext fun p => by
        by_cases hi : tail p.val.1 ∈ R ∧ head p.val.1 ∈ R <;> simp [rAct, hi]))
      (fun r₁ r₂ h1 h2 α => by
        have hcomp : rAct (r₁ * r₂) α = rAct r₂ (rAct r₁ α) :=
          funext fun _ => funext fun p => by
            by_cases hi : tail p.val.1 ∈ R ∧ head p.val.1 ∈ R <;> simp [rAct, hi, mul_assoc]
        rw [hcomp, h2, h1])
      (fun e g α => by
        convert hright1 e.val e.property.1 e.property.2 g⁻¹ α using 2; funext v p
        by_cases hi : tail p.val.1 ∈ R ∧ head p.val.1 ∈ R
        · by_cases hpe : p.val.1 = e.val; · simp [rAct, hpe, e.property.1, e.property.2]
          · simp [rAct, hi, hpe,
              show (⟨p.val.1, hi⟩ : IE) ≠ e from fun hc => hpe (congrArg Subtype.val hc)]
        · simp [rAct, hi, show p.val.1 ≠ e.val from fun hc => hi (hc ▸ e.property)])
    rw [show f = (Fintype.card (IE → G) : ℂ)⁻¹ • ∑ β, f β • fun α =>
        ∑ r : IE → G, ∏ v : {v // v ∈ R}, RLP (Inc v.val) (α v) (rAct r β v) from by
      funext α; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have h0 := congrFun (regionLocalProj_fix tail head R f
        (forall_leftGauge tail head R f hleft1)).symm α
      change f α = ∑ β, (∏ v : {v // v ∈ R}, RLP (Inc v.val) (α v) (β v)) * f β at h0
      have hc : (Fintype.card (IE → G) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [← inv_mul_cancel_left₀ hc (f α),
        show (Fintype.card (IE → G) : ℂ) * f α = ∑ _r : IE → G, f α by simp]; congr 1
      rw [Finset.sum_congr rfl fun r _ => (h0.trans (Equiv.sum_comp (rAct r) _).symm).trans
        (Finset.sum_congr rfl fun β _ => by rw [hright r β, mul_comm]), Finset.sum_comm]
      simp_rw [Finset.mul_sum]]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun β _ => ?_)
    by_cases hzero : f β = 0; · rw [hzero, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨k, hk⟩ : IsMultigraphRegionFlat tail head R β := by
      by_contra hn; exact hzero (hflat _ hn)
    let θβ : MBnd tail head (G := G) R := fun p =>
      (k ⟨endpointVertex tail head p.val, p.property.1⟩)⁻¹ *
        β ⟨endpointVertex tail head p.val, p.property.1⟩ ⟨p.val, rfl⟩
    let ψ : (IE → G) ≃ (IE → G) := Equiv.piCongrRight fun e =>
      Equiv.mulLeft ((k ⟨tail e.val, e.property.1⟩)⁻¹ *
        β ⟨tail e.val, e.property.1⟩ ⟨(e.val, false), rfl⟩)
    refine ⟨Pi.single θβ 1, ?_⟩; change ΓM R *ᵥ Pi.single θβ 1 = _
    rw [Matrix.mulVec_single_one]; funext α; change ΓM R α θβ = _; rw [canonMat_eq_sum_int]
    refine (Equiv.sum_comp ψ _).symm.trans (Finset.sum_congr rfl fun r _ =>
      Finset.prod_congr rfl fun ⟨v, hv⟩ _ => ?_)
    have hleg :
        rAct r β ⟨v, hv⟩ = k ⟨v, hv⟩ • etaOf tail head R θβ (ψ r) ⟨v, hv⟩ := by
      funext ⟨⟨e, b⟩, hp⟩; by_cases hi : tail e ∈ R ∧ head e ∈ R
      · cases b
        · obtain rfl : tail e = v := hp
          simp [rAct, etaOf, ψ, hi, Pi.smul_apply, smul_eq_mul, mul_assoc]
        · obtain rfl : head e = v := hp
          simp [rAct, etaOf, ψ, hi, Pi.smul_apply, smul_eq_mul, hk e hi.1 hi.2, ← mul_assoc]
      · obtain rfl : endpointVertex tail head (e, b) = v := hp
        simp [rAct, etaOf, θβ, hi, Pi.smul_apply, smul_eq_mul]
    rw [hleg, regProj_right_inv]

/-- Placed canonical multigraph regional range projector equals `Q_R` along `endpointSiteEquiv`. -/
theorem place_multigraphCanonicalRegionRangeProjector (R : Finset V) :
    ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) R
        (multigraphCanonicalRegionRangeProjector tail head (G := G) R) =
      Matrix.reindex (endpointSiteEquiv tail head (fun _ => G))
        (endpointSiteEquiv tail head (fun _ => G))
        (multigraphRegionConstraint tail head (G := G) R) := by
  classical
  let X := fun v => Inc v → G; let e := endpointSiteEquiv tail head (fun _ : E => G)
  let φ := e.trans (cutEquiv X R); let Q := multigraphRegionConstraint tail head (G := G) R
  have hQ := multigraphRegionConstraint_isStarProjection tail head (G := G) R
  have hL := isStarProjection_place (Out := X) R
    (coordinateRangeProjector_isStarProjection (ΓM R).mulVecLin.range)
  have hR : IsStarProjection (Matrix.reindex e e Q) := (isStarProjection_iff').mpr
    ⟨by rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hQ.isIdempotentElem.eq],
     by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
        ← Matrix.star_eq_conjTranspose, hQ.isSelfAdjoint.star_eq]⟩
  have hfix (M : Matrix (ManyBody.Config X) (ManyBody.Config X) ℂ) (hM : IsStarProjection M) (x) :
      x ∈ M.mulVecLin.range ↔ M *ᵥ x = x :=
    ⟨fun ⟨_, hy⟩ => by
      rw [← hy, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hM.isIdempotentElem.eq],
     fun h => ⟨_, h⟩⟩
  apply matrix_eq_of_isStarProjection_range_eq hL hR; ext x
  rw [hfix _ hL x, hfix _ hR x, place_mulVec_eq_self_iff,
    show Matrix.reindex e e Q *ᵥ x = x ↔ Q *ᵥ (x ∘ e) = x ∘ e from
      ⟨fun h => by simpa [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Function.comp_def]
          using congrArg (· ∘ e) h,
       fun h => by simpa [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Function.comp_def]
          using congrArg (· ∘ e.symm) h⟩, multigraphRegionConstraint_mulVec_eq_self_iff]
  simp_rw [coordinateRangeProjector_mulVec_eq_self_iff,
    mem_multigraphCanonicalOpenRegionRange_iff]
  have hactL (v : {v // v ∈ R}) (g : G) (β : MReg tail head (G := G) R) (τ) :
      e (multigraphVertexLeftHom tail head v.val g (φ.symm (β, τ))) =
        (cutEquiv X R).symm ((fun w p => if w = v then g * β w p else β w p), τ) := by
    funext w ⟨p, hp⟩; subst hp; by_cases hw : endpointVertex tail head p ∈ R
    · by_cases hvw : endpointVertex tail head p = v.val
      · simp [φ, e, cutEquiv, hvw]
      · simp [φ, e, cutEquiv, hw, hvw,
          show (⟨_, hw⟩ : {v // v ∈ R}) ≠ v from fun hc => hvw (congrArg Subtype.val hc)]
    · simp [φ, e, cutEquiv, hw,
        show endpointVertex tail head p ≠ v.val from fun hc => hw (hc ▸ v.property)]
  have hactR (f : E) (ht : tail f ∈ R) (hh : head f ∈ R) (g : G)
      (β : MReg tail head (G := G) R) (τ) :
      e (multigraphEdgeRightHom (E := E) (G := G) f g (φ.symm (β, τ))) =
        (cutEquiv X R).symm ((fun w p => if p.val.1 = f then β w p * g⁻¹ else β w p), τ) := by
    funext w ⟨p, hp⟩; subst hp; by_cases hw : endpointVertex tail head p ∈ R
    · by_cases hpf : p.1 = f <;> simp [φ, e, cutEquiv, hw, hpf]
    · simp [φ, e, cutEquiv, hw, show p.1 ≠ f from by
        rintro rfl; rcases p with ⟨_, b⟩; cases b <;> [exact hw ht; exact hw hh]]
  have hflat (β : MReg tail head (G := G) R) (τ) : IsMultigraphGlobalRegionFlat tail head R
      (φ.symm (β, τ)) ↔ IsMultigraphRegionFlat tail head R β := exists_congr fun _ =>
    forall_congr' fun _ => forall_congr' fun ht => forall_congr' fun hh => by
      simp [φ, e, cutEquiv, endpointVertex, ht, hh]
  have heq (p) : e (φ.symm p) = (cutEquiv X R).symm p := by simp [φ]
  refine ⟨fun h => ⟨fun v hv g α => ?_, fun f ht hh g α => ?_, fun α hα => ?_⟩,
    fun ⟨h1, h2, h3⟩ τ => ⟨fun v g β => ?_, fun f ht hh g β => ?_, fun β hβ => ?_⟩⟩
  · obtain ⟨⟨β, τ⟩, rfl⟩ := φ.symm.surjective α
    simpa [placeSlice, hactL ⟨v, hv⟩, heq] using (h τ).1 ⟨v, hv⟩ g β
  · obtain ⟨⟨β, τ⟩, rfl⟩ := φ.symm.surjective α
    simpa [placeSlice, hactR f ht hh, heq] using (h τ).2.1 f ht hh g β
  · obtain ⟨⟨β, τ⟩, rfl⟩ := φ.symm.surjective α
    simpa [placeSlice, heq] using (h τ).2.2 β (mt (hflat β τ).mpr hα)
  · simpa [placeSlice, hactL v, heq] using h1 v.val v.property g (φ.symm (β, τ))
  · simpa [placeSlice, hactR f ht hh, heq] using h2 f ht hh g (φ.symm (β, τ))
  · simpa [placeSlice, heq] using h3 (φ.symm (β, τ)) (mt (hflat β τ).mp hβ)

/-- Canonical regular open-region range projectors on a finite directed multigraph commute. -/
theorem multigraphCanonicalRegionRangeProjector_lifts_commute (R S : Finset V) :
    Commute (ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) R
        (multigraphCanonicalRegionRangeProjector tail head (G := G) R))
      (ManyBody.place (X := fun v => IncidentEndpoint tail head v → G) S
        (multigraphCanonicalRegionRangeProjector tail head (G := G) S)) := by
  rw [place_multigraphCanonicalRegionRangeProjector, place_multigraphCanonicalRegionRangeProjector]
  exact (multigraphRegionConstraint_commute tail head R S).map
    (Matrix.reindexAlgEquiv ℂ ℂ (endpointSiteEquiv tail head (fun _ : E => G)))
end OpenRegionRange

/-! ### Physical transport to locally regular G-isometric multigraph PEPS -/
section PhysicalTransport
variable {V E G : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
variable [Fintype G] [DecidableEq G]
variable {Phys : V → Type*} [∀ v, Fintype (Phys v)] [∀ v, DecidableEq (Phys v)]
variable (tail head : E → V)

/-- The canonical multigraph parent interaction `h_R = 1 - P_R` is an orthogonal projector. -/
theorem multigraphCanonicalParentInteraction_isStarProjection
    (a : (v : V) → LocalConfig tail head (fun _ => G) v → Phys v → ℂ) (R : Finset V) :
    IsStarProjection (multigraphCanonicalParentInteraction tail head a R) :=
  (coordinateRangeProjector_isStarProjection _).one_sub

variable [Group G]
local notation "Inc" => IncidentEndpoint tail head
local notation "RLP" => regularLegProjector (G := G)
local notation "CRP" => coordinateRangeProjector
local notation "RPP" => regionPhysicalProductMatrix
local notation "ΓM" => multigraphCanonicalOpenRegionMatrix tail head (G := G)
local notation "QRP" => multigraphCanonicalRegionRangeProjector tail head (G := G)
local notation "MGS" => multigraphRegionGroundSpace tail head

/-- Source: SCP10, Theorem 6.12 (multigraph physical range projectors, no surjectivity). -/
theorem multigraphRegularIsometric_regionRangeProjector_lifts_commute
    (a : (v : V) → LocalConfig tail head (fun _ => G) v → Phys v → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEndpoint tail head v))
      (regularSiteMap (a v))) (R S : Finset V) :
    Commute (ManyBody.place (X := Phys) R (CRP (MGS a R)))
      (ManyBody.place (X := Phys) S (CRP (MGS a S))) := by
  classical
  choose c hc hgram using fun v => (ha v).exists_regularSiteGram
  let A (v : V) : Matrix (Phys v) (Inc v → G) ℂ := Matrix.of fun s α => a v α s
  let L (v : V) : Matrix (Inc v → G) (Phys v) ℂ := (c v : ℂ)⁻¹ • (A v)ᴴ
  let J (v : V) := A v * L v
  have hlocal (v : V) : (A v)ᴴ * A v = (c v : ℂ) • RLP (Inc v) := by
    ext α β; simpa only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, regularLegProjector_apply, div_eq_mul_inv, mul_assoc] using
      hgram v α β
  have hLA (v : V) : L v * A v = RLP (Inc v) := by
    rw [smul_mul, hlocal, smul_smul, inv_mul_cancel₀ (by exact_mod_cast (hc v).ne'), one_smul]
  have hJA (v : V) : J v * A v = A v := by
    rw [Matrix.mul_assoc, hLA]
    exact Matrix.ext fun s η => (ha v).toIsGInjective.regularSiteMap_projector_coefficients s η
  have hJ (v : V) : IsStarProjection (J v) := (isStarProjection_iff').mpr
    ⟨by change (A v * L v) * (A v * L v) = _; rw [← Matrix.mul_assoc, hJA], by
      change (A v * ((c v : ℂ)⁻¹ • (A v)ᴴ))ᴴ = _
      simp [J, L, Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]⟩
  have hmap (T : Finset V) : (ΓM T).mulVecLin.range.map (RPP T A).mulVecLin = MGS a T := by
    rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul,
      regionPhysicalProductMatrix_mul_multigraphCanonicalOpenRegionMatrix tail head a
        (fun v => (ha v).toIsGInjective) T]; rfl
  have hsupport (T : Finset V) : RPP T J * CRP (MGS a T) = CRP (MGS a T) :=
    matrix_mul_eq_right_of_fixes_range fun x hx => by
      rw [range_coordinateRangeProjector, ← hmap T] at hx; obtain ⟨z, -, rfl⟩ := hx
      change RPP T J *ᵥ (RPP T A *ᵥ z) = _
      rw [Matrix.mulVec_mulVec, regionPhysicalProductMatrix_mul
        (In := fun v => Inc v → G) (Mid := Phys) (Out := Phys)]; simp_rw [hJA]; rfl
  have hintertwine (T : Finset V) : CRP (MGS a T) * RPP T A = RPP T A * QRP T := by
    let AT := RPP T A; let ET := RPP T (fun v => RLP (Inc v)); let QT := QRP T
    let cT : ℝ := ∏ v : {v // v ∈ T}, c v.val
    have hcT : 0 < cT := Finset.prod_pos fun v _ => hc v.val
    have hGram : ATᴴ * AT = (cT : ℂ) • ET := by
      rw [regionPhysicalProductMatrix_conjTranspose, regionPhysicalProductMatrix_mul]
      simp_rw [hlocal]; ext α β
      simp only [ET, cT, regionPhysicalProductMatrix, Matrix.smul_apply, smul_eq_mul,
        Finset.prod_mul_distrib, Complex.ofReal_prod]
    have hEQ : ET * QT = QT := matrix_mul_eq_right_of_fixes_range fun f hf => by
      rw [show QT = CRP (ΓM T).mulVecLin.range from rfl, range_coordinateRangeProjector,
        mem_multigraphCanonicalOpenRegionRange_iff] at hf
      exact regionLocalProj_fix tail head T f (forall_leftGauge tail head T f hf.1)
    have hET : ETᴴ = ET := smul_right_injective _ (Complex.ofReal_ne_zero.mpr hcT.ne') <| by
      have h := congrArg Matrix.conjTranspose hGram
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal] at h; exact h.symm.trans hGram
    have hQT : IsStarProjection QT := coordinateRangeProjector_isStarProjection _
    have hQE : QT * ET = QT := by
      simpa only [Matrix.conjTranspose_mul, hET, show QTᴴ = QT from hQT.isSelfAdjoint.star_eq]
        using congrArg Matrix.conjTranspose hEQ
    rw [← eq_coordinateRangeProjector_of_range
      (isStarProjection_smul_mul_mul_conjTranspose_of_gram AT hcT.ne' hGram hQT hEQ) _ (by
      rw [range_smul_mul_mul_conjTranspose_of_gram AT hcT.ne' hGram hQT hQE]
      change (CRP _).mulVecLin.range.map AT.mulVecLin = _
      rw [range_coordinateRangeProjector]; exact hmap T)]
    exact smul_mul_mul_conjTranspose_mul_of_gram AT hcT.ne' hGram hQE
  exact commute_place_of_productSiteTransport R S A L J _ _ (QRP R) (QRP S) (fun _ => rfl) hJ
    (fun v h0 => regularLegProjector_ne_zero (G := G) (ι := Inc v)
      (by rw [← hLA v, ← hJA v, h0, Matrix.zero_mul, Matrix.mul_zero]))
    (coordinateRangeProjector_isStarProjection _) (coordinateRangeProjector_isStarProjection _)
    (hsupport R) (hsupport S) (hintertwine R) (hintertwine S)
    (multigraphCanonicalRegionRangeProjector_lifts_commute tail head R S)

/-- Source: SCP10, Theorem 6.12 (multigraph canonical parent interactions `h_R = 1 - P_R`). -/
theorem multigraphRegularIsometric_canonicalRegionParentInteractions_commute
    (a : (v : V) → LocalConfig tail head (fun _ => G) v → Phys v → ℂ)
    (ha : ∀ v, IsGIsometric (regularLegRepresentation (IncidentEndpoint tail head v))
      (regularSiteMap (a v))) (R S : Finset V) :
    Commute (ManyBody.place (X := Phys) R (multigraphCanonicalParentInteraction tail head a R))
      (ManyBody.place (X := Phys) S (multigraphCanonicalParentInteraction tail head a S)) := by
  simp only [multigraphCanonicalParentInteraction, ManyBody.place_sub, ManyBody.place_one]
  exact (Commute.one_right _).sub_right ((Commute.one_left _).sub_left
    (multigraphRegularIsometric_regionRangeProjector_lifts_commute tail head a ha R S))
end PhysicalTransport
end TNLean.PEPS
