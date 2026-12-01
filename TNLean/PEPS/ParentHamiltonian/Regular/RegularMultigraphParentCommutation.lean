/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Tensor.Torus.TorusLabelledOpenCoefficient
import TNLean.PEPS.ParentHamiltonian.Placement.ProductSiteProjectorCommutation
import TNLean.PEPS.ParentHamiltonian.Regular.RegularIsometricSiteImages
import TNLean.PEPS.Injectivity.Regular.RegularTorusSite
import TNLean.PEPS.ParentHamiltonian.GInjective.GIsometricParentHamiltonian
import QICLean.Representation.Twirl.FiniteGroupUnitaryAverage
import QICLean.Algebra.Matrix.MonomialMatrix
import QICLean.Algebra.MonoidAux

/-!
# Commuting parent Hamiltonians of G-isometric PEPS on finite directed multigraphs

On any finite directed multigraph `(tail, head : E → V)` (parallel edges and self-loops included),
locally regular `G`-isometric PEPS have commuting regional range projectors and parent interactions
`h_R = 1 - P_R` on all `R, S : Finset V` (square tori `w, h ≥ 1`, MPS cycles `N ≥ 1`, and
`MPSTensor.IsNNCPH` for all `N`). Source: SCP10 (arXiv:1001.3807), §6.4, Lemma 6.11 & Thm 6.12.
**Local fix (complement):** The parent term is `1 - P_R`, whereas the source's diagram names `P_R`
as `h_i`; see `docs/paper-gaps/scp10_g_isometric_commuting_parent_hamiltonian.tex`.
-/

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
private def permAvg (φ : G →* Equiv.Perm ι) : Matrix ι ι ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g : G, Matrix.permMatrixHom (R := ℂ) (φ g)
private def finsetMatProd (s : Finset α) (f : α → Matrix ι ι ℂ) := (s.toList.map f).prod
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
omit [DecidableEq ι] in
private lemma mulVec_mul_fix {P Q : Matrix ι ι ℂ} (hP : P * P = P) (hQ : Q * Q = Q)
    (hPQ : Commute P Q) (x : ι → ℂ) : (P * Q) *ᵥ x = x ↔ P *ᵥ x = x ∧ Q *ᵥ x = x :=
  ⟨fun h => ⟨by conv_lhs => rw [← h]; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hP, h],
    by conv_lhs => rw [← h]
       rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hPQ.symm.eq, Matrix.mul_assoc, hQ, h]⟩,
   fun ⟨hp, hq⟩ => by rw [← Matrix.mulVec_mulVec, hq, hp]⟩
private lemma finsetMatProd_proj_fix (s : Finset α) (f : α → Matrix ι ι ℂ)
    (hp : ∀ a, IsStarProjection (f a)) (hc : ∀ a b, Commute (f a) (f b)) :
    IsStarProjection (finsetMatProd s f) ∧
      ∀ x, finsetMatProd s f *ᵥ x = x ↔ ∀ a ∈ s, f a *ᵥ x = x := by
  have hlist (l : List α) : IsStarProjection (l.map f).prod ∧
      ∀ x, (l.map f).prod *ᵥ x = x ↔ ∀ a ∈ l, f a *ᵥ x = x := by
    induction l with
    | nil => exact ⟨IsStarProjection.one _, fun _ => by simp⟩
    | cons a l ih =>
      have hc' : Commute (f a) (l.map f).prod := Commute.list_prod_right _ _ fun _ hm =>
        let ⟨b, _, h⟩ := List.mem_map.mp hm; h ▸ hc a b
      refine ⟨by rw [List.map_cons, List.prod_cons]; exact (hp a).mul ih.1 hc', fun x => ?_⟩
      rw [List.map_cons, List.prod_cons, mulVec_mul_fix (hp a).isIdempotentElem.eq
        ih.1.isIdempotentElem.eq hc', ih.2 x]; simp
  simpa [finsetMatProd] using hlist s.toList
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
private abbrev internalEdgeSet [DecidableEq V] (R : Finset V) : Finset E :=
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
      fun ⟨k, hk⟩ => ⟨fun w => (if w.1 = v then h else 1) * k w, fun e ht hh => by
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
  rw [multigraphRegionConstraint, mulVec_mul_fix (hV.mul hE hVE).isIdempotentElem.eq
    (flatProj_isStarProj tail head R).isIdempotentElem.eq (comm_flat tail head R),
    mulVec_mul_fix hV.isIdempotentElem.eq hE.isIdempotentElem.eq hVE, and_assoc, hfixV x, hfixE x]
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
  fun σ θ => openCoefficient tail head (R : Set V) (fun v η => a v.1 η (σ v)) (fun _ => 1) θ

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
  have h2 : ∑ α : MReg tail head (G := G) R, (∏ v : {v // v ∈ R}, a v.1 (α v) (σ v)) *
      (b * ∏ v : {v // v ∈ R}, RLP (Inc v.1) (α v) (η v)) =
      b * ∏ v : {v // v ∈ R}, a v.1 (η v) (σ v) := by
    rw [Finset.sum_congr rfl fun α _ => by rw [← mul_left_comm, ← Finset.prod_mul_distrib],
      ← Finset.mul_sum]; congr 1
    exact (Fintype.prod_sum fun (v : {v // v ∈ R}) x =>
      a v.1 x (σ v) * RLP (Inc v.1) x (η v)).symm.trans (Finset.prod_congr rfl fun v _ =>
        (ha v.1).regularSiteMap_projector_coefficients (σ v) (η v))
  convert h2

private def etaOf (R : Finset V) (θ : MBnd tail head (G := G) R) (γ : MInt tail head R → G) :
    MReg tail head (G := G) R := fun v p =>
  if hi : tail p.1.1 ∈ R ∧ head p.1.1 ∈ R then γ ⟨p.1.1, hi⟩
  else θ ⟨p.1, by rw [p.2]; exact v.2, by
    rcases p with ⟨⟨e, b⟩, hp⟩; cases b
    · exact fun hh => hi ⟨by rw [show tail e = v.1 from hp]; exact v.2, hh⟩
    · exact fun ht => hi ⟨ht, by rw [show head e = v.1 from hp]; exact v.2⟩⟩
private lemma canonMat_eq_sum_int (R : Finset V) (α : MReg tail head (G := G) R)
    (θ : MBnd tail head (G := G) R) : ΓM R α θ = ∑ γ : MInt tail head R → G,
      ∏ v : {v // v ∈ R}, RLP (Inc v.1) (α v) (etaOf tail head R θ γ v) := by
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
            (fun e => η ⟨tail e.1, e.2.1⟩ ⟨(e.1, false), rfl⟩) v p := by
        by_contra hall; push Not at hall; exact h ⟨_, funext fun v => funext fun p => hall v p⟩
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_; cases b
      · obtain rfl : tail e = v := hp
        by_cases hh : head e ∈ R <;> simp_all [openBondFactor, etaOf]
      · obtain rfl : head e = v := hp
        by_cases ht : tail e ∈ R <;> simp_all [openBondFactor, etaOf]
  have hunf : ΓM R α θ = ∑ η : MReg tail head (G := G) R,
      (∏ e : E, openBondFactor tail head (R : Set V) (fun _ => 1) θ η e) *
        ∏ v : {v // v ∈ R}, RLP (Inc v.1) (α v) (η v) := by
    simp only [multigraphCanonicalOpenRegionMatrix, multigraphOpenRegionMatrix, openCoefficient]
    convert rfl
  rw [hunf]; simp_rw [hfac, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  exact (Finset.sum_bij (fun γ _ => etaOf tail head R θ γ) (fun _ _ => by simp)
    (fun _ _ _ _ h => funext fun e => by
      simpa [etaOf, e.2.1, e.2.2] using
        congrFun (congrFun h ⟨tail e.1, e.2.1⟩) ⟨(e.1, false), rfl⟩)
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
  funext α; change (∑ β, (∏ v : {v // v ∈ R}, RLP (Inc v.1) (α v) (β v)) * f β) = f α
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
        f (fun w p => if p.1.1 = e then α w p * g⁻¹ else α w p) = f α) ∧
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
          if e.1 = e₀ then Equiv.mulRight g⁻¹ else Equiv.refl G
        exact (Equiv.sum_comp φ _).symm.trans (Finset.sum_congr rfl fun γ _ =>
          Finset.prod_congr rfl fun v _ => by
            simp only [regularLegProjector_apply]; congr 1
            refine Finset.sum_congr rfl fun h _ => if_congr ?_ rfl rfl
            simp only [funext_iff, Pi.smul_apply, smul_eq_mul, etaOf, φ]
            refine forall_congr' fun p => ?_
            by_cases hp : p.1.1 = e₀; · simp [hp, ht₀, hh₀, ← mul_assoc]
            · by_cases hi : tail p.1.1 ∈ R ∧ head p.1.1 ∈ R <;> simp [hp, hi])),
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
        if hi : tail p.1.1 ∈ R ∧ head p.1.1 ∈ R then Equiv.mulRight (r ⟨p.1.1, hi⟩)
        else Equiv.refl G
    have hright (r : IE → G) : ∀ α, f (rAct r α) = f α := Pi.mulSingle_induction_noncomm _ r
      (fun α => congrArg f (funext fun _ => funext fun p => by
        by_cases hi : tail p.1.1 ∈ R ∧ head p.1.1 ∈ R <;> simp [rAct, hi]))
      (fun r₁ r₂ h1 h2 α => by
        have hcomp : rAct (r₁ * r₂) α = rAct r₂ (rAct r₁ α) :=
          funext fun _ => funext fun p => by
            by_cases hi : tail p.1.1 ∈ R ∧ head p.1.1 ∈ R <;> simp [rAct, hi, mul_assoc]
        rw [hcomp, h2, h1])
      (fun e g α => by
        convert hright1 e.1 e.2.1 e.2.2 g⁻¹ α using 2; funext v p
        by_cases hi : tail p.1.1 ∈ R ∧ head p.1.1 ∈ R
        · by_cases hpe : p.1.1 = e.1; · simp [rAct, hpe, e.2.1, e.2.2]
          · simp [rAct, hi, hpe,
              show (⟨p.1.1, hi⟩ : IE) ≠ e from fun hc => hpe (congrArg Subtype.val hc)]
        · simp [rAct, hi, show p.1.1 ≠ e.1 from fun hc => hi (hc ▸ e.2)])
    rw [show f = (Fintype.card (IE → G) : ℂ)⁻¹ • ∑ β, f β • fun α =>
        ∑ r : IE → G, ∏ v : {v // v ∈ R}, RLP (Inc v.1) (α v) (rAct r β v) from by
      funext α; simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have h0 := congrFun (regionLocalProj_fix tail head R f
        (forall_leftGauge tail head R f hleft1)).symm α
      change f α = ∑ β, (∏ v : {v // v ∈ R}, RLP (Inc v.1) (α v) (β v)) * f β at h0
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
      (k ⟨endpointVertex tail head p.1, p.2.1⟩)⁻¹ *
        β ⟨endpointVertex tail head p.1, p.2.1⟩ ⟨p.1, rfl⟩
    let ψ : (IE → G) ≃ (IE → G) := Equiv.piCongrRight fun e =>
      Equiv.mulLeft ((k ⟨tail e.1, e.2.1⟩)⁻¹ *
        β ⟨tail e.1, e.2.1⟩ ⟨(e.1, false), rfl⟩)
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
      e (multigraphVertexLeftHom tail head v.1 g (φ.symm (β, τ))) =
        (cutEquiv X R).symm ((fun w p => if w = v then g * β w p else β w p), τ) := by
    funext w ⟨p, hp⟩; subst hp; by_cases hw : endpointVertex tail head p ∈ R
    · by_cases hvw : endpointVertex tail head p = v.1
      · simp [φ, e, cutEquiv, hvw]
      · simp [φ, e, cutEquiv, hw, hvw,
          show (⟨_, hw⟩ : {v // v ∈ R}) ≠ v from fun hc => hvw (congrArg Subtype.val hc)]
    · simp [φ, e, cutEquiv, hw,
        show endpointVertex tail head p ≠ v.1 from fun hc => hw (hc ▸ v.2)]
  have hactR (f : E) (ht : tail f ∈ R) (hh : head f ∈ R) (g : G)
      (β : MReg tail head (G := G) R) (τ) :
      e (multigraphEdgeRightHom (E := E) (G := G) f g (φ.symm (β, τ))) =
        (cutEquiv X R).symm ((fun w p => if p.1.1 = f then β w p * g⁻¹ else β w p), τ) := by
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
  · simpa [placeSlice, hactL v, heq] using h1 v.1 v.2 g (φ.symm (β, τ))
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
    let cT : ℝ := ∏ v : {v // v ∈ T}, c v.1
    have hcT : 0 < cT := Finset.prod_pos fun v _ => hc v.1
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

private lemma isGInjective_comp_equiv {G V₁ V₂ W : Type*} [Group G] [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] [AddCommGroup W] [Module ℂ W]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂} {f : V₂ →ₗ[ℂ] W}
    (hf : IsGInjective ρ₂ f) (E : V₁ ≃ₗ[ℂ] V₂)
    (hE : ∀ g x, E (ρ₁ g x) = ρ₂ g (E x)) : IsGInjective ρ₁ (f ∘ₗ E.toLinearMap) :=
  ⟨fun g => LinearMap.ext fun x => by simpa [hE] using LinearMap.congr_fun (hf.invariant g) (E x),
   fun x hx h0 => E.injective (map_zero E ▸ hf.injOn_invariants (E x)
     (fun g => by rw [← hE, hx g]) h0)⟩

/-! ### Positive-period square torus instantiation (all `width, height ≥ 1`) -/
section SquareTorus
variable {width height : ℕ} [NeZero width] [NeZero height]
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
variable {Phys : TorusVertex width height → Type*} [∀ v, Fintype (Phys v)]
local notation "tT" => torusLabelledBondTail (width := width) (height := height)
local notation "tH" => torusLabelledBondHead (width := width) (height := height)

/-- Place site-dependent four-leg tensors (top, right, down, left) on `TorusLabelledBond`. -/
def torusMultigraphSiteTensor
    (a : (v : TorusVertex width height) → G → G → G → G → Phys v → ℂ)
    (v : TorusVertex width height)
    (η : LocalConfig (torusLabelledBondTail (width := width) (height := height))
      torusLabelledBondHead (fun _ => G) v) (s : Phys v) : ℂ :=
  let c := torusLocalTupleEquiv v η; a v c.1 c.2.1 c.2.2.1 c.2.2.2 s

/-- Native four-leg regular `G`-isometry transports to labelled torus incidences (`w, h ≥ 1`). -/
theorem isGIsometric_torusMultigraphSiteTensor
    (a : (v : TorusVertex width height) → G → G → G → G → Phys v → ℂ)
    (ha : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (a v)))
    (v : TorusVertex width height) :
    IsGIsometric (regularLegRepresentation (G := G) (IncidentEndpoint tT tH v))
      (regularSiteMap (torusMultigraphSiteTensor a v)) := by
  classical
  let e := torusLocalTupleEquiv (width := width) (height := height) (V := G) v
  let E := LinearEquiv.funCongrLeft ℂ ℂ e.symm
  have hE_rep (g : G) (x) :
      E (regularLegRepresentation _ g x) = torusLegRep (leftRegularMatrix G) g (E x) := by
    funext c; change (regularLegRepresentation _ g x) (e.symm c) = _
    rw [regularLegRepresentation_apply, torusLegRep_leftRegularMatrix_apply]
    change x (g⁻¹ • e.symm c) = x (e.symm (g⁻¹ • c)); congr 1
    exact e.injective
      ((show e (g⁻¹ • e.symm c) = g⁻¹ • e (e.symm c) from rfl).trans (by simp))
  have hsite :
      regularSiteMap (torusMultigraphSiteTensor a v) = siteMap (a v) ∘ₗ E.toLinearMap :=
    LinearMap.ext fun x => funext fun s => (Equiv.sum_comp e.symm _).symm.trans
      (Finset.sum_congr rfl fun _ _ => by simp [torusMultigraphSiteTensor, e, E])
  rw [hsite]; refine ⟨isGInjective_comp_equiv (ha v).toIsGInjective E hE_rep, ?_⟩
  obtain ⟨c, hc, hinner⟩ := (ha v).exists_inner_eq; refine ⟨c, hc, fun x hx y hy => ?_⟩
  have hE_in : star (E x) ⬝ᵥ E y = star x ⬝ᵥ y :=
    Equiv.sum_comp e.symm fun η => star (x η) * y η
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, hE_in] using
    hinner (E x) (fun g => by rw [← hE_rep, hx g]) (E y) (fun g => by rw [← hE_rep, hy g])

/-- Source: SCP10, Theorem 6.12 on all positive-period square tori (`w, h ≥ 1`). -/
theorem torusLabelledRegularIsometric_parentInteractions_commute [∀ v, DecidableEq (Phys v)]
    (a : (v : TorusVertex width height) → G → G → G → G → Phys v → ℂ)
    (ha : ∀ v, IsGIsometric (torusLegRep (leftRegularMatrix G)) (siteMap (a v)))
    (R S : Finset (TorusVertex width height)) :
    Commute (ManyBody.place (X := Phys) R
        (multigraphCanonicalParentInteraction tT tH (torusMultigraphSiteTensor a) R))
      (ManyBody.place (X := Phys) S
        (multigraphCanonicalParentInteraction tT tH (torusMultigraphSiteTensor a) S)) :=
  multigraphRegularIsometric_canonicalRegionParentInteractions_commute
    tT tH (torusMultigraphSiteTensor a) (isGIsometric_torusMultigraphSiteTensor a ha) R S
end SquareTorus

/-! ### Periodic MPS rings for all `N ≥ 1` (`N = 1` self-loop, `N = 2` double-bond, all `N`) -/
section PeriodicCycleAndMPS
variable {G : Type*} [Fintype G] [DecidableEq G]
local notation "EndG" => Module.End ℂ (MonoidAlgebra ℂ G)
local notation "gM" => LinearMap.toMatrixAlgEquiv (MonoidAlgebra.basis G ℂ)
local notation "trG" => LinearMap.trace ℂ (MonoidAlgebra ℂ G)
local notation "LR" => Representation.leftRegular ℂ G
local notation "rAdj" => regularAdjoint
private lemma gM_adj (X : EndG) : gM (rAdj X) = (gM X)ᴴ := AlgEquiv.apply_symm_apply gM _
private lemma gM_tr (X : EndG) : trG X = (gM X).trace := LinearMap.trace_eq_matrix_trace _ _ X
variable [Group G]
private lemma gM_L (k : G) : gM (LR k) = leftRegularMatrix G k :=
  toMatrix_leftRegular_eq_leftRegularMatrix k

/-- Tail of edge `e` on the `N`-site directed cycle multigraph (`N ≥ 1`). -/
def cycleBondTail {N : ℕ} (e : Fin N) : Fin N := e

/-- Head `e + 1 (mod N)` of edge `e` on the `N`-site cycle multigraph (`N ≥ 1`). -/
def cycleBondHead {N : ℕ} [NeZero N] (e : Fin N) : Fin N := e + 1

/-- The two incident endpoints at site `v` on the `N`-site cycle multigraph (`N ≥ 1`). -/
def cycleLocalPairEquiv {N : ℕ} [NeZero N] (v : Fin N) :
    LocalConfig (cycleBondTail (N := N)) cycleBondHead (fun _ => G) v ≃ G × G where
  toFun η :=
    (η ⟨(v - 1, true), by simp [endpointVertex, cycleBondHead]⟩, η ⟨(v, false), rfl⟩)
  invFun c p := if p.1.2 then c.1 else c.2
  left_inv η := funext fun ⟨⟨e, b⟩, hp⟩ => by
    cases b
    · obtain rfl : e = v := hp; rfl
    · obtain rfl : e = v - 1 := eq_sub_of_add_eq hp; rfl
  right_inv _ := rfl

/-- Place an MPS tensor `A : Fin d → End ℂ[G]` on the `N`-site cycle multigraph (`N ≥ 1`). -/
def cycleMPSSiteTensor {N d : ℕ} [NeZero N] (A : Fin d → EndG) (v : Fin N)
    (η : LocalConfig (cycleBondTail (N := N)) cycleBondHead (fun _ => G) v) (s : Fin d) : ℂ :=
  let c := cycleLocalPairEquiv (G := G) v η; gM (A s) c.1 c.2

/-- A `G`-isometric MPS tensor `A` induces a regular `G`-isometric site tensor on the cycle. -/
theorem isGIsometric_cycleMPSSiteTensor {N d : ℕ} [NeZero N] {A : Fin d → EndG}
    (hA : IsGIsometricMPS A) (v : Fin N) :
    IsGIsometric (regularLegRepresentation (G := G)
        (IncidentEndpoint (cycleBondTail (N := N)) cycleBondHead v))
      (regularSiteMap (cycleMPSSiteTensor A v)) := by
  classical
  let e := cycleLocalPairEquiv (G := G) (N := N) v
  let I := IncidentEndpoint (cycleBondTail (N := N)) cycleBondHead v
  let Φ : ((I → G) → ℂ) ≃ₗ[ℂ] EndG := (LinearEquiv.funCongrLeft ℂ ℂ e.symm).trans
    { toFun := fun x => (gM).symm (Matrix.of fun β α => x (α, β))
      invFun := fun X p => gM X p.2 p.1
      map_add' := fun _ _ => (gM).injective (by ext _ _; simp)
      map_smul' := fun _ _ => (gM).injective (by ext _ _; simp)
      left_inv := fun _ => funext fun ⟨_, _⟩ => by simp
      right_inv := fun _ => (gM).injective (by ext _ _; simp) }
  have hΦ_mat (x) (β α : G) : gM (Φ x) β α = x (e.symm (α, β)) := by simp [Φ]
  have hΦ_rep (g : G) (x) :
      Φ (regularLegRepresentation _ g x) = Representation.linHom LR LR g (Φ x) := by
    apply (gM).injective; ext β α
    rw [hΦ_mat, regularLegRepresentation_apply, Representation.linHom_apply]
    change x (g⁻¹ • e.symm (α, β)) = (gM (LR g * Φ x * LR g⁻¹)) β α
    rw [map_mul, map_mul, gM_L g, gM_L g⁻¹, show (leftRegularMatrix G g * gM (Φ x) *
        leftRegularMatrix G g⁻¹) β α = gM (Φ x) (g⁻¹ * β) (g⁻¹ * α) from by
      simp only [Matrix.mul_apply, leftRegularMatrix_apply, mul_ite, mul_one, mul_zero, ite_mul,
        one_mul, zero_mul, show ∀ y, β = g * y ↔ y = g⁻¹ * β from fun _ =>
          ⟨fun h => by rw [h, inv_mul_cancel_left], fun h => by rw [h, mul_inv_cancel_left]⟩,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte], hΦ_mat]
    have hsm : e (g⁻¹ • e.symm (α, β)) = g⁻¹ • e (e.symm (α, β)) := rfl
    exact congrArg x (e.injective (hsm.trans (by simp)))
  have hsite : regularSiteMap (cycleMPSSiteTensor A v) = mpsSiteMap A ∘ₗ Φ.toLinearMap :=
    LinearMap.ext fun x => funext fun s => by
      change (∑ η, gM (A s) (e η).1 (e η).2 * x η) = trG (A s * Φ x)
      rw [gM_tr, map_mul, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, hΦ_mat]
      exact (Equiv.sum_comp e.symm _).symm.trans (by rw [Fintype.sum_prod_type]; simp [e])
  rw [hsite]; refine ⟨isGInjective_comp_equiv hA.isGInjective Φ hΦ_rep, ?_⟩
  obtain ⟨c, hc, hcomp⟩ := hA.exists_adjoint_comp; refine ⟨c, hc, fun x _ y hy => ?_⟩
  have havg := LinearMap.congr_fun hcomp (Φ y)
  rw [LinearMap.comp_apply, LinearMap.smul_apply,
    Representation.averageMap_id _ _ (fun g => by rw [← hΦ_rep, hy g])] at havg
  have htr : star (mpsSiteMap A (Φ x)) ⬝ᵥ mpsSiteMap A (Φ y) =
      trG (rAdj (Φ x) * ((c : ℂ) • Φ y)) := by
    rw [← havg]; simp only [dotProduct, Pi.star_apply, mpsAdjointSiteMap, LinearMap.sum_apply,
      LinearMap.smulRight_apply, LinearMap.proj_apply, Finset.mul_sum, mul_smul_comm, map_sum,
      map_smul, smul_eq_mul, mpsSiteMap_apply]
    exact Finset.sum_congr rfl fun s _ => by
      rw [show star (trG (A s * Φ x)) = trG (rAdj (Φ x) * rAdj (A s)) from by
        rw [gM_tr, gM_tr, map_mul, map_mul, gM_adj, gM_adj, ← Matrix.conjTranspose_mul,
          Matrix.trace_conjTranspose], mul_comm]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, htr, mul_smul_comm, map_smul, smul_eq_mul]
  congr 1; rw [gM_tr, map_mul, gM_adj, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hΦ_mat, dotProduct,
    Pi.star_apply]
  exact (Fintype.sum_prod_type (f := fun p : G × G =>
    star (x (e.symm p)) * y (e.symm p))).symm.trans
    (Equiv.sum_comp e.symm fun η => star (x η) * y η)

/-- Source: SCP10, Theorem 6.12 on all positive-period MPS cycle multigraphs (`N ≥ 1`). -/
theorem cycleLabelledMPS_parentInteractions_commute {N d : ℕ} [NeZero N] {A : Fin d → EndG}
    (hA : IsGIsometricMPS A) (R S : Finset (Fin N)) :
    Commute (ManyBody.place (X := fun _ => Fin d) R (multigraphCanonicalParentInteraction
          (cycleBondTail (N := N)) cycleBondHead (cycleMPSSiteTensor A) R))
      (ManyBody.place (X := fun _ => Fin d) S (multigraphCanonicalParentInteraction
          (cycleBondTail (N := N)) cycleBondHead (cycleMPSSiteTensor A) S)) :=
  multigraphRegularIsometric_canonicalRegionParentInteractions_commute
    cycleBondTail cycleBondHead (cycleMPSSiteTensor A) (isGIsometric_cycleMPSSiteTensor hA) R S

/-- Trace-contraction identity for two-site double-bond commutation. -/
theorem sum_trace_regularAdjoint_conj {d : ℕ} {A : Fin d → EndG} {c : ℂ}
    (h : mpsAdjointSiteMap A ∘ₗ mpsSiteMap A = c • (Representation.linHom LR LR).averageMap)
    (X Y : EndG) : ∑ a, trG (rAdj (A a) * X * A a * Y) =
      (c / (Fintype.card G : ℂ)) * ∑ g : G, trG (X * LR g⁻¹) * trG (Y * LR g) := by
  classical
  let E (i j : G) : EndG := (gM).symm (Matrix.single i j 1)
  have htrE (U : EndG) (i j : G) : trG (U * E i j) = gM U j i := by
    rw [gM_tr, map_mul, AlgEquiv.apply_symm_apply, Matrix.trace]
    simp [Matrix.mul_apply, Matrix.single_apply, ite_and]
  have hterm (p q : G) : ∑ a, gM (rAdj (A a) * X) p q * gM (A a * Y) q p =
      (c / (Fintype.card G : ℂ)) * ∑ g : G, gM (LR g⁻¹ * X) q q * gM (LR g * Y) p p := by
    have hZ := congrArg (fun W => trG (X * E q p * W)) (LinearMap.congr_fun h (Y * E p q))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Representation.averageMap_apply_eq_sum,
      mpsAdjointSiteMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      mpsSiteMap_apply, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
      invOf_eq_inv, Representation.linHom_apply] at hZ
    have hL : (∑ a, trG (A a * (Y * E p q)) * trG (X * E q p * rAdj (A a))) =
        ∑ a, gM (rAdj (A a) * X) p q * gM (A a * Y) q p := Finset.sum_congr rfl fun a _ => by
      rw [mul_comm, ← mul_assoc (A a), htrE, LinearMap.trace_mul_comm (g := rAdj (A a)),
        ← mul_assoc, htrE]
    rw [hL] at hZ; rw [div_eq_mul_inv, Finset.mul_sum]
    exact hZ.trans (Finset.sum_congr rfl fun g _ => by
      rw [← mul_assoc]; congr 1
      change trG (X * E q p * (LR g * (Y * E p q) * LR g⁻¹)) = _
      rw [← mul_assoc (X * E q p), LinearMap.trace_mul_comm (g := LR g⁻¹),
        show LR g⁻¹ * (X * E q p * (LR g * (Y * E p q))) =
          (LR g⁻¹ * X) * E q p * (LR g * Y) * E p q by simp only [mul_assoc],
        htrE, map_mul, map_mul, AlgEquiv.apply_symm_apply]
      simp [Matrix.mul_apply, Matrix.single_apply, ite_and])
  have htr_a (a) : trG (rAdj (A a) * X * A a * Y) =
      ∑ p : G, ∑ q : G, gM (rAdj (A a) * X) p q * gM (A a * Y) q p := by
    rw [gM_tr, mul_assoc (rAdj (A a) * X), map_mul, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [htr_a]; rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  simp_rw [hterm, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => by
    rw [← Finset.sum_mul_sum]
    congr 1 <;> (rw [LinearMap.trace_mul_comm, gM_tr, Matrix.trace]; rfl)

/-- Source: SCP10, Theorem 6.12 on the two-site periodic double-bond MPS ring (`N = 2`). -/
theorem IsGIsometricMPS.isNNCPH_regularMPSTensor_two {d : ℕ} {A : Fin d → EndG}
    (hA : IsGIsometricMPS A) : MPSTensor.IsNNCPH (regularMPSTensor A) 2 := by
  classical
  let B := regularMPSTensor A; let P2 := MPSTensor.parentRingInteraction B 2 2
  let sw : (Fin 2 → Fin d) → (Fin 2 → Fin d) := fun σ => ![σ 1, σ 0]
  have hsw (σ) : sw (sw σ) = σ := funext fun k => by fin_cases k <;> rfl
  let swLin : MPSTensor.NSiteSpace (Fin d) 2 →ₗ[ℂ] MPSTensor.NSiteSpace (Fin d) 2 :=
    LinearMap.funLeft ℂ ℂ sw
  have hterm0 : Matrix.toLin' (P2.term 0) = MPSTensor.parentInteraction B 2 :=
    LinearMap.ext fun _ => funext fun σ => by
      rw [Matrix.toLin'_apply, MPSTensor.parentRingInteraction_term_mulVec_apply_of_le B 2 2 le_rfl]
      simp [show ∀ τ, MPSTensor.replaceWindow 2 le_rfl (0 : Fin 2) σ τ = τ from fun _ =>
          funext fun k => by fin_cases k <;> rfl,
        show MPSTensor.extractWindow 2 (0 : Fin 2) σ = σ from
          funext fun k => by fin_cases k <;> rfl]
  have hterm1 :
      Matrix.toLin' (P2.term 1) = swLin ∘ₗ MPSTensor.parentInteraction B 2 ∘ₗ swLin :=
    LinearMap.ext fun _ => funext fun σ => by
      rw [Matrix.toLin'_apply, MPSTensor.parentRingInteraction_term_mulVec_apply_of_le B 2 2 le_rfl]
      simp only [show ∀ τ, MPSTensor.replaceWindow 2 le_rfl (1 : Fin 2) σ τ = sw τ from
          fun _ => funext fun k => by fin_cases k <;> rfl,
        show MPSTensor.extractWindow 2 (1 : Fin 2) σ = sw σ from
          funext fun k => by fin_cases k <;> rfl, LinearMap.comp_apply]; rfl
  obtain ⟨c₂, -, _, _, hparent⟩ := hA.parentInteraction_regularMPSTensor
  obtain ⟨c, -, hcomp⟩ := hA.exists_adjoint_comp
  have hcommA (i : Fin d) (g : G) := commute_leftRegular_of_conj (hA.invariant g i)
  have hcommA' (i : Fin d) (g : G) := commute_leftRegular_regularAdjoint (hcommA i) g
  let F := MPSTensor.groundSpaceFrame B 2
  have hF_entry (σ τ : Fin 2 → Fin d) : LinearMap.toMatrix' F σ τ =
      trG (A (σ 0) * A (σ 1) * rAdj (A (τ 0) * A (τ 1))) := by
    simp [F, LinearMap.toMatrix'_apply, MPSTensor.groundSpaceFrame_apply, Pi.single_apply, B,
      regularMPSTensor, ← map_mul, ← regularBondMatrix_regularAdjoint, trace_regularBondMatrix]
  have hFs_entry (σ τ : Fin 2 → Fin d) :
      LinearMap.toMatrix' (swLin ∘ₗ F ∘ₗ swLin) σ τ =
        trG (A (σ 1) * A (σ 0) * rAdj (A (τ 1) * A (τ 0))) := by
    rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      show swLin (Pi.single τ (1 : ℂ)) = Pi.single (sw τ) 1 from funext fun ρ => by
        simp [swLin, Pi.single_apply, show sw ρ = τ ↔ ρ = sw τ from
          ⟨fun h => by rw [← hsw ρ, h], fun h => by rw [h, hsw]⟩]]
    exact hF_entry (sw σ) (sw τ)
  have hdouble (u₀ u₁ v₀ v₁ : Fin d) :
      (∑ a, ∑ b, trG (A u₀ * A u₁ * rAdj (A a * A b)) *
        trG (A b * A a * rAdj (A v₁ * A v₀))) =
      ((c : ℂ) * ((c : ℂ) / (Fintype.card G : ℂ))) * ∑ g : G,
        trG (A u₀ * A u₁ * LR g⁻¹) * trG (rAdj (A v₀) * rAdj (A v₁) * LR g) := by
    rw [mul_assoc, ← sum_trace_regularAdjoint_conj hcomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have key := sum_trace_mul_regularAdjoint_mul_trace hcomp
      (fun g => (hcommA a g).mul_right ((hcommA' v₀ g).mul_right (hcommA' v₁ g)))
      (rAdj (A a) * (A u₀ * A u₁))
    simp only [regularAdjoint_mul] at *
    refine (Finset.sum_congr rfl fun b _ => ?_).trans (key.trans (by simp only [mul_assoc]))
    rw [← mul_assoc (A u₀ * A u₁), LinearMap.trace_mul_comm (g := rAdj (A a))]
    simp only [mul_assoc]
  have hF_comm : Commute F (swLin ∘ₗ F ∘ₗ swLin) := by
    apply LinearMap.toMatrix'.injective; rw [LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul]
    ext σ τ; rw [Matrix.mul_apply, Matrix.mul_apply, MPSTensor.sum_cfg_two, MPSTensor.sum_cfg_two]
    simp_rw [hF_entry, hFs_entry]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hdouble (σ 0) (σ 1) (τ 0) (τ 1)]; conv_rhs => rw [Finset.sum_comm]
    rw [hdouble (σ 1) (σ 0) (τ 1) (τ 0)]
    congr 1; refine Finset.sum_congr rfl fun g _ => congrArg₂ (· * ·) ?_ ?_
    · rw [mul_assoc (A (σ 0)), LinearMap.trace_mul_comm (f := A (σ 0)), mul_assoc (A (σ 1)),
        (hcommA (σ 0) g⁻¹).eq, ← mul_assoc]
    · rw [mul_assoc (rAdj (A (τ 0))), LinearMap.trace_mul_comm (f := rAdj (A (τ 0))),
        mul_assoc (rAdj (A (τ 1))), (hcommA' (τ 0) g).eq, ← mul_assoc]
  have h01 : Matrix.toLin' (P2.term 0) * Matrix.toLin' (P2.term 1) =
      Matrix.toLin' (P2.term 1) * Matrix.toLin' (P2.term 0) := by
    have hsw2 : swLin ∘ₗ swLin = LinearMap.id :=
      LinearMap.ext fun _ => funext fun σ => by simp [swLin, hsw]
    rw [hterm0, hterm1, hparent]
    simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul,
      Module.End.one_eq_id, LinearMap.id_comp, hsw2]
    exact ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right
      ((hF_comm.smul_left (c₂ : ℂ)⁻¹).smul_right (c₂ : ℂ)⁻¹))).eq
  intro i j; fin_cases i <;> fin_cases j
  · rfl
  · exact h01
  · exact h01.symm
  · rfl

/-- Source: SCP10, Theorem 6.12 for MPS on rings of every size `N : ℕ` (including `N = 1, 2`). -/
theorem IsGIsometricMPS.isNNCPH_regularMPSTensor_forall {d : ℕ} {A : Fin d → EndG}
    (hA : IsGIsometricMPS A) : ∀ N : ℕ, MPSTensor.IsNNCPH (regularMPSTensor A) N
  | 0 => fun i => Fin.elim0 i
  | 1 => fun i j => by rw [Subsingleton.elim i j]
  | 2 => hA.isNNCPH_regularMPSTensor_two
  | _ + 3 => hA.isNNCPH_regularMPSTensor (by omega)
end PeriodicCycleAndMPS

end TNLean.PEPS
