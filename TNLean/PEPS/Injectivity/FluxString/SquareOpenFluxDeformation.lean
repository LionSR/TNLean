/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.DualHomotopy.SquareDualHomotopy
public import TNLean.PEPS.Tensor.Network.LabelledOpenCoefficient
public import TNLean.PEPS.Tensor.Torus.TorusOperatorString

/-!
# Open-boundary flux-string deformation on the finite square lattice

On the finite open `(W + 1) × (H + 1)` square lattice `Fin (W + 1) × Fin (H + 1)`
with open virtual boundary legs around the perimeter and no periodic wraparound,
any two dual paths `p, q : SquareDualPath a b` with the same endpoints derive a
native vertex gauge `k` supported strictly on `squareInteriorVertices W H` (hence
`k = 1` on every boundary site).

Because `k` is trivial on the entire outer boundary, every open-boundary
coefficient `squareOpenCoefficient` and every contraction
`squareOpenBoundaryContraction` against an arbitrary (possibly correlated) joint
boundary tensor is identically unchanged when deforming `p` to `q`. No torus
embedding, collar restriction, abelianness of `G`, or homogeneity of site tensors
is assumed, and boundary site tensors need not even be `G`-invariant.

Source: Schuch, Cirac, and Pérez-García (SCP10), arXiv:1001.3807v3, Definition 6.13
and Lemma 6.14, local source lines 2166–2214 (bulk open-boundary geometry).
-/

@[expose] public section

noncomputable section
open scoped BigOperators Matrix

namespace TNLean.PEPS

open ManyBody (SquareLatticeVertex)
open DependentBondNetwork TNLean.Network.DependentBondNetwork

section LabelsAndHolonomy

variable {W H : ℕ} {G : Type*} [Group G]

/-- Group labels on all horizontal and downward vertical internal bonds of the
open `(W + 1) × (H + 1)` square lattice. Source: SCP10, Definition 6.13. -/
abbrev SquareBondLabels (W H : ℕ) (G : Type*) :=
  (SquareHorizBond W H → G) × (SquareVertBond W H → G)

/-- Vertex gauge action on native open-square bond labels, matching
`torusBondGauge` on internal bonds. Source: SCP10, Lemma 6.14. -/
def squareBondGauge (k : SquareLatticeVertex (W + 1) (H + 1) → G)
    (p : SquareBondLabels W H G) : SquareBondLabels W H G :=
  (fun e => k (e.1.succ, e.2) * p.1 e * (k (e.1.castSucc, e.2))⁻¹,
   fun e => k (e.1, e.2.castSucc) * p.2 e * (k (e.1, e.2.succ))⁻¹)

/-- Raise a single group element to signed integer crossing counts on the open
square lattice. -/
def squareFluxPowerLabels (g : G) (n : SquareBondCounts W H) : SquareBondLabels W H G :=
  (fun e => g ^ n.1 e, fun e => g ^ n.2 e)

/-- Native bond labels inserted by an open-square dual flux path `p`.
Source: SCP10, Definition 6.13, lines 2181–2197. -/
def squareDualFluxLabels (g : G) {a b : SquarePlaquette W H}
    (p : SquareDualPath a b) : SquareBondLabels W H G :=
  squareFluxPowerLabels g (squareDualPathCrossings p)

/-- Clockwise native plaquette holonomy on the open `(W + 1) × (H + 1)` square
lattice, matching `torusBondPlaquetteHolonomy`. Source: SCP10, Definition 6.13. -/
def squareBondPlaquetteHolonomy (p : SquareBondLabels W H G)
    (q : SquarePlaquette W H) : G :=
  (p.1 (q.1, q.2.castSucc))⁻¹ * p.2 (q.1.succ, q.2) *
    p.1 (q.1, q.2.succ) * (p.2 (q.1.castSucc, q.2))⁻¹

/-- A vertex gauge conjugates every open-square clockwise plaquette holonomy by
the gauge element at its lower-left corner. Source: SCP10, Lemma 6.14. -/
theorem squareBondPlaquetteHolonomy_squareBondGauge
    (k : SquareLatticeVertex (W + 1) (H + 1) → G)
    (p : SquareBondLabels W H G) (q : SquarePlaquette W H) :
    squareBondPlaquetteHolonomy (squareBondGauge k p) q =
      k (q.1.castSucc, q.2.castSucc) * squareBondPlaquetteHolonomy p q *
        (k (q.1.castSucc, q.2.castSucc))⁻¹ := by
  simp only [squareBondPlaquetteHolonomy, squareBondGauge, mul_inv_rev, inv_inv,
    mul_assoc, inv_mul_cancel_left]

/-- Open-square vertex gauges preserve every plaquette holonomy conjugacy class. -/
theorem conjClasses_squareBondPlaquetteHolonomy_squareBondGauge
    (k : SquareLatticeVertex (W + 1) (H + 1) → G)
    (p : SquareBondLabels W H G) (q : SquarePlaquette W H) :
    ConjClasses.mk (squareBondPlaquetteHolonomy (squareBondGauge k p) q) =
      ConjClasses.mk (squareBondPlaquetteHolonomy p q) := by
  rw [squareBondPlaquetteHolonomy_squareBondGauge, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  exact ⟨(k (q.1.castSucc, q.2.castSucc))⁻¹, by simp [mul_assoc]⟩

/-- Open-square vertex gauges preserve triviality of every plaquette holonomy. -/
@[simp]
theorem squareBondPlaquetteHolonomy_squareBondGauge_eq_one_iff
    (k : SquareLatticeVertex (W + 1) (H + 1) → G)
    (p : SquareBondLabels W H G) (q : SquarePlaquette W H) :
    squareBondPlaquetteHolonomy (squareBondGauge k p) q = 1 ↔
      squareBondPlaquetteHolonomy p q = 1 := by
  rw [squareBondPlaquetteHolonomy_squareBondGauge, mul_inv_eq_one, mul_eq_left]

/-- Clockwise plaquette holonomy of signed integer powers equals `g` raised to
the signed curl. -/
theorem squareBondPlaquetteHolonomy_zpow (g : G) (n : SquareBondCounts W H)
    (q : SquarePlaquette W H) :
    squareBondPlaquetteHolonomy (squareFluxPowerLabels g n) q = g ^ squareFluxCurl n q := by
  simp only [squareBondPlaquetteHolonomy, squareFluxPowerLabels, squareFluxCurl,
    ← zpow_neg, ← zpow_add]
  congr 1
  omega

/-- Clockwise plaquette holonomy of an open-square dual flux string equals
`g` at the source, `g⁻¹` at the target, and `1` elsewhere. Source: SCP10,
Definition 6.13 and Lemma 6.14, lines 2181–2214. -/
theorem squareBondPlaquetteHolonomy_squareDualFluxLabels
    (g : G) {a b : SquarePlaquette W H} (p : SquareDualPath a b) (q : SquarePlaquette W H) :
    squareBondPlaquetteHolonomy (squareDualFluxLabels g p) q =
      g ^ (squarePointMass a q - squarePointMass b q) := by
  rw [squareDualFluxLabels, squareBondPlaquetteHolonomy_zpow, p.fluxCurl]

theorem squareBondPlaquetteHolonomy_squareDualFluxLabels_source
    (g : G) {a b : SquarePlaquette W H} (p : SquareDualPath a b) (hab : a ≠ b) :
    squareBondPlaquetteHolonomy (squareDualFluxLabels g p) a = g := by
  simp [squareBondPlaquetteHolonomy_squareDualFluxLabels, squarePointMass, hab]

theorem squareBondPlaquetteHolonomy_squareDualFluxLabels_target
    (g : G) {a b : SquarePlaquette W H} (p : SquareDualPath a b) (hab : a ≠ b) :
    squareBondPlaquetteHolonomy (squareDualFluxLabels g p) b = g⁻¹ := by
  simp [squareBondPlaquetteHolonomy_squareDualFluxLabels, squarePointMass, hab.symm]

theorem squareBondPlaquetteHolonomy_squareDualFluxLabels_of_ne
    (g : G) {a b : SquarePlaquette W H} (p : SquareDualPath a b) (q : SquarePlaquette W H)
    (hqa : q ≠ a) (hqb : q ≠ b) :
    squareBondPlaquetteHolonomy (squareDualFluxLabels g p) q = 1 := by
  simp [squareBondPlaquetteHolonomy_squareDualFluxLabels, squarePointMass, hqa, hqb]

theorem squareBondPlaquetteHolonomy_squareDualFluxLabels_loop
    (g : G) {a : SquarePlaquette W H} (p : SquareDualPath a a) (q : SquarePlaquette W H) :
    squareBondPlaquetteHolonomy (squareDualFluxLabels g p) q = 1 := by
  simp [squareBondPlaquetteHolonomy_squareDualFluxLabels]

/-- Exponentiating an integer vertex gradient yields the native group gauge
without commutativity of `G`. -/
theorem squareFluxPowerLabels_add_gradient (g : G) (n : SquareBondCounts W H)
    (f : SquareLatticeVertex (W + 1) (H + 1) → ℤ) :
    squareFluxPowerLabels g (n + squareFluxGradient f) =
      squareBondGauge (fun v => g ^ f v) (squareFluxPowerLabels g n) := by
  ext e <;>
    simp only [squareFluxPowerLabels, squareFluxGradient, squareBondGauge,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, ← zpow_neg, ← zpow_add] <;>
    congr 1 <;> omega

/-- Every open-square homotopy derives a native vertex gauge supported in `R`. -/
theorem SquareDualHomotopy.exists_fluxGauge
    {R : Set (SquareLatticeVertex (W + 1) (H + 1))}
    {a b : SquarePlaquette W H} {p q : SquareDualPath a b}
    (h : SquareDualHomotopy R p q) (g : G) :
    ∃ k : SquareLatticeVertex (W + 1) (H + 1) → G,
      (∀ v, v ∉ R → k v = 1) ∧
      squareDualFluxLabels g q = squareBondGauge k (squareDualFluxLabels g p) := by
  obtain ⟨f, hf, heq⟩ := h.exists_potential
  refine ⟨fun v => g ^ f v, fun v hv => by simp [hf v hv], ?_⟩
  simp only [squareDualFluxLabels, heq, squareFluxPowerLabels_add_gradient]

/-- Any two same-endpoint open-square dual paths unconditionally differ by a
native vertex gauge supported strictly in `squareInteriorVertices W H` (hence
trivial on the entire outer boundary). Source: SCP10, Lemma 6.14. -/
theorem squareDualPath_exists_interiorFluxGauge
    {a b : SquarePlaquette W H} (p q : SquareDualPath a b) (g : G) :
    ∃ k : SquareLatticeVertex (W + 1) (H + 1) → G,
      (∀ v, v ∉ squareInteriorVertices W H → k v = 1) ∧
      squareDualFluxLabels g q = squareBondGauge k (squareDualFluxLabels g p) :=
  (squareDualPath_homotopy p q).exists_fluxGauge g

end LabelsAndHolonomy

section GeneralMultigraphGauge

variable {Vertex Edge V : Type*} [Fintype Vertex] [Fintype Edge]
variable [DecidableEq Vertex] [DecidableEq Edge] [Fintype V]

omit [DecidableEq Edge] [Fintype V] in
private theorem endpoint_prod_gauge
    (tail head : Edge → Vertex) (L R : Vertex → Matrix V V ℂ)
    (β β' : EndpointConfig (fun _ : Edge => V)) :
    (∏ e : Edge,
      L (head e) (β (e, true)) (β' (e, true)) *
        R (tail e) (β' (e, false)) (β (e, false))) =
      ∏ v : Vertex, ∏ p : IncidentEndpoint tail head v,
        if p.val.2 then
          L v (endpointSiteEquiv tail head (fun _ => V) β v p)
            (endpointSiteEquiv tail head (fun _ => V) β' v p)
        else
          R v (endpointSiteEquiv tail head (fun _ => V) β' v p)
            (endpointSiteEquiv tail head (fun _ => V) β v p) := by
  have h1 : (∏ e : Edge,
      L (head e) (β (e, true)) (β' (e, true)) *
        R (tail e) (β' (e, false)) (β (e, false))) =
      ∏ p : Endpoint Edge,
        if p.2 then L (endpointVertex tail head p) (β p) (β' p)
        else R (endpointVertex tail head p) (β' p) (β p) := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Fintype.prod_bool]
    simp [endpointVertex]
  rw [h1]
  let E : Endpoint Edge ≃ (v : Vertex) × IncidentEndpoint tail head v :=
    { toFun := fun p => ⟨endpointVertex tail head p, ⟨p, rfl⟩⟩
      invFun := fun q => q.2.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl }
  rw [← E.symm.prod_comp, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun p _ => ?_
  have hp : endpointVertex tail head p.val = v := p.property
  simp only [E, Equiv.coe_fn_symm_mk, endpointSiteEquiv, Equiv.coe_fn_mk]
  cases hb : p.val.2 <;> simp [hp]

/-- Vertex-level gauge absorption on any finite directed multigraph
`DependentBondNetwork.network`. Transforming every bond matrix by
`L (head e) * O e * R (tail e)` leaves the full contraction unchanged whenever
each site tensor absorbs the corresponding incoming `L v` and outgoing `R v`
matrices. Source: general directed-multigraph form of SCP10, Lemma 6.14. -/
theorem network_gauge_eq
    (tail head : Edge → Vertex)
    (A : (v : Vertex) → LocalConfig tail head (fun _ => V) v → ℂ)
    (O : Edge → Matrix V V ℂ) (L R : Vertex → Matrix V V ℂ)
    (hA : ∀ (v : Vertex) (η' : LocalConfig tail head (fun _ => V) v),
      (∑ η : LocalConfig tail head (fun _ => V) v,
        (∏ p : IncidentEndpoint tail head v,
          if p.val.2 then L v (η p) (η' p) else R v (η' p) (η p)) * A v η) = A v η') :
    network tail head (fun _ => V) (fun v η (_ : PUnit.{1}) => A v η)
        (fun e => L (head e) * O e * R (tail e)) (fun _ => PUnit.unit.{1}) =
      network tail head (fun _ => V) (fun v η (_ : PUnit.{1}) => A v η)
        O (fun _ => PUnit.unit.{1}) := by
  unfold network bondWeight
  have hmul (e : Edge) (a b : V) :
      (L (head e) * O e * R (tail e)) a b =
        ∑ p : V × V, L (head e) a p.1 * R (tail e) p.2 b * O e p.1 p.2 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2
      ext x
      rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    ring
  have hexp (β : EndpointConfig (fun _ : Edge => V)) :
      (∏ e : Edge, (L (head e) * O e * R (tail e)) (β (e, true)) (β (e, false))) =
        ∑ β' : EndpointConfig (fun _ : Edge => V),
          (∏ e : Edge, L (head e) (β (e, true)) (β' (e, true)) *
            R (tail e) (β' (e, false)) (β (e, false))) *
          ∏ e : Edge, O e (β' (e, true)) (β' (e, false)) := by
    simp_rw [hmul, Fintype.prod_sum, Finset.prod_mul_distrib]
    let eCfg : (Edge → V × V) ≃ EndpointConfig (fun _ : Edge => V) :=
      { toFun := fun f p => if p.2 then (f p.1).1 else (f p.1).2
        invFun := fun β' e => (β' (e, true), β' (e, false))
        left_inv := fun _ => rfl
        right_inv := fun β' => by funext ⟨e, b⟩; cases b <;> rfl }
    rw [← eCfg.sum_comp]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [eCfg]
  simp_rw [hexp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β' _ => ?_
  have hfactor :
      (∑ β : EndpointConfig (fun _ : Edge => V),
        (∏ e : Edge, L (head e) (β (e, true)) (β' (e, true)) *
          R (tail e) (β' (e, false)) (β (e, false))) *
        (∏ e : Edge, O e (β' (e, true)) (β' (e, false))) *
        ∏ v : Vertex, A v (endpointSiteEquiv tail head (fun _ => V) β v)) =
      (∏ e : Edge, O e (β' (e, true)) (β' (e, false))) *
        ∑ β : EndpointConfig (fun _ : Edge => V),
          (∏ e : Edge, L (head e) (β (e, true)) (β' (e, true)) *
            R (tail e) (β' (e, false)) (β (e, false))) *
          ∏ v : Vertex, A v (endpointSiteEquiv tail head (fun _ => V) β v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  rw [hfactor]
  congr 1
  simp_rw [endpoint_prod_gauge tail head L R _ β', ← Finset.prod_mul_distrib]
  rw [← (endpointSiteEquiv tail head (fun _ => V)).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (fun v η =>
    (∏ p : IncidentEndpoint tail head v,
      if p.val.2 then L v (η p) (endpointSiteEquiv tail head (fun _ => V) β' v p)
      else R v (endpointSiteEquiv tail head (fun _ => V) β' v p) (η p)) * A v η)]
  exact Finset.prod_congr rfl fun v _ => hA v _

end GeneralMultigraphGauge

section OpenSquareNetwork

variable {W H : ℕ}

/-- All internal and open-boundary virtual bonds of the open `(W + 1) × (H + 1)`
square lattice. Internal horizontal bonds point right, internal vertical bonds
point down, and perimeter boundary legs connect boundary sites to the exterior
sink `none`. Source: SCP10, bulk open-boundary PEPS geometry, lines 2166–2214. -/
inductive SquareOpenBond (W H : ℕ) : Type
  | horiz (e : SquareHorizBond W H)
  | vert (e : SquareVertBond W H)
  | leftBdy (y : Fin (H + 1))
  | rightBdy (y : Fin (H + 1))
  | topBdy (x : Fin (W + 1))
  | bottomBdy (x : Fin (W + 1))
  deriving DecidableEq

/-- Explicit finiteness of `SquareOpenBond W H`. -/
instance instFintypeSquareOpenBond (W H : ℕ) : Fintype (SquareOpenBond W H) :=
  Fintype.ofEquiv
    (((SquareHorizBond W H ⊕ SquareVertBond W H) ⊕ (Fin (H + 1) ⊕ Fin (H + 1))) ⊕
      (Fin (W + 1) ⊕ Fin (W + 1)))
    { toFun := fun
        | .inl (.inl (.inl e)) => .horiz e
        | .inl (.inl (.inr e)) => .vert e
        | .inl (.inr (.inl y)) => .leftBdy y
        | .inl (.inr (.inr y)) => .rightBdy y
        | .inr (.inl x) => .topBdy x
        | .inr (.inr x) => .bottomBdy x
      invFun := fun
        | .horiz e => .inl (.inl (.inl e))
        | .vert e => .inl (.inl (.inr e))
        | .leftBdy y => .inl (.inr (.inl y))
        | .rightBdy y => .inl (.inr (.inr y))
        | .topBdy x => .inr (.inl x)
        | .bottomBdy x => .inr (.inr x)
      left_inv := fun s => by rcases s with ((e | e) | (y | y)) | (x | x) <;> rfl
      right_inv := fun b => by cases b <;> rfl }

/-- Tail vertex (`none` for incoming boundary legs) of an open-square bond. -/
def squareOpenTail : SquareOpenBond W H → Option (SquareLatticeVertex (W + 1) (H + 1))
  | .horiz e => some (e.1.castSucc, e.2)
  | .vert e => some (e.1, e.2.succ)
  | .leftBdy _ => none
  | .rightBdy y => some (Fin.last W, y)
  | .topBdy _ => none
  | .bottomBdy x => some (x, 0)

/-- Head vertex (`none` for outgoing boundary legs) of an open-square bond. -/
def squareOpenHead : SquareOpenBond W H → Option (SquareLatticeVertex (W + 1) (H + 1))
  | .horiz e => some (e.1.succ, e.2)
  | .vert e => some (e.1, e.2.castSucc)
  | .leftBdy y => some (0, y)
  | .rightBdy _ => none
  | .topBdy x => some (x, Fin.last H)
  | .bottomBdy _ => none

/-- The set of all `(W + 1) × (H + 1)` physical sites inside `Option`. -/
def squareOpenSiteSet (W H : ℕ) : Set (Option (SquareLatticeVertex (W + 1) (H + 1))) :=
  Set.range some

/-- The end at `v` of the bond above it. -/
def squareTopEndpoint (v : SquareLatticeVertex (W + 1) (H + 1)) :
    IncidentEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead (some v) :=
  if h : v.2.val < H then
    ⟨(.vert (v.1, ⟨v.2.val, h⟩), true), by
      rcases v with ⟨x, ⟨y, hy⟩⟩
      simp [endpointVertex, squareOpenHead, Fin.castSucc]⟩
  else
    ⟨(.topBdy v.1, true), by
      rcases v with ⟨x, ⟨y, hy⟩⟩
      dsimp only at h
      have hEq : (Fin.last H : Fin (H + 1)) = ⟨y, hy⟩ := Fin.ext (by simp [Fin.last]; omega)
      simp [endpointVertex, squareOpenHead, hEq]⟩

/-- The end at `v` of the bond to its right. -/
def squareRightEndpoint (v : SquareLatticeVertex (W + 1) (H + 1)) :
    IncidentEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead (some v) :=
  if h : v.1.val < W then
    ⟨(.horiz (⟨v.1.val, h⟩, v.2), false), by
      rcases v with ⟨⟨x, hx⟩, y⟩
      simp [endpointVertex, squareOpenTail, Fin.castSucc]⟩
  else
    ⟨(.rightBdy v.2, false), by
      rcases v with ⟨⟨x, hx⟩, y⟩
      dsimp only at h
      have hEq : (Fin.last W : Fin (W + 1)) = ⟨x, hx⟩ := Fin.ext (by simp [Fin.last]; omega)
      simp [endpointVertex, squareOpenTail, hEq]⟩

/-- The end at `v` of the bond below it. -/
def squareDownEndpoint (v : SquareLatticeVertex (W + 1) (H + 1)) :
    IncidentEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead (some v) :=
  if h : 0 < v.2.val then
    ⟨(.vert (v.1, ⟨v.2.val - 1, by omega⟩), false), by
      rcases v with ⟨x, ⟨y, hy⟩⟩
      dsimp only at h
      have hEq : (⟨y - 1, by omega⟩ : Fin H).succ = ⟨y, hy⟩ := Fin.ext (by simp; omega)
      simp [endpointVertex, squareOpenTail, hEq]⟩
  else
    ⟨(.bottomBdy v.1, false), by
      rcases v with ⟨x, ⟨y, hy⟩⟩
      dsimp only at h
      have hEq : (0 : Fin (H + 1)) = ⟨y, hy⟩ := Fin.ext (by simp; omega)
      simp [endpointVertex, squareOpenTail, hEq]⟩

/-- The end at `v` of the bond to its left. -/
def squareLeftEndpoint (v : SquareLatticeVertex (W + 1) (H + 1)) :
    IncidentEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead (some v) :=
  if h : 0 < v.1.val then
    ⟨(.horiz (⟨v.1.val - 1, by omega⟩, v.2), true), by
      rcases v with ⟨⟨x, hx⟩, y⟩
      dsimp only at h
      have hEq : (⟨x - 1, by omega⟩ : Fin W).succ = ⟨x, hx⟩ := Fin.ext (by simp; omega)
      simp [endpointVertex, squareOpenHead, hEq]⟩
  else
    ⟨(.leftBdy v.2, true), by
      rcases v with ⟨⟨x, hx⟩, y⟩
      dsimp only at h
      have hEq : (0 : Fin (W + 1)) = ⟨x, hx⟩ := Fin.ext (by simp; omega)
      simp [endpointVertex, squareOpenHead, hEq]⟩

/-- Every site of the open `(W + 1) × (H + 1)` square lattice has exactly four
incident virtual endpoints in `(top, right, down, left)` order, matching
`torusLegRep`. -/
def squareIncidentEquiv (v : SquareLatticeVertex (W + 1) (H + 1)) :
    IncidentEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead (some v) ≃
      Fin 4 where
  toFun
    | ⟨(.vert _, true), _⟩ => 0
    | ⟨(.topBdy _, true), _⟩ => 0
    | ⟨(.horiz _, false), _⟩ => 1
    | ⟨(.rightBdy _, false), _⟩ => 1
    | ⟨(.vert _, false), _⟩ => 2
    | ⟨(.bottomBdy _, false), _⟩ => 2
    | ⟨(.horiz _, true), _⟩ => 3
    | ⟨(.leftBdy _, true), _⟩ => 3
    | ⟨(.leftBdy _, false), hp⟩ => absurd hp (by simp [endpointVertex, squareOpenTail])
    | ⟨(.rightBdy _, true), hp⟩ => absurd hp (by simp [endpointVertex, squareOpenHead])
    | ⟨(.topBdy _, false), hp⟩ => absurd hp (by simp [endpointVertex, squareOpenTail])
    | ⟨(.bottomBdy _, true), hp⟩ => absurd hp (by simp [endpointVertex, squareOpenHead])
  invFun
    | 0 => squareTopEndpoint v
    | 1 => squareRightEndpoint v
    | 2 => squareDownEndpoint v
    | 3 => squareLeftEndpoint v
  left_inv p := by
    rcases v with ⟨⟨vx, hvx⟩, ⟨vy, hvy⟩⟩
    rcases p with ⟨⟨e, b⟩, hp⟩
    cases e with
    | horiz e =>
      rcases e with ⟨⟨ex, hex⟩, ⟨ey, hey⟩⟩
      cases b
      · simp only [endpointVertex, Bool.false_eq_true, ↓reduceIte, squareOpenTail,
          Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at hp
        rcases hp with ⟨rfl, rfl⟩
        apply Subtype.ext
        simp [squareRightEndpoint, hex]
      · simp only [endpointVertex, ↓reduceIte, squareOpenHead,
          Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ] at hp
        rcases hp with ⟨rfl, rfl⟩
        apply Subtype.ext
        simp [squareLeftEndpoint]
    | vert e =>
      rcases e with ⟨⟨ex, hex⟩, ⟨ey, hey⟩⟩
      cases b
      · simp only [endpointVertex, Bool.false_eq_true, ↓reduceIte, squareOpenTail,
          Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ] at hp
        rcases hp with ⟨rfl, rfl⟩
        apply Subtype.ext
        simp [squareDownEndpoint]
      · simp only [endpointVertex, ↓reduceIte, squareOpenHead,
          Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at hp
        rcases hp with ⟨rfl, rfl⟩
        apply Subtype.ext
        simp [squareTopEndpoint, hey]
    | leftBdy y =>
      rcases y with ⟨ey, hey⟩
      cases b
      · exact absurd hp (by simp [endpointVertex, squareOpenTail])
      · simp only [endpointVertex, ↓reduceIte, squareOpenHead,
          Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] at hp
        rcases hp with ⟨rfl, rfl⟩
        apply Subtype.ext
        simp [squareLeftEndpoint]
    | rightBdy y =>
      rcases y with ⟨ey, hey⟩
      cases b
      · simp only [endpointVertex, Bool.false_eq_true, ↓reduceIte, squareOpenTail,
          Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at hp
        rcases hp with ⟨rfl, rfl⟩
        apply Subtype.ext
        simp [squareRightEndpoint]
      · exact absurd hp (by simp [endpointVertex, squareOpenHead])
    | topBdy x =>
      rcases x with ⟨ex, hex⟩
      cases b
      · exact absurd hp (by simp [endpointVertex, squareOpenTail])
      · simp only [endpointVertex, ↓reduceIte, squareOpenHead,
          Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_last] at hp
        rcases hp with ⟨rfl, rfl⟩
        apply Subtype.ext
        simp [squareTopEndpoint]
    | bottomBdy x =>
      rcases x with ⟨ex, hex⟩
      cases b
      · simp only [endpointVertex, Bool.false_eq_true, ↓reduceIte, squareOpenTail,
          Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero] at hp
        rcases hp with ⟨rfl, rfl⟩
        apply Subtype.ext
        simp [squareDownEndpoint]
      · exact absurd hp (by simp [endpointVertex, squareOpenHead])
  right_inv i := by
    fin_cases i
    · dsimp only [squareTopEndpoint]; split_ifs <;> rfl
    · dsimp only [squareRightEndpoint]; split_ifs <;> rfl
    · dsimp only [squareDownEndpoint]; split_ifs <;> rfl
    · dsimp only [squareLeftEndpoint]; split_ifs <;> rfl

/-- Four-tuple `(top, right, down, left)` coordinates for local virtual
configurations at any site of the open `(W + 1) × (H + 1)` square lattice. -/
def squareLocalTupleEquiv {V : Type*} (v : SquareLatticeVertex (W + 1) (H + 1)) :
    LocalConfig (squareOpenTail (W := W) (H := H)) squareOpenHead (fun _ => V) (some v) ≃
      V × V × V × V where
  toFun η := (η (squareTopEndpoint v), η (squareRightEndpoint v),
    η (squareDownEndpoint v), η (squareLeftEndpoint v))
  invFun c p := match squareIncidentEquiv v p with
    | 0 => c.1
    | 1 => c.2.1
    | 2 => c.2.2.1
    | 3 => c.2.2.2
  left_inv η := by
    funext p
    obtain ⟨i, rfl⟩ := (squareIncidentEquiv v).symm.surjective p
    dsimp only
    rw [Equiv.apply_symm_apply]
    fin_cases i <;> rfl
  right_inv c := by
    ext <;> dsimp only
    · change (match squareIncidentEquiv v ((squareIncidentEquiv v).symm 0) with
        | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | 3 => c.2.2.2) = c.1
      rw [Equiv.apply_symm_apply]
    · change (match squareIncidentEquiv v ((squareIncidentEquiv v).symm 1) with
        | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | 3 => c.2.2.2) = c.2.1
      rw [Equiv.apply_symm_apply]
    · change (match squareIncidentEquiv v ((squareIncidentEquiv v).symm 2) with
        | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | 3 => c.2.2.2) = c.2.2.1
      rw [Equiv.apply_symm_apply]
    · change (match squareIncidentEquiv v ((squareIncidentEquiv v).symm 3) with
        | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | 3 => c.2.2.2) = c.2.2.2
      rw [Equiv.apply_symm_apply]

variable {G V : Type*} [Group G] [Fintype V] [DecidableEq V]

/-- Bond matrices on the open `(W + 1) × (H + 1)` square lattice induced by
native internal bond labels (identity on perimeter boundary legs). -/
def squareOpenBondMatrices (U : G →* Matrix V V ℂ)
    (p : SquareBondLabels W H G) : SquareOpenBond W H → Matrix V V ℂ
  | .horiz e => U (p.1 e)
  | .vert e => U (p.2 e)
  | .leftBdy _ => 1
  | .rightBdy _ => 1
  | .topBdy _ => 1
  | .bottomBdy _ => 1

/-- Open-boundary coefficient of the `(W + 1) × (H + 1)` square-lattice PEPS
with fixed open perimeter indices `θ`, without any torus embedding.
Source: SCP10, arXiv:1001.3807v3, Lemma 6.14, lines 2166–2214. -/
def squareOpenCoefficient {Phys : SquareLatticeVertex (W + 1) (H + 1) → Type*}
    (A : ∀ v, V → V → V → V → Phys v → ℂ)
    (σ : ∀ v, Phys v)
    (O : SquareOpenBond W H → Matrix V V ℂ)
    (θ : RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead
      (squareOpenSiteSet W H) → V) : ℂ :=
  openCoefficient squareOpenTail squareOpenHead (squareOpenSiteSet W H)
    (fun v η => match h : v.val with
      | some x =>
        let c := squareLocalTupleEquiv x (h ▸ η)
        A x c.1 c.2.1 c.2.2.1 c.2.2.2 (σ x)
      | none => absurd (h ▸ v.property) (by simp [squareOpenSiteSet]))
    O θ

open Classical in
/-- Contraction of the open-boundary `(W + 1) × (H + 1)` square-lattice PEPS
against an arbitrary (possibly correlated) joint boundary tensor `B`.
Source: SCP10, arXiv:1001.3807v3, Lemma 6.14, lines 2166–2214. -/
def squareOpenBoundaryContraction {Phys : SquareLatticeVertex (W + 1) (H + 1) → Type*}
    (A : ∀ v, V → V → V → V → Phys v → ℂ)
    (σ : ∀ v, Phys v)
    (O : SquareOpenBond W H → Matrix V V ℂ)
    (B : (RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead
      (squareOpenSiteSet W H) → V) → ℂ) : ℂ :=
  ∑ θ, B θ * squareOpenCoefficient A σ O θ

private theorem square_local_absorb
    {Phys : Type*} (U : G →* Matrix V V ℂ)
    (v : SquareLatticeVertex (W + 1) (H + 1))
    (a : V → V → V → V → Phys → ℂ) (ha : ∀ g, siteMap a ∘ₗ torusLegRep U g = siteMap a)
    (g : G) (s : Phys)
    (η' : LocalConfig (squareOpenTail (W := W) (H := H)) squareOpenHead (fun _ => V) (some v)) :
    (∑ η : LocalConfig (squareOpenTail (W := W) (H := H)) squareOpenHead (fun _ => V) (some v),
      (∏ p : IncidentEndpoint squareOpenTail squareOpenHead (some v),
        if p.val.2 then U g (η p) (η' p) else U g⁻¹ (η' p) (η p)) *
      (let c := squareLocalTupleEquiv v η
       a c.1 c.2.1 c.2.2.1 c.2.2.2 s)) =
    (let c' := squareLocalTupleEquiv v η'
     a c'.1 c'.2.1 c'.2.2.1 c'.2.2.2 s) := by
  have hvec := congrFun (vecMul_torusLegMatrix_of_comp_eq U a ha g s) (squareLocalTupleEquiv v η')
  rw [Matrix.vecMul, dotProduct] at hvec
  rw [← hvec, ← (squareLocalTupleEquiv v).symm.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Equiv.apply_symm_apply]
  have hprod :
      (∏ p : IncidentEndpoint squareOpenTail squareOpenHead (some v),
        if p.val.2 then U g ((squareLocalTupleEquiv v).symm c p) (η' p)
        else U g⁻¹ (η' p) ((squareLocalTupleEquiv v).symm c p)) =
      torusLegMatrix U g c (squareLocalTupleEquiv v η') := by
    rw [← (squareIncidentEquiv v).symm.prod_comp]
    rw [Fin.prod_univ_four]
    have h0 : ((squareIncidentEquiv v).symm 0).val.2 = true := by
      change (squareTopEndpoint v).val.2 = true
      dsimp only [squareTopEndpoint]; split_ifs <;> rfl
    have h1 : ((squareIncidentEquiv v).symm 1).val.2 = false := by
      change (squareRightEndpoint v).val.2 = false
      dsimp only [squareRightEndpoint]; split_ifs <;> rfl
    have h2 : ((squareIncidentEquiv v).symm 2).val.2 = false := by
      change (squareDownEndpoint v).val.2 = false
      dsimp only [squareDownEndpoint]; split_ifs <;> rfl
    have h3 : ((squareIncidentEquiv v).symm 3).val.2 = true := by
      change (squareLeftEndpoint v).val.2 = true
      dsimp only [squareLeftEndpoint]; split_ifs <;> rfl
    have hc0 : (squareLocalTupleEquiv v).symm c ((squareIncidentEquiv v).symm 0) = c.1 := by
      change (match squareIncidentEquiv v ((squareIncidentEquiv v).symm 0) with
        | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | 3 => c.2.2.2) = c.1
      rw [Equiv.apply_symm_apply]
    have hc1 : (squareLocalTupleEquiv v).symm c ((squareIncidentEquiv v).symm 1) = c.2.1 := by
      change (match squareIncidentEquiv v ((squareIncidentEquiv v).symm 1) with
        | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | 3 => c.2.2.2) = c.2.1
      rw [Equiv.apply_symm_apply]
    have hc2 : (squareLocalTupleEquiv v).symm c ((squareIncidentEquiv v).symm 2) = c.2.2.1 := by
      change (match squareIncidentEquiv v ((squareIncidentEquiv v).symm 2) with
        | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | 3 => c.2.2.2) = c.2.2.1
      rw [Equiv.apply_symm_apply]
    have hc3 : (squareLocalTupleEquiv v).symm c ((squareIncidentEquiv v).symm 3) = c.2.2.2 := by
      change (match squareIncidentEquiv v ((squareIncidentEquiv v).symm 3) with
        | 0 => c.1 | 1 => c.2.1 | 2 => c.2.2.1 | 3 => c.2.2.2) = c.2.2.2
      rw [Equiv.apply_symm_apply]
    rw [h0, h1, h2, h3, hc0, hc1, hc2, hc3]
    simp only [↓reduceIte, Bool.false_eq_true, torusLegMatrix, MonoidHom.coe_mk, OneHom.coe_mk,
      torusLegKernel_apply, squareLocalTupleEquiv, Equiv.coe_fn_mk, squareIncidentEquiv,
      Equiv.coe_fn_symm_mk, mul_assoc]
  rw [hprod, mul_comm]

private theorem square_local_one
    (v : Option (SquareLatticeVertex (W + 1) (H + 1)))
    (f : LocalConfig (squareOpenTail (W := W) (H := H)) squareOpenHead (fun _ => V) v → ℂ)
    (η' : LocalConfig (squareOpenTail (W := W) (H := H)) squareOpenHead (fun _ => V) v) :
    (∑ η : LocalConfig (squareOpenTail (W := W) (H := H)) squareOpenHead (fun _ => V) v,
      (∏ p : IncidentEndpoint squareOpenTail squareOpenHead v,
        if p.val.2 then (1 : Matrix V V ℂ) (η p) (η' p)
        else (1 : Matrix V V ℂ) (η' p) (η p)) * f η) = f η' := by
  rw [Finset.sum_eq_single η']
  · simp
  · intro η _ hne
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    have hz : (∏ q : IncidentEndpoint squareOpenTail squareOpenHead v,
        if q.val.2 then (1 : Matrix V V ℂ) (η q) (η' q)
        else (1 : Matrix V V ℂ) (η' q) (η q)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      cases p.val.2 <;> simp [hp, Ne.symm hp]
    rw [hz, zero_mul]
  · intro h; exact absurd (Finset.mem_univ η') h

/-- **Open-boundary coefficient invariance under dual-path deformation:**
for any two same-endpoint open-square dual paths `p, q : SquareDualPath a b`,
every open-boundary coefficient of the `(W + 1) × (H + 1)` square-lattice PEPS
is identically unchanged. Only strictly interior site tensors need virtual
`G`-invariance; boundary site tensors, physical spaces, the representation `U`,
and the group `G` are arbitrary, and no torus embedding is used.
Source: SCP10, arXiv:1001.3807v3, Lemma 6.14, lines 2166–2214. -/
theorem squareDualPath_openCoefficient_eq
    {Phys : SquareLatticeVertex (W + 1) (H + 1) → Type*}
    {a b : SquarePlaquette W H} (p q : SquareDualPath a b)
    (U : G →* Matrix V V ℂ)
    (A : ∀ v, V → V → V → V → Phys v → ℂ)
    (hA : ∀ v ∈ squareInteriorVertices W H, ∀ g,
      siteMap (A v) ∘ₗ torusLegRep U g = siteMap (A v))
    (σ : ∀ v, Phys v) (g : G)
    (θ : RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead
      (squareOpenSiteSet W H) → V) :
    squareOpenCoefficient A σ (squareOpenBondMatrices U (squareDualFluxLabels g q)) θ =
      squareOpenCoefficient A σ (squareOpenBondMatrices U (squareDualFluxLabels g p)) θ := by
  classical
  by_cases hn : Nonempty V
  · obtain ⟨v₀⟩ := hn
    obtain ⟨k, hk, heq⟩ := squareDualPath_exists_interiorFluxGauge p q g
    let kOpt : Option (SquareLatticeVertex (W + 1) (H + 1)) → G
      | some v => k v
      | none => 1
    let Areg : (v : squareOpenSiteSet W H) →
        LocalConfig (squareOpenTail (W := W) (H := H)) squareOpenHead (fun _ => V) v.val → ℂ :=
      fun v η => match h : v.val with
        | some x =>
          let c := squareLocalTupleEquiv x (h ▸ η)
          A x c.1 c.2.1 c.2.2.1 c.2.2.2 (σ x)
        | none => absurd (h ▸ v.property) (by simp [squareOpenSiteSet])
    change openCoefficient squareOpenTail squareOpenHead (squareOpenSiteSet W H) Areg _ θ =
      openCoefficient squareOpenTail squareOpenHead (squareOpenSiteSet W H) Areg _ θ
    rw [← network_deltaCompletedTensor squareOpenTail squareOpenHead (squareOpenSiteSet W H)
        Areg _ v₀ θ,
      ← network_deltaCompletedTensor squareOpenTail squareOpenHead (squareOpenSiteSet W H)
        Areg _ v₀ θ]
    have hbond :
        internalBondMatrices (squareOpenTail (W := W) (H := H)) squareOpenHead
            (squareOpenSiteSet W H) (squareOpenBondMatrices U (squareDualFluxLabels g q)) =
          fun e => U (kOpt (squareOpenHead e)) *
            internalBondMatrices squareOpenTail squareOpenHead (squareOpenSiteSet W H)
              (squareOpenBondMatrices U (squareDualFluxLabels g p)) e *
            U (kOpt (squareOpenTail e))⁻¹ := by
      funext e
      cases e with
      | horiz e =>
        simp [internalBondMatrices, squareOpenTail, squareOpenHead, squareOpenSiteSet,
          squareOpenBondMatrices, heq, squareBondGauge, kOpt, map_mul]
      | vert e =>
        simp [internalBondMatrices, squareOpenTail, squareOpenHead, squareOpenSiteSet,
          squareOpenBondMatrices, heq, squareBondGauge, kOpt, map_mul]
      | leftBdy y =>
        have hk0 : k (0, y) = 1 := hk (0, y) (by simp [squareInteriorVertices])
        simp [internalBondMatrices, squareOpenTail, squareOpenHead, squareOpenSiteSet, kOpt, hk0]
      | rightBdy y =>
        have hkW : k (Fin.last W, y) = 1 := hk (Fin.last W, y) (by simp [squareInteriorVertices])
        simp [internalBondMatrices, squareOpenTail, squareOpenHead, squareOpenSiteSet, kOpt, hkW]
      | topBdy x =>
        have hkH : k (x, Fin.last H) = 1 := hk (x, Fin.last H) (by simp [squareInteriorVertices])
        simp [internalBondMatrices, squareOpenTail, squareOpenHead, squareOpenSiteSet, kOpt, hkH]
      | bottomBdy x =>
        have hk0 : k (x, 0) = 1 := hk (x, 0) (by simp [squareInteriorVertices])
        simp [internalBondMatrices, squareOpenTail, squareOpenHead, squareOpenSiteSet, kOpt, hk0]
    rw [hbond]
    apply network_gauge_eq squareOpenTail squareOpenHead
      (fun v η => deltaCompletedTensor squareOpenTail squareOpenHead (squareOpenSiteSet W H)
        Areg v₀ θ v η PUnit.unit.{1})
      _ (fun v => U (kOpt v)) (fun v => U (kOpt v)⁻¹)
    intro v η'
    cases v with
    | none =>
      simpa only [kOpt, inv_one, map_one] using square_local_one none _ η'
    | some x =>
      have hxmem : some x ∈ squareOpenSiteSet W H := ⟨x, rfl⟩
      have hdelta : ∀ η, deltaCompletedTensor squareOpenTail squareOpenHead
          (squareOpenSiteSet W H) Areg v₀ θ (some x) η PUnit.unit.{1} =
          (let c := squareLocalTupleEquiv x η; A x c.1 c.2.1 c.2.2.1 c.2.2.2 (σ x)) := by
        intro η
        simp [deltaCompletedTensor, hxmem, Areg]
      simp_rw [hdelta]
      by_cases hx : x ∈ squareInteriorVertices W H
      · exact square_local_absorb U x (A x) (hA x hx) (k x) (σ x) η'
      · simpa only [kOpt, hk x hx, inv_one, map_one] using square_local_one (some x) _ η'
  · let : IsEmpty V := not_nonempty_iff.mp hn
    have he : squareOpenBondMatrices U (squareDualFluxLabels g q) =
        squareOpenBondMatrices U (squareDualFluxLabels g p) := by
      funext e i
      exact isEmptyElim i
    rw [he]

/-- **Open-boundary correlated-boundary contraction invariance:** contracting the
open `(W + 1) × (H + 1)` square-lattice PEPS against any joint boundary tensor `B`
is unconditionally invariant under fixed-endpoint dual-path deformation.
Source: SCP10, arXiv:1001.3807v3, Lemma 6.14, lines 2166–2214. -/
theorem squareDualPath_correlatedBoundary_eq
    {Phys : SquareLatticeVertex (W + 1) (H + 1) → Type*}
    {a b : SquarePlaquette W H} (p q : SquareDualPath a b)
    (U : G →* Matrix V V ℂ)
    (A : ∀ v, V → V → V → V → Phys v → ℂ)
    (hA : ∀ v ∈ squareInteriorVertices W H, ∀ g,
      siteMap (A v) ∘ₗ torusLegRep U g = siteMap (A v))
    (σ : ∀ v, Phys v) (g : G)
    (B : (RegionBoundaryEndpoint (squareOpenTail (W := W) (H := H)) squareOpenHead
      (squareOpenSiteSet W H) → V) → ℂ) :
    squareOpenBoundaryContraction A σ
        (squareOpenBondMatrices U (squareDualFluxLabels g q)) B =
      squareOpenBoundaryContraction A σ
        (squareOpenBondMatrices U (squareDualFluxLabels g p)) B := by
  unfold squareOpenBoundaryContraction
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [squareDualPath_openCoefficient_eq p q U A hA σ g θ]

end OpenSquareNetwork

end TNLean.PEPS
