/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.FundamentalTheorem.Injective.FundamentalTheorem
public import TNLean.PEPS.FundamentalTheorem.Injective.Uniqueness
import TNLean.PEPS.FundamentalTheorem.Injective.EdgeInsertion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# The fundamental theorem of injective projected entangled pair states, with its proof

Every vertex `v` of a finite simple graph carries a tensor `A v` with one virtual index for each
edge at `v` and one physical index. Contracting the virtual indices along the edges gives the
projected entangled pair state (PEPS) of the tensors. The PEPS is injective if every `A v` is
injective as a map from its virtual space to its physical space.

A gauge puts an invertible matrix on every edge. It acts on the tensor at one end of the edge by
this matrix, and on the tensor at the other end by the transpose of its inverse.

* On a connected graph, two injective PEPS have the same state if and only if a gauge takes the
  tensors of the first to those of the second. The bond dimensions are not assumed equal.
* On an arbitrary finite graph the same holds up to one scalar for each vertex, where the scalars
  have product one.
* Two gauges act in the same way on an injective PEPS if and only if they differ by one nonzero
  scalar for each edge, and at each vertex the scalars of its edges, inverted at one of the two ends
  of each edge, have product one.

Reference: Molnár, Garre-Rubio, Pérez-García, Schuch and Cirac, arXiv:1804.04964, Section 3,
the theorem labelled `thm:inj` on injective PEPS: "Two injective PEPS -- defined on a graph that
does not contain double edges and self-loops -- generate the same state if and only if the
generating tensors are related with a local gauge. These gauges are unique up to a multiplicative
constant."
-/

@[expose] public section

open Matrix

namespace PEPSFundamentalTheorem

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D D' : G.edgeSet → ℕ} {d : V → ℕ}

/-- The edges at the vertex `v`. -/
abbrev Star (G : SimpleGraph V) (v : V) : Type _ :=
  {e : G.edgeSet // v ∈ e.val}

/-- The tensors of a PEPS on `G`, with bond dimension `D e` on the edge `e` and physical dimension
`d v` at the vertex `v`: one tensor for each vertex, with a virtual index for each edge at it. -/
abbrev Tensors (G : SimpleGraph V) (D : G.edgeSet → ℕ) (d : V → ℕ) : Type _ :=
  ∀ v, (∀ e : Star G v, Fin (D e.val)) → Fin (d v) → ℂ

/-- The coefficient at `σ` of the state of a PEPS: the sum over one virtual index for each edge of
the product of the tensor entries. -/
def state (A : Tensors G D d) (σ : ∀ v, Fin (d v)) : ℂ :=
  ∑ η : ∀ e, Fin (D e), ∏ v, A v (fun e ↦ η e.val) (σ v)

/-- A PEPS is injective if its bond spaces are not zero and every tensor is injective as a linear
map from the virtual space to the physical space. -/
def IsInjective (A : Tensors G D d) : Prop :=
  (∀ e, 0 < D e) ∧ ∀ v, LinearIndependent ℂ (A v)

/-- A matrix at each end of each edge. -/
abbrev EndMatrices (G : SimpleGraph V) (D' D : G.edgeSet → ℕ) : Type _ :=
  ∀ v, ∀ e : Star G v, Matrix (Fin (D' e.val)) (Fin (D e.val)) ℂ

/-- The matrices `X` are a gauge if on every edge the matrices at its two ends `u` and `w` are
invertible and each is the transpose of the inverse of the other. -/
def IsGauge (X : EndMatrices G D' D) : Prop :=
  ∀ (e : G.edgeSet) (u w : V) (hu : u ∈ e.val) (hw : w ∈ e.val), u ≠ w →
    X u ⟨e, hu⟩ * (X w ⟨e, hw⟩)ᵀ = 1 ∧ (X u ⟨e, hu⟩)ᵀ * X w ⟨e, hw⟩ = 1

/-- The action of the matrices `X` on the virtual indices of the tensors `A`. -/
def act (X : EndMatrices G D' D) (A : Tensors G D d) : Tensors G D' d :=
  fun v η s ↦ ∑ ξ, (∏ e, X v e (η e) (ξ e)) * A v ξ s

/-! ### Comparison with the definitions of the library -/

section Library

open TNLean.PEPS ManyBody

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D D' : G.edgeSet → ℕ} {d : V → ℕ}

/-- The library writes an edge as an ordered pair. -/
private noncomputable def edgeEquiv (G : SimpleGraph V) : Edge G ≃ G.edgeSet :=
  Equiv.ofBijective (fun e ↦ ⟨s(e.val.1, e.val.2), e.property.2⟩) <| by
    constructor
    · rintro ⟨⟨a, b⟩, hab, h⟩ ⟨⟨a', b'⟩, hab', h'⟩ he
      rcases Sym2.eq_iff.1 (congrArg Subtype.val he) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd hab (lt_asymm hab')
    · rintro ⟨e, he⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e
      rcases lt_or_gt_of_ne (G.ne_of_adj he) with h | h
      · exact ⟨⟨(a, b), h, he⟩, rfl⟩
      · exact ⟨⟨(b, a), h, (G.mem_edgeSet.1 he).symm⟩, Subtype.ext Sym2.eq_swap⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem mem_edgeEquiv {v : V} {e : Edge G} :
    v ∈ (edgeEquiv G e).val ↔ e.val.1 = v ∨ e.val.2 = v := by
  change v ∈ s(e.val.1, e.val.2) ↔ _
  rw [Sym2.mem_iff, eq_comm, @eq_comm _ v e.val.2]

private noncomputable def starEquiv (G : SimpleGraph V) (v : V) : IncidentEdge G v ≃ Star G v :=
  (edgeEquiv G).subtypeEquiv fun _ ↦ mem_edgeEquiv.symm

/-- One physical space that contains the physical spaces of all vertices. -/
private noncomputable def phys (d : V → ℕ) (v : V) (s : Fin (d v)) :
    Fin (Fintype.card (Σ v, Fin (d v))) :=
  Fintype.equivFin _ ⟨v, s⟩

omit [LinearOrder V] in
private theorem phys_injective (d : V → ℕ) (v : V) : Function.Injective (phys d v) :=
  (Fintype.equivFin _).injective.comp sigma_mk_injective

private noncomputable def localEquiv (D : G.edgeSet → ℕ) (v : V) :
    (∀ ie : IncidentEdge G v, Fin (D (edgeEquiv G ie.val))) ≃ ∀ e : Star G v, Fin (D e.val) :=
  Equiv.piCongrLeft (fun e : Star G v ↦ Fin (D e.val)) (starEquiv G v)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem localEquiv_apply (v : V)
    (η : ∀ ie : IncidentEdge G v, Fin (D (edgeEquiv G ie.val))) (ie : IncidentEdge G v) :
    localEquiv D v η (starEquiv G v ie) = η ie :=
  Equiv.piCongrLeft_apply_apply (fun e : Star G v ↦ Fin (D e.val)) _ _ _

/-- The tensors `A`, extended by zero to the common physical space. -/
private noncomputable def toLib (A : Tensors G D d) :
    Tensor G (Fintype.card (Σ v, Fin (d v))) where
  bondDim e := D (edgeEquiv G e)
  component v η := Function.extend (phys d v) (A v (localEquiv D v η)) 0

private theorem toLib_component (A : Tensors G D d) (v : V)
    (η : ∀ ie : IncidentEdge G v, Fin (D (edgeEquiv G ie.val))) (s : Fin (d v)) :
    (toLib A).component v η (phys d v s) = A v (localEquiv D v η) s :=
  (phys_injective d v).extend_apply _ _ _

private theorem toLib_component_of_notMem (A : Tensors G D d) (v : V)
    (η : ∀ ie : IncidentEdge G v, Fin (D (edgeEquiv G ie.val)))
    {t : Fin (Fintype.card (Σ v, Fin (d v)))} (ht : ¬ ∃ s, phys d v s = t) :
    (toLib A).component v η t = 0 :=
  Function.extend_apply' _ _ _ ht

private theorem isInjective_toLib {A : Tensors G D d} (hA : IsInjective A) :
    (toLib A).IsInjective where
  bondDim_pos e := hA.1 _
  isVertexInjective v := by
    have h := (hA.2 v).comp _ (localEquiv D v).injective
    refine h.map_injOn (Function.ExtendByZero.linearMap ℂ ℂ (phys d v)) ?_
    refine Function.Injective.injOn fun f g hfg ↦ funext fun s ↦ ?_
    simpa [(phys_injective d v).extend_apply] using congrFun hfg (phys d v s)

private theorem stateCoeff_toLib (A : Tensors G D d) (σ : ∀ v, Fin (d v)) :
    stateCoeff (toLib A) (fun v ↦ phys d v (σ v)) = state A σ := by
  refine Fintype.sum_equiv (Equiv.piCongrLeft (fun e ↦ Fin (D e)) (edgeEquiv G)) _ _ fun η ↦ ?_
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [toLib_component]
  congr 1
  funext e
  obtain ⟨ie, rfl⟩ := (starEquiv G v).surjective e
  rw [localEquiv_apply]
  exact (Equiv.piCongrLeft_apply_apply (fun e ↦ Fin (D e)) (edgeEquiv G) η ie.val).symm

private theorem stateCoeff_toLib_of_notMem (A : Tensors G D d)
    {τ : V → Fin (Fintype.card (Σ v, Fin (d v)))} {v : V} (hv : ¬ ∃ s, phys d v s = τ v) :
    stateCoeff (toLib A) τ = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ Finset.prod_eq_zero (Finset.mem_univ v)
    (toLib_component_of_notMem A v _ hv)

private theorem sameState_toLib {A : Tensors G D d} {B : Tensors G D' d} :
    SameState (toLib A) (toLib B) ↔ state A = state B := by
  refine ⟨fun h ↦ funext fun σ ↦ ?_, fun h τ ↦ ?_⟩
  · rw [← stateCoeff_toLib, ← stateCoeff_toLib, h]
  · by_cases hτ : ∀ v, ∃ s, phys d v s = τ v
    · choose σ hσ using hτ
      obtain rfl : (fun v ↦ phys d v (σ v)) = τ := funext hσ
      rw [stateCoeff_toLib, stateCoeff_toLib, h]
    · obtain ⟨v, hv⟩ := not_forall.1 hτ
      rw [stateCoeff_toLib_of_notMem A hv, stateCoeff_toLib_of_notMem B hv]

/-- The state of an injective PEPS is not zero. -/
private theorem state_ne_zero {A : Tensors G D d} (hA : IsInjective A) : state A ≠ 0 := by
  obtain ⟨τ, hτ⟩ := exists_stateCoeff_ne_zero _ (isInjective_toLib hA)
  have h : ∀ v, ∃ s, phys d v s = τ v := by
    by_contra h
    obtain ⟨v, hv⟩ := not_forall.1 h
    exact hτ (stateCoeff_toLib_of_notMem A hv)
  choose σ hσ using h
  obtain rfl : (fun v ↦ phys d v (σ v)) = τ := funext hσ
  rw [stateCoeff_toLib] at hτ
  exact fun h ↦ hτ (congrFun h σ)

private theorem state_smul (c : V → ℂ) (A : Tensors G D d) (σ : ∀ v, Fin (d v)) :
    state (fun v ↦ c v • A v) σ = (∏ v, c v) * state A σ := by
  simp only [state, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.mul_sum]

/-! ### Gauges -/

/-- The matrices of the library at the two ends of an edge. -/
private noncomputable def ofLib (A : Tensors G D d)
    (Z : ∀ e : Edge G, GL (Fin ((toLib A).bondDim e)) ℂ) : EndMatrices G D D := fun v ↦
  Equiv.piCongrLeft (fun e : Star G v ↦ Matrix (Fin (D e.val)) (Fin (D e.val)) ℂ) (starEquiv G v)
    fun ie ↦ edgeGaugeAt (toLib A) Z v ie

private theorem ofLib_apply (A : Tensors G D d)
    (Z : ∀ e : Edge G, GL (Fin ((toLib A).bondDim e)) ℂ) (v : V) (ie : IncidentEdge G v) :
    ofLib A Z v (starEquiv G v ie) = edgeGaugeAt (toLib A) Z v ie :=
  Equiv.piCongrLeft_apply_apply
    (fun e : Star G v ↦ Matrix (Fin (D e.val)) (Fin (D e.val)) ℂ) _ _ _

private theorem isGauge_ofLib (A : Tensors G D d)
    (Z : ∀ e : Edge G, GL (Fin ((toLib A).bondDim e)) ℂ) : IsGauge (ofLib A Z) := by
  intro e u w hu hw huw
  obtain ⟨e, rfl⟩ := (edgeEquiv G).surjective e
  have hu' := mem_edgeEquiv.1 hu
  have hw' := mem_edgeEquiv.1 hw
  have h1 : ofLib A Z u ⟨edgeEquiv G e, hu⟩ = edgeGaugeAt (toLib A) Z u ⟨e, hu'⟩ :=
    ofLib_apply A Z u ⟨e, hu'⟩
  have h2 : ofLib A Z w ⟨edgeEquiv G e, hw⟩ = edgeGaugeAt (toLib A) Z w ⟨e, hw'⟩ :=
    ofLib_apply A Z w ⟨e, hw'⟩
  have h3 := (Z e).mul_inv
  have h4 := (Z e).inv_mul
  rw [h1, h2]
  unfold edgeGaugeAt
  rcases hu' with rfl | rfl <;> rcases hw' with rfl | rfl
  · exact absurd rfl huw
  · simp only [ite_true, ite_eq_right huw]
    exact ⟨h3, (transpose_mul _ _).symm.trans ((congrArg _ h4).trans transpose_one)⟩
  · simp only [ite_true, ite_eq_right huw.symm]
    exact ⟨(transpose_mul _ _).symm.trans ((congrArg _ h3).trans transpose_one), h4⟩
  · exact absurd rfl huw

private noncomputable def toGL {X : EndMatrices G D D} (hX : IsGauge X) (e : Edge G) :
    GL (Fin (D (edgeEquiv G e))) ℂ where
  val := X e.val.1 ⟨edgeEquiv G e, mem_edgeEquiv.2 (Or.inl rfl)⟩
  inv := (X e.val.2 ⟨edgeEquiv G e, mem_edgeEquiv.2 (Or.inr rfl)⟩)ᵀ
  val_inv := (hX _ _ _ _ _ e.property.1.ne).1
  inv_val := by
    rw [← transpose_transpose (X e.val.1 _), ← transpose_mul, (hX _ _ _ _ _ e.property.1.ne).2,
      transpose_one]

private theorem edgeGaugeAt_toGL (A : Tensors G D d) {X : EndMatrices G D D} (hX : IsGauge X)
    (v : V) (ie : IncidentEdge G v) :
    edgeGaugeAt (toLib A) (toGL hX) v ie = X v (starEquiv G v ie) := by
  obtain ⟨e, he⟩ := ie
  unfold edgeGaugeAt
  by_cases h : e.val.1 = v
  · subst h
    rw [ite_eq_left rfl]
    rfl
  · obtain rfl := he.resolve_left h
    rw [ite_eq_right h]
    exact transpose_transpose _

private theorem gaugeVertex_toLib (A : Tensors G D d)
    (Z : ∀ e : Edge G, GL (Fin ((toLib A).bondDim e)) ℂ) (X : EndMatrices G D D)
    (hXZ : ∀ v ie, edgeGaugeAt (toLib A) Z v ie = X v (starEquiv G v ie)) (v : V)
    (η : ∀ ie : IncidentEdge G v, Fin (D (edgeEquiv G ie.val)))
    (t : Fin (Fintype.card (Σ v, Fin (d v)))) :
    gaugeVertex (toLib A) Z v η t = (toLib (act X A)).component v η t := by
  by_cases ht : ∃ s, phys d v s = t
  · obtain ⟨s, rfl⟩ := ht
    rw [toLib_component]
    refine Fintype.sum_equiv (localEquiv D v) _ _ fun ξ ↦ ?_
    rw [toLib_component]
    congr 1
    refine Fintype.prod_equiv (starEquiv G v) _ _ fun ie ↦ ?_
    rw [hXZ, localEquiv_apply, localEquiv_apply]
  · rw [toLib_component_of_notMem _ _ _ ht]
    exact Finset.sum_eq_zero fun ξ _ ↦
      (congrArg _ (toLib_component_of_notMem A v ξ ht)).trans (mul_zero _)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem eq_of_isGauge {X : EndMatrices G D' D} (hX : IsGauge X) : D' = D := by
  funext e
  obtain ⟨e, rfl⟩ := (edgeEquiv G).surjective e
  obtain ⟨h1, h2⟩ := hX (edgeEquiv G e) e.val.1 e.val.2 (mem_edgeEquiv.2 (Or.inl rfl))
    (mem_edgeEquiv.2 (Or.inr rfl)) e.property.1.ne
  have h3 := congrArg transpose h2
  rw [transpose_mul, transpose_transpose, transpose_one] at h3
  simpa using Matrix.square_of_invertible _ _ h1 h3

private theorem eq_of_state_eq {A : Tensors G D d} {B : Tensors G D' d} (hA : IsInjective A)
    (hB : IsInjective B) (h : state A = state B) : D = D' := by
  have h1 := bondDim_eq_of_isInjective_sameState _ _ (isInjective_toLib hA) (isInjective_toLib hB)
    (sameState_toLib.2 h)
  funext e
  obtain ⟨e, rfl⟩ := (edgeEquiv G).surjective e
  exact congrFun h1 e

/-- The gauge action does not change the state. -/
private theorem state_act {X : EndMatrices G D' D} (hX : IsGauge X) (A : Tensors G D d) :
    state (act X A) = state A := by
  obtain rfl := eq_of_isGauge hX
  have h : GaugeEquiv (toLib A) (toLib (act X A)) := ⟨rfl, toGL hX, fun v η t ↦ ?_⟩
  · exact (sameState_toLib.1 h.sameState).symm
  exact (gaugeVertex_toLib A _ X (edgeGaugeAt_toGL A hX) v η t).symm

private theorem ext_of_toLib {A B : Tensors G D d} (v : V) (c : ℂ)
    (h : ∀ η t, (toLib B).component v η t = c * (toLib A).component v η t) : B v = c • A v := by
  funext ζ s
  obtain ⟨η, rfl⟩ := (localEquiv D v).surjective ζ
  have := h η (phys d v s)
  rwa [toLib_component, toLib_component] at this

private theorem exists_gauge (hG : G.Connected) {A : Tensors G D d} {B : Tensors G D' d}
    (hA : IsInjective A) (hB : IsInjective B) (h : state A = state B) :
    ∃ X : EndMatrices G D' D, IsGauge X ∧ B = act X A := by
  obtain rfl := eq_of_state_eq hA hB h
  obtain ⟨_, Z, hZ⟩ := fundamentalTheorem_PEPS _ _ (isInjective_toLib hA) (isInjective_toLib hB)
    (sameState_toLib.2 h) hG
  refine ⟨ofLib A Z, isGauge_ofLib A Z, funext fun v ↦ ?_⟩
  rw [← one_smul ℂ (act _ A v)]
  refine ext_of_toLib v 1 fun η t ↦ ?_
  rw [one_mul]
  exact (hZ v η t).trans
    (gaugeVertex_toLib A Z _ (fun v ie ↦ (ofLib_apply A Z v ie).symm) v η t)

/-- At a vertex without edges, equal nonzero states have proportional tensors. -/
private theorem exists_smul_of_isEmpty {A B : Tensors G D d} (hAB : state A = state B)
    (hne : state A ≠ 0) (v : V) [IsEmpty (Star G v)] : ∃ c : ℂ, B v = c • A v := by
  let R (C : Tensors G D d) (σ : ∀ v, Fin (d v)) : ℂ :=
    ∑ η : ∀ e, Fin (D e), ∏ w ∈ Finset.univ.erase v, C w (fun e ↦ η e.val) (σ w)
  have key (C : Tensors G D d) (σ : ∀ v, Fin (d v)) (η₀ : ∀ e : Star G v, Fin (D e.val))
      (s : Fin (d v)) : state C (Function.update σ v s) = C v η₀ s * R C σ := by
    rw [state, Finset.mul_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self,
      Subsingleton.elim (fun e : Star G v ↦ η e.val) η₀]
    congr 1
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  obtain ⟨σ, hσ⟩ := Function.ne_iff.1 hne
  let η₀ : ∀ e : Star G v, Fin (D e.val) := fun e ↦ isEmptyElim e
  have hB : state B σ ≠ 0 := hAB ▸ hσ
  rw [← Function.update_eq_self v σ, key B σ η₀] at hB
  have hr := right_ne_zero_of_mul hB
  refine ⟨R A σ / R B σ, funext fun η ↦ funext fun s ↦ ?_⟩
  rw [Subsingleton.elim η η₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
    eq_div_iff hr, ← key B σ η₀, ← hAB, key A σ η₀, mul_comm]

private theorem exists_gauge_smul {A : Tensors G D d} {B : Tensors G D' d}
    (hA : IsInjective A) (hB : IsInjective B) (h : state A = state B) :
    ∃ (X : EndMatrices G D' D) (c : V → ℂ),
      IsGauge X ∧ ∏ v, c v = 1 ∧ ∀ v, B v = c v • act X A v := by
  obtain rfl := eq_of_state_eq hA hB h
  have hA' := isInjective_toLib hA
  have hB' := isInjective_toLib hB
  obtain ⟨Z, hZ⟩ := post_absorption_edge_insertion_equality _ _ hB'.isVertexInjective
    hA'.isVertexInjective (sameState_toLib.2 h.symm) rfl hB'.bondDim_pos
  have hX := isGauge_ofLib A Z
  have hs : state (act (ofLib A Z) A) = state B := (state_act hX A).trans h
  have hne := state_ne_zero hB
  have hc (v : V) : ∃ c : ℂ, B v = c • act (ofLib A Z) A v := by
    cases isEmpty_or_nonempty (Star G v) with
    | inl hv => exact exists_smul_of_isEmpty hs (hs ▸ hne) v
    | inr hv =>
      have : Nonempty (IncidentEdge G v) := (starEquiv G v).nonempty
      obtain ⟨c, -, hc⟩ := perVertexScalar _ _ hB'.isVertexInjective hA'.isVertexInjective
        hB'.bondDim_pos Z hZ v
      refine ⟨c, ext_of_toLib v c fun η t ↦ ?_⟩
      exact (hc η t).trans (congrArg _
        (gaugeVertex_toLib A Z _ (fun v ie ↦ (ofLib_apply A Z v ie).symm) v η t))
  choose c hc using hc
  refine ⟨ofLib A Z, c, hX, ?_, hc⟩
  obtain ⟨σ, hσ⟩ := Function.ne_iff.1 hne
  have h2 := state_smul c (act (ofLib A Z) A) σ
  rw [← funext hc, hs] at h2
  exact mul_right_cancel₀ hσ (by rw [← h2, one_mul])

private theorem exists_smul_of_act_eq {A : Tensors G D d} (hA : IsInjective A)
    {X Y : EndMatrices G D' D} (hX : IsGauge X) (hY : IsGauge Y) (h : act X A = act Y A) :
    ∃ c : ∀ v, Star G v → ℂ, (∀ v e, X v e = c v e • Y v e) ∧ ∀ v, ∏ e, c v e = 1 := by
  obtain rfl := eq_of_isGauge hX
  obtain ⟨c, hc, hXY⟩ := gauge_unique_mod_edge_scalars _ (toLib (act X A)) (isInjective_toLib hA)
    rfl (toGL hX) (toGL hY)
    (fun v η t ↦ (gaugeVertex_toLib A _ X (edgeGaugeAt_toGL A hX) v η t).symm)
    (fun v η t ↦ by
      rw [h]
      exact (gaugeVertex_toLib A _ Y (edgeGaugeAt_toGL A hY) v η t).symm)
  refine ⟨fun v e ↦ edgeScalarAt c v ((starEquiv G v).symm e), fun v e ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨ie, rfl⟩ := (starEquiv G v).surjective e
    rw [← edgeGaugeAt_toGL A hX, ← edgeGaugeAt_toGL A hY]
    simp only [Equiv.symm_apply_apply]
    exact hXY v ie
  · rw [← hc v]
    exact Equiv.prod_comp (starEquiv G v).symm (edgeScalarAt c v)

end Library

/-- An order on the vertices that gives the decidable equality at hand. -/
private theorem exists_linearOrder (V : Type*) [Finite V] [inst : DecidableEq V] :
    ∃ o : LinearOrder V, o.toDecidableEq = inst :=
  have := Fintype.ofFinite V
  ⟨LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective, Subsingleton.elim _ _⟩


/-! ### The theorems -/

/-- **Fundamental theorem of injective PEPS.** On a connected graph, two injective PEPS have the
same state if and only if a gauge takes the tensors of the first to those of the second.

Source: arXiv:1804.04964, Section 3, theorem `thm:inj`, first sentence. The source does not state
that the graph is connected; on two vertices without an edge the claim is false. -/
theorem state_eq_iff_exists_gauge (hG : G.Connected) {A : Tensors G D d} {B : Tensors G D' d}
    (hA : IsInjective A) (hB : IsInjective B) :
    state A = state B ↔ ∃ X : EndMatrices G D' D, IsGauge X ∧ B = act X A := by
  obtain ⟨o, rfl⟩ := exists_linearOrder V
  refine ⟨exists_gauge hG hA hB, ?_⟩
  rintro ⟨X, hX, rfl⟩
  exact (state_act hX A).symm

/-- **Fundamental theorem of injective PEPS on an arbitrary graph.** Two injective PEPS have the
same state if and only if a gauge takes the tensors of the first to those of the second up to one
scalar for each vertex, and the scalars have product one.

Source: arXiv:1804.04964, Section 3, theorem `thm:inj`, first sentence, with the constants `λ_i` of
the paragraph before it, which on a connected graph can be absorbed into the gauge. -/
theorem state_eq_iff_exists_gauge_smul {A : Tensors G D d} {B : Tensors G D' d}
    (hA : IsInjective A) (hB : IsInjective B) :
    state A = state B ↔ ∃ (X : EndMatrices G D' D) (c : V → ℂ),
      IsGauge X ∧ ∏ v, c v = 1 ∧ ∀ v, B v = c v • act X A v := by
  obtain ⟨o, rfl⟩ := exists_linearOrder V
  refine ⟨exists_gauge_smul hA hB, ?_⟩
  rintro ⟨X, c, hX, hc, hB'⟩
  funext σ
  rw [funext hB', state_smul, hc, one_mul, state_act hX]

/-- **Uniqueness of the gauge.** Two gauges act in the same way on an injective PEPS if and only if
they differ by scalars `c v e` which are inverse to each other at the two ends of each edge and
have product one at each vertex.

Source: arXiv:1804.04964, Section 3, theorem `thm:inj`, second sentence. The constants in "unique up
to a multiplicative constant" are one for each edge, and the condition at the vertices is
needed. -/
theorem act_eq_act_iff {A : Tensors G D d} (hA : IsInjective A) {X Y : EndMatrices G D' D}
    (hX : IsGauge X) (hY : IsGauge Y) :
    act X A = act Y A ↔ ∃ c : ∀ v, Star G v → ℂ,
      (∀ v e, X v e = c v e • Y v e) ∧ (∀ v, ∏ e, c v e = 1) ∧
        ∀ (e : G.edgeSet) (u w : V) (hu : u ∈ e.val) (hw : w ∈ e.val), u ≠ w →
          c u ⟨e, hu⟩ * c w ⟨e, hw⟩ = 1 := by
  obtain ⟨o, rfl⟩ := exists_linearOrder V
  constructor
  · intro h
    obtain ⟨c, hc, h1⟩ := exists_smul_of_act_eq hA hX hY h
    refine ⟨c, hc, h1, fun e u w hu hw huw ↦ ?_⟩
    have h2 := (hX e u w hu hw huw).2
    rw [hc, hc, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      (hY e u w hu hw huw).2] at h2
    simpa using congrFun (congrFun h2 ⟨0, hA.1 e⟩) ⟨0, hA.1 e⟩
  · rintro ⟨c, hc, h1, -⟩
    funext v η s
    simp only [act, hc, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, h1, one_mul]

end PEPSFundamentalTheorem
