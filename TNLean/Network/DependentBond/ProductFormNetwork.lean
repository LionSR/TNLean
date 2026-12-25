/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.Product.ProductForm
public import TNLean.Network.DependentBond.DependentDiagonalContraction
public import TNLean.Network.DependentBond.DependentNetworkColumn
public import QICLean.Analysis.ClusterExpansion.Percolation
public import QICLean.ManyBody.Dynamics.Interaction
import QICLean.ManyBody.Hamiltonian.ClusterExpansion.IndexCount

/-!
# Native edge-dependent operator network from a matrix product form

Any operator `ρ` in Hastings' matrix product form
`ρ = ∑_α (∏_i F_i(α)) • ⊗_j ρ_j(α_j)`, where each local coefficient `F_i` reads only
the indices `α_j` with `near i j`, is the exact contraction of a native edge-dependent
operator tensor network (`operatorNetworkMatrix`) on the directed loopless graph whose
edges `(i, j)` have `i ≠ j` and `near i j`, directed from the broadcast site `j` (tail)
to the reading site `i` (head).

On each directed edge `e = (i, j)` the virtual bond alphabet is `P.Index j`, so
the bond dimension is `Fintype.card (P.Index (nearTail e))` with identity bond matrices.
Every site with outgoing edges acts as a copy tensor broadcasting its index along all
outgoing edges and multiplying its local coefficient and single-site operator; every site
with no outgoing edges sums internally over its own index.

Specializing to QICLean's truncated cluster expansion (`ManyBody.ClusterExpansion`) yields
native operator networks on the `l`-th metric power graph (`dist (nearHead e) (nearTail e) ≤ l`)
for both the single truncated factor and its even powers, with explicit local ball-count
and polynomial-growth bond bounds.

Source context: M. B. Hastings, *Solving gapped Hamiltonians locally*, Phys. Rev. B 73
(2006) 085115, arXiv:cond-mat/0508554v3, Section IV, eqs. `mpf` and `mplt`
(`proj3new.tex`, lines 1024–1347). The source gives the product form and index counts;
the native operator-network conversion here goes beyond the printed statement.

## Main definitions and results

* `TNLean.Network.NearEdge`, `TNLean.Network.nearTail`, `TNLean.Network.nearHead` — the
  loopless directed locality multigraph carrying indices from `j` to each `i ≠ j` with
  `near i j`.
* `TNLean.Network.productFormTensor` and `TNLean.Network.operatorNetworkMatrix_productForm` —
  explicit local tensors whose `operatorNetworkMatrix` contraction with identity bonds equals `ρ`.
* `TNLean.Network.HasOperatorNetwork` — an operator is contracted by a network on the directed
  `l`-range graph with prescribed bond bounds.
* `TNLean.Network.exists_operatorNetworkMatrix_of_productForm`,
  `TNLean.Network.exists_operatorNetworkMatrix_truncatedExp_pow`, and
  `TNLean.Network.exists_operatorNetworkMatrix_truncatedExp_pow_of_polynomial_growth` —
  packaged network conversion and specializations to the truncated thermal operator.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ComplexOrder

universe u

namespace TNLean.Network

open TNLean.Network.DependentBondNetwork

section NearGraph

variable {V : Type*}

/-- Directed loopless edges carrying a site index from `p.2` (tail) to a distinct site
`p.1` (head) whose local coefficient depends on `p.2` (`near p.1 p.2`). -/
abbrev NearEdge (near : V → V → Prop) := {p : V × V // p.1 ≠ p.2 ∧ near p.1 p.2}

/-- Tail (broadcasting source site `j`) of a locality edge `(i, j)`. -/
def nearTail {near : V → V → Prop} (e : NearEdge near) : V := e.val.2

/-- Head (reading target site `i`) of a locality edge `(i, j)`. -/
def nearHead {near : V → V → Prop} (e : NearEdge near) : V := e.val.1

theorem nearHead_ne_nearTail {near : V → V → Prop} (e : NearEdge near) :
    nearHead e ≠ nearTail e := e.property.1

theorem near_nearHead_nearTail {near : V → V → Prop} (e : NearEdge near) :
    near (nearHead e) (nearTail e) := e.property.2

end NearGraph

section ProductFormConversion

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {X : V → Type u}
variable {near : V → V → Prop} {ρ : Matrix (ManyBody.Config X) (ManyBody.Config X) ℂ}

/-- Reconstruct a global index assignment agreeing with `a` at site `v` and with the incoming
head legs of the local virtual configuration `η` at every distinct site `j` with `near v j`.
Sites outside `{v} ∪ {j | near v j}` are filled arbitrarily via `hne`, and do not affect
`P.coeff v` by `P.coeff_local v`. -/
def localIndexAssign (P : ManyBody.ProductForm X near ρ)
    (hne : ∀ j, Nonempty (P.Index j)) (v : V)
    (η : LocalConfig nearTail nearHead (fun e : NearEdge near ↦ P.Index (nearTail e)) v)
    (a : P.Index v) (j : V) : P.Index j :=
  open Classical in
  if h : j = v then h ▸ a
  else if h' : near v j then
    η ⟨(⟨(v, j), ⟨Ne.symm h, h'⟩⟩, true), rfl⟩
  else
    Classical.choice (hne j)

private theorem localIndexAssign_eq_of_near (P : ManyBody.ProductForm X near ρ)
    (hne : ∀ j, Nonempty (P.Index j)) (v : V)
    (η : LocalConfig nearTail nearHead (fun e : NearEdge near ↦ P.Index (nearTail e)) v)
    (a : P.Index v) (α : ∀ j, P.Index j)
    (hself : a = α v)
    (hin : ∀ (j : V) (h : j ≠ v) (h' : near v j),
      η ⟨(⟨(v, j), ⟨Ne.symm h, h'⟩⟩, true), rfl⟩ = α j) :
    P.coeff v (localIndexAssign P hne v η a) = P.coeff v α := by
  classical
  apply P.coeff_local v
  intro j hj
  unfold localIndexAssign
  by_cases h : j = v
  · subst h
    simpa only [↓reduceDIte] using hself
  · simp only [h, ↓reduceDIte, hj]
    exact hin j h hj

open Classical in
/-- Local operator tensor at vertex `v` realizing a matrix product form `P` as an
edge-dependent operator network on `NearEdge near` with bond alphabet `P.Index (nearTail e)`.
Sites with at least one outgoing locality edge enforce equality across all outgoing legs
(copying `α v` to every reading site); sites with no outgoing locality edges sum internally
over `P.Index v`. -/
def productFormTensor (P : ManyBody.ProductForm X near ρ) (v : V)
    (η : LocalConfig nearTail nearHead (fun e : NearEdge near ↦ P.Index (nearTail e)) v)
    (s : X v × X v) : ℂ :=
  if hne : ∀ j, Nonempty (P.Index j) then
    if hout : ∃ e : NearEdge near, nearTail e = v then
      let e₀ := hout.choose
      let he₀ : nearTail e₀ = v := hout.choose_spec
      let a : P.Index v := he₀ ▸ η ⟨(e₀, false), he₀⟩
      @ite ℂ (∀ (e : NearEdge near) (he : nearTail e = v),
          (he ▸ η ⟨(e, false), he⟩ : P.Index v) = a)
        (Classical.propDecidable _)
        (P.coeff v (localIndexAssign P hne v η a) * P.siteOp v a s.1 s.2)
        0
    else
      ∑ a : P.Index v, P.coeff v (localIndexAssign P hne v η a) * P.siteOp v a s.1 s.2
  else 0

private theorem productFormTensor_eq_of_consistent (P : ManyBody.ProductForm X near ρ)
    (hne : ∀ j, Nonempty (P.Index j)) (v : V) (hv : ∃ e : NearEdge near, nearTail e = v)
    (η : LocalConfig nearTail nearHead (fun e : NearEdge near ↦ P.Index (nearTail e)) v)
    (a : P.Index v) (s : X v × X v)
    (hcons : ∀ (e : NearEdge near) (he : nearTail e = v),
      (he ▸ η ⟨(e, false), he⟩ : P.Index v) = a) :
    productFormTensor P v η s =
      P.coeff v (localIndexAssign P hne v η a) * P.siteOp v a s.1 s.2 := by
  unfold productFormTensor
  rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_left_of_eq_true (eq_true hv)]
  dsimp only
  split_ifs with h
  · rw [hcons _ _]
  · exact (h fun e he ↦ (hcons e he).trans (hcons _ _).symm).elim

/-- **Exact network contraction of a matrix product form.**
Contracting `productFormTensor P` on the directed locality graph `NearEdge near` with virtual
alphabet `P.Index (nearTail e)` and identity bond matrices recovers the operator `ρ` entrywise.

Source context: Hastings, arXiv:cond-mat/0508554v3, Section IV, eq. `mpf`
(`proj3new.tex`, lines 1024–1046); the conversion to `operatorNetworkMatrix` extends the
printed product-form statement. -/
theorem operatorNetworkMatrix_productForm (P : ManyBody.ProductForm X near ρ) :
    open Classical in
    operatorNetworkMatrix nearTail nearHead (fun e : NearEdge near ↦ P.Index (nearTail e))
      (productFormTensor P) (fun _ ↦ 1) = ρ := by
  classical
  ext τ σ
  by_cases hne : ∀ j, Nonempty (P.Index j)
  · let hasOut : V → Prop := fun v ↦ ∃ e : NearEdge near, nearTail e = v
    let broadcast :
        ((v : {v // hasOut v}) → P.Index v.val) → ((e : NearEdge near) → P.Index (nearTail e)) :=
      fun α₀ e ↦ α₀ ⟨nearTail e, ⟨e, rfl⟩⟩
    have hbroadcast_inj : Function.Injective broadcast := by
      intro α₀ α₁ h
      funext ⟨v, ⟨e, he⟩⟩
      have heval := congrFun h e
      dsimp only [broadcast] at heval
      cases he
      exact heval
    let term (γ : (e : NearEdge near) → P.Index (nearTail e)) : ℂ :=
      ∏ v : V, productFormTensor P v
        (endpointSiteEquiv nearTail nearHead (fun e : NearEdge near ↦ P.Index (nearTail e))
          (diagonalEndpointConfig (fun e : NearEdge near ↦ P.Index (nearTail e)) γ) v) (τ v, σ v)
    have hvanish (γ : (e : NearEdge near) → P.Index (nearTail e)) (hγ : γ ∉ Set.range broadcast) :
        term γ = 0 := by
      have hbad : ∃ (v : V) (hout : hasOut v) (e : NearEdge near) (he : nearTail e = v),
          (he ▸ γ e : P.Index v) ≠ (hout.choose_spec ▸ γ hout.choose : P.Index v) := by
        by_contra hall
        push Not at hall
        apply hγ
        refine ⟨fun v ↦ v.property.choose_spec ▸ γ v.property.choose, ?_⟩
        funext e
        simpa only [broadcast] using (hall (nearTail e) ⟨e, rfl⟩ e rfl).symm
      obtain ⟨v, hout, e, he, hdiff⟩ := hbad
      refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
      have hout' : ∃ e : NearEdge near, nearTail e = v := hout
      unfold productFormTensor
      rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_left_of_eq_true (eq_true hout')]
      simp only [endpointSiteEquiv_apply, diagonalEndpointConfig]
      exact ite_eq_right fun hall ↦ (hdiff (hall e he)).elim
    have hstart : operatorNetworkMatrix nearTail nearHead
        (fun e : NearEdge near ↦ P.Index (nearTail e)) (productFormTensor P) (fun _ ↦ 1) τ σ =
        ∑ γ : (e : NearEdge near) → P.Index (nearTail e), term γ := by
      unfold operatorNetworkMatrix network bondWeight
      exact DependentBondNetwork.sum_identityWeight_mul
        (fun e : NearEdge near ↦ P.Index (nearTail e)) _
    rw [hstart]
    have hsub : ∑ γ : (e : NearEdge near) → P.Index (nearTail e), term γ =
        ∑ γ ∈ Finset.univ.image broadcast, term γ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) ?_
      intro γ _ hnotmem
      apply hvanish γ
      rintro ⟨α₀, rfl⟩
      exact hnotmem (Finset.mem_image_of_mem broadcast (Finset.mem_univ α₀))
    rw [hsub, Finset.sum_image (fun a _ b _ h ↦ hbroadcast_inj h)]
    have heval_broadcast (α₀ : (v : {v // hasOut v}) → P.Index v.val) :
        term (broadcast α₀) =
          ∑ α₁ : (v : {v // ¬ hasOut v}) → P.Index v.val,
            let α : ∀ v, P.Index v := (Equiv.piEquivPiSubtypeProd hasOut P.Index).symm (α₀, α₁)
            ∏ v : V, P.coeff v α * P.siteOp v (α v) (τ v) (σ v) := by
      have hcast (v : V) (e : NearEdge near) (he : nearTail e = v) :
          (he ▸ broadcast α₀ e : P.Index v) = α₀ ⟨v, ⟨e, he⟩⟩ := by
        cases he
        rfl
      dsimp only [term]
      rw [← Fintype.prod_subtype_mul_prod_subtype hasOut]
      have hout_factor (v : {v // hasOut v}) :
          productFormTensor P v.val
              (endpointSiteEquiv nearTail nearHead (fun e : NearEdge near ↦ P.Index (nearTail e))
                (diagonalEndpointConfig (fun e : NearEdge near ↦ P.Index (nearTail e))
                  (broadcast α₀)) v.val) (τ v.val, σ v.val) =
            P.coeff v.val
              (localIndexAssign P hne v.val
                (endpointSiteEquiv nearTail nearHead
                  (fun e : NearEdge near ↦ P.Index (nearTail e))
                  (diagonalEndpointConfig (fun e : NearEdge near ↦ P.Index (nearTail e))
                    (broadcast α₀)) v.val) (α₀ v)) *
              P.siteOp v.val (α₀ v) (τ v.val) (σ v.val) := by
        exact productFormTensor_eq_of_consistent P hne v.val v.property _ (α₀ v) (τ v.val, σ v.val)
          fun e he ↦ hcast v.val e he
      have hnoout_factor (v : {v // ¬ hasOut v}) :
          productFormTensor P v.val
              (endpointSiteEquiv nearTail nearHead (fun e : NearEdge near ↦ P.Index (nearTail e))
                (diagonalEndpointConfig (fun e : NearEdge near ↦ P.Index (nearTail e))
                  (broadcast α₀)) v.val) (τ v.val, σ v.val) =
            ∑ a : P.Index v.val,
              P.coeff v.val
                (localIndexAssign P hne v.val
                  (endpointSiteEquiv nearTail nearHead
                    (fun e : NearEdge near ↦ P.Index (nearTail e))
                    (diagonalEndpointConfig (fun e : NearEdge near ↦ P.Index (nearTail e))
                      (broadcast α₀)) v.val) a) *
                P.siteOp v.val a (τ v.val) (σ v.val) := by
        have hv : ¬ ∃ e : NearEdge near, nearTail e = v.val := v.property
        unfold productFormTensor
        rw [dite_eq_left_of_eq_true (eq_true hne), dite_eq_right_of_eq_false (eq_false hv)]
      simp_rw [hout_factor, hnoout_factor]
      rw [Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      set α : ∀ v, P.Index v := (Equiv.piEquivPiSubtypeProd hasOut P.Index).symm (α₀, α₁)
      have hα_out (v : {v // hasOut v}) : α v.val = α₀ v := by
        simp [α, Equiv.piEquivPiSubtypeProd, v.property]
      have hα_noout (v : {v // ¬ hasOut v}) : α v.val = α₁ v := by
        simp [α, Equiv.piEquivPiSubtypeProd, v.property]
      have hcoeff_eq (v : V) (a : P.Index v) (ha : a = α v) :
          P.coeff v (localIndexAssign P hne v
            (endpointSiteEquiv nearTail nearHead (fun e : NearEdge near ↦ P.Index (nearTail e))
              (diagonalEndpointConfig (fun e : NearEdge near ↦ P.Index (nearTail e))
                (broadcast α₀)) v) a) = P.coeff v α := by
        refine localIndexAssign_eq_of_near P hne v _ a α ha fun j hne' hnear' ↦ ?_
        change broadcast α₀ ⟨(v, j), ⟨Ne.symm hne', hnear'⟩⟩ = α j
        exact (hα_out ⟨j, ⟨⟨(v, j), ⟨Ne.symm hne', hnear'⟩⟩, rfl⟩⟩).symm
      rw [← Fintype.prod_subtype_mul_prod_subtype hasOut]
      congr 1
      · refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [hcoeff_eq v.val (α₀ v) (hα_out v).symm, hα_out v]
      · refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [hcoeff_eq v.val (α₁ v) (hα_noout v).symm, hα_noout v]
    simp_rw [heval_broadcast]
    rw [← Fintype.sum_prod_type']
    rw [(Equiv.piEquivPiSubtypeProd hasOut P.Index).symm.sum_comp
      (fun α : ∀ v, P.Index v ↦ ∏ v : V, P.coeff v α * P.siteOp v (α v) (τ v) (σ v))]
    conv_rhs => rw [P.eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.piKronecker_apply,
      Finset.prod_mul_distrib]
  · push Not at hne
    obtain ⟨v₀, hv₀⟩ := hne
    have hnot : ¬ ∀ j, Nonempty (P.Index j) := fun h ↦ (hv₀.false (Classical.choice (h v₀)))
    have hempty : IsEmpty (∀ j, P.Index j) := ⟨fun α ↦ hv₀.false (α v₀)⟩
    have hlhs : operatorNetworkMatrix nearTail nearHead
        (fun e : NearEdge near ↦ P.Index (nearTail e))
        (productFormTensor P) (fun _ ↦ 1) τ σ = 0 := by
      unfold operatorNetworkMatrix network
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      have hprod : (∏ v : V, productFormTensor P v
          (endpointSiteEquiv nearTail nearHead
            (fun e : NearEdge near ↦ P.Index (nearTail e)) β v) (τ v, σ v)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [productFormTensor, hnot])
      rw [hprod, mul_zero]
    rw [hlhs]
    conv_rhs => rw [P.eq_sum]
    simp

/-- Packaged conversion from a matrix product form to a native edge-dependent operator network
whose bond alphabets satisfy `Fintype.card (D e) = Fintype.card (P.Index (nearTail e))`. -/
theorem exists_operatorNetworkMatrix_of_productForm (P : ManyBody.ProductForm X near ρ) :
    open Classical in
    ∃ (D : NearEdge near → Type u) (_ : ∀ e, Fintype (D e))
      (A : (v : V) → LocalConfig nearTail nearHead D v → X v × X v → ℂ),
      operatorNetworkMatrix nearTail nearHead D A (fun _ ↦ 1) = ρ ∧
        ∀ e : NearEdge near, Fintype.card (D e) = Fintype.card (P.Index (nearTail e)) := by
  classical
  exact ⟨fun e ↦ P.Index (nearTail e), fun e ↦ P.fintype (nearTail e), productFormTensor P,
    operatorNetworkMatrix_productForm P, fun _ ↦ rfl⟩

end ProductFormConversion

section TruncatedThermalSpecializations

variable {V κ : Type*} [Fintype V] [DecidableEq V] [PseudoMetricSpace V] [Nonempty V]
  [Fintype κ] [DecidableEq κ]
variable {X : V → Type u} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)]

open Classical in
/-- The operator `ρ` is the contraction, with identity bond matrices, of an edge-dependent operator
network on the directed `l`-range graph whose bond at each edge `e` has dimension at most
`bound (nearTail e)`. -/
def HasOperatorNetwork (ρ : Matrix (ManyBody.Config X) (ManyBody.Config X) ℂ) (l : ℝ)
    (bound : V → ℕ) : Prop :=
  let near : V → V → Prop := fun i j ↦ dist i j ≤ l
  ∃ (D : NearEdge near → Type u) (_ : ∀ e, Fintype (D e))
    (A : (v : V) → LocalConfig nearTail nearHead D v → X v × X v → ℂ),
    operatorNetworkMatrix nearTail nearHead D A (fun _ ↦ 1) = ρ ∧
    ∀ e : NearEdge near,
      dist (nearHead e) (nearTail e) ≤ l ∧ Fintype.card (D e) ≤ bound (nearTail e)

omit [Nonempty V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] [∀ v, Nonempty (X v)] in
/-- The bond bound of an operator network may be enlarged. -/
theorem HasOperatorNetwork.mono {ρ : Matrix (ManyBody.Config X) (ManyBody.Config X) ℂ} {l : ℝ}
    {bound bound' : V → ℕ} (h : HasOperatorNetwork ρ l bound) (hb : ∀ v, bound v ≤ bound' v) :
    HasOperatorNetwork ρ l bound' :=
  let ⟨D, hD, A, hA, hcard⟩ := h
  ⟨D, hD, A, hA, fun e ↦ ⟨(hcard e).1, (hcard e).2.trans (hb _)⟩⟩

/-- **Native operator network for an even power of the diameter-truncated thermal operator.**
Every directed edge `e` satisfies `dist (nearHead e) (nearTail e) ≤ l` and carries bond
dimension at most `((2 ^ M_e + 1) * |X (nearTail e)|²) ^ m`, where `M_e` counts interaction
centres within distance `l + R` of `nearTail e`.

Source context: Hastings, arXiv:cond-mat/0508554v3, Section IV, eqs. `mpf` and `mplt`
(`proj3new.tex`, lines 1256–1320). -/
theorem exists_operatorNetworkMatrix_truncatedExp_pow
    (T : κ → Finset V) (c : κ → V) (R l : ℝ)
    (hR : ∀ k j, j ∈ T k → dist (c k) j ≤ R) (hl : 0 ≤ l)
    (Φ : ManyBody.Interaction X T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (β : ℝ) {m : ℕ} (hm : Even m) :
    (_root_.ClusterExpansion.truncatedExp (SimpleGraph.overlapGraph T)
      (_root_.ClusterExpansion.IsLargeDiam T l) Φ.term β ^ m).PosSemidef ∧
    HasOperatorNetwork (_root_.ClusterExpansion.truncatedExp (SimpleGraph.overlapGraph T)
      (_root_.ClusterExpansion.IsLargeDiam T l) Φ.term β ^ m) l fun v ↦
        ((2 ^ (Finset.univ.filter fun k ↦ dist v (c k) ≤ l + R).card + 1) *
          (Fintype.card (X v) * Fintype.card (X v))) ^ m := by
  classical
  obtain ⟨P, hpsd, hcard⟩ :=
    ManyBody.ClusterExpansion.exists_productForm_truncatedExp_pow_card_index
      T c R l hR hl Φ hHerm β hm
  exact ⟨hpsd, fun e ↦ P.Index (nearTail e), fun e ↦ P.fintype (nearTail e), productFormTensor P,
    operatorNetworkMatrix_productForm P, fun e ↦ ⟨near_nearHead_nearTail e, hcard (nearTail e)⟩⟩

omit [Fintype V] [DecidableEq V] [PseudoMetricSpace V] [Nonempty V] [∀ v, DecidableEq (X v)]
  [∀ v, Nonempty (X v)] in
/-- The local bond bound with `M` interaction centres near `v` is at most the uniform one when
`M ≤ B`. -/
theorem bondBound_le_of_polynomial_growth (v : V) {M B : ℕ} (h : M ≤ B) (m : ℕ) :
    ((2 ^ M + 1) * (Fintype.card (X v) * Fintype.card (X v))) ^ m ≤
      ((Fintype.card (X v) * Fintype.card (X v)) * (1 + 2 ^ B)) ^ m := by
  refine Nat.pow_le_pow_left ?_ m
  rw [mul_comm, add_comm (2 ^ _)]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) h) 1)

/-- **Polynomial-growth bond bound for the truncated thermal operator network.**
Under polynomial growth of interaction-centre balls `|B(i, l + R)| ≤ C (⌈l + R⌉₊ + 1)^D`,
every edge bond dimension is bounded by
`(|X (nearTail e)|² * (1 + 2 ^ (C (⌈l + R⌉₊ + 1)^D))) ^ m`.

Source context: Hastings, arXiv:cond-mat/0508554v3, Section IV (`proj3new.tex`,
lines 1273–1275 and 1318–1320); polynomial growth explicit per
<https://sirui-lu.com/QICLean/paper-gaps/hastings05_planar_domain_scope.pdf>. -/
theorem exists_operatorNetworkMatrix_truncatedExp_pow_of_polynomial_growth
    (T : κ → Finset V) (c : κ → V) (R l : ℝ)
    (hR : ∀ k j, j ∈ T k → dist (c k) j ≤ R) (hl : 0 ≤ l)
    (C Ddim : ℕ)
    (hvolume : ∀ i, (Finset.univ.filter fun k ↦ dist i (c k) ≤ l + R).card ≤
      C * (⌈l + R⌉₊ + 1) ^ Ddim)
    (Φ : ManyBody.Interaction X T) (hHerm : ∀ k, (Φ.term k).IsHermitian)
    (β : ℝ) {m : ℕ} (hm : Even m) :
    (_root_.ClusterExpansion.truncatedExp (SimpleGraph.overlapGraph T)
      (_root_.ClusterExpansion.IsLargeDiam T l) Φ.term β ^ m).PosSemidef ∧
    HasOperatorNetwork (_root_.ClusterExpansion.truncatedExp (SimpleGraph.overlapGraph T)
      (_root_.ClusterExpansion.IsLargeDiam T l) Φ.term β ^ m) l fun v ↦
        ((Fintype.card (X v) * Fintype.card (X v)) *
          (1 + 2 ^ (C * (⌈l + R⌉₊ + 1) ^ Ddim))) ^ m := by
  obtain ⟨hpsd, hnet⟩ := exists_operatorNetworkMatrix_truncatedExp_pow T c R l hR hl Φ hHerm β hm
  exact ⟨hpsd, hnet.mono fun v ↦ bondBound_le_of_polynomial_growth v (hvolume v) m⟩

end TruncatedThermalSpecializations

end TNLean.Network
