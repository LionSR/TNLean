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
edge-dependent operator network on `NearEdge near` with bond alphabet `P.Index (nearTail e)`:
the sum over the indices `a` of `P` at `v` that agree with every outgoing leg. A site with an
outgoing locality edge therefore copies its index to every reading site, and a site without one
sums over `P.Index v`. -/
def productFormTensor (P : ManyBody.ProductForm X near ρ) (v : V)
    (η : LocalConfig nearTail nearHead (fun e : NearEdge near ↦ P.Index (nearTail e)) v)
    (s : X v × X v) : ℂ :=
  if hne : ∀ j, Nonempty (P.Index j) then
    ∑ a : P.Index v,
      if ∀ (e : NearEdge near) (he : nearTail e = v), (he ▸ η ⟨(e, false), he⟩ : P.Index v) = a
      then P.coeff v (localIndexAssign P hne v η a) * P.siteOp v a s.1 s.2 else 0
  else 0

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
  · refine (DependentBondNetwork.sum_identityWeight_mul
      (fun e : NearEdge near ↦ P.Index (nearTail e)) _).trans ?_
    simp only [productFormTensor, dite_eq_left_of_eq_true (eq_true hne), Fintype.prod_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [P.eq_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.piKronecker_apply,
      ← Finset.prod_mul_distrib]
    -- For an index assignment `α`, only the bond configuration that copies `α` contributes.
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fintype.sum_eq_single (fun e ↦ α (nearTail e)) fun γ hγ ↦ ?_]
    · refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [ite_eq_left fun e he ↦ by cases he; rfl,
        localIndexAssign_eq_of_near P hne v _ _ α rfl fun _ _ _ ↦ rfl]
    · obtain ⟨e, he⟩ := Function.ne_iff.mp hγ
      exact Finset.prod_eq_zero (Finset.mem_univ (nearTail e)) (ite_eq_right fun h ↦ he (h e rfl))
  · obtain ⟨v₀, hv₀⟩ := not_forall.mp hne
    have : IsEmpty (∀ j, P.Index j) := ⟨fun α ↦ hv₀ ⟨α v₀⟩⟩
    conv_rhs => rw [P.eq_sum, Finset.univ_eq_empty, Finset.sum_empty]
    exact Finset.sum_eq_zero fun β _ ↦ mul_eq_zero_of_right _ <|
      Finset.prod_eq_zero (Finset.mem_univ v₀) (dite_eq_right hne)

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
