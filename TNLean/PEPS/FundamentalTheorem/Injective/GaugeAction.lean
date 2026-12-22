/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.PEPS.Tensor.Network.Blocking
import TNLean.PEPS.FundamentalTheorem.Injective.InsertionAlgebra
import TNLean.PEPS.FundamentalTheorem.Injective.LocalGauge
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Gauge action for the injective PEPS Fundamental Theorem

The edge-gauge action used throughout the proof of the injective PEPS
Fundamental Theorem (arXiv:1804.04964, Section 3): the oriented endpoint gauge
matrices (`edgeGaugeAt`), the gauge action on a vertex tensor (`gaugeVertex`),
the gauge applied to a whole PEPS (`applyGauge`, `absorbEdgeGauges`), the
gauge-equivalence relation (`GaugeEquiv`), gauge invariance of the generated
state (`applyGauge_stateCoeff`), and the open-edge gauge action on edge-inserted
coefficients.

## References

* [Molnár, Schuch, Verstraete, Cirac, *Fundamental Theorem for injective PEPS*,
  arXiv:1804.04964, Section 3](https://arxiv.org/abs/1804.04964)
-/

open ManyBody (Edge)

open scoped BigOperators Matrix

namespace TNLean
namespace PEPS

variable {V : Type*} [Fintype V] [LinearOrder V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-! ### Gauge matrices at oriented endpoints -/

/-- The gauge matrix to apply at vertex `v` for an incident edge `ie`.

For an edge `(u, w)` with `u < w` and gauge `X_e`:
* at endpoint `u`: apply `X_e`,
* at endpoint `w`: apply `(X_e⁻¹)ᵀ`.

This ensures that when contracting the virtual index along `e`, the gauge
matrices cancel: `∑_j X(i,j) · (X⁻¹)ᵀ(j,k) = δ(i,k)`. -/
noncomputable def edgeGaugeAt (A : Tensor G d)
    (X : (e : Edge G) → GL (Fin (A.bondDim e)) ℂ)
    (v : V) (ie : IncidentEdge G v) :
    Matrix (Fin (A.bondDim ie.val)) (Fin (A.bondDim ie.val)) ℂ :=
  if ie.val.val.1 = v then ↑(X ie.val)
  else (↑((X ie.val)⁻¹))ᵀ

/-! ### Gauge action on a vertex tensor -/

/-- Apply gauge matrices to a single vertex tensor. This sums over all original
virtual configurations, weighted by the product of gauge-matrix entries on each
incident edge:

`(gaugeVertex X A v)(η, σ) = ∑_{η'} (∏_{ie} M_{ie}(η(ie), η'(ie))) · A_v(η', σ)`

where `M_{ie}` is `X_e` or `(X_e⁻¹)ᵀ` depending on orientation. -/
noncomputable def gaugeVertex (A : Tensor G d)
    (X : (e : Edge G) → GL (Fin (A.bondDim e)) ℂ)
    (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val))
    (σ : Fin d) : ℂ :=
  ∑ η' : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val),
    (∏ ie : IncidentEdge G v, edgeGaugeAt A X v ie (η ie) (η' ie)) *
      A.component v η' σ

/-- The PEPS tensor obtained by applying edge-gauge matrices to `A`. -/
noncomputable def applyGauge (A : Tensor G d)
    (X : (e : Edge G) → GL (Fin (A.bondDim e)) ℂ) : Tensor G d where
  bondDim := A.bondDim
  component v := gaugeVertex A X v

/-- The tensor family obtained by absorbing an oriented edge-gauge family into
the second PEPS tensor.

Source: arXiv:1804.04964, Section 3, lines 1037--1038, where the tensors
$\widetilde B_i$ are defined by absorbing into $B_i$ the edge gauges obtained
from the injective-chain isomorphism lemma; the translationally invariant
version is repeated in lines 1500--1519. This definition records only the
absorption construction. The post-absorption insertion equality labelled
eq:inj_equal_edge in the paper is a separate statement. -/
noncomputable def absorbEdgeGauges (B : Tensor G d)
    (X : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ) : Tensor G d :=
  applyGauge B X

/-- Absorbing edge gauges does not change the bond spaces.

Source: arXiv:1804.04964, Section 3, lines 1037--1038. -/
@[simp] theorem absorbEdgeGauges_bondDim (B : Tensor G d)
    (X : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ) :
    (absorbEdgeGauges B X).bondDim = B.bondDim := rfl

/-- The local component formula for absorbing oriented edge gauges.

Source: arXiv:1804.04964, Section 3, lines 1037--1038, and lines 1500--1519
for the normal translationally invariant absorption picture. -/
theorem absorbEdgeGauges_component (B : Tensor G d)
    (X : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ)
    (v : V) (η : (ie : IncidentEdge G v) → Fin (B.bondDim ie.val)) (σ : Fin d) :
    (absorbEdgeGauges B X).component v η σ = gaugeVertex B X v η σ := rfl

/-- Edge-gauge absorption produces a modified tensor family $\widetilde B$ whose local
components are obtained from $B$ by the oriented endpoint gauge action.

Source: arXiv:1804.04964, Section 3, lines 1037--1038: after applying
the injective-chain isomorphism lemma around every edge, the resulting edge
gauges are absorbed into the tensors $B_i$ to form $\widetilde B_i$. This
result constructs $\widetilde B$; it does not assert the later
equality labelled eq:inj_equal_edge in the paper. -/
theorem edge_gauge_absorption (B : Tensor G d)
    (X : (e : Edge G) → GL (Fin (B.bondDim e)) ℂ) :
    (absorbEdgeGauges B X).bondDim = B.bondDim ∧
      ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (B.bondDim ie.val)) (σ : Fin d),
        (absorbEdgeGauges B X).component v η σ = gaugeVertex B X v η σ := by
  exact ⟨rfl, fun _ _ _ => rfl⟩

/-! ### Gauge equivalence -/

/-- Two PEPS tensors are gauge-equivalent if they have the same bond dimensions
and `B` is obtained from `A` by applying invertible gauge matrices on each edge.

This is the PEPS generalisation of `MPTensor.GaugeEquiv`: instead of a single
global `X ∈ GL(D, ℂ)`, we have one `X_e ∈ GL(D_e, ℂ)` per edge. -/
def GaugeEquiv (A B : Tensor G d) : Prop :=
  ∃ (hDim : A.bondDim = B.bondDim)
    (X : (e : Edge G) → GL (Fin (A.bondDim e)) ℂ),
    ∀ (v : V) (η : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (σ : Fin d),
      B.component v (fun ie => Fin.cast (congr_fun hDim ie.val) (η ie)) σ =
        gaugeVertex A X v η σ

/-! ### Gauge invariance of PEPS state -/

/-- A vertex-indexed assignment of virtual indices to each incident edge, before
imposing any edge compatibility. This is the per-vertex local data summed over in
the gauged contraction; on the open edge the two endpoints may carry different
indices. -/
abbrev OpenLocalConfig (A : Tensor G d) : Type _ :=
  (v : V) → (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)

/-- Contracting a matrix with its inverse over the shared virtual index gives the
Kronecker delta on the remaining indices. -/
lemma gauge_sum_left_right_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    (X : GL n ℂ) (a b : n) :
    (∑ j, (X : Matrix n n ℂ) j a * ((X : Matrix n n ℂ)⁻¹) b j) =
      if a = b then 1 else 0 := by
  rw [← Matrix.GeneralLinearGroup.coe_inv]
  have h := congr_fun
    (congr_fun (show (↑X⁻¹ : Matrix n n ℂ) * (↑X : Matrix n n ℂ) = 1 by simp) b) a
  calc
    (∑ j, (X : Matrix n n ℂ) j a * (↑X⁻¹ : Matrix n n ℂ) b j)
        = ∑ j, (↑X⁻¹ : Matrix n n ℂ) b j * (X : Matrix n n ℂ) j a := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring
    _ = ((↑X⁻¹ : Matrix n n ℂ) * (↑X : Matrix n n ℂ)) b a := by
          simp [Matrix.mul_apply]
    _ = if a = b then 1 else 0 := by
          rw [h]
          simp [Matrix.one_apply, eq_comm]

/-- The virtual index that a local configuration assigns to an edge at its left
(lower) endpoint. -/
def leftIncidentValue (A : Tensor G d)
    (ξ : (v : V) → (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (e : Edge G) :
    Fin (A.bondDim e) :=
  ξ e.val.1 (edgeLeftIncident (G := G) e)

/-- The virtual index that a local configuration assigns to an edge at its right
(upper) endpoint. -/
def rightIncidentValue (A : Tensor G d)
    (ξ : (v : V) → (ie : IncidentEdge G v) → Fin (A.bondDim ie.val)) (e : Edge G) :
    Fin (A.bondDim e) :=
  ξ e.val.2 (edgeRightIncident (G := G) e)

/-- The complex-valued Kronecker delta on `Fin n`: one when the two indices agree
and zero otherwise. -/
def finEqDelta {n : ℕ} (a b : Fin n) : ℂ :=
  @ite ℂ (a = b) (instDecidableEqFin n a b) 1 0

/-- The Kronecker delta on `Fin n` unfolds to the conditional expression, for any
decidability instance on the equality of the two indices. -/
theorem finEqDelta_eq {n : ℕ} (a b : Fin n) :
    finEqDelta a b = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [finEqDelta, h]

private lemma gauge_sum_over_virtual (A : Tensor G d)
    (X : (e : Edge G) → GL (Fin (A.bondDim e)) ℂ)
    (ξ : OpenLocalConfig (G := G) A) :
    (∑ η : VirtualConfig A,
      ∏ v : V, ∏ ie : IncidentEdge G v,
        edgeGaugeAt A X v ie (η ie.val) (ξ v ie)) =
      ∏ e : Edge G,
        finEqDelta
          (leftIncidentValue A ξ e) (rightIncidentValue A ξ e) := by
  classical
  have hinc : ∀ η : VirtualConfig A,
      (∏ v : V, ∏ ie : IncidentEdge G v,
        edgeGaugeAt A X v ie (η ie.val) (ξ v ie)) =
      ∏ e : Edge G,
        (X e : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)
            (η e) (ξ e.val.1 (edgeLeftIncident (G := G) e)) *
          ((X e : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)⁻¹)
            (ξ e.val.2 (edgeRightIncident (G := G) e)) (η e) := by
    intro η
    rw [prod_incident_eq_prod_edge]
    refine Finset.prod_congr rfl ?_
    intro e he
    rw [← Matrix.GeneralLinearGroup.coe_inv (X e)]
    have hne : ¬e.val.1 = e.val.2 := ne_of_lt e.property.1
    simp only [edgeGaugeAt, edgeLeftIncident, edgeRightIncident, hne,
      ↓reduceIte, Matrix.transpose_apply]
    rfl
  simp_rw [hinc]
  rw [show
      (∑ x : VirtualConfig A,
        ∏ e : Edge G,
          (X e : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)
              (x e) (ξ e.val.1 (edgeLeftIncident (G := G) e)) *
            ((X e : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)⁻¹)
              (ξ e.val.2 (edgeRightIncident (G := G) e)) (x e)) =
        ∏ e : Edge G,
          ∑ j : Fin (A.bondDim e),
            (X e : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)
                j (ξ e.val.1 (edgeLeftIncident (G := G) e)) *
              ((X e : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)⁻¹)
                (ξ e.val.2 (edgeRightIncident (G := G) e)) j by
      simpa [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun e : Edge G => Finset.univ)
          (fun e j =>
            (X e : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)
                j (ξ e.val.1 (edgeLeftIncident (G := G) e)) *
              ((X e : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)⁻¹)
                (ξ e.val.2 (edgeRightIncident (G := G) e)) j)).symm]
  refine Finset.prod_congr rfl ?_
  intro e he
  exact (gauge_sum_left_right_matrix_inv _ _ _).trans (finEqDelta_eq _ _).symm

/-- Project a global virtual configuration to a local (vertex-wise) one by
reading off the index assigned to each incident edge. -/
private def localConfigOfGlobal (A : Tensor G d) (η : VirtualConfig A) :
    OpenLocalConfig (G := G) A :=
  fun _ ie => η ie.val

/-- A local configuration is *consistent* when the two endpoints of every edge
agree on the virtual index assigned to that edge. -/
private def IsConsistent (A : Tensor G d) (ξ : OpenLocalConfig (G := G) A) : Prop :=
  ∀ e : Edge G,
    ξ e.val.1 (edgeLeftIncident (G := G) e) =
      ξ e.val.2 (edgeRightIncident (G := G) e)

/-- A global virtual configuration is the same data as a consistent local one:
the forward direction reads off per-vertex indices, and the inverse recovers
the global assignment from the lower-endpoint index of each edge. -/
private noncomputable def virtualConfigEquivConsistentLocal (A : Tensor G d) :
    VirtualConfig A ≃ {ξ : OpenLocalConfig (G := G) A // IsConsistent A ξ} where
  toFun η := ⟨localConfigOfGlobal A η, by intro e; rfl⟩
  invFun ξ e := ξ.val e.val.1 (edgeLeftIncident (G := G) e)
  left_inv η := by
    funext e
    rfl
  right_inv ξ := by
    rcases ξ with ⟨ξ, hξ⟩
    apply Subtype.ext
    funext v ie
    rcases ie with ⟨e, hinc⟩
    dsimp [localConfigOfGlobal]
    by_cases hleft : e.val.1 = v
    · subst v
      have hEq : (⟨e, hinc⟩ : IncidentEdge G e.val.1) =
          edgeLeftIncident (G := G) e :=
        Subtype.ext rfl
      cases hEq
      rfl
    · have hright : e.val.2 = v := by
        rcases hinc with h | h
        · exact False.elim (hleft h)
        · exact h
      subst v
      have hEq : (⟨e, hinc⟩ : IncidentEdge G e.val.2) =
          edgeRightIncident (G := G) e :=
        Subtype.ext rfl
      cases hEq
      exact hξ e

private lemma sum_local_with_edge_deltas (A : Tensor G d) (σ : V → Fin d) :
    (∑ ξ : OpenLocalConfig (G := G) A,
      (∏ e : Edge G,
        finEqDelta
          (leftIncidentValue A ξ e) (rightIncidentValue A ξ e)) *
        ∏ v : V, A.component v (ξ v) (σ v)) =
      stateCoeff A σ := by
  classical
  let F : OpenLocalConfig (G := G) A → ℂ :=
    fun ξ => ∏ v : V, A.component v (ξ v) (σ v)
  have hfilter :
      (∑ ξ : OpenLocalConfig (G := G) A,
        (∏ e : Edge G,
          finEqDelta
            (leftIncidentValue A ξ e) (rightIncidentValue A ξ e)) * F ξ) =
        ∑ ξ : {ξ : OpenLocalConfig (G := G) A // IsConsistent A ξ}, F ξ.val := by
    calc
      (∑ ξ : OpenLocalConfig (G := G) A,
        (∏ e : Edge G,
          finEqDelta
            (leftIncidentValue A ξ e) (rightIncidentValue A ξ e)) * F ξ)
          = ∑ ξ : OpenLocalConfig (G := G) A, if IsConsistent A ξ then F ξ else 0 := by
            refine Finset.sum_congr rfl ?_
            intro ξ hξ
            have hprod :
                (∏ e : Edge G,
                  finEqDelta
                    (leftIncidentValue A ξ e) (rightIncidentValue A ξ e)) =
                  if IsConsistent A ξ then 1 else 0 := by
              by_cases hcons : IsConsistent A ξ
              · rw [ite_eq_left hcons]
                apply Finset.prod_eq_one
                intro e he
                have heq : leftIncidentValue A ξ e = rightIncidentValue A ξ e := hcons e
                unfold finEqDelta
                rw [ite_eq_left heq]
              · rw [ite_eq_right hcons]
                simp only [IsConsistent, not_forall] at hcons
                obtain ⟨e, he⟩ := hcons
                apply Finset.prod_eq_zero (Finset.mem_univ e)
                have hne : ¬ leftIncidentValue A ξ e = rightIncidentValue A ξ e := he
                unfold finEqDelta
                rw [ite_eq_right hne]
            rw [hprod]
            by_cases h : IsConsistent A ξ <;> simp [h]
      _ = ∑ ξ : {ξ : OpenLocalConfig (G := G) A // IsConsistent A ξ}, F ξ.val := by
            rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
            simp
  rw [hfilter, stateCoeff]
  symm
  calc
    (∑ η : VirtualConfig A, ∏ v : V, A.component v (fun ie => η ie.val) (σ v))
        = ∑ ξ : {ξ : OpenLocalConfig (G := G) A // IsConsistent A ξ}, F ξ.val := by
          let e := virtualConfigEquivConsistentLocal (G := G) A
          calc
            (∑ η : VirtualConfig A, ∏ v : V, A.component v (fun ie => η ie.val) (σ v))
                = ∑ η : VirtualConfig A, F ((e η).val) := by
                  rfl
            _ = ∑ ξ : {ξ : OpenLocalConfig (G := G) A // IsConsistent A ξ}, F ξ.val := by
                  exact e.sum_comp
                    (fun ξ : {ξ : OpenLocalConfig (G := G) A // IsConsistent A ξ} => F ξ.val)

private lemma prod_gaugeVertex_eq_sum_local (A : Tensor G d)
    (X : (e : Edge G) → GL (Fin (A.bondDim e)) ℂ)
    (η : VirtualConfig A) (σ : V → Fin d) :
    (∏ v : V, gaugeVertex A X v (fun ie => η ie.val) (σ v)) =
      ∑ ξ : OpenLocalConfig (G := G) A,
        ∏ v : V,
          (∏ ie : IncidentEdge G v, edgeGaugeAt A X v ie (η ie.val) (ξ v ie)) *
            A.component v (ξ v) (σ v) := by
  classical
  simp_rw [gaugeVertex]
  rw [show
      (∏ v : V,
        ∑ η' : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val),
          (∏ ie : IncidentEdge G v, edgeGaugeAt A X v ie (η ie.val) (η' ie)) *
            A.component v η' (σ v)) =
        ∑ ξ : OpenLocalConfig (G := G) A,
          ∏ v : V,
            (∏ ie : IncidentEdge G v, edgeGaugeAt A X v ie (η ie.val) (ξ v ie)) *
              A.component v (ξ v) (σ v) by
    simpa only [Fintype.piFinset_univ, OpenLocalConfig] using
      (Finset.prod_univ_sum (fun v : V => Finset.univ)
        (fun v η' =>
          (∏ ie : IncidentEdge G v, edgeGaugeAt A X v ie (η ie.val) (η' ie)) *
            A.component v η' (σ v)))]

/-- Applying a gauge to a PEPS tensor preserves the state coefficients.

The proof relies on the fact that for each edge, the gauge matrix and its
inverse-transpose cancel upon contraction of the shared virtual index:
`∑_j X(i,j) · (X⁻¹)ᵀ(j,k) = δ(i,k)`. -/
theorem applyGauge_stateCoeff (A : Tensor G d)
    (X : (e : Edge G) → GL (Fin (A.bondDim e)) ℂ)
    (σ : V → Fin d) :
    stateCoeff (applyGauge A X) σ = stateCoeff A σ := by
  classical
  unfold stateCoeff applyGauge
  dsimp
  simp_rw [prod_gaugeVertex_eq_sum_local]
  rw [Finset.sum_comm]
  trans ∑ ξ : OpenLocalConfig (G := G) A,
      (∑ η : VirtualConfig A,
        ∏ v : V, ∏ ie : IncidentEdge G v,
          edgeGaugeAt A X v ie (η ie.val) (ξ v ie)) *
        ∏ v : V, A.component v (ξ v) (σ v)
  · refine Finset.sum_congr rfl ?_
    intro ξ hξ
    calc
      (∑ η : VirtualConfig A,
        ∏ v : V,
          (∏ ie : IncidentEdge G v, edgeGaugeAt A X v ie (η ie.val) (ξ v ie)) *
            A.component v (ξ v) (σ v))
          = ∑ η : VirtualConfig A,
              (∏ v : V, ∏ ie : IncidentEdge G v,
                edgeGaugeAt A X v ie (η ie.val) (ξ v ie)) *
                ∏ v : V, A.component v (ξ v) (σ v) := by
            refine Finset.sum_congr rfl ?_
            intro η hη
            rw [Finset.prod_mul_distrib]
      _ = (∑ η : VirtualConfig A,
            ∏ v : V, ∏ ie : IncidentEdge G v,
              edgeGaugeAt A X v ie (η ie.val) (ξ v ie)) *
            ∏ v : V, A.component v (ξ v) (σ v) := by
            rw [Finset.sum_mul]
  · simp_rw [gauge_sum_over_virtual]
    exact sum_local_with_edge_deltas A σ

/-! ### Open-edge gauge action

The closed-network result `applyGauge_stateCoeff` shows that internal gauges
cancel pairwise on every edge. With one edge left open and a matrix inserted on
it, the same cancellation holds on all other edges, while the two endpoint
gauges on the open edge survive and conjugate the inserted matrix. This realizes
the open-edge analog of the closed contraction, used in the post-absorption
edge-insertion identity (arXiv:1804.04964, Section 3, `eq:inj_equal_edge`). -/

/-- Inserted-edge boundary data together with a compatible open-middle
configuration are the same finite data as the two distinguished edge indices and
a free virtual configuration on every other edge.

The two distinguished indices are the open left and right bond indices; the
complement configuration supplies all remaining edges, and the endpoint residual
families are read off it. This is the open-edge analog of
`virtualConfigEquivEdgeBoundary`. -/
noncomputable def insertedOpenConfigEquiv (A : Tensor G d) (e : Edge G) :
    (Σ β : EdgeInsertedBoundaryConfig (G := G) A e,
      EdgeOpenMiddleConfig (G := G) A e β.leftResidual β.rightResidual) ≃
      (Fin (A.bondDim e) × Fin (A.bondDim e) × EdgeComplementConfig (G := G) A e) where
  toFun x := (x.1.leftEdgeIndex, x.1.rightEdgeIndex, x.2.val)
  invFun y :=
    ⟨{ leftEdgeIndex := y.1
       rightEdgeIndex := y.2.1
       leftResidual := fun ie => y.2.2 ⟨ie.val.val, otherLeft_edge_ne (G := G) e ie⟩
       rightResidual := fun ie => y.2.2 ⟨ie.val.val, otherRight_edge_ne (G := G) e ie⟩ },
      ⟨y.2.2, by constructor <;> intro ie <;> rfl⟩⟩
  left_inv x := by
    rcases x with ⟨β, ζ⟩
    rcases ζ with ⟨ζ, hζ⟩
    obtain ⟨hL, hR⟩ := hζ
    refine Sigma.subtype_ext ?_ ?_
    · rcases β with ⟨li, ri, lr, rr⟩
      dsimp
      congr 1
      · funext ie; exact hL ie
      · funext ie; exact hR ie
    · dsimp
  right_inv _ := rfl

/-- Global open form of the inserted-edge coefficient: a sum over the two open
edge indices, the inserted-matrix weight, and a free complement configuration on
all other edges, with the two endpoint tensors and the open middle tensor
contracted against the complement data. -/
theorem edgeInsertedCoeff_eq_sum_complement (A : Tensor G d) (e : Edge G)
    (σ : V → Fin d) (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) :
    edgeInsertedCoeff (G := G) A e σ N =
      ∑ x : Fin (A.bondDim e) × Fin (A.bondDim e) × EdgeComplementConfig (G := G) A e,
          N x.1 x.2.1 *
          A.component e.val.1
            (edgeInsertedLeftLocalConfig (G := G) A e
              { leftEdgeIndex := x.1, rightEdgeIndex := x.2.1,
                leftResidual := fun ie => x.2.2 ⟨ie.val.val, otherLeft_edge_ne (G := G) e ie⟩,
                rightResidual := fun ie => x.2.2 ⟨ie.val.val, otherRight_edge_ne (G := G) e ie⟩ })
            (σ e.val.1) *
          (∏ v : {v : V // v ∈ edgeMiddleVertices e},
            A.component v.val (fun ie => edgeComplementValue (G := G) A e x.2.2 v.property ie)
              (σ v.val)) *
          A.component e.val.2
            (edgeInsertedRightLocalConfig (G := G) A e
              { leftEdgeIndex := x.1, rightEdgeIndex := x.2.1,
                leftResidual := fun ie => x.2.2 ⟨ie.val.val, otherLeft_edge_ne (G := G) e ie⟩,
                rightResidual := fun ie => x.2.2 ⟨ie.val.val, otherRight_edge_ne (G := G) e ie⟩ })
            (σ e.val.2) := by
  classical
  rw [edgeInsertedCoeff]
  set F : (Σ β : EdgeInsertedBoundaryConfig (G := G) A e,
      EdgeOpenMiddleConfig (G := G) A e β.leftResidual β.rightResidual) → ℂ := fun p =>
    N p.1.leftEdgeIndex p.1.rightEdgeIndex *
      A.component e.val.1 (edgeInsertedLeftLocalConfig (G := G) A e p.1) (σ e.val.1) *
      (∏ v : {v : V // v ∈ edgeMiddleVertices e},
        A.component v.val (fun ie => edgeComplementValue (G := G) A e p.2.val v.property ie)
          (σ v.val)) *
      A.component e.val.2 (edgeInsertedRightLocalConfig (G := G) A e p.1) (σ e.val.2)
    with hF
  have hstep :
      (∑ β : EdgeInsertedBoundaryConfig (G := G) A e,
        A.component e.val.1 (edgeInsertedLeftLocalConfig (G := G) A e β) (σ e.val.1) *
          N β.leftEdgeIndex β.rightEdgeIndex *
          edgeOpenMiddleWeight (G := G) A e σ β.leftResidual β.rightResidual *
          A.component e.val.2 (edgeInsertedRightLocalConfig (G := G) A e β) (σ e.val.2)) =
      ∑ p, F p := by
    have hsig : (∑ p, F p) = ∑ β, ∑ ζ, F ⟨β, ζ⟩ :=
      Fintype.sum_sigma' (fun β ζ => F ⟨β, ζ⟩)
    rw [hsig]
    refine Finset.sum_congr rfl ?_
    intro β _
    rw [edgeOpenMiddleWeight]
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro ζ _
    simp only [hF]
    ring
  rw [hstep]
  refine Fintype.sum_equiv (insertedOpenConfigEquiv (G := G) A e) F _ ?_
  intro p
  rcases p with ⟨β, ζ⟩
  rcases β with ⟨li, ri, lr, rr⟩
  rcases ζ with ⟨ζ, hζ⟩
  obtain ⟨hL, hR⟩ := hζ
  have hlr : lr = fun ie => ζ ⟨ie.val.val, otherLeft_edge_ne (G := G) e ie⟩ :=
    funext fun ie => (hL ie).symm
  have hrr : rr = fun ie => ζ ⟨ie.val.val, otherRight_edge_ne (G := G) e ie⟩ :=
    funext fun ie => (hR ie).symm
  subst hlr hrr
  rfl

omit [DecidableRel G.Adj] in
/-- A local configuration is *consistent off `e`* when the two endpoints of every
edge other than `e` agree on its virtual index. -/
def IsConsistentOff (A : Tensor G d) (e : Edge G)
    (ξ : OpenLocalConfig (G := G) A) : Prop :=
  ∀ f : Edge G, f ≠ e →
    ξ f.val.1 (edgeLeftIncident (G := G) f) = ξ f.val.2 (edgeRightIncident (G := G) f)

omit [Fintype V] in
/-- On any edge other than `e`, a configuration consistent off `e` reads the same
index at each of its endpoints. -/
private theorem localConfig_value_eq_left (A : Tensor G d) (e : Edge G)
    (ξ : OpenLocalConfig (G := G) A) (hξ : IsConsistentOff (G := G) A e ξ)
    {v : V} (ie : IncidentEdge G v) (hne : ie.val ≠ e) :
    ξ v ie = ξ ie.val.val.1 (edgeLeftIncident (G := G) ie.val) := by
  obtain ⟨f, hf⟩ := ie
  rcases hf with hL | hR
  · subst hL; rfl
  · subst hR; exact (hξ f hne).symm

/-- Rebuild a local configuration from the two open edge indices and a free
configuration on every other edge. -/
noncomputable def localOfDoubled (A : Tensor G d) (e : Edge G)
    (i k : Fin (A.bondDim e)) (ζ : EdgeComplementConfig (G := G) A e) :
    OpenLocalConfig (G := G) A :=
  fun v ie =>
    if h : ie.val = e then
      if v = e.val.1 then Fin.cast (by rw [h]) i else Fin.cast (by rw [h]) k
    else ζ ⟨ie.val, h⟩

omit [Fintype V] in
/-- The rebuilt configuration reads the left open index at the left incidence of
`e`. -/
theorem localOfDoubled_left_e (A : Tensor G d) (e : Edge G)
    (i k : Fin (A.bondDim e)) (ζ : EdgeComplementConfig (G := G) A e) :
    localOfDoubled (G := G) A e i k ζ e.val.1 (edgeLeftIncident (G := G) e) = i := by
  unfold localOfDoubled edgeLeftIncident; simp

omit [Fintype V] in
/-- The rebuilt configuration reads the right open index at the right incidence of
`e`. -/
theorem localOfDoubled_right_e (A : Tensor G d) (e : Edge G)
    (i k : Fin (A.bondDim e)) (ζ : EdgeComplementConfig (G := G) A e) :
    localOfDoubled (G := G) A e i k ζ e.val.2 (edgeRightIncident (G := G) e) = k := by
  unfold localOfDoubled edgeRightIncident
  have hvne : ¬ e.val.2 = e.val.1 := (edgeLeft_ne_edgeRight e).symm
  simp [hvne]

omit [Fintype V] in
/-- On any edge other than `e`, the rebuilt configuration reads the complement
index at the left incidence. -/
theorem localOfDoubled_left_ne (A : Tensor G d) (e : Edge G)
    (i k : Fin (A.bondDim e)) (ζ : EdgeComplementConfig (G := G) A e)
    (g : {g : Edge G // g ≠ e}) :
    localOfDoubled (G := G) A e i k ζ g.val.val.1 (edgeLeftIncident (G := G) g.val) = ζ g := by
  unfold localOfDoubled
  split
  · rename_i h
    exact (g.property h).elim
  · rfl

omit [Fintype V] in
/-- On any edge other than `e`, the rebuilt configuration reads the complement
index at the right incidence. -/
theorem localOfDoubled_right_ne (A : Tensor G d) (e : Edge G)
    (i k : Fin (A.bondDim e)) (ζ : EdgeComplementConfig (G := G) A e)
    (g : {g : Edge G // g ≠ e}) :
    localOfDoubled (G := G) A e i k ζ g.val.val.2 (edgeRightIncident (G := G) g.val) = ζ g := by
  unfold localOfDoubled
  split
  · rename_i h
    exact (g.property h).elim
  · rfl

/-- Local configurations consistent off `e` are the same finite data as the two
open edge indices together with a free configuration on every other edge. -/
noncomputable def consistentOffEquivDoubled (A : Tensor G d) (e : Edge G) :
    {ξ : OpenLocalConfig (G := G) A // IsConsistentOff (G := G) A e ξ} ≃
      (Fin (A.bondDim e) × Fin (A.bondDim e) × EdgeComplementConfig (G := G) A e) where
  toFun ξ := (ξ.val e.val.1 (edgeLeftIncident (G := G) e),
              ξ.val e.val.2 (edgeRightIncident (G := G) e),
              fun f => ξ.val f.val.val.1 (edgeLeftIncident (G := G) f.val))
  invFun y := ⟨localOfDoubled (G := G) A e y.1 y.2.1 y.2.2, by
    intro f hf
    exact (localOfDoubled_left_ne (G := G) A e y.1 y.2.1 y.2.2 ⟨f, hf⟩).trans
      (localOfDoubled_right_ne (G := G) A e y.1 y.2.1 y.2.2 ⟨f, hf⟩).symm⟩
  left_inv ξ := by
    rcases ξ with ⟨ξ, hξ⟩
    apply Subtype.ext
    funext v ie
    change localOfDoubled (G := G) A e _ _ _ v ie = ξ v ie
    unfold localOfDoubled
    by_cases hie : ie.val = e
    · rw [dite_eq_left hie]
      obtain ⟨f, hf⟩ := ie
      simp only at hie ⊢
      subst hie
      rcases hf with hL | hR
      · subst hL
        rw [ite_eq_left rfl]
        simp [edgeLeftIncident]
      · subst hR
        have hvne : ¬ f.val.2 = f.val.1 := (edgeLeft_ne_edgeRight f).symm
        rw [ite_eq_right hvne]
        simp [edgeRightIncident]
    · rw [dite_eq_right hie]
      exact (localConfig_value_eq_left (G := G) A e ξ hξ ie hie).symm
  right_inv y := by
    rcases y with ⟨i, k, ζ⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change localOfDoubled (G := G) A e i k ζ e.val.1 (edgeLeftIncident (G := G) e) = i
      exact localOfDoubled_left_e (G := G) A e i k ζ
    · change localOfDoubled (G := G) A e i k ζ e.val.2 (edgeRightIncident (G := G) e) = k
      exact localOfDoubled_right_e (G := G) A e i k ζ
    · funext f
      change localOfDoubled (G := G) A e i k ζ f.val.val.1 (edgeLeftIncident (G := G) f.val) = ζ f
      exact localOfDoubled_left_ne (G := G) A e i k ζ f

/-- The per-edge consistency deltas off `e` collapse to the consistency-off-`e`
predicate. -/
theorem prod_off_delta_eq (A : Tensor G d) (e : Edge G)
    (ξ : OpenLocalConfig (G := G) A) [Decidable (IsConsistentOff (G := G) A e ξ)] :
    (∏ f : {f : Edge G // f ≠ e},
      finEqDelta
        (leftIncidentValue A ξ f.val) (rightIncidentValue A ξ f.val)) =
      if IsConsistentOff (G := G) A e ξ then 1 else 0 := by
  classical
  have hpred : (∀ f : {f : Edge G // f ≠ e},
      ξ f.val.val.1 (edgeLeftIncident (G := G) f.val) =
        ξ f.val.val.2 (edgeRightIncident (G := G) f.val)) ↔ IsConsistentOff (G := G) A e ξ := by
    constructor
    · intro h f hf; exact h ⟨f, hf⟩
    · intro h f; exact h f.val f.property
  by_cases hcons : IsConsistentOff (G := G) A e ξ
  · rw [ite_eq_left hcons]
    apply Finset.prod_eq_one
    intro f hf
    have heq : leftIncidentValue A ξ f.val = rightIncidentValue A ξ f.val :=
      hcons f.val f.property
    unfold finEqDelta
    rw [ite_eq_left heq]
  · rw [ite_eq_right hcons]
    have hn : ¬ ∀ f : {f : Edge G // f ≠ e},
        ξ f.val.val.1 (edgeLeftIncident (G := G) f.val) =
          ξ f.val.val.2 (edgeRightIncident (G := G) f.val) :=
      mt hpred.mp hcons
    simp only [not_forall] at hn
    obtain ⟨f, hf⟩ := hn
    apply Finset.prod_eq_zero (Finset.mem_univ f)
    have hne : ¬ leftIncidentValue A ξ f.val = rightIncidentValue A ξ f.val := hf
    unfold finEqDelta
    rw [ite_eq_right hne]

/-- Summing a three-factor summand whose first factor is the product of the
per-edge consistency deltas off `e` restricts the sum to the configurations
consistent off `e`. This is the sum-level form of `prod_off_delta_eq`. -/
theorem sum_off_delta_eq_sum_consistentOff (A : Tensor G d) (e : Edge G)
    (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ)
    (H : OpenLocalConfig (G := G) A → ℂ)
    [DecidablePred (IsConsistentOff (G := G) A e)] :
    (∑ ξ : OpenLocalConfig (G := G) A,
      (∏ f : {f : Edge G // f ≠ e},
        finEqDelta
          (leftIncidentValue A ξ f.val) (rightIncidentValue A ξ f.val)) *
        N (ξ e.val.1 (edgeLeftIncident (G := G) e))
          (ξ e.val.2 (edgeRightIncident (G := G) e)) * H ξ) =
      ∑ ξ : {ξ : OpenLocalConfig (G := G) A // IsConsistentOff (G := G) A e ξ},
        N (ξ.val e.val.1 (edgeLeftIncident (G := G) e))
          (ξ.val e.val.2 (edgeRightIncident (G := G) e)) * H ξ.val := by
  calc
    _ = ∑ ξ : OpenLocalConfig (G := G) A,
          if IsConsistentOff (G := G) A e ξ then
            N (ξ e.val.1 (edgeLeftIncident (G := G) e))
              (ξ e.val.2 (edgeRightIncident (G := G) e)) * H ξ
          else 0 := by
          refine Finset.sum_congr rfl ?_
          intro ξ _
          rw [prod_off_delta_eq]
          by_cases h : IsConsistentOff (G := G) A e ξ <;> simp [h]
    _ = _ := by
          rw [Finset.sum_ite]
          simp only [Finset.sum_const_zero, add_zero]
          rw [← Finset.sum_subtype_eq_sum_filter
            (s := (Finset.univ : Finset (OpenLocalConfig (G := G) A)))
            (f := fun ξ =>
              N (ξ e.val.1 (edgeLeftIncident (G := G) e))
                (ξ e.val.2 (edgeRightIncident (G := G) e)) * H ξ)
            (p := IsConsistentOff (G := G) A e)]
          simp

omit [Fintype V] in
/-- The left endpoint local configuration of a complement-built boundary datum is
the rebuilt local configuration at the left endpoint. -/
private theorem edgeInsertedLeftLocalConfig_eq_localOfDoubled (A : Tensor G d) (e : Edge G)
    (i k : Fin (A.bondDim e)) (ζ : EdgeComplementConfig (G := G) A e) :
    edgeInsertedLeftLocalConfig (G := G) A e
      { leftEdgeIndex := i, rightEdgeIndex := k,
        leftResidual := fun ie => ζ ⟨ie.val.val, otherLeft_edge_ne (G := G) e ie⟩,
        rightResidual := fun ie => ζ ⟨ie.val.val, otherRight_edge_ne (G := G) e ie⟩ } =
      localOfDoubled (G := G) A e i k ζ e.val.1 := by
  funext ie
  by_cases hie : ie = edgeLeftIncident (G := G) e
  · subst hie
    rw [edgeInsertedLeftLocalConfig_edgeIndex]
    unfold localOfDoubled edgeLeftIncident
    simp
  · have hne : ie.val ≠ e := fun h => hie (Subtype.ext h)
    rw [edgeInsertedLeftLocalConfig_residual (G := G) A e _ ⟨ie, hie⟩]
    unfold localOfDoubled
    simp [hne]

omit [Fintype V] in
/-- The right endpoint local configuration of a complement-built boundary datum is
the rebuilt local configuration at the right endpoint. -/
private theorem edgeInsertedRightLocalConfig_eq_localOfDoubled (A : Tensor G d) (e : Edge G)
    (i k : Fin (A.bondDim e)) (ζ : EdgeComplementConfig (G := G) A e) :
    edgeInsertedRightLocalConfig (G := G) A e
      { leftEdgeIndex := i, rightEdgeIndex := k,
        leftResidual := fun ie => ζ ⟨ie.val.val, otherLeft_edge_ne (G := G) e ie⟩,
        rightResidual := fun ie => ζ ⟨ie.val.val, otherRight_edge_ne (G := G) e ie⟩ } =
      localOfDoubled (G := G) A e i k ζ e.val.2 := by
  funext ie
  by_cases hie : ie = edgeRightIncident (G := G) e
  · subst hie
    rw [edgeInsertedRightLocalConfig_edgeIndex]
    unfold localOfDoubled edgeRightIncident
    have hvne : ¬ e.val.2 = e.val.1 := (edgeLeft_ne_edgeRight e).symm
    simp [hvne]
  · have hne : ie.val ≠ e := fun h => hie (Subtype.ext h)
    rw [edgeInsertedRightLocalConfig_residual (G := G) A e _ ⟨ie, hie⟩]
    unfold localOfDoubled
    simp [hne]

/-- The middle complement value of a configuration agrees with the rebuilt local
configuration at any middle vertex. -/
private theorem edgeComplementValue_eq_localOfDoubled (A : Tensor G d) (e : Edge G)
    (i k : Fin (A.bondDim e)) (ζ : EdgeComplementConfig (G := G) A e)
    (v : {v : V // v ∈ edgeMiddleVertices e}) (ie : IncidentEdge G v.val) :
    edgeComplementValue (G := G) A e ζ v.property ie = localOfDoubled (G := G) A e i k ζ v.val ie :=
      by
  unfold edgeComplementValue localOfDoubled
  have hvne : v.val ≠ e.val.1 ∧ v.val ≠ e.val.2 :=
      (mem_edgeMiddleVertices_iff e v.val).mp v.property
  have hie_ne : ie.val ≠ e := by
    intro h
    rcases ie.property with hl | hr
    · exact hvne.1 (hl.symm.trans (congrArg (fun f : Edge G => f.val.1) h))
    · exact hvne.2 (hr.symm.trans (congrArg (fun f : Edge G => f.val.2) h))
  rw [dite_eq_right hie_ne]

/-- Local-configuration form of the inserted-edge coefficient: a sum over all
local configurations, with consistency deltas forcing agreement on every edge
other than `e`, the inserted-matrix weight on the two open indices of `e`, and the
per-vertex tensors contracted along the configuration.

This is the open-edge analog of `sum_local_with_edge_deltas`; the delta on every
edge other than `e` filters to configurations consistent off `e`, which are the
two open indices plus a free complement configuration. -/
theorem edgeInsertedCoeff_eq_sum_local (A : Tensor G d) (e : Edge G)
    (σ : V → Fin d) (N : Matrix (Fin (A.bondDim e)) (Fin (A.bondDim e)) ℂ) :
    edgeInsertedCoeff (G := G) A e σ N =
      ∑ ξ : OpenLocalConfig (G := G) A,
        (∏ f : {f : Edge G // f ≠ e},
          finEqDelta
            (leftIncidentValue A ξ f.val) (rightIncidentValue A ξ f.val)) *
          N (ξ e.val.1 (edgeLeftIncident (G := G) e))
            (ξ e.val.2 (edgeRightIncident (G := G) e)) *
          ∏ v : V, A.component v (ξ v) (σ v) := by
  classical
  rw [edgeInsertedCoeff_eq_sum_complement]
  -- Collapse the delta product to the consistency-off-`e` filter, restrict the
  -- sum to consistent configurations, and reindex them to the doubled data.
  set F : OpenLocalConfig (G := G) A → ℂ := fun ξ =>
    N (ξ e.val.1 (edgeLeftIncident (G := G) e)) (ξ e.val.2 (edgeRightIncident (G := G) e)) *
      ∏ v : V, A.component v (ξ v) (σ v) with hF
  have hcollapse :
      (∑ ξ : OpenLocalConfig (G := G) A,
        (∏ f : {f : Edge G // f ≠ e},
          finEqDelta
            (leftIncidentValue A ξ f.val) (rightIncidentValue A ξ f.val)) *
          N (ξ e.val.1 (edgeLeftIncident (G := G) e))
            (ξ e.val.2 (edgeRightIncident (G := G) e)) *
          ∏ v : V, A.component v (ξ v) (σ v)) =
        ∑ ξ : {ξ : OpenLocalConfig (G := G) A // IsConsistentOff (G := G) A e ξ}, F ξ.val :=
    sum_off_delta_eq_sum_consistentOff A e N (fun ξ => ∏ v : V, A.component v (ξ v) (σ v))
  rw [hcollapse]
  symm
  refine Fintype.sum_equiv (consistentOffEquivDoubled (G := G) A e) (fun ξ => F ξ.val) _ ?_
  rintro ⟨ξ, hξ⟩
  set d := consistentOffEquivDoubled (G := G) A e ⟨ξ, hξ⟩ with hd
  obtain ⟨i, k, ζ⟩ := d
  have hξeq : ξ = localOfDoubled (G := G) A e i k ζ := by
    have := (consistentOffEquivDoubled (G := G) A e).symm_apply_apply ⟨ξ, hξ⟩
    rw [← hd] at this
    exact congrArg Subtype.val this.symm
  subst hξeq
  simp only [hF]
  rw [localOfDoubled_left_e (G := G) A e i k ζ, localOfDoubled_right_e (G := G) A e i k ζ]
  rw [prod_univ_splitAtEdge e
    (fun v => A.component v (localOfDoubled (G := G) A e i k ζ v) (σ v))]
  rw [edgeInsertedLeftLocalConfig_eq_localOfDoubled,
    edgeInsertedRightLocalConfig_eq_localOfDoubled]
  have hmid :
      (∏ v ∈ edgeMiddleVertices e,
          A.component v (localOfDoubled (G := G) A e i k ζ v) (σ v)) =
      ∏ v : {v : V // v ∈ edgeMiddleVertices e},
        A.component v.val (fun ie => edgeComplementValue (G := G) A e ζ v.property ie) (σ v.val) :=
          by
    rw [← Finset.prod_coe_sort (edgeMiddleVertices e)
      (fun v => A.component v (localOfDoubled (G := G) A e i k ζ v) (σ v))]
    refine Finset.prod_congr rfl ?_
    intro v _
    congr 1
    funext ie
    exact (edgeComplementValue_eq_localOfDoubled (G := G) A e i k ζ v ie).symm
  rw [hmid]
  ring

/-- The product over vertices of gauged local tensors, evaluated at a per-vertex
local configuration, expands into a sum over inner local configurations with one
gauge-matrix factor on each incident edge.

This is `prod_gaugeVertex_eq_sum_local` with the outer configuration allowed to
differ at the two endpoints of an edge, as needed when one edge is left open. -/
lemma prod_gaugeVertex_eq_sum_local_open (A : Tensor G d)
    (X : (e : Edge G) → GL (Fin (A.bondDim e)) ℂ)
    (ω : OpenLocalConfig (G := G) A) (σ : V → Fin d) :
    (∏ v : V, gaugeVertex A X v (ω v) (σ v)) =
      ∑ ξ : OpenLocalConfig (G := G) A,
        ∏ v : V,
          (∏ ie : IncidentEdge G v, edgeGaugeAt A X v ie (ω v ie) (ξ v ie)) *
            A.component v (ξ v) (σ v) := by
  classical
  simp_rw [gaugeVertex]
  rw [show
      (∏ v : V,
        ∑ η' : (ie : IncidentEdge G v) → Fin (A.bondDim ie.val),
          (∏ ie : IncidentEdge G v, edgeGaugeAt A X v ie (ω v ie) (η' ie)) *
            A.component v η' (σ v)) =
        ∑ ξ : OpenLocalConfig (G := G) A,
          ∏ v : V,
            (∏ ie : IncidentEdge G v, edgeGaugeAt A X v ie (ω v ie) (ξ v ie)) *
              A.component v (ξ v) (σ v) by
    simpa only [Fintype.piFinset_univ, OpenLocalConfig] using
      (Finset.prod_univ_sum (fun v : V => Finset.univ)
        (fun v η' =>
          (∏ ie : IncidentEdge G v, edgeGaugeAt A X v ie (ω v ie) (η' ie)) *
            A.component v η' (σ v)))]
end PEPS
end TNLean
