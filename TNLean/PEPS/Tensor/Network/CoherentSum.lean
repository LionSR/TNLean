/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TNLean.PEPS.Tensor.Network.Defs
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Coherent sums of PEPS on a connected graph

A virtual edge carries a branch label together with an index of the corresponding bond. At a
vertex only terms for which all incident labels agree contribute. Connectivity makes every
surviving branch label constant. A single root carries the complex amplitude of that branch.
The physical alphabet stays the same, and each new bond dimension is the sum of the old ones.
At an isolated root the local sum is the ordinary sum of one-site tensors.
-/

@[expose] public section

open ManyBody (Edge)
open scoped BigOperators

namespace TNLean.PEPS.Tensor

variable {V I : Type*} [Fintype V] [LinearOrder V] [Fintype I]
  {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

noncomputable section

/-- The bond labels of a coherent sum: a branch together with a bond label of that branch. -/
abbrev CoherentBond (A : I → Tensor G d) (e : Edge G) := Σ i, Fin ((A i).bondDim e)

/-- An enumeration of the bond labels of a coherent sum. -/
def coherentBondEquiv (A : I → Tensor G d) (e : Edge G) :
    CoherentBond A e ≃ Fin (∑ i, (A i).bondDim e) :=
  Fintype.equivFinOfCardEq (by simp [CoherentBond, Fintype.card_sigma])

open Classical in
/-- The contribution of branch `i` to the tensor at `v`; the coefficient `c i` is placed at the
root. -/
def branchEntry (A : I → Tensor G d) (c : I → ℂ) (root v : V)
    (η : (e : IncidentEdge G v) → CoherentBond A e.val) (s : Fin d) (i : I) : ℂ :=
  if h : ∀ e, (η e).1 = i then
    (if v = root then c i else 1) *
      (A i).component v (fun e ↦ Fin.cast (congrArg (fun j ↦ (A j).bondDim e.val) (h e)) (η e).2) s
  else 0

/-- A weighted coherent sum using the direct sum of the branch bond spaces on each edge. -/
def coherentSum (A : I → Tensor G d) (c : I → ℂ) (root : V) : Tensor G d where
  bondDim e := ∑ i, (A i).bondDim e
  component v η s :=
    ∑ i, branchEntry A c root v (fun e ↦ (coherentBondEquiv A e.val).symm (η e)) s i

@[simp] theorem bondDim_coherentSum (A : I → Tensor G d) (c : I → ℂ) (root : V) (e : Edge G) :
    (coherentSum A c root).bondDim e = ∑ i, (A i).bondDim e := rfl

omit [Fintype V] [Fintype I] in
private theorem constant_of_compatible (hG : G.Preconnected) (A : I → Tensor G d)
    (η : (e : Edge G) → CoherentBond A e) (l : V → I)
    (h : ∀ v (e : IncidentEdge G v), (η e.val).1 = l v) (u v : V) : l u = l v := by
  apply Relation.reflTransGen_le_of_equivalence_of_le (Setoid.ker l).iseqv _ u v
    ((SimpleGraph.reachable_iff_reflTransGen u v).mp (hG u v))
  intro x y hxy
  let e := ManyBody.Edge.ofAdj hxy
  rcases ManyBody.Edge.ofAdj_endpoints hxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact (h x ⟨e, Or.inl hx⟩).symm.trans (h y ⟨e, Or.inr hy⟩)
  · exact (h x ⟨e, Or.inr hx⟩).symm.trans (h y ⟨e, Or.inl hy⟩)

/-- On a connected graph the contraction has exactly the specified amplitudes, including when
one or more of the original bonds have dimension zero. -/
theorem stateCoeff_coherentSum (hG : G.Preconnected) (A : I → Tensor G d) (c : I → ℂ)
    (root : V) (σ : V → Fin d) :
    stateCoeff (coherentSum A c root) σ = ∑ i, c i * stateCoeff (A i) σ := by
  classical
  let entry (η : (e : Edge G) → CoherentBond A e) (l : V → I) :=
    ∏ v, branchEntry A c root v (fun e ↦ η e.val) (σ v) (l v)
  let encode (i : I) (γ : VirtualConfig (A i)) (e : Edge G) : CoherentBond A e := ⟨i, γ e⟩
  calc
    stateCoeff (coherentSum A c root) σ = ∑ η, ∑ l, entry η l := by
      unfold stateCoeff
      apply Fintype.sum_equiv (Equiv.piCongrRight (coherentBondEquiv A)).symm
      intro η
      exact Fintype.prod_sum _
    _ = ∑ l, ∑ η, entry η l := Finset.sum_comm
    _ = ∑ i, c i * stateCoeff (A i) σ := by
      symm
      refine Fintype.sum_of_injective (fun (i : I) (_ : V) ↦ i)
        (fun i j h ↦ congrFun h root) _ _ ?_ ?_
      · intro l hl
        apply Finset.sum_eq_zero
        intro η _
        by_contra hn
        have hc (v : V) : ∀ e : IncidentEdge G v, (η e.val).1 = l v := by
          by_contra h
          exact (Finset.prod_ne_zero_iff.mp hn v (Finset.mem_univ v)) (dite_eq_right h)
        exact hl ⟨l root, funext (constant_of_compatible hG A η l hc root)⟩
      · intro i
        rw [stateCoeff, Finset.mul_sum]
        refine Fintype.sum_of_injective (encode i)
          (fun x y h ↦ funext fun e ↦ Fin.ext
            (congrArg (fun z : CoherentBond A e ↦ z.2.val) (congrFun h e))) _ _ ?_ ?_
        · intro η hη
          by_contra hn
          have ht (e : Edge G) : (η e).1 = i := by
            by_contra h
            have hx : ¬ ∀ ie : IncidentEdge G e.val.1, (η ie.val).1 = i :=
              fun hall ↦ h (hall ⟨e, Or.inl rfl⟩)
            exact (Finset.prod_ne_zero_iff.mp hn e.val.1 (Finset.mem_univ _)) (dite_eq_right hx)
          refine hη ⟨fun e ↦ Fin.cast (congrArg (fun j ↦ (A j).bondDim e) (ht e)) (η e).2, ?_⟩
          funext e
          apply Sigma.ext (ht e).symm
          exact (Fin.heq_ext_iff (congrArg (fun j ↦ (A j).bondDim e) (ht e).symm)).mpr rfl
        · intro γ
          simp only [entry, branchEntry, encode, implies_true, dite_true, Fin.cast_refl, id_eq,
            Finset.prod_mul_distrib, Fintype.prod_ite_eq']

end

end TNLean.PEPS.Tensor
