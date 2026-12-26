/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Algebra.Kronecker.PiKronecker
public import QICLean.Algebra.SpinCover.Basic
public import TNLean.PEPS.Examples.Cluster.HoneycombCluster

/-!
# The symmetry `Y^{⊗ N}` of the cluster state on a cubic graph

On a graph in which every vertex has three neighbours, the product of all stabilizers
`X_v ∏_{w ∼ v} Z_w` of the cluster state is `Y^{⊗ N}`, so the state is invariant under `Y` at every
site. This applies to the honeycomb lattice. For the block of two neighbouring sites, `Y ⊗ Y` on the
two qubits is the action of `Y` on all four virtual legs.

## References

* arXiv:2011.12127, `Papers/2011.12127/TN-Review-main.tex`, line 1451.
-/

@[expose] public section

open ManyBody (Edge)
open Matrix SpinCover

namespace TNLean.PEPS

section Cubic

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `Y^{⊗ N}` flips every qubit and multiplies by a phase at each site. -/
theorem piKronecker_pauliY_mulVec (ψ : (V → Fin 2) → ℂ) (s : V → Fin 2) :
    (piKronecker (fun _ : V => pauli 1) *ᵥ ψ) s =
      (∏ v, -(Complex.I * (-1) ^ (s v).val)) * ψ (fun v => s v + 1) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun v => s v + 1)]
  · congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    beta_reduce
    generalize s v = x
    fin_cases x <;> simp
  · intro t _ ht
    obtain ⟨v, hv⟩ := Function.ne_iff.1 ht
    rw [piKronecker_apply, Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
    generalize s v = x at hv
    generalize t v = y at hv
    fin_cases x <;> fin_cases y <;> simp_all
  · simp

/-- **The cluster state on a cubic graph is invariant under `Y` at every site.**
Source: arXiv:2011.12127, line 1451. -/
theorem piKronecker_pauliY_mulVec_graphCircuitSign (hG : ∀ v, G.degree v = 3) :
    piKronecker (fun _ : V => pauli 1) *ᵥ
        graphCircuitSign (fun e : Edge G => e.val.1) (fun e => e.val.2) =
      graphCircuitSign (fun e : Edge G => e.val.1) (fun e => e.val.2) := by
  funext s
  -- the phase at a site is distributed over its three bonds
  have h1 : ∏ v, -(Complex.I * (-1) ^ (s v).val) =
      ∏ v, ∏ _ie : IncidentEdge G v, Complex.I * (-1 : ℂ) ^ (s v).val := by
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Finset.prod_const, Finset.card_univ, card_incidentEdge, hG]
    generalize s v = x
    fin_cases x <;> simp [pow_succ]
  rw [piKronecker_pauliY_mulVec, h1,
    prod_incidentEdge_eq_prod_edge G (fun v _ => Complex.I * (-1 : ℂ) ^ (s v).val),
    graphCircuitSign, graphCircuitSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  generalize s e.val.1 = x
  generalize s e.val.2 = y
  fin_cases x <;> fin_cases y <;> simp

/-- Applying the stabilizers of a list of distinct vertices flips these vertices and multiplies by
a sign that does not depend on the state. -/
private theorem exists_foldr_graphStabilizer (l : List V) (hl : l.Nodup) :
    ∃ f : (V → Fin 2) → ℂ, ∀ (ψ : (V → Fin 2) → ℂ) (s : V → Fin 2),
      l.foldr (graphStabilizer (fun e : Edge G => e.val.1) (fun e => e.val.2)) ψ s =
        f s * ψ (fun v => if v ∈ l then s v + 1 else s v) := by
  induction l with
  | nil => exact ⟨1, fun ψ s => by simp⟩
  | cons w l ih =>
    obtain ⟨hw, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨f, hf⟩ := ih hl
    refine ⟨fun s => graphNeighborSign (fun e : Edge G => e.val.1) (fun e => e.val.2) w s *
      f (graphFlip w s), fun ψ s => ?_⟩
    rw [List.foldr_cons, graphStabilizer, hf, mul_assoc]
    congr 3
    funext v
    by_cases hv : v = w
    · subst hv; simp [graphFlip, hw]
    · simp [graphFlip, hv]

/-- **`Y^{⊗ N}` is the product of all stabilizers** of the cluster state on a cubic graph, taken in
any order. Source: arXiv:2011.12127, line 1451. -/
theorem foldr_graphStabilizer_eq_piKronecker_pauliY (hG : ∀ v, G.degree v = 3) (l : List V)
    (hl : l.Nodup) (hmem : ∀ v, v ∈ l) (ψ : (V → Fin 2) → ℂ) :
    l.foldr (graphStabilizer (fun e : Edge G => e.val.1) (fun e => e.val.2)) ψ =
      piKronecker (fun _ : V => pauli 1) *ᵥ ψ := by
  obtain ⟨f, hf⟩ := exists_foldr_graphStabilizer (G := G) l hl
  simp only [hmem, ite_true] at hf
  funext s
  rw [hf, piKronecker_pauliY_mulVec]
  congr 1
  -- both operators fix the cluster state, whose coefficients do not vanish
  set C := graphCircuitSign (fun e : Edge G => e.val.1) (fun e => e.val.2) with hC
  have h1 : ∀ l : List V, l.foldr
      (graphStabilizer (fun e : Edge G => e.val.1) (fun e => e.val.2)) C = C := fun l => by
    induction l with
    | nil => rfl
    | cons w l ih =>
      rw [List.foldr_cons, ih, graphStabilizer_graphCircuitSign _ _ fun e => e.property.1.ne]
  have h2 := congrFun (piKronecker_pauliY_mulVec_graphCircuitSign hG) s
  rw [← hC, piKronecker_pauliY_mulVec] at h2
  have h3 : C (fun v => s v + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun e _ => pow_ne_zero _ (by norm_num)
  exact mul_right_cancel₀ h3 (((hf C s).symm.trans (congrFun (h1 l) s)).trans h2.symm)

end Cubic

/-- **The honeycomb cluster state has the global symmetry `Y^{⊗ N}`.**
Source: arXiv:2011.12127, line 1451. -/
theorem piKronecker_pauliY_mulVec_honeycombClusterPEPS (width height : ℕ) [NeZero width]
    [NeZero height] [Fact (1 < width)] [Fact (1 < height)] [Fact (Even height)]
    [Fact (2 < width)] :
    piKronecker (fun _ : TorusVertex width height => pauli 1) *ᵥ
        stateCoeff (honeycombClusterPEPS width height) =
      stateCoeff (honeycombClusterPEPS width height) := by
  have h : stateCoeff (honeycombClusterPEPS width height) =
      (Complex.invSqrtTwo ^ Fintype.card (Edge (honeycombGraph width height)) : ℂ) •
        graphCircuitSign (fun e : Edge (honeycombGraph width height) => e.val.1)
          (fun e => e.val.2) :=
    funext fun σ => stateCoeff_graphStatePEPS _ σ
  rw [h, Matrix.mulVec_smul,
    piKronecker_pauliY_mulVec_graphCircuitSign (honeycombGraph_degree width height)]

/-- The block of two neighbouring sites `s`, `t` of the honeycomb cluster state: two copy tensors
joined by a Hadamard matrix, with outer legs `a`, `b` at the first site and `c`, `d` at the second,
and with the Hadamard matrices of the bonds `c` and `d` absorbed. All blocks are equal, and a bond
joins a leg of the first kind to one of the second. Source: arXiv:2011.12127, line 1451. -/
noncomputable def honeycombPairTensor (s t a b c d : Fin 2) : ℂ :=
  if a = s ∧ b = s then hadamardEntry s t * hadamardEntry t c * hadamardEntry t d else 0

/-- **`Y ⊗ Y` on the two qubits of a block is `Y` on its four virtual legs.**
Source: arXiv:2011.12127, line 1451. -/
theorem honeycombPairTensor_pauliY (s t a b c d : Fin 2) :
    ∑ s', ∑ t', pauli 1 s s' * pauli 1 t t' * honeycombPairTensor s' t' a b c d =
      ∑ a', ∑ b', ∑ c', ∑ d', honeycombPairTensor s t a' b' c' d' *
        (pauli 1 a' a * pauli 1 b' b * pauli 1 c' c * pauli 1 d' d) := by
  fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [honeycombPairTensor, hadamardEntry, Fin.sum_univ_two]

end TNLean.PEPS
