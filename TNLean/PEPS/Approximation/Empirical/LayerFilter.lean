/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Empirical.Layer
public import TNLean.PEPS.Approximation.Empirical.CountFilter

/-!
# Polynomial bond for a centered layer filter

Combine count interpolation, the path layer construction and coherent
addition. The bound is linear in the volume and independent of degree.
-/

@[expose] public section

open ManyBody

namespace TNLean.PEPS.Approximation.Empirical

variable {V K : Type*} [Fintype V] [LinearOrder V]
  {G : SimpleGraph V} [DecidableRel G.Adj] (T : PathPartition G K) {q R : ℕ}

omit [DecidableRel G.Adj] in
private theorem term_gate (P : Blocks T q) (z : ℂ) (k : K) :
    gate z (term T P k) = term T (fun i ↦ gate z (P i)) k := by
  simp only [term, gate, placeAlong_add, placeAlong_smul, placeAlong_one]

variable [Fintype K]

omit [LinearOrder V] [DecidableRel G.Adj] in
include T in
theorem blocks_card : Fintype.card K ≤ Fintype.card V := by
  let f (k : K) := T.site ⟨k, ⟨0, T.pos k⟩⟩
  exact Fintype.card_le_of_injective f fun _ _ h ↦ (Sigma.mk.inj (T.site.injective h)).1

/-- One count channel per possible outcome and a bounded path cost per channel. -/
def filterCost (V : Type*) [Fintype V] (q R : ℕ) :=
  (Fintype.card V + 1) * (q * q) ^ (R / 2)

/-- A centered and rescaled layer of idempotents has a polynomial-bond
filter, independent of the degree and the choice of coefficients. -/
theorem filter_bond (hG : G.Connected) (hq : 1 ≤ q) (hR : ∀ k, T.size k ≤ R)
    (P : Blocks T q) (hp : ∀ k, P k * P k = P k) (s a : ℂ) (d : ℕ) :
    OperatorBond G (filterCost V q R) (attenuate (s • (∑ k, term T P k) - a • 1) d) := by
  let L := Finset.univ.toList.map (term T P)
  have hc : ∀ X ∈ L, ∀ Y ∈ L, Commute X Y := by
    intro X hx Y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
    exact commute_term T P i j
  have he : ∀ X ∈ L, X * X = X := by
    intro X hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    rw [term, ← placeAlong_mul, hp]
  obtain ⟨c, h⟩ := attenuate_products hc he s a d
  have hs : L.sum = ∑ k, term T P k := Finset.sum_map_toList _ _
  rw [← hs, h]
  refine (OperatorBond.sum (D := (q * q) ^ (R / 2)) hG c
    (fun j ↦ (L.map (gate (j.val : ℂ))).prod) ?_).mono ?_
  · intro j
    simpa only [L, List.map_map, Function.comp_def, term_gate] using
      layer_bond T hq hR (fun i ↦ gate (j.val : ℂ) (P i))
  · rw [Fintype.card_fin]
    refine Nat.mul_le_mul_right _ (Nat.add_le_add_right ?_ 1)
    simpa [L] using blocks_card T

end TNLean.PEPS.Approximation.Empirical
