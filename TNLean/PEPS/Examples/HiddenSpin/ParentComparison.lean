/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.CanonicalGap
public import TNLean.PEPS.Examples.HiddenSpin.LocalMoves

/-!
# An upper comparison for every exact unique parent

A lower bound δ on the gap of an arbitrary local Hamiltonian with precisely the PEPS
ground line transfers, up to a constant, to the canonical nearest-neighbor parent.
The constant depends only on the alphabet, interaction sizes, squared local condition
numbers and total strength incident to each internal edge.
-/

@[expose] public section

noncomputable section

open ManyBody Matrix
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

namespace TNLean.PEPS.HiddenSpin

variable {V α : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {q d : ℕ} [Fintype α]
  (L : (v : V) → (IncidentEdge G v → Fin q) ≃ Fin d)
  (w : (v : V) → (IncidentEdge G v → Fin q) → α → ℝ)

variable {w} [Nonempty α] [NeZero q] (hw : ∀ v t a, 0 < w v t a)
  {κ : ℝ} (hκ : 1 ≤ κ)
  (hcond : ∀ v t s, (∑ a, w v t a) ≤ κ * ∑ a, w v s a)
  {ι : Type*} [Fintype ι] {S : ι → Finset V}
  (Φ : Interaction (fun _ : V ↦ Fin d) S) {E δ : ℝ}
  (hH : Φ.hamiltonian.IsHermitian) (hgap : IsGapped Φ.hamiltonian E δ)
  (hline : groundSpace Φ.hamiltonian E =
    Submodule.span ℂ {WithLp.toLp 2 (stateCoeff (tensor L w))})
  {k : ℕ} (hk : ∀ i, (S i).card ≤ k)

/-- Only terms containing both ends can change a matched edge. -/
def edgeLoad (Φ : Interaction (fun _ : V ↦ Fin d) S) (e : Edge G) : ℝ :=
  ∑ i, if e ∈ internal G (S i) then ‖Φ.term i‖ else 0

/-- Uniform constant for a k-site term with squared local condition numbers at most κ. -/
def comparisonCost (q k : ℕ) (κ : ℝ) : ℝ := blockCost q (k ^ 2) (κ ^ k)

theorem comparisonCost_pos {q k : ℕ} [NeZero q] (hk : 0 < k) {κ : ℝ} (hκ : 1 ≤ κ) :
    0 < comparisonCost q k κ := by
  have : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hq : 0 < q := NeZero.pos q
  unfold comparisonCost blockCost
  positivity

include hw hκ hcond hH hgap hline hk in
/-- **Weighted comparison.** The gap is tested against the rate-one bond forms with
each edge weighted by the strength of the terms that can change it. -/
theorem gap_le_weighted_edge_energy (f : (Edge G → Fin q) → ℂ)
    (hf : (∑ t, (edgeWeight w t : ℂ) * f t) = 0) :
    2 * (δ * ∑ t, edgeWeight w t * ‖f t‖ ^ 2) ≤
      comparisonCost q k κ * ∑ e : Edge G, edgeLoad Φ e * siteEnergy (edgeWeight w) f e := by
  refine (gap_mul_le_moves L hw Φ hH hgap hline f hf).trans ?_
  let D := siteEnergy (edgeWeight w) f
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ
  calc
    _ ≤ ∑ i, ‖Φ.term i‖ * (comparisonCost q k κ * ∑ e ∈ internal G (S i), D e) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      exact block_energy_le f (internal G (S i)) (edgeWeight_pos hw) (pow_nonneg hκ0 k)
        (edgeWeight_le_of_fiber hw hκ hcond _ (hk i)) ((card_internal_le _).trans
          (Nat.pow_le_pow_left (hk i) _))
    _ = _ := by
      simp only [edgeLoad, internal, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      simp [D, ite_mul, mul_ite, mul_left_comm]

include hw hκ hcond hH hgap hline hk in
/-- **Arbitrary exact parent compared with the canonical one.** A uniform upper bound
J on the strength of terms containing any edge and a k-site size bound suffice.
No commutation, positivity, sign, or termwise ground-state hypothesis is imposed. -/
theorem canonicalParent_isGapped_of_exact (hG : ∀ v, ∃ z, G.Adj v z)
    (hq : 2 ≤ q) (e : Edge G) (hk0 : 0 < k) {J : ℝ} (hJ : 0 < J)
    (hload : ∀ j : Edge G, edgeLoad Φ j ≤ J) :
    IsGapped (canonicalParent (tensor L w)) 0 (2 * δ / (comparisonCost q k κ * J)) := by
  rw [canonicalParent_isGapped_iff L hw hG hq e]
  intro f hf
  have hc := comparisonCost_pos (q := q) hk0 hκ
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hc hJ), mul_assoc]
  refine (gap_le_weighted_edge_energy L hw hκ hcond Φ hH hgap hline hk f hf).trans ?_
  rw [mul_comm _ (comparisonCost _ _ _ * J), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (hload j) (siteEnergy_nonneg f (edgeWeight_pos hw) j)

end TNLean.PEPS.HiddenSpin
