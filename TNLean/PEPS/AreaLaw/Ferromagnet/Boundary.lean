/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Sites.GraphBoundary
public import QICLean.ManyBody.Dynamics.GraphGrowth

/-!
# Summing decaying threshold correlations across an arbitrary cut

A crossing pair lies near an inside endpoint of the boundary. The two
exponential sums about this endpoint are bounded separately by polynomial
growth. See `docs/new-results/ferromagnetic-mtp2-area-law.md`, §3.
-/

@[expose] public section

open Finset Real SimpleGraph

namespace ManyBody.Ferromagnet

variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [Fintype κ]
  {G : SimpleGraph V} {A : Finset V}

omit [DecidableEq V] in
private theorem inner_card_le (G : SimpleGraph V) (A : Finset V) :
    (innerBoundary G A).card ≤ (edgeBoundary G A).card := by
  classical
  have hex (x : V) : ∃ y, x ∈ innerBoundary G A → y ∉ A ∧ G.Adj x y := by
    by_cases h : x ∈ innerBoundary G A
    · obtain ⟨y, hy, hxy⟩ := (mem_innerBoundary.mp h).2
      exact ⟨y, fun _ ↦ ⟨hy, hxy⟩⟩
    · exact ⟨x, fun hx ↦ (h hx).elim⟩
  choose f hf using hex
  refine card_le_card_of_injOn (fun x ↦ s(x, f x)) ?_ ?_
  · intro x hx
    exact mk_mem_edgeBoundary_iff.mpr ⟨(hf x hx).2,
      Or.inl ⟨(mem_innerBoundary.mp hx).1, (hf x hx).1⟩⟩
  · intro x hx y hy he
    rcases Sym2.eq_iff.mp he with he | he
    · exact he.1
    · exact ((hf y hy).1 (he.1 ▸ (mem_innerBoundary.mp hx).1)).elim

omit [DecidableEq V] in
private theorem exp_cross_le (hG : G.Connected) {x y : V} (hx : x ∈ A) (hy : y ∉ A)
    {c : ℝ} (hc : 0 < c) :
    exp (-(c * G.dist x y)) ≤ ∑ z ∈ innerBoundary G A,
      exp (-(c / 3 * G.dist z x)) * exp (-(c / 3 * G.dist z y)) := by
  obtain ⟨z, w, hz, hw, he, hdist⟩ := exists_edgeBoundary_near (G := G) hx hy
    ((hG x y).coe_dist_eq_edist.ge)
  have hz' : z ∈ innerBoundary G A :=
    mem_innerBoundary.mpr ⟨hz, w, hw, (mk_mem_edgeBoundary_iff.mp he).1⟩
  refine le_trans ?_ (single_le_sum (f := fun z ↦ exp (-(c / 3 * G.dist z x)) *
    exp (-(c / 3 * G.dist z y))) (fun _ _ ↦ by positivity) hz')
  rw [← Real.exp_add, Real.exp_le_exp]
  have hz₁ : G.dist z x ≤ G.dist x y := by
    rw [SimpleGraph.dist_comm]
    exact_mod_cast (natCast_dist_le_edist.trans hdist)
  have hz₂ : G.dist z y ≤ G.dist z x + G.dist x y := hG.dist_triangle
  have hs : (G.dist z x : ℝ) + G.dist z y ≤ 3 * (G.dist x y : ℝ) := by
    exact_mod_cast (show G.dist z x + G.dist z y ≤ 3 * G.dist x y by omega)
  nlinarith [mul_le_mul_of_nonneg_left hs hc.le]

private theorem threshold_sum_le (hG : G.Connected) (a : ι → V) (q : ℕ)
    (ha : ∀ x, (univ.filter fun i ↦ a i = x).card ≤ q) (z : V)
    (Kg : ℝ) (kg : ℕ) (hGrowth : ∀ d : ℕ,
      ((univ.filter fun y ↦ G.edist z y = d).card : ℝ) ≤ Kg * ((d : ℝ) + 1) ^ kg)
    {c : ℝ} (hc : 0 < c) :
    ∑ i, exp (-(c * G.dist z (a i))) ≤ q * (Kg * shellSumConst c kg) := by
  have hn (i : ι) : G.edist z (a i) ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hG _ _)
  have H := sum_weight_mul_exp_neg_edist_le G a (fun _ ↦ 1) (fun _ ↦ zero_le_one) q
    (by intro x; simpa using ha x) z Kg kg hGrowth hc
  simpa [hn, SimpleGraph.dist] using H

/-- At most $q$ thresholds occur per site on either side. The bound is
uniform over the cut and uses the ordinary unoriented graph edge boundary. -/
theorem sum_exp_cross_le (hG : G.Connected) (A : Finset V) (a : ι → V) (b : κ → V)
    (ha : ∀ i, a i ∈ A) (hb : ∀ j, b j ∉ A) (q : ℕ)
    (hqa : ∀ x, (univ.filter fun i ↦ a i = x).card ≤ q)
    (hqb : ∀ x, (univ.filter fun j ↦ b j = x).card ≤ q)
    (Kg : ℝ) (kg : ℕ) (hGrowth : ∀ z (d : ℕ),
      ((univ.filter fun y ↦ G.edist z y = d).card : ℝ) ≤ Kg * ((d : ℝ) + 1) ^ kg)
    {c : ℝ} (hc : 0 < c) :
    ∑ i, ∑ j, exp (-(c * G.dist (a i) (b j))) ≤
      (edgeBoundary G A).card * (q * (Kg * shellSumConst (c / 3) kg)) ^ 2 := by
  let f (z x : V) := exp (-(c / 3 * G.dist z x))
  let C := q * (Kg * shellSumConst (c / 3) kg)
  calc
    _ ≤ ∑ i, ∑ j, ∑ z ∈ innerBoundary G A, f z (a i) * f z (b j) :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ exp_cross_le hG (ha i) (hb j) hc
    _ = ∑ z ∈ innerBoundary G A, (∑ i, f z (a i)) * ∑ j, f z (b j) := by
      simp only [sum_mul]
      simp only [mul_sum]
      rw [sum_comm (s := innerBoundary G A)]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm]
    _ ≤ ∑ _z ∈ innerBoundary G A, C ^ 2 := by
      refine sum_le_sum fun z _ ↦ ?_
      have h₁ := threshold_sum_le hG a q hqa z Kg kg (hGrowth z) (by positivity : 0 < c / 3)
      have h₂ := threshold_sum_le hG b q hqb z Kg kg (hGrowth z) (by positivity : 0 < c / 3)
      rw [sq]
      exact mul_le_mul h₁ h₂ (sum_nonneg fun _ _ ↦ (exp_pos _).le)
        ((sum_nonneg fun _ _ ↦ (exp_pos _).le).trans h₁)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast inner_card_le G A) (sq_nonneg C)

end ManyBody.Ferromagnet
