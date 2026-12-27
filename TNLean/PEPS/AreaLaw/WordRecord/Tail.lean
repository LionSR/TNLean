/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.Ramp
public import TNLean.PEPS.AreaLaw.WordRecord.Witness

/-!
# Exponential Schmidt approximation under bounded changes

Start just above twice the mean cost. A ramp whose height is of order
the square root of the total contact strength halves the tail at each
step. For an area-sized mean and total strength in three dimensions,
a linear number of steps keeps the cutoff of order the area.
See §4 of `docs/new-results/word-record-area-law.md`.
-/

@[expose] public section

open Finset Matrix ManyBody
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace WordRecord

variable {X Y α I J : Type*} [Fintype X] [Fintype Y] {Ω : EuclideanSpace ℂ (X × Y)}

private theorem tail_le (m : X → ℕ) (hΩ : ‖Ω‖ = 1) (a D : ℕ) (B C : ℝ)
    (hmean : 2 * (∑ x, mass Ω x * m x) ≤ a + (1 : ℝ))
    (hC : 0 < C) (hB : 4 * B ≤ C)
    (hstep : ∀ t, C * (∑ x with m x ≤ t, mass Ω x) * (∑ x with t + D < m x, mass Ω x) ≤
      B * (∑ x with t < m x, mass Ω x)) (k : ℕ) :
    (∑ x with a + k * D < m x, mass Ω x) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  let T (t : ℕ) := ∑ x with t < m x, mass Ω x
  have hn (t) : 0 ≤ T t := sum_nonneg fun x _ ↦ mass_nonneg Ω x
  have half (t : ℕ) (ht : a ≤ t) : T t ≤ 1 / 2 := by
    have hu : T t * ((a : ℝ) + 1) ≤ ∑ x, mass Ω x * m x := by
      unfold T
      rw [sum_mul, sum_filter]
      refine sum_le_sum fun x _ ↦ ?_
      split
      · next h =>
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht.trans_lt h) (mass_nonneg Ω x)
      · exact mul_nonneg (mass_nonneg Ω x) (by positivity)
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < a + 1 by positivity)
    linarith only [hu, hmean]
  have next (t : ℕ) (ht : a ≤ t) : T (t + D) ≤ T t * (1 / 2) := by
    have he : (∑ x with m x ≤ t, mass Ω x) + T t = 1 := by
      simpa only [not_le, T, mass_sum hΩ] using
        sum_filter_add_sum_filter_not univ (fun x ↦ m x ≤ t) (mass Ω)
    have hlow : 1 / 2 ≤ ∑ x with m x ≤ t, mass Ω x := by linarith only [he, half t ht]
    have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow hC.le)
      (hn (t + D))).trans (hstep t)
    apply le_of_mul_le_mul_left _ hC
    linarith only [h, mul_le_mul_of_nonneg_right hB (hn t)]
  change T (a + k * D) ≤ _
  induction k with
  | zero => simpa using half a le_rfl
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ _ (k + 1)]
    exact (next _ (Nat.le_add_right _ _)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

variable [Fintype I]

omit [Fintype X] in
private theorem cost_dist_le (w : X → I → List α) (c : I → List α) (x y : X) :
    Nat.dist (∑ i, dist (c i) (w x i)) (∑ i, dist (c i) (w y i)) ≤
      ∑ i, dist (w x i) (w y i) := by
  have tri (u v : X) : (∑ i, dist (c i) (w u i)) ≤
      (∑ i, dist (c i) (w v i)) + ∑ i, dist (w u i) (w v i) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [dist_comm (w u i) (w v i)]
    exact dist_triangle _ _ _
  have hx := tri x y
  have hy := tri y x
  simp_rw [dist_comm (w y _) (w x _)] at hy
  unfold Nat.dist
  omega

variable [DecidableEq X] [DecidableEq Y] [Fintype α] [DecidableEq α] [Fintype J]
  {H : Matrix (X × Y) (X × Y) ℂ} {E Δ : ℝ} {F : ℕ}
  {A : J → Matrix (X × Y) (X × Y) ℂ}

/-- For fixed total edit width `W`, a cutoff `a` just above twice the mean and
sufficient ramp height `L`, each additional `W + L` units of allowed cost halve
the upper bound on the discarded Schmidt weight. -/
theorem exists_witness_of_contacts (hH : H.IsHermitian) (hΩ : ‖Ω‖ = 1)
    (hg : IsGapped H E Δ) (hl : groundSpace H E = Submodule.span ℂ {Ω}) (hΔ : 0 < Δ)
    (w : X → I → List α)
    (hf : ∀ v, (univ.filter fun x ↦ 0 < mass Ω x ∧ w x = v).card ≤ F)
    (hbulk : ∀ x, toEuclideanLin (H - ∑ j, A j) (component Ω id x) = 0)
    (r : I → J → ℕ)
    (hm : ∀ i j x y, r i j < dist (w x i) (w y i) →
      (⟪component Ω id x, toEuclideanLin (A j) (component Ω id y)⟫_ℂ).re = 0)
    (W a L k : ℕ) (hw : ∀ j, ∑ i, r i j ≤ W)
    (ha : 18 * (∑ i, editCost H Δ Ω (fun x ↦ w x i)) ≤ a + (1 : ℝ))
    (hL : 0 < L)
    (hsize : 4 * ((∑ j, ‖A j‖) * (2 * W + 1 : ℝ) * (W : ℝ) ^ 2) ≤ Δ * (L : ℝ) ^ 2) :
    let M := a + k * (W + L)
    ∃ V : EuclideanSpace ℂ (X × Y), ‖V‖ = 1 ∧
      schmidtRank V.ofLp ≤
        F * (M + Fintype.card I).choose (Fintype.card I) * (2 * (Fintype.card α + 1)) ^ M ∧
      1 - (1 / 2 : ℝ) ^ (k + 1) ≤ ‖⟪Ω, V⟫_ℂ‖ ^ 2 := by
  choose c hc using fun i ↦ exists_center_of_gap hH hΩ hg hl hΔ (fun x ↦ w x i)
  let m (x : X) := ∑ i, dist (c i) (w x i)
  have hmean : 2 * (∑ x, mass Ω x * m x) ≤ a + (1 : ℝ) := by
    have hu := sum_le_sum (s := univ) (fun i _ ↦ hc i)
    rw [← mul_sum] at hu
    simp only [m, Nat.cast_sum, mul_sum _ _ (mass Ω _)]
    rw [sum_comm]
    linarith only [hu, ha]
  have hchange (j : J) (u v : Set.range m) (h : W < Nat.dist u.val v.val) :
      (⟪component Ω (Set.rangeFactorization m) u,
        toEuclideanLin (A j) (component Ω (Set.rangeFactorization m) v)⟫_ℂ).re = 0 := by
    refine component_zero _ _ _ _ fun x y hx hy ↦ ?_
    by_contra hn
    have hs : ∑ i, dist (w x i) (w y i) ≤ W := (sum_le_sum
      fun i _ ↦ le_of_not_gt fun h' ↦ hn (hm i j x y h')).trans (hw j)
    subst u v
    exact h.not_ge ((cost_dist_le w c x y).trans hs)
  have ht := tail_le m hΩ a (W + L) _ _ hmean (by positivity : 0 < Δ * (L : ℝ) ^ 2)
    hsize (fun t ↦ by
      rw [← Nat.add_assoc]
      exact ramp_le hH hΩ hg hl hΔ m A W
        (fun u v _ ↦ component_contacts hbulk _ u v) hchange t L) k
  obtain ⟨V, hV, hr, hv⟩ := exists_witness hΩ w hf c _ (ht.trans_lt
    (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)))
  exact ⟨V, hV, hr, hv.symm ▸ sub_le_sub_left ht 1⟩

end WordRecord
