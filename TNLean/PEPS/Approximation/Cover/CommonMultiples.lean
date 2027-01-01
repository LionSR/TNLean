/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.EnergyIteration
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# One limit from comparisons with each fixed multiple

The exponential rate is needed for doubling alone. To identify the
limits of two sequences of doublings, compare both to a common multiple.
No threshold or constant is required to be uniform in the multiplier.
-/

@[expose] public section

open Filter Topology

namespace TNLean.PEPS.TorusCover

variable {X : Type*} [PseudoMetricSpace X] {f : ℕ → X} {r : ℝ}

/-- Compare two fixed bases after the same number of doublings. -/
theorem common_multiple_limit
    (h : ∀ k : ℕ, 2 ≤ k → Tendsto (fun n ↦ dist (f n) (f (k * n))) atTop (𝓝 0))
    {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Tendsto (fun j ↦ dist (f (doubleSide n j)) (f (doubleSide m j))) atTop (𝓝 0) := by
  have h₁ := (h m hm).comp (doubleSide_tendsto (n := n) (by omega))
  have h₂ := (h n hn).comp (doubleSide_tendsto (n := m) (by omega))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using h₁.add h₂) (fun _ ↦ dist_nonneg) ?_
  intro j
  simp only [Function.comp_apply]
  rw [show n * doubleSide m j = m * doubleSide n j by unfold doubleSide; ring,
    dist_comm (f (doubleSide m j))]
  exact dist_triangle _ _ _

private theorem doubling_tail (h0 : 0 ≤ r) {N : ℕ}
    (hs : ∀ n ≥ N, dist (f n) (f (2 * n)) ≤ r ^ n ∧ r ^ n ≤ 1 / 2)
    (j : ℕ) : ∀ n ≥ N, dist (f n) (f (doubleSide n j)) ≤ 2 * r ^ n := by
  induction j with
  | zero =>
    intro n _
    simp only [doubleSide, pow_zero, one_mul, dist_self]
    positivity
  | succ j ih =>
    intro n hn
    have he : doubleSide n (j + 1) = doubleSide (2 * n) j := by
      unfold doubleSide
      rw [pow_succ, mul_assoc]
    rw [he]
    refine (dist_triangle _ (f (2 * n)) _).trans
      ((add_le_add (hs n hn).1 (ih (2 * n) (by omega))).trans ?_)
    rw [two_mul n, pow_add]
    nlinarith [mul_le_mul_of_nonneg_left (hs n hn).2 (pow_nonneg h0 n)]

/-- Comparison with all fixed multiples eliminates the dependence on the
initial size. The same r works in the final estimate. -/
theorem common_limit [CompleteSpace X] (h0 : 0 ≤ r) (h1 : r < 1)
    (hd : ∀ᶠ n in atTop, dist (f n) (f (2 * n)) ≤ r ^ n)
    (h : ∀ k : ℕ, 2 ≤ k → Tendsto (fun n ↦ dist (f n) (f (k * n))) atTop (𝓝 0)) :
    ∃ x, Tendsto f atTop (𝓝 x) ∧ ∀ᶠ n in atTop, dist (f n) x ≤ 2 * r ^ n := by
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hd.and
    (hr.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  let m := max N 2
  have hm : 2 ≤ m := le_max_right _ _
  have ht : Tendsto (fun n ↦ 2 * r ^ n) atTop (𝓝 0) := by
    simpa using hr.const_mul 2
  have hc : CauchySeq (fun j ↦ f (doubleSide m j)) := by
    apply cauchySeq_of_le_tendsto_0' _ _ (ht.comp (doubleSide_tendsto (n := m) (by omega)))
    intro i j hij
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [show doubleSide m (i + k) = doubleSide (doubleSide m i) k by
      unfold doubleSide; rw [add_comm, pow_add, mul_assoc]]
    exact doubling_tail h0 hN k _ ((le_max_left _ _).trans (le_doubleSide m i))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  have hb : ∀ᶠ n in atTop, dist (f n) x ≤ 2 * r ^ n := by
    filter_upwards [eventually_ge_atTop m] with n hn
    have he := common_multiple_limit h (hm.trans hn) hm
    have hh := tendsto_const_nhds (x := 2 * r ^ n) (f := atTop (α := ℕ))
    have hh' := (hh.add he).add (tendsto_iff_dist_tendsto_zero.mp hx)
    rw [add_zero, add_zero] at hh'
    apply ge_of_tendsto hh'
    exact Eventually.of_forall fun j ↦
      (dist_triangle4 _ (f (doubleSide n j)) (f (doubleSide m j)) _).trans
        (by gcongr; exact doubling_tail h0 hN j n ((le_max_left _ _).trans hn))
  exact ⟨x, tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ ↦ dist_nonneg) hb), hb⟩

end TNLean.PEPS.TorusCover
