/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.ProjectorFactorization.IntervalCount
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Exponential weights of finite unions of intervals

Project estimates for the propagation step of Hastings, arXiv:0705.2024v4,
lines 96–112. A site weight gives one prefactor per site for a small source
and at most two geometric sums per interval for a large one.
-/

@[expose] public section

open Finset Real

namespace ManyBody

variable {L : ℕ} {Y S : Finset (Fin L)} {μ d : ℝ}

/-- Exponential of minus the distance to the target, zero for an empty target. -/
noncomputable def siteDecay (Y : Finset (Fin L)) (μ : ℝ) (i : Fin L) : ℝ :=
  if h : Y.Nonempty then Y.sup' h (fun j ↦ exp (-μ * Nat.dist i.val j.val)) else 0

/-- An individual target gives a lower bound on the weight. -/
theorem exp_le_siteDecay (i : Fin L) {j : Fin L} (hj : j ∈ Y) (μ : ℝ) :
    exp (-μ * Nat.dist i.val j.val) ≤ siteDecay Y μ i := by
  rw [siteDecay, dite_eq_left (show Y.Nonempty from ⟨j, hj⟩)]
  exact le_sup' (fun k : Fin L ↦ exp (-μ * Nat.dist i.val k.val)) hj

/-- The site weight dominates the target indicator. -/
theorem one_le_siteDecay (μ : ℝ) (i : Fin L) (hi : i ∈ Y) : 1 ≤ siteDecay Y μ i := by
  simpa using exp_le_siteDecay i hi μ

/-- The site weight is nonnegative. -/
theorem siteDecay_nonneg (Y : Finset (Fin L)) (μ : ℝ) (i : Fin L) : 0 ≤ siteDecay Y μ i := by
  by_cases h : Y.Nonempty
  · obtain ⟨j, hj⟩ := h
    exact (exp_pos _).le.trans (exp_le_siteDecay i hj μ)
  · simp [siteDecay, h]

private theorem siteDecay_le {i : Fin L} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j ∈ Y, exp (-μ * Nat.dist i.val j.val) ≤ a) : siteDecay Y μ i ≤ a := by
  unfold siteDecay
  split
  · exact sup'_le _ _ h
  · exact ha

/-- Taking a step of length `r` increases a weight by at most `exp(μ r)`. -/
theorem siteDecay_step (Y : Finset (Fin L)) (hμ : 0 ≤ μ) (i j : Fin L) :
    siteDecay Y μ j ≤ exp (μ * Nat.dist i.val j.val) * siteDecay Y μ i := by
  refine siteDecay_le (mul_nonneg (exp_pos _).le (siteDecay_nonneg _ _ _)) (fun y hy ↦ ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_siteDecay i hy μ) (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  have ht : (Nat.dist i.val y.val : ℝ) ≤
      Nat.dist i.val j.val + (Nat.dist j.val y.val : ℝ) := by
    exact_mod_cast (show Nat.dist i.val y.val ≤ Nat.dist i.val j.val + Nat.dist j.val y.val by
      unfold Nat.dist; omega)
  linarith only [mul_le_mul_of_nonneg_left ht hμ]

/-- Prefactor given by the number of sites of the source. -/
theorem sum_siteDecay_le_card (hμ : 0 ≤ μ)
    (hd : ∀ i ∈ S, ∀ j ∈ Y, d ≤ (Nat.dist i.val j.val : ℝ)) :
    ∑ i ∈ S, siteDecay Y μ i ≤ S.card * exp (-μ * d) := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun i hi ↦ siteDecay_le (exp_pos _).le fun j hj ↦
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hd i hi j hj) (neg_nonpos.mpr hμ))

private theorem sum_decay_sub_le {a z : ℕ} (hμ : 0 < μ)
    (f : Fin L → ℕ) (hf : Set.InjOn f ↑(interval L a z)) (hb : ∀ i ∈ interval L a z, f i < L) :
    ∑ i ∈ interval L a z, exp (-μ) ^ f i ≤ 1 / (1 - exp (-μ)) := by
  have ht : exp (-μ) < 1 := exp_lt_one_iff.mpr (by linarith)
  calc
    _ ≤ ∑ n ∈ range L, exp (-μ) ^ n := by
      refine sum_le_sum_of_injOn f hf ?_ (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by positivity)
      rintro _ h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_range.mpr (hb i hi)
    _ ≤ _ := by
      rw [geom_sum_eq ht.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sub_nonneg.mpr ht.le)

private theorem interval_decay_le (a z : ℕ) (hμ : 0 < μ)
    (hd : ∀ i ∈ interval L a z, ∀ j ∈ Y, d ≤ (Nat.dist i.val j.val : ℝ))
    (hs : Disjoint (interval L a z) Y) :
    ∑ i ∈ interval L a z, siteDecay Y μ i ≤
      2 / (1 - exp (-μ)) * exp (-μ * d) := by
  let r := min L z - 1
  have he (i : Fin L) (hi : i ∈ interval L a z) : a ≤ i.val ∧ i.val ≤ r := by
    rw [mem_interval] at hi
    unfold r
    omega
  have ht (x : ℕ) (j i : Fin L) (h : d + x ≤ (Nat.dist i.val j.val : ℝ)) :
      exp (-μ * Nat.dist i.val j.val) ≤ exp (-μ) ^ x * exp (-μ * d) := by
    rw [← exp_natCast_mul, ← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h hμ.le]
  calc
    _ ≤ ∑ i ∈ interval L a z, (exp (-μ) ^ (i.val - a) + exp (-μ) ^ (r - i.val)) *
        exp (-μ * d) := by
      refine sum_le_sum fun i hi ↦ siteDecay_le (by positivity) (fun j hj ↦ ?_)
      have hi' := he i hi
      have hj' := disjoint_right.mp hs hj
      rw [mem_interval] at hi hj'
      rw [add_mul]
      by_cases h : j.val < a
      · refine le_add_of_le_of_nonneg (ht _ j i ?_) (by positivity)
        have hl := hd ⟨a, by omega⟩ (mem_interval.mpr (by dsimp; omega)) j hj
        refine (add_le_add_left hl _).trans ?_
        exact_mod_cast (show Nat.dist a j.val + (i.val - a) ≤ Nat.dist i.val j.val by
          unfold Nat.dist; omega)
      · refine le_add_of_nonneg_of_le (by positivity) (ht _ j i ?_)
        have hr : r < L ∧ r < z := by unfold r; omega
        have hl := hd ⟨r, hr.1⟩ (mem_interval.mpr ⟨by dsimp; omega, hr.2⟩) j hj
        refine (add_le_add_left hl _).trans ?_
        exact_mod_cast (show Nat.dist r j.val + (r - i.val) ≤ Nat.dist i.val j.val by
          unfold Nat.dist r; omega)
    _ ≤ _ := by
      rw [← Finset.sum_mul, sum_add_distrib]
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_div]
      refine add_le_add (sum_decay_sub_le hμ _ ?_ ?_) (sum_decay_sub_le hμ _ ?_ ?_)
      · intro x hx y hy h; dsimp only at h; have := he x hx; have := he y hy; omega
      · intro i _; omega
      · intro x hx y hy h; dsimp only at h; have := he x hx; have := he y hy; omega
      · intro i hi; have := he i hi; unfold r; omega

/-- The source prefactor is bounded independently of every interval length. -/
theorem sum_siteDecay_le_intervals (hμ : 0 < μ) (hs : Disjoint S Y)
    (hd : ∀ i ∈ S, ∀ j ∈ Y, d ≤ (Nat.dist i.val j.val : ℝ)) :
    ∑ i ∈ S, siteDecay Y μ i ≤
      2 * intervalCount S / (1 - exp (-μ)) * exp (-μ * d) := by
  obtain ⟨I, hi, hu⟩ := intervalCount_spec S
  let D := fun p : ℕ × ℕ ↦ interval L p.1 p.2
  have hsub (p) (hp : p ∈ I) : D p ⊆ S := fun i h ↦ (hu i).mpr ⟨p, hp, h⟩
  have ht : exp (-μ) < 1 := exp_lt_one_iff.mpr (by linarith)
  calc
    _ ≤ ∑ i ∈ S, ∑ p ∈ I, if i ∈ D p then siteDecay Y μ i else 0 := by
      refine sum_le_sum fun i h ↦ ?_
      obtain ⟨p, hp, hD⟩ := (hu i).mp h
      rw [← sum_filter]
      exact single_le_sum (fun _ _ ↦ siteDecay_nonneg Y μ i) (mem_filter.mpr ⟨hp, hD⟩)
    _ ≤ ∑ _p ∈ I, 2 / (1 - exp (-μ)) * exp (-μ * d) := by
      rw [sum_comm]
      refine sum_le_sum fun p hp ↦ ?_
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub p hp)]
      exact interval_decay_le _ _ hμ (fun i h ↦ hd i (hsub p hp h))
        (Disjoint.mono_left (hsub p hp) hs)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc, mul_comm (I.card : ℝ)]
      have := sub_pos.mpr ht
      gcongr

end ManyBody
