/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.Ferromagnet.PairCost
public import TNLean.PEPS.AreaLaw.Ferromagnet.Displacement
import Mathlib.Analysis.PSeries

/-!
# First moments of displacement costs

A dyadic annulus of radius `R` contains at most a constant times `R^d`
displacements. Its extra boundary cost is linear in `R`. A tangent bound
retains only a single logarithm from the entropy, so every covariance
power strictly greater than `d + 1` suffices.
-/

@[expose] public section

open Finset Real Entropy

noncomputable section

namespace ManyBody.Ferromagnet

/-- A linear upper bound with adjustable intercept. -/
theorem pairCost_tangent {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    pairCost x ≤ (2 * x * t + exp (-t)) / log 2 := by
  let y := min (2 * x) 2⁻¹
  have hy : 0 ≤ y := le_min (by positivity) (by norm_num)
  have hy' : y ≤ 1 := (min_le_right _ _).trans (by norm_num)
  apply div_le_div_of_nonneg_right _ (log_nonneg (by norm_num))
  change binEntropy y ≤ _
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h := negMulLog_le_one_sub_self (mul_nonneg hy (exp_pos t).le)
  rw [negMulLog_mul, negMulLog, negMulLog, log_exp] at h
  have h' := mul_le_mul_of_nonneg_right h (exp_pos (-t)).le
  have he : exp t * exp (-t) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h₁ : negMulLog y ≤ y * t + exp (-t) - y := by
    unfold negMulLog
    linear_combination h' + (y * Real.log y + y * t - y) * he
  have h₂ := negMulLog_le_one_sub_self (sub_nonneg.mpr hy')
  linarith [mul_le_mul_of_nonneg_right (show y ≤ 2 * x from min_le_left _ _) ht]

variable {d : ℕ}

private def scale (z : Fin d → ℤ) := Nat.log 2 (steps z + 1)

private theorem scale_lo (z : Fin d → ℤ) : 2 ^ scale z ≤ steps z + 1 :=
  Nat.pow_log_le_self 2 (by omega)

private theorem scale_hi (z : Fin d → ℤ) : steps z < 2 * 2 ^ scale z := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (steps z + 1)
  rw [pow_succ', ← scale] at h
  omega

private theorem scale_count (S : Finset (Fin d → ℤ)) (k : ℕ) :
    (S.filter fun z ↦ scale z = k).card ≤ (5 * 2 ^ k) ^ d := by
  let N := 2 * 2 ^ k
  have hsub : (S.filter fun z ↦ scale z = k) ⊆
      integerBox (fun _ ↦ -(N : ℤ)) (fun _ : Fin d ↦ (N : ℤ)) := by
    intro z hz
    apply mem_integerBox.mpr
    intro i
    have h := scale_hi z
    rw [(mem_filter.mp hz).2] at h
    have hi : (z i).natAbs ≤ steps z :=
      single_le_sum (f := fun j ↦ (z j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have h' : steps z < N := h
    omega
  refine (card_le_card hsub).trans ?_
  rw [integerBox, Fintype.card_piFinset]
  simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
  have : 0 < 2 ^ k := by positivity
  apply Nat.pow_le_pow_left
  have hN : N = 2 * 2 ^ k := rfl
  omega

private theorem summable_of_scale {f : (Fin d → ℤ) → ℝ} (hf : ∀ z, 0 ≤ f z)
    {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (hs : Summable b)
    (hcost : ∀ z k, scale z = k →
      pairCost (f z) * ((2 : ℝ) ^ (d + 1)) ^ k ≤ b k) :
    Summable (fun z ↦ (steps z : ℝ) * pairCost (f z)) := by
  let F := fun z ↦ (steps z : ℝ) * pairCost (f z)
  have hF : 0 ≤ F := fun _ ↦ mul_nonneg (by positivity) (pairCost_nonneg (hf _))
  have hg := hs.mul_left (2 * (5 : ℝ) ^ d)
  refine summable_of_sum_le (c := ∑' k, 2 * (5 : ℝ) ^ d * b k) hF fun S ↦ ?_
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image scale) (g := scale)
    (fun p hp ↦ mem_image_of_mem _ hp) F]
  refine le_trans ?_ (hg.sum_le_tsum (S.image scale) fun k _ ↦ mul_nonneg (by positivity) (hb k))
  refine sum_le_sum fun k _ ↦ ?_
  let B := b k / ((2 : ℝ) ^ (d + 1)) ^ k
  have hB : 0 ≤ B := div_nonneg (hb k) (by positivity)
  calc
    _ ≤ ∑ _z ∈ S with scale _z = k, (2 * (2 : ℝ) ^ k) * B := by
      refine sum_le_sum fun z hz ↦ ?_
      have hk := (mem_filter.mp hz).2
      have h := scale_hi z
      rw [hk] at h
      exact mul_le_mul (by exact_mod_cast h.le)
        ((le_div_iff₀ (by positivity)).mpr (hcost z k hk)) (pairCost_nonneg (hf _)) (by positivity)
    _ ≤ (5 * (2 : ℝ) ^ k) ^ d * (2 * 2 ^ k * B) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast scale_count S k) (by positivity)
    _ = 2 * (5 : ℝ) ^ d * b k := by
      dsimp [B]
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm k d, Nat.add_mul, one_mul, pow_add]
      field_simp

private theorem cost_power {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (z : Fin d → ℤ)
    (k : ℕ) (hk : scale z = k) :
    pairCost (C * (steps z + 1 : ℝ) ^ (-p)) ≤
      (1 + 2 * C * p * log 2 * k) * ((2 : ℝ) ^ (-p)) ^ k / log 2 := by
  have hlo := scale_lo z
  rw [hk] at hlo
  have hh : (2 : ℝ) ^ k ≤ (steps z + 1 : ℝ) := by exact_mod_cast hlo
  have hpow : (steps z + 1 : ℝ) ^ (-p) ≤ ((2 : ℝ) ^ (-p)) ^ k := by
    refine (rpow_le_rpow_of_nonpos (by positivity) hh (neg_nonpos.mpr hp)).trans_eq ?_
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
  refine (pairCost_mono (by positivity) (mul_le_mul_of_nonneg_left hpow hC)).trans ?_
  refine (pairCost_tangent (t := (k : ℝ) * p * log 2) (by positivity) (by positivity)).trans ?_
  have he : exp (-(k * p * log 2)) = ((2 : ℝ) ^ (-p)) ^ k := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← exp_natCast_mul]
    congr 1
    ring
  rw [he]
  exact le_of_eq (by ring)

/-- The first moment of the entropy cost of a power law is finite throughout
the range `p > d + 1`. No square root is taken. -/
theorem summable_power_cost {C p : ℝ} (hC : 0 ≤ C) (hp : d + 1 < p) :
    Summable (fun z : Fin d → ℤ ↦
      steps z * pairCost (C * (steps z + 1 : ℝ) ^ (-p))) := by
  have hp' : 0 ≤ p := by linarith [(Nat.cast_nonneg (α := ℝ) d)]
  let r : ℝ := 2 ^ (d + 1) * (2 : ℝ) ^ (-p)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (show 0 ≤ r from by unfold r; positivity)]
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    push_cast
    linarith
  let g := fun k : ℕ ↦ 1 / log 2 * (1 + 2 * C * p * log 2 * k) * r ^ k
  have hg : Summable g := by
    have ha := summable_geometric_of_norm_lt_one hr
    have hb := summable_pow_mul_geometric_of_norm_lt_one 1 hr
    refine ((ha.add (hb.mul_left (2 * C * p * log 2))).mul_left
      (1 / log 2)).congr fun k ↦ ?_
    dsimp [g]
    ring
  refine summable_of_scale (f := fun z : Fin d → ℤ ↦ C * (steps z + 1 : ℝ) ^ (-p))
    (fun _ ↦ by positivity) (fun k ↦ by unfold g r; positivity) (b := g) hg ?_
  intro z k hk
  refine (mul_le_mul_of_nonneg_right (cost_power hC hp' z k hk) (by positivity)).trans_eq ?_
  unfold g r
  rw [mul_pow]
  ring

/-- The same first moment exists for any positive exponential rate. -/
theorem summable_exp_cost (d : ℕ) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    Summable (fun z : Fin d → ℤ ↦ steps z * pairCost (C * exp (-(c * steps z)))) := by
  let m := d + 2
  let K := C * exp c * m.factorial / c ^ m
  have hK : 0 ≤ K := by unfold K; positivity
  have hm : (d : ℝ) + 1 < m := by unfold m; push_cast; linarith
  refine (summable_power_cost hK hm).of_nonneg_of_le
    (fun z ↦ mul_nonneg (by positivity) (pairCost_nonneg (by positivity))) fun z ↦ ?_
  refine mul_le_mul_of_nonneg_left (pairCost_mono (by positivity) ?_) (by positivity)
  let x := (steps z + 1 : ℝ)
  have hx : 0 < x := by unfold x; positivity
  have h := Real.pow_div_factorial_le_exp (c * x) (mul_nonneg hc.le hx.le) m
  have he : exp (-(c * steps z)) = exp c / exp (c * x) := by
    rw [← Real.exp_sub]
    congr 1
    unfold x
    ring
  rw [he, Real.rpow_neg (by positivity), Real.rpow_natCast]
  change C * (exp c / exp (c * x)) ≤ K * (x ^ m)⁻¹
  have h' := mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le (by positivity) h) (mul_nonneg hC (exp_pos c).le)
  rw [mul_pow] at h'
  unfold K
  convert h' using 1 <;> field_simp

/-- At the endpoint an additional logarithmic power greater than two
suffices. The factor of the dyadic index lost to entropy leaves the
summable series with exponent `1 - γ`. -/
theorem summable_log_cost (d : ℕ) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 2 < γ) :
    Summable (fun z : Fin d → ℤ ↦ steps z * pairCost
      (C / (steps z + 1 : ℝ) ^ (d + 1) * log (steps z + 2 : ℝ) ^ (-γ))) := by
  let a := ((d : ℝ) + 2) * log 2
  let f := fun z : Fin d → ℤ ↦ C / (steps z + 1 : ℝ) ^ (d + 1) * log (steps z + 2 : ℝ) ^ (-γ)
  have hl (z : Fin d → ℤ) : 0 < log (steps z + 2 : ℝ) :=
    log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (steps z)])
  have hf (z) : 0 ≤ f z := by
    have := hl z
    unfold f
    positivity
  let D := 2 * C * a * (log 2) ^ (-γ)
  have hd : 0 ≤ D := by unfold D a; positivity
  have hs := (Real.summable_nat_rpow.mpr (show 1 - γ < -1 by linarith)).mul_left D
  have ht := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  refine summable_of_scale hf ?_ ((hs.add ht).div_const (log 2)) ?_
  · intro k
    positivity
  intro z k hk
  have hlo : (2 : ℝ) ^ k ≤ (steps z + 1 : ℝ) := by
    have h := scale_lo z
    rw [hk] at h
    exact_mod_cast h
  have hb : ((2 : ℝ) ^ (d + 1)) ^ k ≤ (steps z + 1 : ℝ) ^ (d + 1) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    gcongr
  have hc := div_le_div_of_nonneg_left hC (by positivity) hb
  have hklog : log (steps z + 2 : ℝ) ^ (-γ) * k ≤ (log 2) ^ (-γ) * (k : ℝ) ^ (1 - γ) := by
    by_cases h : k = 0
    · rw [h, Nat.cast_zero, mul_zero]
      positivity
    have hp : 0 < (k : ℝ) := by positivity
    have hl' : (k : ℝ) * log 2 ≤ log (steps z + 2 : ℝ) := by
      rw [← log_pow]
      exact log_le_log (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_nonpos (by positivity) hl' (by linarith : -γ ≤ 0)) hp.le).trans_eq ?_
    rw [Real.mul_rpow hp.le (by positivity), sub_eq_add_neg, rpow_add hp, rpow_one]
    ring
  have he : exp (-(k * a)) * ((2 : ℝ) ^ (d + 1)) ^ k = (2⁻¹ : ℝ) ^ k := by
    rw [← mul_neg, exp_natCast_mul, ← mul_pow]
    have ha : a = ((d + 2 : ℕ) : ℝ) * log 2 := by unfold a; push_cast; rfl
    rw [ha, exp_neg, exp_natCast_mul, exp_log (by norm_num), pow_succ _ (d + 1)]
    congr 1
    field_simp
  refine (mul_le_mul_of_nonneg_right
    (pairCost_tangent (hf z) (by unfold a; positivity : 0 ≤ (k : ℝ) * a)) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, add_mul, he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine add_le_add_left ?_ _
  have ha : 0 ≤ a := by unfold a; positivity
  have h := mul_le_mul hc hklog (mul_nonneg (rpow_nonneg (hl z).le _) (by positivity))
    (by positivity)
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * a * ((2 : ℝ) ^ (d + 1)) ^ k)
  unfold f D
  field_simp at h' ⊢
  linarith

end ManyBody.Ferromagnet
