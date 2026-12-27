/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# One choice of scales for the clipped chain

At scale k the window length, threshold and degree are k³, k⁴ and k⁶.
The exponent of the approximation error grows like k⁴, while the logarithm
of the rank grows like k³ log k. We sample the scales at a geometric
sequence of target errors. This choice depends only on the gap and site
dimension, so the entropy bound can be uniform over all chains.
-/

@[expose] public section

open Filter Topology Real

namespace TNLean.MPS.AreaLaw.MixedProjector

/-- The permitted rank for an interval, including both end collars. -/
def intervalRank (q k : ℕ) : ℕ := ((q * (k ^ 3) ^ 2) ^ (22 * k ^ 3)) ^ 2

/-- The spectral error budget at scale `k` for a chain with gap at least `g`. -/
noncomputable def scaleError (g : ℝ) (k : ℕ) : ℝ := exp (-(g / 64) * (k : ℝ) ^ 4)

/-- Conditions on the physical scales independent of the interval and chain. -/
def UsefulScale (g : ℝ) (k : ℕ) : Prop :=
  3 ≤ k ∧ scaleError g k ≤ 1 / 4 ∧
  4 * (k : ℝ) ^ 6 * scaleError g k ≤ 1 ∧
  (288 * exp (11 / 8)) * exp (-((k : ℝ) ^ 4 - g) / 8) ≤
    scaleError g k ^ 4 * g / 1000000

private theorem eventually_useful {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) :
    ∀ᶠ k : ℕ in atTop, UsefulScale g k := by
  have hc : 0 < g / 64 := by positivity
  have hlim : Tendsto (scaleError g) atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ ↦ exp (-(g / 64) * (k : ℝ) ^ 4)) atTop (𝓝 0)
    simpa only [Function.comp_def, neg_mul] using
      tendsto_exp_neg_atTop_nhds_zero.comp
        (((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
          tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  have hpow : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 6 * exp (-(g / 64) * k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((6 : ℕ) : ℝ) _ hc).comp
        tendsto_natCast_atTop_atTop
  let A := 288 * exp (11 / 8) * exp (g / 8)
  have htail : Tendsto (fun k : ℕ ↦ A * scaleError g k ^ 4) atTop (𝓝 0) := by
    simpa using (hlim.pow 4).const_mul A
  filter_upwards [eventually_ge_atTop 3,
    hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hpow.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    htail.eventually (ge_mem_nhds (by positivity : 0 < g / 1000000))] with k hk he hp ht
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  refine ⟨hk, he, ?_, ?_⟩
  · have hk4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hk' (by decide)
    have he' : scaleError g k ≤ exp (-(g / 64) * k) := exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hk4 (neg_nonpos.mpr hc.le))
    exact (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 4 * (k : ℝ) ^ 6)).trans
      (by linarith)
  · have hb : exp (-((k : ℝ) ^ 4 - g) / 8) ≤ exp (g / 8) * scaleError g k ^ 8 := by
      rw [scaleError, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      linarith [mul_le_mul_of_nonneg_right hg' (by positivity : 0 ≤ (k : ℝ) ^ 4)]
    calc
      _ ≤ (288 * exp (11 / 8)) * (exp (g / 8) * scaleError g k ^ 8) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = A * scaleError g k ^ 4 * scaleError g k ^ 4 := by unfold A; ring
      _ ≤ g / 1000000 * scaleError g k ^ 4 := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by ring

private theorem eventually_log_rank {q : ℕ} (hq : 2 ≤ q) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, log (intervalRank q k) ≤ c * (k : ℝ) ^ 4 / 64 := by
  have hlog : Tendsto (fun k : ℕ ↦ log k / k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop q,
    hlog.eventually (ge_mem_nhds (by positivity : 0 < c / (64 * 308)))] with k hk hl
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hk' : 0 < (k : ℝ) := hq'.trans_le (by exact_mod_cast hk)
  have hqk := log_le_log hq' (by exact_mod_cast hk : (q : ℝ) ≤ k)
  have h := (div_le_iff₀ hk').mp hl
  unfold intervalRank
  push_cast
  rw [log_pow, log_pow, log_mul hq'.ne' (by positivity), log_pow, log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hqk (by positivity : 0 ≤ (k : ℝ) ^ 3),
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k : ℝ) ^ 3)]

private theorem choose_scale {c : ℝ} (hc : 0 < c) {K : ℕ} (hK : 2 ≤ K)
    {y : ℝ} (hy : c * (K : ℝ) ^ 4 < y) :
    ∃ k : ℕ, K ≤ k ∧ y ≤ c * (k : ℝ) ^ 4 ∧ c * (k : ℝ) ^ 4 ≤ 16 * y := by
  have hs : ∃ k : ℕ, y ≤ c * (k : ℝ) ^ 4 :=
    ((((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc).eventually (eventually_ge_atTop y)).exists
  let k := Nat.find hs
  have hk : y ≤ c * (k : ℝ) ^ 4 := Nat.find_spec hs
  have hKk : K ≤ k := by
    by_contra! h
    apply (hy.trans_le hk).not_ge
    gcongr
  have hm : c * ((k - 1 : ℕ) : ℝ) ^ 4 < y := lt_of_not_ge
    (Nat.find_min hs (show k - 1 < k by omega))
  have hdouble : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : k ≤ 2 * (k - 1))
  refine ⟨k, hKk, hk, ?_⟩
  calc
    _ ≤ c * (2 * ((k - 1 : ℕ) : ℝ)) ^ 4 := by gcongr
    _ ≤ 16 * y := by linarith

/-- A single geometric schedule works for every interval in every chain with
the prescribed dimension and gap. Each index may use a different clipping. -/
theorem exists_chain_schedule {q : ℕ} (hq : 2 ≤ q) {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ δ : ℝ,
      ((D : ℝ) ^ 2) ^ (1 - (1 / 6 : ℝ)) * δ ^ (1 / 6 : ℝ) < 1 ∧
      ∀ j : ℕ, ∃ k : ℕ, UsefulScale g k ∧ intervalRank q k ≤ D ^ (2 * (j + 1)) ∧
        scaleError g k ^ 2 ≤ δ ^ (j + 1) := by
  let c := g / 64
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((eventually_useful hg hg').and (eventually_log_rank hq hc))
  have hK2 : 2 ≤ K := le_trans (by decide : 2 ≤ 3) (hK K le_rfl).1.1
  obtain ⟨D, hD⟩ := exists_nat_gt (exp (c * (K : ℝ) ^ 4))
  have hD1 : (1 : ℝ) < D := (one_le_exp (by positivity)).trans_lt hD
  have hD2 : 2 ≤ D := by exact_mod_cast (by exact_mod_cast hD1 : 1 < D)
  have hD0 := zero_lt_one.trans hD1
  have hDlog := log_pos hD1
  have hbase : c * (K : ℝ) ^ 4 < log D := (lt_log_iff_exp_lt hD0).mpr hD
  refine ⟨D, hD2, exp (-12 * log D), ?_, ?_⟩
  · rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (exp_pos _),
      log_pow, log_exp, ← exp_add, exp_lt_one_iff]
    push_cast
    linarith
  intro j
  let n := j + 1
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_pos j)
  have hy : c * (K : ℝ) ^ 4 < 6 * log D * n := by
    linarith only [hbase, hDlog, mul_le_mul_of_nonneg_left hn hDlog.le]
  obtain ⟨k, hk, hlow, hhigh⟩ := choose_scale hc hK2 hy
  obtain ⟨huse, hrank⟩ := hK k hk
  have hk' : 0 < k := by omega
  have hq' : 0 < q := by omega
  refine ⟨k, huse, ?_, ?_⟩
  · change intervalRank q k ≤ D ^ (2 * n)
    have hR : 0 < (intervalRank q k : ℝ) := by unfold intervalRank; positivity
    suffices (intervalRank q k : ℝ) ≤ (D : ℝ) ^ (2 * n) by exact_mod_cast this
    rw [← log_le_log_iff hR (by positivity), log_pow]
    push_cast
    linarith only [hrank, hhigh, mul_nonneg hDlog.le n.cast_nonneg]
  · change exp (-c * (k : ℝ) ^ 4) ^ 2 ≤ exp (-12 * log D) ^ n
    rw [← exp_natCast_mul, ← exp_natCast_mul, exp_le_exp]
    push_cast
    linarith only [hlow]

end TNLean.MPS.AreaLaw.MixedProjector
