/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The number of rounds and the error of a sampled merge

ALVV, arXiv:1602.08828v2, the merge of lines 1662–1677 and Theorem `t:alg1`, lines 1777–1818,
apply `k` rounds of an improving family of at most `D²` operators after sampling `s` vectors of
the merged space. This file records the arithmetic shared by the merge trees of the
degenerate-gap case and of the frustration-free unique-ground-state case: the least integer `k`
with `D^{2k} ≥ s`, the overlap of the sample, and the error of the filtered sample.

**Local fix (rounding of the number of rounds):** the source, line 1797, takes
`k = ⌈log_D s⌉ / 2`, which is not an integer when `⌈log_D s⌉` is odd. The least integer `k` with
`D^{2k} ≥ s` gives `s ≤ D^{2k} ≤ D² s`, one factor of `D` above the source's `D^{2k} ≤ D s` in
that case. See `docs/paper-gaps/alvv16_unique_ground_state_tree.tex`.
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

/-- The least number of rounds `k` with `D^{2k} ≥ s`, namely `k = ⌈⌈log_D s⌉ / 2⌉`, satisfies
`1 ≤ k` and `s ≤ D^{2k} ≤ D² s`. The source takes `k = ⌈log_D s⌉ / 2`, which need not be an
integer, and then has `D^{2k} ≤ D s`; rounding up costs one factor of `D`. Auxiliary to ALVV,
arXiv:1602.08828v2, the merge, lines 1662–1677, and Theorem `t:alg1`, lines 1777–1817. -/
theorem merge_rounds_bounds {D s : ℕ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    let k := (Nat.clog D s + 1) / 2
    1 ≤ k ∧ s ≤ D ^ (2 * k) ∧ D ^ (2 * k) ≤ D ^ 2 * s := by
  intro k
  have hD1 : 1 < D := hD
  have hc : 0 < Nat.clog D s := Nat.clog_pos hD1 hs
  have hup : s ≤ D ^ Nat.clog D s := Nat.le_pow_clog hD1 s
  have hlow : D ^ (Nat.clog D s - 1) < s := by
    simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self D hs
  have hk1 : Nat.clog D s ≤ 2 * k := by omega
  have hk2 : 2 * k ≤ 2 + (Nat.clog D s - 1) := by omega
  refine ⟨by omega, hup.trans (Nat.pow_le_pow_right (by omega) hk1), ?_⟩
  calc D ^ (2 * k) ≤ D ^ (2 + (Nat.clog D s - 1)) := Nat.pow_le_pow_right (by omega) hk2
    _ = D ^ 2 * D ^ (Nat.clog D s - 1) := pow_add D 2 _
    _ ≤ D ^ 2 * s := Nat.mul_le_mul_left _ hlow.le

/-- When `⌈log_D s⌉` is odd and `s` is not a power of `D`, no integer number of rounds `j`
attains the source's bound `D^{2j} ≤ D s` together with the condition `s ≤ D^{2j}` of the merge
error estimate: the first forces `D^{2j} < s`. This is why the printed node bound `D s²` of
ALVV, arXiv:1602.08828v2, Theorem `t:alg1`, line 1797, is replaced by `D² s²` in that case. -/
theorem merge_rounds_lt_of_odd {D s j : ℕ} (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hodd : Odd (Nat.clog D s)) (hpow : s ≠ D ^ Nat.clog D s) (hj : D ^ (2 * j) ≤ D * s) :
    D ^ (2 * j) < s := by
  have hD1 : 1 < D := hD
  set c := Nat.clog D s
  have hup : s < D ^ c := lt_of_le_of_ne (Nat.le_pow_clog hD1 s) hpow
  have hlow : D ^ (c - 1) < s := by
    simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self D hs
  have hc : 0 < c := Nat.clog_pos hD1 hs
  have hlt : D ^ (2 * j) < D ^ (c + 1) :=
    hj.trans_lt (by
      rw [pow_succ, mul_comm (D ^ c)]
      exact Nat.mul_lt_mul_of_pos_left hup (by omega))
  have h2j : 2 * j < c + 1 := (Nat.pow_lt_pow_iff_right (by omega)).mp hlt
  obtain ⟨t, ht⟩ := hodd
  have h2j' : 2 * j ≤ c - 1 := by omega
  exact (Nat.pow_le_pow_right (by omega) h2j').trans_lt hlow

/-- The sample overlap of a merged space of dimension `Q ≤ M s` is at least `3 / (32 M)`.
Auxiliary to ALVV, arXiv:1602.08828v2, Lemma `l:rs`, lines 530–558. -/
theorem merge_sample_overlap_lower {s Q M : ℕ} (hQ0 : 0 < Q) (hM : 1 ≤ M) (hQ : Q ≤ M * s) :
    (3 : ℝ) / (32 * M) ≤ (1 - (1 / 4 : ℝ)) * (min s Q : ℕ) / (8 * Q) := by
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases le_total Q s with hQs | hsQ
  · rw [min_eq_right hQs]
    rw [show (1 - (1 / 4 : ℝ)) * (Q : ℝ) / (8 * Q) = 3 / 32 by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · rw [min_eq_left hsQ]
    have hQR' : (Q : ℝ) ≤ M * s := by exact_mod_cast hQ
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- With a family of at most `B` operators (`2 ≤ B`), `c = ⌈log_B s⌉` rounds satisfy `1 ≤ c` and
`s ≤ B^c ≤ B s`, giving node bound `B^c s ≤ B s²` for every `s ≥ 2`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorem `t:alg1`, lines 1777–1817, with a half-scale improving family of size
`B = D`. -/
theorem merge_single_base_rounds_bounds {B s : ℕ} (hB : 2 ≤ B) (hs : 2 ≤ s) :
    let c := Nat.clog B s
    1 ≤ c ∧ s ≤ B ^ c ∧ B ^ c ≤ B * s := by
  intro c
  have hB1 : 1 < B := hB
  have hc : 0 < c := Nat.clog_pos hB1 hs
  have hup : s ≤ B ^ c := Nat.le_pow_clog hB1 s
  have hlow : B ^ (c - 1) < s := by
    simpa only [Nat.pred_eq_sub_one] using Nat.pow_pred_clog_lt_self B hs
  refine ⟨hc, hup, ?_⟩
  calc B ^ c = B * B ^ (c - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hc]
    _ ≤ B * s := Nat.mul_le_mul_left B hlow.le

/-- Printed-node round and dimension bounds for a single-base family of at most `B` operators
(`2 ≤ B`) and sample size `s ≥ 2`: with `c = ⌈log_B s⌉` rounds and node count `count = B^c s`,
one has `1 ≤ c`, `s ≤ B^c`, `count ≤ B s²`, and `count * count ≤ B¹² s⁶`. Auxiliary to ALVV,
arXiv:1602.08828v2, Theorems `t:alg1`, `t:unique`, and `t:alg2`, lines 1777–1878. -/
theorem merge_single_base_printed_node_bounds {B s : ℕ} (hB : 2 ≤ B) (hs : 2 ≤ s) :
    let c := Nat.clog B s
    let count := B ^ c * s
    1 ≤ c ∧ s ≤ B ^ c ∧ count ≤ B * s ^ 2 ∧ count * count ≤ B ^ 12 * s ^ 6 := by
  intro c count
  obtain ⟨hc1, hsc, hcB⟩ := merge_single_base_rounds_bounds hB hs
  have hcountPrinted : count ≤ B * s ^ 2 := by
    calc count = B ^ c * s := rfl
      _ ≤ (B * s) * s := Nat.mul_le_mul_right s hcB
      _ = B * s ^ 2 := by ring
  have hcountsq : count * count ≤ B ^ 12 * s ^ 6 := by
    calc count * count ≤ (B * s ^ 2) * (B * s ^ 2) := Nat.mul_le_mul hcountPrinted hcountPrinted
      _ = B ^ 2 * s ^ 4 := by ring
      _ ≤ B ^ 12 * s ^ 6 := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) (by decide))
          (Nat.pow_le_pow_right (by omega) (by decide))
  exact ⟨hc1, hsc, hcountPrinted, hcountsq⟩

/-- With `k` rounds such that `s ≤ B^k`, a merged space of dimension at most `(B^k s)²`,
and a family whose `k`-fold products improve by `Δ^k` with `B⁶ Δ ≤ 10⁻⁵`, the error after
sampling and filtering is at most `(1024/9) · 10⁻⁵`. Taking `B = D²` recovers `merge_power_error_le`
for a family of size `D²`; taking `B = D` applies to a half-scale family of size `≤ D`. Auxiliary
to ALVV, arXiv:1602.08828v2, Lemmas `l:rs` and `l:er`, lines 530–558 and 597–622, and
Theorem `t:alg1`, lines 1777–1817. -/
theorem merge_single_base_power_error_le {B s k Q : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k) (hsk : s ≤ B ^ k)
    (hQ0 : 0 < Q) (hQ : Q ≤ (B ^ k * s) ^ 2) {Delta : ℝ} (hDelta : 0 ≤ Delta)
    (hbase : (B : ℝ) ^ 6 * Delta ≤ 1 / 100000) :
    let c := (1 - (1 / 4 : ℝ)) * (min s Q : ℕ) / (8 * Q)
    0 < c ∧ Delta ^ k / c ^ 2 ≤ (1024 / 9 : ℝ) * (1 / 100000) := by
  intro c
  have hs0 : 0 < s := by
    by_contra h0
    have : s = 0 := by omega
    subst this
    simp at hQ
    omega
  let M := B ^ (2 * k) * s
  have hM : 1 ≤ M := Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) hs0
  have hQM : Q ≤ M * s := by
    refine hQ.trans (le_of_eq ?_)
    simp only [M]
    ring
  have hlow := merge_sample_overlap_lower hQ0 hM hQM
  have hlow0 : (0 : ℝ) < 3 / (32 * M) := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    positivity
  refine ⟨hlow0.trans_le hlow, ?_⟩
  have hMR : ((M : ℕ) : ℝ) = (B : ℝ) ^ (2 * k) * s := by simp only [M]; push_cast; ring
  have hsR : (s : ℝ) ≤ (B : ℝ) ^ k := by exact_mod_cast hsk
  have hs0R : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hpowk : Delta ^ k * (B : ℝ) ^ (6 * k) ≤ (1 / 100000 : ℝ) := by
    rw [pow_mul, ← mul_pow, mul_comm]
    calc ((B : ℝ) ^ 6 * Delta) ^ k ≤ (1 / 100000 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
      _ ≤ 1 / 100000 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  have hM2 : ((M : ℕ) : ℝ) ^ 2 ≤ (B : ℝ) ^ (6 * k) := by
    rw [hMR]
    have h2 : (s : ℝ) ^ 2 ≤ ((B : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ hs0R hsR 2
    calc ((B : ℝ) ^ (2 * k) * s) ^ 2 = ((B : ℝ) ^ (2 * k)) ^ 2 * (s : ℝ) ^ 2 := by ring
      _ ≤ ((B : ℝ) ^ (2 * k)) ^ 2 * ((B : ℝ) ^ k) ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (B : ℝ) ^ (6 * k) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  calc Delta ^ k / c ^ 2 ≤ Delta ^ k / (3 / (32 * M)) ^ 2 :=
        div_le_div_of_nonneg_left (pow_nonneg hDelta k) (by positivity)
          (pow_le_pow_left₀ hlow0.le hlow 2)
    _ = (1024 / 9 : ℝ) * (Delta ^ k * ((M : ℕ) : ℝ) ^ 2) := by
        have : (0 : ℝ) < M := by exact_mod_cast hM
        field_simp
        ring
    _ ≤ (1024 / 9 : ℝ) * (Delta ^ k * (B : ℝ) ^ (6 * k)) := by
        gcongr
    _ ≤ (1024 / 9 : ℝ) * (1 / 100000) := by gcongr

/-- With `k` rounds such that `s ≤ D^{2k}`, a merged space of dimension at most `(D^{2k} s)²`,
and a family whose `k`-fold products improve by `Δ^k` with `D¹² Δ ≤ 10⁻⁵`, the error after
sampling and filtering is at most `(1024/9) · 10⁻⁵`. Auxiliary to ALVV, arXiv:1602.08828v2,
Lemmas `l:rs` and `l:er`, lines 530–558 and 597–622, and Theorem `t:alg1`, lines 1777–1817. -/
theorem merge_power_error_le {D s k Q : ℕ} (hD : 2 ≤ D) (hk : 1 ≤ k) (hsk : s ≤ D ^ (2 * k))
    (hQ0 : 0 < Q) (hQ : Q ≤ (D ^ (2 * k) * s) ^ 2) {Delta : ℝ} (hDelta : 0 ≤ Delta)
    (hbase : (D : ℝ) ^ 12 * Delta ≤ 1 / 100000) :
    let c := (1 - (1 / 4 : ℝ)) * (min s Q : ℕ) / (8 * Q)
    0 < c ∧ Delta ^ k / c ^ 2 ≤ (1024 / 9 : ℝ) * (1 / 100000) := by
  have hB : 2 ≤ D ^ 2 := by nlinarith only [hD]
  have hsk' : s ≤ (D ^ 2) ^ k := by rwa [← pow_mul]
  have hQ' : Q ≤ ((D ^ 2) ^ k * s) ^ 2 := by rwa [← pow_mul]
  have hbase' : ((D ^ 2 : ℕ) : ℝ) ^ 6 * Delta ≤ 1 / 100000 := by
    simpa [Nat.cast_pow, ← pow_mul] using hbase
  exact merge_single_base_power_error_le hB hk hsk' hQ0 hQ' hDelta hbase'

end TNLean.MPS.AreaLaw.ALVV
