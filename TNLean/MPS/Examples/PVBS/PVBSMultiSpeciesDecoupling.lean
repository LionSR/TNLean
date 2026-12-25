/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPartition

/-!
# Left-right species decoupling for multi-species PVBS partition functions

Defines the noncritical multi-species exponential decay rate `pvbsMultiDecayRate q`, criticality
denominator `pvbsGapDenomSum q`, and boundary scale `pvbsBoundaryScale q`, and proves the
left-right decoupling estimate `pvbsPartitionFn_union_decouple`: for right-localized species
`A` (`∀ i ∈ A, 1 < ‖q i‖`) and left-localized species `C` (`∀ j ∈ C, ‖q j‖ < 1`),
`0 ≤ Z_{2k}(A) Z_{2k}(C) - Z_{2k}(A ∪ C) ≤ (2 n² D_q P_q²) r^{2k} Z_{2k}(A) Z_{2k}(C)`.

## References

* Bachmann and Nachtergaele, arXiv:1212.3718 (CMP 2014), Theorem 3.1.
-/

@[expose] public section

open scoped BigOperators ComplexOrder
open ManyBody
open Finset (univ)

namespace MPSTensor

variable {n : ℕ}

open scoped PVBS

/-- Maximum single-species exponential decay rate `r = max_i min(‖q i‖, ‖q i‖⁻¹)` for a
noncritical multi-species PVBS parameter vector. -/
noncomputable def pvbsMultiDecayRate (q : Fin n → ℂ) : ℝ :=
  if h : (univ : Finset (Fin n)).Nonempty then univ.sup' h fun i => min ‖q i‖ ‖q i‖⁻¹ else 0

/-- Sum of inverse criticality gaps `∑_i |‖q i‖² - 1|⁻¹`. -/
noncomputable def pvbsGapDenomSum (q : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, |‖q i‖ ^ 2 - 1|⁻¹

/-- Boundary-insertion scale `1 + ∑_i (‖q i‖^{2n} + ‖q i‖^{-2n})`. -/
noncomputable def pvbsBoundaryScale (q : Fin n → ℂ) : ℝ :=
  1 + ∑ i : Fin n, (‖q i‖ ^ (2 * n) + ‖q i‖⁻¹ ^ (2 * n))

theorem pvbsMultiDecayRate_nonneg (q : Fin n → ℂ) : 0 ≤ pvbsMultiDecayRate q := by
  unfold pvbsMultiDecayRate; split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (le_min (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))
      (Finset.le_sup' (f := fun j => min ‖q j‖ ‖q j‖⁻¹) hi)
  · exact le_rfl

theorem pvbsMultiDecayRate_lt_one {q : Fin n → ℂ} (hq1 : ∀ i, ‖q i‖ ≠ 1) :
    pvbsMultiDecayRate q < 1 := by
  unfold pvbsMultiDecayRate; split_ifs with h
  · rw [Finset.sup'_lt_iff]; intro i _
    rcases lt_or_gt_of_ne (hq1 i) with hlt | hgt
    · exact lt_of_le_of_lt (min_le_left _ _) hlt
    · exact lt_of_le_of_lt (min_le_right _ _) (inv_lt_one_of_one_lt₀ hgt)
  · exact zero_lt_one

theorem norm_le_pvbsMultiDecayRate (q : Fin n → ℂ) {i : Fin n} (hi : ‖q i‖ < 1) :
    ‖q i‖ ≤ pvbsMultiDecayRate q := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  unfold pvbsMultiDecayRate; rw [dite_eq_left hne]
  have hmin : min ‖q i‖ ‖q i‖⁻¹ = ‖q i‖ := by
    by_cases h0 : ‖q i‖ = 0
    · simp [h0]
    · exact min_eq_left (hi.le.trans ((one_le_inv₀
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr hi.le))
  rw [← hmin]; exact Finset.le_sup' (f := fun j => min ‖q j‖ ‖q j‖⁻¹) (Finset.mem_univ i)

theorem norm_inv_le_pvbsMultiDecayRate (q : Fin n → ℂ) {i : Fin n} (hi : 1 < ‖q i‖) :
    ‖q i‖⁻¹ ≤ pvbsMultiDecayRate q := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  unfold pvbsMultiDecayRate; rw [dite_eq_left hne]
  have hmin : min ‖q i‖ ‖q i‖⁻¹ = ‖q i‖⁻¹ :=
    min_eq_right ((inv_le_one_of_one_le₀ hi.le).trans hi.le)
  rw [← hmin]; exact Finset.le_sup' (f := fun j => min ‖q j‖ ‖q j‖⁻¹) (Finset.mem_univ i)

theorem pvbsGapDenomSum_nonneg (q : Fin n → ℂ) : 0 ≤ pvbsGapDenomSum q :=
  Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (abs_nonneg _)

theorem pvbsBoundaryScale_pos (q : Fin n → ℂ) : 0 < pvbsBoundaryScale q := by
  have : 0 ≤ ∑ i : Fin n, (‖q i‖ ^ (2 * n) + ‖q i‖⁻¹ ^ (2 * n)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  unfold pvbsBoundaryScale; linarith

theorem inv_sub_one_le_pvbsGapDenomSum (q : Fin n → ℂ) {i : Fin n} (hi : 1 < ‖q i‖) :
    (‖q i‖ ^ 2 - 1)⁻¹ ≤ pvbsGapDenomSum q := by
  rw [← abs_of_pos (show 0 < ‖q i‖ ^ 2 - 1 by nlinarith)]
  exact Finset.single_le_sum (f := fun j : Fin n => |‖q j‖ ^ 2 - 1|⁻¹)
    (fun _ _ => inv_nonneg.mpr (abs_nonneg _)) (Finset.mem_univ i)

theorem inv_one_sub_le_pvbsGapDenomSum (q : Fin n → ℂ) {i : Fin n} (hi : ‖q i‖ < 1) :
    (1 - ‖q i‖ ^ 2)⁻¹ ≤ pvbsGapDenomSum q := by
  have habs : |‖q i‖ ^ 2 - 1| = 1 - ‖q i‖ ^ 2 := by
    rw [abs_sub_comm, abs_of_pos (by nlinarith [norm_nonneg (q i)])]
  rw [← habs]
  exact Finset.single_le_sum (f := fun j : Fin n => |‖q j‖ ^ 2 - 1|⁻¹)
    (fun _ _ => inv_nonneg.mpr (abs_nonneg _)) (Finset.mem_univ i)

theorem norm_pow_le_pvbsBoundaryScale (q : Fin n → ℂ) (i : Fin n) :
    ‖q i‖ ^ (2 * n) ≤ pvbsBoundaryScale q := by
  have hle : ‖q i‖ ^ (2 * n) ≤ ∑ j : Fin n, (‖q j‖ ^ (2 * n) + ‖q j‖⁻¹ ^ (2 * n)) :=
    le_trans (le_add_of_nonneg_right (by positivity))
      (Finset.single_le_sum (f := fun j : Fin n => ‖q j‖ ^ (2 * n) + ‖q j‖⁻¹ ^ (2 * n))
        (fun _ _ => by positivity) (Finset.mem_univ i))
  unfold pvbsBoundaryScale; linarith

theorem norm_inv_pow_le_pvbsBoundaryScale (q : Fin n → ℂ) (i : Fin n) :
    ‖q i‖⁻¹ ^ (2 * n) ≤ pvbsBoundaryScale q := by
  have hle : ‖q i‖⁻¹ ^ (2 * n) ≤ ∑ j : Fin n, (‖q j‖ ^ (2 * n) + ‖q j‖⁻¹ ^ (2 * n)) :=
    le_trans (le_add_of_nonneg_left (by positivity))
      (Finset.single_le_sum (f := fun j : Fin n => ‖q j‖ ^ (2 * n) + ‖q j‖⁻¹ ^ (2 * n))
        (fun _ _ => by positivity) (Finset.mem_univ i))
  unfold pvbsBoundaryScale; linarith

theorem geom_sum_le_of_one_lt {a : ℝ} (ha : 1 < a) (L : ℕ) :
    (∑ x : Fin L, a ^ x.val) ≤ a ^ L / (a - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => a ^ k), geom_sum_eq ha.ne',
    div_le_div_iff_of_pos_right (sub_pos.mpr ha)]; linarith

theorem geom_sum_le_of_lt_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (L : ℕ) :
    (∑ x : Fin L, a ^ x.val) ≤ (1 - a)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun k => a ^ k), geom_sum_eq ha1.ne,
    show (a ^ L - 1) / (a - 1) = (1 - a ^ L) / (1 - a) by
      field_simp [sub_ne_zero.mpr ha1.ne, sub_ne_zero.mpr ha1.ne']; ring,
    inv_eq_one_div, div_le_div_iff_of_pos_right (sub_pos.mpr ha1)]
  linarith [pow_nonneg ha0 L]

/-- The pairs of configurations in which species `i` and `j` meet at some site contribute at most
`(2 D_q P_q²) r^{2k} Z_{2k}(A) Z_{2k}(C)`. -/
private theorem sum_mul_pvbsPartitionFn_erase_le {q : Fin n → ℂ} (hq0 : ∀ i, q i ≠ 0) {k : ℕ}
    (hk : n ≤ 2 * k) {A C : Finset (Fin n)} (hA : ∀ i ∈ A, 1 < ‖q i‖)
    (hC : ∀ j ∈ C, ‖q j‖ < 1) (i : Fin n) (hi : i ∈ A) (j : Fin n) (hj : j ∈ C) :
    let l := 2 * k
    (∑ x : Fin l, (‖q i‖ ^ 2) ^ x.val * (‖q j‖ ^ 2) ^ x.val) *
        (pvbsPartitionFn q l (A.erase i) * pvbsPartitionFn q l (C.erase j)) ≤
      (2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2) * pvbsMultiDecayRate q ^ l *
        (pvbsPartitionFn q l A * pvbsPartitionFn q l C) := by
  intro l
  have hqi1 : 1 < ‖q i‖ := hA i hi; have hqj1 : ‖q j‖ < 1 := hC j hj
  have hqi0 : 0 < ‖q i‖ := zero_lt_one.trans hqi1
  have hqj0 : 0 < ‖q j‖ := norm_pos_iff.mpr (hq0 j)
  have hZA : (‖q i‖ ^ 2) ^ (l - n) * pvbsPartitionFn q l (A.erase i) ≤ pvbsPartitionFn q l A := by
    simpa [Finset.insert_erase hi] using
      pvbsPartitionFn_insert_ge_right (Finset.notMem_erase i A) hqi1 hk
  have hZC : (‖q j‖ ^ 2) ^ n * pvbsPartitionFn q l (C.erase j) ≤ pvbsPartitionFn q l C := by
    simpa [Finset.insert_erase hj] using
      pvbsPartitionFn_insert_ge_left (Finset.notMem_erase j C) hqj1 hk
  have hZA' : pvbsPartitionFn q l (A.erase i) ≤
      ‖q i‖ ^ (2 * n) * (‖q i‖⁻¹ ^ 2) ^ l * pvbsPartitionFn q l A := by
    have hpow : (‖q i‖ ^ 2) ^ (l - n) * (‖q i‖ ^ (2 * n) * (‖q i‖⁻¹ ^ 2) ^ l) = 1 := by
      rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, show 2 * l = 2 * (l - n) + 2 * n by omega,
        pow_add]; field_simp [hqi0.ne']
    calc pvbsPartitionFn q l (A.erase i)
        = ((‖q i‖ ^ 2) ^ (l - n) * (‖q i‖ ^ (2 * n) * (‖q i‖⁻¹ ^ 2) ^ l)) *
            pvbsPartitionFn q l (A.erase i) := by rw [hpow, one_mul]
      _ = ((‖q i‖ ^ 2) ^ (l - n) * pvbsPartitionFn q l (A.erase i)) *
            (‖q i‖ ^ (2 * n) * (‖q i‖⁻¹ ^ 2) ^ l) := by ring
      _ ≤ pvbsPartitionFn q l A * (‖q i‖ ^ (2 * n) * (‖q i‖⁻¹ ^ 2) ^ l) :=
          mul_le_mul_of_nonneg_right hZA (by positivity)
      _ = _ := by ring
  have hZC' : pvbsPartitionFn q l (C.erase j) ≤ ‖q j‖⁻¹ ^ (2 * n) * pvbsPartitionFn q l C := by
    have hpow : (‖q j‖ ^ 2) ^ n * ‖q j‖⁻¹ ^ (2 * n) = 1 := by
      rw [← pow_mul, inv_pow]; field_simp [hqj0.ne']
    calc pvbsPartitionFn q l (C.erase j)
        = ((‖q j‖ ^ 2) ^ n * ‖q j‖⁻¹ ^ (2 * n)) * pvbsPartitionFn q l (C.erase j) := by
          rw [hpow, one_mul]
      _ = ((‖q j‖ ^ 2) ^ n * pvbsPartitionFn q l (C.erase j)) * ‖q j‖⁻¹ ^ (2 * n) := by ring
      _ ≤ pvbsPartitionFn q l C * ‖q j‖⁻¹ ^ (2 * n) :=
          mul_le_mul_of_nonneg_right hZC (by positivity)
      _ = _ := by ring
  have hsum_split : (∑ x : Fin l, (‖q i‖ ^ 2) ^ x.val * (‖q j‖ ^ 2) ^ x.val) ≤
      (‖q i‖ ^ 2) ^ k * (1 - ‖q j‖ ^ 2)⁻¹ +
        (‖q j‖ ^ 2) ^ k * ((‖q i‖ ^ 2) ^ l / (‖q i‖ ^ 2 - 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun x : Fin l => x.val < k)]
    refine add_le_add ?_ ?_
    · calc ∑ x ∈ univ.filter (fun x : Fin l => x.val < k),
            (‖q i‖ ^ 2) ^ x.val * (‖q j‖ ^ 2) ^ x.val
          ≤ ∑ x ∈ univ.filter (fun x : Fin l => x.val < k),
              (‖q i‖ ^ 2) ^ k * (‖q j‖ ^ 2) ^ x.val := Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by nlinarith)
              (Finset.mem_filter.mp hx).2.le) (by positivity)
        _ = (‖q i‖ ^ 2) ^ k * ∑ x ∈ univ.filter (fun x : Fin l => x.val < k),
              (‖q j‖ ^ 2) ^ x.val := (Finset.mul_sum _ _ _).symm
        _ ≤ (‖q i‖ ^ 2) ^ k * ∑ x : Fin l, (‖q j‖ ^ 2) ^ x.val :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => by positivity) (by positivity)
        _ ≤ (‖q i‖ ^ 2) ^ k * (1 - ‖q j‖ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_sum_le_of_lt_one (sq_nonneg _) (by nlinarith) l)
              (by positivity)
    · calc ∑ x ∈ univ.filter (fun x : Fin l => ¬ x.val < k),
            (‖q i‖ ^ 2) ^ x.val * (‖q j‖ ^ 2) ^ x.val
          ≤ ∑ x ∈ univ.filter (fun x : Fin l => ¬ x.val < k),
              (‖q i‖ ^ 2) ^ x.val * (‖q j‖ ^ 2) ^ k := Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sq_nonneg _) (by nlinarith)
              (not_lt.mp (Finset.mem_filter.mp hx).2)) (by positivity)
        _ = (‖q j‖ ^ 2) ^ k * ∑ x ∈ univ.filter (fun x : Fin l => ¬ x.val < k),
              (‖q i‖ ^ 2) ^ x.val := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ (‖q j‖ ^ 2) ^ k * ∑ x : Fin l, (‖q i‖ ^ 2) ^ x.val :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => by positivity) (by positivity)
        _ ≤ (‖q j‖ ^ 2) ^ k * ((‖q i‖ ^ 2) ^ l / (‖q i‖ ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_of_one_lt (by nlinarith) l) (by positivity)
  have ht1 : (‖q i‖ ^ 2) ^ k * (1 - ‖q j‖ ^ 2)⁻¹ * (‖q i‖⁻¹ ^ 2) ^ l ≤
      pvbsGapDenomSum q * pvbsMultiDecayRate q ^ l := by
    have hc : (‖q i‖ ^ 2) ^ k * (‖q i‖⁻¹ ^ 2) ^ l = ‖q i‖⁻¹ ^ l := by
      rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, show l = 2 * k from rfl,
        show 2 * (2 * k) = 2 * k + 2 * k by ring, pow_add, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hqi0.ne'), one_mul, inv_pow]
    calc _ = (1 - ‖q j‖ ^ 2)⁻¹ * ((‖q i‖ ^ 2) ^ k * (‖q i‖⁻¹ ^ 2) ^ l) := by ring
      _ = (1 - ‖q j‖ ^ 2)⁻¹ * ‖q i‖⁻¹ ^ l := by rw [hc]
      _ ≤ pvbsGapDenomSum q * pvbsMultiDecayRate q ^ l :=
          mul_le_mul (inv_one_sub_le_pvbsGapDenomSum q hqj1)
            (pow_le_pow_left₀ (by positivity) (norm_inv_le_pvbsMultiDecayRate q hqi1) l)
            (by positivity) (pvbsGapDenomSum_nonneg q)
  have ht2 : (‖q j‖ ^ 2) ^ k * ((‖q i‖ ^ 2) ^ l / (‖q i‖ ^ 2 - 1)) * (‖q i‖⁻¹ ^ 2) ^ l ≤
      pvbsGapDenomSum q * pvbsMultiDecayRate q ^ l := by
    have hc : (‖q i‖ ^ 2) ^ l * (‖q i‖⁻¹ ^ 2) ^ l = 1 := by
      rw [← mul_pow, ← mul_pow, mul_inv_cancel₀ hqi0.ne', one_pow, one_pow]
    calc _ = (‖q i‖ ^ 2 - 1)⁻¹ * (((‖q i‖ ^ 2) ^ l * (‖q i‖⁻¹ ^ 2) ^ l) * ‖q j‖ ^ l) := by
          rw [div_eq_mul_inv, ← pow_mul, show l = 2 * k from rfl]; ring
      _ = (‖q i‖ ^ 2 - 1)⁻¹ * ‖q j‖ ^ l := by rw [hc, one_mul]
      _ ≤ pvbsGapDenomSum q * pvbsMultiDecayRate q ^ l :=
          mul_le_mul (inv_sub_one_le_pvbsGapDenomSum q hqi1)
            (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pvbsMultiDecayRate q hqj1) l)
            (by positivity) (pvbsGapDenomSum_nonneg q)
  have hP : ‖q i‖ ^ (2 * n) * ‖q j‖⁻¹ ^ (2 * n) ≤ pvbsBoundaryScale q ^ 2 := by
    rw [sq]
    exact mul_le_mul (norm_pow_le_pvbsBoundaryScale q i) (norm_inv_pow_le_pvbsBoundaryScale q j)
      (by positivity) (pvbsBoundaryScale_pos q).le
  have hZAnn := pvbsPartitionFn_nonneg q l A
  have hZCnn := pvbsPartitionFn_nonneg q l C
  have h1j : 0 < 1 - ‖q j‖ ^ 2 := by nlinarith [norm_nonneg (q j)]
  have h1i : 0 < ‖q i‖ ^ 2 - 1 := by nlinarith
  have hZmul : pvbsPartitionFn q l (A.erase i) * pvbsPartitionFn q l (C.erase j) ≤
      ‖q i‖ ^ (2 * n) * ‖q j‖⁻¹ ^ (2 * n) * (‖q i‖⁻¹ ^ 2) ^ l *
        (pvbsPartitionFn q l A * pvbsPartitionFn q l C) := by
    calc pvbsPartitionFn q l (A.erase i) * pvbsPartitionFn q l (C.erase j)
        ≤ (‖q i‖ ^ (2 * n) * (‖q i‖⁻¹ ^ 2) ^ l * pvbsPartitionFn q l A) *
            (‖q j‖⁻¹ ^ (2 * n) * pvbsPartitionFn q l C) :=
          mul_le_mul hZA' hZC' (pvbsPartitionFn_nonneg q l _) (by positivity)
      _ = _ := by ring
  calc _ ≤ ((‖q i‖ ^ 2) ^ k * (1 - ‖q j‖ ^ 2)⁻¹ +
            (‖q j‖ ^ 2) ^ k * ((‖q i‖ ^ 2) ^ l / (‖q i‖ ^ 2 - 1))) *
          (‖q i‖ ^ (2 * n) * ‖q j‖⁻¹ ^ (2 * n) * (‖q i‖⁻¹ ^ 2) ^ l *
            (pvbsPartitionFn q l A * pvbsPartitionFn q l C)) :=
        mul_le_mul hsum_split hZmul (mul_nonneg (pvbsPartitionFn_nonneg q l _)
          (pvbsPartitionFn_nonneg q l _)) (by positivity)
    _ = ((‖q i‖ ^ 2) ^ k * (1 - ‖q j‖ ^ 2)⁻¹ * (‖q i‖⁻¹ ^ 2) ^ l +
            (‖q j‖ ^ 2) ^ k * ((‖q i‖ ^ 2) ^ l / (‖q i‖ ^ 2 - 1)) * (‖q i‖⁻¹ ^ 2) ^ l) *
          (‖q i‖ ^ (2 * n) * ‖q j‖⁻¹ ^ (2 * n)) *
          (pvbsPartitionFn q l A * pvbsPartitionFn q l C) := by ring
    _ ≤ (pvbsGapDenomSum q * pvbsMultiDecayRate q ^ l +
            pvbsGapDenomSum q * pvbsMultiDecayRate q ^ l) *
          pvbsBoundaryScale q ^ 2 * (pvbsPartitionFn q l A * pvbsPartitionFn q l C) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (add_le_add ht1 ht2) hP (by positivity)
          (by have := pvbsGapDenomSum_nonneg q; have := pvbsMultiDecayRate_nonneg q; positivity))
          (mul_nonneg hZAnn hZCnn)
    _ = _ := by ring

/-- Left-right species decoupling of `Z_{2k}(A ∪ C)` for right-localized `A` and left-localized `C`:
`0 ≤ Z_{2k}(A) Z_{2k}(C) - Z_{2k}(A ∪ C) ≤ (2 n² D_q P_q²) r^{2k} Z_{2k}(A) Z_{2k}(C)`. -/
theorem pvbsPartitionFn_union_decouple {q : Fin n → ℂ} (hq0 : ∀ i, q i ≠ 0) {k : ℕ}
    (hk : n ≤ 2 * k) {A C : Finset (Fin n)} (hA : ∀ i ∈ A, 1 < ‖q i‖)
    (hC : ∀ j ∈ C, ‖q j‖ < 1) :
    pvbsPartitionFn q (2 * k) (A ∪ C) ≤
      pvbsPartitionFn q (2 * k) A * pvbsPartitionFn q (2 * k) C ∧
    pvbsPartitionFn q (2 * k) A * pvbsPartitionFn q (2 * k) C -
        pvbsPartitionFn q (2 * k) (A ∪ C) ≤
      (2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2) *
        pvbsMultiDecayRate q ^ (2 * k) *
        (pvbsPartitionFn q (2 * k) A * pvbsPartitionFn q (2 * k) C) := by
  have hdisj : Disjoint A C := Finset.disjoint_left.mpr fun i hiA hiC =>
    not_lt_of_gt (hA i hiA) (hC i hiC)
  let l := 2 * k
  refine ⟨(pvbsPartitionFn_mul_sub_union_le q l hdisj).1, ?_⟩
  calc _ ≤ _ := (pvbsPartitionFn_mul_sub_union_le q l hdisj).2
    _ ≤ ∑ _i ∈ A, ∑ _j ∈ C, (2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2) *
          pvbsMultiDecayRate q ^ l * (pvbsPartitionFn q l A * pvbsPartitionFn q l C) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          sum_mul_pvbsPartitionFn_erase_le hq0 hk hA hC i hi j hj
    _ = ((A.card : ℝ) * (C.card : ℝ)) *
          ((2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2) * pvbsMultiDecayRate q ^ l *
            (pvbsPartitionFn q l A * pvbsPartitionFn q l C)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ((n : ℝ) ^ 2) *
          ((2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2) * pvbsMultiDecayRate q ^ l *
            (pvbsPartitionFn q l A * pvbsPartitionFn q l C)) := by
        have hAn : (A.card : ℝ) ≤ n := by exact_mod_cast (by simpa using A.card_le_univ)
        have hCn : (C.card : ℝ) ≤ n := by exact_mod_cast (by simpa using C.card_le_univ)
        have hAC : (A.card : ℝ) * (C.card : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; nlinarith
        refine mul_le_mul_of_nonneg_right hAC ?_
        have := pvbsGapDenomSum_nonneg q; have := pvbsMultiDecayRate_nonneg q
        have := pvbsPartitionFn_nonneg q l A; have := pvbsPartitionFn_nonneg q l C; positivity
    _ = _ := by ring

end MPSTensor
