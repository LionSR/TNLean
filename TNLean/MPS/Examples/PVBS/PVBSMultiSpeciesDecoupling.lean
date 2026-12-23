/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesPartition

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

open scoped BigOperators ComplexOrder
open ManyBody
open Finset (univ)

namespace MPSTensor

variable {n : ℕ}

local notation "extP" => pvbsMultiExtParam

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
  rw [← abs_of_pos (sub_pos.mpr (one_lt_pow₀ hi two_ne_zero))]
  exact Finset.single_le_sum (f := fun j : Fin n => |‖q j‖ ^ 2 - 1|⁻¹)
    (fun _ _ => inv_nonneg.mpr (abs_nonneg _)) (Finset.mem_univ i)

theorem inv_one_sub_le_pvbsGapDenomSum (q : Fin n → ℂ) {i : Fin n} (hi : ‖q i‖ < 1) :
    (1 - ‖q i‖ ^ 2)⁻¹ ≤ pvbsGapDenomSum q := by
  have habs : |‖q i‖ ^ 2 - 1| = 1 - ‖q i‖ ^ 2 := by
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hi two_ne_zero))]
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

private theorem geom_sum_le_of_lt_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (L : ℕ) :
    (∑ x : Fin L, a ^ x.val) ≤ (1 - a)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun k => a ^ k), geom_sum_eq ha1.ne,
    show (a ^ L - 1) / (a - 1) = (1 - a ^ L) / (1 - a) by
      field_simp [sub_ne_zero.mpr ha1.ne, sub_ne_zero.mpr ha1.ne']; ring,
    inv_eq_one_div, div_le_div_iff_of_pos_right (sub_pos.mpr ha1)]
  linarith [pow_nonneg ha0 L]

open Classical in
/-- For disjoint species sets `A` and `C`, the partition function `Z_l(A ∪ C)` is the sum of the
product weights over the pairs of an `A`-configuration and a `C`-configuration whose occupied sites
are disjoint. -/
private theorem pvbsPartitionFn_union_eq_sum_compatible (q : Fin n → ℂ) (l : ℕ)
    {A C : Finset (Fin n)} (hdisj : Disjoint A C) :
    pvbsPartitionFn q l (A ∪ C) =
      ∑ p ∈ ((univ.filter fun u : Cfg (n + 1) l => NoDuplicateSpecies u ∧ pvbsSpeciesSet u = A) ×ˢ
          (univ.filter fun w : Cfg (n + 1) l => NoDuplicateSpecies w ∧ pvbsSpeciesSet w = C)).filter
            fun p => ∀ x : Fin l, p.1 x = 0 ∨ p.2 x = 0,
        (∏ x : Fin l, (‖extP q (p.1 x)‖ ^ 2) ^ x.val) *
          ∏ x : Fin l, (‖extP q (p.2 x)‖ ^ 2) ^ x.val := by
  rw [pvbsPartitionFn, ← Finset.sum_filter]
  refine Finset.sum_nbij'
    (fun σ => (fun x => if ∃ i ∈ A, σ x = i.succ then σ x else 0,
               fun x => if ∃ j ∈ C, σ x = j.succ then σ x else 0))
    (fun p x => if p.1 x ≠ 0 then p.1 x else p.2 x) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ; obtain ⟨hnd, hset⟩ := (Finset.mem_filter.mp hσ).2
    have hsub (D : Finset (Fin n)) (hDA : D ⊆ A ∪ C) :
        NoDuplicateSpecies (fun x => if ∃ i ∈ D, σ x = i.succ then σ x else 0) ∧
        pvbsSpeciesSet (fun x => if ∃ i ∈ D, σ x = i.succ then σ x else 0) = D := by
      refine ⟨fun x y hx hxy => ?_, ?_⟩
      · dsimp only at hx hxy; split_ifs at hx hxy
        · exact hnd x y hx hxy
        · exact absurd hxy hx
        · exact absurd rfl hx
        · exact absurd rfl hx
      · ext i; simp only [pvbsSpeciesSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx⟩; split_ifs at hx with h'
          · obtain ⟨j, hjD, hjx⟩ := h'; rwa [Fin.succ_injective n (hx.symm.trans hjx)]
          · exact absurd hx (Fin.succ_ne_zero i).symm
        · intro hiD
          obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hset.symm ▸ hDA hiD)).2
          exact ⟨x, by simp [hiD, hx]⟩
    obtain ⟨hndA, hsetA⟩ := hsub A Finset.subset_union_left
    obtain ⟨hndC, hsetC⟩ := hsub C Finset.subset_union_right
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hndA, hsetA⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hndC, hsetC⟩⟩, fun x => ?_⟩
    by_cases hA' : ∃ i ∈ A, σ x = i.succ
    · right; refine ite_eq_right fun ⟨j, hjC, hjx⟩ => ?_
      obtain ⟨i, hiA, hix⟩ := hA'
      exact Finset.disjoint_left.mp hdisj hiA (Fin.succ_injective n (hix.symm.trans hjx) ▸ hjC)
    · left; exact ite_eq_right hA'
  · rintro ⟨u, w⟩ hp
    obtain ⟨hprod, hdp⟩ := Finset.mem_filter.mp hp; obtain ⟨hu, hw⟩ := Finset.mem_product.mp hprod
    obtain ⟨hndu, hsetu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hndw, hsetw⟩ := (Finset.mem_filter.mp hw).2
    dsimp only at hdp hndu hsetu hndw hsetw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x y hx hxy => ?_, ?_⟩
    · dsimp only at hx hxy; by_cases hux : u x ≠ 0 <;> by_cases huy : u y ≠ 0
      · rw [ite_eq_left hux, ite_eq_left huy] at hxy; exact hndu x y hux hxy
      · rw [ite_eq_left hux, ite_eq_right huy] at hxy
        exfalso; obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hux
        have hiA : i ∈ A := by
          rw [← hsetu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi.symm⟩
        have hiC : i ∈ C := by
          rw [← hsetw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hxy.symm.trans hi.symm⟩
        exact Finset.disjoint_left.mp hdisj hiA hiC
      · rw [ite_eq_right hux, ite_eq_left huy] at hxy
        exfalso; obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr huy
        have hiA : i ∈ A := by
          rw [← hsetu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hi.symm⟩
        have hiC : i ∈ C := by
          rw [← hsetw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxy.trans hi.symm⟩
        exact Finset.disjoint_left.mp hdisj hiA hiC
      · rw [ite_eq_right hux] at hx; rw [ite_eq_right hux, ite_eq_right huy] at hxy
        exact hndw x y hx hxy
    · ext i; simp only [pvbsSpeciesSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨x, hx⟩; split_ifs at hx with hux
        · left; rw [← hsetu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx⟩
        · right; rw [← hsetw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx⟩
      · rintro (hiA | hiC)
        · obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hsetu.symm ▸ hiA)).2
          exact ⟨x, by simp [hx]⟩
        · obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hsetw.symm ▸ hiC)).2
          have hux0 : u x = 0 := (hdp x).resolve_right (hx ▸ Fin.succ_ne_zero i)
          exact ⟨x, by simp [hux0, hx]⟩
  · intro σ hσ; obtain ⟨_, hset⟩ := (Finset.mem_filter.mp hσ).2
    funext x; dsimp only; by_cases hA' : ∃ i ∈ A, σ x = i.succ
    · obtain ⟨i, hiA, hi⟩ := hA'
      simp [hi, hiA]
    · simp only [hA', ↓reduceIte, ne_eq, not_true_eq_false]
      by_cases hx0 : σ x = 0
      · simp [hx0]
      · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hx0
        have hiC : i ∈ C := (Finset.mem_union.mp (by
          rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi.symm⟩)).resolve_left
          fun hiA => hA' ⟨i, hiA, hi.symm⟩
        simp [show ∃ j ∈ C, σ x = j.succ from ⟨i, hiC, hi.symm⟩]
  · rintro ⟨u, w⟩ hp
    obtain ⟨hprod, hdp⟩ := Finset.mem_filter.mp hp; obtain ⟨hu, hw⟩ := Finset.mem_product.mp hprod
    obtain ⟨_, hsetu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨_, hsetw⟩ := (Finset.mem_filter.mp hw).2
    dsimp only at hdp hsetu hsetw
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · dsimp only; by_cases hux : u x = 0
      · simp only [hux, ne_eq, not_true_eq_false, ↓reduceIte]
        exact ite_eq_right fun ⟨i, hiA, hi⟩ => Finset.disjoint_left.mp hdisj hiA
          (by rw [← hsetw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi⟩)
      · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hux
        have hiA : i ∈ A := by
          rw [← hsetu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi.symm⟩
        simp [hux, show ∃ j ∈ A, u x = j.succ from ⟨i, hiA, hi.symm⟩]
    · dsimp only; by_cases hux : u x = 0
      · simp only [hux, ne_eq, not_true_eq_false, ↓reduceIte]
        by_cases hwx : w x = 0
        · simp [hwx]
        · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hwx
          have hiC : i ∈ C := by
            rw [← hsetw]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi.symm⟩
          simp [show ∃ j ∈ C, w x = j.succ from ⟨i, hiC, hi.symm⟩]
      · have hwx : w x = 0 := (hdp x).resolve_left hux
        simp only [hux, ne_eq, not_false_eq_true, ↓reduceIte, hwx]
        exact ite_eq_right fun ⟨j, hjC, hj⟩ => Finset.disjoint_left.mp hdisj
          (by rw [← hsetu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hj⟩) hjC
  · intro σ hσ; obtain ⟨_, hset⟩ := (Finset.mem_filter.mp hσ).2
    dsimp only; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    by_cases hA' : ∃ i ∈ A, σ x = i.succ
    · have hnotC : ¬ ∃ j ∈ C, σ x = j.succ := fun ⟨j, hjC, hjx⟩ => by
        obtain ⟨i, hiA, hix⟩ := hA'
        exact Finset.disjoint_left.mp hdisj hiA (Fin.succ_injective n (hix.symm.trans hjx) ▸ hjC)
      simp [hA', hnotC, pvbsMultiExtParam]
    · by_cases hC' : ∃ j ∈ C, σ x = j.succ
      · simp [hA', hC', pvbsMultiExtParam]
      · have hx0 : σ x = 0 := by
          by_contra hx; obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hx
          have hiU : i ∈ A ∪ C := by
            rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi.symm⟩
          rcases Finset.mem_union.mp hiU with hiA | hiC
          · exact hA' ⟨i, hiA, hi.symm⟩
          · exact hC' ⟨i, hiC, hi.symm⟩
        simp [hx0, pvbsMultiExtParam]

/-- Pair estimate for the decoupling bound: the diagonal site sum of a supercritical species `i ∈ A`
and a subcritical species `j ∈ C`, weighted by the partition functions without them, is at most
`2 D_q P_q² r^l Z_l(A) Z_l(C)`. -/
private theorem pvbsPartitionFn_erase_pair_le {q : Fin n → ℂ} (hq0 : ∀ i, q i ≠ 0) {k l : ℕ}
    (hlk : l = 2 * k) (hk : n ≤ l) {A C : Finset (Fin n)} {i j : Fin n} (hi : i ∈ A) (hj : j ∈ C)
    (hqi1 : 1 < ‖q i‖) (hqj1 : ‖q j‖ < 1) :
    (∑ x : Fin l, (‖q i‖ ^ 2) ^ x.val * (‖q j‖ ^ 2) ^ x.val) *
        (pvbsPartitionFn q l (A.erase i) * pvbsPartitionFn q l (C.erase j)) ≤
      (2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2) * pvbsMultiDecayRate q ^ l *
        (pvbsPartitionFn q l A * pvbsPartitionFn q l C) := by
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
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_pow₀ hqi1.le)
              (Finset.mem_filter.mp hx).2.le) (by positivity)
        _ = (‖q i‖ ^ 2) ^ k * ∑ x ∈ univ.filter (fun x : Fin l => x.val < k),
              (‖q j‖ ^ 2) ^ x.val := (Finset.mul_sum _ _ _).symm
        _ ≤ (‖q i‖ ^ 2) ^ k * ∑ x : Fin l, (‖q j‖ ^ 2) ^ x.val :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => by positivity) (by positivity)
        _ ≤ (‖q i‖ ^ 2) ^ k * (1 - ‖q j‖ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_sum_le_of_lt_one (sq_nonneg _)
              (pow_lt_one₀ hqj0.le hqj1 two_ne_zero) l) (by positivity)
    · calc ∑ x ∈ univ.filter (fun x : Fin l => ¬ x.val < k),
            (‖q i‖ ^ 2) ^ x.val * (‖q j‖ ^ 2) ^ x.val
          ≤ ∑ x ∈ univ.filter (fun x : Fin l => ¬ x.val < k),
              (‖q i‖ ^ 2) ^ x.val * (‖q j‖ ^ 2) ^ k := Finset.sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sq_nonneg _)
              (pow_le_one₀ hqj0.le hqj1.le) (not_lt.mp (Finset.mem_filter.mp hx).2))
              (by positivity)
        _ = (‖q j‖ ^ 2) ^ k * ∑ x ∈ univ.filter (fun x : Fin l => ¬ x.val < k),
              (‖q i‖ ^ 2) ^ x.val := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        _ ≤ (‖q j‖ ^ 2) ^ k * ∑ x : Fin l, (‖q i‖ ^ 2) ^ x.val :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun _ _ _ => by positivity) (by positivity)
        _ ≤ (‖q j‖ ^ 2) ^ k * ((‖q i‖ ^ 2) ^ l / (‖q i‖ ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_left
              (geom_sum_le_of_one_lt (one_lt_pow₀ hqi1 two_ne_zero) l) (by positivity)
  have ht1 : (‖q i‖ ^ 2) ^ k * (1 - ‖q j‖ ^ 2)⁻¹ * (‖q i‖⁻¹ ^ 2) ^ l ≤
      pvbsGapDenomSum q * pvbsMultiDecayRate q ^ l := by
    have hc : (‖q i‖ ^ 2) ^ k * (‖q i‖⁻¹ ^ 2) ^ l = ‖q i‖⁻¹ ^ l := by
      rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, hlk,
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
          rw [div_eq_mul_inv, ← pow_mul, hlk]; ring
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
  have h1j : 0 < 1 - ‖q j‖ ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ hqj0.le hqj1 two_ne_zero)
  have h1i : 0 < ‖q i‖ ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ hqi1 two_ne_zero)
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
  classical
  let l := 2 * k
  have hdisj : Disjoint A C := Finset.disjoint_left.mpr fun i hiA hiC =>
    not_lt_of_gt (hA i hiA) (hC i hiC)
  let wtSq (σ : Cfg (n + 1) l) : ℝ := ∏ x : Fin l, (‖extP q (σ x)‖ ^ 2) ^ x.val
  let sA : Finset (Cfg (n + 1) l) :=
    univ.filter fun u => NoDuplicateSpecies u ∧ pvbsSpeciesSet u = A
  let sC : Finset (Cfg (n + 1) l) :=
    univ.filter fun w => NoDuplicateSpecies w ∧ pvbsSpeciesSet w = C
  let sGood := (sA ×ˢ sC).filter fun p => ∀ x : Fin l, p.1 x = 0 ∨ p.2 x = 0
  let sBad := (sA ×ˢ sC).filter fun p => ¬ ∀ x : Fin l, p.1 x = 0 ∨ p.2 x = 0
  have hgood_eq : pvbsPartitionFn q l (A ∪ C) = ∑ p ∈ sGood, wtSq p.1 * wtSq p.2 :=
    pvbsPartitionFn_union_eq_sum_compatible q l hdisj
  have hprod_eq : pvbsPartitionFn q l A * pvbsPartitionFn q l C =
      ∑ p ∈ sA ×ˢ sC, wtSq p.1 * wtSq p.2 := by
    rw [pvbsPartitionFn, pvbsPartitionFn, ← Finset.sum_filter, ← Finset.sum_filter,
      Finset.sum_mul_sum, ← Finset.sum_product']
  have hsplit := Finset.sum_filter_add_sum_filter_not (sA ×ˢ sC)
    (fun p : Cfg (n + 1) l × Cfg (n + 1) l => ∀ x : Fin l, p.1 x = 0 ∨ p.2 x = 0)
    (fun p => wtSq p.1 * wtSq p.2)
  change (∑ p ∈ sGood, wtSq p.1 * wtSq p.2) + (∑ p ∈ sBad, wtSq p.1 * wtSq p.2) = _ at hsplit
  have hbad_nn : 0 ≤ ∑ p ∈ sBad, wtSq p.1 * wtSq p.2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
  refine ⟨by linarith only [hgood_eq, hprod_eq, hsplit, hbad_nn], ?_⟩
  rw [hprod_eq, hgood_eq, show (∑ p ∈ sA ×ˢ sC, wtSq p.1 * wtSq p.2) -
      (∑ p ∈ sGood, wtSq p.1 * wtSq p.2) = ∑ p ∈ sBad, wtSq p.1 * wtSq p.2 by
        linarith only [hsplit]]
  have hunion : (∑ p ∈ sBad, wtSq p.1 * wtSq p.2) ≤
      ∑ i ∈ A, ∑ j ∈ C, ∑ x : Fin l,
        (∑ u : Cfg (n + 1) l, if NoDuplicateSpecies u ∧ pvbsSpeciesSet u = A ∧ u x = i.succ
          then wtSq u else 0) *
        (∑ w : Cfg (n + 1) l, if NoDuplicateSpecies w ∧ pvbsSpeciesSet w = C ∧ w x = j.succ
          then wtSq w else 0) := by
    have hrhs : (∑ i ∈ A, ∑ j ∈ C, ∑ x : Fin l,
        (∑ u : Cfg (n + 1) l, if NoDuplicateSpecies u ∧ pvbsSpeciesSet u = A ∧ u x = i.succ
          then wtSq u else 0) *
        (∑ w : Cfg (n + 1) l, if NoDuplicateSpecies w ∧ pvbsSpeciesSet w = C ∧ w x = j.succ
          then wtSq w else 0)) =
        ∑ p ∈ sA ×ˢ sC, (wtSq p.1 * wtSq p.2) *
          (∑ i ∈ A, ∑ j ∈ C, ∑ x : Fin l, if p.1 x = i.succ ∧ p.2 x = j.succ then (1 : ℝ) else 0) :=
      by
      have hpair : ∀ (i j : Fin n) (x : Fin l),
          (∑ u : Cfg (n + 1) l, if NoDuplicateSpecies u ∧ pvbsSpeciesSet u = A ∧ u x = i.succ
            then wtSq u else 0) *
          (∑ w : Cfg (n + 1) l, if NoDuplicateSpecies w ∧ pvbsSpeciesSet w = C ∧ w x = j.succ
            then wtSq w else 0) =
          ∑ p ∈ (univ : Finset (Cfg (n + 1) l)) ×ˢ univ,
            (if NoDuplicateSpecies p.1 ∧ pvbsSpeciesSet p.1 = A ∧ p.1 x = i.succ
              then wtSq p.1 else 0) *
            (if NoDuplicateSpecies p.2 ∧ pvbsSpeciesSet p.2 = C ∧ p.2 x = j.succ
              then wtSq p.2 else 0) := fun i j x => by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
      simp_rw [hpair]
      have hcomm1 : ∀ i ∈ A, ∀ j ∈ C,
          (∑ x : Fin l, ∑ p ∈ (univ : Finset (Cfg (n + 1) l)) ×ˢ univ,
            (if NoDuplicateSpecies p.1 ∧ pvbsSpeciesSet p.1 = A ∧ p.1 x = i.succ
              then wtSq p.1 else 0) *
            (if NoDuplicateSpecies p.2 ∧ pvbsSpeciesSet p.2 = C ∧ p.2 x = j.succ
              then wtSq p.2 else 0)) =
          ∑ p ∈ (univ : Finset (Cfg (n + 1) l)) ×ˢ univ, ∑ x : Fin l,
            (if NoDuplicateSpecies p.1 ∧ pvbsSpeciesSet p.1 = A ∧ p.1 x = i.succ
              then wtSq p.1 else 0) *
            (if NoDuplicateSpecies p.2 ∧ pvbsSpeciesSet p.2 = C ∧ p.2 x = j.succ
              then wtSq p.2 else 0) := fun _ _ _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hcomm1 i hi j hj,
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      have hsub : sA ×ˢ sC ⊆ (univ : Finset (Cfg (n + 1) l)) ×ˢ univ :=
        Finset.product_subset_product (Finset.subset_univ _) (Finset.subset_univ _)
      rw [← Finset.sum_subset hsub]
      · simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp' := Finset.mem_product.mp hp
        have hu := (Finset.mem_filter.mp hp'.1).2; have hw := (Finset.mem_filter.mp hp'.2).2
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun x _ => by
            by_cases h1 : p.1 x = i.succ <;> by_cases h2 : p.2 x = j.succ <;> simp [hu, hw, h1, h2]
      · intro p _ hpnot
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun x _ => ?_
        split_ifs with h1 h2
        · exfalso; exact hpnot (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, h1.2.1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.1, h2.2.1⟩⟩)
        · simp
        · simp
        · simp
    rw [hrhs]
    refine (Finset.sum_le_sum fun p hp => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun _ _ _ => mul_nonneg (mul_nonneg
        (Finset.prod_nonneg fun _ _ => by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
    obtain ⟨hprod, hnot⟩ := Finset.mem_filter.mp hp
    push Not at hnot; obtain ⟨x₀, hx1, hx2⟩ := hnot
    obtain ⟨i₀, hi₀⟩ := Fin.exists_succ_eq.mpr hx1; obtain ⟨j₀, hj₀⟩ := Fin.exists_succ_eq.mpr hx2
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp hprod
    have hiA : i₀ ∈ A := (Finset.mem_filter.mp hu).2.2 ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, hi₀.symm⟩
    have hjC : j₀ ∈ C := (Finset.mem_filter.mp hw).2.2 ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₀, hj₀.symm⟩
    have h1 : (1 : ℝ) ≤ ∑ x : Fin l, if p.1 x = i₀.succ ∧ p.2 x = j₀.succ then 1 else 0 := by
      simpa [hi₀.symm, hj₀.symm] using Finset.single_le_sum
        (f := fun x : Fin l => if p.1 x = i₀.succ ∧ p.2 x = j₀.succ then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ x₀)
    have h2 : (∑ x : Fin l, if p.1 x = i₀.succ ∧ p.2 x = j₀.succ then (1 : ℝ) else 0) ≤
        ∑ j ∈ C, ∑ x : Fin l, if p.1 x = i₀.succ ∧ p.2 x = j.succ then (1 : ℝ) else 0 :=
      Finset.single_le_sum
        (f := fun j => ∑ x : Fin l, if p.1 x = i₀.succ ∧ p.2 x = j.succ then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) hjC
    have h3 := Finset.single_le_sum
      (f := fun i => ∑ j ∈ C, ∑ x : Fin l, if p.1 x = i.succ ∧ p.2 x = j.succ then (1 : ℝ) else 0)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> norm_num) hiA
    have hnn : 0 ≤ wtSq p.1 * wtSq p.2 := mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
    simpa using mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) hnn
  rw [← hprod_eq]
  calc ∑ p ∈ sBad, wtSq p.1 * wtSq p.2
      ≤ ∑ i ∈ A, ∑ j ∈ C, (∑ x : Fin l, (‖q i‖ ^ 2) ^ x.val * (‖q j‖ ^ 2) ^ x.val) *
          (pvbsPartitionFn q l (A.erase i) * pvbsPartitionFn q l (C.erase j)) := by
        refine hunion.trans (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_)
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun x _ => ?_
        have hnn1 : 0 ≤ (‖q i‖ ^ 2) ^ x.val * pvbsPartitionFn q l (A.erase i) :=
          mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q l _)
        calc _ ≤ ((‖q i‖ ^ 2) ^ x.val * pvbsPartitionFn q l (A.erase i)) *
              ((‖q j‖ ^ 2) ^ x.val * pvbsPartitionFn q l (C.erase j)) :=
            mul_le_mul (sum_wtSq_at_site_le q l A hi x) (sum_wtSq_at_site_le q l C hj x)
              (Finset.sum_nonneg fun _ _ => by
                split_ifs
                · exact Finset.prod_nonneg fun _ _ => by positivity
                · exact le_rfl) hnn1
          _ = _ := by ring
    _ ≤ ∑ _i ∈ A, ∑ _j ∈ C, (2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2) *
          pvbsMultiDecayRate q ^ l * (pvbsPartitionFn q l A * pvbsPartitionFn q l C) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          pvbsPartitionFn_erase_pair_le hq0 rfl hk hi hj (hA i hi) (hC j hj)
    _ = ((A.card : ℝ) * (C.card : ℝ)) *
          ((2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2) * pvbsMultiDecayRate q ^ l *
            (pvbsPartitionFn q l A * pvbsPartitionFn q l C)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ((n : ℝ) ^ 2) *
          ((2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2) * pvbsMultiDecayRate q ^ l *
            (pvbsPartitionFn q l A * pvbsPartitionFn q l C)) := by
        have hAn : (A.card : ℝ) ≤ n := by exact_mod_cast (by simpa using A.card_le_univ)
        have hCn : (C.card : ℝ) ≤ n := by exact_mod_cast (by simpa using C.card_le_univ)
        have hAC : (A.card : ℝ) * (C.card : ℝ) ≤ (n : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul hAn hCn (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        refine mul_le_mul_of_nonneg_right hAC ?_
        have := pvbsGapDenomSum_nonneg q; have := pvbsMultiDecayRate_nonneg q
        have := pvbsPartitionFn_nonneg q l A; have := pvbsPartitionFn_nonneg q l C; positivity
    _ = _ := by ring

end MPSTensor
