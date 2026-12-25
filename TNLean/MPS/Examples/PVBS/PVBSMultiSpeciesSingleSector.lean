/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesSectorBounds
import TNLean.Algebra.InstanceShortcuts
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Single-Occupancy Sector Martingale C3 Bound for Multi-Species PVBS

This module computes the exact squared norm of the suffix ground projection applied to a
single-occupancy sector vector (`norm_sq_starProjection_tailGroundSpace_single_eq`) and proves the
exponential active-volume martingale C3 bound on every single-occupancy species sector `S ⊆ Fin n`
(`norm_sq_starProjection_tailGroundSpace_single_le`). The rows of the projection that miss a species
with `‖q i‖ > 1` are small; every other row is nearly proportional to the ground-state weights on
the entries without a left-localized species, so the orthogonality to the ground state cancels it.

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States",
  Phys. Rev. B 86, 035149 (2012), arXiv:1112.4097.
- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States and the Classification of
  Gapped Phases", Comm. Math. Phys. 329, 509-544 (2014), arXiv:1212.3718, Section 3.
-/

@[expose] public section

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix
open ManyBody
open Finset (univ)

open scoped PVBS

variable {n : ℕ}

private theorem norm_add_sq_le_two (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg (x + y)) (norm_add_le x y) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- Sum over the subsets of `S` that contain a given element `a` of `S`. -/
private theorem sum_powerset_erase_insert {α E : Type*} [DecidableEq α] [AddCommMonoid E]
    {S : Finset α} {a : α} (ha : a ∈ S) (F : Finset α → E) (hF : ∀ B, a ∉ B → F B = 0) :
    ∑ B ∈ (S.erase a).powerset, F (insert a B) = ∑ B ∈ S.powerset, F B := by
  conv_rhs => rw [← Finset.insert_erase ha, Finset.sum_powerset_insert (Finset.notMem_erase a S)]
  rw [Finset.sum_eq_zero fun B hB =>
    hF B (Finset.subset_erase.mp (Finset.mem_powerset.mp hB)).2, zero_add]

/-- Exact squared norm of the suffix ground projection applied to a single-occupancy sector vector.
-/
theorem norm_sq_starProjection_tailGroundSpace_single_eq {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hη : IsPVBSExchangePhase η) {K l : ℕ} (hl : n ≤ l)
    (S : Finset (Fin n)) (c₀ : ℂ) (c : Fin n → ℂ) :
    let M := K + l
    let d : Option (Fin n) → ℂ := Option.elim' c₀
      fun a => if a ∈ S then c a / pvbsSplitCoeff q η M (S.erase a) {a} else 0
    let μ (B : Finset (Fin n)) : ℝ :=
      (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B)
    let p (B : Finset (Fin n)) : Option (Fin n) → ℝ := Option.elim' (pvbsPartitionFn q l B)
      fun a => if a ∈ B then (‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l (B.erase a) else 0
    ‖(pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection
        (pvbsMultiSingleSectorVec q η M S c₀ c)‖ ^ 2 =
      ∑ B ∈ S.powerset, μ B * ‖∑ t ∈ insert none (S.image some), (p B t : ℂ) * d t‖ ^ 2 /
        pvbsPartitionFn q (l + 1) B := by
  classical
  intro M d μ p
  let Φ (B : Finset (Fin n)) := pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) B)
  let Iall : Finset (Option (Fin n)) := insert none (S.image some)
  let F (t : Option (Fin n)) (B : Finset (Fin n)) : MSpace n (K + (l + 1)) :=
    (pvbsSplitCoeff q η K (S \ B) B * ((p B t : ℂ) * d t) / (pvbsPartitionFn q (l + 1) B : ℂ)) •
      Φ B
  have hsome (a : Fin n) (ha : a ∈ S) : c a • (pvbsMultiOpenTailGroundSpace q η K
      (l + 1)).starProjection (pvbsMultiSnocVec (ψOpen q η M (S.erase a)) a.succ) =
        ∑ B ∈ S.powerset, F (some a) B := by
    rw [← sum_powerset_erase_insert ha (F (some a)) fun B hB => by
        simp [F, p, ite_eq_right hB],
      starProjection_tailGroundSpace_snoc_succ hq0 hη hl, Finset.erase_idem, Finset.smul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨hBS, haB⟩ := Finset.subset_erase.mp (Finset.mem_powerset.mp hB)
    have hsd : S.erase a \ B = S \ insert a B := by ext x; simp; tauto
    have hun : S \ insert a B ∪ B = S.erase a := by
      rw [← hsd, Finset.sdiff_union_of_subset (Finset.mem_powerset.mp hB)]
    have hγ : pvbsSplitCoeff q η M (S.erase a) {a} ≠ 0 :=
      mul_ne_zero (norm_pos_iff.mp (by rw [norm_pvbsCrossPhase hη]; exact zero_lt_one))
        (pow_ne_zero _ (by simp [hq0 a]))
    have hsplit := pvbsSplitCoeff_mul_snoc q η K l
      (Finset.sdiff_disjoint : Disjoint (S \ insert a B) (insert a B))
      (Finset.mem_insert_self a B)
    rw [Finset.erase_insert haB, hun] at hsplit
    have hα : pvbsSplitCoeff q η l B {a} * star (pvbsSplitCoeff q η l B {a}) =
        (((‖q a‖ ^ 2) ^ l : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        show ‖pvbsSplitCoeff q η l B {a}‖ ^ 2 = (‖q a‖ ^ 2) ^ l by
          simpa using norm_pvbsSplitCoeff hη l B {a}]
    dsimp only [F, Φ, p, d, Option.elim'_some]
    rw [smul_smul, hsd, ite_eq_left (Finset.mem_insert_self a B), ite_eq_left ha,
      Finset.erase_insert haB, Complex.ofReal_mul, ← hα,
      eq_div_of_mul_eq hγ hsplit]
    congr 1; ring
  have hP_eq : (pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection
      (pvbsMultiSingleSectorVec q η M S c₀ c) = ∑ B ∈ S.powerset,
        (pvbsSplitCoeff q η K (S \ B) B * (∑ t ∈ Iall, (p B t : ℂ) * d t) /
          (pvbsPartitionFn q (l + 1) B : ℂ)) • Φ B := by
    simp_rw [Finset.mul_sum, Finset.sum_div, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), pvbsMultiSingleSectorVec, map_add,
      map_smul, map_sum, starProjection_tailGroundSpace_snoc_zero hq0 hη hl S, Finset.smul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun B _ => ?_)
      (Finset.sum_congr rfl fun a ha => (map_smul _ _ _).trans (hsome a ha))
    rw [smul_smul]; congr 1; dsimp [p, d]; ring
  rw [hP_eq]
  exact norm_sq_sum_smul_pvbsMultiAppendVec hq0 hη (by omega) S (f := id)
    (Function.injective_id.injOn) _

/-- Weighted Cauchy--Schwarz bound for coefficients `x t` dominated by multiples `c * w t` of
nonnegative weights. -/
private theorem norm_sum_real_mul_sq_le_of_abs_le {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {c : ℝ}
    (hw : ∀ t ∈ s, 0 ≤ w t) (hx : ∀ t ∈ s, |x t| ≤ c * w t) (d : ι → ℂ) :
    ‖∑ t ∈ s, (x t : ℂ) * d t‖ ^ 2 ≤ c ^ 2 * (∑ t ∈ s, w t) * ∑ t ∈ s, w t * ‖d t‖ ^ 2 := by
  have h : ‖∑ t ∈ s, (x t : ℂ) * d t‖ ≤ c * ∑ t ∈ s, w t * ‖d t‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le s _).trans (Finset.sum_le_sum fun t ht => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx t ht) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun t ht => mul_nonneg (hw t ht) (sq_nonneg _)) fun t _ => le_of_eq (by ring)) (sq_nonneg c)

/-- A row `x` that is nearly proportional to the weights `w` on `I₁` has a small pairing with every
`d` satisfying `∑ w d = 0`, apart from its entries on `I₂`: subtract `ρ ∑ w d` and apply the
Cauchy--Schwarz inequality. -/
private theorem norm_sum_sq_div_le_of_sum_eq_zero {ι : Type*} [DecidableEq ι] {I₁ I₂ : Finset ι}
    (hI : Disjoint I₁ I₂) {w x : ι → ℝ} {d : ι → ℂ} {ρ κ θ Z : ℝ} (hw : ∀ t, 0 ≤ w t)
    (hwd : ∑ t ∈ I₁ ∪ I₂, (w t : ℂ) * d t = 0) (hρ : 0 ≤ ρ) (hκ : κ ≤ 1 / 2) (hθ0 : 0 ≤ θ)
    (hx : ∀ t ∈ I₁, |x t - ρ * w t| ≤ κ * (ρ * w t))
    (hθ : ∑ t ∈ I₂, w t ≤ θ * ∑ t ∈ I₁, w t) (hZ : 0 < Z) (hxZ : ∑ t ∈ I₁, x t ≤ Z) :
    ‖∑ t ∈ I₁ ∪ I₂, (x t : ℂ) * d t‖ ^ 2 / Z ≤
      8 * (κ ^ 2 + θ) * (∑ t ∈ I₁ ∪ I₂, w t * ‖d t‖ ^ 2) * ρ +
        2 * (‖∑ t ∈ I₂, (x t : ℂ) * d t‖ ^ 2 / Z) := by
  let W := ∑ t ∈ I₁, w t; let N := ∑ t ∈ I₁ ∪ I₂, w t * ‖d t‖ ^ 2
  let a := ∑ t ∈ I₁, ((x t - ρ * w t : ℝ) : ℂ) * d t
  let b := ∑ t ∈ I₂, (w t : ℂ) * d t; let e := ∑ t ∈ I₂, (x t : ℂ) * d t
  have hW : 0 ≤ W := Finset.sum_nonneg fun t _ => hw t
  have hN {I : Finset ι} (h : I ⊆ I₁ ∪ I₂) : ∑ t ∈ I, w t * ‖d t‖ ^ 2 ≤ N :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun t _ _ => mul_nonneg (hw t) (sq_nonneg _)
  have hN0 : 0 ≤ N := (hN (Finset.empty_subset _)).trans' (by simp)
  have ha : ‖a‖ ^ 2 ≤ (κ * ρ) ^ 2 * W * N :=
    (norm_sum_real_mul_sq_le_of_abs_le (c := κ * ρ) (fun t _ => hw t)
      (fun t ht => (hx t ht).trans_eq (mul_assoc _ _ _).symm) d).trans
      (mul_le_mul_of_nonneg_left (hN Finset.subset_union_left) (by positivity))
  have hb : ‖b‖ ^ 2 ≤ θ * W * N :=
    (pvbsMulti_norm_sum_real_mul_sq_le I₂ (fun t _ => hw t) d).trans
      (mul_le_mul hθ (hN Finset.subset_union_right)
        (Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (sq_nonneg _))
        (by positivity))
  have hsum : ∑ t ∈ I₁ ∪ I₂, (x t : ℂ) * d t = (a + -((ρ : ℂ) * b)) + e := by
    rw [Finset.sum_union hI] at hwd ⊢
    have h : a = ∑ t ∈ I₁, (x t : ℂ) * d t - ρ * ∑ t ∈ I₁, (w t : ℂ) * d t := by
      dsimp only [a]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by push_cast; ring
    rw [h]; linear_combination (ρ : ℂ) * hwd
  have hWZ : ρ * W ≤ 2 * Z := by
    have h : ∑ t ∈ I₁, (1 / 2) * (ρ * w t) ≤ ∑ t ∈ I₁, x t := Finset.sum_le_sum fun t ht => by
      linarith [(abs_le.mp (hx t ht)).1,
        mul_le_mul_of_nonneg_right hκ (mul_nonneg hρ (hw t))]
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h
    linarith
  have h1 := norm_add_sq_le_two (a + -((ρ : ℂ) * b)) e
  have h2 := norm_add_sq_le_two a (-((ρ : ℂ) * b))
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ, mul_pow] at h2
  have hkey := mul_le_mul_of_nonneg_left hWZ (by positivity : 0 ≤ (κ ^ 2 + θ) * N * ρ)
  rw [hsum, div_le_iff₀ hZ, add_mul, mul_assoc 2, div_mul_cancel₀ _ hZ.ne']
  have hb' := mul_le_mul_of_nonneg_left hb (sq_nonneg ρ)
  linarith

/-- Weight of the prefix of length `K` in the row `B` of the sector `S`. -/
private def rowWeight (q : Fin n → ℂ) (K : ℕ) (S B : Finset (Fin n)) : ℝ :=
  (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B)

/-- Weight of the block of length `l` in the row `B`, with the last site empty (`none`) or occupied
by the species `a` (`some a`). -/
private def entryWeight (q : Fin n → ℂ) (l : ℕ) (B : Finset (Fin n)) : Option (Fin n) → ℝ :=
  Option.elim' (pvbsPartitionFn q l B)
    fun a => if a ∈ B then (‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l (B.erase a) else 0

private theorem rowWeight_nonneg (q : Fin n → ℂ) (K : ℕ) (S B : Finset (Fin n)) :
    0 ≤ rowWeight q K S B :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (pvbsPartitionFn_nonneg q K _)

private theorem entryWeight_nonneg (q : Fin n → ℂ) (l : ℕ) (B : Finset (Fin n))
    (t : Option (Fin n)) : 0 ≤ entryWeight q l B t := by
  cases t with
  | none => exact pvbsPartitionFn_nonneg q l B
  | some a =>
    dsimp [entryWeight]; split_ifs
    · exact mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q l _)
    · exact le_rfl

/-- The entries of a row sum to the partition function of the block with one more site. -/
private theorem sum_entryWeight (q : Fin n → ℂ) (l : ℕ) {S B : Finset (Fin n)} (hBS : B ⊆ S) :
    ∑ t ∈ insert none (S.image some), entryWeight q l B t = pvbsPartitionFn q (l + 1) B := by
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
    pvbsPartitionFn_succ]
  refine congrArg₂ (· + ·) rfl ?_
  dsimp [entryWeight]
  rw [← Finset.sum_filter, show S.filter (· ∈ B) = B from Finset.filter_mem_eq_inter.trans
    (Finset.inter_eq_right.mpr hBS)]

/-- Each column of the weights sums to the entry weight of the whole chain. -/
private theorem sum_rowWeight_mul_entryWeight (q : Fin n → ℂ) (K l : ℕ) {S : Finset (Fin n)}
    {t : Option (Fin n)} (ht : t ∈ insert none (S.image some)) :
    ∑ B ∈ S.powerset, rowWeight q K S B * entryWeight q l B t = entryWeight q (K + l) S t := by
  cases t with
  | none => simpa [rowWeight, entryWeight] using (pvbsPartitionFn_add q K l S).symm
  | some a =>
    have haS : a ∈ S := by simpa using ht
    rw [← sum_powerset_erase_insert haS _ fun B hB => by simp [entryWeight, hB]]
    dsimp [entryWeight]
    rw [ite_eq_left haS, pvbsPartitionFn_add q K l (S.erase a), pow_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    have haB : a ∉ B := (Finset.subset_erase.mp (Finset.mem_powerset.mp hB)).2
    rw [ite_eq_left (Finset.mem_insert_self a B), Finset.erase_insert haB, rowWeight,
      Finset.prod_insert haB, show S \ insert a B = S.erase a \ B by ext x; simp; tauto]
    ring

/-- A row missing a species `b` with `‖q b‖ > 1` has exponentially small weights. -/
private theorem rowWeight_mul_entryWeight_le {q : Fin n → ℂ} {K l : ℕ} (hl : n ≤ l)
    {S B : Finset (Fin n)} (hBS : B ⊆ S) {b : Fin n} (hbS : b ∈ S) (hbB : b ∉ B)
    (hqb : 1 < ‖q b‖) {t : Option (Fin n)} (ht : t ∈ insert none (S.image some)) :
    rowWeight q K S B * entryWeight q l B t ≤
      pvbsGapDenomSum q * pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l) *
        entryWeight q (K + l) S t := by
  let r := pvbsMultiDecayRate q; let Cgt := pvbsGapDenomSum q * pvbsBoundaryScale q
  let μ := rowWeight q K S; let p := entryWeight q l; let w := entryWeight q (K + l) S
  let Wtab (B : Finset (Fin n)) (t : Option (Fin n)) : ℝ := μ B * p B t
  have hr0 : 0 ≤ r := pvbsMultiDecayRate_nonneg q
  have hCgt0 : 0 ≤ Cgt := mul_nonneg (pvbsGapDenomSum_nonneg q) (pvbsBoundaryScale_pos q).le
  change Wtab B t ≤ Cgt * r ^ (2 * l) * w t
  have hbSB : b ∈ S \ B := Finset.mem_sdiff.mpr ⟨hbS, hbB⟩
  have hIB : insert b B ∈ S.powerset := Finset.mem_powerset.mpr (Finset.insert_subset hbS hBS)
  have hsdiff : (S \ B).erase b = S \ insert b B := by ext x; simp; tauto
  have hle_w : Wtab (insert b B) t ≤ w t := by
    change rowWeight q K S (insert b B) * entryWeight q l (insert b B) t ≤
      entryWeight q (K + l) S t
    rw [← sum_rowWeight_mul_entryWeight q K l ht]
    exact Finset.single_le_sum (f := fun C => rowWeight q K S C * entryWeight q l C t)
      (fun C _ => mul_nonneg (rowWeight_nonneg q K S C) (entryWeight_nonneg q l C t)) hIB
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle_w (by positivity))
  cases t with
  | none =>
    have hst := pvbsMulti_stepGt_bound (K := K) hl hbSB hbB hqb
    rw [hsdiff] at hst
    calc Wtab B none = (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) *
            (pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l B) :=
              by dsimp [Wtab, μ, p, rowWeight, entryWeight]; ring
      _ ≤ (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * (Cgt * r ^ (2 * l) *
            ((‖q b‖ ^ 2) ^ K * pvbsPartitionFn q K (S \ insert b B) *
              pvbsPartitionFn q l (insert b B))) :=
          mul_le_mul_of_nonneg_left hst (Finset.prod_nonneg fun _ _ => by positivity)
      _ = Cgt * r ^ (2 * l) * Wtab (insert b B) none := by
          dsimp [Wtab, μ, p, rowWeight, entryWeight]; rw [Finset.prod_insert hbB]; ring
  | some a =>
    by_cases haB : a ∈ B
    · have hab : a ≠ b := fun h => hbB (h ▸ haB)
      have hbBa : b ∉ B.erase a := fun h => hbB (Finset.mem_of_mem_erase h)
      have hst := pvbsMulti_stepGt_bound (K := K) hl hbSB hbBa hqb
      rw [hsdiff] at hst
      have hins_er : insert b (B.erase a) = (insert b B).erase a :=
        (Finset.erase_insert_of_ne hab.symm).symm
      calc Wtab B (some a)
          = (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * (‖q a‖ ^ 2) ^ l *
              (pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l (B.erase a)) := by
            dsimp [Wtab, μ, p, rowWeight, entryWeight]; rw [ite_eq_left haB]; ring
        _ ≤ (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * (‖q a‖ ^ 2) ^ l * (Cgt * r ^ (2 * l) *
              ((‖q b‖ ^ 2) ^ K * pvbsPartitionFn q K (S \ insert b B) *
                pvbsPartitionFn q l (insert b (B.erase a)))) :=
            mul_le_mul_of_nonneg_left hst (mul_nonneg (Finset.prod_nonneg fun _ _ => by
              positivity) (by positivity))
        _ = Cgt * r ^ (2 * l) * Wtab (insert b B) (some a) := by
            dsimp [Wtab, μ, p, rowWeight, entryWeight]
            rw [ite_eq_left (Finset.mem_insert_of_mem haB), Finset.prod_insert hbB, hins_er]
            ring
    · have h0 : Wtab B (some a) = 0 :=
        by dsimp [Wtab, p, entryWeight]; rw [ite_eq_right haB, mul_zero]
      rw [h0]; exact mul_nonneg (by positivity) (mul_nonneg (rowWeight_nonneg q K S _)
          (entryWeight_nonneg q l _ _))

/-- The rows missing one of the species in `A`, all with `‖q i‖ > 1`, have exponentially small
column sums. -/
private theorem sum_rowWeight_mul_entryWeight_not_subset_le {q : Fin n → ℂ} {K l : ℕ} (hl : n ≤ l)
    {S A : Finset (Fin n)} (hAS : A ⊆ S) (hA : ∀ i ∈ A, 1 < ‖q i‖) {t : Option (Fin n)}
    (ht : t ∈ insert none (S.image some)) :
    ∑ B ∈ S.powerset.filter (fun B => ¬ A ⊆ B), rowWeight q K S B * entryWeight q l B t ≤
      (2 : ℝ) ^ n * (pvbsGapDenomSum q * pvbsBoundaryScale q) *
        pvbsMultiDecayRate q ^ (2 * l) * entryWeight q (K + l) S t := by
  let R := S.powerset.filter fun B => ¬ A ⊆ B
  let x := pvbsGapDenomSum q * pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l) *
    entryWeight q (K + l) S t
  have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg (mul_nonneg (pvbsGapDenomSum_nonneg q)
    (pvbsBoundaryScale_pos q).le) (pow_nonneg (pvbsMultiDecayRate_nonneg q) _))
    (entryWeight_nonneg q _ S t)
  have hcard : R.card ≤ 2 ^ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans ((Finset.card_powerset S).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by simpa using S.card_le_univ)))
  calc ∑ B ∈ R, rowWeight q K S B * entryWeight q l B t
      ≤ ∑ _B ∈ R, x := Finset.sum_le_sum fun B hB => by
        obtain ⟨hBS, hAB⟩ := Finset.mem_filter.mp hB
        obtain ⟨b, hbA, hbB⟩ := Finset.not_subset.mp hAB
        exact rowWeight_mul_entryWeight_le hl (Finset.mem_powerset.mp hBS) (hAS hbA) hbB
          (hA b hbA) ht
    _ = (R.card : ℝ) * x := by simp [Finset.sum_const]
    _ ≤ (2 : ℝ) ^ n * x := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hx0
    _ = _ := by dsimp only [x]; ring

/-- The entries of a row at species with `‖q a‖ < 1` are exponentially small. -/
private theorem sum_entryWeight_image_some_le {q : Fin n → ℂ} (hq0 : ∀ i, q i ≠ 0) {l : ℕ}
    (hl : n ≤ l) {A : Finset (Fin n)} (hA : ∀ a ∈ A, ‖q a‖ < 1) (B : Finset (Fin n)) :
    ∑ t ∈ A.image some, entryWeight q l B t ≤
      (n : ℝ) * pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l) *
        pvbsPartitionFn q (l + 1) B := by
  let x := pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l) * pvbsPartitionFn q (l + 1) B
  have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg (pvbsBoundaryScale_pos q).le
    (pow_nonneg (pvbsMultiDecayRate_nonneg q) _)) (pvbsPartitionFn_nonneg q _ _)
  have hcard : (A.image some).card ≤ n := Finset.card_image_le.trans (by simpa using A.card_le_univ)
  calc ∑ t ∈ A.image some, entryWeight q l B t
      ≤ ∑ _t ∈ A.image some, x := Finset.sum_le_sum fun t ht => by
        obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp ht
        dsimp [entryWeight]; split_ifs with haB
        · simpa [x, Finset.insert_erase haB] using
            pvbsMulti_stepLt_bound hq0 hl (Finset.notMem_erase a B) (hA a haA)
        · exact hx0
    _ = ((A.image some).card : ℝ) * x := by simp [Finset.sum_const]
    _ ≤ (n : ℝ) * x := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hx0
    _ = _ := by dsimp only [x]; ring

/-- Adding species with `‖q j‖ < 1` to a row of species with `‖q i‖ > 1` multiplies its entries by a
partition function, up to an exponentially small relative error. -/
private theorem entryWeight_union_decouple {q : Fin n → ℂ} (hq0 : ∀ i, q i ≠ 0) {k : ℕ}
    (hkn : n ≤ 2 * k) {A C : Finset (Fin n)} (hA : ∀ i ∈ A, 1 < ‖q i‖) (hC : ∀ j ∈ C, ‖q j‖ < 1)
    {t : Option (Fin n)} (ht : t ∈ insert none (A.image some)) :
    0 ≤ pvbsPartitionFn q (2 * k) C * entryWeight q (2 * k) A t - entryWeight q (2 * k) (A ∪ C) t ∧
    pvbsPartitionFn q (2 * k) C * entryWeight q (2 * k) A t - entryWeight q (2 * k) (A ∪ C) t ≤
      2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2 *
        pvbsMultiDecayRate q ^ (2 * k) *
        (pvbsPartitionFn q (2 * k) C * entryWeight q (2 * k) A t) := by
  let l := 2 * k; let r := pvbsMultiDecayRate q; let p := entryWeight q l
  let Cdec := 2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2
  change 0 ≤ pvbsPartitionFn q l C * p A t - p (A ∪ C) t ∧
    pvbsPartitionFn q l C * p A t - p (A ∪ C) t ≤
      Cdec * r ^ l * (pvbsPartitionFn q l C * p A t)
  cases t with
  | none =>
    obtain ⟨h1, h2⟩ := pvbsPartitionFn_union_decouple hq0 hkn hA hC
    refine ⟨by dsimp [p, entryWeight]; linarith, ?_⟩
    dsimp [p, entryWeight, Cdec, r, l]; linarith
  | some a =>
    have haA : a ∈ A := by simpa using ht
    have haNotC : a ∉ C := fun haC => lt_asymm (hA a haA) (hC a haC)
    have hEr : (A ∪ C).erase a = A.erase a ∪ C := by
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem haNotC]
    obtain ⟨h1, h2⟩ := pvbsPartitionFn_union_decouple hq0 hkn
      (fun i hi => hA i (Finset.mem_of_mem_erase hi)) hC
    have hδeq : pvbsPartitionFn q l C * p A (some a) - p (A ∪ C) (some a) =
        (‖q a‖ ^ 2) ^ l * (pvbsPartitionFn q l (A.erase a) * pvbsPartitionFn q l C -
          pvbsPartitionFn q l (A.erase a ∪ C)) := by
      dsimp [p, entryWeight]; rw [ite_eq_left haA, ite_eq_left (Finset.mem_union_left C haA),
        hEr]; ring
    rw [hδeq]; refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr h1), ?_⟩
    calc (‖q a‖ ^ 2) ^ l * (pvbsPartitionFn q l (A.erase a) * pvbsPartitionFn q l C -
          pvbsPartitionFn q l (A.erase a ∪ C))
        ≤ (‖q a‖ ^ 2) ^ l * (Cdec * r ^ l *
            (pvbsPartitionFn q l (A.erase a) * pvbsPartitionFn q l C)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Cdec * r ^ l * (pvbsPartitionFn q l C * p A (some a)) := by
          dsimp [p, entryWeight]; rw [ite_eq_left haA]; ring

/-- In the whole chain the entry of a species with `‖q a‖ < 1` is exponentially small compared to
the entry with an empty last site. -/
private theorem entryWeight_some_le {q : Fin n → ℂ} (hq0 : ∀ i, q i ≠ 0) {K l : ℕ} (hl : n ≤ l)
    {S : Finset (Fin n)} {a : Fin n} (haS : a ∈ S) (hqa : ‖q a‖ < 1) :
    entryWeight q (K + l) S (some a) ≤
      pvbsBoundaryScale q * pvbsMultiDecayRate q ^ (2 * l) * entryWeight q (K + l) S none := by
  let r := pvbsMultiDecayRate q; let Pq := pvbsBoundaryScale q
  have hr0 : 0 ≤ r := pvbsMultiDecayRate_nonneg q
  have hqa0 : 0 < ‖q a‖ := norm_pos_iff.mpr (hq0 a)
  dsimp [entryWeight]; rw [ite_eq_left haS]
  have h1 := pvbsPartitionFn_insert_ge_left (L := K + l) (Finset.notMem_erase a S) hqa (by omega)
  rw [Finset.insert_erase haS] at h1
  have h2 : pvbsPartitionFn q (K + l) (S.erase a) ≤ ‖q a‖⁻¹ ^ (2 * n) * pvbsPartitionFn q (K + l)
      S := by
    have hpow : (‖q a‖ ^ 2) ^ n * ‖q a‖⁻¹ ^ (2 * n) = 1 := by
      rw [← pow_mul, inv_pow]; field_simp [hqa0.ne']
    calc pvbsPartitionFn q (K + l) (S.erase a)
        = ((‖q a‖ ^ 2) ^ n * pvbsPartitionFn q (K + l) (S.erase a)) * ‖q a‖⁻¹ ^ (2 * n) := by
          rw [mul_right_comm, hpow, one_mul]
      _ ≤ pvbsPartitionFn q (K + l) S * ‖q a‖⁻¹ ^ (2 * n) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hpow_le : (‖q a‖ ^ 2) ^ (K + l) ≤ r ^ (2 * l) := by
    calc (‖q a‖ ^ 2) ^ (K + l) ≤ (‖q a‖ ^ 2) ^ l :=
          pow_le_pow_of_le_one (sq_nonneg _) (by nlinarith only [hqa, norm_nonneg (q a)])
            (by omega)
      _ = ‖q a‖ ^ (2 * l) := by rw [← pow_mul]
      _ ≤ r ^ (2 * l) := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pvbsMultiDecayRate q hqa) _
  calc (‖q a‖ ^ 2) ^ (K + l) * pvbsPartitionFn q (K + l) (S.erase a)
      ≤ r ^ (2 * l) * (‖q a‖⁻¹ ^ (2 * n) * pvbsPartitionFn q (K + l) S) :=
        mul_le_mul hpow_le h2 (pvbsPartitionFn_nonneg q (K + l) _) (by positivity)
    _ = (‖q a‖⁻¹ ^ (2 * n) * r ^ (2 * l)) * pvbsPartitionFn q (K + l) S := by ring
    _ ≤ Pq * r ^ (2 * l) * pvbsPartitionFn q (K + l) S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (norm_inv_pow_le_pvbsBoundaryScale q a) (by positivity))
          (pvbsPartitionFn_nonneg q (K + l) S)

/-- Weighted Cauchy–Schwarz over a set of rows whose entries sum to at most `c Z`. -/
private theorem sum_mul_norm_sum_sq_div_le {ι κ : Type*} (R : Finset κ) (I : Finset ι)
    {μ Z : κ → ℝ} {p : κ → ι → ℝ} {c : ℝ} (d : ι → ℂ) (hμ : ∀ B, 0 ≤ μ B)
    (hp : ∀ B t, 0 ≤ p B t) (hZ : ∀ B ∈ R, 0 < Z B) (hc : ∀ B ∈ R, ∑ t ∈ I, p B t ≤ c * Z B) :
    ∑ B ∈ R, μ B * ‖∑ t ∈ I, (p B t : ℂ) * d t‖ ^ 2 / Z B ≤
      c * ∑ t ∈ I, (∑ B ∈ R, μ B * p B t) * ‖d t‖ ^ 2 := by
  have hrow (B : κ) : ∑ t ∈ I, μ B * p B t * ‖d t‖ ^ 2 =
      μ B * ∑ t ∈ I, p B t * ‖d t‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
  calc ∑ B ∈ R, μ B * ‖∑ t ∈ I, (p B t : ℂ) * d t‖ ^ 2 / Z B
      ≤ ∑ B ∈ R, c * ∑ t ∈ I, μ B * p B t * ‖d t‖ ^ 2 := Finset.sum_le_sum fun B hB => by
        rw [div_le_iff₀ (hZ B hB), hrow]
        have hcs := (pvbsMulti_norm_sum_real_mul_sq_le I (fun t _ => hp B t) d).trans
          (mul_le_mul_of_nonneg_right (hc B hB)
            (Finset.sum_nonneg fun t _ => mul_nonneg (hp B t) (sq_nonneg _)))
        exact (mul_le_mul_of_nonneg_left hcs (hμ B)).trans_eq (by ring)
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm

/-- The subsets of a disjoint union `A ∪ C` are the sets `A ∪ D` with `D ⊆ C` and the subsets that
do not contain `A`. -/
private theorem sum_powerset_union_split {α : Type*} [DecidableEq α] {S A C : Finset α}
    (hS : S = A ∪ C) (hd : Disjoint A C) (f : Finset α → ℝ) :
    ∑ B ∈ S.powerset, f B =
      ∑ D ∈ C.powerset, f (A ∪ D) + ∑ B ∈ S.powerset.filter (fun B => ¬ A ⊆ B), f B := by
  subst hS
  rw [← Finset.sum_filter_add_sum_filter_not (A ∪ C).powerset (fun B => A ⊆ B) f]
  congr 1
  refine (Finset.sum_bij (fun D _ => A ∪ D) (fun D hD => ?_) (fun D₁ h1 D₂ h2 heq => ?_)
    (fun B hB => ?_) fun _ _ => rfl).symm
  · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset_union_right (Finset.mem_powerset.mp hD)), Finset.subset_union_left⟩
  · have h := congrArg (· \ A) heq
    rwa [Finset.union_sdiff_cancel_left (hd.mono_right (Finset.mem_powerset.mp h1)),
      Finset.union_sdiff_cancel_left (hd.mono_right (Finset.mem_powerset.mp h2))] at h
  · obtain ⟨hBS, hAB⟩ := Finset.mem_filter.mp hB
    refine ⟨B \ A, Finset.mem_powerset.mpr fun x hx => ?_, Finset.union_sdiff_of_subset hAB⟩
    exact (Finset.mem_union.mp (Finset.mem_powerset.mp hBS (Finset.mem_sdiff.mp hx).1)).resolve_left
      (Finset.mem_sdiff.mp hx).2

/-- If the entries `x C` of a column with sum `w` decouple as `z C * P` up to a relative error `ε`,
and the remaining rows contribute at most `δ w`, then `x C` is `z C / Λ * w` up to a relative error
`δ + 2 ε`, where `Λ = ∑ m z`. -/
private theorem decoupled_entry_bound {κ : Type*} {T : Finset κ} {m z x : κ → ℝ}
    {P w bad ε δ Λ : ℝ} (hm : ∀ C ∈ T, 0 ≤ m C) (hz : ∀ C ∈ T, 0 ≤ z C) (hΛ : 0 < Λ)
    (hΛeq : Λ = ∑ C ∈ T, m C * z C)
    (hx : ∀ C ∈ T, 0 ≤ z C * P - x C ∧ z C * P - x C ≤ ε * (z C * P))
    (hw : w = ∑ C ∈ T, m C * x C + bad) (hw0 : 0 ≤ w) (hbad0 : 0 ≤ bad) (hbad : bad ≤ δ * w)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hδ0 : 0 ≤ δ) {C : κ} (hC : C ∈ T) :
    |x C - z C / Λ * w| ≤ (δ + 2 * ε) * (z C / Λ * w) := by
  have hy1 : ∑ C ∈ T, m C * x C ≤ Λ * P := by
    rw [hΛeq, Finset.sum_mul]
    refine Finset.sum_le_sum fun C hC => ?_
    linarith [mul_nonneg (hm C hC) (hx C hC).1]
  have hy2 : (1 - ε) * (Λ * P) ≤ ∑ C ∈ T, m C * x C := by
    rw [hΛeq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun C hC => ?_
    linarith [mul_le_mul_of_nonneg_left (hx C hC).2 (hm C hC)]
  have h1 : (1 - δ) * w ≤ Λ * P := by linarith
  have h2 : Λ * P ≤ (1 + 2 * ε) * w := by nlinarith
  have hzP : z C * P = z C / Λ * (Λ * P) := by field_simp
  have hρ : 0 ≤ z C / Λ := div_nonneg (hz C hC) hΛ.le
  have h3 := mul_le_mul_of_nonneg_left h1 hρ
  have h4 := mul_le_mul_of_nonneg_left h2 hρ
  obtain ⟨h5, h6⟩ := hx C hC
  rw [hzP] at h5 h6
  have h7 : 0 ≤ z C / Λ * w := mul_nonneg hρ hw0
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 - ε),
      mul_nonneg (mul_nonneg hε0 hδ0) h7]
  · linarith [mul_nonneg hδ0 h7]

/-- **Single-occupancy sector exponential C3 bound.** For every species set `S ⊆ Fin n`, every
even overlap length `l = 2 * k ≥ n` below the decoupling threshold, and every single-occupancy
sector vector `v_S` orthogonal to `ψ_{K+l+1}(S)`, the suffix projection contracts `v_S` by at most
`pvbsMultiC3Const q * r^(2l)` in squared norm. -/
theorem norm_sq_starProjection_tailGroundSpace_single_le {q : Fin n → ℂ} {η : Fin n → Fin n → ℂ}
    (hq0 : ∀ i, q i ≠ 0) (hq1 : ∀ i, ‖q i‖ ≠ 1) (hη : IsPVBSExchangePhase η)
    {K k : ℕ} (hkn : n ≤ 2 * k)
    (hthresh : ((2 : ℝ) ^ n * (pvbsGapDenomSum q * pvbsBoundaryScale q) +
        2 * (2 * (n : ℝ) ^ 2 * pvbsGapDenomSum q * pvbsBoundaryScale q ^ 2)) *
        pvbsMultiDecayRate q ^ (2 * k) ≤ 1 / 2)
    (S : Finset (Fin n)) (c₀ : ℂ) (c : Fin n → ℂ)
    (horthW : ⟪ψOpen q η (K + 2 * k + 1) S,
      pvbsMultiSingleSectorVec q η (K + 2 * k) S c₀ c⟫_ℂ = 0) :
    ‖(pvbsMultiOpenTailGroundSpace q η K (2 * k + 1)).starProjection
        (pvbsMultiSingleSectorVec q η (K + 2 * k) S c₀ c)‖ ^ 2 ≤
      pvbsMultiC3Const q * pvbsMultiDecayRate q ^ (2 * (2 * k)) *
        ‖pvbsMultiSingleSectorVec q η (K + 2 * k) S c₀ c‖ ^ 2 := by
  classical
  let l := 2 * k; let M := K + l; let r := pvbsMultiDecayRate q
  let Dq := pvbsGapDenomSum q; let Pq := pvbsBoundaryScale q; let Cgt := Dq * Pq
  let Cdec := 2 * (n : ℝ) ^ 2 * Dq * Pq ^ 2; let Cerr := (2 : ℝ) ^ n * Cgt + 2 * Cdec
  let Ctot := pvbsMultiC3Const q
  have hr0 := pvbsMultiDecayRate_nonneg q; have hr1 := pvbsMultiDecayRate_lt_one hq1
  have hDq0 := pvbsGapDenomSum_nonneg q; have hPq0 := pvbsBoundaryScale_pos q
  have hCgt0 : 0 ≤ Cgt := mul_nonneg hDq0 hPq0.le
  have hCdec0 : 0 ≤ Cdec := by positivity
  have hCdec_half : Cdec * r ^ l ≤ 1 / 2 := by
    have : Cdec ≤ Cerr := by
      dsimp [Cerr]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) hCgt0]
    exact le_trans (mul_le_mul_of_nonneg_right this (pow_nonneg hr0 l)) hthresh
  have hZpos (L : ℕ) (hL : n ≤ L) (T : Finset (Fin n)) : 0 < pvbsPartitionFn q L T :=
    pvbsPartitionFn_pos hq0 ((by simpa using T.card_le_univ : T.card ≤ n).trans hL)
  let vS := pvbsMultiSingleSectorVec q η M S c₀ c
  let d : Option (Fin n) → ℂ := Option.elim' c₀
    fun a => if a ∈ S then c a / pvbsSplitCoeff q η M (S.erase a) {a} else 0
  let w := entryWeight q M S; let μ := rowWeight q K S; let p := entryWeight q l
  let Sgt : Finset (Fin n) := S.filter fun i => 1 < ‖q i‖
  let Slt : Finset (Fin n) := S.filter fun i => ‖q i‖ < 1
  let Iall : Finset (Option (Fin n)) := insert none (S.image some)
  let Igt : Finset (Option (Fin n)) := insert none (Sgt.image some)
  let Ilt : Finset (Option (Fin n)) := Slt.image some
  have hSpart : S = Sgt ∪ Slt := by
    ext i; simp only [Sgt, Slt, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hi => (lt_or_gt_of_ne (hq1 i)).elim (fun h => Or.inr ⟨hi, h⟩)
      (fun h => Or.inl ⟨hi, h⟩), fun h => h.elim And.left And.left⟩
  have hSdisj : Disjoint Sgt Slt := Finset.disjoint_left.mpr fun i h1 h2 =>
    not_lt_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hgt (i : Fin n) (hi : i ∈ Sgt) : 1 < ‖q i‖ := (Finset.mem_filter.mp hi).2
  have hlt (i : Fin n) (hi : i ∈ Slt) : ‖q i‖ < 1 := (Finset.mem_filter.mp hi).2
  have hIpart : Iall = Igt ∪ Ilt := by
    change insert none (S.image some) = insert none (Sgt.image some) ∪ Slt.image some
    rw [Finset.insert_union, ← Finset.image_union, ← hSpart]
  have hIdisj : Disjoint Igt Ilt := Finset.disjoint_insert_left.mpr
    ⟨by simp [Ilt], (Finset.disjoint_image (Option.some_injective _)).mpr hSdisj⟩
  have hIgtIall : Igt ⊆ Iall := hIpart ▸ Finset.subset_union_left
  have hIltIall : Ilt ⊆ Iall := hIpart ▸ Finset.subset_union_right
  have hμ0 (B : Finset (Fin n)) : 0 ≤ μ B := rowWeight_nonneg q K S B
  have hp0 (B : Finset (Fin n)) (t : Option (Fin n)) : 0 ≤ p B t := entryWeight_nonneg q l B t
  have hw0 (t : Option (Fin n)) : 0 ≤ w t := entryWeight_nonneg q M S t
  have hnvS : ‖vS‖ ^ 2 = ∑ t ∈ Iall, w t * ‖d t‖ ^ 2 :=
    norm_sq_pvbsMultiSingleSectorVec hq0 hη M S c₀ c
  have hwd0 : ∑ t ∈ Iall, (w t : ℂ) * d t = 0 :=
    (inner_groundState_pvbsMultiSingleSectorVec hq0 hη M S c₀ c).symm.trans horthW
  have hPV_vS : ‖(pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection vS‖ ^ 2 =
      ∑ B ∈ S.powerset, μ B * ‖∑ t ∈ Iall, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B :=
    norm_sq_starProjection_tailGroundSpace_single_eq hq0 hη hkn S c₀ c
  let BadRows := S.powerset.filter fun B => ¬ Sgt ⊆ B
  have hcol (t : Option (Fin n)) (ht : t ∈ Iall) : w t =
      ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) * p (Sgt ∪ C) t + ∑ B ∈ BadRows, μ B * p B t := by
    rw [← sum_powerset_union_split hSpart hSdisj fun B => μ B * p B t]
    exact (sum_rowWeight_mul_entryWeight q K l ht).symm
  have hBad0 (t : Option (Fin n)) : 0 ≤ ∑ B ∈ BadRows, μ B * p B t :=
    Finset.sum_nonneg fun B _ => mul_nonneg (hμ0 B) (hp0 B t)
  have hBadCol (t : Option (Fin n)) (ht : t ∈ Iall) :
      ∑ B ∈ BadRows, μ B * p B t ≤ (2 : ℝ) ^ n * Cgt * r ^ (2 * l) * w t :=
    sum_rowWeight_mul_entryWeight_not_subset_le hkn (Finset.filter_subset _ _) hgt ht
  have hBadSum : ∑ B ∈ BadRows,
      μ B * ‖∑ t ∈ Iall, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B ≤
      (2 : ℝ) ^ n * Cgt * r ^ (2 * l) * ‖vS‖ ^ 2 := by
    refine (sum_mul_norm_sum_sq_div_le BadRows Iall (c := 1) d hμ0 hp0
      (fun B _ => hZpos (l + 1) (by omega) B) fun B hB => ?_).trans ?_
    · rw [one_mul]
      exact (sum_entryWeight q l (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)).le
    · rw [one_mul, hnvS, Finset.mul_sum]
      exact Finset.sum_le_sum fun t ht =>
        (mul_le_mul_of_nonneg_right (hBadCol t ht) (sq_nonneg _)).trans_eq (by ring)
  have hIltBound : ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) *
      ‖∑ t ∈ Ilt, (p (Sgt ∪ C) t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) (Sgt ∪ C) ≤
      (n : ℝ) * Pq * r ^ (2 * l) * ‖vS‖ ^ 2 := by
    refine (sum_mul_norm_sum_sq_div_le Slt.powerset Ilt (p := fun C => p (Sgt ∪ C)) d
      (fun C => hμ0 (Sgt ∪ C)) (fun C => hp0 (Sgt ∪ C))
      (fun C _ => hZpos (l + 1) (by omega) (Sgt ∪ C))
      fun C _ => sum_entryWeight_image_some_le hq0 hkn hlt (Sgt ∪ C)).trans ?_
    rw [hnvS]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hIltIall
        fun t _ _ => mul_nonneg (hw0 t) (sq_nonneg _))
    rw [hcol t (hIltIall ht)]; exact le_add_of_nonneg_right (hBad0 t)
  have hδ_bounds (C : Finset (Fin n)) (hC : C ∈ Slt.powerset) (t : Option (Fin n)) (ht : t ∈ Igt) :
      0 ≤ pvbsPartitionFn q l C * p Sgt t - p (Sgt ∪ C) t ∧
      pvbsPartitionFn q l C * p Sgt t - p (Sgt ∪ C) t ≤
        Cdec * r ^ l * (pvbsPartitionFn q l C * p Sgt t) :=
    entryWeight_union_decouple hq0 hkn hgt (fun j hj => hlt j (Finset.mem_powerset.mp hC hj)) ht
  let Λ : ℝ := ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) * pvbsPartitionFn q l C
  have hΛpos : 0 < Λ := by
    have hterm : 0 < μ (Sgt ∪ Slt) * pvbsPartitionFn q l Slt := by
      have hSdiff : S \ (Sgt ∪ Slt) = ∅ := by rw [← hSpart, Finset.sdiff_self]
      dsimp [μ, rowWeight]; rw [hSdiff, pvbsPartitionFn_empty, mul_one]
      exact mul_pos (Finset.prod_pos fun j _ =>
        pow_pos (sq_pos_of_pos (norm_pos_iff.mpr (hq0 j))) K) (hZpos l hkn Slt)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun C _ => mul_nonneg (hμ0 _) (pvbsPartitionFn_nonneg q l C))
      (Finset.mem_powerset.mpr Finset.Subset.rfl))
  have hentry (C : Finset (Fin n)) (hC : C ∈ Slt.powerset) (t : Option (Fin n)) (ht : t ∈ Igt) :
      |p (Sgt ∪ C) t - pvbsPartitionFn q l C / Λ * w t| ≤
        Cerr * r ^ l * (pvbsPartitionFn q l C / Λ * w t) := by
    have hr2_le : r ^ (2 * l) ≤ r ^ l := pow_le_pow_of_le_one hr0 hr1.le (by omega)
    rw [show Cerr * r ^ l = (2 : ℝ) ^ n * Cgt * r ^ l + 2 * (Cdec * r ^ l) by
      dsimp only [Cerr]; ring]
    exact decoupled_entry_bound (x := fun C => p (Sgt ∪ C) t) (fun C _ => hμ0 (Sgt ∪ C))
      (fun C _ => pvbsPartitionFn_nonneg q l C) hΛpos rfl (fun C hC => hδ_bounds C hC t ht)
      (hcol t (hIgtIall ht)) (hw0 t) (hBad0 t)
      ((hBadCol t (hIgtIall ht)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr2_le (by positivity)) (hw0 t)))
      (by positivity) hCdec_half (by positivity) hC
  have hwLt : ∑ t ∈ Ilt, w t ≤ (n : ℝ) * Pq * r ^ (2 * l) * ∑ t ∈ Igt, w t := by
    have hcard : (Ilt.card : ℝ) ≤ n := by
      exact_mod_cast Finset.card_image_le.trans (by simpa using Slt.card_le_univ)
    have hle (t : Option (Fin n)) (ht : t ∈ Ilt) :
        w t ≤ Pq * r ^ (2 * l) * ∑ t ∈ Igt, w t := by
      obtain ⟨a, haSlt, rfl⟩ := Finset.mem_image.mp ht
      exact (entryWeight_some_le hq0 hkn (Finset.mem_filter.mp haSlt).1 (hlt a haSlt)).trans
        (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun t _ => hw0 t)
          (Finset.mem_insert_self none _)) (by positivity))
    refine (Finset.sum_le_card_nsmul _ _ _ hle).trans ?_
    rw [nsmul_eq_mul, mul_assoc (n : ℝ), mul_assoc (n : ℝ)]
    exact mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => hw0 t))
  have hGood : ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) *
      ‖∑ t ∈ Iall, (p (Sgt ∪ C) t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) (Sgt ∪ C) ≤
      (8 * Cerr ^ 2 + 10 * ((n : ℝ) * Pq)) * r ^ (2 * l) * ‖vS‖ ^ 2 := by
    have hrow (C : Finset (Fin n)) (hC : C ∈ Slt.powerset) :=
      mul_le_mul_of_nonneg_left (norm_sum_sq_div_le_of_sum_eq_zero hIdisj (x := p (Sgt ∪ C)) hw0
        (hIpart ▸ hwd0) (div_nonneg (pvbsPartitionFn_nonneg q l C) hΛpos.le) hthresh
        (by positivity) (hentry C hC) hwLt (hZpos (l + 1) (by omega) (Sgt ∪ C)) (by
          rw [← sum_entryWeight q l (Finset.union_subset (Finset.filter_subset _ _)
            ((Finset.mem_powerset.mp hC).trans (Finset.filter_subset _ _)) : Sgt ∪ C ⊆ S)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hIgtIall fun t _ _ => hp0 _ t))
        (hμ0 (Sgt ∪ C))
    have hΛ1 : ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) * (pvbsPartitionFn q l C / Λ) = 1 := by
      simp_rw [← mul_div_assoc]; rw [← Finset.sum_div, div_self hΛpos.ne']
    simp_rw [← hIpart, ← hnvS, mul_add] at hrow
    simp_rw [mul_div_assoc] at hIltBound ⊢
    refine (Finset.sum_le_sum hrow).trans ?_
    rw [Finset.sum_add_distrib]
    simp_rw [mul_left_comm (μ _)]
    rw [← Finset.mul_sum, ← Finset.mul_sum, hΛ1, mul_one]
    have : (Cerr * r ^ l) ^ 2 = Cerr ^ 2 * r ^ (2 * l) := by rw [mul_pow, ← pow_mul, mul_comm l]
    rw [this]; linarith
  change ‖(pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection vS‖ ^ 2 ≤
    Ctot * r ^ (2 * l) * ‖vS‖ ^ 2
  rw [hPV_vS, sum_powerset_union_split hSpart hSdisj]
  have hCle : (2 : ℝ) ^ n * Cgt + (8 * Cerr ^ 2 + 10 * ((n : ℝ) * Pq)) ≤ Ctot := by
    have h1 : 0 ≤ (n : ℝ) * Pq := by positivity
    have : Ctot = (2 : ℝ) ^ n * Cgt + 34 * (n : ℝ) * Pq + 32 * Cerr ^ 2 + 16 * Cdec ^ 2 + Pq +
      Cgt := rfl
    nlinarith [sq_nonneg Cerr, sq_nonneg Cdec]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle
    (by positivity)) (sq_nonneg _))
  linarith

end MPSTensor
