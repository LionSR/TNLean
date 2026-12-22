/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
import TNLean.MPS.Examples.PVBS.PVBSMultiSpeciesSectorBounds

/-!
# Single-Occupancy Sector Martingale C3 Bound for Multi-Species PVBS

This module computes the exact squared norm of the suffix ground projection applied to a
single-occupancy sector vector (`norm_sq_starProjection_tailGroundSpace_single_eq`), isolates the
decoupled good-row right-localized variance estimate (`pvbsMulti_singleSector_goodIgt_le`), and
combines the bad-row, left-localized, and right-localized estimates to prove the exponential
active-volume martingale C3 bound on every single-occupancy species sector `S ⊆ Fin n`
(`norm_sq_starProjection_tailGroundSpace_single_le`).

## References

- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States",
  Phys. Rev. B 86, 035149 (2012), arXiv:1112.4097.
- S. Bachmann and B. Nachtergaele, "Product Vacua with Boundary States and the Classification of
  Gapped Phases", Comm. Math. Phys. 329, 509-544 (2014), arXiv:1212.3718, Section 3.
-/

noncomputable section

namespace MPSTensor

open scoped BigOperators InnerProductSpace ComplexOrder Matrix
open ManyBody
open Finset (univ)

local notation "MSpace" => fun n N => EuclideanSpace ℂ (Cfg (n + 1) N)
local notation "ψOpen" => pvbsMultiOpenGroundState

variable {n : ℕ}

private theorem norm_add_sq_le_two (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg (x + y)) (norm_add_le x y) 2
  nlinarith only [sq_nonneg (‖x‖ - ‖y‖), hsq]

private theorem norm_sub_sq_le_two (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two x (-y)

private theorem sum_real_mul_norm_sq_le {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (d : ι → ℂ) :
    (∑ i ∈ s, a i * ‖d i‖) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, a i * ‖d i‖ ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (a i))
    (fun i => Real.sqrt (a i) * ‖d i‖)
  have hL : ∑ i ∈ s, Real.sqrt (a i) * (Real.sqrt (a i) * ‖d i‖) = ∑ i ∈ s, a i * ‖d i‖ :=
    Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (ha i hi)]
  have hR1 : ∑ i ∈ s, Real.sqrt (a i) ^ 2 = ∑ i ∈ s, a i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (ha i hi)
  have hR2 : ∑ i ∈ s, (Real.sqrt (a i) * ‖d i‖) ^ 2 = ∑ i ∈ s, a i * ‖d i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (ha i hi)]
  rwa [hL, hR1, hR2] at h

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
  let V := pvbsMultiOpenTailGroundSpace q η K (l + 1)
  let Iall : Finset (Option (Fin n)) := insert none (S.image some)
  have hγne (a : Fin n) : pvbsSplitCoeff q η M (S.erase a) {a} ≠ 0 := by
    unfold pvbsSplitCoeff
    exact mul_ne_zero (norm_pos_iff.mp (by rw [norm_pvbsCrossPhase hη]; exact zero_lt_one))
      (pow_ne_zero _ (by simp [hq0 a]))
  have hP_eq : V.starProjection (pvbsMultiSingleSectorVec q η M S c₀ c) = ∑ B ∈ S.powerset,
      (pvbsSplitCoeff q η K (S \ B) B * (∑ t ∈ Iall, (p B t : ℂ) * d t) /
        (pvbsPartitionFn q (l + 1) B : ℂ)) •
        pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) B) := by
    dsimp only [V, M]
    rw [pvbsMultiSingleSectorVec, map_add, map_smul, map_sum,
      starProjection_tailGroundSpace_snoc_zero hq0 hη hl S]
    simp_rw [map_smul, starProjection_tailGroundSpace_snoc_succ hq0 hη hl]
    rw [Finset.smul_sum]
    have hreidx : (∑ a ∈ S, c a • ∑ B' ∈ ((S.erase a).erase a).powerset,
        (pvbsSplitCoeff q η K ((S.erase a) \ B') B' *
          (star (pvbsSplitCoeff q η l B' {a}) * (pvbsPartitionFn q l B' : ℂ)) /
            (pvbsPartitionFn q (l + 1) (insert a B') : ℂ)) •
          pvbsMultiAppendVec (ψOpen q η K ((S.erase a) \ B'))
            (ψOpen q η (l + 1) (insert a B'))) =
        ∑ B ∈ S.powerset, ∑ a ∈ B,
          (pvbsSplitCoeff q η K (S \ B) B * ((p B (some a) : ℂ) * d (some a)) /
            (pvbsPartitionFn q (l + 1) B : ℂ)) •
            pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) B) := by
      simp_rw [Finset.erase_idem, Finset.smul_sum, smul_smul]
      have hsw : (∑ a ∈ S, ∑ B' ∈ (S.erase a).powerset,
          (c a * (pvbsSplitCoeff q η K ((S.erase a) \ B') B' *
            (star (pvbsSplitCoeff q η l B' {a}) * (pvbsPartitionFn q l B' : ℂ)) /
              (pvbsPartitionFn q (l + 1) (insert a B') : ℂ))) •
            pvbsMultiAppendVec (ψOpen q η K ((S.erase a) \ B'))
              (ψOpen q η (l + 1) (insert a B'))) =
          ∑ a ∈ S, ∑ B ∈ S.powerset.filter (fun B => a ∈ B),
            (pvbsSplitCoeff q η K (S \ B) B * ((p B (some a) : ℂ) * d (some a)) /
              (pvbsPartitionFn q (l + 1) B : ℂ)) •
              pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) B) := by
        refine Finset.sum_congr rfl fun a haS => ?_
        refine Finset.sum_bij (fun B' _ => insert a B')
          (fun B' hB' => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            (Finset.insert_subset haS ((Finset.mem_powerset.mp hB').trans
              (Finset.erase_subset a S))), Finset.mem_insert_self a B'⟩)
          (fun B₁ h1 B₂ h2 heq => by
            have ha1 := (Finset.subset_erase.mp (Finset.mem_powerset.mp h1)).2
            have ha2 := (Finset.subset_erase.mp (Finset.mem_powerset.mp h2)).2
            have he := congrArg (·.erase a) heq
            rwa [Finset.erase_insert ha1, Finset.erase_insert ha2] at he)
          (fun B hB => ⟨B.erase a, Finset.mem_powerset.mpr
            (Finset.erase_subset_erase a (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)),
            Finset.insert_erase (Finset.mem_filter.mp hB).2⟩)
          (fun B' hB' => ?_)
        have hB'sub : B' ⊆ S.erase a := Finset.mem_powerset.mp hB'
        have haB' : a ∉ B' := (Finset.subset_erase.mp hB'sub).2
        have hsdiff : S.erase a \ B' = S \ insert a B' := by ext x; simp; tauto
        have hsplit_eq := pvbsSplitCoeff_mul_snoc q η K l
          (Finset.sdiff_disjoint : Disjoint (S \ insert a B') (insert a B'))
          (Finset.mem_insert_self a B')
        rw [Finset.erase_insert haB', show S \ insert a B' ∪ B' = S.erase a by
          ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
            Finset.mem_erase, not_or]
          exact ⟨fun h => h.elim (fun ⟨hxS, hxa, _⟩ => ⟨hxa, hxS⟩) (fun hxB' =>
              Finset.mem_erase.mp (hB'sub hxB')),
            fun ⟨hxa, hxS⟩ => if hxB' : x ∈ B' then Or.inr hxB'
              else Or.inl ⟨hxS, hxa, hxB'⟩⟩] at hsplit_eq
        have hαsq : pvbsSplitCoeff q η l B' {a} * star (pvbsSplitCoeff q η l B' {a}) =
            (((‖q a‖ ^ 2) ^ l : ℝ) : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            show ‖pvbsSplitCoeff q η l B' {a}‖ ^ 2 = (‖q a‖ ^ 2) ^ l by
              simpa using norm_pvbsSplitCoeff hη l B' {a}]
        rw [hsdiff]; congr 1
        dsimp [p, d]; rw [ite_eq_left (Finset.mem_insert_self a B'), ite_eq_left haS,
          Finset.erase_insert haB']
        push_cast at hαsq ⊢; rw [← hαsq]
        have hcoeff : c a * (pvbsSplitCoeff q η K (S \ insert a B') B' *
            star (pvbsSplitCoeff q η l B' {a})) =
            pvbsSplitCoeff q η K (S \ insert a B') (insert a B') *
              (pvbsSplitCoeff q η l B' {a} * star (pvbsSplitCoeff q η l B' {a})) *
              (c a / pvbsSplitCoeff q η M (S.erase a) {a}) := by
          have : pvbsSplitCoeff q η K (S \ insert a B') B' =
              pvbsSplitCoeff q η K (S \ insert a B') (insert a B') *
                pvbsSplitCoeff q η l B' {a} / pvbsSplitCoeff q η M (S.erase a) {a} := by
            rw [eq_div_iff (hγne a)]; exact hsplit_eq
          rw [this]; ring
        rw [RCLike.star_def] at hcoeff ⊢
        linear_combination (pvbsPartitionFn q l B' : ℂ) /
          (pvbsPartitionFn q (l + 1) (insert a B') : ℂ) * hcoeff
      rw [hsw]
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [← Finset.sum_filter,
        show S.filter (· ∈ B) = B from Finset.filter_mem_eq_inter.trans
          (Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hB))]
    rw [hreidx, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [← Finset.sum_smul, smul_smul, ← add_smul]; congr 1
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
      mul_add, add_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    · dsimp [p, d]; ring
    · refine Finset.sum_subset (Finset.mem_powerset.mp hB) fun a _ haB => ?_
      dsimp [p]; rw [ite_eq_right haB]; simp
  rw [hP_eq]
  have horth : ∀ B₁ ∈ S.powerset, ∀ B₂ ∈ S.powerset, B₁ ≠ B₂ →
      ⟪(pvbsSplitCoeff q η K (S \ B₁) B₁ * (∑ t ∈ Iall, (p B₁ t : ℂ) * d t) /
          (pvbsPartitionFn q (l + 1) B₁ : ℂ)) •
          pvbsMultiAppendVec (ψOpen q η K (S \ B₁)) (ψOpen q η (l + 1) B₁),
        (pvbsSplitCoeff q η K (S \ B₂) B₂ * (∑ t ∈ Iall, (p B₂ t : ℂ) * d t) /
          (pvbsPartitionFn q (l + 1) B₂ : ℂ)) •
          pvbsMultiAppendVec (ψOpen q η K (S \ B₂)) (ψOpen q η (l + 1) B₂)⟫_ℂ = 0 :=
    fun _ _ _ _ hne => by
      rw [inner_smul_left, inner_smul_right, inner_pvbsMultiAppendVec,
        inner_pvbsMultiOpenGroundState_eq_zero q η (l + 1) hne, mul_zero, mul_zero, mul_zero]
  rw [norm_sq_sum_of_inner_eq_zero horth]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hZ1 : 0 < pvbsPartitionFn q (l + 1) B :=
    pvbsPartitionFn_pos hq0 ((by simpa using B.card_le_univ : B.card ≤ n).trans (by omega))
  have hmn : ‖pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) B)‖ ^ 2 =
      pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q (l + 1) B := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (pvbsMultiAppendVec (ψOpen q η K (S \ B)) (ψOpen q η (l + 1) B))
    rw [inner_pvbsMultiAppendVec, inner_pvbsMultiOpenGroundState_self q hη,
      inner_pvbsMultiOpenGroundState_self q hη] at h
    exact Complex.ofReal_injective (by push_cast; exact h.symm)
  rw [norm_smul, mul_pow, hmn, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hZ1.le, div_pow, mul_pow, norm_pvbsSplitCoeff hη]
  dsimp only [μ, Iall]; field_simp [hZ1.ne']

/-- Abstract weighted-variance estimate for the decoupled good rows (`B = Sgt ∪ C`, `C ⊆ Slt`) and
right-localized columns (`t ∈ Igt`) inside a single-occupancy sector. -/
theorem pvbsMulti_singleSector_goodIgt_le
    {Sgt Slt : Finset (Fin n)} {Iall Igt Ilt : Finset (Option (Fin n))}
    {μ ZC ZU : Finset (Fin n) → ℝ} {p : Finset (Fin n) → Option (Fin n) → ℝ}
    {w : Option (Fin n) → ℝ} {d : Option (Fin n) → ℂ}
    {Zgt Λ Pq Cdec Cerr r normSqV : ℝ} {l : ℕ}
    (hIpart : Iall = Igt ∪ Ilt) (hIdisj : Disjoint Igt Ilt)
    (hnone : none ∈ Igt) (hIltCard : Ilt.card ≤ n)
    (hPq0 : 0 ≤ Pq) (hr0 : 0 ≤ r)
    (hZgt : 0 < Zgt) (hΛpos : 0 < Λ)
    (hΛeq : Λ = ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) * ZC C)
    (hμ0 : ∀ C ∈ Slt.powerset, 0 ≤ μ (Sgt ∪ C))
    (hZCpos : ∀ C ∈ Slt.powerset, 0 < ZC C)
    (hp0 : ∀ t ∈ Igt, 0 ≤ p Sgt t) (hw0 : ∀ t ∈ Iall, 0 ≤ w t)
    (hrowSumGt : ∑ t ∈ Igt, p Sgt t = Zgt)
    (hwd0 : ∑ t ∈ Iall, (w t : ℂ) * d t = 0)
    (hnvS : normSqV = ∑ t ∈ Iall, w t * ‖d t‖ ^ 2)
    (hδ_bounds : ∀ C ∈ Slt.powerset, ∀ t ∈ Igt,
      0 ≤ ZC C * p Sgt t - p (Sgt ∪ C) t ∧
      ZC C * p Sgt t - p (Sgt ∪ C) t ≤ Cdec * r ^ l * (ZC C * p Sgt t))
    (hZgood_ge : ∀ C ∈ Slt.powerset, (1 / 2 : ℝ) * ZC C * Zgt ≤ ZU (Sgt ∪ C))
    (hΛp_le_2w : ∀ t ∈ Igt, Λ * p Sgt t ≤ 2 * w t)
    (hw_le_2Λp : ∀ t ∈ Igt, w t ≤ 2 * (Λ * p Sgt t))
    (hErrBound : ∀ t ∈ Igt, |Λ * p Sgt t - w t| ≤ Cerr * r ^ l * w t)
    (hwLt_le : ∀ t ∈ Ilt, w t ≤ Pq * r ^ (2 * l) * w none) :
    ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) * ‖∑ t ∈ Igt, (p (Sgt ∪ C) t : ℂ) * d t‖ ^ 2 / ZU (Sgt ∪ C) ≤
      (16 * (n : ℝ) * Pq + 16 * Cerr ^ 2 + 8 * Cdec ^ 2) * r ^ (2 * l) * normSqV := by
  let Δ : ℂ := ∑ t ∈ Igt, (p Sgt t : ℂ) * d t
  have hnorm_nn : 0 ≤ normSqV := by
    rw [hnvS]; exact Finset.sum_nonneg fun t ht => mul_nonneg (hw0 t ht) (sq_nonneg _)
  have hsplit_C (C : Finset (Fin n)) (hC : C ∈ Slt.powerset) :
      μ (Sgt ∪ C) * ‖∑ t ∈ Igt, (p (Sgt ∪ C) t : ℂ) * d t‖ ^ 2 / ZU (Sgt ∪ C) ≤
        4 * (μ (Sgt ∪ C) * ZC C) * ‖Δ‖ ^ 2 / Zgt +
        4 * Cdec ^ 2 * r ^ (2 * l) * (μ (Sgt ∪ C) * ZC C) * ∑ t ∈ Igt, p Sgt t * ‖d t‖ ^ 2 := by
    have hZC := hZCpos C hC
    let δC : Option (Fin n) → ℝ := fun t => ZC C * p Sgt t - p (Sgt ∪ C) t
    have heq_sub : (∑ t ∈ Igt, (p (Sgt ∪ C) t : ℂ) * d t) =
        (ZC C : ℂ) * Δ - ∑ t ∈ Igt, (δC t : ℂ) * d t := by
      dsimp [Δ, δC]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by push_cast; ring
    have htri : ‖∑ t ∈ Igt, (p (Sgt ∪ C) t : ℂ) * d t‖ ^ 2 ≤
        2 * ZC C ^ 2 * ‖Δ‖ ^ 2 + 2 * ‖∑ t ∈ Igt, (δC t : ℂ) * d t‖ ^ 2 := by
      rw [heq_sub]; refine (norm_sub_sq_le_two _ _).trans_eq ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hZC.le, mul_pow]; ring
    have hδ_sq : ‖∑ t ∈ Igt, (δC t : ℂ) * d t‖ ^ 2 ≤
        Cdec ^ 2 * r ^ (2 * l) * ZC C ^ 2 * Zgt * ∑ t ∈ Igt, p Sgt t * ‖d t‖ ^ 2 := by
      have h1 : ‖∑ t ∈ Igt, (δC t : ℂ) * d t‖ ≤
          Cdec * r ^ l * ZC C * ∑ t ∈ Igt, p Sgt t * ‖d t‖ := by
        rw [Finset.mul_sum]; refine (norm_sum_le Igt _).trans (Finset.sum_le_sum fun t ht => ?_)
        have hδb := hδ_bounds C hC t ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδb.1]
        calc δC t * ‖d t‖ ≤ (Cdec * r ^ l * (ZC C * p Sgt t)) * ‖d t‖ :=
              mul_le_mul_of_nonneg_right hδb.2 (norm_nonneg _)
          _ = _ := by ring
      have hcs := sum_real_mul_norm_sq_le Igt hp0 d
      rw [hrowSumGt] at hcs
      calc ‖∑ t ∈ Igt, (δC t : ℂ) * d t‖ ^ 2
          ≤ (Cdec * r ^ l * ZC C * ∑ t ∈ Igt, p Sgt t * ‖d t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = Cdec ^ 2 * r ^ (2 * l) * ZC C ^ 2 * (∑ t ∈ Igt, p Sgt t * ‖d t‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm l 2]
        _ ≤ Cdec ^ 2 * r ^ (2 * l) * ZC C ^ 2 * (Zgt * ∑ t ∈ Igt, p Sgt t * ‖d t‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = _ := by ring
    have hden_pos : 0 < (1 / 2 : ℝ) * ZC C * Zgt := by positivity
    have hsum_nn : 0 ≤ ∑ t ∈ Igt, p Sgt t * ‖d t‖ ^ 2 :=
      Finset.sum_nonneg fun t ht => mul_nonneg (hp0 t ht) (sq_nonneg _)
    have hmu_nn := hμ0 C hC
    calc μ (Sgt ∪ C) * ‖∑ t ∈ Igt, (p (Sgt ∪ C) t : ℂ) * d t‖ ^ 2 / ZU (Sgt ∪ C)
        ≤ μ (Sgt ∪ C) * (2 * ZC C ^ 2 * ‖Δ‖ ^ 2 +
            2 * (Cdec ^ 2 * r ^ (2 * l) * ZC C ^ 2 * Zgt * ∑ t ∈ Igt, p Sgt t * ‖d t‖ ^ 2)) /
            ((1 / 2 : ℝ) * ZC C * Zgt) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [htri,
            hδ_sq]) hmu_nn)
            hden_pos (hZgood_ge C hC)
      _ = 4 * (μ (Sgt ∪ C) * ZC C) * ‖Δ‖ ^ 2 / Zgt +
          4 * Cdec ^ 2 * r ^ (2 * l) * (μ (Sgt ∪ C) * ZC C) * ∑ t ∈ Igt, p Sgt t * ‖d t‖ ^ 2 := by
          field_simp [hZC.ne', hZgt.ne']; ring
  have hΔ_bound : 4 * Λ * ‖Δ‖ ^ 2 / Zgt ≤
      (16 * (n : ℝ) * Pq + 16 * Cerr ^ 2) * r ^ (2 * l) * normSqV := by
    have hΛΔ : (Λ : ℂ) * Δ = -(∑ t ∈ Ilt, (w t : ℂ) * d t) +
        ∑ t ∈ Igt, ((Λ * p Sgt t - w t : ℝ) : ℂ) * d t := by
      have hsum_all : (∑ t ∈ Igt, (w t : ℂ) * d t) + ∑ t ∈ Ilt, (w t : ℂ) * d t = 0 := by
        rw [← Finset.sum_union hIdisj, ← hIpart]; exact hwd0
      dsimp [Δ]; rw [Finset.mul_sum]
      have hsub : ∑ t ∈ Igt, ((Λ * p Sgt t - w t : ℝ) : ℂ) * d t =
          (∑ t ∈ Igt, (Λ : ℂ) * ((p Sgt t : ℂ) * d t)) - ∑ t ∈ Igt, (w t : ℂ) * d t := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by push_cast; ring
      rw [hsub]; linear_combination hsum_all
    have hwIlt : ∀ t ∈ Ilt, 0 ≤ w t := fun t ht => hw0 t (hIpart ▸ Finset.mem_union_right Igt ht)
    have hwIgt : ∀ t ∈ Igt, 0 ≤ w t := fun t ht => hw0 t (hIpart ▸ Finset.mem_union_left Ilt ht)
    have h1 : ‖∑ t ∈ Ilt, (w t : ℂ) * d t‖ ^ 2 ≤
        2 * (n : ℝ) * Pq * r ^ (2 * l) * (Λ * Zgt) * normSqV := by
      have hcs := pvbsMulti_norm_sum_real_mul_sq_le Ilt hwIlt d
      have hwn0 : 0 ≤ w none := hwIgt none hnone
      have hsum_w : ∑ t ∈ Ilt, w t ≤ (n : ℝ) * Pq * r ^ (2 * l) * w none := by
        calc ∑ t ∈ Ilt, w t ≤ ∑ _t ∈ Ilt, Pq * r ^ (2 * l) * w none :=
              Finset.sum_le_sum fun t ht => hwLt_le t ht
          _ = (Ilt.card : ℝ) * (Pq * r ^ (2 * l) * w none) := by simp [Finset.sum_const]
          _ ≤ (n : ℝ) * (Pq * r ^ (2 * l) * w none) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hIltCard) (by positivity)
          _ = _ := by ring
      have hw0_le : w none ≤ 2 * (Λ * Zgt) := by
        have hle1 := hw_le_2Λp none hnone
        have hle2 : p Sgt none ≤ Zgt := by
          rw [← hrowSumGt]; exact Finset.single_le_sum hp0 hnone
        nlinarith only [hΛpos, hle1, hle2]
      have hsum_d : ∑ t ∈ Ilt, w t * ‖d t‖ ^ 2 ≤ normSqV := by
        rw [hnvS]; exact Finset.sum_le_sum_of_subset_of_nonneg
          (hIpart ▸ Finset.subset_union_right) fun t ht _ => mul_nonneg (hw0 t ht) (sq_nonneg _)
      calc ‖∑ t ∈ Ilt, (w t : ℂ) * d t‖ ^ 2
          ≤ (∑ t ∈ Ilt, w t) * ∑ t ∈ Ilt, w t * ‖d t‖ ^ 2 := hcs
        _ ≤ ((n : ℝ) * Pq * r ^ (2 * l) * (2 * (Λ * Zgt))) * normSqV :=
            mul_le_mul (hsum_w.trans (mul_le_mul_of_nonneg_left hw0_le (by positivity)))
              hsum_d (Finset.sum_nonneg fun t ht => mul_nonneg (hwIlt t ht) (sq_nonneg _))
              (by positivity)
        _ = _ := by ring
    have h2 : ‖∑ t ∈ Igt, ((Λ * p Sgt t - w t : ℝ) : ℂ) * d t‖ ^ 2 ≤
        2 * Cerr ^ 2 * r ^ (2 * l) * (Λ * Zgt) * normSqV := by
      have htri' : ‖∑ t ∈ Igt, ((Λ * p Sgt t - w t : ℝ) : ℂ) * d t‖ ≤
          Cerr * r ^ l * ∑ t ∈ Igt, w t * ‖d t‖ := by
        rw [Finset.mul_sum]; refine (norm_sum_le Igt _).trans (Finset.sum_le_sum fun t ht => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc |Λ * p Sgt t - w t| * ‖d t‖ ≤ (Cerr * r ^ l * w t) * ‖d t‖ :=
              mul_le_mul_of_nonneg_right (hErrBound t ht) (norm_nonneg _)
          _ = _ := by ring
      have hcs := sum_real_mul_norm_sq_le Igt hwIgt d
      have hsum_wgt : ∑ t ∈ Igt, w t ≤ 2 * (Λ * Zgt) := by
        calc ∑ t ∈ Igt, w t ≤ ∑ t ∈ Igt, 2 * (Λ * p Sgt t) :=
              Finset.sum_le_sum fun t ht => hw_le_2Λp t ht
          _ = 2 * (Λ * ∑ t ∈ Igt, p Sgt t) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ = 2 * (Λ * Zgt) := by rw [hrowSumGt]
      have hsum_d : ∑ t ∈ Igt, w t * ‖d t‖ ^ 2 ≤ normSqV := by
        rw [hnvS]; exact Finset.sum_le_sum_of_subset_of_nonneg
          (hIpart ▸ Finset.subset_union_left) fun t ht _ => mul_nonneg (hw0 t ht) (sq_nonneg _)
      calc ‖∑ t ∈ Igt, ((Λ * p Sgt t - w t : ℝ) : ℂ) * d t‖ ^ 2
          ≤ (Cerr * r ^ l * ∑ t ∈ Igt, w t * ‖d t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri' 2
        _ = Cerr ^ 2 * r ^ (2 * l) * (∑ t ∈ Igt, w t * ‖d t‖) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm l 2]
        _ ≤ Cerr ^ 2 * r ^ (2 * l) * ((2 * (Λ * Zgt)) * normSqV) :=
            mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hsum_wgt hsum_d
              (Finset.sum_nonneg fun t ht => mul_nonneg (hwIgt t ht) (sq_nonneg _))
              (by positivity))) (by positivity)
        _ = _ := by ring
    have hΛΔ_sq : Λ ^ 2 * ‖Δ‖ ^ 2 ≤
        (4 * (n : ℝ) * Pq + 4 * Cerr ^ 2) * r ^ (2 * l) * (Λ * Zgt) * normSqV := by
      have hnorm : ‖(Λ : ℂ) * Δ‖ ^ 2 = Λ ^ 2 * ‖Δ‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛpos.le, mul_pow]
      rw [← hnorm, hΛΔ]
      have htri := norm_add_sq_le_two (-(∑ t ∈ Ilt, (w t : ℂ) * d t))
        (∑ t ∈ Igt, ((Λ * p Sgt t - w t : ℝ) : ℂ) * d t)
      rw [norm_neg] at htri; linarith only [h1, h2, htri]
    rw [div_le_iff₀ hZgt]
    have hmul := mul_le_mul_of_nonneg_left hΛΔ_sq (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith only [mul_pos hΛpos hZgt, hΛpos, hΛΔ_sq]
  calc ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) * ‖∑ t ∈ Igt, (p (Sgt ∪ C) t : ℂ) * d t‖ ^ 2 / ZU (Sgt ∪ C)
      ≤ ∑ C ∈ Slt.powerset,
          (4 * (μ (Sgt ∪ C) * ZC C) * ‖Δ‖ ^ 2 / Zgt +
            4 * Cdec ^ 2 * r ^ (2 * l) * (μ (Sgt ∪ C) * ZC C) * ∑ t ∈ Igt, p Sgt t * ‖d t‖ ^ 2) :=
        Finset.sum_le_sum fun C hC => hsplit_C C hC
    _ = 4 * Λ * ‖Δ‖ ^ 2 / Zgt +
          4 * Cdec ^ 2 * r ^ (2 * l) * ∑ t ∈ Igt, (Λ * p Sgt t) * ‖d t‖ ^ 2 := by
        rw [Finset.sum_add_distrib]; congr 1
        · rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, ← hΛeq]
        · simp_rw [mul_assoc (4 * Cdec ^ 2 * r ^ (2 * l)), ← Finset.mul_sum, ← Finset.sum_mul,
            ← hΛeq]; rw [Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun t _ => by ring
    _ ≤ (16 * (n : ℝ) * Pq + 16 * Cerr ^ 2) * r ^ (2 * l) * normSqV +
          4 * Cdec ^ 2 * r ^ (2 * l) * (2 * normSqV) := by
        refine add_le_add hΔ_bound (mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc ∑ t ∈ Igt, (Λ * p Sgt t) * ‖d t‖ ^ 2
            ≤ ∑ t ∈ Igt, (2 * w t) * ‖d t‖ ^ 2 :=
              Finset.sum_le_sum fun t ht =>
                mul_le_mul_of_nonneg_right (hΛp_le_2w t ht) (sq_nonneg _)
          _ = 2 * ∑ t ∈ Igt, w t * ‖d t‖ ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
          _ ≤ 2 * normSqV := by
              rw [hnvS]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (hIpart ▸ Finset.subset_union_left) fun t ht _ =>
                  mul_nonneg (hw0 t ht) (sq_nonneg _)) (by norm_num)
    _ = (16 * (n : ℝ) * Pq + 16 * Cerr ^ 2 + 8 * Cdec ^ 2) * r ^ (2 * l) * normSqV := by ring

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
  have hCerr0 : 0 ≤ Cerr := by positivity
  have hCdec_half : Cdec * r ^ l ≤ 1 / 2 := by
    have : Cdec ≤ Cerr := by
      dsimp [Cerr]; linarith only [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) hCgt0,
        hCgt0, hCerr0]
    exact le_trans (mul_le_mul_of_nonneg_right this (pow_nonneg hr0 l)) hthresh
  have hZpos (L : ℕ) (hL : n ≤ L) (T : Finset (Fin n)) : 0 < pvbsPartitionFn q L T :=
    pvbsPartitionFn_pos hq0 ((by simpa using T.card_le_univ : T.card ≤ n).trans hL)
  let vS := pvbsMultiSingleSectorVec q η M S c₀ c
  let d : Option (Fin n) → ℂ := Option.elim' c₀
    fun a => if a ∈ S then c a / pvbsSplitCoeff q η M (S.erase a) {a} else 0
  let w : Option (Fin n) → ℝ := Option.elim' (pvbsPartitionFn q M S)
    fun a => if a ∈ S then (‖q a‖ ^ 2) ^ M * pvbsPartitionFn q M (S.erase a) else 0
  let μ (B : Finset (Fin n)) : ℝ := (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B)
  let p (B : Finset (Fin n)) : Option (Fin n) → ℝ := Option.elim' (pvbsPartitionFn q l B)
    fun a => if a ∈ B then (‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l (B.erase a) else 0
  let Wtab (B : Finset (Fin n)) (t : Option (Fin n)) : ℝ := μ B * p B t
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
  have hIpart : Iall = Igt ∪ Ilt := by
    ext t; cases t with
    | none => simp [Iall, Igt, Ilt]
    | some a =>
      simp only [Iall, Igt, Ilt, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
        Option.some.injEq, reduceCtorEq, false_or, exists_eq_right]
      rw [hSpart, Finset.mem_union]
  have hIdisj : Disjoint Igt Ilt := Finset.disjoint_left.mpr fun t h1 h2 => by
    cases t with
    | none => simp [Ilt] at h2
    | some a =>
      simp only [Igt, Ilt, Finset.mem_insert, Finset.mem_image, Option.some.injEq, reduceCtorEq,
        false_or, exists_eq_right] at h1 h2
      exact Finset.disjoint_left.mp hSdisj h1 h2
  have hμ0 (B : Finset (Fin n)) : 0 ≤ μ B :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (pvbsPartitionFn_nonneg q K _)
  have hp0 (B : Finset (Fin n)) (t : Option (Fin n)) : 0 ≤ p B t := by
    cases t with
    | none => exact pvbsPartitionFn_nonneg q l B
    | some a =>
      dsimp [p]; split_ifs
      · exact mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q l _)
      · exact le_rfl
  have hw0 (t : Option (Fin n)) : 0 ≤ w t := by
    cases t with
    | none => exact pvbsPartitionFn_nonneg q M S
    | some a =>
      dsimp [w]; split_ifs
      · exact mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q M _)
      · exact le_rfl
  have hnvS : ‖vS‖ ^ 2 = ∑ t ∈ Iall, w t * ‖d t‖ ^ 2 :=
    norm_sq_pvbsMultiSingleSectorVec hq0 hη M S c₀ c
  have hwd0 : ∑ t ∈ Iall, (w t : ℂ) * d t = 0 := by
    rw [← inner_groundState_pvbsMultiSingleSectorVec hq0 hη M S c₀ c]; exact horthW
  have hPV_vS : ‖(pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection vS‖ ^ 2 =
      ∑ B ∈ S.powerset, μ B * ‖∑ t ∈ Iall, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B :=
    norm_sq_starProjection_tailGroundSpace_single_eq hq0 hη hkn S c₀ c
  have hrowSum (B : Finset (Fin n)) (hBS : B ⊆ S) :
      ∑ t ∈ Iall, p B t = pvbsPartitionFn q (l + 1) B := by
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
      pvbsPartitionFn_succ]
    congr 1; dsimp [p]
    rw [← Finset.sum_filter, show S.filter (· ∈ B) = B from Finset.filter_mem_eq_inter.trans
      (Finset.inter_eq_right.mpr hBS)]
  have hrowSumGt : ∑ t ∈ Igt, p Sgt t = pvbsPartitionFn q (l + 1) Sgt := by
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
      pvbsPartitionFn_succ]
    congr 1; exact Finset.sum_congr rfl fun a ha => by dsimp [p]; rw [ite_eq_left ha]
  have hcolSum (t : Option (Fin n)) (ht : t ∈ Iall) : ∑ B ∈ S.powerset, Wtab B t = w t := by
    cases t with
    | none => simpa [Wtab, μ, p, w, M] using (pvbsPartitionFn_add q K l S).symm
    | some a =>
      have haS : a ∈ S := by simpa [Iall] using ht
      dsimp [Wtab, μ, p, w]; rw [ite_eq_left haS]
      have hfilt : (∑ B ∈ S.powerset, (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) *
          if a ∈ B then (‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l (B.erase a) else 0) =
          ∑ B ∈ S.powerset.filter (fun B => a ∈ B),
            (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) *
              ((‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l (B.erase a)) := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun B _ => ?_; split_ifs <;> ring
      rw [hfilt, show M = K + l from rfl, pvbsPartitionFn_add q K l (S.erase a), pow_add,
        Finset.mul_sum]
      refine Finset.sum_bij (fun B _ => B.erase a)
        (fun B hB => Finset.mem_powerset.mpr (Finset.erase_subset_erase a
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)))
        (fun B₁ h1 B₂ h2 heq => by
          rw [← Finset.insert_erase (Finset.mem_filter.mp h1).2,
            ← Finset.insert_erase (Finset.mem_filter.mp h2).2, heq])
        (fun B' hB' => ⟨insert a B', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.insert_subset haS ((Finset.mem_powerset.mp hB').trans (Finset.erase_subset a S))),
          Finset.mem_insert_self a B'⟩,
          Finset.erase_insert (Finset.subset_erase.mp (Finset.mem_powerset.mp hB')).2⟩)
        (fun B hB => ?_)
      have haB := (Finset.mem_filter.mp hB).2
      have hsdiff : S.erase a \ B.erase a = S \ B := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
        exact ⟨fun ⟨⟨hxa, hxS⟩, hnot⟩ => ⟨hxS, fun hxB => hnot ⟨hxa, hxB⟩⟩,
          fun ⟨hxS, hxB⟩ => ⟨⟨fun h => hxB (h ▸ haB), hxS⟩, fun h => hxB h.2⟩⟩
      rw [hsdiff, ← Finset.mul_prod_erase B _ haB]; ring
  let BadRows := S.powerset.filter fun B => ¬ Sgt ⊆ B
  let GoodRows := S.powerset.filter fun B => Sgt ⊆ B
  have hBadEntry (B : Finset (Fin n)) (hB : B ∈ BadRows) (t : Option (Fin n)) (ht : t ∈ Iall) :
      Wtab B t ≤ Cgt * r ^ (2 * l) * w t := by
    have hBS : B ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
    obtain ⟨b, hbSgt, hbB⟩ := Finset.not_subset.mp (Finset.mem_filter.mp hB).2
    have hbS := (Finset.mem_filter.mp hbSgt).1; have hqb := (Finset.mem_filter.mp hbSgt).2
    have hbSB : b ∈ S \ B := Finset.mem_sdiff.mpr ⟨hbS, hbB⟩
    have hIB : insert b B ∈ S.powerset := Finset.mem_powerset.mpr (Finset.insert_subset hbS hBS)
    have hsdiff : (S \ B).erase b = S \ insert b B := by ext x; simp; tauto
    have hle_w : Wtab (insert b B) t ≤ w t := by
      rw [← hcolSum t ht]
      exact Finset.single_le_sum (fun C _ => mul_nonneg (hμ0 C) (hp0 C t)) hIB
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle_w (by positivity))
    cases t with
    | none =>
      have hst := pvbsMulti_stepGt_bound (K := K) hkn hbSB hbB hqb
      rw [hsdiff] at hst
      calc Wtab B none = (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) *
              (pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l B) := by dsimp [Wtab, μ, p]; ring
        _ ≤ (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * (Cgt * r ^ (2 * l) *
              ((‖q b‖ ^ 2) ^ K * pvbsPartitionFn q K (S \ insert b B) *
                pvbsPartitionFn q l (insert b B))) :=
            mul_le_mul_of_nonneg_left hst (Finset.prod_nonneg fun _ _ => by positivity)
        _ = Cgt * r ^ (2 * l) * Wtab (insert b B) none := by
            dsimp [Wtab, μ, p]; rw [Finset.prod_insert hbB]; ring
    | some a =>
      by_cases haB : a ∈ B
      · have hab : a ≠ b := fun h => hbB (h ▸ haB)
        have hbBa : b ∉ B.erase a := fun h => hbB (Finset.mem_of_mem_erase h)
        have hst := pvbsMulti_stepGt_bound (K := K) hkn hbSB hbBa hqb
        rw [hsdiff] at hst
        have hins_er : insert b (B.erase a) = (insert b B).erase a := by
          ext x; simp only [Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun h => h.elim (fun hx => ⟨hx ▸ hab.symm, Or.inl hx⟩)
              (fun ⟨hxa, hxB⟩ => ⟨hxa, Or.inr hxB⟩),
            fun ⟨hxa, h⟩ => h.elim (fun hx => Or.inl hx) (fun hxB => Or.inr ⟨hxa, hxB⟩)⟩
        calc Wtab B (some a)
            = (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * (‖q a‖ ^ 2) ^ l *
                (pvbsPartitionFn q K (S \ B) * pvbsPartitionFn q l (B.erase a)) := by
              dsimp [Wtab, μ, p]; rw [ite_eq_left haB]; ring
          _ ≤ (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * (‖q a‖ ^ 2) ^ l * (Cgt * r ^ (2 * l) *
                ((‖q b‖ ^ 2) ^ K * pvbsPartitionFn q K (S \ insert b B) *
                  pvbsPartitionFn q l (insert b (B.erase a)))) :=
              mul_le_mul_of_nonneg_left hst (mul_nonneg (Finset.prod_nonneg fun _ _ => by
                positivity) (by positivity))
          _ = Cgt * r ^ (2 * l) * Wtab (insert b B) (some a) := by
              dsimp [Wtab, μ, p]
              rw [ite_eq_left (Finset.mem_insert_of_mem haB), Finset.prod_insert hbB, hins_er]
              ring
      · have h0 : Wtab B (some a) = 0 := by dsimp [Wtab, p]; rw [ite_eq_right haB, mul_zero]
        rw [h0]; exact mul_nonneg (by positivity) (mul_nonneg (hμ0 _) (hp0 _ _))
  have hBadColSum (t : Option (Fin n)) (ht : t ∈ Iall) :
      ∑ B ∈ BadRows, Wtab B t ≤ (2 : ℝ) ^ n * Cgt * r ^ (2 * l) * w t := by
    calc ∑ B ∈ BadRows, Wtab B t
        ≤ ∑ _B ∈ BadRows, Cgt * r ^ (2 * l) * w t :=
          Finset.sum_le_sum fun B hB => hBadEntry B hB t ht
      _ = (BadRows.card : ℝ) * (Cgt * r ^ (2 * l) * w t) := by simp [Finset.sum_const]
      _ ≤ (2 : ℝ) ^ n * (Cgt * r ^ (2 * l) * w t) := by
          have hcard : BadRows.card ≤ 2 ^ n :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans
              ((Finset.card_powerset S).le.trans
                (Nat.pow_le_pow_right (by norm_num) (by simpa using S.card_le_univ)))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (mul_nonneg (by positivity) (hw0 t))
      _ = _ := by ring
  have hBadSum : ∑ B ∈ BadRows,
      μ B * ‖∑ t ∈ Iall, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B ≤
      (2 : ℝ) ^ n * Cgt * r ^ (2 * l) * ‖vS‖ ^ 2 := by
    calc ∑ B ∈ BadRows, μ B * ‖∑ t ∈ Iall, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B
        ≤ ∑ B ∈ BadRows, ∑ t ∈ Iall, Wtab B t * ‖d t‖ ^ 2 := by
          refine Finset.sum_le_sum fun B hB => ?_
          have hBS := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
          have hZ1 := hZpos (l + 1) (by omega) B
          have hcs := pvbsMulti_norm_sum_real_mul_sq_le Iall (fun t _ => hp0 B t) d
          rw [hrowSum B hBS] at hcs; rw [div_le_iff₀ hZ1]
          calc μ B * ‖∑ t ∈ Iall, (p B t : ℂ) * d t‖ ^ 2
              ≤ μ B * (pvbsPartitionFn q (l + 1) B * ∑ t ∈ Iall, p B t * ‖d t‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (hμ0 B)
            _ = (∑ t ∈ Iall, Wtab B t * ‖d t‖ ^ 2) * pvbsPartitionFn q (l + 1) B := by
                rw [mul_left_comm, mul_comm (pvbsPartitionFn q (l + 1) B), Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun t _ => by dsimp [Wtab]; ring
      _ = ∑ t ∈ Iall, (∑ B ∈ BadRows, Wtab B t) * ‖d t‖ ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ t ∈ Iall, ((2 : ℝ) ^ n * Cgt * r ^ (2 * l) * w t) * ‖d t‖ ^ 2 :=
          Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hBadColSum t ht) (sq_nonneg _)
      _ = (2 : ℝ) ^ n * Cgt * r ^ (2 * l) * ‖vS‖ ^ 2 := by
          rw [hnvS, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  have hIltBound : ∑ B ∈ GoodRows,
      μ B * ‖∑ t ∈ Ilt, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B ≤
      (n : ℝ) * Pq * r ^ (2 * l) * ‖vS‖ ^ 2 := by
    have hpLt (B : Finset (Fin n)) (t : Option (Fin n)) (ht : t ∈ Ilt) :
        p B t ≤ Pq * r ^ (2 * l) * pvbsPartitionFn q (l + 1) B := by
      obtain ⟨a, haSlt, rfl⟩ := Finset.mem_image.mp ht
      dsimp [p]; split_ifs with haB
      · simpa [Finset.insert_erase haB] using
          pvbsMulti_stepLt_bound hq0 hkn (Finset.notMem_erase a B) (Finset.mem_filter.mp haSlt).2
      · exact mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q _ _)
    calc ∑ B ∈ GoodRows, μ B * ‖∑ t ∈ Ilt, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B
        ≤ ∑ B ∈ GoodRows, (n : ℝ) * Pq * r ^ (2 * l) * ∑ t ∈ Ilt, Wtab B t * ‖d t‖ ^ 2 := by
          refine Finset.sum_le_sum fun B _ => ?_
          have hZ1 := hZpos (l + 1) (by omega) B
          have hcs := pvbsMulti_norm_sum_real_mul_sq_le Ilt (fun t _ => hp0 B t) d
          have hsum_le : ∑ t ∈ Ilt, p B t ≤
              (n : ℝ) * Pq * r ^ (2 * l) * pvbsPartitionFn q (l + 1) B := by
            calc ∑ t ∈ Ilt, p B t
                ≤ ∑ _t ∈ Ilt, Pq * r ^ (2 * l) * pvbsPartitionFn q (l + 1) B :=
                  Finset.sum_le_sum fun t ht => hpLt B t ht
              _ = (Ilt.card : ℝ) * (Pq * r ^ (2 * l) * pvbsPartitionFn q (l + 1) B) := by
                  simp [Finset.sum_const]
              _ ≤ (n : ℝ) * (Pq * r ^ (2 * l) * pvbsPartitionFn q (l + 1) B) := by
                  have hc : Ilt.card ≤ n :=
                    Finset.card_image_le.trans (by simpa using Slt.card_le_univ)
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
                    (mul_nonneg (by positivity) (pvbsPartitionFn_nonneg q _ _))
              _ = _ := by ring
          rw [div_le_iff₀ hZ1]
          calc μ B * ‖∑ t ∈ Ilt, (p B t : ℂ) * d t‖ ^ 2
              ≤ μ B * ((∑ t ∈ Ilt, p B t) * ∑ t ∈ Ilt, p B t * ‖d t‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hcs (hμ0 B)
            _ ≤ μ B * (((n : ℝ) * Pq * r ^ (2 * l) * pvbsPartitionFn q (l + 1) B) *
                  ∑ t ∈ Ilt, p B t * ‖d t‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le
                  (Finset.sum_nonneg fun t _ => mul_nonneg (hp0 B t) (sq_nonneg _))) (hμ0 B)
            _ = ((n : ℝ) * Pq * r ^ (2 * l) * ∑ t ∈ Ilt, Wtab B t * ‖d t‖ ^ 2) *
                  pvbsPartitionFn q (l + 1) B := by
                have hcongr : μ B * ∑ t ∈ Ilt, p B t * ‖d t‖ ^ 2 =
                    ∑ t ∈ Ilt, Wtab B t * ‖d t‖ ^ 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by dsimp [Wtab]; ring
                linear_combination ((n : ℝ) * Pq * r ^ (2 * l) * pvbsPartitionFn q (l + 1) B) *
                  hcongr
      _ = (n : ℝ) * Pq * r ^ (2 * l) * ∑ t ∈ Ilt, (∑ B ∈ GoodRows, Wtab B t) * ‖d t‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun t _ => (Finset.sum_mul _ _ _).symm
      _ ≤ (n : ℝ) * Pq * r ^ (2 * l) * ∑ t ∈ Iall, w t * ‖d t‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (hIpart ▸ Finset.subset_union_right)
              fun t _ _ => mul_nonneg (hw0 t) (sq_nonneg _))
          rw [← hcolSum t (hIpart ▸ Finset.mem_union_right Igt ht)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun B _ _ => mul_nonneg (hμ0 B) (hp0 B t)
      _ = (n : ℝ) * Pq * r ^ (2 * l) * ‖vS‖ ^ 2 := by rw [hnvS]
  -- Prepare decoupling hypotheses for pvbsMulti_singleSector_goodIgt_le
  have hδ_bounds (C : Finset (Fin n)) (hC : C ∈ Slt.powerset) (t : Option (Fin n)) (ht : t ∈ Igt) :
      0 ≤ pvbsPartitionFn q l C * p Sgt t - p (Sgt ∪ C) t ∧
      pvbsPartitionFn q l C * p Sgt t - p (Sgt ∪ C) t ≤
        Cdec * r ^ l * (pvbsPartitionFn q l C * p Sgt t) := by
    have hCsub := Finset.mem_powerset.mp hC
    have hC_lt : ∀ j ∈ C, ‖q j‖ < 1 := fun j hj => (Finset.mem_filter.mp (hCsub hj)).2
    have hSgt_gt : ∀ i ∈ Sgt, 1 < ‖q i‖ := fun i hi => (Finset.mem_filter.mp hi).2
    cases t with
    | none =>
      obtain ⟨h1, h2⟩ := pvbsPartitionFn_union_decouple hq0 hkn hSgt_gt hC_lt
      refine ⟨by dsimp [p]; linarith only [h1], ?_⟩
      dsimp [p, Cdec, Dq, Pq, r, l]; linarith only [h2]
    | some a =>
      have haSgt : a ∈ Sgt := by simpa [Igt] using ht
      have haNotC : a ∉ C := fun haC => Finset.disjoint_left.mp hSdisj haSgt (hCsub haC)
      have hEr : (Sgt ∪ C).erase a = Sgt.erase a ∪ C := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union]
        exact ⟨fun ⟨hx, h⟩ => h.elim (fun h1 => Or.inl ⟨hx, h1⟩) Or.inr,
          fun h => h.elim (fun ⟨hx, h1⟩ => ⟨hx, Or.inl h1⟩)
            (fun h2 => ⟨fun hax => haNotC (hax ▸ h2), Or.inr h2⟩)⟩
      obtain ⟨h1, h2⟩ := pvbsPartitionFn_union_decouple hq0 hkn
        (fun i hi => hSgt_gt i (Finset.mem_of_mem_erase hi)) hC_lt
      have hδeq : pvbsPartitionFn q l C * p Sgt (some a) - p (Sgt ∪ C) (some a) =
          (‖q a‖ ^ 2) ^ l * (pvbsPartitionFn q l (Sgt.erase a) * pvbsPartitionFn q l C -
            pvbsPartitionFn q l (Sgt.erase a ∪ C)) := by
        dsimp [p]; rw [ite_eq_left haSgt, ite_eq_left (Finset.mem_union_left C haSgt), hEr]; ring
      rw [hδeq]; refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr h1), ?_⟩
      calc (‖q a‖ ^ 2) ^ l * (pvbsPartitionFn q l (Sgt.erase a) * pvbsPartitionFn q l C -
            pvbsPartitionFn q l (Sgt.erase a ∪ C))
          ≤ (‖q a‖ ^ 2) ^ l * (Cdec * r ^ l *
              (pvbsPartitionFn q l (Sgt.erase a) * pvbsPartitionFn q l C)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Cdec * r ^ l * (pvbsPartitionFn q l C * p Sgt (some a)) := by
            dsimp [p]; rw [ite_eq_left haSgt]; ring
  have hGoodBij : GoodRows = Slt.powerset.image (fun C => Sgt ∪ C) := by
    ext B; simp only [GoodRows, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hBS, hSgtB⟩
      refine ⟨B \ Sgt, fun x hx => ?_, Finset.union_sdiff_of_subset hSgtB⟩
      exact (Finset.mem_union.mp (hSpart ▸ hBS (Finset.mem_sdiff.mp hx).1)).resolve_left
        (Finset.mem_sdiff.mp hx).2
    · rintro ⟨C, hCSlt, rfl⟩
      exact ⟨Finset.union_subset (Finset.filter_subset _ _)
        (hCSlt.trans (Finset.filter_subset _ _)), Finset.subset_union_left⟩
  have hGoodInj : Set.InjOn (fun C => Sgt ∪ C) (Slt.powerset : Set (Finset (Fin n))) := by
    intro C₁ h1 C₂ h2 heq
    have hd1 := hSdisj.mono_right (Finset.mem_powerset.mp h1)
    have hd2 := hSdisj.mono_right (Finset.mem_powerset.mp h2)
    have h := congrArg (· \ Sgt) heq
    rwa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] at h
  let Λ : ℝ := ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) * pvbsPartitionFn q l C
  have hΛpos : 0 < Λ := by
    have hterm : 0 < μ (Sgt ∪ Slt) * pvbsPartitionFn q l Slt := by
      have hSdiff : S \ (Sgt ∪ Slt) = ∅ := by rw [← hSpart, Finset.sdiff_self]
      dsimp [μ]; rw [hSdiff, pvbsPartitionFn_empty, mul_one]
      exact mul_pos (Finset.prod_pos fun j _ =>
        pow_pos (sq_pos_of_pos (norm_pos_iff.mpr (hq0 j))) K) (hZpos l hkn Slt)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun C _ => mul_nonneg (hμ0 _) (pvbsPartitionFn_nonneg q l C))
      (Finset.mem_powerset.mpr Finset.Subset.rfl))
  have hZgood_ge (C : Finset (Fin n)) (hC : C ∈ Slt.powerset) :
      (1 / 2 : ℝ) * pvbsPartitionFn q l C * pvbsPartitionFn q (l + 1) Sgt ≤
        pvbsPartitionFn q (l + 1) (Sgt ∪ C) := by
    have hsub : Sgt ∪ C ⊆ S := Finset.union_subset (Finset.filter_subset _ _)
      ((Finset.mem_powerset.mp hC).trans (Finset.filter_subset _ _))
    have hge1 : ∑ t ∈ Igt, p (Sgt ∪ C) t ≤ pvbsPartitionFn q (l + 1) (Sgt ∪ C) := by
      rw [← hrowSum (Sgt ∪ C) hsub]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hIpart ▸ Finset.subset_union_left)
        fun t _ _ => hp0 _ t
    have hge2 : (1 / 2 : ℝ) * pvbsPartitionFn q l C * pvbsPartitionFn q (l + 1) Sgt ≤
        ∑ t ∈ Igt, p (Sgt ∪ C) t := by
      rw [← hrowSumGt, Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have hδ := (hδ_bounds C hC t ht).2
      have hnn := mul_nonneg (pvbsPartitionFn_nonneg q l C) (hp0 Sgt t)
      nlinarith only [hδ, hCdec_half, hnn]
    exact hge2.trans hge1
  have hΛp_le_2w (t : Option (Fin n)) (ht : t ∈ Igt) : Λ * p Sgt t ≤ 2 * w t := by
    have hsum : ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) * p (Sgt ∪ C) t ≤ w t := by
      rw [← hcolSum t (hIpart ▸ Finset.mem_union_left Ilt ht),
        ← Finset.sum_image (f := fun B => Wtab B t) fun C₁ h1 C₂ h2 h => hGoodInj h1 h2 h,
        ← hGoodBij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun B _ _ => mul_nonneg (hμ0 B) (hp0 B t)
    have hlow : (1 / 2 : ℝ) * (Λ * p Sgt t) ≤
        ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) * p (Sgt ∪ C) t := by
      dsimp [Λ]; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun C hC => ?_
      have hδ := (hδ_bounds C hC t ht).2
      have hnn := mul_nonneg (pvbsPartitionFn_nonneg q l C) (hp0 Sgt t)
      have h1 : (1 / 2 : ℝ) * (pvbsPartitionFn q l C * p Sgt t) ≤ p (Sgt ∪ C) t := by
        nlinarith only [hδ, hCdec_half, hnn]
      linarith only [mul_le_mul_of_nonneg_left h1 (hμ0 (Sgt ∪ C))]
    linarith only [hsum, hlow]
  have hr2_le : r ^ (2 * l) ≤ r ^ l := pow_le_pow_of_le_one hr0 hr1.le (by omega)
  have hErrBound (t : Option (Fin n)) (ht : t ∈ Igt) : |Λ * p Sgt t - w t| ≤ Cerr * r ^ l * w t :=
    by
    have hGoodSum : ∑ B ∈ GoodRows, Wtab B t = Λ * p Sgt t -
        ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) * (pvbsPartitionFn q l C * p Sgt t - p (Sgt ∪ C) t) := by
      rw [hGoodBij, Finset.sum_image (f := fun B => Wtab B t)
        fun C₁ h1 C₂ h2 h => hGoodInj h1 h2 h]
      dsimp [Λ, Wtab]; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun C _ => by ring
    have hcol : w t = (∑ B ∈ GoodRows, Wtab B t) + ∑ B ∈ BadRows, Wtab B t := by
      rw [← hcolSum t (hIpart ▸ Finset.mem_union_left Ilt ht)]
      exact (Finset.sum_filter_add_sum_filter_not S.powerset (fun B => Sgt ⊆ B)
        (fun B => Wtab B t)).symm
    have hA_nn : 0 ≤ ∑ C ∈ Slt.powerset,
        μ (Sgt ∪ C) * (pvbsPartitionFn q l C * p Sgt t - p (Sgt ∪ C) t) :=
      Finset.sum_nonneg fun C hC => mul_nonneg (hμ0 _) (hδ_bounds C hC t ht).1
    have hB_nn : 0 ≤ ∑ B ∈ BadRows, Wtab B t :=
      Finset.sum_nonneg fun B _ => mul_nonneg (hμ0 B) (hp0 B t)
    have hA_le : ∑ C ∈ Slt.powerset,
        μ (Sgt ∪ C) * (pvbsPartitionFn q l C * p Sgt t - p (Sgt ∪ C) t) ≤
        2 * Cdec * r ^ l * w t := by
      calc _ ≤ ∑ C ∈ Slt.powerset,
              μ (Sgt ∪ C) * (Cdec * r ^ l * (pvbsPartitionFn q l C * p Sgt t)) :=
            Finset.sum_le_sum fun C hC =>
              mul_le_mul_of_nonneg_left (hδ_bounds C hC t ht).2 (hμ0 _)
        _ = Cdec * r ^ l * (Λ * p Sgt t) := by
            dsimp [Λ]; rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ Cdec * r ^ l * (2 * w t) := mul_le_mul_of_nonneg_left (hΛp_le_2w t ht) (by positivity)
        _ = 2 * Cdec * r ^ l * w t := by ring
    have hB_le : ∑ B ∈ BadRows, Wtab B t ≤ (2 : ℝ) ^ n * Cgt * r ^ l * w t := by
      refine (hBadColSum t (hIpart ▸ Finset.mem_union_left Ilt ht)).trans ?_
      have hc : 0 ≤ (2 : ℝ) ^ n * Cgt * w t := mul_nonneg (by positivity) (hw0 t)
      nlinarith only [hr2_le, hc]
    rw [show Λ * p Sgt t - w t = (∑ C ∈ Slt.powerset,
      μ (Sgt ∪ C) * (pvbsPartitionFn q l C * p Sgt t - p (Sgt ∪ C) t)) -
      ∑ B ∈ BadRows, Wtab B t by linarith only [hGoodSum, hcol], abs_le]
    dsimp [Cerr]; constructor <;> nlinarith only [hA_nn, hB_nn, hA_le, hB_le]
  have hw_le_2Λp (t : Option (Fin n)) (ht : t ∈ Igt) : w t ≤ 2 * (Λ * p Sgt t) := by
    have h1 := (abs_le.mp (hErrBound t ht)).1
    have h2 : Cerr * r ^ l * w t ≤ (1 / 2 : ℝ) * w t := mul_le_mul_of_nonneg_right hthresh (hw0 t)
    linarith only [h1, h2]
  have hwLt_le (t : Option (Fin n)) (ht : t ∈ Ilt) : w t ≤ Pq * r ^ (2 * l) * w none := by
    obtain ⟨a, haSlt, rfl⟩ := Finset.mem_image.mp ht
    have haS := (Finset.mem_filter.mp haSlt).1; have hqa := (Finset.mem_filter.mp haSlt).2
    have hqa0 : 0 < ‖q a‖ := norm_pos_iff.mpr (hq0 a)
    dsimp [w]; rw [ite_eq_left haS]
    have h1 := pvbsPartitionFn_insert_ge_left (L := M) (Finset.notMem_erase a S) hqa (by omega)
    rw [Finset.insert_erase haS] at h1
    have h2 : pvbsPartitionFn q M (S.erase a) ≤ ‖q a‖⁻¹ ^ (2 * n) * pvbsPartitionFn q M S := by
      have hpow : (‖q a‖ ^ 2) ^ n * ‖q a‖⁻¹ ^ (2 * n) = 1 := by
        rw [← pow_mul, inv_pow]; field_simp [hqa0.ne']
      calc pvbsPartitionFn q M (S.erase a)
          = ((‖q a‖ ^ 2) ^ n * pvbsPartitionFn q M (S.erase a)) * ‖q a‖⁻¹ ^ (2 * n) := by
            rw [mul_right_comm, hpow, one_mul]
        _ ≤ pvbsPartitionFn q M S * ‖q a‖⁻¹ ^ (2 * n) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    have hpow_le : (‖q a‖ ^ 2) ^ M ≤ r ^ (2 * l) := by
      calc (‖q a‖ ^ 2) ^ M ≤ (‖q a‖ ^ 2) ^ l :=
            pow_le_pow_of_le_one (sq_nonneg _) (by nlinarith only [hqa, norm_nonneg (q a)])
              (by omega)
        _ = ‖q a‖ ^ (2 * l) := by rw [← pow_mul]
        _ ≤ r ^ (2 * l) := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pvbsMultiDecayRate q hqa) _
    calc (‖q a‖ ^ 2) ^ M * pvbsPartitionFn q M (S.erase a)
        ≤ r ^ (2 * l) * (‖q a‖⁻¹ ^ (2 * n) * pvbsPartitionFn q M S) :=
          mul_le_mul hpow_le h2 (pvbsPartitionFn_nonneg q M _) (by positivity)
      _ = (‖q a‖⁻¹ ^ (2 * n) * r ^ (2 * l)) * pvbsPartitionFn q M S := by ring
      _ ≤ Pq * r ^ (2 * l) * pvbsPartitionFn q M S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (norm_inv_pow_le_pvbsBoundaryScale q a) (by positivity)) (pvbsPartitionFn_nonneg q M S)
  have hIgtBound : ∑ B ∈ GoodRows,
      μ B * ‖∑ t ∈ Igt, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B ≤
      (16 * (n : ℝ) * Pq + 16 * Cerr ^ 2 + 8 * Cdec ^ 2) * r ^ (2 * l) * ‖vS‖ ^ 2 := by
    rw [hGoodBij, Finset.sum_image (f := fun B => μ B * ‖∑ t ∈ Igt, (p B t : ℂ) * d t‖ ^ 2 /
      pvbsPartitionFn q (l + 1) B) fun C₁ h1 C₂ h2 h => hGoodInj h1 h2 h]
    exact pvbsMulti_singleSector_goodIgt_le hIpart hIdisj (Finset.mem_insert_self none _)
      (Finset.card_image_le.trans (by simpa using Slt.card_le_univ))
      hPq0.le hr0 (hZpos (l + 1) (by omega) Sgt) hΛpos rfl
      (fun C _ => hμ0 _) (fun C _ => hZpos l hkn C) (fun t _ => hp0 Sgt t)
      (fun t _ => hw0 t) hrowSumGt hwd0 hnvS hδ_bounds hZgood_ge hΛp_le_2w hw_le_2Λp
      hErrBound hwLt_le
  have hGoodTotal : ∑ B ∈ GoodRows,
      μ B * ‖∑ t ∈ Iall, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B ≤
      (34 * (n : ℝ) * Pq + 32 * Cerr ^ 2 + 16 * Cdec ^ 2) * r ^ (2 * l) * ‖vS‖ ^ 2 := by
    have hstep : ∑ B ∈ GoodRows,
        μ B * ‖∑ t ∈ Iall, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B ≤
        2 * (∑ B ∈ GoodRows,
          μ B * ‖∑ t ∈ Igt, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B) +
        2 * (∑ B ∈ GoodRows,
          μ B * ‖∑ t ∈ Ilt, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun B _ => ?_
      have hZ1 := hZpos (l + 1) (by omega) B
      rw [hIpart, Finset.sum_union hIdisj]
      have htri := norm_add_sq_le_two (∑ t ∈ Igt, (p B t : ℂ) * d t)
        (∑ t ∈ Ilt, (p B t : ℂ) * d t)
      have hm := mul_le_mul_of_nonneg_left htri (hμ0 B)
      exact (div_le_div_of_nonneg_right hm hZ1.le).trans_eq (by ring)
    linarith only [hstep, hIgtBound, hIltBound]
  change ‖(pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection vS‖ ^ 2 ≤
    Ctot * r ^ (2 * l) * ‖vS‖ ^ 2
  rw [hPV_vS, ← Finset.sum_filter_add_sum_filter_not S.powerset (fun B => Sgt ⊆ B)
    (fun B => μ B * ‖∑ t ∈ Iall, (p B t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) B)]
  have hCle : (2 : ℝ) ^ n * Cgt + 34 * (n : ℝ) * Pq + 32 * Cerr ^ 2 + 16 * Cdec ^ 2 ≤ Ctot := by
    dsimp [Ctot, pvbsMultiC3Const]; linarith only [hPq0, hCgt0]
  have hsum_le : (∑ B ∈ GoodRows, μ B * ‖∑ t ∈ Iall, (p B t : ℂ) * d t‖ ^ 2 /
        pvbsPartitionFn q (l + 1) B) +
      (∑ B ∈ BadRows, μ B * ‖∑ t ∈ Iall, (p B t : ℂ) * d t‖ ^ 2 /
        pvbsPartitionFn q (l + 1) B) ≤
      ((2 : ℝ) ^ n * Cgt + 34 * (n : ℝ) * Pq + 32 * Cerr ^ 2 + 16 * Cdec ^ 2) *
        r ^ (2 * l) * ‖vS‖ ^ 2 := by linarith only [hGoodTotal, hBadSum]
  exact hsum_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle (by positivity))
    (sq_nonneg _))

end MPSTensor
