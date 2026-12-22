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
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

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
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hmu_nn)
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
        nlinarith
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
      rw [norm_neg] at htri; linarith
    rw [div_le_iff₀ hZgt]
    have hmul := mul_le_mul_of_nonneg_left hΛΔ_sq (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith [mul_pos hΛpos hZgt]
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
    dsimp [rowWeight, entryWeight]; rw [ite_eq_left haS]
    have hfilt : (∑ B ∈ S.powerset, (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) *
        if a ∈ B then (‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l (B.erase a) else 0) =
        ∑ B ∈ S.powerset.filter (fun B => a ∈ B),
          (∏ j ∈ B, (‖q j‖ ^ 2) ^ K) * pvbsPartitionFn q K (S \ B) *
            ((‖q a‖ ^ 2) ^ l * pvbsPartitionFn q l (B.erase a)) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun B _ => ?_; split_ifs <;> ring
    rw [hfilt, pvbsPartitionFn_add q K l (S.erase a), pow_add,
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
      have hins_er : insert b (B.erase a) = (insert b B).erase a := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun h => h.elim (fun hx => ⟨hx ▸ hab.symm, Or.inl hx⟩)
            (fun ⟨hxa, hxB⟩ => ⟨hxa, Or.inr hxB⟩),
          fun ⟨hxa, h⟩ => h.elim (fun hx => Or.inl hx) (fun hxB => Or.inr ⟨hxa, hxB⟩)⟩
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
      ext x; simp only [Finset.mem_erase, Finset.mem_union]
      exact ⟨fun ⟨hx, h⟩ => h.elim (fun h1 => Or.inl ⟨hx, h1⟩) Or.inr,
        fun h => h.elim (fun ⟨hx, h1⟩ => ⟨hx, Or.inl h1⟩)
          (fun h2 => ⟨fun hax => haNotC (hax ▸ h2), Or.inr h2⟩)⟩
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

/-- Splitting the columns into two sets costs a factor two. -/
private theorem sum_mul_norm_sum_union_sq_div_le {ι κ : Type*} [DecidableEq ι] (R : Finset κ)
    {I₁ I₂ : Finset ι} (hd : Disjoint I₁ I₂) {μ Z : κ → ℝ} (p : κ → ι → ℝ) (d : ι → ℂ)
    (hμ : ∀ B, 0 ≤ μ B) (hZ : ∀ B ∈ R, 0 < Z B) :
    ∑ B ∈ R, μ B * ‖∑ t ∈ I₁ ∪ I₂, (p B t : ℂ) * d t‖ ^ 2 / Z B ≤
      2 * (∑ B ∈ R, μ B * ‖∑ t ∈ I₁, (p B t : ℂ) * d t‖ ^ 2 / Z B) +
      2 * (∑ B ∈ R, μ B * ‖∑ t ∈ I₂, (p B t : ℂ) * d t‖ ^ 2 / Z B) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun B hB => ?_
  rw [Finset.sum_union hd]
  have hm := mul_le_mul_of_nonneg_left (norm_add_sq_le_two (∑ t ∈ I₁, (p B t : ℂ) * d t)
    (∑ t ∈ I₂, (p B t : ℂ) * d t)) (hμ B)
  exact (div_le_div_of_nonneg_right hm (hZ B hB).le).trans_eq (by ring)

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

/-- Comparison of a column sum `w` with its decoupled value `(∑ m z) P`, when the entries decouple
up to a relative error `ε` and the remaining rows contribute at most `δ w`. -/
private theorem decoupled_column_bounds {κ : Type*} {T : Finset κ} {m z x : κ → ℝ}
    {P w bad ε δ : ℝ} (hm : ∀ C ∈ T, 0 ≤ m C) (hz : ∀ C ∈ T, 0 ≤ z C) (hP : 0 ≤ P)
    (hx : ∀ C ∈ T, 0 ≤ z C * P - x C ∧ z C * P - x C ≤ ε * (z C * P))
    (hw : w = ∑ C ∈ T, m C * x C + bad) (hbad0 : 0 ≤ bad) (hbad : bad ≤ δ * w)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hδε : δ + 2 * ε ≤ 1 / 2) :
    (∑ C ∈ T, m C * z C) * P ≤ 2 * w ∧ w ≤ 2 * ((∑ C ∈ T, m C * z C) * P) ∧
      |(∑ C ∈ T, m C * z C) * P - w| ≤ (δ + 2 * ε) * w := by
  let y := (∑ C ∈ T, m C * z C) * P; let e := ∑ C ∈ T, m C * (z C * P - x C)
  have hy0 : 0 ≤ y := mul_nonneg (Finset.sum_nonneg fun C hC => mul_nonneg (hm C hC) (hz C hC)) hP
  have hye : y = ∑ C ∈ T, m C * x C + e := by
    dsimp only [y, e]; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun C _ => by ring
  have he0 : 0 ≤ e := Finset.sum_nonneg fun C hC => mul_nonneg (hm C hC) (hx C hC).1
  have he1 : e ≤ ε * y := by
    refine (Finset.sum_le_sum fun C hC =>
      mul_le_mul_of_nonneg_left (hx C hC).2 (hm C hC)).trans_eq ?_
    dsimp only [y]; rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ => by ring
  have hεy : ε * y ≤ 1 / 2 * y := mul_le_mul_of_nonneg_right hε hy0
  have h1 : y ≤ 2 * w := by linarith
  have hw0 : 0 ≤ w := by linarith
  have he2 : e ≤ 2 * (ε * w) := by linarith [mul_le_mul_of_nonneg_left h1 hε0]
  have hεw : 0 ≤ ε * w := mul_nonneg hε0 hw0
  have h2 : |y - w| ≤ (δ + 2 * ε) * w := abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨h1, ?_, h2⟩
  linarith [(abs_le.mp h2).1, mul_le_mul_of_nonneg_right hδε hw0]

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
  have hrowSumGt : ∑ t ∈ Igt, p Sgt t = pvbsPartitionFn q (l + 1) Sgt :=
    sum_entryWeight q l Finset.Subset.rfl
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
  have hZgood_ge (C : Finset (Fin n)) (hC : C ∈ Slt.powerset) :
      (1 / 2 : ℝ) * pvbsPartitionFn q l C * pvbsPartitionFn q (l + 1) Sgt ≤
        pvbsPartitionFn q (l + 1) (Sgt ∪ C) := by
    have hsub : Sgt ∪ C ⊆ S := Finset.union_subset (Finset.filter_subset _ _)
      ((Finset.mem_powerset.mp hC).trans (Finset.filter_subset _ _))
    have hge1 : ∑ t ∈ Igt, p (Sgt ∪ C) t ≤ pvbsPartitionFn q (l + 1) (Sgt ∪ C) := by
      rw [← sum_entryWeight q l hsub]
      exact Finset.sum_le_sum_of_subset_of_nonneg hIgtIall
        fun t _ _ => hp0 _ t
    have hge2 : (1 / 2 : ℝ) * pvbsPartitionFn q l C * pvbsPartitionFn q (l + 1) Sgt ≤
        ∑ t ∈ Igt, p (Sgt ∪ C) t := by
      rw [← hrowSumGt, Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have hδ := (hδ_bounds C hC t ht).2
      have hnn := mul_nonneg (pvbsPartitionFn_nonneg q l C) (hp0 Sgt t)
      nlinarith only [hδ, hCdec_half, hnn]
    exact hge2.trans hge1
  have hbounds (t : Option (Fin n)) (ht : t ∈ Igt) :
      Λ * p Sgt t ≤ 2 * w t ∧ w t ≤ 2 * (Λ * p Sgt t) ∧
        |Λ * p Sgt t - w t| ≤ Cerr * r ^ l * w t := by
    have hr2_le : r ^ (2 * l) ≤ r ^ l := pow_le_pow_of_le_one hr0 hr1.le (by omega)
    have hC2 : (2 : ℝ) ^ n * Cgt * r ^ l + 2 * (Cdec * r ^ l) = Cerr * r ^ l := by
      dsimp only [Cerr]; ring
    rw [← hC2]
    refine decoupled_column_bounds (fun C _ => hμ0 _) (fun C _ => pvbsPartitionFn_nonneg q l C)
      (hp0 Sgt t) (fun C hC => hδ_bounds C hC t ht) (hcol t (hIgtIall ht)) (hBad0 t) ?_
      (by positivity) hCdec_half (hC2.trans_le hthresh)
    exact (hBadCol t (hIgtIall ht)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hr2_le (by positivity)) (hw0 t))
  have hwLt_le (t : Option (Fin n)) (ht : t ∈ Ilt) : w t ≤ Pq * r ^ (2 * l) * w none := by
    obtain ⟨a, haSlt, rfl⟩ := Finset.mem_image.mp ht
    exact entryWeight_some_le hq0 hkn (Finset.mem_filter.mp haSlt).1 (hlt a haSlt)
  have hIgtBound : ∑ C ∈ Slt.powerset, μ (Sgt ∪ C) *
      ‖∑ t ∈ Igt, (p (Sgt ∪ C) t : ℂ) * d t‖ ^ 2 / pvbsPartitionFn q (l + 1) (Sgt ∪ C) ≤
      (16 * (n : ℝ) * Pq + 16 * Cerr ^ 2 + 8 * Cdec ^ 2) * r ^ (2 * l) * ‖vS‖ ^ 2 :=
    pvbsMulti_singleSector_goodIgt_le hIpart hIdisj (Finset.mem_insert_self none _)
      (Finset.card_image_le.trans (by simpa using Slt.card_le_univ))
      hPq0.le hr0 (hZpos (l + 1) (by omega) Sgt) hΛpos rfl
      (fun C _ => hμ0 _) (fun C _ => hZpos l hkn C) (fun t _ => hp0 Sgt t)
      (fun t _ => hw0 t) hrowSumGt hwd0 hnvS hδ_bounds hZgood_ge (fun t ht => (hbounds t ht).1)
      (fun t ht => (hbounds t ht).2.1) (fun t ht => (hbounds t ht).2.2) hwLt_le
  have hGood := sum_mul_norm_sum_union_sq_div_le Slt.powerset hIdisj (fun C => p (Sgt ∪ C)) d
    (fun C => hμ0 (Sgt ∪ C)) fun C _ => hZpos (l + 1) (by omega) (Sgt ∪ C)
  rw [← hIpart] at hGood
  change ‖(pvbsMultiOpenTailGroundSpace q η K (l + 1)).starProjection vS‖ ^ 2 ≤
    Ctot * r ^ (2 * l) * ‖vS‖ ^ 2
  rw [hPV_vS, sum_powerset_union_split hSpart hSdisj]
  have hCle : (2 : ℝ) ^ n * Cgt + 34 * (n : ℝ) * Pq + 32 * Cerr ^ 2 + 16 * Cdec ^ 2 ≤ Ctot := by
    dsimp [Ctot, pvbsMultiC3Const]; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle
    (by positivity)) (sq_nonneg _))
  linarith [hGood, hIgtBound, hIltBound, hBadSum]

end MPSTensor
