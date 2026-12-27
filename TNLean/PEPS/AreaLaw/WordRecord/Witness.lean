/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.AreaLaw.WordRecord.AreaLaw
public import QICLean.Channel.Schmidt.Rank

/-!
# Schmidt witnesses from low-cost records

Project onto the regional basis vectors whose total distance to a tuple of
centres is at most `M`. The rank counts only occupied records. For the
normalized projection the squared overlap is exactly the retained mass.
See §4 of `docs/new-results/word-record-area-law.md`.
-/

@[expose] public section

open Finset Matrix
open scoped InnerProductSpace

noncomputable section

namespace WordRecord

variable {X Y α I : Type*} [Fintype X] [Fintype Y]
  {Ω : EuclideanSpace ℂ (X × Y)}

private theorem exists_projection (s : Finset X) (hp : 0 < ∑ x ∈ s, mass Ω x) :
    ∃ V : EuclideanSpace ℂ (X × Y), ‖V‖ = 1 ∧ schmidtRank V.ofLp ≤ s.card ∧
      ‖⟪Ω, V⟫_ℂ‖ ^ 2 = ∑ x ∈ s, mass Ω x := by
  classical
  let v : EuclideanSpace ℂ (X × Y) := WithLp.toLp 2 fun z ↦ if z.1 ∈ s then Ω z else 0
  have hn : ‖v‖ ^ 2 = ∑ x ∈ s, mass Ω x := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, ← univ_inter s,
      ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : x ∈ s <;> simp [v, h, mass]
  have hv : 0 < ‖v‖ := by
    by_contra! h
    exact hp.not_ge (by rw [← hn, le_antisymm h (norm_nonneg _), zero_pow (by decide)])
  have he : ⟪Ω, v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases h : z.1 ∈ s <;> simp [v, h]
  let d : X → ℂ := fun x ↦ if x ∈ s then 1 else 0
  have hr : HasSchmidtRankLE s.card v.ofLp := by
    have hc : schmidtCoeffMatrix v.ofLp = diagonal d * schmidtCoeffMatrix Ω.ofLp := by
      ext x y
      by_cases h : x ∈ s <;> simp [diagonal_mul, v, d, h]
    rw [hasSchmidtRankLE_iff, schmidtRank, hc]
    refine (rank_mul_le_left _ _).trans_eq ?_
    rw [rank_diagonal, Fintype.card_subtype]
    simp [d]
  let a := (‖v‖ : ℂ)⁻¹
  have ha : ‖a‖ = ‖v‖⁻¹ := by simp [a]
  refine ⟨a • v, by rw [norm_smul, ha, inv_mul_cancel₀ hv.ne'],
    hasSchmidtRankLE_smul hr a, ?_⟩
  rw [inner_smul_right, he, norm_mul, ha, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), ← hn, sq ‖v‖, ← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul, sq]

variable [Fintype I] [Fintype α] [DecidableEq α]

/-- Exact Schmidt-rank and overlap bounds for any cutoff with positive retained mass. -/
theorem exists_witness (hΩ : ‖Ω‖ = 1) (w : X → I → List α) {F : ℕ}
    (hf : ∀ v, (univ.filter fun x ↦ 0 < mass Ω x ∧ w x = v).card ≤ F)
    (c : I → List α) (M : ℕ)
    (hp : (∑ x with M < ∑ i, dist (c i) (w x i), mass Ω x) < 1) :
    ∃ V : EuclideanSpace ℂ (X × Y), ‖V‖ = 1 ∧
      schmidtRank V.ofLp ≤
        F * (M + Fintype.card I).choose (Fintype.card I) * (2 * (Fintype.card α + 1)) ^ M ∧
      ‖⟪Ω, V⟫_ℂ‖ ^ 2 = 1 - ∑ x with M < ∑ i, dist (c i) (w x i), mass Ω x := by
  let s := univ.filter fun x ↦ 0 < mass Ω x
  let m (x : X) := ∑ i, dist (c i) (w x i)
  have he : ∑ x ∈ s with m x ≤ M, mass Ω x = 1 - ∑ x with M < m x, mass Ω x := by
    have hs : ∑ x ∈ s, mass Ω x = 1 :=
      (sum_filter_of_ne fun x _ hx ↦ (mass_nonneg Ω x).lt_of_ne hx.symm).trans (mass_sum hΩ)
    have ht : ∑ x ∈ s with M < m x, mass Ω x = ∑ x with M < m x, mass Ω x := by
      unfold s
      rw [show (univ.filter fun x ↦ 0 < mass Ω x).filter (fun x ↦ M < m x) =
        (univ.filter fun x ↦ M < m x).filter (fun x ↦ 0 < mass Ω x) by ext; simp [and_comm]]
      exact sum_filter_of_ne fun x _ hx ↦ (mass_nonneg Ω x).lt_of_ne hx.symm
    rw [eq_sub_iff_add_eq, ← ht, ← hs]
    simpa only [not_le] using sum_filter_add_sum_filter_not s (fun x ↦ m x ≤ M) (mass Ω)
  obtain ⟨V, hV, hr, h⟩ := exists_projection _ (by rw [he]; exact sub_pos.mpr hp :
    0 < ∑ x ∈ s with m x ≤ M, mass Ω x)
  refine ⟨V, hV, hr.trans (card_cost_le s w ?_ c M), h.trans he⟩
  simpa only [s, filter_filter] using hf

end WordRecord
