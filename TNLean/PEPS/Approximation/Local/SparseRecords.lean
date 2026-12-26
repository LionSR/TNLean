/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Local.ShiftRecords
public import QICLean.Analysis.Norm.SchattenNorm

/-!
# Physical shift records for arbitrary tested sites

A finite set of sites excludes a union of translated residue bands, independently of how
far apart its components lie. A good shift has a missing marker column, which supplies
an exterior record against every other branch. The positive remainder estimate then
bounds the cost of all bad branches even if some of their mutual coherences survive.
-/

@[expose] public section

open Matrix ManyBody
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m q : ℕ} [NeZero m]

/-- Shifts for which a tested site is in a forbidden column or row relative to that shift.
Offsets and shifts are residues; the sites themselves are on the original finite square. -/
def sparseBadShifts (R : Finset (SquareLatticeVertex L L)) (X Y : Finset (ZMod m)) :
    Finset (ZMod m) :=
  R.biUnion fun v ↦ (X.image fun a ↦ (v.1.val : ZMod m) - a) ∪
    (Y.image fun b ↦ (v.2.val : ZMod m) - b)

omit [NeZero m] in
/-- The cost depends only on the number of tested sites and the two band sizes. -/
theorem card_sparseBadShifts_le (R : Finset (SquareLatticeVertex L L)) (X Y : Finset (ZMod m)) :
    (sparseBadShifts R X Y).card ≤ R.card * (X.card + Y.card) := by
  unfold sparseBadShifts
  apply Finset.card_biUnion_le.trans
  simpa using Finset.sum_le_sum (s := R) fun v _ ↦
    (Finset.card_union_le (X.image fun a ↦ (v.1.val : ZMod m) - a)
      (Y.image fun b ↦ (v.2.val : ZMod m) - b)).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

omit [NeZero m] in
/-- Every tested site's two coordinates avoid the specified bands of a good shift. -/
theorem sparse_avoids_bands {R : Finset (SquareLatticeVertex L L)} {X Y : Finset (ZMod m)}
    {t : ZMod m} (ht : t ∉ sparseBadShifts R X Y) {v} (hv : v ∈ R) :
    (v.1.val : ZMod m) - t ∉ X ∧ (v.2.val : ZMod m) - t ∉ Y := by
  constructor
  · intro h
    exact ht (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_, h, sub_sub_cancel _ _⟩)⟩)
  · intro h
    exact ht (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_, h, sub_sub_cancel _ _⟩)⟩)

/-- If the forbidden columns include the marker, the site with coordinates `(t,s)`
separates a good shift `t` from any different shift `s`, even for a disconnected test. -/
theorem sparse_hasExteriorRecord (hq : 2 ≤ q) (hL : m ≤ L) {R : Finset (SquareLatticeVertex L L)}
    {X Y : Finset (ZMod m)} (hX : 0 ∈ X) {t s : ZMod m} (ht : t ∉ sparseBadShifts R X Y)
    (hts : t ≠ s) (u v) : HasExteriorRecord R (markedState hq t u) (markedState hq s v) := by
  let p : SquareLatticeVertex L L :=
    (⟨t.val, t.val_lt.trans_le hL⟩, ⟨s.val, s.val_lt.trans_le hL⟩)
  apply markedState_hasExteriorRecord_of_crossing hq hts u v (p := p) _ (by simp [p]) (by simp [p])
  intro hp
  apply (sparse_avoids_bands ht hp).1
  simpa [p] using hX

/-- For at most `k` arbitrary sites, add the good-branch marginal error to twice the
excluded fraction. The same physical superposition works for every tested subset. -/
theorem markedSum_sparse_error (hq : 2 ≤ q) (hL : 2 * m ≤ L) (k : ℕ)
    (X Y : Finset (ZMod m)) (hX : 0 ∈ X) {δ : ℝ} (hδ : 0 ≤ δ)
    (u : (t : ZMod m) → EuclideanSpace ℂ
      (RegionConfig (Qudits (SquareLatticeVertex L L) q) (unmarked L t))) (hu : ∀ t, ‖u t‖ = 1)
    (Ω : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q))) (hΩ : ‖Ω‖ = 1)
    (herr : ∀ R : Finset (SquareLatticeVertex L L), R.card ≤ k →
      ∀ t ∉ sparseBadShifts R X Y,
        traceNorm (regionState (markedState hq t (u t)) R - regionState Ω R) ≤ δ) :
    ∀ R : Finset (SquareLatticeVertex L L), R.card ≤ k →
      traceNorm (regionState (∑ t, (Real.sqrt m : ℂ)⁻¹ • markedState hq t (u t)) R -
        regionState Ω R) ≤ δ + 2 * k * (X.card + Y.card) / m := by
  classical
  intro R hR
  let c (_ : ZMod m) : ℂ := (Real.sqrt m : ℂ)⁻¹
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have prob (t : ZMod m) : ‖c t‖ ^ 2 = (m : ℝ)⁻¹ := by
    simp only [c, norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hm.le]
  have total : ∑ t, ‖c t‖ ^ 2 = 1 := by simp [prob, ZMod.card, hm.ne']
  let bad := sparseBadShifts R X Y
  have he := traceNorm_regionState_sum_sub_le R _ (orthonormal_markedState hq hL u hu) c total badᶜ
    (fun _ hi _ hij ↦ sparse_hasExteriorRecord hq (by omega) hX (Finset.mem_compl.mp hi) hij _ _)
    Ω hΩ
  apply he.trans
  apply add_le_add
  · calc
      _ ≤ ∑ t ∈ badᶜ, ‖c t‖ ^ 2 * δ := Finset.sum_le_sum fun t ht ↦
        mul_le_mul_of_nonneg_left (herr R hR t (Finset.mem_compl.mp ht)) (sq_nonneg _)
      _ ≤ ∑ t : ZMod m, ‖c t‖ ^ 2 * δ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun t _ _ ↦ mul_nonneg (sq_nonneg _) hδ
      _ = δ := by rw [← Finset.sum_mul, total, one_mul]
  · have hb : (bad.card : ℝ) ≤ (k : ℝ) * (X.card + Y.card) := by
      exact_mod_cast (card_sparseBadShifts_le R X Y).trans (Nat.mul_le_mul_right _ hR)
    simp only [compl_compl, prob, Finset.sum_const, nsmul_eq_mul]
    rw [div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hm.le)]

end TNLean.PEPS.Approximation.ShiftedTiling
