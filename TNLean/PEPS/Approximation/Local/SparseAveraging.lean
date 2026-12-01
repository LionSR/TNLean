/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Algebra.Order.Field.GeomSum
import TNLean.PEPS.Approximation.Local.SparseGeometry

/-!
# Average over distances to physical cuts

Increasing the exclusion distance by one adds at most four shifts per tested site.
Sum a geometric clustering estimate over these layers after a chosen initial distance.
-/

open ManyBody
open scoped BigOperators

namespace TNLean.PEPS.Approximation.ShiftedTiling

variable {L m k : ℕ} [NeZero m]

omit [NeZero m] in
private theorem cutOffsets_succ (n : ℕ) :
    cutOffsets m (n + 1) = cutOffsets m n ∪ {(n : ZMod m), -(n : ZMod m)} := by
  ext t
  simp only [cutOffsets, Finset.range_add_one, Finset.image_insert, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_union]
  tauto

omit [NeZero m] in
private theorem exclusions_succ (R : Finset (SquareLatticeVertex L L)) (n : ℕ) :
    let band : Finset (ZMod m) := {(n : ZMod m), -(n : ZMod m)}
    sparseExclusions m k (n + 1) R = sparseExclusions m k n R ∪ sparseBadShifts R band band := by
  dsimp only
  have hrow : (cutOffsets m (n + 1) ∪ (Finset.range (k + 1)).image Nat.cast) =
      (cutOffsets m n ∪ (Finset.range (k + 1)).image Nat.cast) ∪ {(n : ZMod m), -(n : ZMod m)} := by
    rw [cutOffsets_succ, Finset.union_right_comm]
  change sparseBadShifts R (cutOffsets m (n + 1))
    (cutOffsets m (n + 1) ∪ (Finset.range (k + 1)).image Nat.cast) =
    sparseBadShifts R (cutOffsets m n) (cutOffsets m n ∪ (Finset.range (k + 1)).image Nat.cast) ∪ _
  rw [hrow, cutOffsets_succ]
  ext t
  simp only [sparseBadShifts, Finset.mem_union, Finset.mem_biUnion,
    Finset.image_union]
  constructor
  · rintro ⟨v,hv,(hx | hx) | (hy | hy)⟩
    · exact Or.inl ⟨v,hv,Or.inl hx⟩
    · exact Or.inr ⟨v,hv,Or.inl hx⟩
    · exact Or.inl ⟨v,hv,Or.inr hy⟩
    · exact Or.inr ⟨v,hv,Or.inr hy⟩
  · rintro (⟨v,hv,hx | hy⟩ | ⟨v,hv,hx | hy⟩)
    · exact ⟨v,hv,Or.inl (Or.inl hx)⟩
    · exact ⟨v,hv,Or.inr (Or.inl hy)⟩
    · exact ⟨v,hv,Or.inl (Or.inr hx)⟩
    · exact ⟨v,hv,Or.inr (Or.inr hy)⟩

omit [NeZero m] in
/-- Enlarging the cut radius by one excludes at most four new shifts per tested site,
in addition to all shifts already excluded. -/
theorem sparseExclusions_layer (R : Finset (SquareLatticeVertex L L)) (k n : ℕ) :
    sparseExclusions m k n R ⊆ sparseExclusions m k (n + 1) R ∧
    ((sparseExclusions m k (n + 1) R) \ (sparseExclusions m k n R)).card ≤ 4 * R.card := by
  classical
  rw [exclusions_succ]
  refine ⟨Finset.subset_union_left, ?_⟩
  let B : Finset (ZMod m) := {(n : ZMod m), -(n : ZMod m)}
  have hc : B.card ≤ 2 := by exact (Finset.card_insert_le ..).trans_eq (by simp)
  have hs : ((sparseExclusions m k n R ∪ sparseBadShifts R B B) \ sparseExclusions m k n R) ⊆
      sparseBadShifts R B B := by
    intro t ht
    exact (Finset.mem_union.mp (Finset.mem_sdiff.mp ht).1).resolve_left (Finset.mem_sdiff.mp ht).2
  exact (Finset.card_le_card hs).trans ((card_sparseBadShifts_le R B B).trans
    (by nlinarith [Nat.mul_le_mul_left R.card (Nat.add_le_add hc hc)]))

private theorem exclusions_full (R : Finset (SquareLatticeVertex L L)) (hR : R.Nonempty)
    {n : ℕ} (hn : m ≤ n) : sparseExclusions m k n R = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro t
  obtain ⟨v,hv⟩ := hR
  let a : ZMod m := (v.1.val : ZMod m) - t
  have ha : a ∈ cutOffsets m n := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨a.val, Finset.mem_range.mpr (a.val_lt.trans_le hn),
      ZMod.natCast_zmod_val a⟩)
  exact Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨a,ha,sub_sub_cancel _ _⟩)⟩

/-- Sum the good - shift errors over all distances. The bound is independent of the size
of the square and of the total number of shifts. -/
theorem sparse_geometric_tail (R : Finset (SquareLatticeVertex L L)) (hR : R.Nonempty)
    (b : ℕ) (ρ A : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) (hA : 0 ≤ A) (f : ZMod m → ℝ)
    (hdec : ∀ (j : ℕ) (t : ZMod m), t ∉ sparseExclusions m k (b + j) R → f t ≤ A * ρ ^ j) :
    ∑ t ∈ (sparseExclusions m k b R)ᶜ, f t ≤ 4 * R.card * A * (1 - ρ)⁻¹ := by
  classical
  let E (j : ℕ) := sparseExclusions m k (b + j) R
  let mass (j : ℕ) := ∑ t ∈ (E j)ᶜ, f t
  have step (j : ℕ) : mass j ≤ 4 * R.card * A * ρ ^ j + mass (j + 1) := by
    obtain ⟨hsub,hcard⟩ := sparseExclusions_layer (m := m) R k (b + j)
    have hs : (E (j + 1))ᶜ ⊆ (E j)ᶜ := Finset.compl_subset_compl.mpr hsub
    have eq : (E j)ᶜ \ (E (j + 1))ᶜ = E (j + 1) \ E j := by ext t; simp; tauto
    have bound : ∑ t ∈ E (j + 1) \ E j, f t ≤ (4 * R.card : ℝ) * (A * ρ ^ j) := calc
      _ ≤ ∑ _t ∈ E (j + 1) \ E j, A * ρ ^ j :=
        Finset.sum_le_sum fun t ht ↦ hdec j t (Finset.mem_sdiff.mp ht).2
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hA (pow_nonneg hρ.le _))
        exact_mod_cast hcard
    change (∑ t ∈ (E j)ᶜ, f t) ≤ _
    rw [← Finset.sum_sdiff hs, eq]
    linarith only [bound, mul_assoc (4 * (R.card : ℝ)) A (ρ ^ j)]
  have iter (N : ℕ) : mass 0 ≤ 4 * R.card * A * (∑ j ∈ Finset.range N, ρ ^ j) + mass N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith only [ih, step N]
  have hend : mass m = 0 := by simp [mass, E, exclusions_full R hR (Nat.le_add_left ..)]
  have h := iter m
  rw [hend, add_zero] at h
  have hg : ∑ j ∈ Finset.range m, ρ ^ j ≤ (1 - ρ)⁻¹ := by
    simpa [Nat.Ico_zero_eq_range] using geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hρ.le hρ'
  exact h.trans (mul_le_mul_of_nonneg_left hg (by positivity))

end TNLean.PEPS.Approximation.ShiftedTiling
