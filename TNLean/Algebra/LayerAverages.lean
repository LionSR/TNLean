/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.Hypergeometric
public import TNLean.Algebra.BooleanDifferences
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layer sums of a family of local functions

When all supports have the same cardinality, layer sums on the entire
system are the hypergeometric transform of a single sequence of local
layer means. Positivity and upper bounds need only hold on the means.
-/

@[expose] public section

noncomputable section

namespace Finset

open Hypergeometric

variable {V ι : Type*} [Fintype V]
  {D : Finset V} {f : Finset V → ℝ}

/-- Count global completions of each local pattern. -/
theorem IsLocalOn.sum_powersetCard (hf : IsLocalOn f D) (j : ℕ) :
    ∑ A ∈ (univ : Finset V).powersetCard j, f A =
      ∑ i ∈ range (j + 1), ((Fintype.card V - D.card).choose (j - i) : ℝ) *
        ∑ B ∈ D.powersetCard i, f B := by
  classical
  have hmap : ∀ A ∈ (univ : Finset V).powersetCard j, (A ∩ D).card ∈ range (j + 1) := by
    intro A hA
    exact mem_range_succ_iff.mpr ((card_le_card inter_subset_left).trans_eq
      (mem_powersetCard.mp hA).2)
  rw [← sum_fiberwise_of_maps_to (g := fun A ↦ (A ∩ D).card) hmap]
  refine sum_congr rfl fun i hi ↦ ?_
  have hij := mem_range_succ_iff.mp hi
  have split (B C : Finset V) (hB : B ⊆ D) (hC : C ⊆ Dᶜ) :
      (B ∪ C) ∩ D = B ∧ (B ∪ C) \ D = C ∧ Disjoint B C := by
    have hd : Disjoint C D := disjoint_left.mpr fun _ hx ↦ mem_compl.mp (hC hx)
    exact ⟨by rw [union_inter_distrib_right, inter_eq_left.mpr hB,
        disjoint_iff_inter_eq_empty.mp hd, union_empty],
      by rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hB, empty_union,
        sdiff_eq_self_of_disjoint hd], hd.symm.mono_left hB⟩
  trans ∑ p ∈ D.powersetCard i ×ˢ Dᶜ.powersetCard (j - i), f p.1
  · refine sum_nbij' (fun A ↦ (A ∩ D, A \ D)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨h₁, h₂⟩ := mem_filter.mp hA
      have h₃ := (mem_powersetCard.mp h₁).2
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, h₂⟩,
        mem_powersetCard.mpr ⟨fun _ hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2,
          by change (A \ D).card = _; have := card_sdiff_add_card_inter A D; omega⟩⟩
    · rintro ⟨B, C⟩ h
      obtain ⟨hb, hc⟩ := mem_product.mp h
      obtain ⟨hB, hb'⟩ := mem_powersetCard.mp hb
      obtain ⟨hC, hc'⟩ := mem_powersetCard.mp hc
      obtain ⟨he, _, hd⟩ := split B C hB hC
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_union_of_disjoint hd, hb', hc', Nat.add_sub_of_le hij]⟩,
        (congrArg card he).trans hb'⟩
    · intro A _
      exact (union_comm _ _).trans (sdiff_union_inter A D)
    · rintro ⟨B, C⟩ h
      obtain ⟨hb, hc⟩ := mem_product.mp h
      obtain ⟨he, he', _⟩ := split B C (mem_powersetCard.mp hb).1 (mem_powersetCard.mp hc).1
      exact Prod.ext he he'
    · exact fun A _ ↦ hf _ _ fun x hx ↦ by simp [hx]
  · simp only [sum_product, sum_const, card_powersetCard, card_compl, nsmul_eq_mul, mul_sum]

variable [Fintype ι]

/-- Add local layer means after padding all regions to a common size.
No uniformity in the local functions or their supports is required. -/
theorem exists_hypergeometric_of_local {L : ℕ} (D : ι → Finset V) (hD : ∀ t, (D t).card = L)
    (f : ι → Finset V → ℝ) (hf : ∀ t, IsLocalOn (f t) (D t))
    (w : ι → ℝ) (hw : ∀ t, 0 ≤ w t)
    (hb : ∀ t i, ∑ B ∈ (D t).powersetCard i, f t B ∈ Set.Icc 0 ((L.choose i : ℝ) * w t)) :
    ∃ x : ℕ → ℝ, (∀ i, x i ∈ Set.Icc 0 (∑ t, w t)) ∧ ∀ j,
      ∑ A ∈ (univ : Finset V).powersetCard j, ∑ t, f t A = total (Fintype.card V) L j x := by
  classical
  let S (i : ℕ) := ∑ t, ∑ B ∈ (D t).powersetCard i, f t B
  have hlo (i) : 0 ≤ S i := sum_nonneg fun t _ ↦ (hb t i).1
  have hhi (i) : S i ≤ (L.choose i : ℝ) * ∑ t, w t := by
    rw [mul_sum]
    exact sum_le_sum fun t _ ↦ (hb t i).2
  let x (i) := S i / L.choose i
  have hzero (i) (h : (L.choose i : ℝ) = 0) : S i = 0 :=
    le_antisymm ((hhi i).trans_eq (by rw [h, zero_mul])) (hlo i)
  refine ⟨x, fun i ↦ ⟨div_nonneg (hlo i) (by positivity), ?_⟩, fun j ↦ ?_⟩
  · rcases (Nat.cast_nonneg (α := ℝ) (L.choose i)).eq_or_lt with h | h
    · simpa [x, ← h] using sum_nonneg (s := univ) (fun t _ ↦ hw t)
    · exact (div_le_iff₀' h).mpr (hhi i)
  · have he (i) : (L.choose i : ℝ) * x i = S i := by
      by_cases h : (L.choose i : ℝ) = 0
      · rw [h, zero_mul, hzero i h]
      exact mul_div_cancel₀ _ h
    rw [sum_comm]
    simp_rw [(hf _).sum_powersetCard, hD]
    rw [sum_comm, total]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum, mul_comm (L.choose i : ℝ), mul_assoc, he]

end Finset
