/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.Gap.Locality.Response

/-!
# Spectral gaps and the overlap graph

Iterate the support recursion once and keep the self-interaction
on the left. This improves the width bound for sparse interactions,
in particular for a chain or ring of bonds. The bounds apply to
every gap and every multiplicity. These are project results.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace ManyBody

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] {T : ι → Finset V}
  {k d b l : ℕ}

omit [Fintype V] in
/-- A support of size `k` meets at most `k (d - 1)` other supports
when the maximum site degree is `d`. Parallel terms are allowed. -/
theorem card_overlaps_le [DecidableEq ι] (hk : ∀ i, #(T i) ≤ k)
    (hd : ∀ v, #{i | v ∈ T i} ≤ d) (i : ι) :
    #(({j | ¬ Disjoint (T i) (T j)} : Finset ι).erase i) ≤ k * (d - 1) := by
  let F (v : V) := ({j | v ∈ T j} : Finset ι).erase i
  have hs : ({j | ¬ Disjoint (T i) (T j)} : Finset ι).erase i ⊆ (T i).biUnion F := by
    intro j hj
    obtain ⟨hne, hm⟩ := mem_erase.mp hj
    obtain ⟨v, hv, hw⟩ := not_disjoint_iff.mp (mem_filter.mp hm).2
    exact mem_biUnion.mpr ⟨v, hv, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hw⟩⟩⟩
  refine (card_le_card hs).trans <| card_biUnion_le.trans ?_
  have hF (v) (hv : v ∈ T i) : #(F v) ≤ d - 1 := by
    unfold F
    have hvi : i ∈ univ.filter (fun j ↦ v ∈ T j) := mem_filter.mpr ⟨mem_univ _, hv⟩
    rw [card_erase_of_mem hvi]
    exact Nat.sub_le_sub_right (hd v) _
  exact (sum_le_card_nsmul _ _ _ hF).trans (Nat.mul_le_mul_right _ (hk i))

omit [Fintype ι] in
private theorem sum_le_count_mul {S : Finset ι} (hS : #S ≤ b) {f : ι → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ i ∈ S, f i ≤ r) : ∑ i ∈ S, f i ≤ b * r := by
  refine (sum_le_card_nsmul _ _ _ hf).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hr

variable {X : V → Type*} [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {Φ : Interaction X T} {a δ : ℝ}

namespace Interaction

/-- Two-step bound in terms of site degree, overlap degree and
the maximum size of two overlapping supports. -/
theorem gap_mul_sub_one_le_of_overlap [DecidableEq ι] {hH : Φ.hamiltonian.IsHermitian}
    (h : hH.SpectralCut a δ) (hδ : 0 < δ)
    {c : ι → ℂ} (hw : ∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ 1)
    (hd : ∀ v, #{i | v ∈ T i} ≤ d)
    (hb : ∀ i, #(({j | ¬ Disjoint (T i) (T j)} : Finset ι).erase i) ≤ b)
    (hl : ∀ i j, i ≠ j → ¬ Disjoint (T i) (T j) → #(T i ∪ T j) ≤ l) :
    δ * (δ - 1) ≤ d * b * Real.sqrt (2 * l) := by
  rcases le_or_gt δ 1 with hle | hgt
  · exact (mul_nonpos_of_nonneg_of_nonpos hδ.le (sub_nonpos.mpr hle)).trans (by positivity)
  obtain ⟨P, ⟨u, hu⟩, hP⟩ := exists_localResponse_recursion h hδ (w := fun _ ↦ 1) hw
  simp only [one_mul] at hP
  obtain ⟨v, _, hv⟩ := exists_max_image univ (fun j ↦ localResponse P {j}) ⟨u, mem_univ _⟩
  let M := localResponse P {v}
  have hM : 0 < M := hu.trans_le (hv u (mem_univ _))
  have hsite : δ * M ≤ ∑ i with v ∈ T i, localResponse P (T i) := by
    have hle := hP {v}
    simp only [disjoint_singleton_left, not_not] at hle
    refine hle.trans_eq (sum_congr rfl fun i hi ↦ ?_)
    rw [union_eq_right.mpr (singleton_subset_iff.mpr (mem_filter.mp hi).2)]
  let R := Real.sqrt (2 * l) * M
  have hR : 0 ≤ R := by unfold R; positivity
  have hterm (i) (hi : i ∈ univ.filter fun i ↦ v ∈ T i) :
      (δ - 1) * localResponse P (T i) ≤ b * R := by
    have hm : ¬ Disjoint (T i) (T i) :=
      not_disjoint_iff.mpr ⟨v, (mem_filter.mp hi).2, (mem_filter.mp hi).2⟩
    have hle := hP (T i)
    have hmi : i ∈ univ.filter (fun j ↦ ¬ Disjoint (T i) (T j)) :=
      mem_filter.mpr ⟨mem_univ _, hm⟩
    rw [← sum_erase_add _ _ hmi, union_self] at hle
    rw [sub_mul, one_mul]
    refine (sub_le_iff_le_add.mpr hle).trans (sum_le_count_mul (hb i) hR fun j hj ↦ ?_)
    obtain ⟨hne, hj⟩ := mem_erase.mp hj
    exact localResponse_le_sqrt_mul hM.le (fun w ↦ hv w (mem_univ _)) _
      (hl i j hne.symm (mem_filter.mp hj).2)
  have h₁ := mul_le_mul_of_nonneg_left hsite (sub_nonneg.mpr hgt.le)
  rw [Finset.mul_sum] at h₁
  have h₂ := h₁.trans (sum_le_count_mul (hd v) (mul_nonneg (Nat.cast_nonneg b) hR) hterm)
  apply (mul_le_mul_iff_left₀ hM).mp
  unfold R at h₂
  convert h₂ using 1 <;> ring

/-- Version using only the degree and the arity. -/
theorem gap_mul_sub_one_le_of_degree {hH : Φ.hamiltonian.IsHermitian}
    (h : hH.SpectralCut a δ) (hδ : 0 < δ)
    {c : ι → ℂ} (hw : ∀ i, 2 * ‖Φ.term i - c i • 1‖ ≤ 1)
    (hd : ∀ v, #{i | v ∈ T i} ≤ d) (hk : ∀ i, #(T i) ≤ k) :
    δ * (δ - 1) ≤ (d : ℝ) * (k * (d - 1) : ℕ) * Real.sqrt (2 * ((2 * k - 1 : ℕ) : ℝ)) := by
  classical
  refine gap_mul_sub_one_le_of_overlap h hδ hw hd (card_overlaps_le hk hd) fun i j _ he ↦ ?_
  obtain ⟨v, hi, hj⟩ := not_disjoint_iff.mp he
  have hpos : 0 < #(T i ∩ T j) := card_pos.mpr ⟨v, mem_inter.mpr ⟨hi, hj⟩⟩
  have := card_union_add_card_inter (T i) (T j)
  have := hk i
  have := hk j
  omega

end Interaction

end ManyBody
