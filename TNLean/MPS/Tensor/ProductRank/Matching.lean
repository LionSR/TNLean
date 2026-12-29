/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.Tensor.ProductRank.Contraction

/-!
# Matching two product decompositions on disjoint sets of sites

Select terms of the first decomposition on \(A\), and retain the information
outside \(A\) on \(B\). Suppose a test on \(C\) disjoint from \(A\cup B\)
selects a term in another decomposition. Every term on which that test is
nonzero agrees with the selected product on \(B\), hence with its peers
everywhere outside \(A\). The test has the same value on all these terms.
Their sum is a product and minimality makes the group a singleton.
-/

@[expose] public section

noncomputable section

namespace MPSTensor.ProductRank

variable {d N K : ℕ} {I : Type}

variable [Fintype I] {ψ : (Fin N → Fin d) → ℂ} {v w : I → Factors N d}
    {c : I → ℂ} {A B C : Finset (Fin N)} {i j : I} {g : Factors N d → ℂ}

private theorem Agree.off_sets (h : Agree c v w) (hv : Shortest ψ c v)
    (ha : Separates v A) (hg : Selects w C j g) (hd : Disjoint A C)
    (hi : g (v i) ≠ 0) {t : Fin N} (hta : t ∉ A) (htc : t ∉ C) :
    v i t = w j t := by
  obtain ⟨f, hf⟩ := ha i
  have hs (a : I → ℂ) :
      ∑ k, c k * (a k * f (v k)) * g (v k) = c i * (a i * f (v i)) * g (v i) := by
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun k _ hk ↦ ?_
    simp [hf.2.2 k hk]
  have he := h.condition hg hf.1 hd
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun k _ hk ↦ by simp [hf.2.2 k hk]), hf.2.1, mul_one] at he
  funext a
  have hm := tests_mul (coordinate_mem (Finset.mem_singleton_self t) a) hf.1
    (Finset.disjoint_singleton_left.mpr hta)
  have hx := h.condition hg hm (Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_singleton_left.mpr htc, hd⟩)
  simp only [Pi.mul_apply] at hx
  rw [hs (fun k ↦ v k t a), hf.2.1, mul_one] at hx
  apply mul_left_cancel₀ (mul_ne_zero (hv.coeff_ne_zero i) hi)
  calc
    _ = c i * v i t a * g (v i) := by ring
    _ = c j * (w j t a * f (w j)) := hx
    _ = _ := by rw [he]; ring

private theorem Agree.support_singleton (h : Agree c v w) (hv : Shortest ψ c v)
    (ha : Separates v A) (hb : readings v Aᶜ ≤ readings v B) (hab : Disjoint A B)
    (hg : Selects w C j g) (hac : Disjoint A C) (hbc : Disjoint B C) :
    ∃ i, c i * g (v i) = c j ∧ ∀ k, k ≠ i → g (v k) = 0 := by
  classical
  have he := (h g (tests_mono (Finset.subset_univ _) hg.1)).trans (hg.sum c)
  let S := Finset.univ.filter fun i ↦ g (v i) ≠ 0
  have hS (i) : i ∈ S ↔ g (v i) ≠ 0 := by simp [S]
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (he.trans_ne (hv.coeff_ne_zero j))
  have hgi := right_ne_zero_of_mul hi
  have hsame (k) (hk : k ∈ S) (t) (ht : t ∈ B) : v k t = v i t := by
    have h₁ := Finset.disjoint_right.mp hab ht
    have h₂ := Finset.disjoint_left.mp hbc ht
    exact (h.off_sets hv ha hg hac ((hS k).mp hk) h₁ h₂).trans
      (h.off_sets hv ha hg hac hgi h₁ h₂).symm
  have hval (k) (hk : k ∈ S) : g (v k) = g (v i) :=
    readings_congr hb (tests_mono (Finset.subset_compl_iff_disjoint_left.mpr hac) hg.1)
      (hsame k hk)
  let z : Factors N d := fun t ↦ if t ∈ A then w j t else v i t
  have hsub : S.card ≤ 1 := by
    refine hv.subsum S (c j / g (v i)) z fun σ ↦ ?_
    have hh := h.condition hg (monomial_mem A σ) hac
    rw [← Finset.sum_subset (Finset.subset_univ S)
      (fun k _ hk ↦ by rw [not_not.mp (mt (hS k).mpr hk), mul_zero])] at hh
    apply mul_right_cancel₀ hgi
    rw [Finset.sum_mul]
    calc
      _ = ∑ k ∈ S, c k * monomial A σ (v k) * g (v k) * monomial Aᶜ σ (v i) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have ht := readings_congr hb (monomial_mem Aᶜ σ) (hsame k hk)
        rw [← Finset.prod_mul_prod_compl A, hval k hk, ← ht]
        unfold monomial
        ring
      _ = _ := by
        have hz : ∏ t, z t (σ t) = monomial A σ (w j) * monomial Aᶜ σ (v i) := by
          rw [← Finset.prod_mul_prod_compl A]
          exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun t ht ↦ by simp [z, ht])
            (Finset.prod_congr rfl fun t ht ↦ by simp [z, Finset.mem_compl.mp ht])
        rw [← Finset.sum_mul, hh, hz]
        field_simp
  have hn (k) (hk : k ≠ i) : g (v k) = 0 := by
    by_contra he'
    exact hk (Finset.card_le_one.mp hsub k ((hS k).mpr he') i ((hS i).mpr hgi))
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hk ↦
    by rw [hn k hk, mul_zero])] at he
  exact ⟨i, he, hn⟩


/-- Disjoint separating sets force a permutation of the normalized terms.
The extra set \(B\) only has to retain the readings outside \(A\) for the
first decomposition. -/
theorem Agree.matching (h : Agree c v w) (hv : Shortest ψ c v)
    (ha : Separates v A) (hb : readings v Aᶜ ≤ readings v B) (hab : Disjoint A B)
    (hc : Separates w C) (hd : Disjoint (A ∪ B) C) :
    ∃ e : Equiv.Perm I, ∀ j, c (e j) = c j ∧ v (e j) = w j := by
  obtain ⟨hac, hbc⟩ := Finset.disjoint_union_left.mp hd
  choose g hg using hc
  choose s hs hn using fun j ↦ h.support_singleton hv ha hb hab (hg j) hac hbc
  have ht (j : I) (t : Fin N) (htc : t ∉ C) : v (s j) t = w j t := by
    funext a
    have he := h.condition (hg j) (coordinate_mem (Finset.mem_singleton_self t) a)
      (Finset.disjoint_singleton_left.mpr htc)
    rw [Finset.sum_eq_single_of_mem (s j) (Finset.mem_univ _)
      (fun k _ hk ↦ by rw [hn j k hk, mul_zero]), mul_right_comm, hs] at he
    exact mul_left_cancel₀ (hv.coeff_ne_zero j) he
  have hsur : Function.Surjective s := by
    intro i
    obtain ⟨f, hf⟩ := ha i
    have he := (hf.sum c).symm.trans (h f (tests_mono (Finset.subset_univ _) hf.1))
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (he.symm.trans_ne (hv.coeff_ne_zero i))
    refine ⟨j, ?_⟩
    by_contra hn'
    exact right_ne_zero_of_mul hj ((tests_congr hf.1 (fun t hta ↦
      (ht j t (Finset.disjoint_left.mp hac hta)).symm)).trans (hf.2.2 _ hn'))
  let e := Equiv.ofBijective s (Finite.surjective_iff_bijective.mp hsur)
  refine ⟨e, fun j ↦ ?_⟩
  obtain ⟨f, hf⟩ := ha (e j)
  have hf' (k) : f (w k) = f (v (e k)) :=
    tests_congr hf.1 (fun t hta ↦ (ht k t (Finset.disjoint_left.mp hac hta)).symm)
  have hfw : Selects w A j f :=
    ⟨hf.1, (hf' j).trans hf.2.1, fun k hk ↦ (hf' k).trans (hf.2.2 _ (e.injective.ne hk))⟩
  have hw := (hf.sum c).symm.trans
    ((h f (tests_mono (Finset.subset_univ _) hf.1)).trans (hfw.sum c))
  refine ⟨hw, funext fun t ↦ ?_⟩
  by_cases htc : t ∉ C
  · exact ht j t htc
  have hta := Finset.disjoint_right.mp hac (not_not.mp htc)
  funext a
  have he := h.condition hfw (coordinate_mem (Finset.mem_singleton_self t) a)
    (Finset.disjoint_singleton_left.mpr hta)
  rw [hf.sum (fun k ↦ c k * v k t a), hw] at he
  exact mul_left_cancel₀ (hv.coeff_ne_zero j) he

end MPSTensor.ProductRank
