/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Channel.PSDConeAutomorphism.SparsePositiveCoupling

/-!
# Packing an ensemble into equally weighted measurement outcomes

A sparse coupling between `n` states and `m` equally likely outcomes costs
at most `n + m - 1` terms. Suppose any two states can also be mixed with
arbitrary weights using two equally likely admissible states. As long as
`m ≤ 2n - 2` one can then use at most `2n - 2` terms, even for `m ≥ n`.

This lemma concerns the number of Kraus labels needed to refine a reset.
The extra freedom comes from a relative imaginary phase in a real frame.
-/

@[expose] public section

open Finset

namespace MPSTensor.Reset

variable {α β V : Type} [DecidableEq β] [AddCommGroup V] [Module ℝ V]
  {s : Finset α} {t : Finset β} {x : α → ℝ} {e : α → V} {P : V → Prop}

private theorem exists_pair (hx : ∀ i ∈ s, 0 ≤ x i) (hs : 2 ≤ s.card)
    (hlo : (s.card : ℝ) ≤ ∑ i ∈ s, x i)
    (hhi : ∑ i ∈ s, x i < 2 * s.card) :
    ∃ i ∈ s, ∃ j ∈ s, j ≠ i ∧ x j ≤ 2 ∧ 2 ≤ x i + x j := by
  classical
  obtain ⟨i, hi, hmax⟩ := exists_max_image s x (card_pos.mp (by omega))
  have he : (s.erase i).Nonempty := card_pos.mp (by rw [card_erase_of_mem hi]; omega)
  by_cases hi₂ : 2 ≤ x i
  · obtain ⟨j, hj, hmin⟩ := exists_min_image s x ⟨i, hi⟩
    have hj₂ : x j < 2 := by
      by_contra! hh
      have h := sum_le_sum fun k hk ↦ hh.trans (hmin k hk)
      rw [sum_const, nsmul_eq_mul] at h
      linarith
    exact ⟨i, hi, j, hj, fun h ↦ by rw [h] at hj₂; linarith, hj₂.le, by linarith [hx j hj]⟩
  obtain ⟨j, hj, hnext⟩ := exists_max_image _ x he
  refine ⟨i, hi, j, (mem_erase.mp hj).2, (mem_erase.mp hj).1,
    (hmax _ (mem_erase.mp hj).2).trans (le_of_not_ge hi₂), ?_⟩
  have hu := sum_le_sum fun k hk ↦ hnext k hk
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi, Nat.cast_sub (by omega : 1 ≤ s.card),
    Nat.cast_one] at hu
  have hsum := sum_erase_add _ x hi
  have hji := hmax _ (mem_erase.mp hj).2
  have hc : (2 : ℝ) ≤ s.card := by exact_mod_cast hs
  apply le_of_mul_le_mul_left _ (show 0 < (s.card : ℝ) by linarith)
  linarith only [hu, hsum, hlo, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hji)]

private theorem exists_sparse (he : ∀ i, P (e i)) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hsum : ∑ i ∈ s, x i = t.card) (hlt : t.card < s.card) :
    ∃ (r : ℕ) (b : Fin r → β) (w : Fin r → ℝ) (v : Fin r → V),
      r ≤ 2 * s.card - 2 ∧ (∀ k, 0 ≤ w k ∧ P (v k)) ∧
      (∀ j, (∑ k, if b k = j then w k else 0) = if j ∈ t then 1 else 0) ∧
      ∑ k, w k • v k = ∑ i ∈ s, x i • e i := by
  classical
  by_cases h : t = ∅
  · subst t
    simp only [card_empty, Nat.cast_zero] at hsum
    have hz := (sum_eq_zero_iff_of_nonneg hx).mp hsum
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Nat.zero_le _, fun k ↦ k.elim0,
      fun j ↦ by simp, ?_⟩
    simp only [Finset.univ_eq_empty, sum_empty]
    exact (sum_eq_zero fun i hi ↦ by rw [hz i hi, zero_smul]).symm
  have hm : 0 < (t.card : ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp h)
  have hne : Nonempty s := (card_pos.mp (by omega : 0 < s.card)).to_subtype
  obtain ⟨r, a, b, u, hr, hu, ha, hb⟩ := SparseCoupling.exists_probability_coupling
    (fun i : s ↦ x i / t.card) (fun _ : t ↦ (t.card : ℝ)⁻¹)
    (fun i ↦ div_nonneg (hx _ i.property) hm.le) (fun _ ↦ by positivity)
    (by simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_coe_sort, hsum, mul_inv_cancel₀ hm.ne'])
    (by rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_inv_cancel₀ hm.ne'])
  simp only [Fintype.card_coe] at hr
  refine ⟨r, fun k ↦ b k, fun k ↦ t.card * u k, fun k ↦ e (a k),
    by omega, fun k ↦ ⟨mul_nonneg hm.le (hu k), he _⟩, ?_, ?_⟩
  · intro j
    split_ifs with hj
    · let y : t := ⟨j, hj⟩
      have hh := congrArg (fun z : ℝ ↦ (t.card : ℝ) * z) (hb y)
      simpa only [Finset.mul_sum, mul_ite, mul_zero, mul_inv_cancel₀ hm.ne', Subtype.ext_iff]
        using hh
    · exact sum_eq_zero fun k _ ↦ ite_eq_right (show (b k).val ≠ j from
        fun h ↦ hj (h ▸ (b k).property))
  · rw [← sum_coe_sort s (fun i ↦ x i • e i)]
    have hw (i : s) : x i = ∑ k, if a k = i then t.card * u k else 0 := by
      simpa only [Finset.mul_sum, mul_ite, mul_zero, mul_div_cancel₀ _ hm.ne'] using
        (congrArg (fun z : ℝ ↦ (t.card : ℝ) * z) (ha i)).symm
    simp_rw [hw, Finset.sum_smul]
    rw [sum_comm (s := univ) (t := univ) (f := fun i k ↦
      (if a k = i then (t.card : ℝ) * u k else 0) • e i)]
    simp [ite_smul]

/-- If every mixture of two basic states is the midpoint of two admissible
states, a distribution of total mass `m` on `n` basic states can be split
into `m` ensembles of mass one at cost at most `2n-2` provided `m ≤ 2n-2`. -/
theorem exists_paired_preparation (he : ∀ i, P (e i))
    (hp : ∀ i j, i ≠ j → ∀ a : ℝ, 0 ≤ a → a ≤ 2 →
      ∃ u v, P u ∧ P v ∧ u + v = (2 - a) • e i + a • e j)
    (hs : 0 < s.card) (hx : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, x i = t.card)
    (hm : t.card ≤ 2 * s.card - 2) :
    ∃ (r : ℕ) (b : Fin r → β) (w : Fin r → ℝ) (v : Fin r → V),
      r ≤ 2 * s.card - 2 ∧ (∀ k, 0 ≤ w k ∧ P (v k)) ∧
      (∀ j, (∑ k, if b k = j then w k else 0) = if j ∈ t then 1 else 0) ∧
      ∑ k, w k • v k = ∑ i ∈ s, x i • e i := by
  classical
  induction s using Finset.strongInductionOn generalizing t x with
  | _ s ih =>
    rcases lt_or_ge t.card s.card with hlt | hge
    · exact exists_sparse he hx hsum hlt
    obtain ⟨i, hi, j, hj, hji, hj₂, hij⟩ := exists_pair hx (by omega)
      (by rw [hsum]; exact_mod_cast hge)
      (by rw [hsum]; exact_mod_cast (by omega : t.card < 2 * s.card))
    obtain ⟨u, v, hu, hv, huv⟩ := hp i j hji.symm _ (hx j hj) hj₂
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < t.card)
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (t.erase a).card by rw [card_erase_of_mem ha]; omega)
    have ht : ((t.erase a).erase b).card = t.card - 2 := by
      rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega
    have hs' := card_erase_of_mem hj
    have hi' : i ∈ s.erase j := mem_erase.mpr ⟨hji.symm, hi⟩
    let y k := x k - if k = i then 2 - x j else 0
    have hy (k) (hk : k ∈ s.erase j) : 0 ≤ y k := by
      unfold y
      split_ifs with h
      · subst k; linarith
      exact sub_nonneg.mpr (hx k (mem_erase.mp hk).2)
    have hys : ∑ k ∈ s.erase j, y k = ((t.erase a).erase b).card := by
      rw [ht, Nat.cast_sub (by omega : 2 ≤ t.card), Nat.cast_ofNat]
      simp only [y, sum_sub_distrib, sum_ite_eq', hi', ↓reduceIte]
      linarith [sum_erase_add _ x hj]
    obtain ⟨r, c, z, f, hr, hz, hc, hf⟩ := ih _ (erase_ssubset hj) (by omega) hy hys (by omega)
    refine ⟨r + 2, Fin.cons a (Fin.cons b c), Fin.cons 1 (Fin.cons 1 z),
      Fin.cons u (Fin.cons v f), by omega, ?_, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun l ↦ Fin.cases ?_ (fun k ↦ ?_) l) k
      · simpa using hu
      · simpa using hv
      · simpa using hz k
    · intro d
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hc, mem_erase]
      obtain ⟨hba, hb'⟩ := mem_erase.mp hb
      by_cases h : a = d
      · subst d; simp [hba, ha]
      by_cases h' : b = d
      · subst d; simp [h, hb']
      simp [h, h', Ne.symm h, Ne.symm h']
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_smul, hf]
      rw [← add_assoc, huv, ← sum_erase_add s (fun k ↦ x k • e k) hj]
      simp only [y, sub_smul, sum_sub_distrib, ite_smul, zero_smul, sum_ite_eq', hi', ↓reduceIte]
      abel

end MPSTensor.Reset
