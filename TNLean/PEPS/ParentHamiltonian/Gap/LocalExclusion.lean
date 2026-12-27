/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Order.PosSemidefCommute

/-!
# Lifting a commuting parent from a local limit to a finite code

The classical local lemma bounds the probability of avoiding dependent bad events.
Here the simultaneous success projections are compressed to a possibly degenerate
code. The bound is in operator order, uniformly over all vectors in that code.
In particular, a commuting parent whose common space is contained in the code is
already exact if each failure is small enough there. The threshold depends on the
dependency degree, independently of the number of constraints.
-/

public section

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open Finset

namespace TNLean.PEPS

variable {ι n : Type*} [DecidableEq ι]

private theorem add_good_events [Finite n] (p : Finset ι → Matrix n n ℂ) (S : Finset ι)
    (h : ∀ T, T ⊂ S → ∀ i ∉ T, p T ≤ (2 : ℝ) • p (insert i T))
    (T U : Finset ι) (hd : Disjoint U T) (hu : U ∪ T ⊆ S) :
    p T ≤ (2 : ℝ) ^ U.card • p (U ∪ T) := by
  classical
  let _ := Fintype.ofFinite n
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [disjoint_insert_left] at hd
    rw [insert_union] at hu ⊢
    have hsub := (insert_subset_iff.mp hu).2
    have hnot : i ∉ U ∪ T := by simp [hi, hd.1]
    have ht := (ssubset_iff_of_subset hsub).mpr ⟨i, (insert_subset_iff.mp hu).1, hnot⟩
    rw [card_insert_of_notMem hi, pow_succ, mul_smul]
    exact (ih hd.2 hsub).trans
      (smul_le_smul_of_nonneg_left (h _ ht i hnot) (by positivity))

private theorem local_exclusion_step [Finite n] (p : Finset ι → Matrix n n ℂ)
    (hp : ∀ S, 0 ≤ p S) (N : ι → Finset ι) {D : ℕ} (hD : ∀ i, (N i).card ≤ D)
    (hloss : ∀ i S, (2 : ℝ) ^ (D + 1) • (p S - p (insert i S)) ≤ p (S \ N i))
    (S : Finset ι) : ∀ i ∉ S, p S ≤ (2 : ℝ) • p (insert i S) := by
  classical
  let _ := Fintype.ofFinite n
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro i _
    have h := add_good_events p S ih (S \ N i) (S ∩ N i) (by
      exact disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp hy).2 (mem_inter.mp hx).2)
      (by rw [union_comm, sdiff_union_inter])
    rw [union_comm, sdiff_union_inter] at h
    have hc : (S ∩ N i).card ≤ D := (card_le_card inter_subset_right).trans (hD i)
    have hm := (hloss i S).trans (h.trans (smul_le_smul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc) (hp S)))
    rw [pow_succ, mul_smul] at hm
    have hs := (smul_le_smul_iff_of_pos_left (by positivity : 0 < (2 : ℝ) ^ D)).mp hm
    rw [smul_sub, sub_le_iff_le_add] at hs
    rw [two_smul] at hs
    exact le_of_add_le_add_left hs

variable [Fintype n] [DecidableEq n]

/-- An operator local lemma. `Q S` is the joint success projection on a set of tests,
so multiplication takes unions. A single failure factors after compression with
any joint success outside its dependency neighborhood. Then the joint success
operator is strictly positive on the whole code, even for a non-product code state. -/
theorem compressed_local_lemma
    {P : Matrix n n ℂ} (hP : IsStarProjection P)
    (Q : Finset ι → Matrix n n ℂ) (hQ : ∀ S, IsStarProjection (Q S)) (he : Q ∅ = 1)
    (hu : ∀ S T, Q S * Q T = Q (S ∪ T))
    (N : ι → Finset ι) {D : ℕ} (hD : ∀ i, (N i).card ≤ D)
    (hsep : ∀ i T, Disjoint T (N i) →
      P * (1 - Q {i}) * (1 - P) * Q T * P = 0)
    (hsmall : ∀ i, (2 : ℝ) ^ (D + 1) • (P * (1 - Q {i}) * P) ≤ P)
    (S : Finset ι) :
    P ≤ (2 : ℝ) ^ S.card • (P * Q S * P) := by
  let p := fun T ↦ P * Q T * P
  have hp : ∀ T, 0 ≤ p T := fun T ↦ by
    simpa only [hP.isSelfAdjoint.star_eq, p] using star_left_conjugate_nonneg (hQ T).nonneg P
  have loss : ∀ i T, p T - p (insert i T) = P * ((1 - Q {i}) * Q T) * P := by
    intro i T
    simp only [p, sub_mul, one_mul, mul_sub, hu, singleton_union]
  have hc : ∀ i T, Commute (1 - Q {i}) (Q T) := by
    intro i T
    exact (Commute.one_left _).sub_left (show Commute (Q {i}) (Q T) by
      rw [Commute, SemiconjBy, hu, hu, union_comm])
  have hloss : ∀ i T, (2 : ℝ) ^ (D + 1) • (p T - p (insert i T)) ≤ p (T \ N i) := by
    intro i T
    let U := T \ N i
    let A := P * (1 - Q {i}) * P
    let c := (2 : ℝ) ^ (D + 1)
    have hle : Q T ≤ Q U := by
      have h := (hQ T).le_one
      have hm := star_left_conjugate_le_conjugate h (Q U)
      have hUT : U ⊆ T := sdiff_subset
      simpa only [(hQ U).isSelfAdjoint.star_eq, mul_one, hu, union_eq_right.mpr hUT,
        union_eq_left.mpr hUT, union_self] using hm
    have hpos := Commute.mul_nonneg (hQ {i}).one_sub.nonneg (sub_nonneg.mpr hle)
      ((hc i U).sub_right (hc i T))
    rw [mul_sub, sub_nonneg] at hpos
    have hbound := star_left_conjugate_le_conjugate hpos P
    rw [hP.isSelfAdjoint.star_eq] at hbound
    have hf : A * p U = P * ((1 - Q {i}) * Q U) * P := by
      have hs := hsep i U (disjoint_left.mpr fun _ h ↦ (mem_sdiff.mp h).2)
      rw [mul_sub, mul_one, sub_mul, sub_mul, sub_eq_zero] at hs
      unfold A p
      rw [← mul_assoc, ← mul_assoc, mul_assoc _ P P, hP.isIdempotentElem.eq,
        ← hs, mul_assoc P]
    have ha : Commute A (p U) := by
      have hA : 0 ≤ A := by
        simpa only [A, hP.isSelfAdjoint.star_eq] using
          star_left_conjugate_nonneg (hQ {i}).one_sub.nonneg P
      rw [commute_iff_mul_nonneg hA (hp U), hf]
      simpa only [hP.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg
        ((hQ {i}).one_sub.mul (hQ U) (hc i U)).nonneg P
    have hid : P * p U = p U := by
      unfold p
      rw [← mul_assoc, ← mul_assoc, hP.isIdempotentElem.eq]
    have hb := Commute.mul_nonneg (sub_nonneg.mpr (hsmall i)) (hp U)
      ((show Commute P (p U) by
        change P * p U = p U * P
        rw [hid]
        unfold p
        rw [mul_assoc _ P P, hP.isIdempotentElem.eq]).sub_left (ha.smul_left c))
    change 0 ≤ (P - c • A) * p U at hb
    rw [sub_mul, hid, smul_mul_assoc, hf, sub_nonneg] at hb
    rw [loss]
    exact (smul_le_smul_of_nonneg_left hbound (by positivity : 0 ≤ c)).trans hb
  have h := add_good_events p S (fun T _ ↦ local_exclusion_step p hp N hD hloss T)
    ∅ S (by simp) (by simp)
  simpa only [p, he, mul_one, hP.isIdempotentElem.eq, union_empty] using h

/-- If passing all tests already implies membership in the code, the local
lemma forces equality of the two spaces. No convergence rate in the volume enters. -/
theorem joint_success_eq_code
    {P : Matrix n n ℂ} (hP : IsStarProjection P)
    (Q : Finset ι → Matrix n n ℂ) (hQ : ∀ S, IsStarProjection (Q S)) (he : Q ∅ = 1)
    (hu : ∀ S T, Q S * Q T = Q (S ∪ T))
    (N : ι → Finset ι) {D : ℕ} (hD : ∀ i, (N i).card ≤ D)
    (hsep : ∀ i T, Disjoint T (N i) →
      P * (1 - Q {i}) * (1 - P) * Q T * P = 0)
    (hsmall : ∀ i, (2 : ℝ) ^ (D + 1) • (P * (1 - Q {i}) * P) ≤ P)
    (S : Finset ι) (hsub : P * Q S = Q S) : Q S = P := by
  have h := compressed_local_lemma hP Q hQ he hu N hD hsep hsmall S
  have hr : Q S * P = Q S := by
    simpa only [star_mul, hP.isSelfAdjoint.star_eq, (hQ S).isSelfAdjoint.star_eq] using
      congrArg star hsub
  rw [hsub, hr] at h
  have ha : 0 ≤ P - Q S := by
    have hpos := star_left_conjugate_nonneg (hQ S).one_sub.nonneg P
    rwa [hP.isSelfAdjoint.star_eq, mul_sub, mul_one, hsub, sub_mul,
      hP.isIdempotentElem.eq, hr] at hpos
  have hb := star_left_conjugate_le_conjugate h (1 - Q S)
  rw [(hQ S).one_sub.isSelfAdjoint.star_eq, sub_mul, one_mul, hr, mul_sub, mul_one,
    sub_mul, hsub, (hQ S).isIdempotentElem.eq, sub_self, sub_zero,
    mul_smul_comm, sub_mul, one_mul, (hQ S).isIdempotentElem.eq, sub_self, smul_zero,
    zero_mul] at hb
  exact (sub_eq_zero.mp (le_antisymm hb ha)).symm

end TNLean.PEPS
