/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.HiddenSpin.HeatBath
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.GCongr

/-!
# Comparing a block move with individual refreshes

Inside a block of k coordinates, two assignments can be joined by at most k changes
of one coordinate each. At every step subtract the same conditional mean at the two
endpoints. A uniform bound on the weight ratio inside the block then compares arbitrary
moves with the rate-one heat bath. Constants here are intended for bounded-size blocks.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.HiddenSpin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
  (p : (ι → Fin q) → ℝ) (f : (ι → Fin q) → ℂ) (I : Finset ι)

/-- All assignments equal to x off the block I. -/
def fiber (x : ι → Fin q) : Finset (ι → Fin q) :=
  Finset.univ.filter fun y ↦ ∀ i ∉ I, x i = y i

@[simp] theorem mem_fiber {x y : ι → Fin q} :
    y ∈ fiber I x ↔ ∀ i ∉ I, x i = y i := by simp [fiber]

theorem mem_fiber_comm (x y : ι → Fin q) : y ∈ fiber I x ↔ x ∈ fiber I y := by
  simp only [mem_fiber]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm

theorem card_fiber_le (x : ι → Fin q) : (fiber I x).card ≤ q ^ I.card := by
  let r (y : ι → Fin q) := fun i : I ↦ y i.val
  have hi : Set.InjOn r ↑(fiber I x) := by
    intro y hy z hz he
    funext j
    by_cases hj : j ∈ I
    · exact congrFun he ⟨j, hj⟩
    · exact ((mem_fiber I).mp hy j hj).symm.trans ((mem_fiber I).mp hz j hj)
  simpa using Finset.card_le_card_of_injOn r (fun _ _ ↦ Finset.mem_univ _) hi

/-- One contribution to the unnormalized single-site Dirichlet form. -/
def siteEnergy (i : ι) : ℝ := ∑ x, p x * ‖f x - resample p i f x‖ ^ 2

variable {p} (hp : ∀ x, 0 < p x) {B : ℝ} (hB : 0 ≤ B)
  (hr : ∀ x, ∀ y ∈ fiber I x, p x ≤ B * p y)

include hp in
lemma siteEnergy_nonneg (i : ι) : 0 ≤ siteEnergy p f i :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x).le (sq_nonneg _)

include hp hB hr in
private lemma distance_le_fiber_energy (x : ι → Fin q) :
    ∀ y ∈ fiber I x,
      p x * ‖f x - f y‖ ^ 2 ≤ (2 * (I.card : ℝ)) ^ 2 * B *
        ∑ z ∈ fiber I x, ∑ i ∈ I, p z * ‖f z - resample p i f z‖ ^ 2 := by
  let D (z : ι → Fin q) (i : ι) := p z * ‖f z - resample p i f z‖ ^ 2
  let E := ∑ z ∈ fiber I x, ∑ i ∈ I, D z i
  have hD (z i) : 0 ≤ D z i := mul_nonneg (hp z).le (sq_nonneg _)
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hD _ _
  have hstep (z) (hz : z ∈ fiber I x) (i) (hi : i ∈ I) :
      √(p x) * ‖f z - resample p i f z‖ ≤ √(B * E) := by
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (hp x).le]
    refine (mul_le_mul_of_nonneg_right (hr x z hz) (sq_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (f := D z) (fun _ _ ↦ hD _ _) hi).trans
        (Finset.single_le_sum (f := fun w ↦ ∑ j ∈ I, D w j)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hD _ _) hz)) hB
  have hpath (J : Finset ι) (hJ : J ⊆ I) (y) (hy : y ∈ fiber J x) :
      √(p x) * ‖f x - f y‖ ≤ 2 * (J.card : ℝ) * √(B * E) := by
    induction J using Finset.induction_on generalizing y with
    | empty =>
      have he : x = y := funext fun i ↦ (mem_fiber _).mp hy i (Finset.notMem_empty _)
      simp [he]
    | @insert i J hi ih =>
      obtain ⟨hiI, hJI⟩ := Finset.insert_subset_iff.mp hJ
      let z := Function.update y i (x i)
      have hz : z ∈ fiber J x := by
        apply (mem_fiber _).mpr
        intro j hj
        by_cases h : j = i
        · simp [z, h]
        · rw [show z j = y j from Function.update_of_ne h _ _]
          exact (mem_fiber _).mp hy j (by simp [h, hj])
      have hz' : z ∈ fiber I x := (mem_fiber _).mpr fun j hj ↦
        (mem_fiber _).mp hz j (fun hm ↦ hj (hJI hm))
      have hy' : y ∈ fiber I x := (mem_fiber _).mpr fun j hj ↦
        (mem_fiber _).mp hy j (fun hm ↦ hj (hJ hm))
      have hc : resample p i f z = resample p i f y :=
        resample_eq p i f fun j hj ↦ Function.update_of_ne hj _ _
      have ht : ‖f x - f y‖ ≤ ‖f x - f z‖ + (‖f z - resample p i f z‖ +
          ‖f y - resample p i f y‖) := by
        rw [hc, norm_sub_rev (f y)]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (f z) _).trans
          (by gcongr; exact norm_sub_le_norm_sub_add_norm_sub _ _ _)
      refine (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _)).trans ?_
      rw [mul_add, mul_add, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      exact (add_le_add (ih hJI z hz) (add_le_add (hstep z hz' i hiI)
        (hstep y hy' i hiI))).trans_eq (by ring)
  intro y hy
  have h := pow_le_pow_left₀ (by positivity) (hpath I (Finset.Subset.refl _) y hy) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (hp x).le, Real.sq_sqrt (by positivity), ← mul_assoc] at h
  exact h


/-- Cost of replacing an arbitrary block change by a sequence of single-site changes. -/
def blockCost (q k : ℕ) (B : ℝ) : ℝ := (q : ℝ) ^ k * ((2 * (k : ℝ)) ^ 2 * B) * q ^ k

include hp hB hr in
/-- Comparison on blocks of at most k coordinates with weight ratio at most B.
The constant is independent of the number of coordinates outside the block. -/
theorem block_energy_le [NeZero q] {k : ℕ} (hk : I.card ≤ k) :
    (∑ x, ∑ y ∈ fiber I x, p x * ‖f x - f y‖ ^ 2) ≤
      blockCost q k B * ∑ i ∈ I, siteEnergy p f i := by
  let D (z : ι → Fin q) := ∑ i ∈ I, p z * ‖f z - resample p i f z‖ ^ 2
  have hd (z) : 0 ≤ D z := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hp z).le (sq_nonneg _)
  have hcard (x : ι → Fin q) : ((fiber I x).card : ℝ) ≤ (q : ℝ) ^ k := by
    exact_mod_cast (card_fiber_le I x).trans (Nat.pow_le_pow_right (NeZero.pos q) hk)
  have hc (x : ι → Fin q) :
      ∑ y ∈ fiber I x, p x * ‖f x - f y‖ ^ 2 ≤
        (q : ℝ) ^ k * (((2 * (k : ℝ)) ^ 2 * B) * ∑ z ∈ fiber I x, D z) := by
    refine (Finset.sum_le_sum (fun y hy ↦ distance_le_fiber_energy f I hp hB hr x y hy)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have he : 0 ≤ ∑ z ∈ fiber I x, D z := Finset.sum_nonneg fun _ _ ↦ hd _
    change _ * (_ * ∑ z ∈ fiber I x, D z) ≤ _
    gcongr
    exact hcard x
  refine (Finset.sum_le_sum fun x _ ↦ hc x).trans ?_
  simp only [← Finset.mul_sum, blockCost, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ hB
  have he : (∑ i ∈ I, siteEnergy p f i) = ∑ z, D z := by
    unfold siteEnergy D
    rw [Finset.sum_comm]
  rw [he, Finset.mul_sum]
  simp_rw [fiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  change (∑ x : ι → Fin q, if ∀ i ∉ I, x i = z i then D z else 0) ≤ _
  simp_rw [show ∀ x : ι → Fin q, (∀ i ∉ I, x i = z i) ↔ (∀ i ∉ I, z i = x i) from
    fun x ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hcard z) (hd z)

end TNLean.PEPS.HiddenSpin
