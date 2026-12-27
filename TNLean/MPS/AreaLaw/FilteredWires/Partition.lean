/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A marked partition sum with complex activities

An event can be a summand of a gate perturbation or a clean interval on which the
vacuum has been subtracted. Different summands of the same perturbation are incompatible.
We need only multiplicativity when the two sets of events have no contact.

We expose one event on the boundary of the marks. Induction on the remaining events
bounds both the occupied contribution to the denominator and the marked numerator.
There is no enumeration of connected sets. The price of a mark depends on the total
activity of its neighbours and can be much smaller than a bound in terms of their number.
-/

@[expose] public section

open Finset

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {V : Type*} [DecidableEq V]

/-- Weights with prescribed marks touching the events in `B`. An isolated subset
of the free events contributes its ordinary weight `w`, even in the marked sum. -/
def FactorsAway (N : V → Finset V) (w f : Finset V → ℂ) (B : Finset V) : Prop :=
  ∀ A T : Finset V, Disjoint A T → Disjoint T (B ∪ A.biUnion N) →
    f (A ∪ T) = f A * w T

/-- The sum over all choices of events from a finite volume. -/
noncomputable def partition (f : Finset V → ℂ) (U : Finset V) : ℂ :=
  ∑ A ∈ U.powerset, f A

variable {N : V → Finset V} {w f : Finset V → ℂ} {B : Finset V}
  {d u : V → ℝ} {M : ℝ}

private theorem partition_split (f : Finset V → ℂ) {U : Finset V} {x : V} (hx : x ∈ U)
    (A : Finset V) :
    partition (fun T ↦ f (A ∪ T)) U =
      partition (fun T ↦ f (A ∪ T)) (U.erase x) +
      partition (fun T ↦ f (insert x A ∪ T)) (U.erase x) := by
  unfold partition
  conv_lhs => rw [← insert_erase hx, sum_powerset_insert (notMem_erase x U)]
  simp only [union_insert, insert_union]

private theorem boundary_le (hu : ∀ i, 0 ≤ u i) (A B T : Finset V) :
    ∏ i ∈ (A ∪ B) ∩ T, (1 + 4 * u i) ≤
      (∏ i ∈ A ∩ T, (1 + 4 * u i)) * ∏ i ∈ B, (1 + 4 * u i) := by
  have hp (s : Finset V) : 1 ≤ ∏ i ∈ s, (1 + 4 * u i) :=
    one_le_prod₀ fun i _ ↦ by linarith only [hu i]
  rw [← prod_union_inter]
  refine le_trans ?_ (le_mul_of_one_le_right (zero_le_one.trans (hp _)) (hp _))
  refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun i _ ↦ by have := hu i; positivity)
    (fun i _ _ ↦ by linarith only [hu i])
  intro i hi
  simp only [mem_inter, mem_union] at hi ⊢
  tauto

private theorem marked_induction (hw : FactorsAway N w w ∅)
    (hd : ∀ i, 0 ≤ d i) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1 / 2)
    (hsmall : ∀ i, d i * ∏ j ∈ N i, (1 + 4 * u j) ≤ u i)
    (hwle : ∀ A, ‖w A‖ ≤ ∏ i ∈ A, d i) (U : Finset V) :
    ∀ {f B M}, FactorsAway N w f B → 0 ≤ M → (∀ A, ‖f A‖ ≤ M * ∏ i ∈ A, d i) →
    ∀ A : Finset V, Disjoint A U →
      ‖partition (fun T ↦ f (A ∪ T)) U‖ ≤
        M * (∏ i ∈ A, d i) * (∏ j ∈ (B ∪ A.biUnion N) ∩ U, (1 + 4 * u j)) *
          ‖partition w U‖ := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro f B M hf hM hfle A hAU
    let C := B ∪ A.biUnion N
    have hc : 0 ≤ M * ∏ i ∈ A, d i :=
      mul_nonneg hM (prod_nonneg fun i _ ↦ hd i)
    rcases (C ∩ U).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · have hCU : Disjoint U C := (disjoint_iff_inter_eq_empty.mpr h).symm
      have he : partition (fun T ↦ f (A ∪ T)) U = f A * partition w U := by
        unfold partition
        rw [mul_sum]
        exact sum_congr rfl fun T hT ↦ hf A T (hAU.mono_right (mem_powerset.mp hT))
          (hCU.mono_left (mem_powerset.mp hT))
      rw [he, norm_mul, h, prod_empty, mul_one]
      exact mul_le_mul_of_nonneg_right (hfle A) (norm_nonneg _)
    obtain ⟨hxC, hxU⟩ := mem_inter.mp hx
    let T := U.erase x
    have hT : T ⊂ U := erase_ssubset hxU
    have hxu : x ∉ T := notMem_erase _ _
    have hb (s : Finset V) : 0 ≤ ∏ i ∈ s, (1 + 4 * u i) :=
      prod_nonneg fun i _ ↦ by have := hu i; positivity
    have hocc {g : Finset V → ℂ} {R : Finset V} {m : ℝ}
        (hg : FactorsAway N w g R) (hm : 0 ≤ m) (hgle : ∀ S, ‖g S‖ ≤ m * ∏ i ∈ S, d i)
        (S : Finset V) (hS : Disjoint S U) :
        ‖partition (fun Y ↦ g (insert x S ∪ Y)) T‖ ≤
          m * (∏ i ∈ S, d i) * (∏ j ∈ (R ∪ S.biUnion N) ∩ T, (1 + 4 * u j)) *
            (u x * ‖partition w T‖) := by
      have hxs := disjoint_right.mp hS hxU
      have hst := disjoint_insert_left.mpr ⟨hxu, hS.mono_right hT.1⟩
      refine (ih T hT hg hm hgle (insert x S) hst).trans ?_
      rw [prod_insert hxs, biUnion_insert, union_left_comm, union_comm (N x)]
      have hs := prod_nonneg (s := S) fun i _ ↦ hd i
      calc
        _ ≤ m * (d x * ∏ i ∈ S, d i) *
            ((∏ j ∈ (R ∪ S.biUnion N) ∩ T, (1 + 4 * u j)) *
              ∏ j ∈ N x, (1 + 4 * u j)) * ‖partition w T‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (boundary_le hu _ _ _)
            (mul_nonneg hm (mul_nonneg (hd x) hs))) (norm_nonneg _)
        _ = m * (∏ i ∈ S, d i) * (∏ j ∈ (R ∪ S.biUnion N) ∩ T, (1 + 4 * u j)) *
            ((d x * ∏ j ∈ N x, (1 + 4 * u j)) * ‖partition w T‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hsmall x) (norm_nonneg _))
          (mul_nonneg (mul_nonneg hm hs) (hb _))
    have hden : (1 - u x) * ‖partition w T‖ ≤ ‖partition w U‖ := by
      have ho := hocc hw zero_le_one (by simpa using hwle) ∅ (disjoint_empty_left _)
      have hs := partition_split w hxU ∅
      simp only [empty_union, biUnion_empty, empty_inter, prod_empty, one_mul] at ho hs
      rw [hs, sub_mul, one_mul]
      refine (sub_le_sub_left ho _).trans ?_
      simpa only [norm_neg, sub_neg_eq_add] using norm_sub_norm_le (partition w T)
        (-partition (fun Y ↦ w (insert x ∅ ∪ Y)) T)
    have hcost : (1 + u x) * ‖partition w T‖ ≤ (1 + 4 * u x) * ‖partition w U‖ := by
      have hux : 1 + u x ≤ (1 + 4 * u x) * (1 - u x) := by
        nlinarith only [mul_nonneg (hu x) (sub_nonneg.mpr (hu' x))]
      have := hu x
      exact (mul_le_mul_of_nonneg_right hux (norm_nonneg _)).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hden (by positivity))
    have hcx : C ∩ U = insert x (C ∩ T) := by
      ext i
      by_cases hi : i = x
      · simp [hi, hxU, hxC, T]
      · simp [hi, T]
    rw [partition_split f hxU, hcx, prod_insert (fun h ↦ hxu (mem_inter.mp h).2)]
    refine (norm_add_le _ _).trans ((add_le_add (ih T hT hf hM hfle A
      (hAU.mono_right hT.1)) (hocc hf hM hfle A hAU)).trans ?_)
    rw [← mul_add, ← one_add_mul, mul_comm (1 + 4 * u x),
      ← mul_assoc _ _ (1 + 4 * u x), mul_assoc _ (1 + 4 * u x)]
    exact mul_le_mul_of_nonneg_left hcost (mul_nonneg hc (hb _))

/-- If `d x` pays for all neighbours of `x` at prices `1 + 4 u y`, then marks cost
only the prices of their immediate neighbours. The denominator is the modulus of
the actual complex sum. -/
theorem norm_partition_le (hw : FactorsAway N w w ∅) (hf : FactorsAway N w f B)
    (hd : ∀ i, 0 ≤ d i) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1 / 2)
    (hsmall : ∀ i, d i * ∏ j ∈ N i, (1 + 4 * u j) ≤ u i)
    (hwle : ∀ A, ‖w A‖ ≤ ∏ i ∈ A, d i) (hM : 0 ≤ M)
    (hfle : ∀ A, ‖f A‖ ≤ M * ∏ i ∈ A, d i) (U : Finset V) :
    ‖partition f U‖ ≤ M * (∏ j ∈ B ∩ U, (1 + 4 * u j)) * ‖partition w U‖ := by
  simpa using marked_induction hw hd hu hu' hsmall hwle U hf hM hfle ∅ (disjoint_empty_left _)

/-- Nonvanishing, including for complex activities. Marking every event and
requiring all to be absent gives an explicit lower bound. -/
theorem partition_ne_zero [Finite V] (hw : FactorsAway N w w ∅) (h0 : w ∅ = 1)
    (hd : ∀ i, 0 ≤ d i) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1 / 2)
    (hsmall : ∀ i, d i * ∏ j ∈ N i, (1 + 4 * u j) ≤ u i)
    (hwle : ∀ A, ‖w A‖ ≤ ∏ i ∈ A, d i) (U : Finset V) :
    partition w U ≠ 0 := by
  let _ := Fintype.ofFinite V
  let f : Finset V → ℂ := fun A ↦ if A = ∅ then 1 else 0
  have hf : FactorsAway N w f univ := by
    intro A T _ hT
    have : T = ∅ := by simpa using disjoint_iff_inter_eq_empty.mp hT
    simp [this, h0]
  have hfle (A : Finset V) : ‖f A‖ ≤ 1 * ∏ i ∈ A, d i := by
    by_cases h : A = ∅
    · simp [f, h]
    · simpa [f, h] using prod_nonneg (s := A) fun i _ ↦ hd i
  have h := norm_partition_le hw hf hd hu hu' hsmall hwle zero_le_one hfle U
  intro hn
  rw [hn] at h
  norm_num [partition, f] at h

end TNLean.MPS.AreaLaw.FilteredWires
