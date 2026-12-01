/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.DependsOn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import QICLean.ManyBody.Sites.Support

/-!
# Parity coefficients and even-orbit expectations on binary spins

The highest-order Walsh coefficient vanishes on functions missing a coordinate.
The even-orbit expectation of a quantum operator supported on a proper subset
depends only on the spins in that subset.
-/

namespace TNLean.BinarySpin

open Finset

/-- The sign carried by a binary Ising spin. -/
def isingSpinSign (b : Bool) : ℝ := if b then -1 else 1

/-- The unnormalized top Walsh coefficient of a real energy on a binary cube. -/
noncomputable def spinParitySum {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ s, (∏ i, isingSpinSign (s i)) * f s

private def flipSpin {ι : Type*} [DecidableEq ι] (i : ι) : Equiv.Perm (ι → Bool) where
  toFun s := Function.update s i (!s i)
  invFun s := Function.update s i (!s i)
  left_inv s := by ext j; by_cases h : j = i <;> simp [h]
  right_inv s := by ext j; by_cases h : j = i <;> simp [h]

/-- A local energy missing a coordinate has zero top Walsh coefficient. -/
theorem spinParitySum_eq_zero_of_dependsOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {S : Set ι} (hf : DependsOn f S) {i : ι} (hi : i ∉ S) :
    spinParitySum f = 0 := by
  classical
  let e := flipSpin i
  have he (s : ι → Bool) : f (e s) = f s :=
    hf fun j hj => by
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [e, flipSpin, hji]
  have hp (s : ι → Bool) : (∏ j, isingSpinSign (e s j)) = -(∏ j, isingSpinSign (s j)) := by
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ (fun j => isingSpinSign (s j)) (mem_univ i)]
    have hrest : (∏ j ∈ univ.erase i, isingSpinSign (e s j)) =
        ∏ j ∈ univ.erase i, isingSpinSign (s j) := by
      apply prod_congr rfl
      intro j hj
      simp [e, flipSpin, (mem_erase.mp hj).1]
    rw [hrest]
    cases h : s i <;> simp [e, flipSpin, isingSpinSign, h]
  have h := Equiv.sum_comp e (fun s => (∏ j, isingSpinSign (s j)) * f s)
  simp only [hp, he, neg_mul, sum_neg_distrib] at h
  change -spinParitySum f = spinParitySum f at h
  linarith

/-- The top coefficient of any finite sum of terms, each missing a coordinate, vanishes. -/
theorem spinParitySum_sum_eq_zero_of_dependsOn {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (terms : Finset κ) (f : κ → (ι → Bool) → ℝ) (support : κ → Set ι)
    (hlocal : ∀ j ∈ terms, DependsOn (f j) (support j))
    (hproper : ∀ j ∈ terms, ∃ i, i ∉ support j) :
    spinParitySum (fun s => ∑ j ∈ terms, f j s) = 0 := by
  unfold spinParitySum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  obtain ⟨i, hi⟩ := hproper j hj
  exact spinParitySum_eq_zero_of_dependsOn (hlocal j hj) hi

/-- The real expectation in the normalized even orbit state of a spin string and
its global flip, written in matrix entries. The two strings are distinct whenever
the site type is nonempty. -/
noncomputable def evenOrbitExpectation {V : Type*}
    (A : Matrix (V → Bool) (V → Bool) ℂ) (s : V → Bool) : ℝ :=
  ((A s s + A s (fun i => !s i) + A (fun i => !s i) s +
    A (fun i => !s i) (fun i => !s i)).re) / 2

/-- The orbit expectation of an operator on a proper region depends only on
spins in that region. Its two cross entries vanish on the untouched spin. -/
theorem dependsOn_evenOrbitExpectation {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix (V → Bool) (V → Bool) ℂ} {D : Finset V}
    (hA : A ∈ ManyBody.supportedOperators (fun _ : V => Bool) D) {i : V} (hi : i ∉ D) :
    DependsOn (evenOrbitExpectation A) (D : Set V) := by
  intro x y hxy
  have hcross (s : V → Bool) : A s (fun j => !s j) = 0 ∧ A (fun j => !s j) s = 0 := by
    have hne : s i ≠ !s i := by cases s i <;> decide
    exact ⟨ManyBody.apply_eq_zero_of_mem_supportedOperators hA hi hne,
      ManyBody.apply_eq_zero_of_mem_supportedOperators hA hi hne.symm⟩
  have hdiag (s t : V → Bool) (h : ∀ j ∈ D, s j = t j) : A s s = A t t :=
    ManyBody.IsSupportedOn.apply_eq hA h h (fun _ _ => iff_of_true rfl rfl)
  have hflip : ∀ j ∈ D, (!x j) = (!y j) := fun j hj => congrArg Bool.not (hxy j hj)
  simp only [evenOrbitExpectation, (hcross x).1, (hcross x).2, (hcross y).1, (hcross y).2,
    hdiag x y hxy, hdiag (fun j => !x j) (fun j => !y j) hflip]

/-- Linearity of even-orbit expectations for a finite sum of quantum interactions. -/
theorem evenOrbitExpectation_sum {V κ : Type*} (T : Finset κ)
    (A : κ → Matrix (V → Bool) (V → Bool) ℂ) (s : V → Bool) :
    evenOrbitExpectation (∑ j ∈ T, A j) s = ∑ j ∈ T, evenOrbitExpectation (A j) s := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [evenOrbitExpectation]
  | insert j T hj ih =>
    rw [sum_insert hj, sum_insert hj, ← ih]
    simp [evenOrbitExpectation, Complex.add_re]
    ring

end TNLean.BinarySpin
