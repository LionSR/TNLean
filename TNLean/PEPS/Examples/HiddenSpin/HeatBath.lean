/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Rate-one heat-bath gaps of finite classical systems

Resampling one coordinate amounts to taking the conditional mean with all other
coordinates fixed. We use complex-valued test functions so the Dirichlet form agrees
directly with the quadratic form of a quantum parent. Weights need no normalization.
-/

@[expose] public section

noncomputable section

namespace TNLean.PEPS.HiddenSpin

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ}
  (p : (ι → Fin q) → ℝ)

/-- Delete one coordinate, keeping all the others. -/
def eraseSite (i : ι) (x : ι → Fin q) : {j // j ≠ i} → Fin q := fun j ↦ x j.val

omit [Fintype ι] [DecidableEq ι] in
theorem eraseSite_eq_iff (i : ι) (x y : ι → Fin q) :
    eraseSite i x = eraseSite i y ↔ ∀ j ≠ i, x j = y j :=
  ⟨fun h j hj ↦ congrFun h ⟨j, hj⟩, fun h ↦ funext fun j ↦ h _ j.property⟩

/-- Conditional mean after refreshing coordinate i. -/
def resample (i : ι) (f : (ι → Fin q) → ℂ) (x : ι → Fin q) : ℂ :=
  (∑ y with eraseSite i y = eraseSite i x, (p y : ℂ) * f y) /
    ∑ y with eraseSite i y = eraseSite i x, (p y : ℂ)

theorem resample_eq (i : ι) (f : (ι → Fin q) → ℂ) {x y : ι → Fin q}
    (h : ∀ j ≠ i, x j = y j) : resample p i f x = resample p i f y := by
  unfold resample
  rw [(eraseSite_eq_iff i x y).mpr h]

/-- The centered residual is orthogonal to every function of the other coordinates. -/
theorem sum_resample_residual_eq_zero (hp : ∀ x, 0 < p x)
    (i : ι) (f g : (ι → Fin q) → ℂ) (hg : ∀ x y, (∀ j ≠ i, x j = y j) → g x = g y) :
    (∑ x, (p x : ℂ) * (f x - resample p i f x) * g x) = 0 := by
  rw [← Finset.sum_fiberwise Finset.univ (eraseSite i)]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  let S := Finset.univ.filter fun x : ι → Fin q ↦ eraseSite i x = r
  by_cases hn : S.Nonempty
  · obtain ⟨x, hx⟩ := hn
    have he := (Finset.mem_filter.mp hx).2
    have hh (y) (hy : y ∈ S) := (eraseSite_eq_iff i y x).mp
      (((Finset.mem_filter.mp hy).2).trans he.symm)
    have hsum : (∑ y ∈ S, (p y : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sum, Complex.ofReal_ne_zero]
      exact (Finset.sum_pos (fun y _ ↦ hp y) ⟨x, hx⟩).ne'
    calc
      _ = ∑ y ∈ S, (p y : ℂ) * (f y - resample p i f x) * g x :=
        Finset.sum_congr rfl fun y hy ↦ by rw [resample_eq p i f (hh y hy), hg _ _ (hh y hy)]
      _ = 0 := by
        simp only [← Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
        rw [resample, he]
        change ((∑ y ∈ S, (p y : ℂ) * f y) - _ * (_ / ∑ y ∈ S, (p y : ℂ))) * g x = 0
        rw [mul_div_cancel₀ _ hsum, sub_self, zero_mul]
  · exact Finset.sum_eq_zero fun x hx ↦ (hn ⟨x, hx⟩).elim

/-- A lower bound for the continuous-time single-site heat-bath gap, with every
coordinate refreshed at rate one. -/
def IsHeatBathGap (δ : ℝ) : Prop :=
  ∀ f : (ι → Fin q) → ℂ, (∑ x, (p x : ℂ) * f x) = 0 →
    δ * (∑ x, p x * ‖f x‖ ^ 2) ≤
      ∑ i, ∑ x, p x * ‖f x - resample p i f x‖ ^ 2

end TNLean.PEPS.HiddenSpin
