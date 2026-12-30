/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.HermitianPart
public import Mathlib.Analysis.Matrix.Order
import QICLean.ManyBody.Thermal.GeneralizedCovariance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Positive representatives of local interactions

If the total Hamiltonian is Hermitian, passing to the Hermitian parts
and translating each by a scalar preserves every spectral gap. The
width of the resulting positive term is bounded by twice the original
term's distance to any scalar.
-/

@[expose] public section

noncomputable section

open Matrix Finset ComplexStarModule
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℂ}

/-- The midpoint of an order interval is a valid centre for the
operator norm. No ambient dimension factor occurs. -/
theorem norm_sub_midpoint_le {a b : ℝ} (hab : a ≤ b)
    (ha : a • (1 : Matrix m m ℂ) ≤ H) (hb : H ≤ b • 1) :
    2 * ‖H - ((a + b) / 2 : ℝ) • 1‖ ≤ b - a := by
  let c := (a + b) / 2
  let r := (b - a) / 2
  have h₁ : -(r • (1 : Matrix m m ℂ)) ≤ H - c • 1 := by
    rw [le_sub_iff_add_le, ← neg_smul, ← add_smul, show -r + c = a by unfold r c; ring]
    exact ha
  have h₂ : H - c • 1 ≤ r • 1 := by
    rw [sub_le_iff_le_add, ← add_smul, show r + c = b by unfold r c; ring]
    exact hb
  have hh : IsSelfAdjoint H := by
    have h := (IsSelfAdjoint.of_nonneg (sub_nonneg.mpr ha)).add
      ((IsSelfAdjoint.all a).smul (IsSelfAdjoint.one _))
    rwa [sub_add_cancel] at h
  have hn := IsSelfAdjoint.norm_le_max_of_le_of_le h₁ h₂
    (hh.sub ((IsSelfAdjoint.all c).smul (IsSelfAdjoint.one _)))
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hab) (by norm_num)
  rw [norm_neg, max_self, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr] at hn
  have he := hn.trans (mul_le_of_le_one_right hr
    (IsStarProjection.norm_le (IsStarProjection.one (Matrix m m ℂ))))
  change 2 * ‖H - c • 1‖ ≤ b - a
  unfold r at he
  linarith

end Matrix

open ManyBody

/-- A family of at most `N` positive contractions meets the extensive
budget after subtracting half the identity term by term. -/
theorem ManyBody.Interaction.centered_budget_of_contractions
    {V ι : Type*} [Fintype V] [Fintype ι] {X : V → Type*} [∀ v, Fintype (X v)]
    [∀ v, DecidableEq (X v)] [DecidableEq V] {S : ι → Finset V}
    (Φ : Interaction X S) (h : ∀ i, 0 ≤ Φ.term i ∧ Φ.term i ≤ 1) {N : ℕ}
    (hc : Fintype.card ι ≤ N) :
    2 * ∑ i, ‖Φ.term i - (1 / 2 : ℂ) • 1‖ ≤ N := by
  rw [Finset.mul_sum]
  refine (sum_le_card_nsmul _ _ (1 : ℝ) (fun i _ ↦ ?_)).trans ?_
  · have he := Matrix.norm_sub_midpoint_le (H := Φ.term i) (zero_le_one' ℝ)
      (by simpa using (h i).1) (by simpa using (h i).2)
    rw [← Complex.coe_smul] at he
    simpa using he
  simp only [card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

namespace ManyBody

variable {V ι : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {T : ι → Finset V}

/-- The Hermitian part of a term, translated into the positive cone
using its distance from a scalar. -/
theorem Interaction.exists_nonneg_of_centered_norm [Fintype ι] (Φ : Interaction X T)
    (hH : Φ.hamiltonian.IsHermitian) (c : ι → ℂ) :
    ∃ (Ψ : Interaction X T) (a : ℝ), Ψ.hamiltonian = Φ.hamiltonian + a • 1 ∧
      ∀ i, 0 ≤ Ψ.term i ∧ Ψ.term i ≤ (2 * ‖Φ.term i - c i • 1‖) • 1 := by
  let J (i : ι) := ‖Φ.term i - c i • 1‖
  let a (i : ι) := J i - (c i).re
  let Ψ : Interaction X T := {
    term := fun i ↦ Φ.hermitianPart.term i + a i • 1
    mem := fun i ↦ add_mem (Φ.hermitianPart.mem i) (by
      rw [← Complex.coe_smul]
      exact (supportedOperators X (T i)).smul_mem (one_mem _) _) }
  refine ⟨Ψ, ∑ i, a i, ?_, fun i ↦ ?_⟩
  · change (∑ i, (Φ.hermitianPart.term i + a i • 1)) = _
    rw [sum_add_distrib, ← sum_smul]
    exact congrArg (· + _) (Φ.hamiltonian_hermitianPart hH)
  let A := Φ.hermitianPart.term i - (c i).re • 1
  have hh : A.IsHermitian := (Φ.isHermitian_hermitianPart_term i).sub
    (isHermitian_one.smul (IsSelfAdjoint.all _))
  have he : A = (ℜ (Φ.term i - c i • 1) : Matrix (Config X) (Config X) ℂ) := by
    simp [A, Interaction.hermitianPart_term, realPart_smul, imaginaryPart_apply_coe]
  have hn : ‖A‖ ≤ J i := by
    rw [he]
    exact realPart.norm_le (Φ.term i - c i • 1)
  have he' : Ψ.term i = A + J i • 1 := by
    change Φ.hermitianPart.term i + (J i - (c i).re) • 1 = _
    rw [sub_smul]
    unfold A
    abel
  rw [he']
  refine ⟨nonneg_add_smul_one_of_norm_le hh hn, ?_⟩
  have h := nonneg_add_smul_one_of_norm_le hh.neg (show ‖-A‖ ≤ J i by rwa [norm_neg])
  rw [neg_add_eq_sub, sub_nonneg] at h
  change A + J i • 1 ≤ (2 * J i) • 1
  rw [two_mul, add_smul]
  exact add_le_add_left h _

end ManyBody
