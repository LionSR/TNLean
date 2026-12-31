/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Bounds
import QICLean.Kraus.Wielandt.SpanGrowth.InvertibleWordSpan
import QICLean.Kraus.Wielandt.Inequality.Qubit

/-!
# Exact-length spanning in dimension two

Every normal family on a two-dimensional bond has an invertible linear
combination and spans the full algebra at length three. No normalization,
positivity or bound on the number of letters is needed.

Project result for the optimal index question in Pérez-García,
Verstraete, Wolf and Cirac, quant-ph/0608197, Appendix A,
`MPSarchive.tex`, lines 2094–2111. The growth argument is the invertible
case of Sanz, Pérez-García, Wolf and Cirac, arXiv:0909.5347, Theorem 1.
-/

@[expose] public section

open Matrix Module

namespace Kraus

variable {ι : Type*} {D : ℕ}

/-- A normal one-letter span acts faithfully from both sides. Given a
nonzero matrix one can use the same element of the span on either side. -/
theorem IsNormal.exists_mem_wordSpan_one_mul_ne {K : ι → Matrix (Fin D) (Fin D) ℂ}
    (hK : IsNormal K) {A : Matrix (Fin D) (Fin D) ℂ} (hA : A ≠ 0) :
    ∃ X ∈ wordSpan K 1, A * X ≠ 0 ∧ X * A ≠ 0 := by
  obtain ⟨n, hn, he⟩ := hK
  have h : 1 ∈ wordSpan K n := by rw [show wordSpan K n = ⊤ from he]; exact Submodule.mem_top
  have hl : ∃ X ∈ wordSpan K 1, A * X ≠ 0 := by
    by_contra! hz
    rw [show n = 1 + (n - 1) by omega, wordSpan_add] at h
    apply hA
    have hh : A * 1 = 0 := by
      refine Submodule.mul_induction_on h (C := fun Y ↦ A * Y = 0) ?_ ?_
      · intro X hX Y _
        rw [← Matrix.mul_assoc, hz X hX, Matrix.zero_mul]
      · intro X Y hx hy
        rw [Matrix.mul_add, hx, hy, add_zero]
    simpa using hh
  have hr : ∃ X ∈ wordSpan K 1, X * A ≠ 0 := by
    by_contra! hz
    rw [show n = n - 1 + 1 by omega, wordSpan_add] at h
    apply hA
    have hh : 1 * A = 0 := by
      refine Submodule.mul_induction_on h (C := fun Y ↦ Y * A = 0) ?_ ?_
      · intro X _ Y hY
        rw [Matrix.mul_assoc, hz Y hY, Matrix.mul_zero]
      · intro X Y hx hy
        rw [Matrix.add_mul, hx, hy, add_zero]
    simpa using hh
  obtain ⟨X, hX, hx⟩ := hl
  obtain ⟨Y, hY, hy⟩ := hr
  by_cases h₁ : X * A = 0
  · by_cases h₂ : A * Y = 0
    · exact ⟨X + Y, (wordSpan K 1).add_mem hX hY, by simpa [Matrix.mul_add, h₂],
        by simpa [Matrix.add_mul, h₁]⟩
    · exact ⟨Y, hY, h₂, hy⟩
  exact ⟨X, hX, hx, h₁⟩

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- Normality with an invertible combination takes at least two independent
letters if the bond dimension exceeds one. -/
theorem IsNormal.two_le_krausRank_of_isUnit {K : ι → Matrix (Fin D) (Fin D) ℂ}
    (hK : IsNormal K) (hD : 2 ≤ D) {A} (hA : A ∈ wordSpan K 1) (hU : IsUnit A) :
    2 ≤ krausRank K := by
  let : NeZero D := ⟨by omega⟩
  have hB : IsNormal (oneStepAugment K A) := by
    obtain ⟨n, hn, he⟩ := hK
    exact ⟨n, hn, show wordSpan (oneStepAugment K A) n = ⊤ by
      rw [wordSpan_oneStepAugment_eq K hA]
      exact he⟩
  have hz : finrank ℂ (wordSpan (oneStepAugment K A) 0) = 1 := by
    rw [wordSpan_zero, finrank_span_singleton one_ne_zero]
  have hh := wordSpan_finrank_strict_mono_of_isUnit_of_isNormal (oneStepAugment K A)
    none hU hB 0 (by rw [hz]; nlinarith)
  rw [hz, wordSpan_oneStepAugment_eq K hA] at hh
  exact hh

/-- Every normal family of complex two-by-two matrices spans at length three. -/
theorem IsNormal.isNBlkInjective_three_of_fin_two {K : ι → Mat} (hK : IsNormal K) :
    IsNBlkInjective K 3 := by
  obtain ⟨A, hA, hu⟩ := hK.exists_isUnit_mem_wordSpan_one_fin_two
  have hr := hK.two_le_krausRank_of_isUnit le_rfl hA hu
  exact isNBlkInjective_of_le (Nat.succ_pos _)
    (wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit K hK hA hu) (by omega)

end Kraus

/-- Dimension-two upper bound on the positive injectivity index. -/
theorem MPSTensor.iIndex_le_three_of_isNormal_two {ι : Type*}
    (K : MPTensor ι (Fin 2)) (hK : Kraus.IsNormal K) : MPSTensor.iIndex K ≤ 3 :=
  Nat.sInf_le (show 3 ∈ {n | 0 < n ∧ Kraus.wordSpan K n = ⊤} from
    ⟨by decide, hK.isNBlkInjective_three_of_fin_two⟩)
