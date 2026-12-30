/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Bounds
import QICLean.Kraus.Wielandt.SpanGrowth.InvertibleWordSpan
import Mathlib.LinearAlgebra.Matrix.Adjugate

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

private theorem singular_minors {A : Mat} (h : A.det = 0) (i j k l : Fin 2) :
    A i j * A k l = A k j * A i l := by
  rw [det_fin_two] at h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    first | rfl | exact mul_comm _ _
          | linear_combination (norm := ring1!) h | linear_combination (norm := ring1!) -h

private theorem sandwich_ne_zero {A X : Mat} (h : A.det = 0)
    (hl : X * A ≠ 0) (hr : A * X ≠ 0) : X * A * X ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, (X * A) i j ≠ 0 := by
    by_contra! he
    exact hl (Matrix.ext he)
  obtain ⟨k, l, hkl⟩ : ∃ k l, (A * X) k l ≠ 0 := by
    by_contra! he
    exact hr (Matrix.ext he)
  intro hz
  apply mul_ne_zero hij hkl
  calc
    _ = A k j * (X * A * X) i l := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      linear_combination X i v * X u l * singular_minors h v j k u
    _ = 0 := by rw [hz, Matrix.zero_apply, mul_zero]

private theorem sandwich_zero {A X : Mat}
    (ha : A.det = 0) (hx : X.det = 0) (hs : (A + X).det = 0) :
    X * A.adjugate * X = 0 := by
  have h : (A + X).adjugate = A.adjugate + X.adjugate := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]
  have he := Matrix.mul_adjugate (A + X)
  rw [h, hs, zero_smul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    Matrix.mul_adjugate, Matrix.mul_adjugate, ha, hx, zero_smul, add_zero, zero_add] at he
  rw [eq_neg_of_add_eq_zero_left he, Matrix.neg_mul, Matrix.mul_assoc, Matrix.adjugate_mul,
    hx, zero_smul, Matrix.mul_zero, neg_zero]

/-- In dimension two a singular matrix space cannot span all matrices
at any positive length. -/
theorem IsNormal.exists_isUnit_mem_wordSpan_one_two {K : ι → Mat} (hK : IsNormal K) :
    ∃ A ∈ wordSpan K 1, IsUnit A := by
  by_contra! h
  have hs (A) (hA : A ∈ wordSpan K 1) : A.det = 0 :=
    not_not.mp fun hd ↦ h A hA ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hd))
  obtain ⟨A, hA, h₁, -⟩ := hK.exists_mem_wordSpan_one_mul_ne (A := 1) one_ne_zero
  have hn : A.adjugate ≠ 0 := by
    intro h
    have hh := A.adjugate_adjugate (by simp)
    simp [h] at hh
    exact h₁ (by simpa using hh.symm)
  obtain ⟨X, hX, hr, hl⟩ := hK.exists_mem_wordSpan_one_mul_ne hn
  exact sandwich_ne_zero (by simp [det_adjugate, hs A hA]) hl hr
    (sandwich_zero (hs A hA) (hs X hX) (hs _ ((wordSpan K 1).add_mem hA hX)))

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
  obtain ⟨A, hA, hu⟩ := hK.exists_isUnit_mem_wordSpan_one_two
  have hr := hK.two_le_krausRank_of_isUnit le_rfl hA hu
  exact isNBlkInjective_of_le (Nat.succ_pos _)
    (wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit K hK hA hu) (by omega)

end Kraus

/-- Dimension-two upper bound on the positive injectivity index. -/
theorem MPSTensor.iIndex_le_three_of_isNormal_two {ι : Type*}
    (K : MPTensor ι (Fin 2)) (hK : Kraus.IsNormal K) : MPSTensor.iIndex K ≤ 3 :=
  Nat.sInf_le (show 3 ∈ {n | 0 < n ∧ Kraus.wordSpan K n = ⊤} from
    ⟨by decide, hK.isNBlkInjective_three_of_fin_two⟩)
