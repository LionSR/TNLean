/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Injectivity
public import TNLean.MPS.Tensor
public import QICLean.Kraus.Wielandt.SpanGrowth.EigenvectorSpreading
public import QICLean.Algebra.MatrixAlgebra.MatrixFamilyAction
import QICLean.Algebra.Matrix.MatrixSingleSpan
import QICLean.Kraus.Wielandt.SpanGrowth.AlgebraSpan
import QICLean.Kraus.Wielandt.SpanGrowth.NonzeroTraceProduct
import QICLean.Kraus.Wielandt.SpanGrowth.CumulativeToWordSpan

/-!
# Cumulative word spans and TN injectivity

For an MPS tensor $A$, the exact word span $S_n(A)$ contains products of
length $n$, while the cumulative span $T_n(A)$ contains products of length at
most $n$. This file also relates these spaces to block injectivity and
normality.

## Main results

* `MPSTensor.isNormal_of_algSpan_eq_top_of_aperiodic`: a tensor whose letters
  generate the full matrix algebra and whose one-letter span contains the
  identity is normal.
* `MPSTensor.cumulativeSpan_eq_top_of_isNormal_sharp`: for a normal tensor the
  words of length at most `D² - dim S₁(A) + 1` span the full matrix algebra.
* `MPSTensor.isNormal_of_single_eq_two_words`: normality from expressions of the
  matrix units in words of length two.

## References

* arXiv:0909.5347, Lemma 1 and Proposition 3
* arXiv:1606.00608, Section 2.3
-/

@[expose] public section

section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-! ### Injectivity and normality -/

/-- Zero-block injectivity forces one-dimensional bond space. -/
theorem bondDim_eq_one_of_isNBlkInjective_zero [NeZero D]
    (A : MPTensor α (Fin D)) (hA : Kraus.IsNBlkInjective A 0) :
    D = 1 := by
  by_contra hD_ne
  have hD_pos : 0 < D := NeZero.pos D
  have hD_ge : 2 ≤ D := by omega
  have htop : Kraus.wordSpan A 0 =
      (⊤ : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ)) := hA
  exact Kraus.wordSpan_zero_ne_top_of_two_le A hD_ge htop

end MPSTensor

end

section

open scoped Matrix
open MPSTensor

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-! ## MPS-specific consequences -/

/-- If `Kraus.cumulativeSpan A N = ⊤` and the identity belongs to the one-letter span,
then `A` is normal. -/
theorem isNormal_of_cumulativeSpan_eq_top_of_aperiodic
    (A : MPTensor α (Fin D)) {N : ℕ}
    (hcs : Kraus.cumulativeSpan A N = ⊤)
    (hone : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ Kraus.wordSpan A 1) :
    Kraus.IsNormal A := by
  refine ⟨N + 1, Nat.zero_lt_succ N, ?_⟩
  change Kraus.wordSpan A (N + 1) = ⊤
  rw [← Kraus.cumulativeSpan_eq_wordSpan_of_one_mem_wordSpan_one A hone]
  exact eq_top_iff.mpr (hcs.ge.trans (Kraus.cumulativeSpan_mono A N))

/-- If the generated matrix algebra is full and the identity belongs to the
one-letter span, then `A` is normal. -/
theorem isNormal_of_algSpan_eq_top_of_aperiodic
    (A : MPTensor α (Fin D))
    (halg : Matrix.algSpan A = ⊤)
    (hone : (1 : Matrix (Fin D) (Fin D) ℂ) ∈ Kraus.wordSpan A 1) :
    Kraus.IsNormal A := by
  obtain ⟨N, hN⟩ := Kraus.exists_cumulativeSpan_eq_top_of_algSpan_eq_top A halg
  exact isNormal_of_cumulativeSpan_eq_top_of_aperiodic A hN hone

end MPSTensor

end

section

open scoped Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- **Lemma 1, sharp span form** (arXiv:0909.5347): if `A` is normal, its cumulative
word span is full by step `D² − dim(S₁(A)) + 1`. -/
theorem cumulativeSpan_eq_top_of_isNormal_sharp
    (A : MPTensor α (Fin D)) (hN : Kraus.IsNormal A) :
    Kraus.cumulativeSpan A (D ^ 2 - Module.finrank ℂ (Kraus.wordSpan A 1) + 1) = ⊤ := by
  obtain ⟨N, _, hN⟩ := hN
  exact Kraus.cumulativeSpan_eq_top_of_wordSpan_eq_top_sharp A hN

end MPSTensor

end

section

namespace MPSTensor

/-! ### Normality from two-word matrix units -/

/-- **Normality from two-word matrix units.** A tensor is normal when every matrix unit is a
linear combination of two words of length two: the length-two words then span the full matrix
algebra. -/
theorem isNormal_of_single_eq_two_words {d D : ℕ} (A : MPSTensor d D)
    (h : ∀ i j : Fin D, ∃ a b c e : Fin d, ∃ u v : ℂ,
      Matrix.single i j (1 : ℂ) = u • (A a * A b) + v • (A c * A e)) :
    Kraus.IsNormal A := by
  refine ⟨2, two_pos, ?_⟩
  rw [Kraus.IsNBlkInjective, Kraus.wordSpan]
  set T := Submodule.span ℂ
    (Set.range fun σ : Fin 2 → Fin d => Kraus.evalWord A (List.ofFn σ)) with hT
  have hword : ∀ a b : Fin d, A a * A b ∈ T := by
    intro a b
    refine Submodule.subset_span ⟨![a, b], ?_⟩
    simp [Kraus.evalWord, List.ofFn_succ]
  refine T.eq_top_of_forall_single_mem fun i j => ?_
  obtain ⟨a, b, c, e, u, v, hX⟩ := h i j
  rw [hX]
  exact T.add_mem (T.smul_mem _ (hword a b)) (T.smul_mem _ (hword c e))

end MPSTensor

end
