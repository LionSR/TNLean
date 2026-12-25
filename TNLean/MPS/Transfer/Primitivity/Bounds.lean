/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Kraus.Wielandt.QuantumWielandt
public import TNLean.MPS.Transfer.Primitivity.Definitions
import QICLean.Kraus.Blocking
import QICLean.Kraus.Wielandt.SpanGrowth.InvertibleWordSpan
import QICLean.Kraus.Wielandt.SpanGrowth.NonzeroTraceProduct
import QICLean.Spectral.Eigenvalue.NonzeroTraceEigenvalue

/-!
# Theorem 1: the quantum Wielandt inequality for the index `i(A)`

This file states the three bounds of **Theorem 1** of Sanz–Pérez-García–Wolf–Cirac,
*A quantum version of Wielandt's inequality* (arXiv:0909.5347), equivalently Wolf's Theorem 6.9,
for the index `i(A)`, the least `n ≥ 1` with `S_n(A) = M_D(ℂ)`:

* `iIndex_le_general_of_isNormal`: `i(A) ≤ (D² − krausRank(A) + 1) · D²`;
* `iIndex_le_of_mem_wordSpan_one_of_isUnit`: `i(A) ≤ D² − krausRank(A) + 1` when the one-step
  space `S₁(A)` contains an invertible matrix;
* `iIndex_le_sq_of_mem_wordSpan_one_of_nonzero_eigenvalue`: `i(A) ≤ D²` when `S₁(A)` contains a
  matrix with a nonzero eigenvalue.

It also states the paper's Lemma 1, the existence of a short word with nonzero trace, as
`exists_nonzero_trace_word_of_isNormal_sharp_pos`.

The source states its theorem for a primitive channel `E_A`. By Proposition 3 of the source
(`MPSTensor.primitivity_tfae`), a trace-preserving family is primitive exactly when it is normal,
so the hypothesis here is `Kraus.IsNormal A`. The bounds do not use the trace-preserving
normalization. The equalities `S_n(A) = M_D(ℂ)` behind cases (2) and (3) are
`Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit` and
`Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue`. The comparison
`q(E_A) ≤ i(A)` of Proposition 1 is `qIndex_le_iIndex_of_tracePreserving` in
`Primitivity/Equivalence.lean`.

## References

* [SPGWC09] Sanz, Pérez-García, Wolf, Cirac, arXiv:0909.5347, Lemma 1 and Theorem 1
* [Wolf12] Wolf, *Quantum Channels & Operations*, Theorem 6.9
-/

@[expose] public section

open scoped Matrix
open Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- **Lemma 1 of arXiv:0909.5347, with a word of positive length**.

For positive `D`, if `A` is normal, then
there exists a **positive-length** word `w` with `|w| ≤ D² − krausRank(A) + 1`
such that `tr(Kraus.evalWord A w) ≠ 0`.

The source has the parameter `d`, the number of Kraus operators: "If E_A is
primitive, then there exists A^(n) ∈ S_n(A) with n ≤ D² − d + 1 such that
tr(A^(n)) ≠ 0." In general `krausRank A = dim(S₁(A)) ≤ d`, with equality for a
linearly independent Kraus family.

The bound `1 ≤ w.length` is needed for the blocking
argument in Theorem 1 case (1). The positive-level cumulative
span of positive-length words reaches `⊤` by this sharp bound, so `1` is a
linear combination of positive-length word products; since `tr(1) = D ≠ 0`,
one of those products has nonzero trace.

Paper: arXiv:0909.5347, Lemma 1; Wolf, Chapter 6.
-/
theorem exists_nonzero_trace_word_of_isNormal_sharp_pos [NeZero D]
    (A : MPTensor α (Fin D))
    (hN : Kraus.IsNormal A) :
    ∃ w : List α,
      1 ≤ w.length ∧
      w.length ≤ D ^ 2 - Kraus.krausRank A + 1 ∧
      Matrix.trace (Kraus.evalWord A w) ≠ 0 := by
  obtain ⟨N, hNpos, hN⟩ := hN
  exact Kraus.exists_nonzero_trace_word_sharp_pos A hN hNpos

/-- **Theorem 1, case (2)**: if `A` is normal and `S₁(A) = Kraus.wordSpan A 1` contains an
invertible matrix, then `i(A) ≤ D ^ 2 - krausRank A + 1`.

Paper: arXiv:0909.5347, Theorem 1 case (2); Wolf, Theorem 6.9.
-/
theorem iIndex_le_of_mem_wordSpan_one_of_isUnit
    (A : MPTensor α (Fin D))
    (hN : Kraus.IsNormal A)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ Kraus.wordSpan A 1)
    (hInv : IsUnit X) :
    iIndex A ≤ D ^ 2 - Kraus.krausRank A + 1 :=
  Nat.sInf_le ⟨by omega, Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit A hN hX hInv⟩

/-- **Theorem 1, case (3)**: if `A` is normal and `S₁(A) = Kraus.wordSpan A 1` contains a matrix
with a nonzero eigenvalue, then `i(A) ≤ D ^ 2`. The source assumes in addition that this matrix
is not invertible; for an invertible matrix the bound follows from case (2).

Paper: arXiv:0909.5347, Theorem 1 case (3); Wolf, Theorem 6.9.
-/
theorem iIndex_le_sq_of_mem_wordSpan_one_of_nonzero_eigenvalue
    [NeZero D]
    (A : MPTensor α (Fin D))
    (hN : Kraus.IsNormal A)
    {X : Matrix (Fin D) (Fin D) ℂ}
    (hX : X ∈ Kraus.wordSpan A 1)
    {φ : Fin D → ℂ} {μ : ℂ} (hφ : φ ≠ 0) (hμ : μ ≠ 0)
    (heig : X *ᵥ φ = μ • φ) :
    iIndex A ≤ D ^ 2 :=
  Nat.sInf_le ⟨pow_pos (NeZero.pos D) 2,
    Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue A hN hX hμ hφ heig⟩

/-- **Theorem 1, case (1)**: the general Wielandt bound
`iIndex A ≤ (D² − krausRank A + 1) · D²`.

Under normality:
1. By sharp Lemma 1, there exists a word `w` of length
   `n ≤ D² − krausRank(A) + 1` with `tr(Kraus.evalWord A w) ≠ 0`.
2. This matrix has a nonzero eigenvalue `μ` with eigenvector `φ`.
3. The `n`-blocked tensor `Kraus.block A n` has this matrix as a Kraus operator, so
   `Kraus.wordSpan (Kraus.block A n) (D²) = ⊤` by the word-span form of case (3).
4. Transferring back: `Kraus.wordSpan A (D² · n) = ⊤`.
5. Hence `i(A) ≤ D² · n ≤ (D² − krausRank(A) + 1) · D²`.

Paper: arXiv:0909.5347, Theorem 1; Wolf, Theorem 6.9.
-/
theorem iIndex_le_general_of_isNormal [NeZero D]
    (A : MPTensor α (Fin D))
    (hN : Kraus.IsNormal A) :
    iIndex A ≤ (D ^ 2 - Kraus.krausRank A + 1) * D ^ 2 := by
  obtain ⟨w, hwpos, hwlen, hwtr⟩ := exists_nonzero_trace_word_of_isNormal_sharp_pos A hN
  obtain ⟨μ, φ, hμ, hφ, heig⟩ := exists_eigenvector_of_trace_ne_zero _ hwtr
  have hword : Kraus.block A w.length w.get = Kraus.evalWord A w := by
    rw [Kraus.block_apply, List.ofFn_get]
  have hblock : Kraus.wordSpan (Kraus.block A w.length) (D ^ 2) = ⊤ :=
    Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue _ (hN.block hwpos)
      (Kraus.apply_mem_wordSpan_one _ w.get) hμ hφ (by rw [hword]; exact heig)
  rw [Kraus.wordSpan_block] at hblock
  calc
    iIndex A ≤ D ^ 2 * w.length :=
      Nat.sInf_le ⟨Nat.mul_pos (pow_pos (NeZero.pos D) 2) hwpos, hblock⟩
    _ ≤ D ^ 2 * (D ^ 2 - Kraus.krausRank A + 1) := Nat.mul_le_mul_left _ hwlen
    _ = (D ^ 2 - Kraus.krausRank A + 1) * D ^ 2 := Nat.mul_comm _ _

end MPSTensor
