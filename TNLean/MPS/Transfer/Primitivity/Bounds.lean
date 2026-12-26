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
# The quantum Wielandt inequality for normal tensors

This file states the three bounds of Theorem 1 of Sanz, Pérez-García, Wolf and
Cirac, *A quantum version of Wielandt's inequality*, arXiv:0909.5347 (Wolf,
*Quantum Channels & Operations*, Theorem 6.9) for the index `iIndex A`, the least
positive length at which the words of `A` span the full matrix algebra.

The source assumes a primitive channel. By its Proposition 3
(`MPSTensor.primitivity_tfae`) a trace-preserving family is primitive exactly when
it is normal, and the bounds need only `Kraus.IsNormal A`. The spans at the two
lengths `D² - krausRank A + 1` and `D²` are
`Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit` and
`Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue` of QICLean.

## Main results

* `MPSTensor.iIndex_le_of_mem_wordSpan_one_of_isUnit`: `i(A) ≤ D² - krausRank A + 1`
  if a combination of the letters is invertible.
* `MPSTensor.iIndex_le_sq_of_mem_wordSpan_one_of_nonzero_eigenvalue`: `i(A) ≤ D²`
  if a combination of the letters has a nonzero eigenvalue.
* `MPSTensor.iIndex_le_sq_of_isHermitian`: `i(A) ≤ D²` if a letter is Hermitian
  and nonzero.
* `MPSTensor.iIndex_le_general_of_isNormal`: `i(A) ≤ (D² - krausRank A + 1) D²`.
-/

@[expose] public section

open Matrix

namespace MPSTensor

variable {α : Type*} {D : ℕ}

/-- **Quantum Wielandt inequality, invertible case.** If `A` is normal and some
linear combination of its letters is invertible, then
`iIndex A ≤ D ^ 2 - Kraus.krausRank A + 1`.

Source: arXiv:0909.5347, Theorem 1, second bound; Wolf, Theorem 6.9. -/
theorem iIndex_le_of_mem_wordSpan_one_of_isUnit
    (A : MPTensor α (Fin D)) (hN : Kraus.IsNormal A)
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X ∈ Kraus.wordSpan A 1) (hInv : IsUnit X) :
    iIndex A ≤ D ^ 2 - Kraus.krausRank A + 1 :=
  Nat.sInf_le ⟨Nat.succ_pos _,
    Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_isUnit A hN hX hInv⟩

/-- **Quantum Wielandt inequality, nonzero eigenvalue.** If `A` is normal and some
linear combination of its letters has a nonzero eigenvalue, then `iIndex A ≤ D ^ 2`.

The source states this for a singular matrix; for an invertible one the bound
`iIndex_le_of_mem_wordSpan_one_of_isUnit` is at least as good.

Source: arXiv:0909.5347, Theorem 1, third bound; Wolf, Theorem 6.9. -/
theorem iIndex_le_sq_of_mem_wordSpan_one_of_nonzero_eigenvalue [NeZero D]
    (A : MPTensor α (Fin D)) (hN : Kraus.IsNormal A)
    {X : Matrix (Fin D) (Fin D) ℂ} (hX : X ∈ Kraus.wordSpan A 1)
    {φ : Fin D → ℂ} {μ : ℂ} (hφ : φ ≠ 0) (hμ : μ ≠ 0) (heig : X *ᵥ φ = μ • φ) :
    iIndex A ≤ D ^ 2 :=
  Nat.sInf_le ⟨pow_pos (NeZero.pos D) 2,
    Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue A hN hX hμ hφ heig⟩

/-- If `A` is normal and one of its letters is Hermitian and nonzero, then `iIndex A ≤ D ^ 2`:
the letter has a nonzero eigenvalue.

Source: arXiv:quant-ph/0608197, lines 2134--2143, where two sites are blocked first.

**Local fix (no blocking):** the printed argument needs every letter to be Hermitian; see
`docs/paper-gaps/pgvwc07_printed_statements.tex`. -/
theorem iIndex_le_sq_of_isHermitian [NeZero D]
    (A : MPTensor α (Fin D)) (hN : Kraus.IsNormal A) {a : α}
    (hA : (A a).IsHermitian) (h0 : A a ≠ 0) : iIndex A ≤ D ^ 2 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (mt hA.eigenvalues_eq_zero_iff.mp h0)
  exact iIndex_le_sq_of_mem_wordSpan_one_of_nonzero_eigenvalue A hN
    (Kraus.apply_mem_wordSpan_one A a)
    (fun h ↦ hA.eigenvectorBasis.orthonormal.ne_zero k (WithLp.ofLp_injective 2 h))
    (Complex.ofReal_ne_zero.mpr hk) (by simpa using hA.mulVec_eigenvectorBasis k)

/-- **Quantum Wielandt inequality.** If `A` is normal, then
`iIndex A ≤ (D ^ 2 - Kraus.krausRank A + 1) * D ^ 2`.

Some word `w` of length `1 ≤ n ≤ D ^ 2 - Kraus.krausRank A + 1` has nonzero trace,
hence a nonzero eigenvalue. It is a letter of the tensor blocked over `n` sites, whose
words of length `D ^ 2` therefore span the full matrix algebra; these are the words
of `A` of length `D ^ 2 * n`.

Source: arXiv:0909.5347, Theorem 1, first bound; Wolf, Theorem 6.9. -/
theorem iIndex_le_general_of_isNormal [NeZero D]
    (A : MPTensor α (Fin D)) (hN : Kraus.IsNormal A) :
    iIndex A ≤ (D ^ 2 - Kraus.krausRank A + 1) * D ^ 2 := by
  obtain ⟨N, hNpos, hNtop⟩ := id hN
  obtain ⟨w, hwpos, hwlen, hwtr⟩ := Kraus.exists_nonzero_trace_word_sharp_pos A hNtop hNpos
  obtain ⟨μ, φ, hμ, hφ, heig⟩ := exists_eigenvector_of_trace_ne_zero _ hwtr
  have hletter : Kraus.evalWord A w ∈ Kraus.wordSpan (Kraus.block A w.length) 1 := by
    simpa only [Kraus.block_apply, List.ofFn_get] using
      Kraus.apply_mem_wordSpan_one (Kraus.block A w.length) w.get
  have htop : Kraus.wordSpan (Kraus.block A w.length) (D ^ 2) = ⊤ :=
    Kraus.wordSpan_eq_top_of_mem_wordSpan_one_of_nonzero_eigenvalue _ (hN.block hwpos)
      hletter hμ hφ heig
  rw [Kraus.wordSpan_block] at htop
  calc iIndex A ≤ D ^ 2 * w.length :=
        Nat.sInf_le ⟨Nat.mul_pos (pow_pos (NeZero.pos D) 2) hwpos, htop⟩
    _ ≤ (D ^ 2 - Kraus.krausRank A + 1) * D ^ 2 := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_right _ hwlen

end MPSTensor
