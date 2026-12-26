/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.ParentHamiltonian.ParentInteraction.KernelChainGroundSpace
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Log
import TNLean.MPS.Examples.Wielandt.GenericInjectivityLength
import TNLean.MPS.Examples.Wielandt.GenericInjectivityTwoLetters
import TNLean.MPS.FundamentalTheorem.FixedLength.FixedLengthIntertwiner

/-!
# Parent Hamiltonians of logarithmic range

A generic tensor of bond dimension `D` is injective after blocking a number of sites proportional
to `log D`. Its parent Hamiltonian on a ring therefore has a unique ground state as soon as the
interaction range exceeds this number.

**Scope restriction (constant of the range):** the source states the range `2 log D / log d`. The
ranges proved here are larger for most `d`; see
`docs/paper-gaps/spc11_generic_injectivity_length.tex`.

## References

* [Pérez-García, Verstraete, Wolf, Cirac, *Matrix product state representations*,
  arXiv:quant-ph/0608197, lines 331–337]
-/

@[expose] public section

namespace MPSTensor

variable {d D : ℕ}

/-- If the words of length `L₀` span all matrices for generic tensors, the parent Hamiltonian of a
generic tensor has a unique ground state at every range `L > max 1 L₀`. -/
private theorem exists_mvPolynomial_groundSpace_eq_span (hd : 0 < d) [NeZero D] {L₀ : ℕ}
    (h : ∃ p : MvPolynomial (Fin d × Fin D × Fin D) ℂ, p ≠ 0 ∧ ∀ A : MPSTensor d D,
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) p ≠ 0 → Kraus.IsNBlkInjective A L₀) :
    ∃ p : MvPolynomial (Fin d × Fin D × Fin D) ℂ, p ≠ 0 ∧ ∀ A : MPSTensor d D,
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) p ≠ 0 →
        ∀ (L N : ℕ) [NeZero N], max 1 L₀ < L → L ≤ N →
          ManyBody.groundSpace (parentRingInteraction A L N).hamiltonian 0 = ℂ ∙ mpvState A N ∧
            mpvState A N ≠ 0 := by
  obtain ⟨p, hp, hA⟩ := h
  refine ⟨MvPolynomial.X (⟨0, hd⟩, 0, 0) * p, mul_ne_zero (MvPolynomial.X_ne_zero _) hp,
    fun A hpA L N _ hL hLN ↦ ?_⟩
  rw [map_mul, MvPolynomial.eval_X] at hpA
  have hletter : ∃ i, A i ≠ 0 := ⟨⟨0, hd⟩, fun h0 ↦ left_ne_zero_of_mul hpA (by simp [h0])⟩
  exact parentHamiltonian_unique_gs (isNBlkInjective_of_le_of_apply_ne_zero hletter
    (hA A (right_ne_zero_of_mul hpA)) (le_max_right 1 L₀)) (by omega) hL hLN

/-- **Parent Hamiltonians of logarithmic range**, for `d ≥ 4`. There is a nonzero polynomial in the
entries of `d` matrices of size `D ≥ 1` such that, for every tensor at which it does not vanish,
every range `L > max(1, 2 ⌈log₂ D⌉)` and every ring of `N ≥ L` sites, the zero-energy space of the
parent Hamiltonian is the line through the nonzero vector of the tensor.
Source: arXiv:quant-ph/0608197, lines 331–337. -/
theorem exists_mvPolynomial_parentHamiltonian_unique_gs_clog (hd : 4 ≤ d) [NeZero D] :
    ∃ p : MvPolynomial (Fin d × Fin D × Fin D) ℂ, p ≠ 0 ∧ ∀ A : MPSTensor d D,
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) p ≠ 0 →
        ∀ (L N : ℕ) [NeZero N], max 1 (2 * Nat.clog 2 D) < L → L ≤ N →
          ManyBody.groundSpace (parentRingInteraction A L N).hamiltonian 0 = ℂ ∙ mpvState A N ∧
            mpvState A N ≠ 0 :=
  exists_mvPolynomial_groundSpace_eq_span (by omega) (exists_mvPolynomial_isNBlkInjective_clog hd)

/-- **Parent Hamiltonians of logarithmic range**, for `d ≥ 2`: as
`exists_mvPolynomial_parentHamiltonian_unique_gs_clog`, for every range `L > 5 ⌊log₂ D⌋ + 2`.
Source: arXiv:quant-ph/0608197, lines 331–337. -/
theorem exists_mvPolynomial_parentHamiltonian_unique_gs_log (hd : 2 ≤ d) [NeZero D] :
    ∃ p : MvPolynomial (Fin d × Fin D × Fin D) ℂ, p ≠ 0 ∧ ∀ A : MPSTensor d D,
      MvPolynomial.eval (fun q ↦ A q.1 q.2.1 q.2.2) p ≠ 0 →
        ∀ (L N : ℕ) [NeZero N], 5 * Nat.log 2 D + 2 < L → L ≤ N →
          ManyBody.groundSpace (parentRingInteraction A L N).hamiltonian 0 = ℂ ∙ mpvState A N ∧
            mpvState A N ≠ 0 := by
  obtain ⟨p, hp, h⟩ := exists_mvPolynomial_groundSpace_eq_span (by omega)
    (exists_mvPolynomial_isNBlkInjective_log hd (NeZero.pos D))
  exact ⟨p, hp, fun A hA L N _ hL hLN ↦ h A hA L N (by omega) hLN⟩

end MPSTensor
