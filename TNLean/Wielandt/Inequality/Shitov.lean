/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
import QICLean.Channel.QuantumWielandt
import TNLean.Wielandt.Shitov

/-!
# The quadratic bound for Kraus word spans

Shitov's matrix-algebra bound implies that a normal family of Kraus
matrices of size `D` has full word span at every length at least
`D² + 2D - 3`.
-/

open scoped Matrix

namespace Kraus

variable {d D : ℕ}

/-- The word span is the corresponding power of the span of the letters. -/
theorem wordSpan_eq_span_range_pow (A : Fin d → Matrix (Fin D) (Fin D) ℂ) (n : ℕ) :
    wordSpan A n = Submodule.span ℂ (Set.range A) ^ n := by
  induction n with
  | zero =>
    rw [wordSpan_zero, pow_zero, Submodule.one_eq_span_one_set]
    rfl
  | succ n ih => rw [wordSpan_succ, ih, wordSpan_one, pow_succ]

/-- Shitov's bound for fixed-length word spans of a complex matrix family. -/
theorem wordSpan_eq_top_of_shitov_bound (A : Fin d → Matrix (Fin D) (Fin D) ℂ)
    {N k : ℕ} (hN : 0 < N) (hfull : wordSpan A N = ⊤)
    (hk : D ^ 2 + 2 * D - 3 ≤ k) : wordSpan A k = ⊤ := by
  rw [wordSpan_eq_span_range_pow] at hfull ⊢
  exact Wielandt.matrixSubmodule_pow_eq_top_of_shitov_bound _ hN hfull
    (by simpa only [Fintype.card_fin] using hk)

/-- A normal matrix family of size `D` has Wielandt index at most
`D² + 2D - 3`. -/
theorem wielandtIndex_le_shitov (A : Fin d → Matrix (Fin D) (Fin D) ℂ)
    (hA : IsNormal A) : wielandtIndex A ≤ D ^ 2 + 2 * D - 3 := by
  obtain ⟨N, hN, hfull⟩ := hA
  exact wielandtIndex_minimal A fun _ hk => wordSpan_eq_top_of_shitov_bound A hN hfull hk

end Kraus
