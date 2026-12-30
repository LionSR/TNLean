/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Quadratic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TNLean.MPS.Transfer.Primitivity.Growth.Long.Obstruction
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# The optimal exact-length spanning bound

If products of some fixed positive length span all endomorphisms, so do
those of any length at least `D(D−1)+1`. This statement concerns exact
powers, without padding by the identity. The companion family in
`Examples.Wielandt.CompanionIndex` attains the threshold even with two
complex letters.

Project result for arXiv:1903.09439, `FinalversionOP.tex`, Question 3,
lines 944–948, and hence also Question 2, lines 925–929.
-/

@[expose] public section

noncomputable section

open Module

namespace MPSTensor.WordGrowth

variable {F V : Type*} [Field F] [CharZero F] [IsAlgClosed F]
  [AddCommGroup V] [Module F V] [Module.Finite F V] {N k : ℕ}

/-- **Sharp quantum Wielandt bound.** In dimension `D ≥ 2`, exact
products of length `D(D−1)+1` or more suffice. -/
theorem full_companion {S : Submodule F (End F V)}
    (hd : 2 ≤ finrank F V) (hn : 0 < N) (he : S ^ N = ⊤)
    (hk : finrank F V * (finrank F V - 1) + 1 ≤ k) : S ^ k = ⊤ := by
  refine Wielandt.submodule_pow_eq_top_of_le (Nat.succ_pos _) ?_ hk
  by_contra h
  exact Long.no_failure (D := finrank F V) (S := S) (N := N) ⟨rfl, hd, hn, he, h⟩

/-- Matrix form of the sharp exact-length bound. -/
theorem matrix_full_companion {I : Type*} [Fintype I] [DecidableEq I]
    {S : Submodule F (Matrix I I F)} (hd : 2 ≤ Fintype.card I)
    (hn : 0 < N) (he : S ^ N = ⊤) (hk : Fintype.card I * (Fintype.card I - 1) + 1 ≤ k) :
    S ^ k = ⊤ := by
  rw [matrix_pow_eq_top_iff] at he ⊢
  exact full_companion (by simpa using hd) hn he (by simpa using hk)

end MPSTensor.WordGrowth
