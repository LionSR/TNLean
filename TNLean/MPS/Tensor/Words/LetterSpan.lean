/-
Copyright (c) 2026 Sirui Lu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sirui Lu
-/
module

public import QICLean.Kraus.Injectivity
import QICLean.Algebra.Matrix.MatrixSingleSpan

/-!
# Injectivity read off the letters of a tensor

A tensor is injective when its letters span the matrix algebra. In the simplest cases this is
visible letter by letter: every matrix unit is a nonzero multiple of one letter, or the bond
dimension is one and some letter is nonzero.

## Main results

* `MPSTensor.isInjective_of_letter_eq_smul_single`: a tensor is injective when every matrix unit
  is, up to a nonzero scalar, one of its letters.
* `MPSTensor.isNormal_of_bondOne`: a tensor of bond dimension one with a nonzero letter is normal.
-/

public section

namespace MPSTensor

variable {α : Type*}

/-- A tensor is injective when every matrix unit is, up to a nonzero scalar, one of its
letters. -/
theorem isInjective_of_letter_eq_smul_single {n : Type*} [Finite n] [DecidableEq n]
    {A : α → Matrix n n ℂ}
    (h : ∀ x y, ∃ a, ∃ c : ℂ, c ≠ 0 ∧ A a = c • Matrix.single x y 1) : Kraus.IsInjective A := by
  refine Submodule.eq_top_of_forall_single_mem _ fun x y ↦ ?_
  obtain ⟨a, c, hc, ha⟩ := h x y
  exact (Submodule.smul_mem_iff _ hc).mp (ha ▸ Submodule.subset_span ⟨a, rfl⟩)

/-- A tensor of bond dimension one with a nonzero letter is normal: that letter already spans
the one-by-one matrices. -/
theorem isNormal_of_bondOne {A : α → Matrix (Fin 1) (Fin 1) ℂ} (a : α) (ha : A a 0 0 ≠ 0) :
    Kraus.IsNormal A := by
  refine (isInjective_of_letter_eq_smul_single fun x y ↦ ⟨a, A a 0 0, ha, ?_⟩).isNormal
  ext i j
  simp [Subsingleton.elim i 0, Subsingleton.elim j 0, Subsingleton.elim x 0,
    Subsingleton.elim y 0]

end MPSTensor

end
