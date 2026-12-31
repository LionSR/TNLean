/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Data.Fintype.Basic

/-!
# Intervals of consecutive indices
-/

@[expose] public section

namespace Fin

/-- The indices `a, …, a + w - 1` of `Fin N`, as a finite set. -/
def window (N a w : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun k : Fin N => a ≤ k.val ∧ k.val < a + w

@[simp] theorem mem_window {N a w : ℕ} (i : Fin N) :
    i ∈ window N a w ↔ a ≤ i.val ∧ i.val < a + w := by
  simp [window]

end Fin
