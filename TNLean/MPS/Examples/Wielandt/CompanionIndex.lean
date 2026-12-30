/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.Wielandt.CompanionObstruction
public import TNLean.MPS.Examples.Wielandt.CompanionSpanning
public import TNLean.MPS.Transfer.Primitivity.Spreading
import TNLean.MPS.Examples.Wielandt.CyclicIndex

/-!
# Simultaneous indices `q = i = D(D-1)+1`

The two-letter construction exceeds the full-rank index of the cyclic
example of arXiv:0909.5347, `main.tex`, lines 691–700, even for the
smaller vector-spreading index. This addresses the worst-case question of
quant-ph/0608197, `MPSarchive.tex`, lines 2094–2111.

Project result. The two displayed matrices need not be trace preserving.
`CompanionChannel` transfers the statement to a trace-preserving gauge.
-/

@[expose] public section

noncomputable section

open scoped Matrix BigOperators Fin.NatCast
open Matrix

namespace MPSTensor.CompanionWielandt

variable {D : ℕ} [NeZero D]

/-- Normality for every nontrivial dimension. -/
theorem isNormal (hD : 2 ≤ D) : Kraus.IsNormal (tensor D) :=
  ⟨_, Nat.succ_pos _, wordSpan_full_length hD⟩

/-- Matrix and vector spreading first hold together at `D(D-1)+1`. -/
theorem indices_eq (hD : 2 ≤ D) :
    qIndex (tensor D) = D * (D - 1) + 1 ∧ iIndex (tensor D) = D * (D - 1) + 1 :=
  indices_eq_succ_of_not_spreading (Nat.mul_pos (by omega) (by omega))
    (wordSpan_full_length hD) (exists_vectorSpreadSpan_ne_top hD)

/-- The original cyclic example is strictly below the new vector-spreading
index in every dimension at least two. -/
theorem cyclic_iIndex_lt_qIndex (hD : 2 ≤ D) :
    iIndex (CyclicWielandt.tensor D) < qIndex (tensor D) := by
  rw [CyclicWielandt.iIndex_eq hD, (indices_eq hD).1]
  exact Nat.lt_succ_self _

end MPSTensor.CompanionWielandt
