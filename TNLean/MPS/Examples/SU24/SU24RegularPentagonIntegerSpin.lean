/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.SU24.SU24RegularLSymbols

/-!
# The pentagon equation of the `F`-symbols of `su(2)₄`: integer last label

The finite check for the spins `0, 1, 2` in the last place; the half-integer spins are checked
in `SU24RegularPentagon`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, `coupledpent` (lines 554–562).
-/

public section

open MPOTensor MPSTensor

namespace MPSTensor.MPOSymmetry

/-- The table satisfies the equation when the last label has integer spin. -/
theorem su24RegInt_pentagon_of_integerSpin :
    ∀ (a : Fin 3) (z : Fin 5), su24RegPentagonRow (![0, 2, 4] a) z := by
  decide +kernel

end MPSTensor.MPOSymmetry
