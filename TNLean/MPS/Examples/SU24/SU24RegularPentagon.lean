/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.SU24.SU24RegularLSymbols
import TNLean.MPS.Examples.SU24.SU24RegularPentagonIntegerSpin

/-!
# The pentagon equation of the `F`-symbols of `su(2)₄`

## Main results

* `MPSTensor.MPOSymmetry.su24RegInt_pentagon`

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, `coupledpent` (lines 554–562).
-/

public section

open MPOTensor MPSTensor

namespace MPSTensor.MPOSymmetry

/-- The table satisfies the equation when the last label has half-integer spin. -/
theorem su24RegInt_pentagon_of_halfIntegerSpin :
    ∀ (a : Fin 2) (z : Fin 5), su24RegPentagonRow (![1, 3] a) z := by
  decide +kernel

/-- The inverse `F`-symbols satisfy the coupled pentagon equation on the regular module
(arXiv:2203.12563, `coupledpent`, lines 554–562). -/
theorem su24RegInt_pentagon (a : Fin 5) (z : Fin 5) : su24RegPentagonRow a z := by
  fin_cases a
  · exact su24RegInt_pentagon_of_integerSpin 0 z
  · exact su24RegInt_pentagon_of_halfIntegerSpin 0 z
  · exact su24RegInt_pentagon_of_integerSpin 1 z
  · exact su24RegInt_pentagon_of_halfIntegerSpin 1 z
  · exact su24RegInt_pentagon_of_integerSpin 2 z

end MPSTensor.MPOSymmetry
