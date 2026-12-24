/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.SU24.SU24TYLSymbols
import TNLean.MPS.Examples.SU24.SU24TYPentagonIntegerSpin

/-!
# The coupled pentagon equation on `𝓜_TY`

## Main results

* `MPSTensor.MPOSymmetry.su24TYInt_pentagon`

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, `coupledpent` (lines 554–562).
-/

public section

open MPOTensor MPSTensor

namespace MPSTensor.MPOSymmetry

/-- The table satisfies the equation when the last label has half-integer spin. -/
theorem su24TYInt_pentagon_of_halfIntegerSpin :
    ∀ (a : Fin 2) (z : Fin 4), su24TYPentagonRow (![1, 3] a) z := by
  decide +kernel

/-- The table satisfies the coupled pentagon equation
(arXiv:2203.12563, `coupledpent`, lines 554–562). -/
theorem su24TYInt_pentagon (a : Fin 5) (z : Fin 4) : su24TYPentagonRow a z := by
  fin_cases a
  · exact su24TYInt_pentagon_of_integerSpin 0 z
  · exact su24TYInt_pentagon_of_halfIntegerSpin 0 z
  · exact su24TYInt_pentagon_of_integerSpin 1 z
  · exact su24TYInt_pentagon_of_halfIntegerSpin 1 z
  · exact su24TYInt_pentagon_of_integerSpin 2 z

end MPSTensor.MPOSymmetry
