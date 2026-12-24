/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import TNLean.MPS.Symmetry.MPOSymmetry.Fusion.RepS3SU24NIMRep

/-!
# The `F`-symbols of `su(2)₄`

The recoupling coefficients of the Temperley–Lieb planar algebra with loop value `√3`, whose
Jones–Wenzl projection on five strands has trace zero. The label `a` is the image of the
projection on `a` strands, that is, twice the spin. A trivalent vertex may be rescaled, and the
scales are chosen so that every coefficient lies in `(1/12) ℤ[√3]` and is `1` as soon as one of
`a, b, c` is trivial.

In these scales the `F`-symbols are not unitary: their inverses are their transposes after each
vertex `a × b → c` is given the weight `2 ^ su24FusionNorm a b c`.

The source uses the solution with positive Frobenius–Schur indicators, which it cites and does not
print. A positive loop value selects it: the entry of `F^{a,a,a}_a` at the trivial channels is
`1/√3`, `1/2`, `1/√3`, `1` for `a = 1, 2, 3, 4`.

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1 (lines 1890–1925).
-/

@[expose] public section

open MPOTensor MPSTensor
open scoped BigOperators

namespace MPSTensor.MPOSymmetry

/-! ### Tables over `ℤ[√3]` -/

/-- Twelve times the `F`-symbols of `su(2)₄`, indexed by `a, b, c, e, v, f` (twice the spins). -/
def su24FInt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ√3
  | 1, 1, 2, 2, 0, 1 | 1, 1, 2, 2, 2, 1 | 1, 2, 1, 2, 3, 3 | 1, 2, 2, 1, 3, 0
  | 1, 2, 3, 2, 3, 1 | 1, 2, 4, 1, 3, 2 | 1, 3, 1, 1, 2, 2 | 1, 3, 2, 2, 2, 3
  | 1, 3, 2, 4, 2, 3 | 1, 4, 2, 1, 3, 2 | 2, 1, 1, 0, 1, 2 | 2, 1, 1, 2, 1, 0
  | 2, 1, 1, 2, 1, 2 | 2, 1, 1, 2, 3, 0 | 2, 1, 2, 1, 3, 3 | 2, 1, 2, 3, 1, 3
  | 2, 1, 2, 3, 3, 1 | 2, 1, 3, 2, 3, 4 | 2, 2, 2, 2, 0, 0 | 2, 2, 2, 2, 0, 4
  | 2, 2, 2, 2, 2, 0 | 2, 2, 2, 2, 4, 0 | 2, 2, 2, 2, 4, 4 | 2, 2, 3, 3, 2, 1
  | 2, 2, 4, 0, 4, 2 | 2, 3, 1, 2, 1, 4 | 2, 3, 1, 2, 3, 2 | 2, 3, 2, 1, 1, 3
  | 2, 3, 2, 1, 3, 1 | 2, 3, 2, 3, 1, 1 | 2, 3, 3, 0, 3, 2 | 2, 3, 3, 2, 1, 0
  | 2, 3, 3, 2, 1, 2 | 2, 3, 3, 2, 3, 0 | 3, 1, 1, 1, 2, 2 | 3, 1, 2, 2, 2, 3
  | 3, 1, 2, 4, 2, 1 | 3, 2, 1, 2, 1, 3 | 3, 2, 2, 3, 1, 0 | 3, 2, 2, 3, 1, 2
  | 3, 2, 3, 2, 1, 1 | 3, 2, 4, 3, 1, 2 | 3, 3, 2, 2, 0, 3 | 3, 4, 2, 3, 1, 2
  | 4, 1, 1, 2, 3, 2 | 4, 3, 3, 2, 1, 2 | 4, 4, 2, 2, 0, 2 => 6
  | 1, 1, 2, 2, 2, 3 | 1, 2, 1, 2, 1, 1 | 1, 2, 2, 3, 1, 2 | 1, 4, 1, 4, 3, 3
  | 1, 4, 3, 2, 3, 1 | 2, 1, 4, 3, 1, 3 | 2, 2, 1, 3, 2, 1 | 2, 2, 2, 2, 4, 2
  | 2, 2, 2, 4, 2, 2 | 2, 2, 3, 1, 2, 1 | 2, 2, 3, 3, 2, 3 | 2, 2, 4, 2, 2, 2
  | 2, 3, 1, 2, 1, 2 | 2, 3, 4, 1, 3, 1 | 2, 4, 2, 2, 2, 2 | 3, 2, 2, 1, 1, 2
  | 3, 2, 2, 3, 3, 2 | 3, 2, 3, 2, 3, 3 | 3, 3, 1, 3, 2, 2 | 3, 3, 3, 1, 2, 2
  | 3, 4, 1, 2, 1, 3 | 3, 4, 3, 4, 1, 1 | 4, 1, 2, 3, 3, 1 | 4, 1, 4, 1, 3, 3
  | 4, 2, 2, 2, 2, 2 | 4, 3, 2, 1, 1, 3 | 4, 3, 4, 3, 1, 1 => -12
  | 1, 1, 1, 1, 0, 0 | 1, 1, 1, 1, 0, 2 | 1, 1, 1, 1, 2, 0 | 1, 1, 3, 3, 0, 4
  | 1, 1, 3, 3, 2, 2 | 1, 3, 1, 3, 2, 2 | 1, 3, 1, 3, 2, 4 | 1, 3, 3, 1, 2, 0
  | 1, 3, 3, 1, 4, 0 | 3, 1, 1, 3, 2, 0 | 3, 1, 1, 3, 4, 0 | 3, 1, 3, 1, 2, 2
  | 3, 1, 3, 1, 2, 4 | 3, 3, 1, 1, 0, 4 | 3, 3, 1, 1, 2, 2 | 3, 3, 3, 3, 0, 0
  | 3, 3, 3, 3, 0, 2 | 3, 3, 3, 3, 2, 0 => ⟨0, 4⟩
  | 1, 2, 2, 1, 3, 2 | 1, 3, 2, 2, 2, 1 | 1, 3, 3, 3, 2, 2 | 2, 1, 1, 2, 3, 2
  | 2, 1, 2, 1, 1, 1 | 2, 1, 3, 2, 1, 2 | 2, 2, 1, 1, 2, 3 | 2, 2, 2, 2, 2, 4
  | 2, 3, 2, 3, 3, 3 | 2, 3, 3, 2, 3, 2 | 3, 1, 2, 2, 2, 1 | 3, 1, 3, 3, 2, 2
  | 3, 3, 2, 2, 2, 3 => -6
  | 1, 1, 4, 2, 2, 3 | 1, 2, 1, 0, 1, 1 | 2, 2, 1, 1, 0, 1 | 2, 2, 3, 3, 0, 3
  | 2, 4, 1, 3, 2, 3 | 2, 4, 3, 1, 2, 1 | 2, 4, 4, 2, 2, 0 | 3, 2, 3, 0, 3, 3
  | 3, 3, 4, 2, 2, 1 | 4, 2, 1, 3, 2, 1 | 4, 2, 2, 0, 2, 4 | 4, 2, 3, 1, 2, 3 => 24
  | 1, 1, 3, 3, 2, 4 | 1, 3, 1, 3, 4, 4 | 1, 3, 3, 1, 4, 2 | 3, 1, 1, 3, 4, 2
  | 3, 1, 3, 1, 4, 4 | 3, 3, 1, 1, 2, 4 => ⟨0, -4⟩
  | 2, 3, 2, 3, 1, 3 | 2, 3, 2, 3, 3, 1 | 3, 2, 1, 2, 3, 3 | 3, 2, 3, 2, 1, 3 => ⟨0, -6⟩
  | 1, 2, 1, 2, 3, 1 | 1, 2, 3, 2, 1, 1 | 2, 1, 2, 1, 1, 3 | 2, 1, 2, 1, 3, 1 => ⟨0, 6⟩
  | 1, 1, 3, 3, 0, 2 | 1, 3, 1, 3, 4, 2 | 3, 1, 3, 1, 4, 2 | 3, 3, 1, 1, 0, 2 => ⟨0, 8⟩
  | 1, 2, 3, 2, 3, 3 | 2, 1, 2, 3, 3, 3 | 3, 2, 3, 2, 3, 1 => ⟨0, -12⟩
  | 1, 2, 1, 2, 1, 3 | 2, 3, 2, 1, 1, 1 | 3, 2, 1, 2, 1, 1 => ⟨0, 12⟩
  | 1, 2, 3, 4, 1, 3 | 3, 2, 1, 4, 3, 1 => -24
  | 1, 1, 1, 1, 2, 2 | 3, 3, 3, 3, 2, 2 => ⟨0, -2⟩
  | 1, 3, 3, 1, 2, 2 | 3, 1, 1, 3, 2, 2 => ⟨0, 2⟩
  | 2, 1, 3, 2, 1, 4 | 2, 3, 1, 2, 3, 4 => 3
  | 2, 3, 2, 1, 3, 3 => ⟨0, -3⟩
  | 2, 2, 2, 2, 2, 2 => 0
  | 2, 1, 2, 3, 1, 1 => ⟨0, 3⟩
  | _, _, _, _, _, _ => 12

/-- The exponent of the weight of the chosen vertex `a × b → c`. -/
def su24FusionNorm : ℕ → ℕ → ℕ → ℕ
  | 2, 4, 2 | 3, 3, 0 | 3, 3, 2 | 3, 4, 1 | 4, 2, 2 | 4, 3, 1 | 4, 4, 0 => 0
  | 1, 2, 1 | 2, 2, 0 | 2, 3, 1 | 3, 2, 1 | 3, 2, 3 => 1
  | 1, 2, 3 | 2, 1, 1 | 2, 1, 3 | 2, 2, 4 | 2, 3, 3 => 3
  | _, _, _ => 2

end MPSTensor.MPOSymmetry
