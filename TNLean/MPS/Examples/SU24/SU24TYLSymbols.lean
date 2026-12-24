/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.SU24.SU24FSymbols

/-!
# The `L`-symbols of the four-block module `𝓜_TY` of `su(2)₄`

The strand of the Temperley–Lieb planar algebra with loop value `√3` acts on the paths of the
Dynkin diagram `D₄`, since `√3` is its Perron–Frobenius eigenvalue. The four vertices are the
blocks of `𝓜_TY`: the three outer vertices are `x, y, z` and the centre is `σ`. The multiplicity
space of the label `a` from `x` to `y` is the image of the Jones–Wenzl projection on `a` strands on
the paths of length `a` between `x` and `y`. Composing two such paths, and expanding the result in
the images of the trivalent vertices, gives the `L`-symbols.

The entries lie in `(1/6) ℤ[√3]`. The two finite identities behind the coupled pentagon equation
and behind invertibility are decided by evaluation, the former in `SU24TYPentagon`.

## Main results

* `MPSTensor.MPOSymmetry.su24TYInt_mul_inv`

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1 (lines 1906–1925).
-/

@[expose] public section

open MPOTensor MPSTensor
open scoped BigOperators

namespace MPSTensor.MPOSymmetry

/-- Six times the `L`-symbols of `𝓜_TY`, indexed by `a, b`, the initial and final blocks `x, y`,
the intermediate block `z` with multiplicity labels `i, j`, and the label `c` with multiplicity
label `k`. -/
def su24TYInt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ√3
  | 1, 2, 0, 3, 2, 0, 0, 3, 0 | 1, 2, 1, 3, 2, 0, 0, 3, 0 | 1, 2, 2, 3, 1, 0, 0, 3, 0
  | 1, 2, 3, 0, 3, 0, 0, 3, 0 | 1, 2, 3, 2, 3, 0, 1, 1, 0 | 1, 3, 0, 2, 3, 0, 0, 2, 0
  | 1, 3, 1, 2, 3, 0, 0, 2, 0 | 1, 3, 2, 1, 3, 0, 0, 2, 0 | 1, 4, 3, 1, 3, 0, 0, 3, 0
  | 2, 1, 0, 3, 3, 0, 0, 3, 0 | 2, 1, 3, 0, 2, 0, 0, 3, 0 | 2, 1, 3, 2, 1, 0, 0, 3, 0
  | 2, 2, 0, 0, 2, 0, 0, 4, 0 | 2, 2, 1, 1, 2, 0, 0, 4, 0 | 2, 2, 2, 2, 1, 0, 0, 4, 0
  | 2, 2, 3, 3, 3, 1, 0, 4, 0 | 2, 2, 3, 3, 3, 1, 1, 2, 1 | 2, 3, 0, 3, 3, 1, 0, 3, 0
  | 2, 3, 1, 3, 3, 1, 0, 3, 0 | 2, 3, 3, 1, 2, 0, 0, 1, 0 | 2, 3, 3, 2, 0, 0, 0, 1, 0
  | 2, 3, 3, 2, 0, 0, 0, 3, 0 | 2, 4, 0, 2, 0, 0, 0, 2, 0 | 2, 4, 1, 2, 1, 0, 0, 2, 0
  | 2, 4, 2, 1, 2, 0, 0, 2, 0 | 2, 4, 3, 3, 3, 1, 0, 2, 0 | 3, 1, 1, 2, 3, 0, 0, 2, 0
  | 3, 1, 2, 0, 3, 0, 0, 2, 0 | 3, 2, 1, 3, 2, 0, 0, 1, 0 | 3, 2, 2, 3, 0, 0, 0, 1, 0
  | 3, 2, 2, 3, 0, 0, 0, 3, 0 | 3, 2, 2, 3, 1, 0, 0, 1, 0 | 3, 3, 0, 2, 3, 0, 0, 2, 0
  | 3, 4, 3, 0, 3, 0, 0, 1, 0 | 4, 2, 1, 2, 2, 0, 0, 2, 0 | 4, 2, 2, 0, 0, 0, 0, 2, 0
  | 4, 2, 2, 1, 1, 0, 0, 2, 0 | 4, 2, 3, 3, 3, 0, 0, 2, 1 => -6
  | 0, 2, 3, 3, 3, 0, 0, 2, 1 | 0, 2, 3, 3, 3, 0, 1, 2, 0 | 1, 1, 3, 3, 2, 0, 0, 2, 0
  | 1, 2, 3, 2, 3, 0, 0, 1, 0 | 1, 2, 3, 2, 3, 0, 1, 3, 0 | 1, 3, 3, 3, 2, 0, 0, 2, 1
  | 2, 0, 3, 3, 3, 0, 0, 2, 1 | 2, 0, 3, 3, 3, 1, 0, 2, 0 | 2, 1, 2, 3, 3, 0, 0, 1, 0
  | 2, 1, 2, 3, 3, 1, 0, 3, 0 | 2, 2, 3, 3, 3, 0, 0, 2, 0 | 2, 2, 3, 3, 3, 0, 0, 4, 0
  | 2, 2, 3, 3, 3, 0, 1, 0, 0 | 2, 2, 3, 3, 3, 0, 1, 2, 1 | 2, 2, 3, 3, 3, 1, 0, 0, 0
  | 2, 2, 3, 3, 3, 1, 0, 2, 1 | 2, 2, 3, 3, 3, 1, 1, 2, 0 | 2, 2, 3, 3, 3, 1, 1, 4, 0
  | 2, 3, 2, 3, 3, 0, 0, 3, 0 | 2, 3, 2, 3, 3, 1, 0, 1, 0 | 2, 4, 3, 3, 3, 0, 0, 2, 0
  | 2, 4, 3, 3, 3, 1, 0, 2, 1 | 3, 1, 3, 3, 2, 0, 0, 2, 1 | 3, 2, 3, 2, 3, 0, 0, 3, 0
  | 3, 2, 3, 2, 3, 0, 1, 1, 0 | 3, 3, 3, 3, 2, 0, 0, 2, 0 | 4, 2, 3, 3, 3, 0, 0, 2, 0
  | 4, 2, 3, 3, 3, 0, 1, 2, 1 => 0
  | 1, 1, 0, 0, 3, 0, 0, 0, 0 | 1, 2, 2, 3, 0, 0, 0, 3, 0 | 1, 3, 1, 0, 3, 0, 0, 2, 0
  | 1, 4, 0, 3, 0, 0, 0, 3, 0 | 1, 4, 2, 3, 2, 0, 0, 3, 0 | 1, 4, 3, 0, 3, 0, 0, 3, 0
  | 2, 1, 2, 3, 3, 0, 0, 3, 0 | 2, 1, 3, 1, 0, 0, 0, 1, 0 | 2, 1, 3, 2, 0, 0, 0, 1, 0
  | 2, 1, 3, 2, 1, 0, 0, 1, 0 | 2, 2, 0, 2, 1, 0, 0, 2, 0 | 2, 2, 1, 0, 2, 0, 0, 2, 0
  | 2, 2, 2, 1, 0, 0, 0, 2, 0 | 2, 3, 2, 3, 3, 1, 0, 3, 0 | 2, 3, 3, 0, 1, 0, 0, 3, 0
  | 2, 3, 3, 2, 1, 0, 0, 3, 0 | 3, 1, 0, 1, 3, 0, 0, 2, 0 | 3, 1, 0, 2, 3, 0, 0, 2, 0
  | 3, 2, 3, 2, 3, 0, 0, 1, 0 | 3, 3, 1, 1, 3, 0, 0, 0, 0 | 3, 4, 1, 3, 1, 0, 0, 1, 0
  | 3, 4, 3, 1, 3, 0, 0, 1, 0 | 4, 1, 3, 0, 0, 0, 0, 3, 0 | 4, 3, 3, 1, 1, 0, 0, 1, 0
  | 4, 3, 3, 2, 2, 0, 0, 1, 0 | 4, 4, 0, 0, 0, 0, 0, 0, 0 | 4, 4, 1, 1, 1, 0, 0, 0, 0
  | 4, 4, 2, 2, 2, 0, 0, 0, 0 => 12
  | 1, 1, 3, 3, 0, 0, 0, 2, 1 | 1, 1, 3, 3, 1, 0, 0, 0, 0 | 1, 1, 3, 3, 2, 0, 0, 0, 0
  | 1, 3, 3, 3, 0, 0, 0, 4, 0 | 1, 3, 3, 3, 1, 0, 0, 2, 0 | 1, 3, 3, 3, 2, 0, 0, 4, 0
  | 3, 1, 3, 3, 1, 0, 0, 2, 0 | 3, 1, 3, 3, 1, 0, 0, 4, 0 | 3, 1, 3, 3, 2, 0, 0, 2, 0
  | 3, 3, 3, 3, 0, 0, 0, 0, 0 | 3, 3, 3, 3, 2, 0, 0, 0, 0 | 3, 3, 3, 3, 2, 0, 0, 2, 1 => ⟨0, 2⟩
  | 1, 1, 1, 2, 3, 0, 0, 2, 0 | 1, 2, 0, 3, 1, 0, 0, 1, 0 | 1, 2, 0, 3, 2, 0, 0, 1, 0
  | 1, 2, 2, 3, 1, 0, 0, 1, 0 | 1, 2, 3, 0, 3, 0, 1, 1, 0 | 1, 2, 3, 1, 3, 0, 0, 3, 0
  | 1, 2, 3, 1, 3, 0, 1, 1, 0 | 1, 3, 2, 2, 3, 0, 0, 4, 0 | 2, 1, 1, 3, 3, 0, 0, 3, 0
  | 3, 2, 0, 3, 2, 0, 0, 1, 0 | 3, 2, 1, 3, 0, 0, 0, 3, 0 | 3, 2, 1, 3, 2, 0, 0, 3, 0 => 3
  | 2, 1, 2, 3, 3, 1, 0, 1, 0 | 2, 3, 3, 0, 2, 0, 0, 3, 0 | 2, 3, 3, 2, 1, 0, 0, 1, 0
  | 3, 1, 2, 1, 3, 0, 0, 2, 0 | 3, 4, 3, 2, 3, 0, 0, 1, 0 | 4, 1, 0, 3, 3, 0, 0, 3, 0
  | 4, 1, 2, 3, 3, 0, 0, 3, 0 | 4, 3, 1, 3, 3, 0, 0, 1, 0 | 4, 4, 3, 3, 3, 0, 0, 0, 0 => -12
  | 1, 1, 3, 3, 1, 0, 0, 2, 0 | 2, 1, 3, 1, 2, 0, 0, 3, 0 | 2, 3, 0, 3, 3, 0, 0, 1, 0
  | 3, 2, 0, 3, 2, 0, 0, 3, 0 | 3, 2, 3, 0, 3, 0, 0, 1, 0 | 3, 2, 3, 0, 3, 0, 1, 3, 0
  | 3, 2, 3, 1, 3, 0, 1, 3, 0 | 3, 3, 2, 0, 3, 0, 0, 2, 0 | 3, 3, 3, 3, 0, 0, 0, 2, 0 => -3
  | 1, 1, 3, 3, 2, 0, 0, 2, 1 | 1, 3, 3, 3, 0, 0, 0, 2, 0 | 1, 3, 3, 3, 1, 0, 0, 4, 0
  | 3, 1, 3, 3, 0, 0, 0, 2, 0 | 3, 1, 3, 3, 0, 0, 0, 4, 0 | 3, 3, 3, 3, 1, 0, 0, 2, 1 => ⟨0, -2⟩
  | 1, 2, 3, 0, 3, 0, 0, 1, 0 | 1, 2, 3, 1, 3, 0, 1, 3, 0 | 2, 1, 1, 3, 3, 1, 0, 3, 0
  | 2, 3, 0, 3, 3, 1, 0, 1, 0 | 3, 2, 3, 0, 3, 0, 1, 1, 0 | 3, 2, 3, 1, 3, 0, 0, 3, 0 => ⟨0, 3⟩
  | 1, 2, 3, 0, 3, 0, 1, 3, 0 | 2, 1, 0, 3, 3, 0, 0, 1, 0 | 2, 1, 0, 3, 3, 1, 0, 3, 0
  | 2, 3, 1, 3, 3, 0, 0, 3, 0 | 2, 3, 1, 3, 3, 1, 0, 1, 0 | 3, 2, 3, 1, 3, 0, 1, 1, 0 => ⟨0, 6⟩
  | 1, 1, 3, 3, 0, 0, 0, 0, 0 | 1, 3, 3, 3, 2, 0, 0, 2, 0 | 3, 3, 3, 3, 1, 0, 0, 0, 0 => ⟨0, 4⟩
  | 2, 1, 1, 3, 3, 0, 0, 1, 0 | 2, 3, 0, 3, 3, 0, 0, 3, 0 => ⟨0, -6⟩
  | 1, 2, 3, 1, 3, 0, 0, 1, 0 | 3, 2, 3, 0, 3, 0, 0, 3, 0 => ⟨0, -3⟩
  | 3, 1, 3, 3, 2, 0, 0, 4, 0 | 3, 3, 3, 3, 0, 0, 0, 2, 1 => ⟨0, -1⟩
  | 1, 1, 3, 3, 1, 0, 0, 2, 1 => ⟨0, 1⟩
  | _, _, _, _, _, _, _, _, _ => 6

/-- The exponent of the weight of the chosen vector `i` in the multiplicity space of `𝓜_TY` for
`a : x → y`. -/
def su24TYNorm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 1, 3, 0, 0 | 2, 1, 0, 0 | 2, 1, 2, 0 | 2, 2, 0, 0 | 3, 1, 3, 0 | 3, 3, 0, 0 | 3, 3, 1, 0
  | 3, 3, 2, 0 | 4, 0, 0, 0 | 4, 1, 1, 0 | 4, 2, 2, 0 | 4, 3, 3, 0 => 0
  | 2, 3, 3, 0 | 2, 3, 3, 1 => 1
  | _, _, _, _ => 2

/-- The inverse table: the transpose of `su24TYInt`, weighted by the chosen vectors and vertices. -/
def su24TYInvInt (a b x y z i j c k : ℕ) : ℤ√3 :=
  su24TYInt a b x y z i j c k * 2 ^ (su24TYNorm a z y i + su24TYNorm b x z j +
    (3 - su24TYNorm c x y k) + (3 - su24FusionNorm a b c))

/-- The weighted transpose inverts the table, up to the factor `2304 = 36 · 64`. -/
theorem su24TYInt_mul_inv : ∀ (a b : Fin 5) (x y z : Fin 4) (i : Fin (su24TY a z y))
    (j : Fin (su24TY b x z)) (z' : Fin 4) (i' : Fin (su24TY a z' y)) (j' : Fin (su24TY b x z')),
    (∑ c : Fin 5, ∑ k : Fin (su24TY c x y), ∑ _ : Fin (su24Fusion a b c),
      su24TYInt a b x y z i j c k * su24TYInvInt a b x y z' i' j' c k) =
      if z = z' ∧ i.val = i'.val ∧ j.val = j'.val then 2304 else 0 := by
  decide +kernel

/-- One coupled pentagon equation for the integer tables. -/
abbrev su24TYPentagonAt (a b c e f : Fin 5) (x y z w : Fin 4) (i j k l' : ℕ) : Prop :=
  (∑ v : Fin 5, ∑ n : Fin (su24TY v w y), ∑ _ : Fin (su24Fusion a b v),
      ∑ _ : Fin (su24Fusion v c e), su24TYInt a b w y z i j v n * su24TYInt v c x y w n k e l' *
        su24FInt a b c e v f) =
    12 * ∑ l : Fin (su24TY f x z), su24TYInt b c x z w j k f l * su24TYInt a f x y z i l e l'

/-- The coupled pentagon equations for the integer tables with fixed last label `a` and
intermediate block `z`. -/
def su24TYPentagonRow (a : Fin 5) (z : Fin 4) : Prop :=
  ∀ (y : Fin 4) (i : Fin (su24TY a z y)) (b : Fin 5) (w : Fin 4) (j : Fin (su24TY b w z))
    (c : Fin 5) (x : Fin 4) (k : Fin (su24TY c x w)) (e : Fin 5) (l' : Fin (su24TY e x y))
    (f : Fin 5) (_ : Fin (su24Fusion b c f)) (_ : Fin (su24Fusion a f e)),
    su24TYPentagonAt a b c e f x y z w i j k l'

instance (a : Fin 5) (z : Fin 4) : Decidable (su24TYPentagonRow a z) := by
  unfold su24TYPentagonRow; infer_instance

end MPSTensor.MPOSymmetry
