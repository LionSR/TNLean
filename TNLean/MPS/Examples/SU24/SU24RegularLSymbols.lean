/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Examples.SU24.SU24FSymbols

/-!
# The `L`-symbols of the regular module of `su(2)₄`

On the regular module the coupled pentagon equation is the pentagon equation of the `F`-symbols,
and it is solved by their inverses.

## Main results

* `MPSTensor.MPOSymmetry.su24RegInt_mul_inv`

Source: Garre-Rubio–Lootens–Molnár, `arXiv:2203.12563v3`, §6.1 (lines 1906–1910).
-/

@[expose] public section

open MPOTensor MPSTensor
open scoped BigOperators

namespace MPSTensor.MPOSymmetry

/-- `768` times the `L`-symbols of the regular module: the inverses of the `F`-symbols. -/
def su24RegInt (a b x y z i j c k : ℕ) : ℤ√3 :=
  if i = 0 ∧ j = 0 ∧ k = 0 then
    su24FInt a b x y c z * 2 ^ (su24FusionNorm a b c + su24FusionNorm c x y +
      (3 - su24FusionNorm b x z) + (3 - su24FusionNorm a z y))
  else 0

/-- The table inverts the `F`-symbols, up to the factor `9216 = 12 · 768`. -/
theorem su24RegInt_mul_inv : ∀ (a b x y z : Fin 5) (i : Fin (su24Fusion a z y))
    (j : Fin (su24Fusion b x z)) (z' : Fin 5) (i' : Fin (su24Fusion a z' y))
    (j' : Fin (su24Fusion b x z')),
    (∑ c : Fin 5, ∑ k : Fin (su24Fusion c x y), ∑ _ : Fin (su24Fusion a b c),
      su24RegInt a b x y z i j c k * su24FInt a b x y c z') =
      if z = z' ∧ i.val = i'.val ∧ j.val = j'.val then 9216 else 0 := by
  decide +kernel

/-- One coupled pentagon equation on the regular module. -/
abbrev su24RegPentagonAt (a b c e f x y z w : Fin 5) (i j k l' : ℕ) : Prop :=
  (∑ v : Fin 5, ∑ n : Fin (su24Fusion v w y), ∑ _ : Fin (su24Fusion a b v),
      ∑ _ : Fin (su24Fusion v c e), su24RegInt a b w y z i j v n * su24RegInt v c x y w n k e l' *
        su24FInt a b c e v f) =
    12 * ∑ l : Fin (su24Fusion f x z), su24RegInt b c x z w j k f l * su24RegInt a f x y z i l e l'

/-- The coupled pentagon equations on the regular module with fixed `a` and `z`. -/
def su24RegPentagonRow (a z : Fin 5) : Prop :=
  ∀ (y : Fin 5) (i : Fin (su24Fusion a z y)) (b w : Fin 5) (j : Fin (su24Fusion b w z))
    (c x : Fin 5) (k : Fin (su24Fusion c x w)) (e : Fin 5) (l' : Fin (su24Fusion e x y))
    (f : Fin 5) (_ : Fin (su24Fusion b c f)) (_ : Fin (su24Fusion a f e)),
    su24RegPentagonAt a b c e f x y z w i j k l'

instance (a z : Fin 5) : Decidable (su24RegPentagonRow a z) := by
  unfold su24RegPentagonRow; infer_instance

end MPSTensor.MPOSymmetry
