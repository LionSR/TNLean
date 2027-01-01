/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.PEPS.Approximation.Periodic.Grid
public import TNLean.PEPS.Approximation.Periodic.ClockLaw
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weight of a periodic tiling

Two independent words are weighted locally by charging extra
lines. The product is the amplitude before normalization. Since
there are two directions, the norm is the one-dimensional partition
sum, provided distinct records are orthogonal.
-/

@[expose] public section

namespace TNLean.PEPS.Approximation.Periodic

namespace Grid

variable {b n : ℕ}

noncomputable def charge (i : Fin (b + 1)) : ℝ :=
  if i = Fin.last b then Clock.penalty b else 1

noncomputable def factor (p : Phase b) : ℝ := charge p.1 * charge p.2

variable [NeZero n]

noncomputable def amplitude (g : Grid b n) : ℝ := g.1.weight * g.2.weight

noncomputable def mass (g : Grid b n) : ℝ := g.1.mass * g.2.mass

private theorem line (c : Clock b n) :
    (∏ x, charge (c.phase x) ^ n) = c.weight := by
  simp only [charge, ite_pow, one_pow, ← Finset.prod_filter, Finset.prod_const,
    Clock.weight, Clock.extra, Fintype.card_subtype, ← pow_mul]

theorem prod_factor (g : Grid b n) :
    ∏ v, factor (g.read v) = g.amplitude := by
  unfold factor read amplitude
  rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type,
    Finset.prod_comm (s := (Finset.univ : Finset (ZMod n))) (t := Finset.univ)
      (f := fun _ y ↦ charge (g.2.phase y))]
  simp only [Finset.prod_const, Finset.card_univ, ZMod.card, line]

theorem mass_eq (g : Grid b n) : g.mass = (g.amplitude / Clock.total b n) ^ 2 := by
  rw [mass, Clock.mass, Clock.mass, amplitude, div_pow, mul_pow, sq (Clock.total b n),
    div_mul_div_comm]

theorem sum_mass (hb : 0 < b) (hn : b * b ≤ n) :
    ∑ g : Grid b n, g.mass = 1 := by
  rw [Fintype.sum_prod_type]
  simp [mass, ← Finset.mul_sum, Clock.sum_mass hb hn]

end Grid

end TNLean.PEPS.Approximation.Periodic
