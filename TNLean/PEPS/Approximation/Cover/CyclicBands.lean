/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Graph.Torus.TorusLatticeGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two strip families on every periodic lattice

Use twentieths of one spacing `n/m` as the unit of length. Integer
lifts let the strip about the zeroth endpoint cross the periodic seam.
We do not require the number of columns to be a multiple of `m`.
-/

@[expose] public section

namespace TNLean.PEPS.TorusCover

variable {n m h : ℕ} {o r : ℤ} {j k : ZMod m} {z : ZMod n}

/-- The distance to center `j + o/20` in units of the spacing `n/m`
is at most `r/20`, using the circular distance. -/
def InBand (z : ZMod n) (j : ZMod m) (o r : ℤ) : Prop :=
  ∃ x i : ℤ, (x : ZMod n) = z ∧ (i : ZMod m) = j ∧
    |20 * m * x - (20 * i + o) * n| ≤ r * n

theorem InBand.mono (hz : InBand z j o r) {s : ℤ} (hrs : r ≤ s) : InBand z j o s := by
  obtain ⟨x, i, hx, hi, h⟩ := hz
  exact ⟨x, i, hx, hi, h.trans (mul_le_mul_of_nonneg_right hrs (Int.natCast_nonneg _))⟩

section
variable [NeZero n]

/-- Strips in either family are disjoint even at radius `9/20`. -/
theorem InBand.unique (hj : InBand z j o 9) (hk : InBand z k o 9) : j = k := by
  obtain ⟨x, i, hx, rfl, hi⟩ := hj
  obtain ⟨y, l, hy, rfl, hl⟩ := hk
  have hxy : ((x - y : ℤ) : ZMod n) = 0 := by rw [Int.cast_sub, hx, hy, sub_self]
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hxy
  have he : 20 * m * x - (20 * i + o) * n - (20 * m * y - (20 * l + o) * n) =
      20 * ((m : ℤ) * b - i + l) * n := by
    linear_combination 20 * (m : ℤ) * hb
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hu : |20 * ((m : ℤ) * b - i + l) * n| ≤ 18 * n := by
    rw [← he]
    exact (abs_sub _ _).trans ((add_le_add hi hl).trans_eq (by ring))
  rw [abs_mul, abs_of_pos hn] at hu
  have ht := (mul_le_mul_iff_left₀ hn).mp hu
  rw [abs_le] at ht
  have hi : i - l = (m : ℤ) * b := by omega
  rw [← sub_eq_zero, ← Int.cast_sub, hi, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul]

/-- Every column falls inside an endpoint strip of radius `4/20` or a
center strip of radius `6/20`. -/
theorem covered_column (z : ZMod n) (m : ℕ) :
    (∃ j : ZMod m, InBand z j 0 4) ∨ ∃ j : ZMod m, InBand z j 10 6 := by
  let x : ℤ := z.val
  have hx : (x : ZMod n) = z := by simp [x]
  let X : ℤ := 20 * m * x
  let i : ℤ := X / (20 * n)
  let y : ℤ := X % (20 * n)
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have he : X = y + 20 * n * i := (Int.emod_add_mul_ediv X _).symm
  have h0 : 0 ≤ y := Int.emod_nonneg X (mul_pos (by decide : (0 : ℤ) < 20) hn).ne'
  have h1 : y < 20 * (n : ℤ) := Int.emod_lt_of_pos X (mul_pos (by decide : (0 : ℤ) < 20) hn)
  change 20 * (m : ℤ) * x = _ at he
  by_cases h : y ≤ 4 * n
  · left
    refine ⟨_, x, i, hx, rfl, ?_⟩
    rw [he, abs_le]
    constructor <;> linarith
  by_cases h' : 16 * (n : ℤ) ≤ y
  · left
    refine ⟨_, x, i + 1, hx, rfl, ?_⟩
    rw [he, abs_le]
    constructor <;> linarith
  right
  refine ⟨_, x, i, hx, rfl, ?_⟩
  rw [he, abs_le]
  constructor <;> linarith

end

variable [Fact (1 < n)] [Fact (1 < h)] {u v : TorusVertex n h}

private theorem step_lift (hadj : (torusGraph n h).Adj u v)
    {x : ℤ} (hx : (x : ZMod n) = u.1) :
    ∃ y : ℤ, (y : ZMod n) = v.1 ∧ |x - y| ≤ 1 := by
  rcases hadj with ⟨_, he | he⟩ | ⟨he, _⟩
  · exact ⟨x + 1, by simpa [hx] using he, by simp⟩
  · exact ⟨x - 1, by rw [Int.cast_sub, Int.cast_one, hx, ← he, add_sub_cancel_right],
      by simp⟩
  · exact ⟨x, hx.trans he, by simp⟩

private theorem walk_lift (p : (torusGraph n h).Walk u v)
    {x : ℤ} (hx : (x : ZMod n) = u.1) :
    ∃ y : ℤ, (y : ZMod n) = v.1 ∧ |x - y| ≤ p.length := by
  induction p generalizing x with
  | nil => exact ⟨x, hx, by simp⟩
  | cons ha p ih =>
    obtain ⟨z, hz, h₁⟩ := step_lift ha hx
    obtain ⟨y, hy, h₂⟩ := ih hz
    refine ⟨y, hy, ?_⟩
    rw [SimpleGraph.Walk.length_cons, Int.natCast_add, Int.natCast_one, add_comm]
    exact (abs_sub_le _ z _).trans (add_le_add h₁ h₂)

/-- Moving by at most one twentieth of a spacing enlarges the strip
by at most one twentieth. Distances are in the actual torus graph. -/
theorem InBand.move (hu : InBand u.1 j o r) {l : ℕ}
    (hd : (torusGraph n h).edist u v ≤ l) (hn : 20 * m * l ≤ n) :
    InBand v.1 j o (r + 1) := by
  obtain ⟨x, i, hx, hi, h₁⟩ := hu
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (hd.trans_lt (by simp)).ne
  have hlen : p.length ≤ l := Nat.cast_le.mp (hp.trans_le hd)
  obtain ⟨y, hy, h₂⟩ := walk_lift p hx
  refine ⟨y, i, hy, hi, ?_⟩
  have hxy : |20 * (m : ℤ) * y - 20 * m * x| ≤ n := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 20 * m), abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_
    exact_mod_cast (Nat.mul_le_mul_left (20 * m) hlen).trans hn
  exact (abs_sub_le _ (20 * m * x) _).trans ((add_le_add hxy h₁).trans_eq (by ring))

end TNLean.PEPS.TorusCover
