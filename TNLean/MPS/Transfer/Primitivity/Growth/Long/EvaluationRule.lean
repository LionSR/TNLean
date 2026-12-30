/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Transfer.Primitivity.Growth.Long.ProductFunctional

/-!
# Testing matrix word identities on an interval

The index increases from right to left. A power evaluates to a product,
a single insertion replaces one factor, and a double insertion replaces
both endpoints.
-/

@[expose] public section

noncomputable section

open Module LinearMap

namespace MPSTensor.WordGrowth.Long

variable {F : Type*} [Field F] {i j k m n : ℕ} {t x : ℕ → F}

/-- Product of the amplitudes at sites `i` through `i + n - 1`. -/
def segment (t : ℕ → F) (i n : ℕ) : F :=
  ∏ j ∈ Finset.range n, t (i + j)

/-- A nonzero product on an interval is equivalent to pointwise nonvanishing. -/
theorem segment_ne_zero : segment t i n ≠ 0 ↔ ∀ j, i ≤ j → j < i + n → t j ≠ 0 := by
  rw [segment, Finset.prod_ne_zero_iff]
  constructor
  · intro h j hj hj'
    simpa only [Nat.add_sub_of_le hj] using h (j - i) (Finset.mem_range.mpr (by omega))
  · intro h j hj
    exact h _ (by omega) (Nat.add_lt_add_left (Finset.mem_range.mp hj) _)

/-- Split a product at an interior point, displaying its factor separately. -/
theorem segment_split (hj : j ≤ m) :
    segment t i (m + 1) = segment t (i + j + 1) (m - j) * t (i + j) * segment t i j := by
  unfold segment
  conv_lhs => rw [show m + 1 = j + 1 + (m - j) by omega, Finset.prod_range_add,
    Finset.prod_range_succ]
  simp only [← Nat.add_assoc]
  ac_rfl

/-- One insertion at offset `j` in an interval of length `m + 1`. -/
def single (t x : ℕ → F) (i m j : ℕ) : F :=
  segment t (i + j + 1) (m - j) * x (i + j) * segment t i j

/-- Two insertions at distance `m > 0`. -/
def ends (t x : ℕ → F) (i m : ℕ) : F :=
  x (i + m) * segment t (i + 1) (m - 1) * x i

variable {E : Type*} [Ring E] [Algebra F E]
variable {S : Submodule F E} {B X Z : E} {a : ℕ} {f g : ℕ → E →ₗ[F] F}

namespace ProductRule

private theorem shift_mem (hb : B ∈ S) (hz : Z ∈ S ^ (a + i + 1)) (j : ℕ) :
    B ^ j * Z ∈ S ^ (a + (i + j) + 1) := by
  rw [show a + (i + j) + 1 = j + (a + i + 1) by omega, pow_add]
  exact Submodule.mul_mem_mul (S.pow_mem_pow hb j) hz

variable (h : ProductRule S a n f g)
include h

/-- The scalar assigned to a power is the product over its interval. -/
theorem power (hb : B ∈ S) (hz : Z ∈ S ^ (a + i + 1)) (hj : i + j ≤ n) :
    f (i + j) (B ^ j * Z) = segment (fun k ↦ g k B) i j * f i Z := by
  induction j with
  | zero => simp [segment]
  | succ j ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc, h.step _ (by omega) _ hb _ (shift_mem hb hz j),
      ih (by omega)]
    simp only [segment, Finset.prod_range_succ]
    ac_rfl

/-- If a power vanishes, one of its letter amplitudes has to vanish. -/
theorem obstruction (hb : B ∈ S) (hj : i + j ≤ n) (hv : B ^ j = 0) :
    segment (fun k ↦ g k B) i j = 0 := by
  obtain ⟨Z, hz, hn⟩ := h.live i (by omega)
  have he := h.power hb hz hj
  rw [hv, zero_mul, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right hn

/-- Evaluation with one insertion. -/
theorem insert_one (hb : B ∈ S) (hx : X ∈ S) (hz : Z ∈ S ^ (a + i + 1)) (hj : j ≤ m)
    (hm : i + m < n) :
    f (i + m + 1) ((B ^ (m - j) * X * B ^ j) * Z) =
      single (fun k ↦ g k B) (fun k ↦ g k X) i m j * f i Z := by
  have hZ : X * (B ^ j * Z) ∈ S ^ (a + (i + j + 1) + 1) := by
    rw [← Nat.add_assoc a, pow_succ']
    exact Submodule.mul_mem_mul hx (shift_mem hb hz j)
  rw [mul_assoc _ (B ^ j), mul_assoc, show i + m + 1 = i + j + 1 + (m - j) by omega,
    h.power hb hZ (by omega), h.step _ (by omega) _ hx _ (shift_mem hb hz j),
    h.power hb hz (by omega)]
  simp only [single, mul_assoc]

/-- Evaluation with insertions at both endpoints. -/
theorem insert_two (hb : B ∈ S) (hx : X ∈ S) (hz : Z ∈ S ^ (a + i + 1)) (hp : 0 < m)
    (hm : i + m < n) :
    f (i + m + 1) ((X * B ^ (m - 1) * X) * Z) =
      ends (fun k ↦ g k B) (fun k ↦ g k X) i m * f i Z := by
  have hZ : X * Z ∈ S ^ (a + (i + 1) + 1) := by
    rw [← Nat.add_assoc a, pow_succ']
    exact Submodule.mul_mem_mul hx hz
  have hs := shift_mem hb hZ (m - 1)
  have he := h.power hb hZ (j := m - 1) (by omega)
  rw [show i + 1 + (m - 1) = i + m by omega] at hs he
  rw [mul_assoc _ X, mul_assoc, h.step _ hm _ hx _ hs, he, h.step _ (by omega) _ hx _ hz]
  simp only [ends, mul_assoc]

end ProductRule

end MPSTensor.WordGrowth.Long
