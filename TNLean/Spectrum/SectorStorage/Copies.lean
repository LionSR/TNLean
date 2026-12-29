/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Spectrum.SectorStorage.Prices

/-!
# The cost of storing several copies

The exponent and prices of a spectral point yield a finite lower bound
on the extra multiplicity and cost allowance needed for an exact encoding.
It applies to a joint encoding of all copies, without any restriction on
how the different copies are used.
-/

@[expose] public section

noncomputable section
namespace SectorStorage

variable {J ι κ : Type*} [Fintype ι] [Fintype κ]
    {w : ℕ+ → (J → ℝ) → ℝ}

/-- The dimension of a word in the given sectors. -/
def multiplicity (D : ι → ℕ+) {n : ℕ} (u : Fin n → ι) := ∏ j, D (u j)

/-- Costs add along the word. -/
def cost (a : ι → J → ℝ) {n : ℕ} (u : Fin n → ι) := ∑ j, a (u j)

omit [Fintype ι] in
private theorem IsSpectral.prod (h : IsSpectral w) (D : ι → ℕ+) (a : ι → J → ℝ)
    {n : ℕ} (u : Fin n → ι) (s : Finset (Fin n)) :
    w (∏ j ∈ s, D (u j)) (∑ j ∈ s, a (u j)) = ∏ j ∈ s, w (D (u j)) (a (u j)) := by
  induction s using Finset.induction_on with
  | empty => simpa using h.unit
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, h.mul,
      Finset.prod_insert hj, ih]

/-- Every spectral point takes the corresponding power on independent copies. -/
theorem IsSpectral.value_pow (h : IsSpectral w) (D : ι → ℕ+) (a : ι → J → ℝ) (n : ℕ) :
    value w (multiplicity D (n := n)) (cost a) = value w D a ^ n := by
  unfold value multiplicity cost
  simp_rw [h.prod]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n ↦ ι) (fun _ i ↦ w (D i) (a i))]
  simp

/-- An invisible multiplicity factor and a fixed cost offset apply once to the whole word. -/
theorem IsSpectral.value_supplement (h : IsSpectral w) (D : ι → ℕ+) (a : ι → J → ℝ)
    (n : ℕ) (r : ℕ+) (s : J → ℝ) :
    value w (fun u : Fin n → ι ↦ r * multiplicity D u) (fun u ↦ s + cost a u) =
      w r s * value w D a ^ n := by
  rw [← h.value_pow]
  simp only [value, h.mul, Finset.mul_sum]

variable [Fintype J] {α : ℝ} {β : J → ℝ}

theorem weight_pos (α : ℝ) (β : J → ℝ) (d : ℕ+) (x : J → ℝ) :
    0 < weight α β d x :=
  mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast d.pos) _) (Real.exp_pos _)

theorem value_pos [Nonempty ι] (α : ℝ) (β : J → ℝ) (D : ι → ℕ+) (a : ι → J → ℝ) :
    0 < value (weight α β) D a :=
  Finset.sum_pos (fun _ _ ↦ weight_pos _ _ _ _) Finset.univ_nonempty

/-- A joint encoding with a supplemental multiplicity `r` in each output
word and cost allowance `t` may use arbitrary mixing within those words. -/
def CanStore [DecidableEq κ] (D : ι → ℕ+) (E : κ → ℕ+) (a : ι → J → ℝ) (b : κ → J → ℝ)
    (n : ℕ) (r : ℕ+) (t : J → ℝ) : Prop :=
  Nonempty (Encoding (fun u : Fin n → ι ↦ ↑(r * multiplicity D u))
    (fun v : Fin n → κ ↦ ↑(multiplicity E v)) (fun v u ↦ cost a u ≤ cost b v + t))

variable {D : ι → ℕ+} {E : κ → ℕ+} {a : ι → J → ℝ} {b : κ → J → ℝ}
    [DecidableEq κ] {n : ℕ} {r : ℕ+} {t : J → ℝ}

/-- The finite inequality also covers empty label sets and zero copies. -/
theorem CanStore.pow_le (h : CanStore D E a b n r t) (hα : 1 ≤ α) (hβ : 0 ≤ β) :
    value (weight α β) E b ^ n ≤
      weight α β r (-t) * value (weight α β) D a ^ n := by
  have hw := isSpectral_weight hα hβ
  rw [← hw.value_pow E b, ← hw.value_supplement D a]
  apply value_le_of_encoding hα hβ
  simpa only [CanStore, neg_add_eq_sub, sub_le_iff_le_add] using h

/-- A positive difference of log partition sums forces a cost linear in
the number of copies, for every exact encoding and every number of copies. -/
theorem CanStore.log_bound [Nonempty ι] [Nonempty κ] (h : CanStore D E a b n r t)
    (hα : 1 ≤ α) (hβ : 0 ≤ β) :
    n * (Real.log (value (weight α β) E b) - Real.log (value (weight α β) D a)) ≤
      α * Real.log (r : ℕ) + ∑ j, β j * t j := by
  have hr : 0 < ((r : ℕ) : ℝ) := by exact_mod_cast r.pos
  have he := Real.log_le_log (pow_pos (value_pos α β E b) n) (h.pow_le hα hβ)
  rw [Real.log_pow, Real.log_mul (weight_pos _ _ _ _).ne'
    (pow_pos (value_pos _ _ _ _) _).ne', Real.log_pow, weight,
    Real.log_mul (Real.rpow_pos_of_pos hr _).ne' (Real.exp_pos _).ne',
    Real.log_rpow hr, Real.log_exp] at he
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_neg] at he
  rw [mul_sub]
  exact sub_le_iff_le_add.mpr he

/-- If both allowances per copy can be made arbitrarily small, every
partition sum is ordered. The number of copies may depend on the allowance. -/
theorem value_le_of_small_allowances [Nonempty ι] [Nonempty κ]
    (h : ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (s : ℕ+), 0 < m ∧ Real.log (s : ℕ) ≤ m * ε ∧
      CanStore D E a b m s (fun _ ↦ m * ε))
    (hα : 1 ≤ α) (hβ : 0 ≤ β) :
    value (weight α β) E b ≤ value (weight α β) D a := by
  by_contra! hlt
  let L := Real.log (value (weight α β) E b) - Real.log (value (weight α β) D a)
  have hl : 0 < L := sub_pos.mpr (Real.log_lt_log (value_pos _ _ _ _) hlt)
  let C := α + ∑ j, β j
  have ha : 0 < α := zero_lt_one.trans_le hα
  have hc : 0 < C := add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun j _ ↦ hβ j)
  let ε := L / 2 / C
  have he : 0 < ε := div_pos (half_pos hl) hc
  obtain ⟨m, s, hm, hs, henc⟩ := h ε he
  have hle : (m : ℝ) * L ≤ m * (L / 2) := calc
    _ ≤ α * Real.log (s : ℕ) + ∑ j, β j * (m * ε) := henc.log_bound hα hβ
    _ ≤ α * (m * ε) + ∑ j, β j * (m * ε) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hs ha.le) _
    _ = m * (ε * C) := by rw [← Finset.sum_mul]; unfold C; ring
    _ = _ := by rw [div_mul_cancel₀ _ hc.ne']
  exact (not_le.mpr (mul_lt_mul_of_pos_left (half_lt_self hl) (by exact_mod_cast hm))) hle

end SectorStorage
