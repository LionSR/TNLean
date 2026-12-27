/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.FilteredWires.Sectors

/-!
# Area bound for weakly filtered wire arrays

The finite inequality charges the operator Schmidt rank of the crossing
gates, the activities near the pins and the two input moments per crossing
wire. The normalization is the norm of the actual coherent output.
-/

@[expose] public section

noncomputable section

open Finset Matrix Real
open scoped Matrix ComplexOrder

namespace TNLean.MPS.AreaLaw.FilteredWires

variable {V W H m n : Type*} [Fintype W] [Fintype H] [Fintype m] [Fintype n]
  [DecidableEq H] [DecidableEq V] [Fintype V]
  {w : W → Wire V (EuclideanSpace ℂ H)} {e : m × n ≃ (W → H)}
  {K : Matrix (m × n) (m × n) ℂ} {a : V → ℂ}
  {N : V → Finset V} {B : Finset V}

namespace GateExpansion

/-- The normalized estimate on an individual physical sector. A zero
probability makes the corresponding filtered sector vanish. -/
theorem sector_le (p : GateExpansion w a e K) (ha : Weak N a)
    (h0 : p.SupportsLabels fun j ↦ (w j).free) {i : ∀ j, (w j).Labels}
    (hi : p.SupportsLabels i) (h : ArrayConditions w N B i) :
    ‖(filtered K (input e i)).toEuclid‖ ≤ (∏ j, √(Wire.price (i j))) *
      exp (4 * ∑ x ∈ B, ‖a x‖) * ‖(filtered K (regroup e fun j ↦ (w j).Ω)).toEuclid‖ := by
  have hh := norm_pinned_le h ha
  rw [p.partition_eq_norm_sq hi, p.ordinary_eq_norm_sq h0, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] at hh
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, mul_pow, ← prod_pow, ← exp_natCast_mul]
  simp only [sq_sqrt (Wire.price_nonneg _), Nat.cast_ofNat]
  rwa [show 2 * (4 * ∑ x ∈ B, ‖a x‖) = 8 * ∑ x ∈ B, ‖a x‖ by ring]

/-- The physical output is nonzero even without assuming invertibility of
the filter. Nonvanishing follows from the complex partition estimate. -/
theorem filtered_ne_zero (p : GateExpansion w a e K) (ha : Weak N a)
    (h0 : p.SupportsLabels fun j ↦ (w j).free) {i : ∀ j, (w j).Labels}
    (h : ArrayConditions w N B i) :
    filtered K (regroup e fun j ↦ (w j).Ω) ≠ 0 := by
  intro hn
  have hh := ordinary_ne_zero h ha
  rw [p.ordinary_eq_norm_sq h0, hn] at hh
  have he : (0 : Matrix m n ℂ).toEuclid = 0 := by ext; rfl
  simp [he] at hh

end GateExpansion

variable {I J : W → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]

omit [Fintype m] [Fintype n] [DecidableEq H] [DecidableEq V] [Fintype V] in
/-- Only marked columns need a bound on the two moments. -/
theorem Cut.prod_moment_le (d : Cut w e I J) {C : ℝ} (hC : 1 ≤ C)
    (hm : ∀ j, (w j).marked = true → d.moment j ≤ C ^ 2) :
    ∏ j, d.moment j ≤ exp (2 * (univ.filter fun j ↦ (w j).marked).card * log C) := by
  let S := univ.filter fun j ↦ (w j).marked
  have he : ∏ j, d.moment j = ∏ j ∈ S, d.moment j := by
    refine (prod_subset (subset_univ S) fun j _ hj ↦ d.moment_outside ?_).symm
    simpa [S] using hj
  rw [he]
  refine (prod_le_prod₀ (fun j _ ↦ d.moment_nonneg j)
    (fun j hj ↦ hm j (mem_filter.mp hj).2)).trans_eq ?_
  have hc : 0 < C := zero_lt_one.trans_le hC
  rw [prod_const, show 2 * (S.card : ℝ) * log C = (S.card : ℝ) * (2 * log C) by ring,
    exp_natCast_mul, two_mul, exp_add, exp_log hc, sq]

variable [DecidableEq m]

/-- Finite wire inequality. `r` bounds one half of the logarithmic operator
Schmidt rank of the filter. `C` bounds the input eighth moment at each pin.
The sums on the right involve only the contacts of marks and the marked
wires. Every product term of the physical Gram matrix is retained. -/
theorem renyiEntropy_le (p : GateExpansion w a e K) (d : Cut w e I J)
    (ha : Weak N a) (h0 : p.SupportsLabels fun j ↦ (w j).free)
    (hs : ∀ s, p.SupportsLabels (d.labels s))
    (hw : ∀ s, ArrayConditions w N B (d.labels s))
    {C r : ℝ} (hC : 1 ≤ C) (hm : ∀ j, (w j).marked = true → d.moment j ≤ C ^ 2)
    (hr : √(operatorSchmidtRank K : ℝ) ≤ exp r) :
    let A := normalized (filtered K (regroup e fun j ↦ (w j).Ω))
    renyiEntropy (A * Aᴴ) (posSemidef_self_mul_conjTranspose A).isHermitian (1 / 2) ≤
      2 * (r + (2 * (univ.filter fun j ↦ (w j).marked).card * log C +
        4 * ∑ x ∈ B, ‖a x‖)) := by
  classical
  let v := fun s ↦ input e (d.labels s)
  have he : ∑ s, v s = regroup e (fun j ↦ (w j).Ω) := d.sum_input
  have hne (j : W) : Nonempty (I j × J j) := by
    have hl := d.left_sum j
    have hu := d.right_sum j
    have hn : (w j).Ω ≠ 0 := norm_ne_zero_iff.mp (by rw [(w j).unit]; exact one_ne_zero)
    rcases isEmpty_or_nonempty (I j) with h | h
    · exact (hn (by simpa using hl.symm)).elim
    rcases isEmpty_or_nonempty (J j) with g | g
    · exact (hn (by simpa using hu.symm)).elim
    exact ⟨Classical.choice h, Classical.choice g⟩
  have hn := p.filtered_ne_zero ha h0 (hw fun j ↦ Classical.choice (hne j))
  rw [← he] at hn ⊢
  refine renyiEntropy_le_of_sectors K v d.rank_input hn hr ?_
  rw [he, exp_add]
  refine (sum_le_sum (s := univ) (fun s _ ↦ p.sector_le ha h0 (hs s) (hw s))).trans ?_
  rw [← sum_mul, ← sum_mul, d.sum_prices]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (d.prod_moment_le hC hm)
    (exp_pos _).le) (norm_nonneg _)

end TNLean.MPS.AreaLaw.FilteredWires

end
