/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.ColouredCurrent.Anisotropic.Modes
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A uniform lower bound on both parity sums

We only need the modes up to L/4. The elementary bound sinh(Ly) ≥ L sinh y
controls both hyperbolic ratios without a separate finite-size estimate.
-/

@[expose] public section

noncomputable section

open Filter Topology Real

namespace TNLean.PEPS.ColouredCurrent.Anisotropic

namespace TorusIsing

variable {L i : ℕ} {k x : ℝ}

private theorem lower_sinh (L : ℕ) (hx : 0 < x) : L * x ≤ sinh (L * arsinh x) := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul, sinh_add, sinh_arsinh]
    exact add_le_add
      (ih.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ (n : ℝ)*x).trans ih)
        (one_le_cosh _)))
      (le_mul_of_one_le_left hx.le (one_le_cosh _))

private theorem lower_ratio (hL : 0 < L) (hx : 0 < x) (b : Bool) :
    let u := L * arsinh x
    L * x / (1 + L*x) ≤ (if b then sinh u / cosh u else cosh u / sinh u) := by
  intro u
  have hu : 0 < u := mul_pos (by positivity) (arsinh_pos_iff.mpr hx)
  have hh : L*x ≤ sinh u := lower_sinh _ hx
  have hc : cosh u ≤ 1 + sinh u := by
    have : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith [cosh_sub_sinh u]
  cases b
  · exact (div_le_one (by positivity : (0 : ℝ) < 1 + L*x)).mpr (by linarith) |>.trans
      ((one_le_div (sinh_pos_iff.mpr hu)).mpr (sinh_lt_cosh u).le)
  · apply (div_le_div_iff₀ (by positivity) (cosh_pos u)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (L : ℝ)*x)]

theorem curvature_lower (hL : 0 < L) (hk : 0 < k) (hx : 0 < x) (hu : x ≤ 1) (b : Bool) :
    L ^ 2 * (1-x^2) / ((1 + L*(k*x)) * √(1+(k*x)^2)) ≤ curvature L k x b := by
  have h : 0 ≤ 1-x^2 := by nlinarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (lower_ratio hL (mul_pos hk hx) b)
    (show 0 ≤ (L : ℝ) * (1-x^2) / (k*x * √(1+(k*x)^2)) by positivity))
  field_simp

/-- Nonzero odd and even mode indices. -/
def index (odd : Bool) (i : ℕ) := 2*i + (if odd then 1 else 2)

def size (L : ℕ) (odd : Bool) := if odd then L else L-1

def sine (L : ℕ) (odd : Bool) (i : ℕ) :=
  sin (π * index odd i / (2*L))

theorem sine_pos {o : Bool} (hi : i < size L o) : 0 < sine L o i := by
  have hj : 0 < index o i ∧ index o i < 2 * L := by
    cases o <;> simp [size, index] at * <;> omega
  have hL : 0 < L := by omega
  apply sin_pos_of_pos_of_lt_pi (by have := hj.1; positivity)
  rw [div_lt_iff₀ (by positivity), ← mul_assoc]
  nlinarith [mul_lt_mul_of_pos_left (show (index o i : ℝ) < 2 * L by exact_mod_cast hj.2) pi_pos]

/-- A convenient explicit coefficient, with no sharpness claim. -/
def coeff (k : ℝ) : ℝ := 1 / (2 * (1 + 4*k) * (1+k))

theorem coeff_pos (hk : 0 < k) : 0 < coeff k := by unfold coeff; positivity

private theorem low_mode (hL : 1 < L) (hk : 0 < k) (o b : Bool) (hi : i < L / 8) :
    coeff k * L^2 * ((i : ℝ)+1)⁻¹ ≤ curvature L k (sine L o i) b := by
  have hj : i < size L o := by unfold size; split <;> omega
  let y := sine L o i
  have hy : 0 < y := sine_pos hj
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have he : (L : ℝ)*y ≤ 4*((i : ℝ)+1) := by
    have hb : (index o i : ℝ) ≤ 2*((i : ℝ)+1) := by
      exact_mod_cast (show index o i ≤ 2*(i+1) by unfold index; split <;> omega)
    have hsin : y ≤ π * index o i / (2*L) := sin_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at hsin
    nlinarith [mul_le_mul_of_nonneg_right pi_le_four (Nat.cast_nonneg (α := ℝ) (index o i))]
  have hu : y ≤ 1/2 := by
    have hd : 8*((i : ℝ)+1) ≤ L := by exact_mod_cast (show 8*(i+1) ≤ L by omega)
    nlinarith
  refine le_trans ?_ (curvature_lower (by omega : 0 < L) hk hy (by linarith) b)
  have hs : √(1+(k*y)^2) ≤ 1+k := by
    rw [Real.sqrt_le_iff]
    have hm : k*y ≤ k := mul_le_of_le_one_right hk.le (by linarith)
    exact ⟨by positivity, by nlinarith [sq_le_sq₀ (mul_pos hk hy).le hk.le |>.mpr hm]⟩
  have hd : 1 + (L : ℝ)*(k*y) ≤ (1+4*k)*((i : ℝ)+1) := by
    nlinarith [mul_le_mul_of_nonneg_left he hk.le]
  calc
    _ = L^2 * (1/2 : ℝ) / (((1+4*k)*((i : ℝ)+1))*(1+k)) := by unfold coeff; field_simp
    _ ≤ _ := div_le_div₀ (mul_nonneg (sq_nonneg _) (by nlinarith))
      (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) (by positivity)
      (mul_le_mul hd hs (by positivity) (by positivity))

/-- A common lower bound for the log curvature of every positive product. -/
def lower (L : ℕ) (k : ℝ) := coeff k * L^2 * (log L - log 8)

theorem sum_lower (hL : 1 < L) (hk : 0 < k) (o b : Bool) :
    lower L k ≤ ∑ i ∈ Finset.range (size L o), curvature L k (sine L o i) b := by
  have hl : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have ht : log L - log 8 ≤ harmonic (L / 8) := by
    rw [← Real.log_div hl.ne' (by norm_num)]
    have hi : (L : ℝ) < 8 * (((L / 8 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (show L < 8 * (L / 8 + 1) by omega)
    exact (log_le_log (by positivity) (show L / (8 : ℝ) ≤ ((L / 8 : ℕ) : ℝ) + 1 by
      linarith)).trans (by simpa using log_add_one_le_harmonic (L / 8))
  have hc := coeff_pos hk
  refine (mul_le_mul_of_nonneg_left ht (show 0 ≤ coeff k * L^2 by positivity)).trans ?_
  simp only [harmonic, Nat.cast_add, Nat.cast_one, Rat.cast_sum, Rat.cast_inv, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_one, Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i hi ↦ low_mode hL hk o b (Finset.mem_range.mp hi))).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by unfold size; split <;> omega))
  intro i hi _
  have hx := sine_pos (Finset.mem_range.mp hi)
  have hu : sine L o i ≤ 1 := sin_le_one _
  refine le_trans ?_ (curvature_lower (by omega : 0 < L) hk hx hu b)
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (by positivity)

end TorusIsing

end TNLean.PEPS.ColouredCurrent.Anisotropic
