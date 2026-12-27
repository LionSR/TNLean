/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import TNLean.MPS.AreaLaw.MixedProjector.FlatFilter
public import TNLean.MPS.AreaLaw.MixedProjector.ChainScales

/-!
# A filter for a narrow low cluster

The clipped ground energies can move in either direction. We normalize
below the entire cluster and budget the resulting loss uniformly.
-/

@[expose] public section

open Real

namespace TNLean.MPS.AreaLaw.MixedProjector

private theorem high_suppression {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1)
    {k : ℕ} (hk : UsefulScale g k) :
    2 * exp (-2 * (((k ^ 3) ^ 2 : ℕ) : ℝ) * √(g / 2 / (4 * (8 * (k : ℝ) ^ 4)))) ≤
      scaleError g k ^ 2 := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hk.1)
  have hs : g / (8 * (k : ℝ) ^ 2) ≤ √(g / 2 / (4 * (8 * (k : ℝ) ^ 4))) := by
    apply Real.le_sqrt_of_sq_le
    field_simp
    nlinarith
  have hh : -2 * (((k ^ 3) ^ 2 : ℕ) : ℝ) * √(g / 2 / (4 * (8 * (k : ℝ) ^ 4))) ≤
      4 * (-(g / 64) * (k : ℝ) ^ 4) := by
    push_cast
    refine (mul_le_mul_of_nonpos_left hs
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))).trans ?_
    field_simp
    nlinarith
  have he := Real.exp_le_exp.mpr hh
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul] at he
  have he0 : 0 < scaleError g k := exp_pos _
  have hs2 : scaleError g k ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
    pow_le_pow_left₀ he0.le hk.2.1 _
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  change 2 * scaleError g k ^ 4 ≤ _
  nlinarith [mul_nonneg (sq_nonneg (scaleError g k)) (sub_nonneg.mpr hs2)]

/-- A degree-`k⁶` polynomial uniformly approximating the clipped spectral
projection at all possible eigenvalues of the low cluster and its complement. -/
theorem exists_band_filter {g E : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hE : 0 ≤ E)
    {k : ℕ} (hk : UsefulScale g k) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ (k ^ 3) ^ 2 ∧
      (∀ x : ℝ, |x - E| ≤ scaleError g k ^ 4 * g / 1000000 →
        |1 - p.eval x| ≤ scaleError g k ^ 2) ∧
      ∀ x : ℝ, E + 9 * g / 10 ≤ x → x ≤ 3 * (k : ℝ) ^ 4 + 4 * ((k ^ 3 : ℕ) : ℝ) →
        |p.eval x| ≤ scaleError g k ^ 2 := by
  let s := scaleError g k
  have hs : 0 < s := exp_pos _
  have hs4 : s ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hs.le hk.2.1 _
  have hs4g := mul_le_mul_of_nonneg_right hs4 hg.le
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 3) hk.1)
  have hk4 : 1 ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  obtain ⟨p, hp, hl, hh⟩ := exists_flat_filter ((k ^ 3) ^ 2)
    (a := E - s ^ 4 * g) (d := g / 2) (U := 8 * (k : ℝ) ^ 4)
    (by positivity) (by linarith) (by linarith)
  refine ⟨p, hp, ?_, ?_⟩
  · intro x hx
    change |x - E| ≤ s ^ 4 * g / 1000000 at hx
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    have hsg : 0 ≤ s ^ 4 * g := by positivity
    refine (hl x (by linarith) (by linarith)).trans ?_
    have hpoly : 4 * (k : ℝ) ^ 6 * s ≤ 1 := hk.2.2.1
    push_cast
    rw [div_le_iff₀ (by positivity : 0 < g / 2)]
    change _ ≤ s ^ 2 * (g / 2)
    have hx' : x - (E - s ^ 4 * g) ≤ 2 * s ^ 4 * g := by linarith
    refine (mul_le_mul_of_nonneg_left hx' (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ s ^ 3 * g),
      mul_le_mul_of_nonneg_right (show s ≤ 1 / 4 from hk.2.1) (by positivity : 0 ≤ s ^ 2 * g),
      show 0 ≤ s ^ 2 * g by positivity]
  · intro x hx hx'
    have hsg : 0 ≤ s ^ 4 * g := by positivity
    refine (hh x (by linarith) ?_).trans (high_suppression hg hg' hk)
    push_cast at hx'
    linarith [pow_le_pow_right₀ hk1 (by decide : 3 ≤ 4)]

end TNLean.MPS.AreaLaw.MixedProjector
