/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Tips.Profile
public import QICLean.Analysis.Real.PowerExponential

/-!
# Summing the leakage over a tapered region

At scale `s` group the sites by the integer part of `h / s`.
The count on the `j`th shell is bounded by a quadratic in `j+1`,
while the leakage decays exponentially in `j`.
-/

@[expose] public section

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

namespace TNLean.PEPS.Approximation.Tips

open AngularGrid

variable {m k : ℕ} {D s : ℝ} {h : SquareLatticeVertex m m → ℝ}
  {U E : Finset (SquareLatticeVertex m m)}

/-- Clearance retained by the rounded collar. -/
noncomputable def depth (s z : ℝ) := s / 16 + 1 / 32 * (z / s)

noncomputable def spatialCost (k : ℕ) (D : ℝ) :=
  volume k D * Real.shellSumConst (1 / 32) 2

theorem spatialCost_nonneg (k : ℕ) (D : ℝ) : 0 ≤ spatialCost k D :=
  mul_nonneg (volume_nonneg k D) (Real.shellSumConst_nonneg (by norm_num) _)

private theorem shell (g : Profile h k D) (hs : 1 ≤ s)
    (U : Finset (SquareLatticeVertex m m)) (j : ℕ)
    (hj : ∀ x ∈ U, ⌊h x / s⌋₊ = j) :
    ∑ x ∈ U, Real.exp (-depth s (h x)) ≤
      volume k D * s ^ 2 * Real.exp (-(s / 16)) *
        (((j : ℝ) + 1) ^ 2 * Real.exp (-(1 / 32 * j))) := by
  have hs' : 0 < s := by linarith
  have hc := g.count (U := U) (one_le_mul_of_one_le_of_one_le
    (show 1 ≤ (j : ℝ) + 1 by simp) hs) (fun x hx ↦ by
      rw [← hj x hx]
      exact ((div_lt_iff₀ hs').mp (Nat.lt_floor_add_one (h x / s))).le)
  have hp (x) (hx : x ∈ U) :
      Real.exp (-depth s (h x)) ≤ Real.exp (-(s / 16 + 1 / 32 * j)) := by
    rw [← hj x hx, depth]
    gcongr
    exact Nat.floor_le (div_nonneg (g.nonneg x) hs'.le)
  have hb := Finset.sum_le_card_nsmul _ _ _ hp
  rw [nsmul_eq_mul] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_)
  rw [neg_add, Real.exp_add]
  ring

theorem Profile.spatial (g : Profile h k D) (hs : 1 ≤ s)
    (U : Finset (SquareLatticeVertex m m)) :
    ∑ x ∈ U, Real.exp (-depth s (h x)) ≤
      spatialCost k D * s ^ 2 * Real.exp (-(s / 16)) := by
  let j := fun x ↦ ⌊h x / s⌋₊
  have hf : ∀ x ∈ U, j x ∈ U.image j := fun _ hx ↦ Finset.mem_image_of_mem j hx
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  refine (Finset.sum_le_sum fun i _ ↦ shell g hs _ i
    (fun _ hx ↦ (Finset.mem_filter.mp hx).2)).trans ?_
  rw [← Finset.mul_sum]
  have hv := volume_nonneg k D
  refine (mul_le_mul_of_nonneg_left
    (Real.sum_add_one_pow_mul_exp_neg_le (by norm_num : (0 : ℝ) < 1 / 32) 2 (U.image j))
    (by positivity : 0 ≤ volume k D * s ^ 2 * Real.exp (-(s / 16)))).trans_eq ?_
  unfold spatialCost; ring

end TNLean.PEPS.Approximation.Tips
