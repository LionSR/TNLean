/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.TorusSweep.Budget

/-!
# A matrix element across two seams

Suppose the first vector has small energy near one seam, and
the second has small energy away from it. The filter need not
preserve either vector. It preserves their matrix element.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TNLean.PEPS.TorusSweep

open ContinuousLinearMap

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {a : ι → E →L[ℂ] E} {l s : List ι} {x y : E} {d t : ℕ}

variable {L : List (List ι)} {f : ι → ℕ} {g b : ℕ}

variable [Fintype ι]

variable {S T : Finset ι} {η : ℝ}

/-- The coordinate bands overlap by enough to fit the light cone. -/
structure Bands (f : ι → ℕ) (b w : ℕ) (S T : Finset ι) : Prop where
  left : ∀ i, f i < b + w → i ∈ S
  right : ∀ i, b ≤ f i → i ∈ T

omit [Fintype ι] in
/-- Control a product by testing the adjoint of one factor on the
first vector and the other factor on the second. -/
theorem element_error {M N : E →L[ℂ] E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hm : ‖M‖ ≤ 1) :
    ‖⟪x, (M * N) y⟫_ℂ - ⟪x, y⟫_ℂ‖ ≤ ‖x - star M x‖ + ‖y - N y‖ := by
  have h₁ : ‖⟪x, M y⟫_ℂ - ⟪x, y⟫_ℂ‖ ≤ ‖x - star M x‖ := by
    rw [norm_sub_rev, ← adjoint_inner_left, ← inner_sub_left, star_eq_adjoint]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  have h₂ : ‖⟪x, (M * N) y⟫_ℂ - ⟪x, M y⟫_ℂ‖ ≤ ‖y - N y‖ := by
    rw [norm_sub_rev, mul_apply_eq_comp, ← inner_sub_right, ← map_sub]
    exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans
      ((M.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hm)))
  rw [add_comm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ ⟪x, M y⟫_ℂ _).trans (add_le_add h₂ h₁)

omit [Fintype ι] in
/-- Two low-energy regions suffice to control the transition amplitude.
The same product on the second vector is close to a contraction
using only the first region. -/
theorem filtered_element (h : Complete L) (hl : Layered a L) (ha : Effects a)
    (hr : RangeBound a f g) (hb : Bands f b (2 * t * L.length * g) S T)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he : budget a S x ≤ η) (he' : budget a T y ≤ η) :
    let z := (roundTrip a L.flatten ^ t) y
    ‖⟪x, z⟫_ℂ - ⟪x, y⟫_ℂ‖ ≤ 2 * Real.sqrt (2 * t * η) ∧
      ∃ p : List ι, (∀ i ∈ p, i ∈ S) ∧
        ‖z - pass a p y‖ ≤ Real.sqrt (2 * t * η) := by
  obtain ⟨p, q, hp, hq, hp', hq', hprod⟩ := separate_power hl hr b t
  have hS (i) (hi : i ∈ p) := hb.left i (hp' i hi)
  have hT (i) (hi : i ∈ q) := hb.right i (hq' i hi)
  have hp₁ := Real.le_sqrt_of_sq_le ((h.subword_star ha hp hS x).trans
    (mul_le_mul_of_nonneg_left he (by positivity)))
  have hq₁ := Real.le_sqrt_of_sq_le ((h.subword ha hq hT y).trans
    (mul_le_mul_of_nonneg_left he' (by positivity)))
  dsimp only
  rw [hprod, two_mul (Real.sqrt _)]
  refine ⟨(element_error hx hy (ha.pass_norm _)).trans (add_le_add hp₁ hq₁),
    p, hS, ?_⟩
  rw [norm_sub_rev, mul_apply_eq_comp, ← map_sub]
  exact (ha.pass_apply_le _ _).trans hq₁

end TNLean.PEPS.TorusSweep
