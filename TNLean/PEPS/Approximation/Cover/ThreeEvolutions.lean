/-
Copyright (c) 2027 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Approximation.Cover.AlternatingFilters

/-!
# Three evolutions instead of one per strip

Retain terms near strip centers and localize the relative evolution
near the endpoints. This gives three generators, with both endpoint
generators bounded by the total energy of the second layer. This file
uses the resulting operator norm estimate. It keeps the loss in passing
to the first layer independent of the number of strips.
-/

@[expose] public section

open Matrix Complex SpectralFilter
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder NNReal

namespace TNLean.PEPS.TorusCover

variable {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    {p v : EuclideanSpace ℂ n} {s : ℝ≥0} {T δ : ℝ}

variable {L K : List (Matrix n n ℂ)} {r : ℕ} {U : Matrix n n ℂ}

theorem move_input (hU : ‖U‖ ≤ 1) (v w : EuclideanSpace ℂ n) :
    ‖toEuclideanLin U v - v‖ ≤ 2 * ‖v - w‖ + ‖toEuclideanLin U w - w‖ := by
  have h := norm_toEuclideanLin_apply_le_of_norm_le_one hU (v - w)
  rw [map_sub] at h
  have hd := dist_triangle4 (toEuclideanLin U v) (toEuclideanLin U w) w v
  simp only [dist_eq_norm] at hd
  rw [norm_sub_rev w v] at hd
  linarith

theorem compare_actions {V : Matrix n n ℂ} (hv : ‖v‖ ≤ 1) (he : ‖U - V‖ ≤ δ) :
    ‖toEuclideanLin U v - toEuclideanLin V v‖ ≤ δ := by
  rw [← LinearMap.sub_apply, ← map_sub]
  exact (norm_toEuclideanLin_apply_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans he)

/-- Full time interval, including negative times. -/
theorem defect_le_of_energy (h : 0 ≤ A) (hab : A ≤ B) {t b : ℝ} (ht : |t| ≤ T)
    (he : energy B v ≤ b) :
    ‖toEuclideanLin (hermitianUnitaryPath A t) v - v‖ ≤ Real.sqrt (2 * T * b) := by
  refine Real.le_sqrt_of_sq_le ((partial_evolution h hab t v).trans ?_)
  have h₁ := energy_nonneg (h.trans hab) v
  exact mul_le_mul (by gcongr) he h₁ (by have := (abs_nonneg _).trans ht; positivity)

theorem Filtered.center (h : Filtered L K δ r v) (ha : 0 ≤ A) (hl : A ≤ L.sum)
    {t : ℝ} (ht : |t| ≤ T) :
    ‖toEuclideanLin (hermitianUnitaryPath A t) v - v‖ ≤
      2 * Real.sqrt (2 / r) + Real.sqrt (2 * T * (L.length * δ)) := by
  obtain ⟨w, he, hw⟩ := h.first
  have hu := path_norm_le (nonneg_iff_posSemidef.mp ha).isHermitian t
  exact (move_input hu v w).trans
    (add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num)) (defect_le_of_energy ha hl ht he))

/-- Substituting the three evolutions costs the localization error η
and three square roots of energy bounds. The norm-loss term appears once. -/
theorem Filtered.three_evolutions (h : Filtered L K δ r v) {C : Matrix n n ℂ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hl : A ≤ L.sum) (hk : B ≤ K.sum) (hk' : C ≤ K.sum)
    {t η : ℝ} (ht : |t| ≤ T)
    (he : ‖U - hermitianUnitaryPath B t * hermitianUnitaryPath C (-t) *
      hermitianUnitaryPath A t‖ ≤ η) :
    ‖toEuclideanLin U v - v‖ ≤ η + 2 * Real.sqrt (2 / r) +
      Real.sqrt (2 * T * (L.length * δ)) + 2 * Real.sqrt (2 * T * (K.length * δ)) := by
  let l := [hermitianUnitaryPath B t, hermitianUnitaryPath C (-t), hermitianUnitaryPath A t]
  have hnorm : ∀ X ∈ l, ‖X‖ ≤ 1 := by
    intro X hX
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl
    · exact path_norm_le (nonneg_iff_posSemidef.mp hb).isHermitian _
    · exact path_norm_le (nonneg_iff_posSemidef.mp hc).isHermitian _
    · exact path_norm_le (nonneg_iff_posSemidef.mp ha).isHermitian _
  have hh := norm_toEuclideanLin_list_prod_sub_le l hnorm v
  simp only [l, List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, ← Matrix.mul_assoc] at hh
  have h₁ := defect_le_of_energy hb hk ht h.second
  have h₂ := defect_le_of_energy hc hk' (by rwa [abs_neg] : |-t| ≤ T) h.second
  have h₃ := h.center ha hl ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (compare_actions h.subunit he) hh).trans ?_)
  linarith

end TNLean.PEPS.TorusCover
