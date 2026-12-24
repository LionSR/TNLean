/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.Positivity.Finset

/-!
# Lower bounds for computed QR pivots

A lower bound on the action of a matrix bounds the residual of each
column from the span of any other selected columns. A largest entry
of a computed residual retains this lower bound, divided by the square
root of the row dimension and reduced by twice the entrywise error.

Source: the same-pivot comparison in Proposition `prop:controlled-approx`
of `docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`.
-/

@[expose] public section

open Matrix

namespace MPUCircuit

/-- If a matrix is bounded below by `a`, the distance of a column from the
span of any other selected columns is at least `a`. -/
theorem norm_column_sub_mem_span_ge {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (M : Matrix ρ ι ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hM : ∀ x : EuclideanSpace ℂ ι, a * ‖x‖ ≤ ‖toEuclideanLin M x‖)
    {I : Set ι} {j : ι} (hj : j ∉ I) {w : EuclideanSpace ℂ ρ}
    (hw : w ∈ Submodule.span ℂ ((fun i ↦ toEuclideanLin M (EuclideanSpace.single i 1)) '' I)) :
    a ≤ ‖toEuclideanLin M (EuclideanSpace.single j 1) - w‖ := by
  let e (i : ι) : EuclideanSpace ℂ ι := EuclideanSpace.single i 1
  let S := Submodule.span ℂ (e '' I)
  have he (v : EuclideanSpace ℂ ι) (hv : v ∈ S) : v j = 0 := by
    refine Submodule.span_induction (p := fun v _ ↦ v j = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, hi, rfl⟩
      have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
      simp [e, hji]
    · rfl
    · intro v u _ _ hv hu
      change v j + u j = 0
      rw [hv, hu, add_zero]
    · intro c v _ hv
      change c * v j = 0
      rw [hv, mul_zero]
  have hw' : w ∈ S.map (toEuclideanLin M) := by
    rw [show S = Submodule.span ℂ (e '' I) from rfl, LinearMap.map_span, Set.image_image]
    exact hw
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw'
  have hvj : (e j - v) j = 1 := by
    change e j j - v j = 1
    rw [he v hv, sub_zero]
    simp [e]
  have hnorm : 1 ≤ ‖e j - v‖ := by
    simpa only [hvj, norm_one] using PiLp.norm_apply_le (e j - v) j
  calc
    a ≤ a * ‖e j - v‖ := le_mul_of_one_le_right ha hnorm
    _ ≤ ‖toEuclideanLin M (e j - v)‖ := hM _
    _ = _ := by rw [map_sub]

/-- A residual column of a matrix bounded below by `a` has an entry of
modulus at least `a / √q`, where `q` is the row dimension. This gives the
exact pivot lower bound used in the comparison with numerical pivots in
Proposition `prop:controlled-approx` of
`docs/audits/2026-10-02_mpu_schmidt_unitary_obstruction.tex`. -/
theorem exists_column_residual_pivot_ge {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [Nonempty ρ] [DecidableEq ι]
    (M : Matrix ρ ι ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hM : ∀ x : EuclideanSpace ℂ ι, a * ‖x‖ ≤ ‖toEuclideanLin M x‖)
    {I : Set ι} {j : ι} (hj : j ∉ I) {w : EuclideanSpace ℂ ρ}
    (hw : w ∈ Submodule.span ℂ ((fun i ↦ toEuclideanLin M (EuclideanSpace.single i 1)) '' I)) :
    ∃ k : ρ, a / Real.sqrt (Fintype.card ρ) ≤
      ‖(toEuclideanLin M (EuclideanSpace.single j 1) - w) k‖ := by
  let r := toEuclideanLin M (EuclideanSpace.single j 1) - w
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset ρ) (fun i ↦ ‖r i‖)
    Finset.univ_nonempty
  have hn := norm_column_sub_mem_span_ge M ha hM hj hw
  have hsum : ∑ i : ρ, ‖r i‖ ^ 2 ≤ (Fintype.card ρ : ℝ) * ‖r k‖ ^ 2 := by
    calc
      _ ≤ ∑ _ : ρ, ‖r k‖ ^ 2 := Finset.sum_le_sum (fun i hi ↦
        pow_le_pow_left₀ (norm_nonneg _) (hk i hi) 2)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hmax : ‖r‖ ≤ Real.sqrt (Fintype.card ρ) * ‖r k‖ := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (r k)),
      ← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hsum
  have hpos : 0 < Real.sqrt (Fintype.card ρ : ℝ) := by positivity
  exact ⟨k, (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hn.trans hmax)⟩

/-- A largest computed entry of a residual column remains a valid pivot
for the exact column. The loss is at most twice the entrywise error,
even if the maximizing indices of the two columns are different. -/
theorem column_residual_norm_ge_of_approximate_pivot {ι ρ : Type*}
    [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (M : Matrix ρ ι ℂ) {a : ℝ} (ha : 0 ≤ a)
    (hM : ∀ x : EuclideanSpace ℂ ι, a * ‖x‖ ≤ ‖toEuclideanLin M x‖)
    {I : Set ι} {j : ι} (hj : j ∉ I) {w : EuclideanSpace ℂ ρ}
    (hw : w ∈ Submodule.span ℂ ((fun i ↦ toEuclideanLin M (EuclideanSpace.single i 1)) '' I))
    (v : ρ → ℂ) (k : ρ) (hk : ∀ i, ‖v i‖ ≤ ‖v k‖)
    {δ : ℝ} (hδ : ∀ i, ‖v i - (toEuclideanLin M (EuclideanSpace.single j 1) - w) i‖ ≤ δ) :
    a / Real.sqrt (Fintype.card ρ) - 2 * δ ≤
      ‖(toEuclideanLin M (EuclideanSpace.single j 1) - w) k‖ := by
  let r := toEuclideanLin M (EuclideanSpace.single j 1) - w
  have : Nonempty ρ := ⟨k⟩
  obtain ⟨i, hi⟩ := exists_column_residual_pivot_ge M ha hM hj hw
  have hib : ‖r i‖ ≤ ‖v i‖ + δ := by
    have h := (abs_norm_sub_norm_le (v i) (r i)).trans (hδ i)
    linarith [neg_le_of_abs_le h]
  have hkb : ‖v k‖ ≤ ‖r k‖ + δ := by
    have h := (abs_norm_sub_norm_le (v k) (r k)).trans (hδ k)
    linarith [le_of_abs_le h]
  change a / Real.sqrt (Fintype.card ρ) ≤ ‖r i‖ at hi
  change _ ≤ ‖r k‖
  linarith [hk i]

end MPUCircuit
