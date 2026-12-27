/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Examples.BellColumns.Regional

/-!
# Closing the regional gap in the presence of degeneracy

A side excitation is embedded with the columns in the vacuum and fixed
inside qutrits at the bottom. Slice equations imply orthogonality to
the entire regional kernel, including all the other colours.
-/

@[expose] public section

open Matrix ManyBody Finset
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace BellColumns

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

private def put (I : Type) [Fintype I] [DecidableEq I] (v : EuclideanSpace ℂ (Slow.State n)) :
    EuclideanSpace ℂ (Inside I n) :=
  WithLp.toLp 2 fun p ↦ if p.1.1 = (fun _ ↦ hole) ∧ p.2 = 0 then v p.1.2 else 0

private def takeSide (w : EuclideanSpace ℂ (Inside I n)) :
    EuclideanSpace ℂ (Slow.State n) :=
  WithLp.toLp 2 fun y ↦ w ((fun _ ↦ hole, y), 0)

private theorem takeSide_put (v : EuclideanSpace ℂ (Slow.State n)) :
    takeSide (put I v) = v := by ext; simp [takeSide, put]

private theorem inner_put (w : EuclideanSpace ℂ (Inside I n))
    (v : EuclideanSpace ℂ (Slow.State n)) : ⟪w, put I v⟫_ℂ = ⟪takeSide w, v⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, PiLp.inner_apply]
  simp [put, takeSide, ite_and]

private theorem put_apply (v : EuclideanSpace ℂ (Slow.State n)) :
    toEuclideanLin (regional I n) (put I v) = put I (toEuclideanLin (Slow.H n) v) := by
  have hb := bulk_mulVec_zero (I := I) (n := n) (fun _ ↦ hole)
    (fun _ ↦ allowed_hole) (fun _ _ ↦ Iff.rfl)
  ext ⟨⟨x, y⟩, z⟩
  change (regional I n *ᵥ (put I v).ofLp) ((x, y), z) = _
  rw [regional_apply]
  have hs : (fun t ↦ put I v ((t, y), z)) =
      (if z = 0 then v y else 0) • (Pi.single (fun _ ↦ hole) 1 : Board I n → ℂ) := by
    funext t
    simp [put, Pi.single_apply, ite_and]
  rw [hs, mulVec_smul, hb, smul_zero, Pi.zero_apply, zero_add]
  change _ = if x = (fun _ ↦ hole) ∧ z = 0 then (Slow.H n *ᵥ v.ofLp) y else 0
  split
  · next h => simp [put, h]
  · next h =>
      simp only [put, WithLp.ofLp_toLp, ite_eq_right h]
      exact congrFun (mulVec_zero (Slow.H n)) y

/-- Any gap of the regional Hamiltonian is at most the inverse height. -/
theorem regional_gap_le (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) {δ : ℝ}
    (hg : IsGapped (regional I n) 0 δ) : δ ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨v, hv, ho, hE⟩ := Slow.exists_slow_vector n
  have horth : put I v ∈ (LinearMap.ker (toEuclideanLin (regional I n)))ᗮ := by
    rw [← groundSpace_zero, Submodule.mem_orthogonal]
    intro w hw
    rw [inner_put]
    apply ho
    rw [mem_groundSpace_iff_mulVec, Complex.ofReal_zero, zero_smul]
    exact (regional_slices hw 0).2 (fun _ ↦ hole)
  have h := hg.mul_norm_sq_le_re_inner (regional_pos I n).isHermitian horth
  have hn : ‖put I v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_put, takeSide_put, inner_self_eq_norm_sq]
  rw [hn, put_apply, inner_put, takeSide_put] at h
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
  rw [mul_comm δ, mul_assoc, one_mul]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans hE

/-- The least strictly positive regional eigenvalue exists and is at
most the inverse height. -/
theorem exists_regional_gap (I : Type) [Fintype I] [DecidableEq I] (n : ℕ) :
    ∃ k, let δ := (regional_pos I n).isHermitian.eigenvalues k
         0 < δ ∧ IsGapped (regional I n) 0 δ ∧ δ ≤ 1 / ((n : ℝ) + 1) := by
  classical
  have hn : groundSpace (regional I n) 0 ≠ ⊥ :=
    mt Submodule.finrank_eq_zero.mpr (ne_of_gt (lt_of_lt_of_le (by positivity)
      (regional_dimension I n)))
  let d := (regional_pos I n).isHermitian.eigenvalues
  let s := univ.filter fun k ↦ d k ≠ 0
  have hs : s.Nonempty := by
    by_contra hempty
    have hg : IsGapped (regional I n) 0 (1 / ((n : ℝ) + 1) + 1) := by
      refine (isGapped_iff_eigenvalues (regional_pos I n).isHermitian).mpr ⟨hn, fun k ↦ .inl ?_⟩
      by_contra hk
      exact hempty ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
    exact (lt_add_one _).not_ge (regional_gap_le I n hg)
  obtain ⟨k, hk, hm⟩ := s.exists_min_image d hs
  have hg : IsGapped (regional I n) 0 (d k) := by
    refine (isGapped_iff_eigenvalues (regional_pos I n).isHermitian).mpr ⟨hn, fun j ↦ ?_⟩
    rw [zero_add]
    exact or_iff_not_imp_left.mpr fun hj ↦ hm j (mem_filter.mpr ⟨mem_univ _, hj⟩)
  exact ⟨k, lt_of_le_of_ne ((regional_pos I n).eigenvalues_nonneg k)
    (mem_filter.mp hk).2.symm, hg, regional_gap_le I n hg⟩

end BellColumns
