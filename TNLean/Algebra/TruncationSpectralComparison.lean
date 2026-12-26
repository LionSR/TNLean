/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Order.LowEnergyPerturbation

/-!
# Eigenvalue counts under a truncation that commutes up to a bounded term

Let `H = K + B` and `H' = K' + B` on a finite-dimensional Hilbert space, where `0 ≤ B`,
`‖B‖ ≤ β` and `0 ≤ K'`. Let `U` be a subspace whose orthogonal projection commutes with `K'`, such
that `K' ≥ τ` on `Uᗮ` and `K - K' ≤ κ K' ^ 2` on `U`. The operator `K'` is a truncation of `K`,
exact on `U` when `κ = 0`, and `B` collects the terms that do not commute with the truncation.

A vector `φ` of energy at most `w` for `H'` satisfies `‖K' φ‖ ≤ (w + β) ‖φ‖`, so its component in
`Uᗮ` has norm at most `(w + β) ‖φ‖ / τ`, and its component in `U` has energy at most
`w + 2 (2 β ^ 2 / τ + κ (w + β) ^ 2)` for `H`. Hence `H'` has at most as many eigenvalues up to `w`
as `H` has up to that number. The error is of first order in `1 / τ` and `κ`, without logarithms,
and no eigenvalue is assumed to be simple.

## Main results

* `Submodule.finrank_le_finrank_spectralSpanLE`: counting eigenvalues by the quadratic form.
* `Submodule.finrank_spectralSpanLE_le_of_truncation`: the eigenvalue count under truncation.

## References

* Arad, Landau, Vazirani and Vidick, arXiv:1602.08828v2, Lemma `lem:exp-approx`, lines 1195–1202.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Submodule

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype ι]

/-- **Counting eigenvalues by the quadratic form.** A subspace on which the quadratic form of `H`
is at most `c` has dimension at most the number of eigenvalues of `H` up to `c`. -/
theorem finrank_le_finrank_spectralSpanLE (H : E →L[ℂ] E) (b : OrthonormalBasis ι ℂ E)
    (a : ι → ℝ) (hb : ∀ j, H (b j) = (a j : ℂ) • b j) {c : ℝ} {V : Submodule ℂ E}
    (hV : ∀ v ∈ V, (⟪v, H v⟫_ℂ).re ≤ c * ‖v‖ ^ 2) :
    Module.finrank ℂ V ≤ Module.finrank ℂ (spectralSpanLE b a c) := by
  classical
  have hdisj : V ⊓ (spectralSpanLE b a c)ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x ⟨hxV, hx⟩ ↦ ?_
    have hzero (j : ι) (hj : a j ≤ c) : b.repr x j = 0 := by
      rw [b.repr_apply_apply]
      exact hx _ (subset_span ⟨j, hj, rfl⟩)
    have hle : ∑ j, (a j - c) * ‖b.repr x j‖ ^ 2 ≤ 0 := by
      have h := hV x hxV
      rw [show H x = (H : E →ₗ[ℂ] E) x from rfl, b.re_inner_apply_eq_sum_of_eigen a _ hb,
        ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq, Finset.mul_sum] at h
      simpa only [sub_mul, Finset.sum_sub_distrib, sub_nonpos] using h
    have hnonneg (j : ι) : 0 ≤ (a j - c) * ‖b.repr x j‖ ^ 2 := by
      rcases le_or_gt (a j) c with hj | hj
      · simp [hzero j hj]
      · exact mul_nonneg (sub_pos.mpr hj).le (sq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp
      (hle.antisymm (Finset.sum_nonneg fun j _ ↦ hnonneg j))
    refine b.repr.map_eq_zero_iff.mp (PiLp.ext fun j ↦ ?_)
    rcases le_or_gt (a j) c with hj | hj
    · exact hzero j hj
    · simpa [(sub_pos.mpr hj).ne'] using hall j (Finset.mem_univ j)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (spectralSpanLE b a c)ᗮ
  rw [hdisj, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_le (V ⊔ (spectralSpanLE b a c)ᗮ)
  have h3 := Submodule.finrank_add_finrank_orthogonal (spectralSpanLE b a c)
  omega

omit [FiniteDimensional ℂ E] in
/-- On the low-energy space of a positive operator the norm is at most the cutoff. -/
private theorem norm_apply_le_of_mem_spectralSpanLE_of_nonneg (H : E →L[ℂ] E)
    (b : OrthonormalBasis ι ℂ E) (a : ι → ℝ) (hb : ∀ j, H (b j) = (a j : ℂ) • b j)
    (ha : ∀ j, 0 ≤ a j) {w : ℝ} (hw : 0 ≤ w) {x : E} (hx : x ∈ spectralSpanLE b a w) :
    ‖H x‖ ≤ w * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← b.repr.norm_map (H x), ← b.repr.norm_map x, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [show b.repr (H x) j = (a j : ℂ) * b.repr x j from b.repr_apply_of_eigen a hb x j,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rcases le_or_gt (a j) w with hj | hj
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (ha j) hj 2) (sq_nonneg _)
  · simp [(mem_spectralSpanLE_iff b a w x).mp hx j hj]

/-- The component in `U` of a vector of low energy for the truncated operator is long, and has
low energy for the original operator. -/
private theorem truncation_vector_estimate (K K' B : E →L[ℂ] E) (U : Submodule ℂ E)
    {β τ κ c w : ℝ} (hB : B.IsPositive) (hβ : ‖B‖ ≤ β)
    (hU : Commute U.starProjection K') (hκ0 : 0 ≤ κ)
    (hτ : ∀ v ∈ Uᗮ, τ * ‖v‖ ^ 2 ≤ (⟪v, K' v⟫_ℂ).re)
    (hκ : ∀ u ∈ U, (⟪u, (K - K') u⟫_ℂ).re ≤ κ * ‖K' u‖ ^ 2)
    (hw : 0 ≤ w) (hcw : c ≤ w) (hτ0 : 0 < τ) (hτw : 2 * (w + β) ≤ τ) {φ : E}
    (hφ : (⟪φ, (K' + B) φ⟫_ℂ).re ≤ c * ‖φ‖ ^ 2) (hφn : ‖(K' + B) φ‖ ≤ w * ‖φ‖) :
    3 / 4 * ‖φ‖ ^ 2 ≤ ‖U.starProjection φ‖ ^ 2 ∧
      (⟪U.starProjection φ, (K + B) (U.starProjection φ)⟫_ℂ).re ≤
        (c + 2 * (2 * β ^ 2 / τ + κ * (w + β) ^ 2)) * ‖U.starProjection φ‖ ^ 2 := by
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  set u := U.starProjection φ with hu
  set v := φ - u with hv
  have huU : u ∈ U := U.starProjection_apply_mem φ
  have hvU : v ∈ Uᗮ := U.sub_starProjection_mem_orthogonal φ
  have hφuv : φ = u + v := by rw [hv]; abel
  have hKu : K' u ∈ U := by
    have h : U.starProjection (K' φ) = K' u := congrArg (fun T : E →L[ℂ] E ↦ T φ) hU.eq
    exact h ▸ U.starProjection_apply_mem _
  have hKv : K' v ∈ Uᗮ := by
    have h : U.starProjection (K' φ) = K' u := congrArg (fun T : E →L[ℂ] E ↦ T φ) hU.eq
    rw [hv, map_sub, ← h]
    exact U.sub_starProjection_mem_orthogonal _
  -- Orthogonal decompositions of `‖φ‖ ^ 2`, `‖K' φ‖ ^ 2` and of the energy of `K'`.
  have hpyth {x y : E} (hx : x ∈ U) (hy : y ∈ Uᗮ) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) x y
      (U.inner_right_of_mem_orthogonal hx hy)
  have hn : ‖φ‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by rw [hφuv]; exact hpyth huU hvU
  have hKn : ‖K' φ‖ ^ 2 = ‖K' u‖ ^ 2 + ‖K' v‖ ^ 2 := by
    rw [hφuv, map_add]; exact hpyth hKu hKv
  have hKe : (⟪φ, K' φ⟫_ℂ).re = (⟪u, K' u⟫_ℂ).re + (⟪v, K' v⟫_ℂ).re := by
    rw [hφuv, map_add, inner_add_left, inner_add_right, inner_add_right,
      U.inner_right_of_mem_orthogonal huU hKv, U.inner_left_of_mem_orthogonal hKu hvU]
    simp
  -- The component outside `U` is short.
  have hKφ : ‖K' φ‖ ≤ (w + β) * ‖φ‖ := by
    have h : K' φ = (K' + B) φ - B φ := by simp
    rw [h, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add hφn (B.le_of_opNorm_le hβ φ))
  have hvK : τ * ‖v‖ ≤ ‖K' v‖ := by
    rcases (norm_nonneg v).eq_or_lt with h | h
    · rw [← h, mul_zero]; exact norm_nonneg _
    · have := (hτ v hvU).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm v (K' v)))
      nlinarith
  have hvφ : 2 * ‖v‖ ≤ ‖φ‖ := by
    have h1 : ‖K' v‖ ≤ ‖K' φ‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hKn]; exact le_add_of_nonneg_left (sq_nonneg _)
    have h2 : τ * ‖v‖ ≤ (w + β) * ‖φ‖ := hvK.trans (h1.trans hKφ)
    have h3 := mul_le_mul_of_nonneg_right hτw (norm_nonneg φ)
    exact le_of_mul_le_mul_left (by linarith) hτ0
  have hlong : 3 / 4 * ‖φ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hvφ 2
    rw [mul_pow] at this
    linarith
  refine ⟨hlong, ?_⟩
  -- The energy of the component in `U`.
  have hBe : (⟪u, B u⟫_ℂ).re ≤ (⟪φ, B φ⟫_ℂ).re + 2 * β * ‖v‖ * ‖φ‖ := by
    have hsym : ⟪u, B v⟫_ℂ = ⟪B u, v⟫_ℂ := (hB.isSymmetric u v).symm
    have hex : (⟪φ, B φ⟫_ℂ).re = (⟪u, B u⟫_ℂ).re + 2 * (⟪v, B u⟫_ℂ).re + (⟪v, B v⟫_ℂ).re := by
      have hre : (⟪u, B v⟫_ℂ).re = (⟪v, B u⟫_ℂ).re := by
        rw [hsym]; exact inner_re_symm (𝕜 := ℂ) _ _
      rw [hφuv, map_add, inner_add_left, inner_add_right, inner_add_right]
      simp only [Complex.add_re, hre]
      ring
    have hvv : 0 ≤ (⟪v, B v⟫_ℂ).re := hB.re_inner_nonneg_right v
    have hcross : |(⟪v, B u⟫_ℂ).re| ≤ ‖v‖ * (β * ‖φ‖) := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm v (B u)).trans ?_)
      gcongr
      exact (B.le_of_opNorm_le hβ u).trans (by gcongr; exact U.norm_starProjection_apply_le φ)
    linarith [neg_abs_le (⟪v, B u⟫_ℂ).re]
  have hKe' : (⟪u, K u⟫_ℂ).re ≤ (⟪u, K' u⟫_ℂ).re + κ * ((w + β) * ‖φ‖) ^ 2 := by
    have h := hκ u huU
    rw [sub_apply, inner_sub_right, Complex.sub_re] at h
    have h2 : ‖K' u‖ ^ 2 ≤ ((w + β) * ‖φ‖) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hKφ 2
      linarith [sq_nonneg ‖K' v‖]
    linarith [mul_le_mul_of_nonneg_left h2 hκ0]
  have hyoung : 2 * β * ‖v‖ * ‖φ‖ - (τ - w) * ‖v‖ ^ 2 ≤ 2 * β ^ 2 / τ * ‖φ‖ ^ 2 := by
    have h1 : 0 ≤ (τ * ‖v‖ - 2 * β * ‖φ‖) ^ 2 / (2 * τ) := by positivity
    have h2 : (τ * ‖v‖ - 2 * β * ‖φ‖) ^ 2 / (2 * τ) =
        τ / 2 * ‖v‖ ^ 2 - 2 * β * ‖v‖ * ‖φ‖ + 2 * β ^ 2 / τ * ‖φ‖ ^ 2 := by
      field_simp
      ring
    have h3 : 0 ≤ (τ / 2 - w) * ‖v‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hsum : (⟪φ, (K' + B) φ⟫_ℂ).re = (⟪φ, K' φ⟫_ℂ).re + (⟪φ, B φ⟫_ℂ).re := by
    rw [add_apply, inner_add_right, Complex.add_re]
  have hε : 0 ≤ 2 * β ^ 2 / τ + κ * (w + β) ^ 2 := by positivity
  rw [add_apply, inner_add_right, Complex.add_re]
  have hvv := hτ v hvU
  have hgoal := mul_le_mul_of_nonneg_left hlong hε
  have hcv := mul_le_mul_of_nonneg_right hcw (sq_nonneg ‖v‖)
  nlinarith

/-- **Eigenvalue count under truncation.** Let `H = K + B` and `H' = K' + B` with `B ≥ 0`,
`‖B‖ ≤ β`, `K' ≥ 0`, let the projection on `U` commute with `K'`, and let `K' ≥ τ` on `Uᗮ` and
`K - K' ≤ κ K' ^ 2` on `U`. If `τ ≥ 2 (w + β)` and `c ≤ w`, then `H'` has at most as many
eigenvalues up to `c` as `H` has up to `c + 2 (2 β ^ 2 / τ + κ (w + β) ^ 2)`.

This is the step from energies to eigenvalues in ALVV, arXiv:1602.08828v2, `lem:exp-approx`,
lines 1200–1202, with an argument that does not use the energy estimate printed there. -/
theorem finrank_spectralSpanLE_le_of_truncation (K K' B : E →L[ℂ] E) (U : Submodule ℂ E)
    (b b' : OrthonormalBasis ι ℂ E) (a a' : ι → ℝ)
    (hb : ∀ j, (K + B) (b j) = (a j : ℂ) • b j) (hb' : ∀ j, (K' + B) (b' j) = (a' j : ℂ) • b' j)
    {β τ κ c w : ℝ} (hK' : K'.IsPositive) (hB : B.IsPositive) (hβ : ‖B‖ ≤ β)
    (hU : Commute U.starProjection K') (hκ0 : 0 ≤ κ)
    (hτ : ∀ v ∈ Uᗮ, τ * ‖v‖ ^ 2 ≤ (⟪v, K' v⟫_ℂ).re)
    (hκ : ∀ u ∈ U, (⟪u, (K - K') u⟫_ℂ).re ≤ κ * ‖K' u‖ ^ 2)
    (hw : 0 ≤ w) (hcw : c ≤ w) (hτ0 : 0 < τ) (hτw : 2 * (w + β) ≤ τ) :
    Module.finrank ℂ (spectralSpanLE b' a' c) ≤
      Module.finrank ℂ (spectralSpanLE b a (c + 2 * (2 * β ^ 2 / τ + κ * (w + β) ^ 2))) := by
  have hH' : (K' + B).IsPositive := hK'.add hB
  have ha' (j : ι) : 0 ≤ a' j := by
    have h := hH'.re_inner_nonneg_right (b' j)
    rw [hb', inner_smul_right, inner_self_eq_norm_sq_to_K, b'.norm_eq_one] at h
    simpa using h
  -- The projection to `U` is injective on the low-energy space, and its image has low energy.
  have hest (φ : E) (hφ : φ ∈ spectralSpanLE b' a' c) :=
    truncation_vector_estimate K K' B U hB hβ hU hκ0 hτ hκ hw hcw hτ0 hτw
      (re_inner_apply_le_of_mem_spectralSpanLE b' a' (K' + B : E →L[ℂ] E) hb' c hφ)
      (norm_apply_le_of_mem_spectralSpanLE_of_nonneg (K' + B) b' a' hb' ha' hw
        (spectralSpanLE_mono_cutoff b' a' hcw hφ))
  have hinj : Function.Injective (U.starProjection.toLinearMap.domRestrict
      (spectralSpanLE b' a' c)) := by
    refine (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ ?_
    have h := (hest φ φ.property).1
    rw [show U.starProjection (φ : E) = 0 from hφ, norm_zero] at h
    exact Subtype.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm (by linarith) (sq_nonneg _))))
  rw [← LinearMap.finrank_range_of_inj hinj]
  refine finrank_le_finrank_spectralSpanLE (K + B) b a hb ?_
  rintro _ ⟨φ, rfl⟩
  exact (hest φ φ.property).2

end Submodule
