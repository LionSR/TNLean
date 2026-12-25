/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.Analysis.Subspace.ViableSubspace
public import QICLean.Spectral.Eigenvalue.RitzCompression

/-!
# Without a gap the output states need not be eigenstates

The remark after Theorem `t:alg2` of ALVV, arXiv:1602.08828v2, line 1880: without a spectral gap
the vectors returned by the algorithm have low energy but may be mixtures with eigenstates of
energy above the bound.
-/

@[expose] public section

namespace TNLean.MPS.AreaLaw.ALVV

/-- **A Ritz vector of a viable space that satisfies the energy bound and is not an eigenvector.**
Let `u` be a unit eigenvector of energy below `c` and `v` one of energy above `c`. For every `δ > 0`
there is a line `W` that is `δ`-close to the span of `u` and whose normalized Ritz vectors have
energy at most `c`, a nonzero component along `v`, and are not eigenvectors.

The algorithm returns the Ritz vectors of its last space, of which the analysis uses only that it is
`δ`-close to the target; so with `c = E₀ + η - μ + δ` the energy bound is all that follows. The line
`W` is not claimed to be the last space of a run of the algorithm.

ALVV, arXiv:1602.08828v2, the remark after Theorem `t:alg2`, line 1880. -/
theorem exists_isCloseTo_ritz_not_eigenvector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {H : E →ₗ[ℂ] E} (hH : H.IsSymmetric)
    {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {a b c : ℝ} (hHu : H u = (a : ℂ) • u)
    (hHv : H v = (b : ℂ) • v) (hac : a < c) (hcb : c < b) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Submodule ℂ E, Module.finrank ℂ W = 1 ∧ Submodule.IsCloseTo δ W (ℂ ∙ u) ∧
      ∀ z ∈ W.ritzSubspace hH 1, ‖z‖ = 1 →
        (inner ℂ z (H z)).re ≤ c ∧ inner ℂ v z ≠ 0 ∧ ∀ e : ℂ, H z ≠ e • z := by
  have hab := hac.trans hcb
  have huv : inner ℂ u v = 0 := by
    have h := hH u v
    rw [hHu, hHv, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left fun h ↦ hab.ne (Complex.ofReal_injective h)
  have hvu : inner ℂ v u = 0 := inner_eq_zero_symm.mp huv
  have hin (x y x' y' : ℂ) : inner ℂ (x • u + y • v) (x' • u + y' • v) =
      starRingEnd ℂ x * x' + starRingEnd ℂ y * y' := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, huv,
      inner_eq_zero_symm.mp huv, inner_self_eq_norm_sq_to_K, hu, hv]
    simp [mul_comm]
  -- a weight `s ^ 2` on `v` that costs energy at most `c - a` and overlap at most `δ`
  obtain ⟨s, hs0, hsc, hsδ⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 * (b - c) ≤ c - a ∧ s ^ 2 ≤ δ := by
    have := sub_pos.mpr hac
    have hbc := sub_pos.mpr hcb
    refine ⟨√(min δ ((c - a) / (b - c))), by positivity, ?_, ?_⟩ <;>
      rw [Real.sq_sqrt (by positivity)]
    · exact (le_div_iff₀ hbc).mp (min_le_right _ _)
    · exact min_le_left _ _
  set w : E := (1 : ℂ) • u + (s : ℂ) • v with hwdef
  have hwu : inner ℂ w u = 1 := by simpa [hwdef] using hin 1 s 1 0
  have huw : inner ℂ u w = 1 := by simpa [hwdef] using hin 1 0 1 s
  have hvw : inner ℂ v w = s := by simpa [hwdef] using hin 0 1 1 s
  have hww : inner ℂ w w = ((1 + s ^ 2 : ℝ) : ℂ) := by rw [hin]; simp [sq]
  have hw : ‖w‖ ^ 2 = 1 + s ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hww, RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hHw : H w = (a : ℂ) • u + ((s * b : ℝ) : ℂ) • v := by
    simp only [hwdef, map_add, map_smul, hHu, hHv, smul_smul, one_mul, Complex.ofReal_mul]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hwu
  have hs2 : 0 < 1 + s ^ 2 := by positivity
  refine ⟨ℂ ∙ w, finrank_span_singleton hw0, Submodule.isCloseTo_iff.mpr fun t ht ↦ ?_,
    fun z hz hz1 ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp ht
    have h : ‖(ℂ ∙ w).starProjection u‖ ^ 2 = 1 / (1 + s ^ 2) := by
      rw [Submodule.starProjection_singleton, hwu, norm_smul, mul_pow,
        RCLike.ofReal_eq_complex_ofReal, hw, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hs2.le]
      field_simp
    rw [map_smul, norm_smul, norm_smul, hu, mul_one, mul_pow, h, mul_comm]
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hs2).mpr ?_) (sq_nonneg _)
    nlinarith only [hsδ, mul_nonneg hδ.le (sq_nonneg s)]
  · obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp (Submodule.ritzSubspace_le _ hH 1 hz)
    have hx : x ≠ 0 := by rintro rfl; simp at hz1
    have hx2 : ‖x‖ ^ 2 * (1 + s ^ 2) = 1 := by rw [← hw, ← mul_pow, ← norm_smul, hz1, one_pow]
    refine ⟨?_, ?_, fun e he ↦ ?_⟩
    · have h : (inner ℂ (x • w) (H (x • w))).re = ‖x‖ ^ 2 * (a + s ^ 2 * b) := by
        have h' : inner ℂ w (H w) = ((a + s ^ 2 * b : ℝ) : ℂ) := by
          rw [hHw, hin]; push_cast; simp; ring
        rw [map_smul, inner_smul_left, inner_smul_right, h', ← mul_assoc, Complex.conj_mul',
          ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h]
      calc ‖x‖ ^ 2 * (a + s ^ 2 * b) ≤ ‖x‖ ^ 2 * ((1 + s ^ 2) * c) := by
            gcongr; linarith only [hsc]
        _ = c := by rw [← mul_assoc, hx2, one_mul]
    · rw [inner_smul_right, hvw]
      exact mul_ne_zero hx (Complex.ofReal_ne_zero.mpr hs0.ne')
    · rw [map_smul, smul_comm] at he
      replace he := smul_right_injective E hx he
      have h1 : (a : ℂ) = e := by
        have h := hin 1 0 a (s * b : ℝ)
        rw [← hHw, he, one_smul, zero_smul, add_zero, inner_smul_right, huw] at h
        simpa using h.symm
      have h2 : ((s * b : ℝ) : ℂ) = e * s := by
        have h := hin 0 1 a (s * b : ℝ)
        rw [← hHw, he, one_smul, zero_smul, zero_add, inner_smul_right, hvw] at h
        simpa using h.symm
      rw [← h1, ← Complex.ofReal_mul, Complex.ofReal_inj, mul_comm] at h2
      exact hab.ne (mul_right_cancel₀ hs0.ne' h2).symm

end TNLean.MPS.AreaLaw.ALVV
