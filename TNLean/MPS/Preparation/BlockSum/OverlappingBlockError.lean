/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Tensor.Physical.BlockedPolar
public import QICLean.Algebra.Kronecker.PiKronecker

/-!
# Overlaps after the partial isometry, and the final estimate of Lemma 1'(ii)

Malz, Styliaris, Wei, and Cirac (arXiv:2307.01696, Supplemental Material, Lemma 1'(ii)) bound
the error of the approximating state `V^{⊗M} ∑ⱼ αⱼ |Ω_j⟩` of eq. (S7) for a tensor that is not
normal. This file collects the steps of that proof that do not depend on how the blocks of the
tensor overlap: after `V^{⊗M}` the overlap of the approximating state with the target is an overlap
with the periodic state of the positive part `P` of the whole blocked tensor
(`sum_star_piKronecker_polarIso_mulVec_mul_mpv`); `V^{⊗M}` does not increase norms, so normalizing
the approximating state can only increase the overlap
(`inv_mul_norm_le_norm_of_sum_norm_sq_le_one`); and an elementary estimate combines the overlap
with the norm of the target. The error bound itself is
`MPSTensor.exists_approximationError_le_repeatedOverlappingBlockSum` in
`TNLean.MPS.Preparation.BlockSum.RepeatedSecondOrderBlockError`.

## Main declarations

* `MPSTensor.sum_star_piKronecker_polarIso_mulVec_mul_mpv` — the unnormalized overlap after
  `V^{⊗M}`.
* `MPSTensor.inv_mul_norm_le_norm_of_sum_norm_sq_le_one` — normalizing a vector of norm at most
  one does not decrease an overlap.
* `MPSTensor.one_sub_norm_div_le_of_norm_sub_le` — the error from the overlap and the norm.

## References

* [MSWC23] D. Malz, G. Styliaris, Z.-Y. Wei, J. I. Cirac,
  *Preparation of matrix product states with log-depth quantum circuits*,
  arXiv:2307.01696, Supplemental Material, eqs. (S2)–(S12) and Lemma 1'(ii)
  (`eq:fid_err_gen_non_normal`).
-/

@[expose] public section

open MPTensor

open scoped Matrix Kronecker ComplexOrder MatrixOrder BigOperators NNReal ENNReal
open Matrix

namespace MPSTensor

variable {d D b : ℕ}

/-! ### The overlap after the partial isometry -/

/-- **The overlap after `V^{⊗M}`.** For any tensor `A` and any vector `F` on the bond pairs of
`M` sites, `V^{⊗M} F` has overlap `⟨F|φ_M(P)⟩` with the periodic state of `A` on `N = qM`
sites, where `V P` is the polar decomposition of the `q`-site blocked tensor and `φ_M(P)` is the
periodic state of the positive part read as a tensor. The source uses `V†V = Π` and `Π P = P`
(arXiv:2307.01696, Supplemental Material, "Proof of Lemma 1 and extension to non-normal
tensors"); no injectivity is needed. -/
theorem sum_star_piKronecker_polarIso_mulVec_mul_mpv (A : MPSTensor d D) (q M : ℕ)
    (F : (Fin M → Fin D × Fin D) → ℂ) :
    ∑ τ, star (((Matrix.piKronecker fun _ : Fin M ↦ (Matrix.polarIso (physicalMatrix (Kraus.block A
        q)))) *ᵥ F) τ) *
        mpv A (Kraus.blockConfigEquiv (Fin d) M q τ) =
      ∑ c, star (F c) *
        mpv (polarPosTensor (Kraus.block A q)) fun k => (virtualPairEquiv D).symm (c k) := by
  set Bq := Kraus.block A q
  set V := Matrix.polarIso (physicalMatrix Bq)
  set e : (Fin M → Fin (D * D)) ≃ (Fin M → Fin D × Fin D) :=
    Equiv.piCongrRight fun _ => virtualPairEquiv D
  set m : (Fin M → Fin D × Fin D) → ℂ := fun c => mpv (polarPosTensor Bq) (e.symm c)
  have hT : ∀ τ, mpv A (Kraus.blockConfigEquiv (Fin d) M q τ) =
      ((Matrix.piKronecker fun _ : Fin M ↦ V) *ᵥ m) τ := by
    intro τ
    rw [mpv_blockConfigEquiv_eq_sum_polar]
    simp only [mulVec, dotProduct, Matrix.piKronecker, of_apply, m]
    exact Fintype.sum_equiv e _ _ fun τ' => by
      simp [e, polarIsoMatrix, V, Bq]
  have hfixP : (Matrix.piKronecker fun _ : Fin M ↦ (Vᴴ * V)) *ᵥ m = m := by
    funext c
    have h : mpv (rotatePhysical (polarSupportMatrix Bq) (polarPosTensor Bq)) (e.symm c) =
        mpv (polarPosTensor Bq) (e.symm c) := by rw [rotatePhysical_polarSupportMatrix]
    rw [mpv_rotatePhysical] at h
    change _ = mpv (polarPosTensor Bq) (e.symm c)
    rw [← h, Matrix.conjTranspose_polarIso_mul_polarIso]
    simp only [mulVec, dotProduct, Matrix.piKronecker, of_apply, m]
    refine (Fintype.sum_equiv e.symm _ _ fun c' => ?_)
    simp [e, polarSupportMatrix, Bq]
  simp only [hT]
  rw [Matrix.sum_star_piKronecker_mulVec_mul, hfixP]
  rfl

/-- **Normalizing a short vector does not decrease an overlap.** If `∑_τ |v_τ|² ≤ 1` and `t ≥ 0`,
then `t⁻¹ |⟨v|w⟩| ≤ |(‖v‖⁻¹ t⁻¹) ⟨v|w⟩|`: the approximating vector `V^{⊗M} ∑ⱼ αⱼ |Ω_j⟩` has norm at
most one because `V^{⊗M}` does not increase norms, so normalizing it can only increase its
overlap with the target (arXiv:2307.01696, Supplemental Material, proof of Lemma 1'(ii)). -/
theorem inv_mul_norm_le_norm_of_sum_norm_sq_le_one {ι : Type*} [Fintype ι] (v w : ι → ℂ)
    (hv : ∑ τ, ‖v τ‖ ^ 2 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    t⁻¹ * ‖∑ τ, star (v τ) * w τ‖ ≤
      ‖((Real.sqrt (∑ τ, ‖v τ‖ ^ 2) : ℂ)⁻¹ * (t : ℂ)⁻¹) * ∑ τ, star (v τ) * w τ‖ := by
  set num := ∑ τ, star (v τ) * w τ
  rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg ht]
  rcases (Real.sqrt_nonneg (∑ τ, ‖v τ‖ ^ 2)).lt_or_eq with hpos' | hzero
  · have hle : Real.sqrt (∑ τ, ‖v τ‖ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr hv
    have h1 : 1 ≤ (Real.sqrt (∑ τ, ‖v τ‖ ^ 2))⁻¹ := one_le_inv₀ hpos' |>.2 hle
    have h2 : 0 ≤ t⁻¹ * ‖num‖ := by positivity
    nlinarith
  · have hv0 : ∀ τ, v τ = 0 := by
      have hsum : ∑ τ, ‖v τ‖ ^ 2 = 0 := by
        have := Real.sqrt_eq_zero'.1 hzero.symm
        linarith [Finset.sum_nonneg fun τ (_ : τ ∈ Finset.univ) => sq_nonneg ‖v τ‖]
      intro τ
      have := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ => sq_nonneg ‖v τ‖).1 hsum τ
        (Finset.mem_univ τ)
      simpa using this
    have : num = 0 := Finset.sum_eq_zero fun τ _ => by rw [hv0 τ, star_zero, zero_mul]
    rw [this, norm_zero, mul_zero]
    positivity

/-! ### An elementary estimate -/

/-- If `‖S - 1‖ ≤ δ` and `|t² - 1| ≤ η` with `t ≥ 0`, then `1 - ‖S‖ / t ≤ δ + η`. This combines
the normalized overlap `S` and the normalized norm `t` in the triangle inequality of
arXiv:2307.01696, Supplemental Material, proof of Lemma 1'(ii). -/
theorem one_sub_norm_div_le_of_norm_sub_le {S : ℂ} {t δ η : ℝ} (ht : 0 ≤ t)
    (hS : ‖S - 1‖ ≤ δ) (hT : |t ^ 2 - 1| ≤ η) : 1 - ‖S‖ / t ≤ δ + η := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hS
  have hη : 0 ≤ η := (abs_nonneg _).trans hT
  have hnn : 0 ≤ ‖S‖ / t := by positivity
  rcases le_or_gt 1 (δ + η) with h | h
  · linarith
  have ht2 := abs_le.1 hT
  have htpos : 0 < t := by
    rcases ht.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at ht2; linarith [ht2.1]
  have hS' : 1 - δ ≤ ‖S‖ := by
    have := norm_sub_norm_le (1 : ℂ) S
    rw [norm_sub_rev, norm_one] at this
    linarith
  have hw2 : 2 * t ≤ 1 + t ^ 2 := by linarith [sq_nonneg (1 - t)]
  have hwle : t ≤ 1 + η / 2 := by linarith [ht2.2]
  have : 1 - δ - η ≤ ‖S‖ / t := by
    rw [le_div_iff₀ htpos]
    nlinarith only [hδ, ht2, hS',
      mul_le_mul_of_nonneg_right hwle (by linarith : (0 : ℝ) ≤ 1 - δ - η)]
  linarith

end MPSTensor
