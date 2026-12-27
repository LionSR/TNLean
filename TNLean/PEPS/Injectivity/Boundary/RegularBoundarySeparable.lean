/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.PEPS.Injectivity.Boundary.RegularBoundaryNegativity
public import TNLean.PEPS.Injectivity.Boundary.RegularBoundarySymmetric

/-!
# Grouped separability is exactly PPT

On a matching label with degree greater than one the two terms in the
partial transpose are `s I + t SWAP`. The bound `t ≤ s` gives the positive
decomposition `(s-t) I + t (I+SWAP)`. A linear label already has trivial
swap. Different labels contribute only white noise. This proves separability
for the two groups of sites at any cut. Full separability is a separate issue.

## References

* M. and P. Horodecki, arXiv:quant-ph/9708015 (isotropic states).
* `docs/new-results/regular-boundary.md`.
-/

@[expose] public section

noncomputable section

open Matrix PermutationRepresentation Finset
open scoped Kronecker ComplexOrder MatrixOrder

namespace TNLean.PEPS.RegularBoundary

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {a b n : ℕ}

theorem label_projection (l : IrrepLabel G) : IsStarProjection (labelProj (regular G) l) :=
  ⟨labelProj_mul_self _ _, isHermitian_labelProj _ _⟩

private theorem separable_complement :
    separable (1 - ∑ l : IrrepLabel G, sector l) := by
  have he : 1 - ∑ l : IrrepLabel G, sector l =
      ∑ l : IrrepLabel G, labelProj (regular G) l ⊗ₖ (1 - labelProj (regular G) l) := by
    ext x y
    have hu : ∑ l : IrrepLabel G, labelProj (regular G) l x.1 y.1 =
        (1 : Matrix G G ℂ) x.1 y.1 := by rw [← Matrix.sum_apply, sum_labelProj]
    simp only [Matrix.sub_apply, Matrix.sum_apply, kroneckerMap_apply, sector, mul_sub,
      sum_sub_distrib, ← Finset.sum_mul, hu]
    by_cases h : x.1 = y.1 <;> simp [Matrix.one_apply, Prod.ext_iff, h]
  rw [he]
  exact separable_sum fun l => separable_prod (nonneg_iff_posSemidef.mp (label_projection l).nonneg)
    (nonneg_iff_posSemidef.mp (label_projection l).one_sub_nonneg)

theorem flipOp_eq_sector_of_dim_one (l : IrrepLabel G) (hd : l.dim = 1) :
    flipOp l = sector l := by
  have : Unique (Fin l.dim) := hd.symm ▸ (inferInstance : Unique (Fin 1))
  simp only [flipOp, sector, ← sum_matrixUnitOp_diag, Fintype.sum_unique]

private theorem separable_piece (l : IrrepLabel G) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h : 1 < l.dim → v ≤ l.dim / ((Fintype.card G : ℝ) + l.dim)) :
    separable ((1 - (v : ℂ)) • sector l +
      ((v : ℂ) * (Fintype.card G / (l.dim : ℂ))) • flipOp l) := by
  have hp := nonneg_iff_posSemidef.mp (label_projection l).nonneg
  have hs : separable (sector l) := separable_prod hp hp
  let t := v * (Fintype.card G / (l.dim : ℝ))
  have ht : 0 ≤ t := by unfold t; positivity
  have hc : (t : ℂ) = (v : ℂ) * (Fintype.card G / (l.dim : ℂ)) := by simp [t]
  rw [← hc, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  by_cases hd : 1 < l.dim
  · have hd' := l.dim_pos
    have hle : t ≤ 1 - v := by
      have hh := (le_div_iff₀ (by positivity)).mp (h hd)
      unfold t
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    have he := (hs.smul (sub_nonneg.mpr hle)).add ((separable_sector_add_flipOp l).smul ht)
    rw [Complex.ofReal_sub (1 - v) t, sub_smul, smul_add, ← add_assoc, sub_add_cancel] at he
    exact he
  · rw [flipOp_eq_sector_of_dim_one l (by have := l.dim_pos; omega)]
    exact (hs.smul (sub_nonneg.mpr hv')).add (hs.smul ht)

theorem separable_shifted {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h : ∀ l : IrrepLabel G, 1 < l.dim → v ≤ l.dim / ((Fintype.card G : ℝ) + l.dim)) :
    separable (shifted G v) := by
  have hs := (separable_complement (G := G)).smul (sub_nonneg.mpr hv')
  have he := hs.add (separable_sum fun l => separable_piece l hv hv' (h l))
  rw [Complex.ofReal_sub, Complex.ofReal_one, smul_sub, sum_add_distrib,
    ← Finset.smul_sum, ← add_assoc, sub_add_cancel, add_comm] at he
  rw [shifted, kernel_eq_sum, Finset.smul_sum]
  simp only [smul_smul]
  exact he

theorem separable_noisy_pair {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (h : ∀ l : IrrepLabel G, 1 < l.dim → v ≤ l.dim / ((Fintype.card G : ℝ) + l.dim)) :
    separable (noisy v (pair G)) := by
  have hs : separable (partialTransposeLeft (noisy v (pair G))) := by
    rw [partialTranspose_noisy_pair]
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using
      (separable_shifted hv hv' h).smul (by positivity : 0 ≤ (Fintype.card (G × G) : ℝ)⁻¹)
  simpa only [partialTransposeLeft_partialTransposeLeft] using hs.transpose

/-- Adding the two local spectator registers and undoing the two local
permutations preserves the product expansion. -/
theorem separable_cut_of_pair (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1))
    (v : ℝ) (hs : separable (noisy v (pair G))) : separable (noisy v (cut G e)) := by
  obtain ⟨ι, _, A, B, h, he⟩ := separable_iff.mp hs
  let ea := regularBoundaryRelativeEquiv (G := G) a
  let eb := regularBoundaryRelativeEquiv (G := G) b
  refine separable_iff.mpr ⟨ι, inferInstance,
    fun i => (A i ⊗ₖ mixed (Fin a → G)).submatrix ea ea,
    fun i => (B i ⊗ₖ mixed (Fin b → G)).submatrix eb eb,
    fun i => ⟨((h i).1.kronecker mixed_posSemidef).submatrix ea,
      ((h i).2.kronecker mixed_posSemidef).submatrix eb⟩, ?_⟩
  rw [noisy_cut, he, mixed_prod]
  ext ⟨x, y⟩ ⟨z, t⟩
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]
  exact sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _

/-- For this family the PPT condition is sufficient at every grouped cut. -/
theorem separable_noisy_cut_iff (e : Fin (n + 1) ≃ Fin (a + 1) ⊕ Fin (b + 1))
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    separable (noisy v (cut G e)) ↔ (partialTransposeLeft (noisy v (cut G e))).PosSemidef := by
  refine ⟨fun h => h.transpose.psd, fun h => ?_⟩
  exact separable_cut_of_pair e v (separable_noisy_pair hv hv' ((ppt_noisy_cut_iff e hv hv').mp h))

end TNLean.PEPS.RegularBoundary
