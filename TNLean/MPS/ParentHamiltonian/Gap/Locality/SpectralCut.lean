/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.Algebra.HilbertSchmidt
public import TNLean.MPS.ParentHamiltonian.Gap.LevelCount

/-!
# A double commutator detects a spectral cut

If two nonempty parts of a Hermitian spectrum are separated by `δ`,
the commutator with the lower spectral projection extracts precisely
the off-diagonal blocks. Commuting with the Hamiltonian amplifies the
Hilbert–Schmidt norm on these blocks by at least `δ`.
-/

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]
  {H : Matrix m m ℂ} {a δ : ℝ}

/-- Unitary conjugation preserves the Hilbert–Schmidt norm. -/
theorem hsNorm_conjStarAlgAut (U : unitary (Matrix m m ℂ)) (A : Matrix m m ℂ) :
    hsNorm (Unitary.conjStarAlgAut ℂ (Matrix m m ℂ) U A) = hsNorm A := by
  rw [Unitary.conjStarAlgAut_apply, hsNorm_mul_unitary (Unitary.star_mem U.prop),
    hsNorm_unitary_mul U.prop]

/-- A nontrivial separation of the spectrum, allowing arbitrary
multiplicities and any number of levels on either side. -/
structure IsHermitian.SpectralCut (hH : H.IsHermitian) (a δ : ℝ) : Prop where
  below : ∃ i, hH.eigenvalues i ≤ a
  above : ∃ j, a < hH.eigenvalues j
  separated : ∀ i, a < hH.eigenvalues i → a + δ ≤ hH.eigenvalues i

private theorem hsNorm_commutator_diagonal (d : m → ℝ) (p : m → ℂ) (A : Matrix m m ℂ)
    (hδ : 0 ≤ δ) (hd : ∀ i j, p i ≠ p j → δ ≤ |d i - d j|) :
    let B := diagonal (fun i ↦ (d i : ℂ)) * A - A * diagonal (fun i ↦ (d i : ℂ))
    δ * hsNorm (diagonal p * A - A * diagonal p) ≤
      hsNorm (diagonal p * B - B * diagonal p) := by
  intro B
  apply (sq_le_sq₀ (mul_nonneg hδ (hsNorm_nonneg _)) (hsNorm_nonneg _)).mp
  rw [mul_pow, hsNorm_sq_eq_sum, hsNorm_sq_eq_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal]
  have he : p i * B i j - B i j * p j =
      ((d i - d j : ℝ) : ℂ) * (p i * A i j - A i j * p j) := by
    simp only [B, Matrix.sub_apply, diagonal_mul, mul_diagonal, Complex.ofReal_sub]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  by_cases hij : p i = p j
  · simp [hij, mul_comm (p j)]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ (hd i j hij) 2) (sq_nonneg _)

/-- A nontrivial cut produces an observable whose commutators satisfy
the gap inequality. The witness is the lower spectral projection. -/
theorem IsHermitian.SpectralCut.exists_commutator_bound {hH : H.IsHermitian}
    (h : hH.SpectralCut a δ) (hδ : 0 ≤ δ) :
    ∃ P : Matrix m m ℂ, (∃ B, ¬Commute P B) ∧
      ∀ A, δ * hsNorm (P * A - A * P) ≤
        hsNorm (P * (H * A - A * H) - (H * A - A * H) * P) := by
  let e := Unitary.conjStarAlgAut ℂ (Matrix m m ℂ) (star hH.eigenvectorUnitary)
  let p (i : m) : ℂ := if hH.eigenvalues i ≤ a then 1 else 0
  have he (A : Matrix m m ℂ) : hsNorm (e A) = hsNorm A :=
    hsNorm_conjStarAlgAut _ _
  refine ⟨e.symm (diagonal p), ?_, fun A ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h.below
    obtain ⟨j, hj⟩ := h.above
    refine ⟨e.symm (single i j 1), fun hc ↦ ?_⟩
    have ht := congrArg e hc.eq
    rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply] at ht
    have hm := congrArg (fun M ↦ M i j) ht
    simp [mul_diagonal, p, hi, hj.not_ge] at hm
  · have hdiag : e H = diagonal (fun i ↦ (hH.eigenvalues i : ℂ)) :=
      hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [← he (_ - _), ← he (e.symm _ * (_ - _) - _)]
    simp only [map_sub, map_mul, e.apply_symm_apply, hdiag]
    apply hsNorm_commutator_diagonal hH.eigenvalues p (e A) hδ
    intro i j hij
    rcases le_or_gt (hH.eigenvalues i) a with hi | hi <;>
      rcases le_or_gt (hH.eigenvalues j) a with hj | hj
    · simp [p, hi, hj] at hij
    · exact le_trans (by linarith [h.separated j hj]) (neg_le_abs _)
    · exact le_trans (by linarith [h.separated i hi]) (le_abs_self _)
    · simp [p, hi.not_ge, hj.not_ge] at hij

end Matrix

/-- A ground-state gap is a spectral cut whenever there are excited states. -/
theorem ManyBody.IsGapped.spectralCut {m : Type*} [Fintype m] [DecidableEq m]
    {H : Matrix m m ℂ} {E δ : ℝ} (hg : IsGapped H E δ) (hH : H.IsHermitian)
    (hδ : 0 < δ) (ht : groundSpace H E ≠ ⊤) : hH.SpectralCut E δ := by
  obtain ⟨hne, hs⟩ := (isGapped_iff_eigenvalues hH).mp hg
  obtain ⟨i, hi⟩ := (groundSpace_ne_bot_iff_exists_eigenvalue hH E).mp hne
  refine ⟨⟨i, hi.le⟩, ?_, fun j hj ↦ (hs j).resolve_left hj.ne'⟩
  by_contra! h
  have hall (j : m) : hH.eigenvalues j = E :=
    (hs j).resolve_right (by linarith [h j])
  have hh := Submodule.finrank_lt ht
  simp [finrank_groundSpace_eq_card hH, hall, finrank_euclideanSpace] at hh
