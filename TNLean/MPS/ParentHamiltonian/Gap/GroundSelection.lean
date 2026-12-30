/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import QICLean.ManyBody.Hamiltonian.KernelGap
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Selecting a subspace of a degenerate ground space

Suppose `A` has gap `γ` at zero and `H ≥ A`. The old ground space
is covered by a prescribed eigenspace at `E` and eigenspaces of `H`
above `E + δ`. Then `H` has precisely the prescribed ground space and
gap at least `δ` whenever `E + δ ≤ γ`. No simultaneous diagonalization
of the two operators on the full space is required.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n] {A H : Matrix n n ℂ}
  {γ E δ : ℝ} {U : Submodule ℂ (EuclideanSpace ℂ n)}

private theorem orthogonal_levels (hH : H.IsHermitian) {μ ν : ℝ} (hne : μ ≠ ν)
    {x : EuclideanSpace ℂ n} (hx : x ∈ groundSpace H ν) : x ∈ (groundSpace H μ)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro y hy
  exact (isSymmetric_toEuclideanLin_iff.mpr hH).orthogonalFamily_eigenspaces.pairwise
    (Complex.ofReal_injective.ne hne) hy _ hx

private theorem le_energy_of_le (hA : A.IsHermitian) (hg : IsGapped A 0 γ)
    (hle : A ≤ H) {x : EuclideanSpace ℂ n} {μ : ℝ} (hx : x ∈ groundSpace H μ)
    (hne : x ≠ 0) (hk : x ∈ (groundSpace A 0)ᗮ) : γ ≤ μ := by
  rw [groundSpace_zero] at hk
  have h := hg.mul_norm_sq_le_re_inner hA hk
  have hb : (H - A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hle)
  have hp := (isPositive_toEuclideanLin_iff.mpr hb).re_inner_nonneg_right x
  have he : toEuclideanLin H x = (μ : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
  rw [RCLike.re_eq_complex_re, map_sub, LinearMap.sub_apply, inner_sub_right, he, inner_smul_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.sub_re,
    Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re] at hp
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))
  linarith only [h, hp]

/-- **Selecting ground sectors.** A positive perturbation separates
the desired subspace with the stated gap, provided it lifts all other
old ground sectors above the target window. -/
theorem IsGapped.select_groundSpace (hg : IsGapped A 0 γ) (hA : A.IsHermitian)
    (hH : H.IsHermitian) (hle : A ≤ H) (hδ : 0 < δ) (hγ : E + δ ≤ γ)
    (hU : U ≠ ⊥) (he : U ≤ groundSpace H E)
    (hspan : groundSpace A 0 ≤ U ⊔ ⨆ r : Set.Ici (E + δ), groundSpace H r.val) :
    IsGapped H E δ ∧ groundSpace H E = U := by
  have hl {x : EuclideanSpace ℂ n} {μ : ℝ} (hx : x ∈ groundSpace H μ) (hne : x ≠ 0)
      (ho : x ∈ Uᗮ) : E + δ ≤ μ := by
    by_contra! ht
    apply (not_le_of_gt ht)
    refine hγ.trans (le_energy_of_le hA hg hle hx hne ?_)
    rw [← Submodule.span_singleton_le_iff_mem, Submodule.le_orthogonal_iff_le_orthogonal]
    refine hspan.trans (sup_le ?_ (iSup_le fun r ↦ ?_))
    · rw [Submodule.le_orthogonal_iff_le_orthogonal, Submodule.span_singleton_le_iff_mem]
      exact ho
    · rw [Submodule.le_orthogonal_iff_le_orthogonal, Submodule.span_singleton_le_iff_mem]
      exact orthogonal_levels hH (ht.trans_le r.property).ne' hx
  have hker : groundSpace H E = U := by
    refine le_antisymm (fun x hx ↦ ?_) he
    have hz : x - U.starProjection x = 0 := by
      by_contra h
      have := hl ((groundSpace H E).sub_mem hx (he (U.starProjection_apply_mem x))) h
        (U.sub_starProjection_mem_orthogonal x)
      linarith
    exact (sub_eq_zero.mp hz).symm ▸ U.starProjection_apply_mem x
  refine ⟨(isGapped_iff_eigenvalues hH).mpr ⟨by rwa [hker], fun k ↦ ?_⟩, hker⟩
  by_cases h : hH.eigenvalues k = E
  · exact Or.inl h
  have hx := eigenvectorBasis_mem_groundSpace hH (k := k) rfl
  exact Or.inr (hl hx (hH.eigenvectorBasis.orthonormal.ne_zero k)
    (Submodule.orthogonal_le he (orthogonal_levels hH (Ne.symm h) hx)))

end ManyBody
