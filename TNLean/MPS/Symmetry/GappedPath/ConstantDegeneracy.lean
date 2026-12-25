/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Interaction.GappedInteractionPath
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Topology.LocallyConstant.Basic
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.Spectral.LowEnergy.HierarchyEnergy

/-!
# The ground state degeneracy along a gapped path

Along a continuous path of Hermitian matrices whose gap above the ground space is bounded below,
the dimension of the ground space does not change. For a ring of `N` sites this is the reason why
gapped phases with different ground state degeneracies are different.

## References

* Schuch, Pérez-García and Cirac, arXiv:1010.3732, lines 803–805.
-/

public section

open Matrix InnerProductSpace
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace ManyBody

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The energy of a vector orthogonal to the ground space is at least the ground energy plus the
gap. -/
private theorem IsGapped.le_re_inner_of_mem_orthogonal {H : Matrix n n ℂ} {E Δ : ℝ}
    (hH : H.IsHermitian) (h : IsGapped H E Δ) {v : EuclideanSpace ℂ n}
    (hv : v ∈ (groundSpace H E)ᗮ) :
    (E + Δ) * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin H v⟫_ℂ).re := by
  let b := hH.eigenvectorBasis
  have hb (k : n) : ⟪b k, toEuclideanLin H v⟫_ℂ = hH.eigenvalues k * ⟪b k, v⟫_ℂ := by
    rw [← isSymmetric_toEuclideanLin_iff.mpr hH, show toEuclideanLin H (b k) =
        ((hH.eigenvalues k : ℝ) : ℂ) • b k from WithLp.ofLp_injective 2
          (by simpa [Complex.coe_smul] using hH.mulVec_eigenvectorBasis k),
      inner_smul_left, Complex.conj_ofReal]
  rw [← b.sum_inner_mul_inner, Complex.re_sum, ← b.sum_sq_norm_inner_right v, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have he : (⟪v, b k⟫_ℂ * ⟪b k, toEuclideanLin H v⟫_ℂ).re =
      hH.eigenvalues k * ‖⟪b k, v⟫_ℂ‖ ^ 2 := by
    rw [hb, ← inner_conj_symm v (b k), mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [he]
  rcases ((isGapped_iff_eigenvalues hH).mp h).2 k with hk | hk
  · have : ⟪b k, v⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hv _ (eigenvectorBasis_mem_groundSpace hH hk)
    simp [this]
  · exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)

/-- The least energy over all vectors is the ground energy. -/
private theorem IsGapped.ground_le_re_inner {H : Matrix n n ℂ} {E Δ : ℝ} (hH : H.IsHermitian)
    (h : IsGapped H E Δ) (hΔ : 0 ≤ Δ) (v : EuclideanSpace ℂ n) :
    E * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin H v⟫_ℂ).re := by
  have h1 : 0 ≤ (⟪v, toEuclideanLin (H - (E : ℂ) • 1) v⟫_ℂ).re :=
    (isPositive_toEuclideanLin_iff.mpr (h.posSemidef_sub_ground hH hΔ)).re_inner_nonneg_right v
  have h2 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [map_sub, map_smul, toLpLin_one, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
    h2] at h1
  linarith

private theorem re_inner_of_mem_groundSpace {H : Matrix n n ℂ} {E : ℝ} {v : EuclideanSpace ℂ n}
    (hv : v ∈ groundSpace H E) : (⟪v, toEuclideanLin H v⟫_ℂ).re = E * ‖v‖ ^ 2 := by
  have h : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [mem_groundSpace_iff.mp hv, inner_smul_right, Complex.re_ofReal_mul, h]

private theorem re_inner_le_add (H K : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    (⟪v, toEuclideanLin H v⟫_ℂ).re ≤ (⟪v, toEuclideanLin K v⟫_ℂ).re + ‖H - K‖ * ‖v‖ ^ 2 := by
  linarith [(abs_le.mp (Matrix.abs_re_inner_sub_le_norm_sub H K v)).2]

/-- Two Hermitian matrices with gap `Δ` at distance less than `Δ / 2` have ground spaces of the same
dimension: one inequality. -/
private theorem finrank_groundSpace_le {H K : Matrix n n ℂ} {E F Δ : ℝ} (hK : K.IsHermitian)
    (hHgap : IsGapped H E Δ) (hKgap : IsGapped K F Δ) (hH : H.IsHermitian) (hΔ : 0 < Δ)
    (hd : ‖H - K‖ < Δ / 2) :
    Module.finrank ℂ (groundSpace H E) ≤ Module.finrank ℂ (groundSpace K F) := by
  obtain ⟨w, hw, hw0⟩ := (groundSpace K F).ne_bot_iff.mp hKgap.1
  have hEF : E ≤ F + ‖H - K‖ := by
    have h1 := (hHgap.ground_le_re_inner hH hΔ.le w).trans (re_inner_le_add H K w)
    rw [re_inner_of_mem_groundSpace hw, ← add_mul] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  let f : groundSpace H E →ₗ[ℂ] groundSpace K F :=
    (groundSpace K F).orthogonalProjectionOnto.toLinearMap ∘ₗ (groundSpace H E).subtype
  refine LinearMap.finrank_le_finrank_of_injective (f := f)
    ((injective_iff_map_eq_zero f).mpr fun v hv ↦ ?_)
  have hv' : (v : EuclideanSpace ℂ n) ∈ (groundSpace K F)ᗮ :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hv
  by_contra hv0
  have h1 := (hKgap.le_re_inner_of_mem_orthogonal hK hv').trans
    (re_inner_le_add K H v)
  rw [re_inner_of_mem_groundSpace v.property, ← add_mul, norm_sub_rev] at h1
  have := le_of_mul_le_mul_right h1 (by
    have : (v : EuclideanSpace ℂ n) ≠ 0 := by simpa using hv0
    positivity)
  linarith

/-- The ground energy of a Hermitian matrix with a gap is determined by the matrix. -/
private theorem IsGapped.energy_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) {E E' Δ Δ' : ℝ}
    (h : IsGapped H E Δ) (h' : IsGapped H E' Δ') (hΔ : 0 ≤ Δ) (hΔ' : 0 ≤ Δ') : E = E' := by
  have key {E E' Δ Δ' : ℝ} (h : IsGapped H E Δ) (h' : IsGapped H E' Δ') (hΔ : 0 ≤ Δ) :
      E ≤ E' := by
    obtain ⟨w, hw, hw0⟩ := (groundSpace H E').ne_bot_iff.mp h'.1
    exact le_of_mul_le_mul_right
      ((h.ground_le_re_inner hH hΔ w).trans_eq (re_inner_of_mem_groundSpace hw)) (by positivity)
  exact (key h h' hΔ).antisymm (key h' h hΔ')

/-- **The ground state degeneracy is constant along a gapped path.** Let `H t` be Hermitian
matrices depending continuously on `t` in a connected space, each with a gap at least `Δ > 0` above
its ground energy `E t`. Then all ground spaces have the same dimension. The ground energies are not
assumed to be continuous. Source: arXiv:1010.3732, lines 803–805. -/
theorem finrank_groundSpace_eq_of_isGapped_path {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] {H : T → Matrix n n ℂ} (hcont : Continuous H)
    (hH : ∀ t, (H t).IsHermitian) {E : T → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t, IsGapped (H t) (E t) Δ) (s t : T) :
    Module.finrank ℂ (groundSpace (H s) (E s)) = Module.finrank ℂ (groundSpace (H t) (E t)) := by
  refine ((IsLocallyConstant.iff_eventually_eq
    fun t ↦ Module.finrank ℂ (groundSpace (H t) (E t))).mpr fun a ↦ ?_
      ).apply_eq_of_preconnectedSpace s t
  filter_upwards [Metric.continuous_iff'.mp hcont a (Δ / 2) (half_pos hΔ)] with b hb
  rw [dist_eq_norm] at hb
  exact (finrank_groundSpace_le (hH a) (hgap b) (hgap a) (hH b) hΔ hb).antisymm
    (finrank_groundSpace_le (hH b) (hgap a) (hgap b) (hH a) hΔ (norm_sub_rev (H b) (H a) ▸ hb))

end ManyBody

namespace MPSTensor.GappedInteractionPath

open ManyBody

/-- **Phases with different ground state degeneracies are different.** If a gapped path joins two
interactions, their Hamiltonians on each ring of `N ≥ 2` sites have ground spaces of the same
dimension. Source: arXiv:1010.3732, lines 803–805. -/
theorem finrank_groundSpace_eq {d : ℕ} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : GappedInteractionPath h₀ h₁) {N : ℕ} [NeZero N] (hN : 2 ≤ N) {E₀ E₁ Δ₀ Δ₁ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hΔ₁ : 0 < Δ₁)
    (hgap₀ : IsGapped (Interaction.translationInvariant N h₀).hamiltonian E₀ Δ₀)
    (hgap₁ : IsGapped (Interaction.translationInvariant N h₁).hamiltonian E₁ Δ₁) :
    Module.finrank ℂ (ManyBody.groundSpace (Interaction.translationInvariant N h₀).hamiltonian E₀) =
      Module.finrank ℂ
        (ManyBody.groundSpace (Interaction.translationInvariant N h₁).hamiltonian E₁) := by
  obtain ⟨δ, hδ, hgap⟩ := P.gap
  choose E hE using fun s : unitInterval ↦ hgap s s.property N hN
  have hH (s : unitInterval) := Interaction.isHermitian_hamiltonian
    (Interaction.isHermitian_translationInvariant_term (N := N) (P.hermitian s s.property))
  have e₀ : P.interaction ((0 : unitInterval) : ℝ) = h₀ := P.interaction_zero
  have e₁ : P.interaction ((1 : unitInterval) : ℝ) = h₁ := P.interaction_one
  have h : Module.finrank ℂ (ManyBody.groundSpace
        (Interaction.translationInvariant N (P.interaction (0 : unitInterval))).hamiltonian
          (E 0)) =
      Module.finrank ℂ (ManyBody.groundSpace
        (Interaction.translationInvariant N (P.interaction (1 : unitInterval))).hamiltonian
          (E 1)) :=
    finrank_groundSpace_eq_of_isGapped_path
      ((Interaction.continuous_hamiltonian_translationInvariant 2 N).comp P.continuous.domRestrict)
      hH hδ hE 0 1
  rw [(hE 0).energy_eq (hH 0) (e₀.symm ▸ hgap₀) hδ.le hΔ₀.le,
    (hE 1).energy_eq (hH 1) (e₁.symm ▸ hgap₁) hδ.le hΔ₁.le, e₀, e₁] at h
  exact h

end MPSTensor.GappedInteractionPath
