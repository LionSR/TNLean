/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.Operator.Interaction.GappedInteractionPath
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Topology.Connected.Clopen
import QICLean.ManyBody.Hamiltonian.LocalTermTranslates
import QICLean.Spectral.LowEnergy.HierarchyEnergy

/-!
# The ground state degeneracy along a gapped path

Along a continuous path of Hermitian matrices whose gap above the ground space is bounded below,
the dimension of the ground space does not change. For a ring of `N` sites this is the reason why
gapped phases with different ground state degeneracies are different. The ground spaces are moreover
isomorphic by a map that commutes with all conserved quantities, so a symmetry acts on them by
equivalent representations.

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

/-- For two Hermitian matrices with gap `Δ` at distance less than `Δ / 2`, the projection onto one
ground space is injective on the other. -/
private theorem injective_projection_groundSpace {H K : Matrix n n ℂ} {E F Δ : ℝ}
    (hK : K.IsHermitian) (hHgap : IsGapped H E Δ) (hKgap : IsGapped K F Δ) (hH : H.IsHermitian)
    (hΔ : 0 < Δ) (hd : ‖H - K‖ < Δ / 2) :
    Function.Injective ((groundSpace K F).orthogonalProjectionOnto.toLinearMap ∘ₗ
      (groundSpace H E).subtype) := by
  obtain ⟨w, hw, hw0⟩ := (groundSpace K F).ne_bot_iff.mp hKgap.1
  have hEF : E ≤ F + ‖H - K‖ := by
    have h1 := (hHgap.ground_le_re_inner hH hΔ.le w).trans (re_inner_le_add H K w)
    rw [re_inner_of_mem_groundSpace hw, ← add_mul] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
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

/-- The matrices that commute with `H` leave its ground space invariant. -/
private theorem toEuclideanLin_mem_groundSpace {H W : Matrix n n ℂ} {E : ℝ} (hW : Commute H W)
    {v : EuclideanSpace ℂ n} (hv : v ∈ groundSpace H E) :
    toEuclideanLin W v ∈ groundSpace H E := by
  rw [mem_groundSpace_iff] at hv ⊢
  rw [← LinearMap.comp_apply, ← toLpLin_mul_same, hW.eq, toLpLin_mul_same, LinearMap.comp_apply, hv,
    map_smul]

/-- Two Hermitian matrices with gap `Δ` at distance less than `Δ / 2` have isomorphic ground spaces,
and the isomorphism commutes with every matrix that commutes with both. -/
private theorem exists_equiv_groundSpace {H K : Matrix n n ℂ} {E F Δ : ℝ} (hK : K.IsHermitian)
    (hHgap : IsGapped H E Δ) (hKgap : IsGapped K F Δ) (hH : H.IsHermitian) (hΔ : 0 < Δ)
    (hd : ‖H - K‖ < Δ / 2) :
    ∃ f : groundSpace H E ≃ₗ[ℂ] groundSpace K F, ∀ W : Matrix n n ℂ, Commute H W → Commute K W →
      ∀ v v' : groundSpace H E, toEuclideanLin W v = v' → toEuclideanLin W (f v) = f v' := by
  have hinj := injective_projection_groundSpace hK hHgap hKgap hH hΔ hd
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq _ hinj
    ((LinearMap.finrank_le_finrank_of_injective hinj).antisymm
      (LinearMap.finrank_le_finrank_of_injective
        (injective_projection_groundSpace hH hKgap hHgap hK hΔ (norm_sub_rev H K ▸ hd)))),
    fun W hHW hKW v v' hv ↦ ?_⟩
  have hKW' : Commute K Wᴴ := by
    simpa [Commute, SemiconjBy, hK.eq, eq_comm] using congrArg conjTranspose hKW.eq
  change toEuclideanLin W ((groundSpace K F).orthogonalProjectionOnto (v : EuclideanSpace ℂ n)) =
    ((groundSpace K F).orthogonalProjectionOnto (v' : EuclideanSpace ℂ n) : EuclideanSpace ℂ n)
  rw [← hv]
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (toEuclideanLin_mem_groundSpace hKW (Subtype.property _)) fun w hw ↦ ?_).symm
  rw [← map_sub, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
  exact Submodule.starProjection_inner_eq_zero _ _ (toEuclideanLin_mem_groundSpace hKW' hw)

/-- The ground energy of a Hermitian matrix with a gap is determined by the matrix. -/
private theorem IsGapped.energy_eq {H : Matrix n n ℂ} (hH : H.IsHermitian) {E E' Δ Δ' : ℝ}
    (h : IsGapped H E Δ) (h' : IsGapped H E' Δ') (hΔ : 0 ≤ Δ) (hΔ' : 0 ≤ Δ') : E = E' := by
  have key {E E' Δ Δ' : ℝ} (h : IsGapped H E Δ) (h' : IsGapped H E' Δ') (hΔ : 0 ≤ Δ) :
      E ≤ E' := by
    obtain ⟨w, hw, hw0⟩ := (groundSpace H E').ne_bot_iff.mp h'.1
    exact le_of_mul_le_mul_right
      ((h.ground_le_re_inner hH hΔ w).trans_eq (re_inner_of_mem_groundSpace hw)) (by positivity)
  exact (key h h' hΔ).antisymm (key h' h hΔ')

/-- **The conserved quantities act in the same way on all ground spaces of a gapped path.** Let
`H t` be Hermitian matrices depending continuously on `t` in a connected space, each with a gap at
least `Δ > 0` above its ground energy `E t`. Then any two ground spaces are isomorphic, by an
isomorphism that commutes with every matrix that commutes with all `H t`. For a symmetry group, the
ground spaces are equivalent representations. The ground energies are not assumed to be
continuous. -/
theorem exists_equiv_groundSpace_of_isGapped_path {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] {H : T → Matrix n n ℂ} (hcont : Continuous H)
    (hH : ∀ t, (H t).IsHermitian) {E : T → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t, IsGapped (H t) (E t) Δ) (s t : T) :
    ∃ f : groundSpace (H s) (E s) ≃ₗ[ℂ] groundSpace (H t) (E t),
      ∀ W : Matrix n n ℂ, (∀ r, Commute (H r) W) →
        ∀ v v' : groundSpace (H s) (E s), toEuclideanLin W v = v' →
          toEuclideanLin W (f v) = f v' := by
  refine PreconnectedSpace.induction₂' (fun s t ↦
    ∃ f : groundSpace (H s) (E s) ≃ₗ[ℂ] groundSpace (H t) (E t),
      ∀ W : Matrix n n ℂ, (∀ r, Commute (H r) W) →
        ∀ v v' : groundSpace (H s) (E s), toEuclideanLin W v = v' →
          toEuclideanLin W (f v) = f v') (fun a ↦ ?_) ⟨fun a b c ⟨f, hf⟩ ⟨g, hg⟩ ↦
    ⟨f.trans g, fun W hW v v' hv ↦ hg W hW _ _ (hf W hW v v' hv)⟩⟩ s t
  filter_upwards [Metric.continuous_iff'.mp hcont a (Δ / 2) (half_pos hΔ)] with b hb
  rw [dist_eq_norm] at hb
  obtain ⟨f, hf⟩ := exists_equiv_groundSpace (hH b) (hgap a) (hgap b) (hH a) hΔ
    (norm_sub_rev (H b) (H a) ▸ hb)
  obtain ⟨g, hg⟩ := exists_equiv_groundSpace (hH a) (hgap b) (hgap a) (hH b) hΔ hb
  exact ⟨⟨f, fun W hW ↦ hf W (hW a) (hW b)⟩, ⟨g, fun W hW ↦ hg W (hW b) (hW a)⟩⟩

/-- **The ground state degeneracy is constant along a gapped path.** Source: arXiv:1010.3732,
lines 803–805. -/
theorem finrank_groundSpace_eq_of_isGapped_path {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] {H : T → Matrix n n ℂ} (hcont : Continuous H)
    (hH : ∀ t, (H t).IsHermitian) {E : T → ℝ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ t, IsGapped (H t) (E t) Δ) (s t : T) :
    Module.finrank ℂ (groundSpace (H s) (E s)) = Module.finrank ℂ (groundSpace (H t) (E t)) :=
  (exists_equiv_groundSpace_of_isGapped_path hcont hH hΔ hgap s t).choose.finrank_eq

end ManyBody

namespace MPSTensor.GappedInteractionPath

open ManyBody

/-- **The symmetry acts in the same way on the ground spaces at the two ends.** If a gapped path
joins two interactions, the ground spaces of their Hamiltonians on each ring of `N ≥ 2` sites are
isomorphic, by an isomorphism that commutes with every matrix that commutes with all Hamiltonians
of the path. -/
theorem exists_equiv_groundSpace {d : ℕ} {h₀ h₁ : MPOTensor.ChainOperator d 2}
    (P : GappedInteractionPath h₀ h₁) {N : ℕ} [NeZero N] (hN : 2 ≤ N) {E₀ E₁ Δ₀ Δ₁ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hΔ₁ : 0 < Δ₁)
    (hgap₀ : IsGapped (Interaction.translationInvariant N h₀).hamiltonian E₀ Δ₀)
    (hgap₁ : IsGapped (Interaction.translationInvariant N h₁).hamiltonian E₁ Δ₁) :
    ∃ f : ManyBody.groundSpace (Interaction.translationInvariant N h₀).hamiltonian E₀ ≃ₗ[ℂ]
        ManyBody.groundSpace (Interaction.translationInvariant N h₁).hamiltonian E₁,
      ∀ W, (∀ γ ∈ Set.Icc (0 : ℝ) 1,
          Commute (Interaction.translationInvariant N (P.interaction γ)).hamiltonian W) →
        ∀ v v', toEuclideanLin W v.val = v'.val → toEuclideanLin W (f v).val = (f v').val := by
  obtain ⟨δ, hδ, hgap⟩ := P.gap
  choose E hE using fun s : unitInterval ↦ hgap s s.property N hN
  have hH (s : unitInterval) := Interaction.isHermitian_hamiltonian
    (Interaction.isHermitian_translationInvariant_term (N := N) (P.hermitian s s.property))
  have e₀ : P.interaction ((0 : unitInterval) : ℝ) = h₀ := P.interaction_zero
  have e₁ : P.interaction ((1 : unitInterval) : ℝ) = h₁ := P.interaction_one
  obtain ⟨f, hf⟩ := exists_equiv_groundSpace_of_isGapped_path
    (H := fun s : unitInterval ↦ (Interaction.translationInvariant N (P.interaction s)).hamiltonian)
    ((Interaction.continuous_hamiltonian_translationInvariant 2 N).comp P.continuous.domRestrict)
    hH hδ hE 0 1
  have h := (⟨f, fun W hW ↦ hf W fun r ↦ hW r r.property⟩ : ∃ f : ManyBody.groundSpace
      (Interaction.translationInvariant N (P.interaction (0 : unitInterval))).hamiltonian (E 0)
        ≃ₗ[ℂ] ManyBody.groundSpace
      (Interaction.translationInvariant N (P.interaction (1 : unitInterval))).hamiltonian (E 1),
      ∀ W, (∀ γ ∈ Set.Icc (0 : ℝ) 1,
          Commute (Interaction.translationInvariant N (P.interaction γ)).hamiltonian W) →
        ∀ v v', toEuclideanLin W v.val = v'.val → toEuclideanLin W (f v).val = (f v').val)
  rwa [(hE 0).energy_eq (hH 0) (e₀.symm ▸ hgap₀) hδ.le hΔ₀.le,
    (hE 1).energy_eq (hH 1) (e₁.symm ▸ hgap₁) hδ.le hΔ₁.le, e₀, e₁] at h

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
        (ManyBody.groundSpace (Interaction.translationInvariant N h₁).hamiltonian E₁) :=
  (P.exists_equiv_groundSpace hN hΔ₀ hΔ₁ hgap₀ hgap₁).choose.finrank_eq

end MPSTensor.GappedInteractionPath
