/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module


public import QICLean.ManyBody.Hamiltonian.GroundSpace
public import QICLean.Entropy.VonNeumann.MaximallyMixedSubspace
public import TNLean.MPS.AreaLaw.MixedProjector.GroundProjector
public import TNLean.MPS.AreaLaw.MixedProjector.IntervalApproximation
public import TNLean.MPS.AreaLaw.MixedProjector.BoundaryInformation
import QICLean.ManyBody.Entropy.MixedRegionEntropy
import QICLean.Spectral.Perturbation.GroundEnergyResidual
import QICLean.Spectral.Eigenvalue.MatrixSpectralDecomp

/-!
# Strict mutual-information area law in a gapped chain

The gap is above the entire ground space. There is no hypothesis of a
local gap, bounded multiplicity, or simultaneous minimization of the bonds.
The only state considered is the normalized projection onto that space.
-/

@[expose] public section

open Matrix Finset
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw.MixedProjector

open ManyBody
open scoped MatrixOrder

private theorem gap_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {E g : ℝ} (hg : 0 < g)
    (hgap : IsGapped H E g) :
    E ∈ spectrum ℝ H ∧ (∀ x ∈ spectrum ℝ H, x = E ∨ E + g ≤ x) ∧
    groundSpace H E = Submodule.spectralSpanLE hH.eigenvectorBasis hH.eigenvalues E := by
  have he := ((isGapped_iff_eigenvalues hH).mp hgap).2
  obtain ⟨i, hi⟩ := hH.hasEigenvalue_toEuclideanLin_iff.mp
    (show Module.End.HasEigenvalue (toEuclideanLin H) (E : ℂ) from hgap.1)
  rw [hH.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨i, Complex.ofReal_injective hi.symm⟩, ?_, le_antisymm ?_ ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact he j
  · intro x hx
    exact Submodule.mem_spectralSpanLE_of_eigenvector _ _ (toEuclideanLin H)
      hH.toEuclideanCLM_eigenvectorBasis x E E (mem_groundSpace_iff.mp hx) le_rfl
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change hH.eigenvalues j ≤ E at hj
    exact eigenvectorBasis_mem_groundSpace hH ((he j).resolve_right (by linarith))

private theorem normalized_projection_cut {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ℕ}
    (G : Submodule ℂ (EuclideanSpace ℂ ι)) (hG : G ≠ ⊥) (e : Fin m × Fin n ≃ ι) :
    IsStarProjection (G.starProjectionMatrix.submatrix e e) ∧
    ∃ c : ℝ, 0 < c ∧ G.maximallyMixedState.submatrix e e =
      c • G.starProjectionMatrix.submatrix e e := by
  have hpos : 0 < Module.finrank ℂ G :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one (Submodule.one_le_finrank_iff.mpr hG)
  refine ⟨Matrix.isStarProjection_reindex e.symm _ G.isStarProjection_starProjectionMatrix,
    (Module.finrank ℂ G : ℝ)⁻¹, by positivity, ?_⟩
  ext i j
  simp [Submodule.maximallyMixedState, Complex.real_smul]

private theorem productBound_of_submatrix {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {ρ : Matrix (α × β) (α × β) ℂ} {C : ℝ}
    (eA : γ ≃ α) (eB : δ ≃ β)
    (h : ProductBound (ρ.submatrix (eA.prodCongr eB) (eA.prodCongr eB)) C) :
    ProductBound ρ C := by
  classical
  obtain ⟨X, Y, hx, hxt, hy, hyt, hh⟩ := h
  refine ⟨X.submatrix eA.symm eA.symm, Y.submatrix eB.symm eB.symm,
    hx.submatrix _, by rw [trace_submatrix_equiv, hxt], hy.submatrix _,
    by rw [trace_submatrix_equiv, hyt], ?_⟩
  let e := eA.prodCongr eB
  have hp := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hh)).submatrix e.symm
  have he : (ρ.submatrix e e).submatrix e.symm e.symm = ρ := by
    ext i j
    simp only [submatrix_apply, Equiv.apply_symm_apply]
  rw [← he]
  exact sub_nonneg.mp hp.nonneg

/-- Uniform interval bounds for both mutual information and product
domination. The reference states may depend on the chain and the interval,
while the constants depend solely on the local dimension and gap. -/
theorem chain_interval_bounds {q : ℕ} (hq : 2 ≤ q) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ (L : ℕ) (Φ : BondInteraction L q), (∀ i, 0 ≤ Φ.term i) →
      (∀ i, Φ.term i ≤ 1) → ∀ E : ℝ, IsGapped Φ.hamiltonian E γ →
        let G := groundSpace Φ.hamiltonian E
        ∀ p r : ℕ, p ≤ r → r ≤ L →
          let J := interval L p r
          stateMutualInformation G.maximallyMixedState
            G.maximallyMixedState_posSemidef.isHermitian J Jᶜ ≤ C ∧
          ProductBound (cutOperator J G.maximallyMixedState) K := by
  let g := min γ 1
  have hg : 0 < g := lt_min hγ zero_lt_one
  have hg1 : g ≤ 1 := min_le_right _ _
  obtain ⟨D, hD, δ, hu, hsch⟩ := exists_chain_schedule hq hg hg1
  let t : ℝ := 1 / 6
  let b := ((D : ℝ) ^ 2) ^ (1 - t)
  let C := Real.log (b / (1 - b * δ ^ t)) / (1 - 2 * t)
  have hC : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  have hd : 0 < D := by omega
  have hb : 0 < b := Real.rpow_pos_of_pos (by positivity) _
  have hd' : 0 < 1 - b * δ ^ t := sub_pos.mpr hu
  refine ⟨max 1 C, (b / (1 - b * δ ^ t)) ^ 3, hC, by positivity, ?_⟩
  intro L Φ h0 h1 E hgap G
  have hH : Φ.hamiltonian.IsHermitian :=
    (IsSelfAdjoint.of_nonneg (Finset.sum_nonneg fun i _ ↦ h0 i)).isHermitian
  obtain ⟨hmu, hs, hG⟩ := gap_data hH hg (hgap.mono (min_le_left _ _))
  have ht : G.maximallyMixedState.trace = 1 := Submodule.trace_maximallyMixedState hgap.1
  intro p r hpr hrL J
  let X := fun _ : Fin L ↦ Fin q
  let eA := (Fintype.equivFin (RegionConfig X J)).symm
  let eB := (Fintype.equivFin (ComplConfig X J)).symm
  let e := (eA.prodCongr eB).trans (cutEquiv X J).symm
  have hρ := G.maximallyMixedState_posSemidef
  obtain ⟨hP, c, hc, he⟩ := normalized_projection_cut G hgap.1 e
  have htr : (G.maximallyMixedState.submatrix e e).trace = 1 := by
    rw [Matrix.trace_submatrix_equiv, ht]
  have happrox : ∀ j : ℕ, ∃ Z, operatorSchmidtRank Z ≤ D ^ (2 * (j + 1)) ∧
      ‖G.starProjectionMatrix.submatrix e e - Z‖ ^ 2 ≤ δ ^ (j + 1) := by
    intro j
    obtain ⟨k, hk, hr, he'⟩ := hsch j
    obtain ⟨Z, hZ, herror⟩ :=
      exists_interval_approximation hq hg hg1 hk Φ h0 h1 E hmu hs hpr hrL eA eB
    refine ⟨Z, hZ.trans hr, ?_⟩
    change groundSpace Φ.hamiltonian E = _ at hG
    unfold G
    rw [hG]
    exact (pow_le_pow_left₀ (norm_nonneg _) herror _).trans he'
  constructor
  · rw [stateMutualInformation, Finset.union_compl, regionEntropyOf_univ]
    refine (mutualInformation_cutEquiv_eq X G.maximallyMixedState hρ.isHermitian J).symm.trans_le ?_
    exact le_trans (mutualInformation_le_of_approximations hP hc he (hρ.submatrix e) htr
      hD (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num) hu happrox) (le_max_right _ C)
  · apply productBound_of_submatrix eA eB
    exact productBound_of_approximations hP hc he (hρ.submatrix e) htr hD hu happrox

/-- **Strict area law for the maximally mixed ground space.** The constant
depends only on site dimension and a positive lower bound for the global
gap. The bonds are arbitrary positive contractions on neighbouring sites.
This removes the size dependence in the one-dimensional mutual information
estimate of Arad, Firanko and Jain, arXiv:2310.19028v2, Corollary 2.6. -/
theorem chain_area_law {q : ℕ} (hq : 2 ≤ q) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) (Φ : BondInteraction L q), (∀ i, 0 ≤ Φ.term i) →
      (∀ i, Φ.term i ≤ 1) → ∀ E : ℝ, IsGapped Φ.hamiltonian E γ →
        let G := groundSpace Φ.hamiltonian E
        ∀ A : Finset (Fin L), stateMutualInformation G.maximallyMixedState
          G.maximallyMixedState_posSemidef.isHermitian A Aᶜ ≤
          C * (boundaryEdges L A).card := by
  obtain ⟨C, K, hC, _, hi⟩ := chain_interval_bounds hq hγ
  refine ⟨C, hC, ?_⟩
  intro L Φ h0 h1 E hgap G
  exact cut_information_le_mul_boundary_of_intervals G.maximallyMixedState_posSemidef
    (Submodule.trace_maximallyMixedState hgap.1) hC.le
    (fun p r hp hr ↦ (hi L Φ h0 h1 E hgap p r hp hr).1)

end TNLean.MPS.AreaLaw.MixedProjector
