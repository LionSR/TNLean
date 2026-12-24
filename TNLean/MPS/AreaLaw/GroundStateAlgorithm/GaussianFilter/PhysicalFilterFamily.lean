/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module

public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.GaussianFilter.PhysicalGaussian
public import TNLean.MPS.AreaLaw.GroundStateAlgorithm.GaussianFilter.FilterParameters
import QICLean.Spectral.Filter.Gaussian.ApproximateEnergy
import QICLean.Spectral.Filter.PhysicalPowerFilterLowerGap
import QICLean.Algebra.Hermitian.HermitianPartSum

/-!
# A finite family of ground filters from a positive nearest-neighbour chain

Choose energy estimates throughout the interval `[-L,L]` and construct the finite
Gaussian approximation at each estimate. The family depends only on the physical
Hamiltonian, gap parameter and precision, before the ground energy or ground vector
is supplied. All its members satisfy one simultaneous operator-Schmidt bound.
For every unit ground vector with the prescribed gap, one member approximates a
positive multiple of its ground projection with amplitude between one half and one.

The precision and rank budgets are the conservative polynomial bounds from
`FilterPolynomial`. No printed sharper dependence on the inverse gap is asserted.
The construction uses Huang, arXiv:1406.6355v6, Section 5.4, Lemmas 18--19,
in place of the energy-dependent power sampler of LVV; see
`docs/paper-gaps/lvv13_runtime_ground_energy.tex`.
-/

@[expose] public section

open ManyBody (interval)

open Matrix
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace TNLean.MPS.AreaLaw

/-- **The Gaussian filter approximants of Huang's construction.** At each node of the
energy mesh, the Gaussian approximant of the positive chain with Huang's variance, time
window and accuracy. Huang, arXiv:1406.6355v6, Section 5.4, Lemmas 18--19. -/
noncomputable def huangFilterApproximant {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q) (h0 : ∀ i, 0 ≤ Φ.term i)
    (c Delta : ℝ) (j : Fin (huangEnergyCount c Delta L)) :
    Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ :=
  positiveChainGaussianApproximant Φ h0 (huangFilterVariance c Delta L)
    (GaussianFilter.timeMeshNode L (huangEnergyMesh c Delta L) j) (huangFilterTime c Delta L)
    (huangFilterEta c L) (huangFilterEta c L)

/-- Each Huang approximant has cut rank at most the uniform filter rank bound at every
cut, and lies within `3 η` of the Gaussian filter at its mesh node. Huang,
arXiv:1406.6355v6, Section 5.4, Lemmas 18--19. -/
theorem huangFilterApproximant_spec {L q : ℕ} (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {c Delta : ℝ} (hc : 0 < c) (hDelta : 0 < Delta) (j : Fin (huangEnergyCount c Delta L)) :
    (∀ cut, operatorSchmidtRank
      (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 cut)
        (huangFilterApproximant Φ h0 c Delta j)) ≤ huangFilterRankBound q c Delta L) ∧
    ‖GaussianFilter.gaussianIntertwiner (huangFilterVariance c Delta L)
      (Φ.hamiltonian - (GaussianFilter.timeMeshNode L (huangEnergyMesh c Delta L) j : ℂ) • 1) 0 1 -
        huangFilterApproximant Φ h0 c Delta j‖ ≤ 3 * huangFilterEta c L := by
  classical
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg L
  have hη := (huangFilterEta_bounds hc L).1
  have hT := (huangFilterTime_pos hc hDelta L).le
  have hδ := (huangEnergyMesh_bounds hc hDelta L).1
  obtain ⟨-, hN, herror, hrank⟩ := positiveChainGaussianApproximant_spec
    hq Φ h0 h1 (huangFilterVariance c Delta L)
    (GaussianFilter.timeMeshNode L (huangEnergyMesh c Delta L) j) hT hη hη
  have hE : |GaussianFilter.timeMeshNode L (huangEnergyMesh c Delta L) j| ≤ (L : ℝ) :=
    abs_le.mpr (GaussianFilter.timeMeshNode_mem hL hδ j)
  have hNbound : positiveChainGaussianSampleCount Φ
      (GaussianFilter.timeMeshNode L (huangEnergyMesh c Delta L) j)
      (huangFilterTime c Delta L) (huangFilterEta c L) ≤ huangFilterSampleCount c Delta L := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (hN.trans (by gcongr; linarith)).trans (Nat.le_ceil _)
  refine ⟨fun cut ↦ (hrank cut).trans (Nat.mul_le_mul_right _ hNbound), ?_⟩
  have htail := huangFilterTime_tail_le hc hDelta L
  unfold huangFilterApproximant
  linarith

/-- A finite family of approximate Gaussian filters over the energy mesh, with uniform
cut-rank bounds: the existence form of `huangFilterApproximant_spec`. Huang,
arXiv:1406.6355v6, Section 5.4, Lemmas 18--19. -/
theorem exists_positive_chain_filter_family {L q : ℕ} (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {c Delta : ℝ} (hc : 0 < c) (hDelta : 0 < Delta) :
    ∃ Q : Fin (huangEnergyCount c Delta L) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      (∀ j cut, operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 cut) (Q j)) ≤
          huangFilterRankBound q c Delta L) ∧
      ∀ j, ‖GaussianFilter.gaussianIntertwiner (huangFilterVariance c Delta L)
        (Φ.hamiltonian - (GaussianFilter.timeMeshNode L (huangEnergyMesh c Delta L) j : ℂ) • 1)
          0 1 - Q j‖ ≤
          3 * huangFilterEta c L :=
  ⟨huangFilterApproximant Φ h0 c Delta,
    fun j ↦ (huangFilterApproximant_spec hq Φ h0 h1 hc hDelta j).1,
    fun j ↦ (huangFilterApproximant_spec hq Φ h0 h1 hc hDelta j).2⟩

/-- An energy eigenvalue of a sum of positive contractions lies in the length window: the bond
case of `Matrix.eigenvalue_nonneg_and_le_card_of_posSemidef_terms`. Supporting estimate for
Huang, arXiv:1406.6355v6, Section 5.4, Lemma 18. -/
theorem abs_eigenvalue_positive_chain_le_length {L q : ℕ}
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {Γ : EuclideanSpace ℂ (Fin L → Fin q)} (hΓ : ‖Γ‖ = 1) {E₀ : ℝ}
    (hHΓ : Φ.hamiltonian *ᵥ WithLp.ofLp Γ = (E₀ : ℂ) • WithLp.ofLp Γ) :
    |E₀| ≤ (L : ℝ) := by
  obtain ⟨hE0, hE1⟩ := eigenvalue_nonneg_and_le_card_of_posSemidef_terms Φ.term
    (fun i ↦ nonneg_iff_posSemidef.mp (h0 i)) h1 hΓ hHΓ
  rw [abs_of_nonneg hE0]
  exact hE1.trans (by simp)

/-- For every gapped ground pair, one Huang approximant is within `4 η` of a positive
multiple `a |Γ⟩⟨Γ|`, `1/2 ≤ a ≤ 1`, of the ground projection. Huang, arXiv:1406.6355v6,
Section 5.4, Lemmas 18--19. -/
theorem exists_huangFilterApproximant_near_ground {L q : ℕ} (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {c Delta : ℝ} (hc : 0 < c) (hDelta : 0 < Delta)
    (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q)) (hΓ : ‖Γ‖ = 1)
    (hHΓ : Φ.hamiltonian *ᵥ WithLp.ofLp Γ = (E₀ : ℂ) • WithLp.ofLp Γ)
    (hgap : (Φ.hamiltonian - (E₀ : ℂ) • 1 - (Delta : ℂ) •
      (1 - vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ)))).PosSemidef) :
    ∃ (j : Fin (huangEnergyCount c Delta L)) (a : ℝ),
      1 / 2 ≤ a ∧ a ≤ 1 ∧
      ‖huangFilterApproximant Φ h0 c Delta j -
        (a : ℂ) • vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ ≤
          4 * huangFilterEta c L := by
  have hQerror (j : Fin (huangEnergyCount c Delta L)) :=
    (huangFilterApproximant_spec hq Φ h0 h1 hc hDelta j).2
  have hE₀ := abs_eigenvalue_positive_chain_le_length Φ h0 h1 hΓ hHΓ
  obtain ⟨j, hj⟩ := GaussianFilter.exists_timeMeshNode_abs_sub_le
    (huangEnergyMesh_bounds hc hDelta L).1 (abs_le.mp hE₀)
  have haccuracy := huangEnergyMesh_accuracy
    (E := GaussianFilter.timeMeshNode L (huangEnergyMesh c Delta L) j) (E₀ := E₀) hc hDelta L
    (by simpa [abs_sub_comm] using hj)
  let E := GaussianFilter.timeMeshNode L (huangEnergyMesh c Delta L) j
  let a := Real.exp (-(huangFilterVariance c Delta L : ℝ) * (E₀ - E) ^ 2 / 2)
  have hamp := GaussianFilter.gaussian_ground_amplitude_bounds (E₀ := E₀) (E := E)
    (huangFilterVariance c Delta L) haccuracy.2
  have ha : 1 / 2 ≤ a := by
    exact (by linarith [Real.one_sub_le_exp_neg (1 / 2 : ℝ)] :
      (1 / 2 : ℝ) ≤ Real.exp (-(1 : ℝ) / 2)).trans hamp.1
  refine ⟨j, a, ha, hamp.2, ?_⟩
  have hHerm : Φ.hamiltonian.IsHermitian :=
    Matrix.isHermitian_sum _ fun i _ ↦ (IsSelfAdjoint.of_nonneg (h0 i)).isHermitian
  have hspec := GaussianFilter.norm_gaussianIntertwiner_shift_sub_rankOne_le
    (huangFilterVariance c Delta L) hHerm hΓ hHΓ hgap hDelta haccuracy.1
  have hsuppression := huangFilterVariance_suppression_le hc hDelta L
  have hfirst := hQerror j
  rw [norm_sub_rev] at hfirst
  have htriangle := (norm_sub_le_norm_sub_add_norm_sub (huangFilterApproximant Φ h0 c Delta j)
    (GaussianFilter.gaussianIntertwiner (huangFilterVariance c Delta L)
      (Φ.hamiltonian - (E : ℂ) • 1) 0 1)
    ((a : ℂ) • vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ)))).trans
      (add_le_add hfirst (hspec.trans hsuppression))
  simpa only [show 3 * huangFilterEta c L + huangFilterEta c L =
    4 * huangFilterEta c L by ring] using htriangle


/-- A finite family of approximate Gaussian filters, one of which is close to a multiple
of the ground projection for every gapped ground pair: the existence form of
`huangFilterApproximant_spec` and `exists_huangFilterApproximant_near_ground`. Huang,
arXiv:1406.6355v6, Section 5.4, Lemmas 18--19. -/
theorem exists_positive_chain_ground_filter_family {L q : ℕ} (hq : 1 ≤ q)
    (Φ : ManyBody.BondInteraction L q)
    (h0 : ∀ i, 0 ≤ Φ.term i) (h1 : ∀ i, Φ.term i ≤ 1)
    {c Delta : ℝ} (hc : 0 < c) (hDelta : 0 < Delta) :
    ∃ Q : Fin (huangEnergyCount c Delta L) → Matrix (Fin L → Fin q) (Fin L → Fin q) ℂ,
      (∀ j cut, operatorSchmidtRank
        (ManyBody.cutOperator (X := fun _ ↦ Fin q) (interval L 0 cut) (Q j)) ≤
          huangFilterRankBound q c Delta L) ∧
      ∀ (E₀ : ℝ) (Γ : EuclideanSpace ℂ (Fin L → Fin q)), ‖Γ‖ = 1 →
        Φ.hamiltonian *ᵥ WithLp.ofLp Γ = (E₀ : ℂ) • WithLp.ofLp Γ →
        (Φ.hamiltonian - (E₀ : ℂ) • 1 - (Delta : ℂ) •
          (1 - vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ)))).PosSemidef →
        ∃ (j : Fin (huangEnergyCount c Delta L)) (a : ℝ),
          1 / 2 ≤ a ∧ a ≤ 1 ∧
          ‖Q j - (a : ℂ) • vecMulVec (WithLp.ofLp Γ) (star (WithLp.ofLp Γ))‖ ≤
            4 * huangFilterEta c L :=
  ⟨huangFilterApproximant Φ h0 c Delta,
    fun j ↦ (huangFilterApproximant_spec hq Φ h0 h1 hc hDelta j).1,
    fun E₀ Γ hΓ hHΓ hgap ↦
      exists_huangFilterApproximant_near_ground hq Φ h0 h1 hc hDelta E₀ Γ hΓ hHΓ hgap⟩

end TNLean.MPS.AreaLaw
